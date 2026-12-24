import CluSpec.Prelude.Bytes

/-!
# Text capture

Executable spec of `clud_mux::capture::capture_text_rows`: the last `n` logical
lines of a terminal's scrollback and screen, like tmux's `capture-pane -p -J -S`
but without trailing spaces and without blank lines at the end (tmux's `-J`
keeps trailing spaces). It is how an exec run on a terminal (PTY mode) is read
back as text (EXEC_TEXT), next to its raw byte stream (EXEC_PAGE).

The input is the grid's rows, oldest first (scrollback, then the screen), each
with the emulator's soft-wrap flag: `true` when the row's text runs on into the
next row. Reading those rows out of a VT grid is the third-party emulator's
(`vt100`), which this spec does not cover (surface
`transport.sessiond-vt-grid`, excluded).

**The contract** (`CaptureProofs`):

* joining keeps every byte, in order (`joinRows_flatten`), and without soft
  wraps it is the identity (`joinRows_nowrap`); a row runs on into the next
  exactly when it is soft-wrapped (`joinRows_soft`, `joinRows_hard`,
  `joinRows_last`);
* a line loses only trailing spaces (`trimEnd_spaces`, `trimEnd_last`), and
  only blank lines at the end are dropped (`lines_only_blanks_dropped`);
* the result is the tail of the logical lines (`captureText_suffix`), at most
  `n` of them (`captureText_length_le`), all of them when they fit
  (`captureText_all`), and never ends on a blank line
  (`captureText_last_nonblank`).
-/

namespace Clu.Mux.Capture

open Clu

/-- Trailing spaces removed (Rust `trim_end_matches(' ')`; a space byte never
occurs inside a multi-byte UTF-8 sequence). -/
def trimEnd (b : Bytes) : Bytes := (b.reverse.dropWhile (· == 0x20)).reverse

/-- Join rows into logical lines, carrying the line being built (`cur`) and
whether it is open (a soft-wrapped row started it). -/
def joinGo : Bytes → Bool → List (Bytes × Bool) → List Bytes
  | cur, isOpen, [] => if isOpen then [cur] else []
  | cur, _, (t, w) :: rs => if w then joinGo (cur ++ t) true rs else (cur ++ t) :: joinGo [] false rs

/-- The logical lines of `rows`: a soft-wrapped row runs on into the next. -/
def joinRows (rows : List (Bytes × Bool)) : List Bytes := joinGo [] false rows

/-- Blank lines at the end dropped. -/
def dropTrailingBlank (ls : List Bytes) : List Bytes := (ls.reverse.dropWhile (· == [])).reverse

/-- The lines a capture chooses from: rows joined (or not), trimmed, without
the blank tail. -/
def lines (rows : List (Bytes × Bool)) (join : Bool) : List Bytes :=
  dropTrailingBlank ((if join then joinRows rows else rows.map Prod.fst).map trimEnd)

/-- `capture_text_rows`: the last `n` of those lines. -/
def captureText (rows : List (Bytes × Bool)) (n : Nat) (join : Bool) : List Bytes :=
  (lines rows join).drop ((lines rows join).length - n)

end Clu.Mux.Capture
