// clu-client's encodeFrame and takeFrame against the Lean spec
// CluSpec.Wire.Frame.
//
// The fixture is emitted by the spec (`cd spec && lake exe clu-vectors
// --bless`) and never hand-edited; a missing file fails the suite rather than
// skipping it. A JS `type` is compared through `alphaTsType`
// (spec/CluSpec/Conformance/Abstraction.lean): an integer 0..255 is that byte,
// any other number must throw RangeError.
//
// takeFrame answers `parse max` verdict for verdict: null is `incomplete`, a
// WireFrameError is `oversized` or `emptyFrame`. There is no difference to
// allow for.
import { readFileSync } from 'node:fs'
import path from 'node:path'
import { describe, expect, test } from 'vitest'
import { encodeFrame, SESSION_FRAME_MAX, takeFrame, WireFrameError } from '@clu/wire-frame'

interface EncodeCase {
  name: string
  type: number
  payload: string
  frame: string
}

// The payload is not carried: byte i is i mod 256. `head` is the length field
// and the type byte (`encode_head`).
interface LongCase {
  name: string
  type: number
  payloadLen: number
  head: string
}

type ParseCase = { name: string; input: string } & (
  | { verdict: 'incomplete' | 'empty' }
  | { verdict: 'oversized'; len: number }
  | { verdict: 'frame'; type: number; payload: string; consumed: number }
)

interface FrameFixture {
  max: number
  parse: ParseCase[]
  encode: EncodeCase[]
  encodeLong: LongCase[]
  encodeRejectType: number[]
}

const FIXTURE = path.resolve(__dirname, '../../../agent-rs/fixtures/wire/spec/frame.json')
const fixture = JSON.parse(readFileSync(FIXTURE, 'utf8')) as FrameFixture

const fromHex = (hex: string) => Uint8Array.from(Buffer.from(hex, 'hex'))
const toHex = (bytes: Uint8Array) => Buffer.from(bytes).toString('hex')

describe('encodeFrame matches the spec', () => {
  test('fixture carries encode, long and reject cases', () => {
    expect(fixture.encode.length).toBeGreaterThan(0)
    expect(fixture.encodeLong.length).toBeGreaterThan(0)
    expect(fixture.encodeRejectType.length).toBeGreaterThan(0)
  })

  test.each(fixture.encode.map((c) => [c.name, c] as const))('%s', (_name, c) => {
    expect(toHex(encodeFrame(c.type, fromHex(c.payload)))).toBe(c.frame)
  })

  // Compared as booleans so a failure does not print megabytes.
  test.each(fixture.encodeLong.map((c) => [c.name, c] as const))('%s', (_name, c) => {
    const payload = new Uint8Array(c.payloadLen)
    for (let i = 0; i < payload.length; i++) payload[i] = i & 0xff
    const frame = encodeFrame(c.type, payload)
    expect(frame.length).toBe(5 + c.payloadLen)
    expect(toHex(frame.subarray(0, 5))).toBe(c.head)
    expect(Buffer.compare(frame.subarray(5), payload) === 0).toBe(true)
  })

  test.each(fixture.encodeRejectType.map((t) => [t]))('type %s throws RangeError', (t) => {
    expect(() => encodeFrame(t, new Uint8Array([0xab]))).toThrow(RangeError)
  })

  // What alphaTsType loses: JSON cannot carry these, so they are checked here.
  test.each([[Number.NaN], [Number.POSITIVE_INFINITY], [Number.NEGATIVE_INFINITY]])(
    'type %s throws RangeError',
    (t) => {
      expect(() => encodeFrame(t, new Uint8Array([0xab]))).toThrow(RangeError)
    },
  )
})

describe('takeFrame matches the spec', () => {
  /** The reader's answer in the fixture's words. */
  function parse(input: Uint8Array): Record<string, unknown> {
    try {
      const f = takeFrame(input, SESSION_FRAME_MAX)
      if (f === null) return { verdict: 'incomplete' }
      const consumed = input.length - f.rest.length
      // The remainder is the input from `consumed` on, not just its length.
      expect(toHex(f.rest)).toBe(toHex(input.subarray(consumed)))
      return { verdict: 'frame', type: f.opcode, payload: toHex(f.payload), consumed }
    } catch (err) {
      if (!(err instanceof WireFrameError)) throw err
      return err.kind === 'oversized' ? { verdict: 'oversized', len: err.length } : { verdict: 'empty' }
    }
  }

  test('the session cap is the cap the cases were made with', () => {
    expect(SESSION_FRAME_MAX).toBe(fixture.max)
  })

  test('fixture carries every verdict', () => {
    expect([...new Set(fixture.parse.map((c) => c.verdict))].sort()).toEqual(['empty', 'frame', 'incomplete', 'oversized'])
  })

  test.each(fixture.parse.map((c) => [c.name, c] as const))('%s', (_name, c) => {
    const { name: _n, input, ...expected } = c
    expect(parse(fromHex(input))).toEqual(expected)
  })
})
