import RemoteMcp.Vectors.AgentVectors
import RemoteMcp.Vectors.ConsentVectors
import RemoteMcp.Vectors.DeviceTraces
import RemoteMcp.Vectors.AssistantVectors

open RemoteMcp.Vectors

/-- `lake exe gen-vectors [outdir]` — writes every conformance file. -/
def main (args : List String) : IO Unit := do
  let dir := args.headD "vectors"
  IO.FS.createDirAll dir
  let files := [("agent_vectors.json", agentVectorsJson), ("consent_vectors.json", consentVectorsJson),
                ("assistant_vectors.json", assistantVectorsJson)] ++
    Device.deviceVectorsFiles
  for (name, j) in files do
    IO.FS.writeFile s!"{dir}/{name}" (j.compress ++ "\n")
  IO.println s!"wrote {", ".intercalate (files.map (·.1))} to {dir}/"
