import Googology

/-!
Writes the comparison graph to standard output as JSON. The site build supplies the checked
commit; an export from an uncommitted checkout has no revision to cite.
-/

private def printGraphWithRevision : Lean.CoreM Unit := do
  let revision ← IO.getEnv "GOOGOLOGY_REVISION"
  let revision := revision.filter (· != "")
  let graph ← Googology.Graph.buildGraph
  IO.println (graph.setObjVal! "revision" (Lean.toJson revision)).compress

#eval printGraphWithRevision
