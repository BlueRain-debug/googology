import Googology

/-!
Writes the comparison graph to standard output as JSON.

    lake build
    lake env lean scripts/Graph.lean > graph.json
-/

#eval Googology.Graph.printGraph
