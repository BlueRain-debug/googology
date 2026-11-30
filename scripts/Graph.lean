import Googology

/-!
比較グラフを JSON で標準出力に書く。

    lake build
    lake env lean scripts/Graph.lean > graph.json
-/

#eval Googology.Graph.printGraph
