import Target
import Frontier
import Upper
import LayerPass0
import LayerPass1
import LayerPass2
import LayerPass3
import LayerPass4
import LayerPass5
import LayerPass6
import LayerPass7
import LayerPass8
import LayerPass9
import LayerPass10
import LayerPass11
import LayerPass12
import LayerPass13
import LayerPass14
import LayerPass15
import LayerPass16
import LayerPass17
import LayerPass18
import LayerPass19

def sixLayers : ℕ → Array Nat
  | 0 => sixLayer0
  | 1 => sixLayer1
  | 2 => sixLayer2
  | 3 => sixLayer3
  | 4 => sixLayer4
  | 5 => sixLayer5
  | 6 => sixLayer6
  | 7 => sixLayer7
  | 8 => sixLayer8
  | 9 => sixLayer9
  | 10 => sixLayer10
  | 11 => sixLayer11
  | 12 => sixLayer12
  | 13 => sixLayer13
  | 14 => sixLayer14
  | 15 => sixLayer15
  | 16 => sixLayer16
  | 17 => sixLayer17
  | 18 => sixLayer18
  | 19 => sixLayer19
  | 20 => sixLayer20
  | _ => List.toArray []

theorem wishpool_solution : wishpool_target_prop := by
  apply sixCertifiedMinimum sixLayers (by decide +kernel) _ rfl sixUpper
  intro t ht
  interval_cases t
  · exact sixLayerPass0
  · exact sixLayerPass1
  · exact sixLayerPass2
  · exact sixLayerPass3
  · exact sixLayerPass4
  · exact sixLayerPass5
  · exact sixLayerPass6
  · exact sixLayerPass7
  · exact sixLayerPass8
  · exact sixLayerPass9
  · exact sixLayerPass10
  · exact sixLayerPass11
  · exact sixLayerPass12
  · exact sixLayerPass13
  · exact sixLayerPass14
  · exact sixLayerPass15
  · exact sixLayerPass16
  · exact sixLayerPass17
  · exact sixLayerPass18
  · exact sixLayerPass19
