import Target
import Encoded
import Layer0
import Layer1
import Check0Group0

theorem sixLayerPass0 : sixVerified 0 sixLayer0.toList sixLayer1 = true := by
  simp only [sixLayer0,List.toList_toArray]
  exact sixL0C0Check
