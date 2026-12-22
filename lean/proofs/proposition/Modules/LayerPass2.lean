import Target
import Encoded
import Layer2
import Layer3
import Check2Group0

theorem sixLayerPass2 : sixVerified 2 sixLayer2.toList sixLayer3 = true := by
  simp only [sixLayer2,List.toList_toArray]
  exact sixL2C0Check
