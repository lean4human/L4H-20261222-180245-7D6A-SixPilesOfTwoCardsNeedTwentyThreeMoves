import Target
import Encoded
import Layer1
import Layer2
import Check1Group0

theorem sixLayerPass1 : sixVerified 1 sixLayer1.toList sixLayer2 = true := by
  simp only [sixLayer1,List.toList_toArray]
  exact sixL1C0Check
