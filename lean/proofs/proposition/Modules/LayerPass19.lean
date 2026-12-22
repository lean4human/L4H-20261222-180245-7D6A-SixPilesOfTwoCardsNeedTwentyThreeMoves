import Target
import Encoded
import Layer19
import Layer20
import Check19Group0

theorem sixLayerPass19 : sixVerified 19 sixLayer19.toList sixLayer20 = true := by
  simp only [sixLayer19,List.toList_toArray]
  exact sixL19C0Check
