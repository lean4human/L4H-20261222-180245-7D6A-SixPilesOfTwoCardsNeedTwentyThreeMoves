import Target
import Encoded
import Layer3
import Layer4
import Check3Group0

theorem sixLayerPass3 : sixVerified 3 sixLayer3.toList sixLayer4 = true := by
  simp only [sixLayer3,List.toList_toArray]
  simp only [sixVerified_append,sixL3C0Check, sixL3C1Check, Bool.and_self]
