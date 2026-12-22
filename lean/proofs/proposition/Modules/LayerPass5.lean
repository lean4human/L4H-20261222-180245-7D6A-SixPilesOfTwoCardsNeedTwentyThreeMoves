import Target
import Encoded
import Layer5
import Layer6
import Check5Group0

theorem sixLayerPass5 : sixVerified 5 sixLayer5.toList sixLayer6 = true := by
  simp only [sixLayer5,List.toList_toArray]
  simp only [sixVerified_append,sixL5C0Check, sixL5C1Check, sixL5C2Check, sixL5C3Check, Bool.and_self]
