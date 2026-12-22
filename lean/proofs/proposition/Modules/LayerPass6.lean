import Target
import Encoded
import Layer6
import Layer7
import Check6Group0
import Check6Group1

theorem sixLayerPass6 : sixVerified 6 sixLayer6.toList sixLayer7 = true := by
  simp only [sixLayer6,List.toList_toArray]
  simp only [sixVerified_append,sixL6C0Check, sixL6C1Check, sixL6C2Check, sixL6C3Check, sixL6C4Check, sixL6C5Check, sixL6C6Check, Bool.and_self]
