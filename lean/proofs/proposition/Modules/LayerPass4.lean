import Target
import Encoded
import Layer4
import Layer5
import Check4Group0

theorem sixLayerPass4 : sixVerified 4 sixLayer4.toList sixLayer5 = true := by
  simp only [sixLayer4,List.toList_toArray]
  simp only [sixVerified_append,sixL4C0Check, sixL4C1Check, sixL4C2Check, Bool.and_self]
