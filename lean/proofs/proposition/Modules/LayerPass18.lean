import Target
import Encoded
import Layer18
import Layer19
import Check18Group0

theorem sixLayerPass18 : sixVerified 18 sixLayer18.toList sixLayer19 = true := by
  simp only [sixLayer18,List.toList_toArray]
  simp only [sixVerified_append,sixL18C0Check, sixL18C1Check, Bool.and_self]
