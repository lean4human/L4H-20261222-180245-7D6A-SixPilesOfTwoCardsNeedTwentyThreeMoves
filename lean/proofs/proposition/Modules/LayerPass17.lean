import Target
import Encoded
import Layer17
import Layer18
import Check17Group0

theorem sixLayerPass17 : sixVerified 17 sixLayer17.toList sixLayer18 = true := by
  simp only [sixLayer17,List.toList_toArray]
  simp only [sixVerified_append,sixL17C0Check, sixL17C1Check, sixL17C2Check, Bool.and_self]
