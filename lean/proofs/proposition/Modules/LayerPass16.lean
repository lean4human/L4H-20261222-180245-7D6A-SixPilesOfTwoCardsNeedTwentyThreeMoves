import Target
import Encoded
import Layer16
import Layer17
import Check16Group0
import Check16Group1

theorem sixLayerPass16 : sixVerified 16 sixLayer16.toList sixLayer17 = true := by
  simp only [sixLayer16,List.toList_toArray]
  simp only [sixVerified_append,sixL16C0Check, sixL16C1Check, sixL16C2Check, sixL16C3Check, sixL16C4Check, sixL16C5Check, Bool.and_self]
