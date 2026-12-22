import Target
import Encoded
import Layer7
import Layer8
import Check7Group0
import Check7Group1

theorem sixLayerPass7 : sixVerified 7 sixLayer7.toList sixLayer8 = true := by
  simp only [sixLayer7,List.toList_toArray]
  simp only [sixVerified_append,sixL7C0Check, sixL7C1Check, sixL7C2Check, sixL7C3Check, sixL7C4Check, sixL7C5Check, sixL7C6Check, sixL7C7Check, sixL7C8Check, sixL7C9Check, Bool.and_self]
