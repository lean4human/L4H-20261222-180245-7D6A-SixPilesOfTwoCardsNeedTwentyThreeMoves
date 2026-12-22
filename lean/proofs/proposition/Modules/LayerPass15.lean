import Target
import Encoded
import Layer15
import Layer16
import Check15Group0
import Check15Group1

theorem sixLayerPass15 : sixVerified 15 sixLayer15.toList sixLayer16 = true := by
  simp only [sixLayer15,List.toList_toArray]
  simp only [sixVerified_append,sixL15C0Check, sixL15C1Check, sixL15C2Check, sixL15C3Check, sixL15C4Check, sixL15C5Check, sixL15C6Check, sixL15C7Check, sixL15C8Check, sixL15C9Check, Bool.and_self]
