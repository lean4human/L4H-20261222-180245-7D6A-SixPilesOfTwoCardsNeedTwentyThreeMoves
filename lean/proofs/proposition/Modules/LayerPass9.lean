import Target
import Encoded
import Layer9
import Layer10
import Check9Group0
import Check9Group1
import Check9Group2

theorem sixLayerPass9 : sixVerified 9 sixLayer9.toList sixLayer10 = true := by
  simp only [sixLayer9,List.toList_toArray]
  simp only [sixVerified_append,sixL9C0Check, sixL9C1Check, sixL9C2Check, sixL9C3Check, sixL9C4Check, sixL9C5Check, sixL9C6Check, sixL9C7Check, sixL9C8Check, sixL9C9Check, sixL9C10Check, sixL9C11Check, sixL9C12Check, sixL9C13Check, Bool.and_self]
