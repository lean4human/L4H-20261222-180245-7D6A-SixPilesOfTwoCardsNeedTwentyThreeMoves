import Target
import Encoded
import Layer8
import Layer9
import Check8Group0
import Check8Group1
import Check8Group2

theorem sixLayerPass8 : sixVerified 8 sixLayer8.toList sixLayer9 = true := by
  simp only [sixLayer8,List.toList_toArray]
  simp only [sixVerified_append,sixL8C0Check, sixL8C1Check, sixL8C2Check, sixL8C3Check, sixL8C4Check, sixL8C5Check, sixL8C6Check, sixL8C7Check, sixL8C8Check, sixL8C9Check, sixL8C10Check, sixL8C11Check, Bool.and_self]
