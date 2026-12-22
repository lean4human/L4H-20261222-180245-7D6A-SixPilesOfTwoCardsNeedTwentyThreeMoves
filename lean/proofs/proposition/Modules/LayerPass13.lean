import Target
import Encoded
import Layer13
import Layer14
import Check13Group0
import Check13Group1
import Check13Group2
import Check13Group3

theorem sixLayerPass13 : sixVerified 13 sixLayer13.toList sixLayer14 = true := by
  simp only [sixLayer13,List.toList_toArray]
  simp only [sixVerified_append,sixL13C0Check, sixL13C1Check, sixL13C2Check, sixL13C3Check, sixL13C4Check, sixL13C5Check, sixL13C6Check, sixL13C7Check, sixL13C8Check, sixL13C9Check, sixL13C10Check, sixL13C11Check, sixL13C12Check, sixL13C13Check, sixL13C14Check, sixL13C15Check, Bool.and_self]
