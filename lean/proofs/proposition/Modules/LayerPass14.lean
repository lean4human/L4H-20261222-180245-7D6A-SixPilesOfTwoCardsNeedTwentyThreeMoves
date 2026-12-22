import Target
import Encoded
import Layer14
import Layer15
import Check14Group0
import Check14Group1
import Check14Group2

theorem sixLayerPass14 : sixVerified 14 sixLayer14.toList sixLayer15 = true := by
  simp only [sixLayer14,List.toList_toArray]
  simp only [sixVerified_append,sixL14C0Check, sixL14C1Check, sixL14C2Check, sixL14C3Check, sixL14C4Check, sixL14C5Check, sixL14C6Check, sixL14C7Check, sixL14C8Check, sixL14C9Check, sixL14C10Check, sixL14C11Check, sixL14C12Check, Bool.and_self]
