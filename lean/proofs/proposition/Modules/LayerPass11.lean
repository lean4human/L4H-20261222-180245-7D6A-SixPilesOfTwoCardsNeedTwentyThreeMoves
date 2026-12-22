import Target
import Encoded
import Layer11
import Layer12
import Check11Group0
import Check11Group1
import Check11Group2
import Check11Group3

theorem sixLayerPass11 : sixVerified 11 sixLayer11.toList sixLayer12 = true := by
  simp only [sixLayer11,List.toList_toArray]
  simp only [sixVerified_append,sixL11C0Check, sixL11C1Check, sixL11C2Check, sixL11C3Check, sixL11C4Check, sixL11C5Check, sixL11C6Check, sixL11C7Check, sixL11C8Check, sixL11C9Check, sixL11C10Check, sixL11C11Check, sixL11C12Check, sixL11C13Check, sixL11C14Check, sixL11C15Check, Bool.and_self]
