import Target
import Encoded
import Layer12
import Layer13
import Check12Group0
import Check12Group1
import Check12Group2
import Check12Group3

theorem sixLayerPass12 : sixVerified 12 sixLayer12.toList sixLayer13 = true := by
  simp only [sixLayer12,List.toList_toArray]
  simp only [sixVerified_append,sixL12C0Check, sixL12C1Check, sixL12C2Check, sixL12C3Check, sixL12C4Check, sixL12C5Check, sixL12C6Check, sixL12C7Check, sixL12C8Check, sixL12C9Check, sixL12C10Check, sixL12C11Check, sixL12C12Check, sixL12C13Check, sixL12C14Check, sixL12C15Check, sixL12C16Check, Bool.and_self]
