import Target
import Encoded
import Layer10
import Layer11
import Check10Group0
import Check10Group1
import Check10Group2

theorem sixLayerPass10 : sixVerified 10 sixLayer10.toList sixLayer11 = true := by
  simp only [sixLayer10,List.toList_toArray]
  simp only [sixVerified_append,sixL10C0Check, sixL10C1Check, sixL10C2Check, sixL10C3Check, sixL10C4Check, sixL10C5Check, sixL10C6Check, sixL10C7Check, sixL10C8Check, sixL10C9Check, sixL10C10Check, sixL10C11Check, sixL10C12Check, sixL10C13Check, sixL10C14Check, Bool.and_self]
