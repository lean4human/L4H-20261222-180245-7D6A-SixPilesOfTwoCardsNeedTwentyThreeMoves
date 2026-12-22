import Target
import Encoded
import Layer4
import Layer5

theorem sixL4C0Check : sixVerified 4 sixL4C0 sixLayer5 = true := by
  decide +kernel

theorem sixL4C1Check : sixVerified 4 sixL4C1 sixLayer5 = true := by
  decide +kernel

theorem sixL4C2Check : sixVerified 4 sixL4C2 sixLayer5 = true := by
  decide +kernel
