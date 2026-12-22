import Target
import Encoded
import Layer3
import Layer4

theorem sixL3C0Check : sixVerified 3 sixL3C0 sixLayer4 = true := by
  decide +kernel

theorem sixL3C1Check : sixVerified 3 sixL3C1 sixLayer4 = true := by
  decide +kernel
