import Target
import Encoded
import Layer2
import Layer3

theorem sixL2C0Check : sixVerified 2 sixL2C0 sixLayer3 = true := by
  decide +kernel
