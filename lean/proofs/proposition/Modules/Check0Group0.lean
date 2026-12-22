import Target
import Encoded
import Layer0
import Layer1

theorem sixL0C0Check : sixVerified 0 sixL0C0 sixLayer1 = true := by
  decide +kernel
