import Target
import Encoded
import Layer1
import Layer2

theorem sixL1C0Check : sixVerified 1 sixL1C0 sixLayer2 = true := by
  decide +kernel
