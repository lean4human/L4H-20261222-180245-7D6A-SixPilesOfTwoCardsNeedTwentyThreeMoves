import Target
import Encoded
import Layer18
import Layer19

theorem sixL18C0Check : sixVerified 18 sixL18C0 sixLayer19 = true := by
  decide +kernel

theorem sixL18C1Check : sixVerified 18 sixL18C1 sixLayer19 = true := by
  decide +kernel
