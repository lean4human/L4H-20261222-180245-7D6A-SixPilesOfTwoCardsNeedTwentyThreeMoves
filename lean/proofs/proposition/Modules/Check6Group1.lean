import Target
import Encoded
import Layer6
import Layer7

theorem sixL6C5Check : sixVerified 6 sixL6C5 sixLayer7 = true := by
  decide +kernel

theorem sixL6C6Check : sixVerified 6 sixL6C6 sixLayer7 = true := by
  decide +kernel
