import Target
import Encoded
import Layer8
import Layer9

theorem sixL8C10Check : sixVerified 8 sixL8C10 sixLayer9 = true := by
  decide +kernel

theorem sixL8C11Check : sixVerified 8 sixL8C11 sixLayer9 = true := by
  decide +kernel
