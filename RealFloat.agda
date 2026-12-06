module RealFloat where
    
open import Real using (NumOps)
open import Agda.Builtin.Float using ( Float ; primFloatPlus ; primFloatMinus ; primFloatTimes; primFloatDiv)

RealFloat : NumOps
RealFloat = record
  { Carrier = Float
    ; zeroval = 0.0
    ; oneval  = 1.0
    ; _+_     = primFloatPlus
    ; _-_     = primFloatMinus
    ; _*_     = primFloatTimes
    ; _/_     = primFloatDiv
  }