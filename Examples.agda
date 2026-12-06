module Examples where

open import Array
open ArOps
open Tests

open import Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Fin using (Fin; zero; suc) renaming (_↑ˡ_ to inject+; _↑ʳ_ to raise)
open import Data.Product using (_×_; _,_) renaming (proj₁ to fst ; proj₂ to snd)
open import Agda.Builtin.Float using ( Float ; primFloatPlus ; primFloatMinus ; primFloatTimes; primFloatDiv)

open import RealFloat using (RealFloat)
open import Alg RealFloat 

matMulFloat : ∀ {s p q} → Ar (s ⊗ p) Float → Ar (p ⊗ q) Float → Ar (s ⊗ q) Float
matMulFloat a b = matmul Float 0.0 primFloatPlus primFloatTimes a b 

matA : Ar (ι 2 ⊗ ι 2) Float 
matA ( ι zero ⊗ ι zero ) = 1.0
matA ( ι zero ⊗ ι (suc zero) ) = 2.0
matA ( ι (suc zero) ⊗ ι zero ) = 3.0
matA ( ι (suc zero) ⊗ ι (suc zero) ) = 4.0


matB : Ar (ι 2 ⊗ ι 2) Float 
matB ( ι zero ⊗ ι zero ) = 5.0
matB ( ι zero ⊗ ι (suc zero) ) = 6.0
matB ( ι (suc zero) ⊗ ι zero ) = 7.0
matB ( ι (suc zero) ⊗ ι (suc zero) ) = 8.0

matAB : Ar (ι 2 ⊗ ι 2) Float
matAB = matMulFloat matA matB

-- output matAB (ι zero ⊗ ι zero) = 19.0


testLU = lu-unblocked 2 matA
checkA = matMulFloat (fst testLU) (snd testLU)


