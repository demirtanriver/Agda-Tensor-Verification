module LU where

open import Array
open ArOps

open import Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Fin using (Fin; zero; suc) renaming (_↑ˡ_ to inject+; _↑ʳ_ to raise)
open import Data.Product using (_×_; _,_) renaming (proj₁ to fst ; proj₂ to snd)

open import Effect.Applicative using (RawApplicative)
open RawApplicative {{...}} hiding (_⊗_)

open import Agda.Builtin.Float using ( Float ; primFloatPlus ; primFloatMinus ; primFloatTimes; primFloatDiv)

record NumOps (X : Set) : Set where
  infixl 6 _+_ _-_
  infixl 7 _*_ _/_
  field
    zeroval : X
    oneval : X
    _+_ : X → X → X
    _-_ : X → X → X
    _*_ : X → X → X
    _/_ : X → X → X

open NumOps {{...}}

instance
  FloatOps : NumOps Float
  FloatOps .NumOps.zeroval = 0.0
  FloatOps .NumOps.oneval = 1.0
  FloatOps .NumOps._+_ = primFloatPlus
  FloatOps .NumOps._-_ = primFloatMinus
  FloatOps .NumOps._*_ = primFloatTimes
  FloatOps .NumOps._/_ = primFloatDiv

open Tests
matMulFloat : ∀ {s p q} → Ar (s ⊗ p) Float → Ar (p ⊗ q) Float → Ar (s ⊗ q) Float
matMulFloat a b = matmul Float 0.0 _+_ _*_ a b 

-- test matrices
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


lu-unblocked : {X : Set} {{ops : NumOps X}} (n : ℕ) → Ar (ι n ⊗ ι n) X → Ar (ι n ⊗ ι n) X × Ar (ι n ⊗ ι n) X
lu-unblocked zero A = ((λ _ → zeroval) , (λ _ → zeroval))
lu-unblocked {X} (suc n) A = (L , U)
  where
    pivot : X
    pivot = A ( ι zero ⊗ ι zero )

    a12 : Ar (ι 1 ⊗ ι n) X
    a12 ( ι zero ⊗ ι j ) = A ( ι zero ⊗ ι (suc j) )

    a21 : Ar (ι n ⊗ ι 1) X
    a21 ( ι i ⊗ ι zero ) = A ( ι (suc i) ⊗ ι zero )

    a22 : Ar (ι n ⊗ ι n) X
    a22 ( ι i ⊗ ι j ) = A ( ι (suc i) ⊗ ι (suc j) )

    l21 : Ar (ι n ⊗ ι 1) X
    l21 (i ⊗ j) = a21 (i ⊗ j) / pivot

    l21u12 : Ar (ι n ⊗ ι n) X
    l21u12 = matmul X zeroval _+_ _*_ l21 a12

    -- a22' = a22 - l21u12
    a22' : Ar (ι n ⊗ ι n) X
    a22' (i ⊗ j) = a22 (i ⊗ j) - l21u12 (i ⊗ j)

    recurse : Ar (ι n ⊗ ι n) X × Ar (ι n ⊗ ι n) X
    recurse = lu-unblocked n a22'

    l22 : Ar (ι n ⊗ ι n) X
    l22 = fst recurse

    u22 : Ar (ι n ⊗ ι n) X
    u22 = snd recurse

    L : Ar (ι (suc n) ⊗ ι (suc n)) X
    L ( ι zero ⊗ ι zero ) = oneval
    L ( ι zero ⊗ ι (suc j) ) = zeroval
    L ( ι (suc i) ⊗ ι zero ) = l21 ( ι i ⊗ ι zero )
    L ( ι (suc i) ⊗ ι (suc j)) = l22 (ι i ⊗ ι j)

    U : Ar (ι (suc n) ⊗ ι (suc n)) X
    U ( ι zero ⊗ ι zero ) = pivot
    U ( ι zero ⊗ ι (suc j) ) = a12 ( ι zero ⊗ ι j )
    U ( ι (suc i) ⊗ ι zero ) = zeroval
    U ( ι (suc i) ⊗ ι (suc j)) = u22 (ι i ⊗ ι j)

testLU = lu-unblocked 2 matA
checkA = matMulFloat (fst testLU) (snd testLU)

splitMat : {X : Set} (a : ℕ) {m1 : ℕ} (b : ℕ) {m2 : ℕ} 
        → Ar (ι (a +ℕ m1) ⊗ ι (b +ℕ m2)) X
        → Ar (ι a ⊗ ι b) X × Ar (ι a ⊗ ι m2) X × Ar (ι m1 ⊗ ι b) X × Ar (ι m1 ⊗ ι m2) X

splitMat {X} a {m1} b {m2} A = (A11 , A12 , A21 , A22)
  where
    A11 : Ar (ι a ⊗ ι b) X
    A11 (ι i ⊗ ι j) = A ( ι (inject+ i m1) ⊗ ι (inject+ j m2) )

    A12 : Ar (ι a ⊗ ι m2) X
    A12 (ι i ⊗ ι j) = A ( ι (inject+ i m1) ⊗ ι (raise b j) )

    A21 : Ar (ι m1 ⊗ ι b) X
    A21 (ι i ⊗ ι j) = A ( ι (raise a i) ⊗ ι (inject+ j m2) )

    A22 : Ar (ι m1 ⊗ ι m2) X
    A22 (ι i ⊗ ι j) = A ( ι (raise a i) ⊗ ι (raise b j) )



