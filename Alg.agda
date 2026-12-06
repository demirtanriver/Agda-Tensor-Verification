open import Real using (NumOps)

module Alg (ops : NumOps) where

open NumOps ops

open import Array
open ArOps
open Tests

open import Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Data.Fin using (Fin; zero; suc) renaming (_↑ˡ_ to inject+; _↑ʳ_ to raise)
open import Data.Product using (_×_; _,_) renaming (proj₁ to fst ; proj₂ to snd)


lu-unblocked : (n : ℕ) → Ar (ι n ⊗ ι n) Carrier → Ar (ι n ⊗ ι n) Carrier × Ar (ι n ⊗ ι n) Carrier

lu-unblocked zero A = ((λ _ → zeroval) , (λ _ → zeroval))

lu-unblocked (suc n) A = (L , U)
  where
    pivot : Carrier
    pivot = A ( ι zero ⊗ ι zero )

    a12 : Ar (ι 1 ⊗ ι n) Carrier
    a12 ( ι zero ⊗ ι j ) = A ( ι zero ⊗ ι (suc j) )

    a21 : Ar (ι n ⊗ ι 1) Carrier
    a21 ( ι i ⊗ ι zero ) = A ( ι (suc i) ⊗ ι zero )

    a22 : Ar (ι n ⊗ ι n) Carrier
    a22 ( ι i ⊗ ι j ) = A ( ι (suc i) ⊗ ι (suc j) )

    l21 : Ar (ι n ⊗ ι 1) Carrier
    l21 (i ⊗ j) = a21 (i ⊗ j) / pivot

    l21u12 : Ar (ι n ⊗ ι n) Carrier
    l21u12 = matmul Carrier zeroval _+_ _*_ l21 a12

    -- a22' = a22 - l21u12
    a22' : Ar (ι n ⊗ ι n) Carrier
    a22' (i ⊗ j) = a22 (i ⊗ j) - l21u12 (i ⊗ j)

    recurse : Ar (ι n ⊗ ι n) Carrier × Ar (ι n ⊗ ι n) Carrier
    recurse = lu-unblocked n a22'

    l22 : Ar (ι n ⊗ ι n) Carrier
    l22 = fst recurse

    u22 : Ar (ι n ⊗ ι n) Carrier
    u22 = snd recurse

    L : Ar (ι (suc n) ⊗ ι (suc n)) Carrier
    L ( ι zero ⊗ ι zero ) = oneval
    L ( ι zero ⊗ ι (suc j) ) = zeroval
    L ( ι (suc i) ⊗ ι zero ) = l21 ( ι i ⊗ ι zero )
    L ( ι (suc i) ⊗ ι (suc j)) = l22 (ι i ⊗ ι j)

    U : Ar (ι (suc n) ⊗ ι (suc n)) Carrier
    U ( ι zero ⊗ ι zero ) = pivot
    U ( ι zero ⊗ ι (suc j) ) = a12 ( ι zero ⊗ ι j )
    U ( ι (suc i) ⊗ ι zero ) = zeroval
    U ( ι (suc i) ⊗ ι (suc j)) = u22 (ι i ⊗ ι j)


splitMat : {X : Set} (r1 : ℕ) {r2 : ℕ} (c1 : ℕ) {c2 : ℕ} 
        → Ar (ι (r1 +ℕ r2) ⊗ ι (c1 +ℕ c2)) X
        → Ar (ι r1 ⊗ ι c1) X × Ar (ι r1 ⊗ ι c2) X × Ar (ι r2 ⊗ ι c1) X × Ar (ι r2 ⊗ ι c2) X

splitMat {X} r1 {r2} c1 {c2} A = (A11 , A12 , A21 , A22)
  where
    A11 : Ar (ι r1 ⊗ ι c1) X
    A11 (ι i ⊗ ι j) = A ( ι (inject+ i r2) ⊗ ι (inject+ j c2) )

    A12 : Ar (ι r1 ⊗ ι c2) X
    A12 (ι i ⊗ ι j) = A ( ι (inject+ i r2) ⊗ ι (raise c1 j) )

    A21 : Ar (ι r2 ⊗ ι c1) X
    A21 (ι i ⊗ ι j) = A ( ι (raise r1 i) ⊗ ι (inject+ j c2) )

    A22 : Ar (ι r2 ⊗ ι c2) X
    A22 (ι i ⊗ ι j) = A ( ι (raise r1 i) ⊗ ι (raise c1 j) )


merge1D : {X : Set} {a m : ℕ}
        → Vec a X
        → Vec m X
        → Vec (a +ℕ m) X
merge1D {a = zero} v1 v2 (ι i) = v2 (ι i)
merge1D {a = suc a} v1 v2 (ι zero) = v1 (ι zero)
merge1D {a = suc a} v1 v2 (ι (suc i)) = merge1D (λ k → v1 (ιsuc k)) v2 (ι i)


mergeMat : {X : Set} {r1 r2 c1 c2 : ℕ}
        → Ar (ι r1 ⊗ ι c1) X 
        × Ar (ι r1 ⊗ ι c2) X
        × Ar (ι r2 ⊗ ι c1) X
        × Ar (ι r2 ⊗ ι c2) X
        → Ar (ι (r1 +ℕ r2) ⊗ ι (c1 +ℕ c2)) X

mergeMat {X} {r1} {r2} {c1} {c2} (A11 , A12 , A21 , A22) = 
  unnest (merge1D topRows bottomRows)
  where
    topRows : Vec r1 (Vec (c1 +ℕ c2) X)
    topRows r = merge1D (nest A11 r) (nest A12 r)

    bottomRows : Vec r2 (Vec (c1 +ℕ c2) X)
    bottomRows r = merge1D (nest A21 r) (nest A22 r)