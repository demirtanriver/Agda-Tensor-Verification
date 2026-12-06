module Real where

record NumOps : Set₁ where
  infixl 6 _+_ _-_
  infixl 7 _*_ _/_
  field
    Carrier : Set
    zeroval : Carrier
    oneval : Carrier
    _+_ : Carrier → Carrier → Carrier
    _-_ : Carrier → Carrier → Carrier
    _*_ : Carrier → Carrier → Carrier
    _/_ : Carrier → Carrier → Carrier