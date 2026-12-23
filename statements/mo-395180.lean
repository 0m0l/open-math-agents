import Mathlib

/-!
# p-adically completed Hodge-completed de Rham algebra

Source: https://mathoverflow.net/questions/395180
Credit: @TeranUpchurch

Question (MathOverflow 395180, posed by CO2):
Given the Hodge-completed derived de Rham projective system `LΩ_hat = (LΩ / F^i)` and its
`p`-adic completion `R lim_n (LΩ_hat ⊗^L ℤ / p^n ℤ)` (with `H^0` mod `p^n` given by the
divided-power completion of `(A_inf / (p^n))⟨t⟩ / (t - ξ_n)`), does it matter whether we take
the inverse limit in the filtration index `i` first and then the `p`-adic index `n`, or the
other way around?

Mathematical formulation (all built directly from Mathlib):
* Let `A` be a commutative ring (e.g. `A_inf⟨t⟩ / (t - ξ)`), `p : ℕ` the `p`-adic parameter,
  and `F : ℕ → Ideal A` a decreasing (`Antitone`) ideal filtration (the Hodge / divided-power
  filtration).
* `DoubleQuot A p F i n := A ⧸ (F i ⊔ Ideal.span {(p : A) ^ n})` is the quotient ring mod
  `F^i + (p^n)`, with natural quotient transition homomorphisms `projLeft` (decreasing `i`) and
  `projRight` (decreasing `n`).
* `PadicOfHodge A p F hF` is the iterated inverse limit `lim_n (lim_i A / (F^i + (p^n)))`
  (Hodge limit inside, `p`-adic limit outside).
* `HodgeOfPadic A p F hF` is the iterated inverse limit `lim_i (lim_n A / (F^i + (p^n)))`
  (`p`-adic limit inside, Hodge limit outside).
* `DoubleLim A p F hF` is the joint double inverse limit `lim_{(i, n)} A / (F^i + (p^n))`.
* `main` asserts that the order of the two inverse limits does not matter: there are canonical
  ring isomorphisms between `PadicOfHodge`, `HodgeOfPadic`, and `DoubleLim`.
-/

namespace OMA.S_mo_395180

/-- The quotient ring `A / (F^i + (p^n))` at filtration level `i` and `p`-adic level `n`. -/
abbrev DoubleQuot (A : Type) [CommRing A] (p : ℕ) (F : ℕ → Ideal A) (i n : ℕ) :=
  A ⧸ (F i ⊔ Ideal.span {(p : A) ^ n})

/-- Transition ring homomorphism `A / (F^{i₂} + (p^n)) →+* A / (F^{i₁} + (p^n))` for `i₁ ≤ i₂`. -/
def projLeft (A : Type) [CommRing A] (p : ℕ) (F : ℕ → Ideal A) (hF : Antitone F)
    {i₁ i₂ : ℕ} (hi : i₁ ≤ i₂) (n : ℕ) :
    DoubleQuot A p F i₂ n →+* DoubleQuot A p F i₁ n :=
  Ideal.Quotient.factor (sup_le_sup_right (hF hi) _)

/-- Transition ring homomorphism `A / (F^i + (p^{n₂})) →+* A / (F^i + (p^{n₁}))` for `n₁ ≤ n₂`. -/
def projRight (A : Type) [CommRing A] (p : ℕ) (F : ℕ → Ideal A)
    (i : ℕ) {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    DoubleQuot A p F i n₂ →+* DoubleQuot A p F i n₁ :=
  Ideal.Quotient.factor
    (sup_le_sup_left (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (p : A) hn)) _)

/-- The Hodge/filtration inverse limit `lim_i A / (F^i + (p^n))` at fixed `p`-adic level `n`. -/
def HodgeLimAt (A : Type) [CommRing A] (p : ℕ) (F : ℕ → Ideal A) (hF : Antitone F) (n : ℕ) :
    Subring (∀ i : ℕ, DoubleQuot A p F i n) where
  carrier := { x | ∀ i₁ i₂ (hi : i₁ ≤ i₂), projLeft A p F hF hi n (x i₂) = x i₁ }
  one_mem' := fun _ _ _ => map_one _
  mul_mem' := fun hx hy i₁ i₂ hi => by simp [map_mul, hx i₁ i₂ hi, hy i₁ i₂ hi]
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun hx hy i₁ i₂ hi => by simp [map_add, hx i₁ i₂ hi, hy i₁ i₂ hi]
  neg_mem' := fun hx i₁ i₂ hi => by simp [map_neg, hx i₁ i₂ hi]

/-- The iterated inverse limit `lim_n (lim_i A / (F^i + (p^n)))`:
filtration limit inside, `p`-adic limit outside. -/
def PadicOfHodge (A : Type) [CommRing A] (p : ℕ) (F : ℕ → Ideal A) (hF : Antitone F) :
    Subring (∀ n : ℕ, HodgeLimAt A p F hF n) where
  carrier := { y | ∀ n₁ n₂ (hn : n₁ ≤ n₂) (i : ℕ),
    projRight A p F i hn ((y n₂).1 i) = (y n₁).1 i }
  one_mem' := fun _ _ _ _ => map_one _
  mul_mem' := fun hx hy n₁ n₂ hn i => by simp [map_mul, hx n₁ n₂ hn i, hy n₁ n₂ hn i]
  zero_mem' := fun _ _ _ _ => map_zero _
  add_mem' := fun hx hy n₁ n₂ hn i => by simp [map_add, hx n₁ n₂ hn i, hy n₁ n₂ hn i]
  neg_mem' := fun hx n₁ n₂ hn i => by simp [map_neg, hx n₁ n₂ hn i]

/-- The `p`-adic inverse limit `lim_n A / (F^i + (p^n))` at fixed filtration level `i`. -/
def PadicLimAt (A : Type) [CommRing A] (p : ℕ) (F : ℕ → Ideal A) (i : ℕ) :
    Subring (∀ n : ℕ, DoubleQuot A p F i n) where
  carrier := { x | ∀ n₁ n₂ (hn : n₁ ≤ n₂), projRight A p F i hn (x n₂) = x n₁ }
  one_mem' := fun _ _ _ => map_one _
  mul_mem' := fun hx hy n₁ n₂ hn => by simp [map_mul, hx n₁ n₂ hn, hy n₁ n₂ hn]
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun hx hy n₁ n₂ hn => by simp [map_add, hx n₁ n₂ hn, hy n₁ n₂ hn]
  neg_mem' := fun hx n₁ n₂ hn => by simp [map_neg, hx n₁ n₂ hn]

/-- The iterated inverse limit `lim_i (lim_n A / (F^i + (p^n)))`:
`p`-adic limit inside, filtration limit outside. -/
def HodgeOfPadic (A : Type) [CommRing A] (p : ℕ) (F : ℕ → Ideal A) (hF : Antitone F) :
    Subring (∀ i : ℕ, PadicLimAt A p F i) where
  carrier := { y | ∀ i₁ i₂ (hi : i₁ ≤ i₂) (n : ℕ),
    projLeft A p F hF hi n ((y i₂).1 n) = (y i₁).1 n }
  one_mem' := fun _ _ _ _ => map_one _
  mul_mem' := fun hx hy i₁ i₂ hi n => by simp [map_mul, hx i₁ i₂ hi n, hy i₁ i₂ hi n]
  zero_mem' := fun _ _ _ _ => map_zero _
  add_mem' := fun hx hy i₁ i₂ hi n => by simp [map_add, hx i₁ i₂ hi n, hy i₁ i₂ hi n]
  neg_mem' := fun hx i₁ i₂ hi n => by simp [map_neg, hx i₁ i₂ hi n]

/-- The joint double inverse limit `lim_{(i, n)} A / (F^i + (p^n))`. -/
def DoubleLim (A : Type) [CommRing A] (p : ℕ) (F : ℕ → Ideal A) (hF : Antitone F) :
    Subring (∀ i n : ℕ, DoubleQuot A p F i n) where
  carrier := { z |
    (∀ i₁ i₂ (hi : i₁ ≤ i₂) (n : ℕ), projLeft A p F hF hi n (z i₂ n) = z i₁ n) ∧
    (∀ (i : ℕ) n₁ n₂ (hn : n₁ ≤ n₂), projRight A p F i hn (z i n₂) = z i n₁) }
  one_mem' := ⟨fun _ _ _ _ => map_one _, fun _ _ _ _ => map_one _⟩
  mul_mem' := fun hx hy =>
    ⟨fun i₁ i₂ hi n => by simp [map_mul, hx.1 i₁ i₂ hi n, hy.1 i₁ i₂ hi n],
     fun i n₁ n₂ hn => by simp [map_mul, hx.2 i n₁ n₂ hn, hy.2 i n₁ n₂ hn]⟩
  zero_mem' := ⟨fun _ _ _ _ => map_zero _, fun _ _ _ _ => map_zero _⟩
  add_mem' := fun hx hy =>
    ⟨fun i₁ i₂ hi n => by simp [map_add, hx.1 i₁ i₂ hi n, hy.1 i₁ i₂ hi n],
     fun i n₁ n₂ hn => by simp [map_add, hx.2 i n₁ n₂ hn, hy.2 i n₁ n₂ hn]⟩
  neg_mem' := fun hx =>
    ⟨fun i₁ i₂ hi n => by simp [map_neg, hx.1 i₁ i₂ hi n],
     fun i n₁ n₂ hn => by simp [map_neg, hx.2 i n₁ n₂ hn]⟩

/-- MathOverflow 395180: For any commutative ring `A`, `p : ℕ`, and decreasing ideal filtration
`F : ℕ → Ideal A`, taking the Hodge/filtration inverse limit first and then the `p`-adic
inverse limit yields a ring canonically isomorphic to taking the `p`-adic limit first and then
the filtration limit, and both are canonically isomorphic to the joint double inverse limit. -/
theorem main :
    ∀ (A : Type) [CommRing A] (p : ℕ) (F : ℕ → Ideal A) (hF : Antitone F),
      Nonempty (PadicOfHodge A p F hF ≃+* HodgeOfPadic A p F hF) ∧
      Nonempty (PadicOfHodge A p F hF ≃+* DoubleLim A p F hF) ∧
      Nonempty (HodgeOfPadic A p F hF ≃+* DoubleLim A p F hF) := by
  sorry

end OMA.S_mo_395180
