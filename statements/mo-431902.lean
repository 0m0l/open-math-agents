import Mathlib.Logic.Basic

namespace OMA.S_mo_431902

/-- An isomorphism between two types. -/
structure Iso (A B : Type) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ a : A, invFun (toFun a) = a
  right_inv : ∀ b : B, toFun (invFun b) = b

/-- A bigraded spectral sequence starting at page `r = 2`, with differential
    `d r : E r p q → E r (p + r) (q + 1 - r)` and page-step isomorphism whenever
    outgoing and incoming differentials vanish. -/
structure SpectralSequence where
  E : Nat → Int → Int → Type
  zero : ∀ r p q, E r p q
  d : ∀ r p q, E r p q → E r (p + (r : Int)) (q + 1 - (r : Int))
  d_zero : ∀ r p q, d r p q (zero r p q) = zero r (p + (r : Int)) (q + 1 - (r : Int))
  pageStep :
    ∀ (r : Nat) (p q p' q' : Int), 2 ≤ r →
      p = p' + (r : Int) →
      q = q' + 1 - (r : Int) →
      (∀ a : E r p q, d r p q a = zero r (p + (r : Int)) (q + 1 - (r : Int))) →
      (∀ b : E r p' q', d r p' q' b = zero r (p' + (r : Int)) (q' + 1 - (r : Int))) →
      Iso (E r p q) (E (r + 1) p q)

/-- Concentration of page `r` in the single row `q = q₀`. -/
def RowConcentrated (SS : SpectralSequence) (r : Nat) (q₀ : Int) : Prop :=
  ∀ p q, q ≠ q₀ → ∀ x : SS.E r p q, x = SS.zero r p q

/-- Duality system relating compactly supported cohomology `Hc` and Borel-Moore homology
    `Hbm` for a locally trivial `ℂⁿ`-fibration `f : E → B` with section `s : B → E`. -/
structure BMDualitySystem (n : Nat) where
  HcB : Int → Type
  HcE : Int → Type
  HbmB : Int → Type
  HbmE : Int → Type
  pairB : ∀ k, HcB k → HbmB k → Int
  pairE : ∀ k, HcE k → HbmE k → Int
  pairB_inj : ∀ k (c₁ c₂ : HbmB k),
    (∀ α : HcB k, pairB k α c₁ = pairB k α c₂) → c₁ = c₂
  pairE_inj : ∀ k (c₁ c₂ : HbmE k),
    (∀ γ : HcE k, pairE k γ c₁ = pairE k γ c₂) → c₁ = c₂
  fShriek : ∀ p, HcE (p + 2 * (n : Int)) → HcB p
  sStar : ∀ p, HcB p → HcE (p + 2 * (n : Int))
  fShriek_sStar : ∀ p (β : HcB p), fShriek p (sStar p β) = β
  sStar_fShriek : ∀ p (α : HcE (p + 2 * (n : Int))), sStar p (fShriek p α) = α
  fUpper : ∀ p, HbmB p → HbmE (p + 2 * (n : Int))
  sUpper : ∀ p, HbmE (p + 2 * (n : Int)) → HbmB p
  adj_f : ∀ p (α : HcE (p + 2 * (n : Int))) (c : HbmB p),
    pairB p (fShriek p α) c = pairE (p + 2 * (n : Int)) α (fUpper p c)
  adj_s : ∀ p (β : HcB p) (γ : HbmE (p + 2 * (n : Int))),
    pairE (p + 2 * (n : Int)) (sStar p β) γ = pairB p β (sUpper p γ)

/-- Borel-Moore homology of a point `pt` (concentrated in degree `0`). -/
def BMPoint (k : Int) : Type :=
  if k = 0 then Int else Unit

/-- Borel-Moore homology of `ℂⁿ` (concentrated in degree `2n`). -/
def BMCn (n : Nat) (k : Int) : Type :=
  if k = 2 * (n : Int) then Int else Unit

/-- Main theorem for `mo-431902`:
1. (Leray `E₂` degeneration with compact supports) If `E 2 p q` is concentrated in row
   `q = 2n` (matching `H^q_c(ℂⁿ)`), then for every `r ≥ 2`, `E r` remains concentrated
   in row `q = 2n`, all differentials `d r` vanish identically, and `E 2 p q ≃ E r p q`.
2. (Geometric dual in Borel-Moore homology) In any `BMDualitySystem n`, the preimage
   pullback `f^! : H^{BM}_p(B) → H^{BM}_{p+2n}(E)` and section intersection
   `s^! : H^{BM}_{p+2n}(E) → H^{BM}_p(B)` are mutual inverses, giving
   `H^{BM}_p(B) ≃ H^{BM}_{p+2n}(E)` dual to `f_!` and `s_*`.
3. (Obstruction to degree-preserving projection) When `n ≥ 1`, no degree-preserving map
   `H^{BM}_{2n}(ℂⁿ) → H^{BM}_{2n}(pt)` can be injective, whereas the degree-shifting
   preimage map gives `H^{BM}_0(pt) ≃ H^{BM}_{2n}(ℂⁿ)`. -/
theorem main :
    (∀ (n : Nat) (SS : SpectralSequence),
      RowConcentrated SS 2 (2 * (n : Int)) →
      ∀ r, 2 ≤ r →
        RowConcentrated SS r (2 * (n : Int)) ∧
        (∀ p q (x : SS.E r p q), SS.d r p q x = SS.zero r (p + (r : Int)) (q + 1 - (r : Int))) ∧
        (∀ p q, Nonempty (Iso (SS.E 2 p q) (SS.E r p q)))) ∧
    (∀ (n : Nat) (D : BMDualitySystem n) (p : Int),
      (∀ c : D.HbmB p, D.sUpper p (D.fUpper p c) = c) ∧
      (∀ γ : D.HbmE (p + 2 * (n : Int)), D.fUpper p (D.sUpper p γ) = γ)) ∧
    (∀ n : Nat, 1 ≤ n →
      (∀ g : BMCn n (2 * (n : Int)) → BMPoint (2 * (n : Int)),
        ∃ x y : BMCn n (2 * (n : Int)), x ≠ y ∧ g x = g y) ∧
      Nonempty (Iso (BMPoint 0) (BMCn n (2 * (n : Int))))) := by
  sorry

end OMA.S_mo_431902
