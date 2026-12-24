import OMAStatements.S_mo_444332
import Mathlib.LinearAlgebra.Pi

-- Credit: @pankajarm

open OMA.S_mo_444332

namespace OMA.P_mo_444332

theorem supported (k : Type*) [Field k]
    (E : ℕ → ℤ → ℤ → Type*)
    [∀ r p q, AddCommGroup (E r p q)]
    [∀ r p q, Module k (E r p q)]
    (d : ∀ r p q, E r p q →ₗ[k] E r (p + r) (q - r + 1))
    (hsub : ∀ r p q, Subsingleton (E r p q) → Subsingleton (E (r + 1) p q))
    (hiso : ∀ r p q, d r p q = 0 →
      (∀ x : E r (p - r) (q + r - 1), d r (p - r) (q + r - 1) x = 0) →
      Nonempty (E (r + 1) p q ≃ₗ[k] E r p q))
    (good : ℤ → ℤ → Prop)
    (hgood : ∀ r : ℕ, 2 ≤ r → ∀ p q, good p q → ¬ good (p + r) (q - r + 1))
    (hbase : ∀ p q, ¬ good p q → Subsingleton (E 2 p q)) :
    (∀ r : ℕ, 2 ≤ r → ∀ p q, d r p q = 0) ∧
    (∀ r : ℕ, 2 ≤ r → ∀ p q, Nonempty (E r p q ≃ₗ[k] E 2 p q)) := by
  classical
  have hsupport : ∀ r : ℕ, 2 ≤ r → ∀ p q, ¬ good p q → Subsingleton (E r p q) := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact hbase
    | succ r hr ih =>
      intro p q hpq
      exact hsub r p q (ih p q hpq)
  have hzero : ∀ r : ℕ, 2 ≤ r → ∀ p q, d r p q = 0 := by
    intro r hr p q
    apply LinearMap.ext
    intro x
    change d r p q x = 0
    by_cases hpq : good p q
    · letI := hsupport r hr (p + r) (q - r + 1) (hgood r hr p q hpq)
      exact Subsingleton.elim _ _
    · letI := hsupport r hr p q hpq
      rw [Subsingleton.elim x (0 : E r p q), map_zero]
  refine ⟨hzero, ?_⟩
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro p q
    exact ⟨LinearEquiv.refl k _⟩
  | succ r hr ih =>
    intro p q
    obtain ⟨e⟩ := hiso r p q (hzero r hr p q) (by
      intro x
      rw [hzero r hr (p - r) (q + r - 1)]
      rfl)
    obtain ⟨f⟩ := ih p q
    exact ⟨e.trans f⟩

abbrev Spot (r : ℕ) (p q : ℤ) :=
  { _u : Unit // r = 2 ∧ ((p = 0 ∧ q = 1) ∨ (p = 2 ∧ q = 0)) }

end OMA.P_mo_444332

open OMA.P_mo_444332

theorem OMA.solution : type_of% @OMA.S_mo_444332.main := by
  constructor
  · intro k _ E _ _ d hsub hiso
    constructor
    · rintro ⟨q₀, h⟩
      apply supported k E d hsub hiso (fun _ q => q = q₀) _ h
      intro r hr p q hq htarget
      change q = q₀ at hq
      change q - (r : ℤ) + 1 = q₀ at htarget
      omega
    · rintro ⟨p₀, h⟩
      apply supported k E d hsub hiso (fun p _ => p = p₀ ∨ p = p₀ + 1)
      · intro r hr p q hp htarget
        change p = p₀ ∨ p = p₀ + 1 at hp
        change p + (r : ℤ) = p₀ ∨ p + (r : ℤ) = p₀ + 1 at htarget
        omega
      · intro p q hp
        exact h p q (fun he => hp (Or.inl he)) (fun he => hp (Or.inr he))
  · intro k _
    let E (r : ℕ) (p q : ℤ) := Spot r p q → k
    let d (r : ℕ) (p q : ℤ) : E r p q →ₗ[k] E r (p + r) (q - r + 1) :=
      if h : r = 2 ∧ p = 0 ∧ q = 1 then
        LinearMap.const.comp (LinearMap.proj ⟨(), h.1, Or.inl h.2⟩)
      else 0
    refine ⟨E, inferInstance, inferInstance, d, ?_, ?_⟩
    · intro r p q hout
      constructor
      intro f g
      funext i
      have hi := i.property
      change r = 2 ∧ ((p = 0 ∧ q = 1) ∨ (p = 2 ∧ q = 0)) at hi
      omega
    · intro hz
      have hx := LinearMap.congr_fun hz (fun _ => (1 : k))
      have hy := congrFun hx (⟨(), by decide⟩ : Spot 2 2 0)
      change (1 : k) = 0 at hy
      exact one_ne_zero hy
