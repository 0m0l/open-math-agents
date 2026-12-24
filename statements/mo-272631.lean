import Mathlib

/-!
# Zero range process on a finite set of sites

Source: https://mathoverflow.net/questions/272631

For a finite site space the total number of particles is conserved. Every
particle-count sector carries a finite-state Markov semigroup. On the whole
countable discrete space of finite configurations, vanishing at infinity is
equivalent to vanishing uniformly over the sectors as the particle count
tends to infinity. We ask for a conservative Feller semigroup on this space,
with the specified zero range generator on every sector, without any bound
on increments of the jump rate.
-/

namespace OMA.S_mo_272631

open scoped BigOperators

abbrev Config (S : Type) [Fintype S] (k : ℕ) :=
  {η : S → ℕ // ∑ x, η x = k}

noncomputable instance {S : Type} [Fintype S] (k : ℕ) : Fintype (Config S k) := by
  classical
  have bound (η : Config S k) (x : S) : η.val x < k + 1 := by
    have h := Finset.single_le_sum (f := η.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    rw [η.property] at h
    omega
  let encode (η : Config S k) (x : S) : Fin (k + 1) := ⟨η.val x, bound η x⟩
  exact Fintype.ofInjective encode (fun a b h =>
    Subtype.ext (funext fun x => congrArg Fin.val (congrFun h x)))

/-- Move one particle from the departure site to the arrival site. -/
def jump {S : Type} [Fintype S] [DecidableEq S] {k : ℕ}
    (η : Config S k) (x y : S) : Config S k :=
  if h : η.val x = 0 then η else
    ⟨fun z => η.val z + (if z = y then 1 else 0) - (if z = x then 1 else 0), by
      have balance (z : S) :
          (η.val z + (if z = y then 1 else 0) - (if z = x then 1 else 0)) +
            (if z = x then 1 else 0) = η.val z + (if z = y then 1 else 0) := by
        by_cases hz : z = x
        · subst z
          simp only [if_true]
          omega
        · simp [hz]
      have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset S) = Finset.univ) (fun z _ => balance z)
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
      rw [η.property] at hsum
      dsimp only
      omega⟩

noncomputable def rate {S : Type} [Fintype S] [DecidableEq S]
    (p : S → S → ℝ) (g : ℕ → ℝ) {k : ℕ} (η ξ : Config S k) : ℝ := by
  classical
  exact ∑ x, ∑ y, p x y * g (η.val x) * (if jump η x y = ξ then 1 else 0)

noncomputable def generator {S : Type} [Fintype S] [DecidableEq S]
    (p : S → S → ℝ) (g : ℕ → ℝ) (k : ℕ) : Matrix (Config S k) (Config S k) ℝ :=
  fun η ξ => rate p g η ξ - (if η = ξ then ∑ ζ, rate p g η ζ else 0)

noncomputable def zeroRange {S : Type} [Fintype S] [DecidableEq S]
    (p : S → S → ℝ) (g : ℕ → ℝ) {k : ℕ} (η : Config S k) (f : Config S k → ℝ) : ℝ :=
  ∑ x, ∑ y, p x y * g (η.val x) * (f (jump η x y) - f η)

noncomputable def act {S : Type} [Fintype S]
    (P : (k : ℕ) → ℝ → Matrix (Config S k) (Config S k) ℝ)
    (t : ℝ) (f : (k : ℕ) → Config S k → ℝ) (k : ℕ) (η : Config S k) : ℝ :=
  ∑ ξ, P k t η ξ * f k ξ

/-- Vanishing at infinity on the discrete disjoint union of finite sectors. -/
def Vanishes {S : Type} [Fintype S] (f : (k : ℕ) → Config S k → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ η, |f k η| < ε

structure ConservativeFeller {S : Type} [Fintype S]
    (P : (k : ℕ) → ℝ → Matrix (Config S k) (Config S k) ℝ) : Prop where
  atZero : ∀ k, P k 0 = 1
  addTime : ∀ k s t, 0 ≤ s → 0 ≤ t → P k (s + t) = P k s * P k t
  positive : ∀ k t, 0 ≤ t → ∀ η ξ, 0 ≤ P k t η ξ
  rowSum : ∀ k t, 0 ≤ t → ∀ η, ∑ ξ, P k t η ξ = 1
  preservesC0 : ∀ t, 0 ≤ t → ∀ f, Vanishes f → Vanishes (act P t f)
  continuousAtZero : ∀ f, Vanishes f → ∀ ε > 0, ∃ δ > (0 : ℝ),
    ∀ t, 0 ≤ t → t < δ → ∀ k η, |act P t f k η - f k η| < ε

/-- Arbitrary finite nonnegative rates with zero departure rate from an empty site
give a Feller process on both the fixed sectors and the union of all sectors. -/
theorem main : ∀ (S : Type) [Fintype S] [DecidableEq S] (p : S → S → ℝ) (g : ℕ → ℝ),
    (∀ x y, 0 ≤ p x y) → (∀ x, ∑ y, p x y = 1) →
    (∀ y, ∑ x, p x y = 1) → (∀ n, 0 ≤ g n) → g 0 = 0 →
    ∃ P : (k : ℕ) → ℝ → Matrix (Config S k) (Config S k) ℝ,
      ConservativeFeller P ∧
      (∀ k η (f : Config S k → ℝ),
        HasDerivAt (fun t => ∑ ξ, P k t η ξ * f ξ)
          (zeroRange p g η f) 0) ∧
      (∀ f : (k : ℕ) → Config S k → ℝ,
        (∃ N : ℕ, ∀ k ≥ N, ∀ η, f k η = 0) →
        ∀ ε > 0, ∃ δ > (0 : ℝ), ∀ t, 0 < t → t < δ → ∀ k η,
          |t⁻¹ * (act P t f k η - f k η) - zeroRange p g η (f k)| < ε) := by
  sorry

end OMA.S_mo_272631
