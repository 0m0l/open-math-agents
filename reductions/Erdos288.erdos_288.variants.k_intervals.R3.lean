import FormalConjectures.ErdosProblems.«288»
import Mathlib

open scoped BigOperators

namespace OMA.R_Erdos288_erdos_288_variants_k_intervals_R3

-- Credit: @bigdegenenergy.

/-- The symmetric case: every interval is the same singleton. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    (∃ a : ℕ+, ∀ j, I j = (a, a)) ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ m ∈ Set.Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n }

/-- The remaining singleton case: there are at least two different singletons. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    (∀ j, (I j).1 = (I j).2) ∧ (∃ i j, I i ≠ I j) ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ m ∈ Set.Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n }

/-- The nonempty interval case with at least one strict inequality of endpoints. -/
def H3 : Prop :=
  ∀ k : ℕ, 0 < k → Set.Finite { I : Fin k → ℕ+ × ℕ+ |
    (∀ j, (I j).1 ≤ (I j).2) ∧ (∃ j, (I j).1 < (I j).2) ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ m ∈ Set.Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n }

/-- An integral sum of `k` copies of `1/a` forces `a` to divide `k`. -/
theorem symmetric_singletons : H1 := by
  intro k hk
  classical
  refine ((Finset.Icc (1 : ℕ+) ⟨k, hk⟩).finite_toSet.image
    (fun a (_ : Fin k) => (a, a))).subset ?_
  intro I hI
  rcases hI with ⟨⟨a, ha⟩, n, hn⟩
  have hconst : I = (fun _ => (a, a)) := funext ha
  subst I
  have hs : (k : ℚ) * (a : ℚ)⁻¹ = (n : ℚ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hn
  have ha0 : (a : ℚ) ≠ 0 := by
    change ((a : ℕ) : ℚ) ≠ 0
    exact_mod_cast (Nat.ne_of_gt a.property)
  have hmul : (k : ℚ) = (a : ℚ) * (n : ℚ) := by
    rw [← hs]
    calc
      (k : ℚ) = (k : ℚ) * ((a : ℚ) * (a : ℚ)⁻¹) := by rw [mul_inv_cancel₀ ha0, mul_one]
      _ = (a : ℚ) * ((k : ℚ) * (a : ℚ)⁻¹) := by ring
  have hnat : k = (a : ℕ) * (n : ℕ) := by
    change (k : ℚ) = ((a : ℕ) : ℚ) * ((n : ℕ) : ℚ) at hmul
    exact_mod_cast hmul
  have hdvd : (a : ℕ) ∣ k := ⟨(n : ℕ), hnat⟩
  refine ⟨a, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
  · change 1 ≤ (a : ℕ)
    exact a.property
  · change (a : ℕ) ≤ k
    exact Nat.le_of_dvd hk hdvd

theorem main : H1 → H2 → H3 → type_of% @Erdos288.erdos_288.variants.k_intervals := by
  intro h₁ h₂ h₃ k
  classical
  by_cases hk : 0 < k
  · refine (((h₁ k hk).union (h₂ k hk)).union (h₃ k hk)).subset ?_
    intro I hI
    change (∀ j, (I j).1 ≤ (I j).2 ∧
      ∃ n : ℕ+, (∑ j : Fin k, ∑ m ∈ Set.Icc (I j).1 (I j).2, (m⁻¹ : ℚ)) = n) at hI
    let j₀ : Fin k := ⟨0, hk⟩
    have hle : ∀ j, (I j).1 ≤ (I j).2 := fun j => (hI j).1
    have hsum := (hI j₀).2
    by_cases hstrict : ∃ j, (I j).1 < (I j).2
    · exact Or.inr ⟨hle, hstrict, hsum⟩
    · have heq : ∀ j, (I j).1 = (I j).2 := by
        intro j
        exact (hle j).antisymm (le_of_not_gt (fun hj => hstrict ⟨j, hj⟩))
      by_cases hdiff : ∃ i j, I i ≠ I j
      · exact Or.inl (Or.inr ⟨heq, hdiff, hsum⟩)
      · refine Or.inl (Or.inl ⟨⟨(I j₀).1, ?_⟩, hsum⟩)
        intro j
        have hj : I j = I j₀ := by
          by_contra hne
          exact hdiff ⟨j, j₀, hne⟩
        exact hj.trans (Prod.ext rfl (heq j₀).symm)
  · have hz : k = 0 := Nat.eq_zero_of_not_pos hk
    subst k
    refine (Set.finite_singleton (fun _ : Fin 0 => ((1 : ℕ+), (1 : ℕ+)))).subset ?_
    intro I _
    exact Set.mem_singleton_iff.mpr (funext (fun j => Fin.elim0 j))

end OMA.R_Erdos288_erdos_288_variants_k_intervals_R3
