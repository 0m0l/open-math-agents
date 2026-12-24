import OMAReductions.R_arxiv_2004_06204_R1

-- Reduction arxiv-2004.06204.R1.H3.R1 of step arxiv-2004.06204.R1.H3
-- Credit: @bravehon8690

namespace OMA.R_arxiv_2004_06204_R1_H3_R1
open PowerSeries
open scoped PowerSeries.WithPiTopology

/-- Odd modulus nonvanishing, from the pole at zero of eta(3z)^64 / eta(z)^24. -/
def H1 : Prop :=
  let E (j : ℕ) := ∏' i : ℕ, ((1 : PowerSeries (ZMod 2)) - X^(j*(i+1)))
  ∀ F : PowerSeries (ZMod 2), F * E 1 ^ 3 = E 3 ^ 8 →
    ∀ m r : ℕ, Odd m → r < m → ∃ k : ℕ, k ≡ r [MOD m] ∧ coeff k F = 1

/-- One square action on the exponent of q^7 F(q^8). For modulus 16u
use a = 1 + 12u, a unit modulo 9(16u)^2. -/
def H2 : Prop :=
  let E (j : ℕ) := ∏' i : ℕ, ((1 : PowerSeries (ZMod 2)) - X^(j*(i+1)))
  ∀ F : PowerSeries (ZMod 2), F * E 1 ^ 3 = E 3 ^ 8 →
    ∀ u k : ℕ, 0 < u → coeff k F = 1 →
      ∃ j : ℕ, 8*j+7 ≡ (1+12*u)^2*(8*k+7) [MOD 16*u] ∧ coeff j F = 1

lemma rotate {u k j : ℕ}
    (h : 8*j+7 ≡ (1+12*u)^2*(8*k+7) [MOD 16*u]) :
    j ≡ k+u [MOD 2*u] := by
  have he : (1+12*u)^2*(8*k+7) =
      8*(k+u)+7 + 16*u*(12*k+10+9*u*(8*k+7)) := by ring
  rw [he, Nat.modEq_add_modulus_mul_iff, show 16*u = 8*(2*u) by ring] at h
  exact Nat.ModEq.mul_left_cancel' (by decide : (8:ℕ) ≠ 0)
    (Nat.ModEq.add_right_cancel' 7 h)

lemma halves {k r u : ℕ} (h : k ≡ r [MOD u]) :
    k ≡ r [MOD 2*u] ∨ k+u ≡ r [MOD 2*u] := by
  obtain ⟨t,ht⟩ := Nat.modEq_iff_dvd.mp h
  rcases Int.even_or_odd t with ⟨s,hs⟩ | ⟨s,hs⟩
  · left
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨s, ?_⟩
    push_cast
    rw [ht,hs]
    ring
  · right
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨s, ?_⟩
    push_cast
    rw [hs] at ht
    linear_combination ht

lemma descent (P : ℕ → Prop)
    (base : ∀ m r : ℕ, Odd m → r < m → ∃ k : ℕ, k ≡ r [MOD m] ∧ P k)
    (step : ∀ u k : ℕ, 0 < u → P k →
      ∃ j : ℕ, 8*j+7 ≡ (1+12*u)^2*(8*k+7) [MOD 16*u] ∧ P j)
    (m r : ℕ) (hm : 0 < m) : ∃ k : ℕ, k ≡ r [MOD m] ∧ P k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd m with ⟨u,hu⟩ | ho
    · rw [← two_mul] at hu
      subst m
      obtain ⟨k,hk,hP⟩ := ih u (by omega) (by omega)
      rcases halves hk with h | h
      · exact ⟨k,h,hP⟩
      · obtain ⟨j,hj,hQ⟩ := step u k (by omega) hP
        exact ⟨j,(rotate hj).trans h,hQ⟩
    · obtain ⟨k,hk,hP⟩ := base m (r%m) ho (Nat.mod_lt _ hm)
      exact ⟨k,hk.trans (by simp [Nat.ModEq]),hP⟩

theorem main : H1 → H2 → OMA.R_arxiv_2004_06204_R1.H3 := by
  intro h1 h2 F hF m r hm hr
  obtain ⟨k,hk,hP⟩ := descent (fun j => coeff j F = 1) (h1 F hF) (h2 F hF) m r hm
  have he : k%m = r := Eq.trans (show k%m = r%m from hk) (Nat.mod_eq_of_lt hr)
  refine ⟨k/m, ?_⟩
  rw [← he, Nat.div_add_mod]
  exact hP

end OMA.R_arxiv_2004_06204_R1_H3_R1
