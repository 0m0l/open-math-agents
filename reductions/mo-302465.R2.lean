import OMAStatements.S_mo_302465
import Mathlib

namespace OMA.R_mo_302465_R2

-- Credit: @bigdegenenergy.

/-- The two-square theorem gives two families: either the input itself passes
its prime-exponent test, or it is a square times `1 + 2*m` with `m` passing the test. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ((∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n)) ∨
      (∃ a m : ℕ, 0 < a ∧ n = a ^ 2 * (1 + 2 * m) ∧
        ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m))) →
    ∃ w x y z : ℤ, x ≠ 0 ∧ (n : ℤ) = w ^ 2 + x ^ 2 * (1 + 2 * y ^ 2 + 2 * z ^ 2)

/-- The remaining search is only on squarefree inputs outside both families.
Find a positive gap after subtracting two nonzero squares, divisible by twice
one of those squares, with a quotient passing the prime-exponent test. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Squarefree n →
    (¬ (∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n))) →
    (¬ (∃ a m : ℕ, 0 < a ∧ n = a ^ 2 * (1 + 2 * m) ∧
      ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m))) →
    ∃ w x : ℕ, 0 < w ∧ 0 < x ∧ w ^ 2 + x ^ 2 < n ∧
      2 * x ^ 2 ∣ n - (w ^ 2 + x ^ 2) ∧
      ∀ p ∈ ((n - (w ^ 2 + x ^ 2)) / (2 * x ^ 2)).primeFactors,
        p % 4 = 3 → Even (padicValNat p ((n - (w ^ 2 + x ^ 2)) / (2 * x ^ 2)))

private theorem of_offset {n w x m : ℕ} (hx : 0 < x)
    (hn : n = w ^ 2 + x ^ 2 * (1 + 2 * m))
    (hm : ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m)) :
    ∃ w x y z : ℤ, x ≠ 0 ∧ (n : ℤ) = w ^ 2 + x ^ 2 * (1 + 2 * y ^ 2 + 2 * z ^ 2) := by
  obtain ⟨y, z, hyz⟩ := Nat.eq_sq_add_sq_iff.mpr hm
  have hx' : (x : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hx)
  have hn' : (n : ℤ) = (w : ℤ) ^ 2 + (x : ℤ) ^ 2 * (1 + 2 * (m : ℤ)) := by
    exact_mod_cast hn
  have hyz' : (m : ℤ) = (y : ℤ) ^ 2 + (z : ℤ) ^ 2 := by exact_mod_cast hyz
  refine ⟨w, x, y, z, hx', ?_⟩
  rw [hn', hyz']
  ring

/-- Both arithmetic families are unconditional. -/
theorem prove_H1 : H1 := by
  intro n hn h
  rcases h with h | ⟨a, m, ha, hnm, hm⟩
  · obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_iff.mpr h
    by_cases hv : v = 0
    · subst v
      have hu : u ≠ 0 := by
        intro he
        subst u
        have h0 : n = 0 := by simpa using huv
        omega
      have hu' : (u : ℤ) ≠ 0 := by exact_mod_cast hu
      have hnu : (n : ℤ) = (u : ℤ) ^ 2 + 0 ^ 2 := by exact_mod_cast huv
      refine ⟨0, u, 0, 0, hu', ?_⟩
      simpa using hnu
    · have hv' : (v : ℤ) ≠ 0 := by exact_mod_cast hv
      have huv' : (n : ℤ) = (u : ℤ) ^ 2 + (v : ℤ) ^ 2 := by exact_mod_cast huv
      refine ⟨u, v, 0, 0, hv', ?_⟩
      simpa using huv'
  · apply of_offset (w := 0) ha _ hm
    simpa using hnm

/-- Strip off the square factor, solve the squarefree input, and then scale
both outer variables by the same positive integer. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_302465.main := by
  classical
  intro h₁ h₂ n hn
  obtain ⟨a, b, ha, hb, hab, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hrep : ∃ w x y z : ℤ, x ≠ 0 ∧
      (a : ℤ) = w ^ 2 + x ^ 2 * (1 + 2 * y ^ 2 + 2 * z ^ 2) := by
    by_cases hc : (∀ p ∈ a.primeFactors, p % 4 = 3 → Even (padicValNat p a)) ∨
        (∃ d m : ℕ, 0 < d ∧ a = d ^ 2 * (1 + 2 * m) ∧
          ∀ p ∈ m.primeFactors, p % 4 = 3 → Even (padicValNat p m))
    · exact h₁ a ha hc
    · obtain ⟨w, x, _, hx, hlt, hdvd, hm⟩ :=
        h₂ a ha hsf (fun h => hc (Or.inl h)) (fun h => hc (Or.inr h))
      let m := (a - (w ^ 2 + x ^ 2)) / (2 * x ^ 2)
      have hmul : m * (2 * x ^ 2) = a - (w ^ 2 + x ^ 2) := Nat.div_mul_cancel hdvd
      have heq : a = w ^ 2 + x ^ 2 * (1 + 2 * m) := by
        calc
          a = (a - (w ^ 2 + x ^ 2)) + (w ^ 2 + x ^ 2) := (Nat.sub_add_cancel hlt.le).symm
          _ = m * (2 * x ^ 2) + (w ^ 2 + x ^ 2) := by rw [hmul]
          _ = w ^ 2 + x ^ 2 * (1 + 2 * m) := by ring
      exact of_offset hx heq hm
  obtain ⟨w, x, y, z, hx, hsq⟩ := hrep
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have hab' : (b : ℤ) ^ 2 * (a : ℤ) = (n : ℤ) := by exact_mod_cast hab
  refine ⟨(b : ℤ) * w, (b : ℤ) * x, y, z, mul_ne_zero hb' hx, ?_⟩
  rw [← hab', hsq]
  ring

end OMA.R_mo_302465_R2
