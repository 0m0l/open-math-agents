import OMAStatements.S_mo_181736
import Mathlib

open OMA.S_mo_181736 Polynomial

namespace MO181736

variable {G A : Type*} [Ring A] [Algebra ℝ A]

lemma coeff_psi (n : ℕ) (φ : ℕ → G → A) (u : G) {k : ℕ} (hk : k ≤ n) :
    (psi n φ u).coeff k = ((k.factorial : ℝ))⁻¹ • φ k u := by
  simp only [psi, finset_sum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exfalso; apply h; simp; omega

lemma coeff_mul_psi (n : ℕ) (φ : ℕ → G → A) (a b : G) {k : ℕ} (hk : k ≤ n) :
    (psi n φ a * psi n φ b).coeff k =
      ((k.factorial : ℝ))⁻¹ • ∑ l ∈ Finset.range (k + 1),
        ((k.choose l : ℕ) : ℝ) • (φ l a * φ (k - l) b) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Finset.mem_range] at hl
  rw [coeff_psi n φ a (by omega), coeff_psi n φ b (by omega), smul_mul_smul_comm, smul_smul]
  congr 1
  have h := Nat.choose_mul_factorial_mul_factorial (show l ≤ k by omega)
  have h1 : (l.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((k - l).factorial : ℝ) ≠ 0 := by positivity
  have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
  have hr : ((k.choose l : ℕ) : ℝ) * l.factorial * (k - l).factorial = k.factorial := by
    exact_mod_cast h
  field_simp
  linarith [hr]

lemma smul_cancel {c : ℝ} (hc : c ≠ 0) {x y : A} : c • x = c • y ↔ x = y := by
  constructor
  · intro h
    have := congrArg (fun z => c⁻¹ • z) h
    simpa [smul_smul, inv_mul_cancel₀ hc] using this
  · rintro rfl; rfl

end MO181736

open MO181736

theorem OMA.solution : type_of% @OMA.S_mo_181736.main := by
  intro G A _ _ _ n φ
  have hf : ∀ k : ℕ, ((k.factorial : ℝ))⁻¹ ≠ 0 := fun k => inv_ne_zero (by positivity)
  apply and_congr
  · apply forall_congr'; intro k; apply forall_congr'; intro hk
    rw [coeff_psi n φ 1 hk, coeff_one]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · rw [if_neg (by omega), smul_eq_zero]
      simp [hf k]
  · apply forall_congr'; intro k; apply forall_congr'; intro hk
    apply forall_congr'; intro a; apply forall_congr'; intro b
    rw [coeff_psi n φ (a * b) hk, coeff_mul_psi n φ a b hk, smul_cancel (hf k)]
