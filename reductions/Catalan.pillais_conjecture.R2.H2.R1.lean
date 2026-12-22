import OMAReductions.R_Catalan_pillais_conjecture_R2
import Mathlib

/- Diagonal Pillai via two logarithms. The fixed coefficient ratio has
bounded height, while the other rational has height log(max x y). This
explains why a two-logarithm estimate suffices on the diagonal. Compare
the general lower bounds of Matveev, Izv. Math. 64 (2000), 1217–1269.
No theorem on linear forms in logarithms is imported here. -/
namespace OMA.R_Catalan_pillais_conjecture_R2_H2_R1

private lemma upper {A B c : ℕ} (hb : 0 < B) (hc : 0 < c) (e : A = B+c) :
    0 < Real.log ((A:ℝ)/B) ∧ Real.log ((A:ℝ)/B) * B ≤ c := by
  have bp : 0 < (B:ℝ) := by positivity
  have gt : 1 < (A:ℝ)/B := (one_lt_div bp).mpr (by exact_mod_cast (show B < A by omega))
  refine ⟨Real.log_pos gt, ?_⟩
  have h := mul_le_mul_of_nonneg_right
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans gt)) bp.le
  rw [sub_mul, div_mul_cancel₀ _ bp.ne', one_mul] at h
  rw [e, Nat.cast_add] at h ⊢
  linarith

private lemma power_compare {M p c k : ℕ} (hm : 1 < M)
    (h : M^p ≤ M^k*c + c) : p ≤ k + 2*c := by
  have pos : 0 < M^k := pow_pos (show 0 < M by omega) _
  have cb : 2*c ≤ M^(2*c) :=
    (Nat.lt_two_pow_self (n := 2*c)).le.trans (Nat.pow_le_pow_left hm _)
  have step : M^p ≤ M^(k+2*c) := by
    rw [pow_add]
    apply h.trans
    apply le_trans _ (Nat.mul_le_mul_left _ cb)
    nlinarith
  exact (pow_le_pow_iff_right₀ hm).mp step

/-- One-sided relative lower bound for two rational logarithms.
The constant may depend on the first rational only. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → a ≠ b → ∃ K : ℕ,
    ∀ x y p : ℕ, 1 < x → 1 < y → x.Coprime y → p.Prime → 2 < p →
      let L := Real.log ((a:ℝ)/b) + (p:ℝ)*Real.log ((x:ℝ)/y)
      0 < L → 1 ≤ ((max x y:ℕ):ℝ)^(K*(1+Nat.log 2 p))*L

/-- Explicit inversion of a binary logarithmic bound, uniform in both parameters. -/
def H2 : Prop :=
  ∀ p K d : ℕ, p ≤ K*(1+Nat.log 2 p)+d → p ≤ 16*(K+d+1)^2

theorem main : H1 → H2 → OMA.R_Catalan_pillais_conjecture_R2.H2 := by
  intro lower invert a b c ha hb hc hab ne
  obtain ⟨K,hK⟩ := lower a b ha hb hab ne
  refine ⟨16*(K+2*c+1)^2,?_⟩
  intro x y p hx hy cop hp lo eqn
  let M := max x y
  let k := K*(1+Nat.log 2 p)
  have bp : 0 < b*y^p := by positivity
  obtain ⟨l,u⟩ := upper bp hc eqn
  have logs : Real.log (((a*x^p:ℕ):ℝ)/(b*y^p:ℕ)) =
      Real.log ((a:ℝ)/b) + (p:ℝ)*Real.log ((x:ℝ)/y) := by
    push_cast
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring
  rw [logs] at l u
  have h := hK x y p hx hy cop hp lo l
  have bnd : b*y^p ≤ M^k*c := by
    have r : ((b*y^p:ℕ):ℝ) ≤ (M:ℝ)^k*c := by
      calc
        _ = 1*((b*y^p:ℕ):ℝ) := (one_mul _).symm
        _ ≤ _ := (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left u (by positivity))
    exact_mod_cast r
  apply invert
  apply power_compare (M := M) (hx.trans_le (le_max_left ..))
  rcases le_total x y with h | h
  · dsimp [M] at bnd ⊢
    rw [max_eq_right h] at bnd ⊢
    exact ((Nat.le_mul_of_pos_left _ hb).trans bnd).trans (Nat.le_add_right ..)
  · dsimp [M] at bnd ⊢
    rw [max_eq_left h] at bnd ⊢
    exact (Nat.le_mul_of_pos_left _ ha).trans (eqn.le.trans (Nat.add_le_add_right bnd _))

end OMA.R_Catalan_pillais_conjecture_R2_H2_R1
