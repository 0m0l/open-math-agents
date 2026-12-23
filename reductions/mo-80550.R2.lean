import OMAStatements.S_mo_80550
import Mathlib

/-!
Credit: @bigdegenenergy.

Taking logarithms turns the values into secant slopes of the negative log of
Pascal's row. The consecutive differences are strictly increasing, so moving
either endpoint right strictly increases the slope. This proves H1, which
includes the equal-length case and all pairs that do not strictly nest.
H2 is the remaining integer noncoincidence for strictly nested intervals:
raise both values to the product of the lengths and clear denominators.
-/

namespace OMA.R_mo_80550_R2

open OMA.S_mo_80550 (f)
open scoped BigOperators

private lemma choose_pos_real {n k : ℕ} (hk : k ≤ n) : 0 < (n.choose k : ℝ) := by
  exact_mod_cast Nat.choose_pos hk

private lemma length_pos_real {a b : ℕ} (h : a < b) : 0 < (b : ℝ) - a :=
  sub_pos.mpr (by exact_mod_cast h)

private lemma step_log {n k : ℕ} (hk : k < n) :
    -(Real.log (n.choose (k + 1))) - -(Real.log (n.choose k)) =
      Real.log (((k : ℝ) + 1) / ((n : ℝ) - k)) := by
  have h₀ := choose_pos_real hk.le
  have h₁ := choose_pos_real (show k + 1 ≤ n by omega)
  have h₂ := length_pos_real hk
  have hrat : (n.choose k : ℝ) / n.choose (k + 1) = ((k : ℝ) + 1) / ((n : ℝ) - k) := by
    apply (div_eq_div_iff h₁.ne' h₂.ne').2
    rw [← Nat.cast_sub hk.le, ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
    exact_mod_cast (Nat.choose_succ_right_eq n k).symm.trans (mul_comm _ _)
  rw [← hrat, Real.log_div h₀.ne' h₁.ne']
  ring

private lemma step_increases (n : ℕ) :
    StrictMonoOn (fun k : ℕ => -(Real.log (n.choose (k + 1))) - -(Real.log (n.choose k)))
      (Set.Iio n) := by
  intro i hi j hj hij
  change i < n at hi
  change j < n at hj
  dsimp only
  rw [step_log hi, step_log hj]
  have hi' := length_pos_real hi
  have hj' := length_pos_real hj
  have hij' : (i : ℝ) < j := by exact_mod_cast hij
  exact (Real.log_lt_log_iff (div_pos (by positivity) hi')
    (div_pos (by positivity) hj')).2
    (div_lt_div₀ (by linarith) (by linarith) (by positivity) hj')

/-- A secant through the two outer points lies between the two consecutive secants. -/
private lemma secant_between {g : ℕ → ℝ} {n a b c : ℕ}
    (hg : StrictMonoOn (fun k : ℕ => g (k + 1) - g k) (Set.Iio n))
    (hab : a < b) (hbc : b < c) (hc : c ≤ n) :
    (g b - g a) / ((b : ℝ) - a) < (g c - g a) / ((c : ℝ) - a) ∧
    (g c - g a) / ((c : ℝ) - a) < (g c - g b) / ((c : ℝ) - b) := by
  have hb : b < n := hbc.trans_le hc
  let t := g (b + 1) - g b
  have hL : (∑ k ∈ Finset.Ico a b, (g (k + 1) - g k)) < ∑ _k ∈ Finset.Ico a b, t := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Ico.mpr hab)
    intro k hk
    have hkb := (Finset.mem_Ico.mp hk).2
    exact hg (hkb.trans hb) hb hkb
  have hR : (∑ _k ∈ Finset.Ico b c, t) ≤ ∑ k ∈ Finset.Ico b c, (g (k + 1) - g k) := by
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨hbk, hkc⟩ := Finset.mem_Ico.mp hk
    rcases hbk.eq_or_lt with rfl | hbk
    · exact le_rfl
    · exact (hg hb (hkc.trans_le hc) hbk).le
  rw [Finset.sum_Ico_sub g hab.le] at hL
  rw [Finset.sum_Ico_sub g hbc.le] at hR
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hab.le,
    Nat.cast_sub hbc.le] at hL hR
  have h₁ := length_pos_real hab
  have h₂ := length_pos_real hbc
  have h₃ := length_pos_real (hab.trans hbc)
  have h : (g b - g a) / ((b : ℝ) - a) < (g c - g b) / ((c : ℝ) - b) := by
    calc
      (g b - g a) / ((b : ℝ) - a) < t := (div_lt_iff₀ h₁).2 (by rwa [mul_comm])
      _ ≤ (g c - g b) / ((c : ℝ) - b) := (le_div_iff₀ h₂).2 (by rwa [mul_comm])
  have h' := (div_lt_div_iff₀ h₁ h₂).1 h
  exact ⟨(div_lt_div_iff₀ h₁ h₃).2 (by nlinarith only [h']),
    (div_lt_div_iff₀ h₃ h₂).2 (by nlinarith only [h'])⟩

private lemma value_pos {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) : 0 < f n (a, b) :=
  Real.rpow_pos_of_pos (div_pos (choose_pos_real ha) (choose_pos_real hb)) _

private lemma log_value {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    Real.log (f n (a, b)) =
      (-Real.log (n.choose b) - -Real.log (n.choose a)) / ((b : ℝ) - a) := by
  simp only [f, Real.log_rpow (div_pos (choose_pos_real ha) (choose_pos_real hb)),
    Real.log_div (choose_pos_real ha).ne' (choose_pos_real hb).ne']
  ring

/-- Strict comparison for distinct intervals whose endpoints are ordered in the same direction. -/
def H1 : Prop :=
  ∀ n a b c d : ℕ, a < b → b ≤ n → c < d → d ≤ n →
    a ≤ c → b ≤ d → (a < c ∨ b < d) →
    ((n.choose a : ℝ) / n.choose b) ^ (1 / ((b : ℝ) - a)) <
      ((n.choose c : ℝ) / n.choose d) ^ (1 / ((d : ℝ) - c))

/-- The remaining arithmetic case: an admissible interval strictly inside another. -/
def H2 : Prop :=
  ∀ n a b c d : ℕ, a < c → c < d → d < b → b ≤ n →
    a + b ≠ n → c + d ≠ n →
    n.choose a ^ (d - c) * n.choose d ^ (b - a) ≠
      n.choose c ^ (b - a) * n.choose b ^ (d - c)

/-- H1 holds even for intervals centered in the row. -/
theorem comparable_intervals : H1 := by
  intro n a b c d hab hb hcd hd hac hbd hstrict
  change f n (a, b) < f n (c, d)
  apply (Real.log_lt_log_iff (value_pos (hab.le.trans hb) hb) (value_pos (hcd.le.trans hd) hd)).1
  rw [log_value (hab.le.trans hb) hb, log_value (hcd.le.trans hd) hd]
  have hsec {x y z : ℕ} (hxy : x < y) (hyz : y < z) (hz : z ≤ n) :=
    secant_between (g := fun k => -Real.log (n.choose k)) (step_increases n) hxy hyz hz
  rcases hac.eq_or_lt with rfl | hac'
  · exact (hsec hab (by omega) hd).1
  rcases hbd.eq_or_lt with rfl | hbd'
  · exact (hsec hac' hcd hd).2
  · exact (hsec hab hbd' hd).1.trans (hsec hac' hcd hd).2

private lemma pow_value {n a b : ℕ} (hab : a < b) :
    f n (a, b) ^ (b - a) = (n.choose a : ℝ) / n.choose b := by
  unfold f
  dsimp only
  rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_sub hab.le,
    one_div, inv_mul_cancel₀ (length_pos_real hab).ne', Real.rpow_one]

private lemma cross_products_of_eq {n a b c d : ℕ}
    (hab : a < b) (hb : b ≤ n) (hcd : c < d) (hd : d ≤ n)
    (he : f n (a, b) = f n (c, d)) :
    n.choose a ^ (d - c) * n.choose d ^ (b - a) =
      n.choose c ^ (b - a) * n.choose b ^ (d - c) := by
  have hp : (f n (a, b) ^ (b - a)) ^ (d - c) =
      (f n (c, d) ^ (d - c)) ^ (b - a) := by
    rw [← pow_mul, ← pow_mul, he, Nat.mul_comm (b - a) (d - c)]
  rw [pow_value hab, pow_value hcd, div_pow, div_pow] at hp
  have h := (div_eq_div_iff (pow_ne_zero _ (choose_pos_real hb).ne')
    (pow_ne_zero _ (choose_pos_real hd).ne')).1 hp
  exact_mod_cast h

theorem main : H1 → H2 → type_of% @OMA.S_mo_80550.main := by
  intro h1 h2 n _ p hp q hq he
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  obtain ⟨hab, hb, hs⟩ : a < b ∧ b ≤ n ∧ a + b ≠ n := hp
  obtain ⟨hcd, hd, ht⟩ : c < d ∧ d ≤ n ∧ c + d ≠ n := hq
  rcases lt_trichotomy a c with hac | rfl | hca
  · by_cases hbd : b ≤ d
    · exact ((h1 n a b c d hab hb hcd hd hac.le hbd (Or.inl hac)).ne he).elim
    · exact (h2 n a b c d hac hcd (by omega) hb hs ht
        (cross_products_of_eq hab hb hcd hd he)).elim
  · rcases lt_trichotomy b d with hbd | rfl | hdb
    · exact ((h1 n a b a d hab hb hcd hd le_rfl hbd.le (Or.inr hbd)).ne he).elim
    · rfl
    · exact ((h1 n a d a b hcd hd hab hb le_rfl hdb.le (Or.inr hdb)).ne he.symm).elim
  · by_cases hdb : d ≤ b
    · exact ((h1 n c d a b hcd hd hab hb hca.le hdb (Or.inl hca)).ne he.symm).elim
    · exact (h2 n c d a b hca hab (by omega) hd ht hs
        (cross_products_of_eq hcd hd hab hb he.symm)).elim

end OMA.R_mo_80550_R2
