import OMAReductions.R_oeis_a275386_R3
import Mathlib

-- Credit: @pankajarm. Divergence for every translated decimal residue class.
open OMA.S_oeis_a275386 Filter ArithmeticFunction ArithmeticFunction.vonMangoldt
-- Adapted from @brendan-sherrin's PR #277264, including the weight comparison.
-- Here the prime progression has an arbitrary decimal shift c preceding m.
private lemma digit_coprime (m : ℕ) (h2 : m % 2 = 1) (h5 : m % 10 ≠ 5) : m.Coprime 10 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec 10 m]
  have h : m % 10 = 1 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 9 := by omega
  rcases h with h|h|h|h <;> rw [h] <;> decide

private lemma compare_weight {x p : ℕ} (q : ℕ) (r : ZMod q)
    (hp : p.Prime) (hx : 0 < x) (lo : x ≤ p) (hi : p ≤ x*x) :
    ‖residueClass r p / (p : ℝ)‖ ≤ 2 * (Real.log x / x) := by
  have pos : 0 < (x : ℝ) := by exact_mod_cast hx
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have nn := residueClass_nonneg r p
  rw [Real.norm_of_nonneg (div_nonneg nn pp.le), ← mul_div_assoc]
  refine (div_le_div_of_nonneg_left nn pos (by exact_mod_cast lo)).trans ?_
  apply div_le_div_of_nonneg_right _ pos.le
  refine (residueClass_le r p).trans ?_
  rw [vonMangoldt_apply_prime hp]
  have h := Real.log_le_log pp (show (p : ℝ) ≤ x * (x : ℝ) by exact_mod_cast hi)
  rwa [Real.log_mul pos.ne' pos.ne', ← two_mul] at h

theorem OMA.solution : OMA.R_oeis_a275386_R3.H3 := by
  intro m d c h2 h5 hc hsum
  let D := 10 ^ (Nat.digits 10 m).length
  let Q := 10^d * D
  let A := m + c * D
  let P := fun k : ℕ => A + Q * k
  let X := fun k : ℕ => m + c + 10^d * k
  have hm : 0 < m := by omega
  have hd : m < D := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have hD : 0 < D := by omega
  have hq : 0 < Q := by unfold Q; positivity
  have ha : A < Q := by
    have h := Nat.mul_le_mul_right D (show c.succ ≤ 10^d from hc)
    rw [Nat.succ_mul] at h
    unfold A Q
    omega
  let _ : NeZero Q := ⟨hq.ne'⟩
  have hcop : A.Coprime D := by
    rw [show A = m + c * D from rfl, Nat.coprime_add_mul_right_left]
    exact (digit_coprime m h2 h5).pow_right _
  have hlen := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero (b := 10) |>.mpr hm.ne')
  have hc10 : A.Coprime 10 :=
    hcop.of_dvd_right (dvd_pow (dvd_refl _) hlen.ne')
  have unit : IsUnit (A : ZMod Q) :=
    (ZMod.isUnit_iff_coprime A Q).mpr ((hc10.pow_right _).mul_right hcop)
  have injP : Function.Injective P := fun _ _ eq =>
    mul_left_cancel₀ hq.ne' (Nat.add_left_cancel eq)
  apply not_summable_residueClass_prime_div unit
  refine (injP.summable_iff ?_).mp ?_
  · intro n hn
    have ne : (n : ZMod Q) ≠ (A : ZMod Q) := by
      intro eq
      have h : n % Q = A % Q := (ZMod.natCast_eq_natCast_iff n A Q).mp eq
      rw [Nat.mod_eq_of_lt ha] at h
      have e := Nat.mod_add_div n Q
      rw [h] at e
      exact hn ⟨n/Q,e⟩
    simp [residueClass, Set.indicator, ne]
  refine Summable.of_norm_bounded_eventually (hsum.mul_left (2 : ℝ)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop D] with k hk
  change ‖(if (P k).Prime then residueClass (A : ZMod Q) (P k) else 0) / (P k : ℝ)‖ ≤
    2 * (if (cat (X k - m) m).Prime then Real.log (X k : ℝ) / X k else 0)
  have hx : X k - m = c + 10^d * k := by unfold X; omega
  have he : cat (X k-m) m = P k := by rw [hx]; unfold cat P A Q D; ring
  rw [he]
  by_cases hp : (P k).Prime
  · rw [if_pos hp, if_pos hp]
    have px : 0 < X k := by unfold X; omega
    have low : X k ≤ P k := by
      rw [← he, cat, hx]
      change _ ≤ (c + 10^d * k) * D + m
      have h := Nat.le_mul_of_pos_right (c + 10^d*k) hD
      unfold X
      omega
    have high : P k ≤ X k * X k := by
      have h : k ≤ 10^d * k := Nat.le_mul_of_pos_left _ (by positivity)
      refine le_trans (b := X k * D) ?_ (Nat.mul_le_mul_left _ (by unfold X; omega))
      unfold X P A Q
      linarith only [Nat.le_mul_of_pos_right m hD]
    exact compare_weight Q _ hp px low high
  · simp [hp]
