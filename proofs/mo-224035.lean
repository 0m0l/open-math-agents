import OMAStatements.S_mo_224035
import Mathlib

-- Problem: mo-224035
-- Upstream: https://mathoverflow.net/questions/224035
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux224035
open OMA.S_mo_224035

lemma card_le (p : ℕ) [Fact p.Prime] {k : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin k) (ZMod p))
    (n : ℕ) (hn : n ≠ 0) : ptCount p f n ≤ (p ^ n) ^ k := by
  unfold ptCount
  have hc := GaloisField.card p n hn
  have : Finite (GaloisField p n) := Nat.finite_of_card_ne_zero (by
    rw [hc]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  calc _ ≤ Nat.card (Fin k → GaloisField p n) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = _ := by rw [Nat.card_fun, GaloisField.card p n hn, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma root_sum (r : ℕ) (hr : 0 < r) (m : ℕ) :
    ∑ j ∈ Finset.range r, (Complex.exp (-(2 * Real.pi * Complex.I / r)) ^ m) ^ j =
      if r ∣ m then (r : ℂ) else 0 := by
  have hprim : IsPrimitiveRoot (Complex.exp (-(2 * Real.pi * Complex.I / r))) r := by
    have := (Complex.isPrimitiveRoot_exp r hr.ne').inv
    rwa [← Complex.exp_neg] at this
  split_ifs with h
  · have : Complex.exp (-(2 * Real.pi * Complex.I / r)) ^ m = 1 := (hprim.pow_eq_one_iff_dvd m).2 h
    simp [this]
  · have h1 : Complex.exp (-(2 * Real.pi * Complex.I / r)) ^ m ≠ 1 :=
      fun h' => h ((hprim.pow_eq_one_iff_dvd m).1 h')
    have h2 : (Complex.exp (-(2 * Real.pi * Complex.I / r)) ^ m) ^ r = 1 := by
      rw [← pow_mul, mul_comm m r, pow_mul, hprim.pow_eq_one, one_pow]
    have := geom_sum_mul (Complex.exp (-(2 * Real.pi * Complex.I / r)) ^ m) r
    rw [h2, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)

lemma cpow_split (p : ℕ) (hp : 1 < p) (r : ℕ) (hr : 0 < r) (s : ℂ) (j n : ℕ) :
    (p : ℂ) ^ (-((s + 2 * Real.pi * Complex.I * j / (r * Real.log p)) * (n + 1))) =
    (p : ℂ) ^ (-(s * (n + 1))) * (Complex.exp (-(2 * Real.pi * Complex.I / r)) ^ (n + 1)) ^ j := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hL : (Real.log p : ℂ) ≠ 0 := by
    have : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
    exact_mod_cast this.ne'
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [Complex.cpow_def_of_ne_zero hp0, Complex.cpow_def_of_ne_zero hp0, ← Complex.natCast_log,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  rw [Complex.natCast_log] at hL
  congr 1
  push_cast
  field_simp
  ring

lemma summ (p : ℕ) [Fact p.Prime] {k : ℕ} {ι : Type} (f : ι → MvPolynomial (Fin k) (ZMod p))
    (s : ℂ) (hs : (k : ℝ) < s.re) :
    Summable (fun n : ℕ => ‖(ptCount p f (n + 1) : ℂ) / (n + 1) * (p : ℂ) ^ (-(s * (n + 1)))‖) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpR : (1:ℝ) < p := by exact_mod_cast hp
  have hp0 : (0:ℝ) < p := by linarith
  have hx1 : (p:ℝ) ^ ((k:ℝ) - s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hpR (by linarith)
  have hx0 : 0 ≤ (p:ℝ) ^ ((k:ℝ) - s.re) := (Real.rpow_pos_of_pos hp0 _).le
  have hg := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hx0 hx1)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (by omega)]
  have hre : (-(s * ((n:ℂ) + 1))).re = -(s.re * (n+1)) := by simp
  rw [hre]
  have h1 : ‖(n:ℂ) + 1‖ = (n:ℝ) + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast]; push_cast; rfl
  rw [h1]
  have hN : (ptCount p f (n+1) : ℝ) ≤ (p:ℝ)^((k:ℝ) * (n+1)) := by
    have := card_le p f (n+1) (Nat.succ_ne_zero n)
    have h2 : (ptCount p f (n+1) : ℝ) ≤ (((p^(n+1))^k : ℕ) : ℝ) := by exact_mod_cast this
    refine h2.trans (le_of_eq ?_)
    rw [← pow_mul, Nat.cast_pow, ← Real.rpow_natCast]; congr 1; push_cast; ring
  have hE : ((p:ℝ) ^ ((k:ℝ) - s.re)) ^ (n+1) =
      (p:ℝ)^((k:ℝ) * (n+1)) * (p:ℝ)^(-(s.re * (n+1))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]; congr 1; push_cast; ring
  rw [hE]
  have hq : 0 ≤ (p:ℝ)^(-(s.re * (n+1))) := (Real.rpow_pos_of_pos hp0 _).le
  refine mul_le_mul_of_nonneg_right ?_ hq
  refine le_trans ?_ hN
  have : (1:ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
  exact div_le_self (Nat.cast_nonneg _) this

end OMA.Aux224035

open OMA.S_mo_224035 OMA.Aux224035 in
theorem OMA.solution : type_of% @OMA.S_mo_224035.main := by
  intro p _ r hr k ι f s hs
  rw [← Complex.exp_sum]
  congr 1
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℂ, b = fun n : ℕ =>
      (ptCount p f (n + 1) : ℂ) / (n + 1) * (p : ℂ) ^ (-(s * (n + 1))) := ⟨_, rfl⟩
  have hbs : Summable (fun n => ‖b n‖) := by rw [hb]; exact summ p f s hs
  have hη : ‖Complex.exp (-(2 * Real.pi * Complex.I / r))‖ = 1 := by
    refine Complex.norm_eq_one_of_pow_eq_one (n := r) ?_ hr.ne'
    have h := (Complex.isPrimitiveRoot_exp r hr.ne').inv
    rw [← Complex.exp_neg] at h
    exact h.pow_eq_one
  have hterm : ∀ j n : ℕ, (ptCount p f (n + 1) : ℂ) / (n + 1) *
      ((p : ℂ) ^ (-((s + 2 * Real.pi * Complex.I * j / (r * Real.log p)) * (n + 1)))) =
      b n * (Complex.exp (-(2 * Real.pi * Complex.I / r)) ^ (n + 1)) ^ j := by
    intro j n; rw [cpow_split p hp r hr s j n, hb]; ring
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum]
  · simp_rw [← Finset.mul_sum, root_sum r hr]
    have hinj : Function.Injective (fun m : ℕ => r * (m + 1) - 1) := by
      intro a c h
      simp only at h
      have h1 : 1 ≤ r * (a+1) := Nat.mul_pos hr (Nat.succ_pos _)
      have h2 : 1 ≤ r * (c+1) := Nat.mul_pos hr (Nat.succ_pos _)
      have h3 : r * (a+1) = r * (c+1) := by omega
      have := Nat.eq_of_mul_eq_mul_left hr h3
      omega
    rw [← hinj.tsum_eq (f := fun n => b n * if r ∣ n + 1 then (r : ℂ) else 0)]
    · refine tsum_congr fun m => ?_
      have h1 : r * (m+1) - 1 + 1 = r * (m+1) := Nat.sub_add_cancel (Nat.mul_pos hr (Nat.succ_pos _))
      have h3 : (((r * (m + 1) - 1 : ℕ) : ℂ) + 1) = (r : ℂ) * (m + 1) := by
        have := congrArg (Nat.cast : ℕ → ℂ) h1
        push_cast at this
        exact this
      have h4 : ((p ^ r : ℕ) : ℂ) ^ (-(s * (m + 1))) = (p : ℂ) ^ (-(s * (r * (m + 1)))) := by
        rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]; congr 1; ring
      have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
      have hm0 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      simp only [hb]
      rw [if_pos (by rw [h1]; exact dvd_mul_right _ _), h1, h3, h4]
      field_simp
    · intro n hn
      by_cases hd : r ∣ n + 1
      · obtain ⟨c, hc⟩ := hd
        have hc0 : c ≠ 0 := by rintro rfl; simp at hc
        refine ⟨c - 1, ?_⟩
        have : c - 1 + 1 = c := Nat.sub_add_cancel (Nat.pos_of_ne_zero hc0)
        simp only [this]
        omega
      · exact absurd (by simp [hd]) hn
  · intro j _
    refine Summable.of_norm_bounded hbs (fun n => ?_)
    rw [norm_mul, norm_pow, norm_pow, hη, one_pow, one_pow, mul_one]
