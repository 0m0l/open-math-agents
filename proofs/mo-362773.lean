import OMAStatements.S_mo_362773
import Mathlib

open Polynomial
open scoped nonZeroDivisors

namespace OMA.P_mo_362773

open OMA.S_mo_362773

private theorem powers_injective (a : ℂ) (ha : a ≠ 0)
    (ht : ∀ k : ℕ, 0 < k → a ^ k ≠ 1) :
    Function.Injective (fun k : ℕ => a ^ k) := by
  intro i j he
  change a ^ i = a ^ j at he
  wlog hij : i ≤ j generalizing i j
  · exact (this he.symm (le_of_not_ge hij)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  by_contra hne
  have hk : 0 < k := by omega
  have hcancel : a ^ i * a ^ k = a ^ i * 1 := by
    rw [← pow_add, ← he, mul_one]
  exact ht k hk (mul_left_cancel₀ (pow_ne_zero _ ha) hcancel)

private theorem difference_ne_zero {m : ℕ} (hm : 0 < m) (ho : Odd m)
    (f : ℚ[X]) (n : ℕ) {ζ w : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (hunit : ‖aeval ζ f‖ = 1)
    (ht : ∀ k : ℕ, 0 < k → (aeval ζ f) ^ k ≠ 1)
    (hw : IsPrimitiveRoot w m) : difference f n w ≠ 0 := by
  intro he
  let q : ℚ[X] := f ^ ((2 : ℕ) ^ (n + 1)) -
    (f.comp (X ^ 2)) ^ ((2 : ℕ) ^ n)
  have hq (z : ℂ) : aeval z q = difference f n z := by
    simp [q, difference, aeval_comp]
  letI : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  have hdvd : cyclotomic m ℚ ∣ q := by
    rw [hw.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hm)]
    exact minpoly.dvd ℚ w ((hq w).trans he)
  have hsquare (z : ℂ) (hz : IsPrimitiveRoot z m) :
      (aeval (z ^ 2) f) ^ ((2 : ℕ) ^ n) = ((aeval z f) ^ ((2 : ℕ) ^ n)) ^ 2 := by
    have hzero : aeval z (cyclotomic m ℚ) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def]
      exact hz.isRoot_cyclotomic hm
    have hzq : aeval z q = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hzero
    rw [hq, difference, sub_eq_zero, pow_succ (2 : ℕ) n, pow_mul] at hzq
    exact hzq.symm
  have hprim (j : ℕ) : IsPrimitiveRoot (ζ ^ ((2 : ℕ) ^ j)) m :=
    hζ.pow_of_coprime _ (ho.coprime_two_left.pow_left j)
  have horbit (j : ℕ) :
      (aeval (ζ ^ ((2 : ℕ) ^ j)) f) ^ ((2 : ℕ) ^ n) =
        (aeval ζ f) ^ ((2 : ℕ) ^ n * (2 : ℕ) ^ j) := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ (2 : ℕ) j, pow_mul ζ, hsquare _ (hprim j), ih, ← pow_mul,
          Nat.mul_assoc]
  let orbit (j : ℕ) : primitiveRoots m ℂ :=
    ⟨ζ ^ ((2 : ℕ) ^ j), (mem_primitiveRoots hm).mpr (hprim j)⟩
  obtain ⟨i, j, hij, horb⟩ := Finite.exists_ne_map_eq_of_infinite orbit
  have heq : ζ ^ ((2 : ℕ) ^ i) = ζ ^ ((2 : ℕ) ^ j) := congrArg Subtype.val horb
  have ha : aeval ζ f ≠ 0 := by
    intro h
    rw [h, norm_zero] at hunit
    exact zero_ne_one hunit
  have hval := congrArg (fun z : ℂ => (aeval z f) ^ ((2 : ℕ) ^ n)) heq
  change (aeval (ζ ^ ((2 : ℕ) ^ i)) f) ^ ((2 : ℕ) ^ n) =
    (aeval (ζ ^ ((2 : ℕ) ^ j)) f) ^ ((2 : ℕ) ^ n) at hval
  rw [horbit, horbit] at hval
  have hindex := powers_injective (aeval ζ f) ha ht hval
  exact hij (Nat.pow_right_injective (by decide : 1 < (2 : ℕ))
    (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ n) hindex))

private theorem product_eq_integer (m : ℕ) (hm : 0 < m) (h : ℤ[X]) :
    ∃ a : ℤ, (a : ℂ) = ∏ z ∈ primitiveRoots m ℂ, aeval z h := by
  classical
  letI : NeZero (m : ℂ) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  refine ⟨resultant (cyclotomic m ℤ) h m.totient h.natDegree, ?_⟩
  change (Int.castRingHom ℂ) _ = _
  rw [← resultant_map_map, map_cyclotomic]
  have hp := resultant_eq_prod_eval (cyclotomic m ℂ) (h.map (Int.castRingHom ℂ))
    h.natDegree natDegree_map_le (IsAlgClosed.splits _)
  rw [natDegree_cyclotomic, (cyclotomic.monic m ℂ).leadingCoeff, one_pow, one_mul,
    cyclotomic.roots_eq_primitiveRoots_val] at hp
  simpa only [Finset.prod_eq_multiset_prod, aeval_def, eval₂_eq_eval_map,
    algebraMap_int_eq] using hp

private theorem one_le_abs_int {a : ℤ} (ha : a ≠ 0) : (1 : ℝ) ≤ |(a : ℝ)| := by
  rw [← Int.cast_abs]
  have hi : (1 : ℤ) ≤ |a| := by
    rcases le_or_gt 0 a with h | h
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_neg h]
      omega
  exact_mod_cast hi

theorem bound {m : ℕ} (hm : 0 < m) (ho : Odd m) (f : ℚ[X]) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (hunit : ‖aeval ζ f‖ = 1)
    (ht : ∀ k : ℕ, 0 < k → (aeval ζ f) ^ k ≠ 1) :
    ∃ (d : ℤ) (g : ℤ[X]), d ≠ 0 ∧
      g.map (algebraMap ℤ ℚ) = C (d : ℚ) * f ∧
      ∀ n : ℕ, 0 < rootProduct m f n ∧
        normalizedLog m f n ≤ 2 * Real.log |(d : ℝ)| + Real.log 2 := by
  classical
  let g := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  obtain ⟨d, hd, hdg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hg : g.map (algebraMap ℤ ℚ) = C (d : ℚ) * f := by
    rw [← smul_eq_C_mul, Int.cast_smul_eq_zsmul]
    exact hdg
  have hval (z : ℂ) : aeval z g = (d : ℂ) * aeval z f := by
    rw [aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℤ ℚ ℂ).symm,
      hg, map_mul, aeval_C]
    congr 1
  refine ⟨d, g, hd0, hg, ?_⟩
  intro n
  have hP : 0 < rootProduct m f n := by
    refine Finset.prod_pos fun z hz => norm_pos_iff.mpr ?_
    exact difference_ne_zero hm ho f n hζ hunit ht ((mem_primitiveRoots hm).mp hz)
  refine ⟨hP, ?_⟩
  let e := (2 : ℕ) ^ n
  let B := (2 : ℕ) ^ (n + 1)
  have heB : e + e = B := by
    simp [B, e, pow_succ, Nat.mul_two]
  let h : ℤ[X] := g ^ B - C (d ^ e) * (g.comp (X ^ 2)) ^ e
  have heval (z : ℂ) : aeval z h = (d : ℂ) ^ B * difference f n z := by
    calc
      aeval z h =
          ((d : ℂ) * aeval z f) ^ B - (d : ℂ) ^ e *
            ((d : ℂ) * aeval (z ^ 2) f) ^ e := by
        simp [h, aeval_comp, hval]
      _ = (d : ℂ) ^ B * difference f n z := by
        simp only [mul_pow, ← mul_assoc, ← pow_add, heB, difference, mul_sub] <;> rfl
  obtain ⟨a, ha⟩ := product_eq_integer m hm h
  have haeq : ‖(a : ℂ)‖ = |(d : ℝ)| ^ (B * m.totient) * rootProduct m f n := by
    rw [ha, norm_prod]
    simp_rw [heval, norm_mul, norm_pow, Complex.norm_intCast, Finset.prod_mul_distrib,
      Finset.prod_const, hζ.card_primitiveRoots, ← pow_mul, rootProduct]
  have hdpos : 0 < |(d : ℝ)| := zero_lt_one.trans_le (one_le_abs_int hd0)
  have ha0 : a ≠ 0 := by
    intro haz
    rw [haz, Int.cast_zero, norm_zero] at haeq
    exact (ne_of_gt (mul_pos (pow_pos hdpos _) hP)) haeq.symm
  have hone : (1 : ℝ) ≤ |(d : ℝ)| ^ (B * m.totient) * rootProduct m f n := by
    rw [← haeq, Complex.norm_intCast]
    exact one_le_abs_int ha0
  have hlog := Real.log_le_log zero_lt_one hone
  rw [Real.log_one, Real.log_mul (pow_ne_zero _ hdpos.ne') hP.ne', Real.log_pow] at hlog
  have hphi : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hBreal : (B : ℝ) = 2 * (2 : ℝ) ^ n := by
    simp [B, pow_succ, mul_comm]
  have hlower : -(2 * (2 : ℝ) ^ n * Real.log |(d : ℝ)|) ≤
      Real.log (rootProduct m f n) / (m.totient : ℝ) := by
    apply (le_div_iff₀ hphi).2
    rw [Nat.cast_mul, hBreal] at hlog
    nlinarith only [hlog]
  have hnle : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
  have hterm := mul_le_mul_of_nonneg_right hnle (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  unfold normalizedLog
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).2
  nlinarith only [hterm, hlower]

end OMA.P_mo_362773

theorem OMA.solution : type_of% @OMA.S_mo_362773.main := by
  intro m hm ho f _ ζ hζ hunit ht
  exact OMA.P_mo_362773.bound hm ho f hζ hunit ht
