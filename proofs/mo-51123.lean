import OMAStatements.S_mo_51123
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

open OMA.S_mo_51123

namespace OMA.P_mo_51123

open scoped BigOperators
open Filter Topology

lemma nonPole_ne_zero {p : ℕ} {b : Fin (p - 1) → ℂ} (hb : NonPole b) (j : Fin (p - 1)) :
    b j ≠ 0 := by
  simpa using hb j 0

lemma nonPole_shiftTail {p : ℕ} {b : Fin (p - 1) → ℂ} (hb : NonPole b)
    (k : Fin (p - 1)) : NonPole (shiftTail k b) := by
  intro j n
  dsimp [shiftTail]
  split_ifs
  · simpa [add_assoc, Nat.cast_add, add_comm (1 : ℂ)] using hb j (n + 1)
  · exact hb j n

lemma nonPole_prod_ne_zero {p : ℕ} {b : Fin (p - 1) → ℂ} (hb : NonPole b)
    (k : Fin (p - 1)) :
    (∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j _
  split_ifs
  · exact nonPole_ne_zero hb j
  · exact one_ne_zero

lemma nonPole_prod_add_nat_ne_zero {p : ℕ} {b : Fin (p - 1) → ℂ} (hb : NonPole b)
    (n : ℕ) : (∏ j : Fin (p - 1), (b j + (n : ℂ))) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j _
  exact hb j n

lemma excess_shiftTail {p : ℕ} (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ)
    (k : Fin (p - 1)) :
    excess a (shiftTail k b) = excess a b + ((p - 1 - k.val : ℕ) : ℂ) ∧
      1 ≤ (p - 1 - k.val : ℕ) := by
  have hk : k.val < p - 1 := k.isLt
  refine ⟨?_, Nat.sub_pos_of_lt hk⟩
  unfold excess shiftTail
  have hsum : (∑ j : Fin (p - 1), if k ≤ j then b j + 1 else b j) =
      (∑ j : Fin (p - 1), b j) + ((p - 1 - k.val : ℕ) : ℂ) := by
    have hsplit : (∑ j : Fin (p - 1), if k ≤ j then b j + 1 else b j) =
        (∑ j : Fin (p - 1), (b j + if k ≤ j then (1 : ℂ) else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_filter (p := fun j : Fin (p - 1) => k ≤ j) (f := fun _ => (1 : ℂ))]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun j : Fin (p - 1) => k ≤ j)).card = p - 1 - k.val := by
      have h1 : (Finset.univ.filter (fun j : Fin (p - 1) => k ≤ j)) =
          Finset.Ici k := by
        ext j
        simp
      rw [h1, Fin.card_Ici]
    rw [hcard]
  rw [hsum]
  ring

lemma hypTerm_succ {p : ℕ} {a : Fin p → ℂ} {b : Fin (p - 1) → ℂ} (hb : NonPole b)
    (n : ℕ) :
    hypTerm a b (n + 1) =
      hypTerm a b n * ((∏ i : Fin p, (a i + (n : ℂ))) /
        ((∏ j : Fin (p - 1), (b j + (n : ℂ))) * ((n : ℂ) + 1))) := by
  unfold hypTerm
  simp only [pochhammer, Finset.prod_mul_distrib, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hden1 : (∏ j : Fin (p - 1), (b j + (n : ℂ))) ≠ 0 :=
    nonPole_prod_add_nat_ne_zero hb n
  have hden2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hden1, hden2]

lemma hasDerivAt_norm_one_add_mul (z : ℂ) :
    HasDerivAt (fun x : ℝ => ‖(1 : ℂ) + z * (x : ℂ)‖) z.re 0 := by
  have h1 : HasDerivAt (fun x : ℝ => (1 + z.re * x) ^ 2 + (z.im * x) ^ 2) (2 * z.re) 0 := by
    have ha : HasDerivAt (fun x : ℝ => 1 + z.re * x) z.re 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul z.re).const_add 1
    have hb : HasDerivAt (fun x : ℝ => z.im * x) z.im 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul z.im
    have hsq : (fun x : ℝ => (1 + z.re * x) ^ 2 + (z.im * x) ^ 2) =
        fun x : ℝ => (1 + z.re * x) * (1 + z.re * x) + (z.im * x) * (z.im * x) := by
      ext x
      ring
    rw [hsq, show (2 * z.re) = z.re * (1 + z.re * 0) + (1 + z.re * 0) * z.re +
        (z.im * (z.im * 0) + (z.im * 0) * z.im) by ring]
    exact (ha.fun_mul ha).fun_add (hb.fun_mul hb)
  have hval : (1 + z.re * (0 : ℝ)) ^ 2 + (z.im * (0 : ℝ)) ^ 2 ≠ 0 := by norm_num
  have hsqrt := h1.sqrt hval
  have heq : (fun x : ℝ => ‖(1 : ℂ) + z * (x : ℂ)‖) =
      fun x : ℝ => √((1 + z.re * x) ^ 2 + (z.im * x) ^ 2) := by
    ext x
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add]
    congr 1
    ring
  rw [heq]
  convert hsqrt using 1
  norm_num

lemma hypTerm_eventually_ratio {p : ℕ} (hp : 1 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < (excess a b).re) :
    ∀ᶠ n : ℕ in atTop,
      (∏ i : Fin p, ‖(1 : ℂ) + a i / (n : ℂ)‖) * (1 + 1 / (n : ℝ)) ^ δ ≤
        ∏ j : Fin (p - 1), ‖(1 : ℂ) + b j / (n : ℂ)‖ := by
  let f : ℝ → ℝ := fun x =>
    (∏ i : Fin p, ‖(1 : ℂ) + a i * (x : ℂ)‖) * (1 + x) ^ δ -
      ∏ j : Fin (p - 1), ‖(1 : ℂ) + b j * (x : ℂ)‖
  have hf_a : HasDerivAt (fun x : ℝ => ∏ i : Fin p, ‖(1 : ℂ) + a i * (x : ℂ)‖)
      (∑ i : Fin p, (a i).re) 0 := by
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin p)))
      (fun i _ => hasDerivAt_norm_one_add_mul (a i))
  have hf_b : HasDerivAt (fun x : ℝ => ∏ j : Fin (p - 1), ‖(1 : ℂ) + b j * (x : ℂ)‖)
      (∑ j : Fin (p - 1), (b j).re) 0 := by
    simpa [smul_eq_mul] using HasDerivAt.fun_finsetProd
      (u := (Finset.univ : Finset (Fin (p - 1))))
      (fun j _ => hasDerivAt_norm_one_add_mul (b j))
  have hf_pow : HasDerivAt (fun x : ℝ => (1 + x) ^ δ) δ 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := δ) (Or.inl (by norm_num))
    rw [id_eq, add_zero, one_mul, Real.one_rpow, mul_one] at h
    exact h
  have hf_deriv : HasDerivAt f ((∑ i : Fin p, (a i).re) + δ - ∑ j : Fin (p - 1), (b j).re) 0 := by
    have hmul := hf_a.mul hf_pow
    simp only [mul_zero, add_zero, Complex.ofReal_zero, norm_one, Finset.prod_const_one,
      Real.one_rpow, one_mul, mul_one] at hmul
    exact hmul.sub hf_b
  have hneg : (∑ i : Fin p, (a i).re) + δ - ∑ j : Fin (p - 1), (b j).re < 0 := by
    have hex : (excess a b).re = (∑ j : Fin (p - 1), (b j).re) - ∑ i : Fin p, (a i).re := by
      simp [excess]
    linarith
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf_deriv
  have hneg_ev : ∀ᶠ x in 𝓝[≠] (0 : ℝ), slope f 0 x < 0 :=
    hslope.eventually (gt_mem_nhds hneg)
  have hx_tend : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity
  have hfx_ev := hx_tend.eventually hneg_ev
  filter_upwards [hfx_ev, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  rw [slope_def_field, sub_zero] at hn
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, sub_zero, div_neg_iff] at hn
  have hfn_neg : f (1 / (n : ℝ)) ≤ 0 := by
    rcases hn with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · exact h1.le
  dsimp [f] at hfn_neg
  have heq1 : ∀ z : ℂ, z / (n : ℂ) = z * (((1 / (n : ℝ)) : ℝ) : ℂ) := by
    intro z
    simp [div_eq_mul_inv]
  simpa only [heq1, sub_nonpos] using hfn_neg

lemma hypTerm_norm_bound {p : ℕ} (hp : 1 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ)
    (hb : NonPole b) (hs : 0 < (excess a b).re) :
    ∃ (δ : ℝ) (N : ℕ) (C : ℝ),
      0 < δ ∧ 1 ≤ N ∧ 0 ≤ C ∧
        ∀ n : ℕ, N ≤ n → ‖hypTerm a b n‖ ≤ C * (n : ℝ) ^ (-(1 + δ)) := by
  let δ : ℝ := min ((excess a b).re / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ : δ < (excess a b).re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hev := hypTerm_eventually_ratio hp a b hδ0 hδ
  rw [eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right _ _
  have hstep : ∀ n : ℕ, N ≤ n →
      ‖hypTerm a b (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (1 + δ) ≤
        ‖hypTerm a b n‖ * (n : ℝ) ^ (1 + δ) := by
    intro n hn
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hnpos_nat : 1 ≤ n := le_trans hN1 hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnsucc_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hratio := hN₀ n hn0
    rw [hypTerm_succ hb n, norm_mul, norm_div, norm_mul]
    simp only [Complex.norm_prod]
    have hden_pos : 0 < (∏ j : Fin (p - 1), ‖b j + (n : ℂ)‖) * ‖(n : ℂ) + 1‖ := by
      refine mul_pos (Finset.prod_pos fun j _ => ?_) ?_
      · exact norm_pos_iff.mpr (hb j n)
      · exact norm_pos_iff.mpr (by exact_mod_cast Nat.succ_ne_zero n)
    have hnorm_succ : ‖(n : ℂ) + 1‖ = ((n + 1 : ℕ) : ℝ) := by
      have : (n : ℂ) + 1 = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg hnsucc_pos.le]
    rw [hnorm_succ]
    have hpow_succ : ((n + 1 : ℕ) : ℝ) ^ (1 + δ) = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ δ := by
      rw [Real.rpow_add hnsucc_pos, Real.rpow_one]
    have hpow_n : (n : ℝ) ^ (1 + δ) = (n : ℝ) * (n : ℝ) ^ δ := by
      rw [Real.rpow_add hnpos, Real.rpow_one]
    have hrewrite_a : ∏ i : Fin p, ‖a i + (n : ℂ)‖ =
        (n : ℝ) ^ p * ∏ i : Fin p, ‖(1 : ℂ) + a i / (n : ℂ)‖ := by
      have hsub : ∀ i : Fin p, ‖a i + (n : ℂ)‖ = (n : ℝ) * ‖(1 : ℂ) + a i / (n : ℂ)‖ := by
        intro i
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
        have hmul : a i + (n : ℂ) = (n : ℂ) * ((1 : ℂ) + a i / (n : ℂ)) := by
          field_simp [hnC]
          ring
        rw [hmul, norm_mul, Complex.norm_natCast]
      simp_rw [hsub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hrewrite_b : ∏ j : Fin (p - 1), ‖b j + (n : ℂ)‖ =
        (n : ℝ) ^ (p - 1) * ∏ j : Fin (p - 1), ‖(1 : ℂ) + b j / (n : ℂ)‖ := by
      have hsub : ∀ j : Fin (p - 1), ‖b j + (n : ℂ)‖ = (n : ℝ) * ‖(1 : ℂ) + b j / (n : ℂ)‖ := by
        intro j
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
        have hmul : b j + (n : ℂ) = (n : ℂ) * ((1 : ℂ) + b j / (n : ℂ)) := by
          field_simp [hnC]
          ring
        rw [hmul, norm_mul, Complex.norm_natCast]
      simp_rw [hsub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow_rpow_div : ((n + 1 : ℕ) : ℝ) ^ δ = (n : ℝ) ^ δ * (1 + 1 / (n : ℝ)) ^ δ := by
      have h1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) * (1 + 1 / (n : ℝ)) := by
        push_cast
        field_simp [hnpos.ne']
      rw [h1, Real.mul_rpow hnpos.le (by positivity)]
    have hprod_b_pos : 0 < ∏ j : Fin (p - 1), ‖b j + (n : ℂ)‖ :=
      Finset.prod_pos fun j _ => norm_pos_iff.mpr (hb j n)
    have hkey : (∏ i : Fin p, ‖a i + (n : ℂ)‖) * ((n + 1 : ℕ) : ℝ) ^ δ ≤
        (∏ j : Fin (p - 1), ‖b j + (n : ℂ)‖) * (n : ℝ) ^ (1 + δ) := by
      rw [hrewrite_a, hrewrite_b, hpow_rpow_div, hpow_n]
      have hp_eq : (n : ℝ) ^ (p - 1) * (n : ℝ) = (n : ℝ) ^ p := by
        have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp
        conv_rhs => rw [← hp1, pow_succ]
      calc (n : ℝ) ^ p * (∏ i : Fin p, ‖(1 : ℂ) + a i / (n : ℂ)‖) *
            ((n : ℝ) ^ δ * (1 + 1 / (n : ℝ)) ^ δ)
          = (n : ℝ) ^ p * (n : ℝ) ^ δ *
              ((∏ i : Fin p, ‖(1 : ℂ) + a i / (n : ℂ)‖) * (1 + 1 / (n : ℝ)) ^ δ) := by ring
        _ ≤ (n : ℝ) ^ p * (n : ℝ) ^ δ * (∏ j : Fin (p - 1), ‖(1 : ℂ) + b j / (n : ℂ)‖) := by
              gcongr
        _ = ((n : ℝ) ^ (p - 1) * (∏ j : Fin (p - 1), ‖(1 : ℂ) + b j / (n : ℂ)‖)) *
              ((n : ℝ) * (n : ℝ) ^ δ) := by rw [← hp_eq]; ring
    calc ‖hypTerm a b n‖ * ((∏ i : Fin p, ‖a i + (n : ℂ)‖) /
            ((∏ j : Fin (p - 1), ‖b j + (n : ℂ)‖) * ((n + 1 : ℕ) : ℝ))) *
          ((n + 1 : ℕ) : ℝ) ^ (1 + δ)
        = ‖hypTerm a b n‖ * ((∏ i : Fin p, ‖a i + (n : ℂ)‖) * ((n + 1 : ℕ) : ℝ) ^ δ /
            (∏ j : Fin (p - 1), ‖b j + (n : ℂ)‖)) := by
          rw [hpow_succ]
          field_simp [hnsucc_pos.ne', hprod_b_pos.ne']
      _ ≤ ‖hypTerm a b n‖ * (((∏ j : Fin (p - 1), ‖b j + (n : ℂ)‖) * (n : ℝ) ^ (1 + δ)) /
            (∏ j : Fin (p - 1), ‖b j + (n : ℂ)‖)) := by
          gcongr
      _ = ‖hypTerm a b n‖ * (n : ℝ) ^ (1 + δ) := by
          field_simp [hprod_b_pos.ne']
  let C : ℝ := ‖hypTerm a b N‖ * (N : ℝ) ^ (1 + δ)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨δ, N, C, hδ0, hN1, hC0, ?_⟩
  have hmono : ∀ k : ℕ, ‖hypTerm a b (N + k)‖ * ((N + k : ℕ) : ℝ) ^ (1 + δ) ≤ C := by
    intro k
    induction k with
    | zero => simp [C]
    | succ k ih =>
      have hk := hstep (N + k) (Nat.le_add_right N k)
      exact le_trans (by simpa [Nat.add_assoc] using hk) ih
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hnpos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
  have hpow_pos : 0 < ((N + k : ℕ) : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hnpos _
  rw [Real.rpow_neg hnpos.le, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
  exact hmono k

lemma summable_hypTerm {p : ℕ} (hp : 2 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ)
    (hb : NonPole b) (hs : 0 < (excess a b).re) :
    Summable (hypTerm a b) := by
  obtain ⟨δ, N, C, hδ0, _, _, hbound⟩ :=
    hypTerm_norm_bound (by omega : 1 ≤ p) a b hb hs
  have hsum_rpow : Summable (fun n : ℕ => C * (n : ℝ) ^ (-(1 + δ))) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + δ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have h2 : (fun n : ℕ => C * (n : ℝ) ^ (-(1 + δ))) = fun n : ℕ => C * ((n : ℝ) ^ (1 + δ))⁻¹ := by
      ext n
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
    rw [h2]
    exact h1.mul_left C
  refine Summable.of_norm_bounded_eventually_nat hsum_rpow ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hbound n hn

lemma tendsto_nat_mul_hypTerm {p : ℕ} (hp : 2 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ)
    (hb : NonPole b) (hs : 0 < (excess a b).re) :
    Tendsto (fun n : ℕ => (n : ℂ) * hypTerm a b n) atTop (𝓝 0) := by
  obtain ⟨δ, N, C, hδ0, hN1, hC0, hbound⟩ :=
    hypTerm_norm_bound (by omega : 1 ≤ p) a b hb hs
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ (-δ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hδ0
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-δ)) atTop (𝓝 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    simpa using h2.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    exact norm_nonneg _
  · filter_upwards [eventually_ge_atTop N] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans hN1 hn
      positivity
    rw [norm_mul, Complex.norm_natCast]
    calc (n : ℝ) * ‖hypTerm a b n‖
        ≤ (n : ℝ) * (C * (n : ℝ) ^ (-(1 + δ))) := by gcongr; exact hbound n hn
      _ = C * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 + δ))) := by rw [Real.rpow_one]; ring
      _ = C * (n : ℝ) ^ (-δ) := by
          rw [← Real.rpow_add hnpos]
          congr 2
          ring

lemma monic_prod_X_add_C (n : ℕ) (f : Fin n → ℂ) :
    (∏ i : Fin n, (Polynomial.X + Polynomial.C (f i))).Monic := by
  refine Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C (f i)

lemma natDegree_prod_X_add_C (n : ℕ) (f : Fin n → ℂ) :
    (∏ i : Fin n, (Polynomial.X + Polynomial.C (f i))).natDegree = n := by
  have h := Polynomial.natDegree_prod_of_monic (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => Polynomial.X + Polynomial.C (f i)) (fun i _ => Polynomial.monic_X_add_C (f i))
  simpa using h

lemma coeff_prod_X_add_C_sub_one {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℂ) :
    (∏ i : Fin n, (Polynomial.X + Polynomial.C (f i))).coeff (n - 1) = ∑ i : Fin n, f i := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    simp only [Nat.succ_sub_one]
    have hmul : ((Polynomial.X + Polynomial.C (f 0)) *
        ∏ i : Fin m, (Polynomial.X + Polynomial.C (f i.succ))).coeff m =
        (Polynomial.X * ∏ i : Fin m, (Polynomial.X + Polynomial.C (f i.succ))).coeff m +
          f 0 * (∏ i : Fin m, (Polynomial.X + Polynomial.C (f i.succ))).coeff m := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [hmul]
    have hm_lead : (∏ i : Fin m, (Polynomial.X + Polynomial.C (f i.succ))).coeff m = 1 := by
      have hm := monic_prod_X_add_C m (fun i => f i.succ)
      have hd := natDegree_prod_X_add_C m (fun i => f i.succ)
      have hlead := hm.leadingCoeff
      rw [Polynomial.leadingCoeff, hd] at hlead
      exact hlead
    rw [hm_lead, mul_one]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · have hX : (Polynomial.X * ∏ i : Fin m, (Polynomial.X + Polynomial.C (f i.succ))).coeff m =
          (∏ i : Fin m, (Polynomial.X + Polynomial.C (f i.succ))).coeff (m - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        simp [Polynomial.coeff_X_mul]
      rw [hX, ih hm_pos, add_comm]

lemma excessPoly_degree_lt {p : ℕ} (hp : 2 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ) :
    (excessPoly a b).degree < ((p - 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  unfold excessPoly
  rw [Polynomial.coeff_sub]
  set Qb : Polynomial ℂ := ∏ j : Fin (p - 1), (Polynomial.X + Polynomial.C (b j))
  set Qa : Polynomial ℂ := ∏ i : Fin p, (Polynomial.X + Polynomial.C (a i))
  have hQb_monic : Qb.Monic := monic_prod_X_add_C (p - 1) b
  have hQb_deg : Qb.natDegree = p - 1 := natDegree_prod_X_add_C (p - 1) b
  have hQa_monic : Qa.Monic := monic_prod_X_add_C p a
  have hQa_deg : Qa.natDegree = p := natDegree_prod_X_add_C p a
  have hP1_deg : ((Polynomial.X - Polynomial.C (excess a b)) * Qb).natDegree = p := by
    rw [(Polynomial.monic_X_sub_C _).natDegree_mul' hQb_monic.ne_zero,
      Polynomial.natDegree_X_sub_C, hQb_deg]
    omega
  rcases lt_or_eq_of_le hm with hm_gt | rfl
  · rcases eq_or_lt_of_le (by omega : p ≤ m) with hmp | hm_gt_p
    · have hm_eq : m = p := hmp.symm
      rw [hm_eq]
      have h1 : ((Polynomial.X - Polynomial.C (excess a b)) * Qb).coeff p = 1 := by
        have hlead := ((Polynomial.monic_X_sub_C (excess a b)).mul hQb_monic).leadingCoeff
        rw [Polynomial.leadingCoeff, hP1_deg] at hlead
        exact hlead
      have h2 : Qa.coeff p = 1 := by
        have hlead := hQa_monic.leadingCoeff
        rw [Polynomial.leadingCoeff, hQa_deg] at hlead
        exact hlead
      rw [h1, h2, sub_self]
    · have h1 : ((Polynomial.X - Polynomial.C (excess a b)) * Qb).coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hP1_deg.symm ▸ hm_gt_p)
      have h2 : Qa.coeff m = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQa_deg.symm ▸ hm_gt_p)
      rw [h1, h2, sub_self]
  · have hQb_c : Qb.coeff (p - 2) = ∑ j : Fin (p - 1), b j := by
      have hp1 : 1 ≤ p - 1 := by omega
      simpa [show p - 1 - 1 = p - 2 by omega] using coeff_prod_X_add_C_sub_one hp1 b
    have hQb_lead : Qb.coeff (p - 1) = 1 := by
      rw [← hQb_deg]
      exact hQb_monic.leadingCoeff
    have hQa_c : Qa.coeff (p - 1) = ∑ i : Fin p, a i :=
      coeff_prod_X_add_C_sub_one (by omega) a
    have h1 : ((Polynomial.X - Polynomial.C (excess a b)) * Qb).coeff (p - 1) =
        Qb.coeff (p - 2) - excess a b * Qb.coeff (p - 1) := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hX : (Polynomial.X * Qb).coeff (p - 1) = Qb.coeff (p - 2) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p - 1 ≠ 0)
        rw [hk, Polynomial.coeff_X_mul]
        congr 1
        omega
      rw [hX]
    rw [h1, hQb_c, hQb_lead, mul_one, hQa_c]
    unfold excess
    ring

lemma newtonCoeffs_eval :
    ∀ (bs : List ℂ) (Q : Polynomial ℂ),
      Q.degree < (bs.length : WithBot ℕ) →
      ∀ x : ℂ, Q.eval x =
        ∑ k : Fin bs.length,
          (newtonCoeffs bs Q).getD k.val 0 *
            ∏ j : Fin bs.length with j < k, (x + bs.get j)
  | [], Q, hdeg, x => by
    have hQ0 : Q = 0 := by
      ext m
      have hdeg' : Q.degree < ((0 : ℕ) : WithBot ℕ) := by simpa using hdeg
      rw [Polynomial.degree_lt_iff_coeff_zero] at hdeg'
      simpa using hdeg' m (Nat.zero_le m)
    simp [hQ0]
  | b :: bs', Q, hdeg, x => by
    let c := Q.eval (-b)
    let Q₁ := (Q - Polynomial.C c) /ₘ (Polynomial.X + Polynomial.C b)
    have hdiv : (Polynomial.X + Polynomial.C b) * Q₁ = Q - Polynomial.C c := by
      have hlin : Polynomial.X + Polynomial.C b = Polynomial.X - Polynomial.C (-b) := by
        simp [sub_neg_eq_add]
      have hroot : (Q - Polynomial.C c).IsRoot (-b) := by
        simp [Polynomial.IsRoot, c]
      dsimp [Q₁]
      rw [hlin]
      exact Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot
    have hQ_eq : Q = Polynomial.C c + (Polynomial.X + Polynomial.C b) * Q₁ := by
      rw [hdiv]
      ring
    have hdeg₁ : Q₁.degree < (bs'.length : WithBot ℕ) := by
      have hsub_deg : (Q - Polynomial.C c).degree < ((bs'.length + 1 : ℕ) : WithBot ℕ) := by
        rcases eq_or_ne bs'.length 0 with hlen | hlen
        · have hdeg1 : Q.degree < ((1 : ℕ) : WithBot ℕ) := by simpa [hlen] using hdeg
          have hdeg0 : Q.degree ≤ 0 := by
            rw [Polynomial.degree_lt_iff_coeff_zero] at hdeg1
            rw [Polynomial.degree_le_iff_coeff_zero]
            intro m hm
            have hm' : 0 < m := WithBot.coe_lt_coe.mp hm
            exact hdeg1 m (Nat.succ_le_of_lt hm')
          have hQc : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_degree_le_zero hdeg0
          have hc0 : c = Q.coeff 0 := by
            dsimp [c]
            rw [hQc]
            simp
          rw [hQc, hc0, sub_self, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
          · simpa using hdeg
          · exact lt_of_le_of_lt (Polynomial.degree_C_le) (by
              norm_cast
              omega)
      by_cases hQ1 : Q₁ = 0
      · rw [hQ1, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [← hdiv, mul_comm, (Polynomial.monic_X_add_C b).degree_mul,
          Polynomial.degree_X_add_C, Polynomial.degree_eq_natDegree hQ1] at hsub_deg
        have hsub_deg' : ((Q₁.natDegree + 1 : ℕ) : WithBot ℕ) <
            ((bs'.length + 1 : ℕ) : WithBot ℕ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hsub_deg
        have hlt : Q₁.natDegree + 1 < bs'.length + 1 := Nat.cast_lt.mp hsub_deg'
        rw [Polynomial.degree_eq_natDegree hQ1]
        exact Nat.cast_lt.mpr (by omega)
    have ih := newtonCoeffs_eval bs' Q₁ hdeg₁ x
    have hQ_eval : Q.eval x = c + (x + b) * Q₁.eval x := by
      conv_lhs => rw [hQ_eq]
      simp
    rw [hQ_eval, ih]
    dsimp only [List.length_cons]
    conv_rhs => rw [Fin.sum_univ_succ]
    congr 1
    · have h0 : (newtonCoeffs (b :: bs') Q).getD 0 0 = c := by
        simp [newtonCoeffs, c]
      have hprod0 : (∏ j : Fin (bs'.length + 1) with j < 0, (x + (b :: bs').get j)) = 1 := by
        simp
      simp only [Fin.val_zero, h0, hprod0, mul_one]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hget : (newtonCoeffs (b :: bs') Q).getD k.succ.val 0 =
          (newtonCoeffs bs' Q₁).getD k.val 0 := by
        simp [newtonCoeffs, c, Q₁]
      rw [hget]
      have hprod : (∏ j : Fin (bs'.length + 1) with j < k.succ, (x + (b :: bs').get j)) =
          (x + b) * (∏ j : Fin bs'.length with j < k, (x + bs'.get j)) := by
        have hset : (Finset.univ.filter (fun j : Fin (bs'.length + 1) => j < k.succ)) =
            insert 0 ((Finset.univ.filter (fun j' : Fin bs'.length => j' < k)).map
              ⟨Fin.succ, Fin.succ_injective _⟩) := by
          ext j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · simp
          · simp [Fin.succ_lt_succ_iff]
        rw [hset, Finset.prod_insert (by simp)]
        simp [Finset.prod_map]
      rw [hprod]
      ring

lemma stepCoeff_eval {p : ℕ} (hp : 2 ≤ p) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ)
    (x : ℂ) :
    (excessPoly a b).eval x =
      ∑ k : Fin (p - 1),
        stepCoeff a b k * ∏ j : Fin (p - 1) with j < k, (x + b j) := by
  have hdeg : (excessPoly a b).degree < ((List.ofFn b).length : WithBot ℕ) := by
    rw [List.length_ofFn]
    exact excessPoly_degree_lt hp a b
  have h := newtonCoeffs_eval (List.ofFn b) (excessPoly a b) hdeg x
  rw [h]
  refine Finset.sum_bij (fun k _ => k.cast (List.length_ofFn (f := b))) (by simp) (by
    intro k₁ _ k₂ _ heq
    ext
    simpa using congrArg Fin.val heq) (by
    intro k _
    refine ⟨k.cast (List.length_ofFn (f := b)).symm, by simp, by ext; rfl⟩) ?_
  intro k _
  unfold stepCoeff
  congr 1
  refine Finset.prod_bij (fun j _ => j.cast (List.length_ofFn (f := b))) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ heq
    ext
    simpa using congrArg Fin.val heq
  · intro j hj
    refine ⟨j.cast (List.length_ofFn (f := b)).symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, by ext; rfl⟩
  · intro j _
    simp only [List.get_ofFn]

lemma pochhammer_add_one (z : ℂ) (n : ℕ) :
    pochhammer (z + 1) n * z = pochhammer z n * (z + (n : ℂ)) := by
  induction n with
  | zero => simp [pochhammer]
  | succ n ih =>
    simp only [pochhammer, Nat.cast_add, Nat.cast_one]
    calc pochhammer (z + 1) n * (z + 1 + (n : ℂ)) * z
        = (pochhammer (z + 1) n * z) * (z + (n : ℂ) + 1) := by ring
      _ = (pochhammer z n * (z + (n : ℂ))) * (z + (n : ℂ) + 1) := by rw [ih]
      _ = pochhammer z n * (z + (n : ℂ)) * (z + ((n : ℂ) + 1)) := by ring

lemma hypTerm_div_prod_ge {p : ℕ} (a : Fin p → ℂ) {b : Fin (p - 1) → ℂ} (hb : NonPole b)
    (k : Fin (p - 1)) (n : ℕ) :
    hypTerm a b n / (∏ j : Fin (p - 1) with k ≤ j, (b j + (n : ℂ))) =
      (1 / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
        hypTerm a (shiftTail k b) n := by
  unfold hypTerm shiftTail
  have hprod_poch :
      (∏ j : Fin (p - 1), pochhammer (if k ≤ j then b j + 1 else b j) n) *
          (∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) =
        (∏ j : Fin (p - 1), pochhammer (b j) n) *
          (∏ j : Fin (p - 1) with k ≤ j, (b j + (n : ℂ))) := by
    rw [← Finset.prod_mul_distrib]
    have hfilter : (∏ j : Fin (p - 1) with k ≤ j, (b j + (n : ℂ))) =
        ∏ j : Fin (p - 1), if k ≤ j then b j + (n : ℂ) else (1 : ℂ) := by
      rw [← Finset.prod_filter (p := fun j : Fin (p - 1) => k ≤ j)
        (f := fun j => b j + (n : ℂ))]
    rw [hfilter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · exact pochhammer_add_one (b j) n
    · ring
  have h1 : (∏ j : Fin (p - 1), pochhammer (b j) n) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    clear hprod_poch
    induction n with
    | zero => simp [pochhammer]
    | succ m ih =>
      simp only [pochhammer]
      exact mul_ne_zero ih (hb j m)
  have h2 : (∏ j : Fin (p - 1), pochhammer (if k ≤ j then b j + 1 else b j) n) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    have hnb := nonPole_shiftTail hb k
    clear hprod_poch h1
    induction n with
    | zero => simp [pochhammer]
    | succ m ih =>
      simp only [pochhammer]
      exact mul_ne_zero ih (hnb j m)
  have h3 : (∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) ≠ 0 :=
    nonPole_prod_ne_zero hb k
  have h4 : (∏ j : Fin (p - 1) with k ≤ j, (b j + (n : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _
    exact hb j n
  have h5 : (Nat.factorial n : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [h1, h2, h3, h4, h5]
  linear_combination (norm := ring) (∏ i : Fin p, pochhammer (a i) n) * hprod_poch

lemma hypTerm_recurrence_id {p : ℕ} (hp : 2 ≤ p) (a : Fin p → ℂ) {b : Fin (p - 1) → ℂ}
    (hb : NonPole b) (n : ℕ) :
    (n : ℂ) * hypTerm a b n - ((n + 1 : ℕ) : ℂ) * hypTerm a b (n + 1) =
      excess a b * hypTerm a b n +
        ∑ k : Fin (p - 1),
          (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
            hypTerm a (shiftTail k b) n := by
  have hden_b : (∏ j : Fin (p - 1), (b j + (n : ℂ))) ≠ 0 :=
    nonPole_prod_add_nat_ne_zero hb n
  have hQ : (n : ℂ) * hypTerm a b n - ((n + 1 : ℕ) : ℂ) * hypTerm a b (n + 1) -
      excess a b * hypTerm a b n =
      hypTerm a b n * ((excessPoly a b).eval (n : ℂ) /
        ∏ j : Fin (p - 1), (b j + (n : ℂ))) := by
    rw [hypTerm_succ hb n]
    have hnsucc : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnsucc' : ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 := by push_cast; ring
    have heval : (excessPoly a b).eval (n : ℂ) =
        ((n : ℂ) - excess a b) * (∏ j : Fin (p - 1), ((n : ℂ) + b j)) -
          ∏ i : Fin p, ((n : ℂ) + a i) := by
      simp [excessPoly, Polynomial.eval_prod]
    rw [heval, hnsucc']
    have hcomm_b : (∏ j : Fin (p - 1), ((n : ℂ) + b j)) =
        ∏ j : Fin (p - 1), (b j + (n : ℂ)) := by
      refine Finset.prod_congr rfl fun j _ => add_comm _ _
    have hcomm_a : (∏ i : Fin p, ((n : ℂ) + a i)) =
        ∏ i : Fin p, (a i + (n : ℂ)) := by
      refine Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm_b, hcomm_a]
    field_simp [hden_b, hnsucc']
    ring
  have hpoly : hypTerm a b n * ((excessPoly a b).eval (n : ℂ) /
      ∏ j : Fin (p - 1), (b j + (n : ℂ))) =
      ∑ k : Fin (p - 1),
        (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
          hypTerm a (shiftTail k b) n := by
    rw [stepCoeff_eval hp a b (n : ℂ), div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← div_eq_mul_inv]
    have hsplit : (∏ j : Fin (p - 1), (b j + (n : ℂ))) =
        (∏ j : Fin (p - 1) with j < k, (b j + (n : ℂ))) *
          (∏ j : Fin (p - 1) with k ≤ j, (b j + (n : ℂ))) := by
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (p - 1) => j < k))
          (Finset.univ.filter (fun j : Fin (p - 1) => k ≤ j)) := by
        rw [Finset.disjoint_filter]
        intro j _ h1 h2
        omega
      have hunion : (Finset.univ.filter (fun j : Fin (p - 1) => j < k)) ∪
          (Finset.univ.filter (fun j : Fin (p - 1) => k ≤ j)) = Finset.univ := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge j k
      rw [← Finset.prod_union hdisj, hunion]
    have hlt_ne : (∏ j : Fin (p - 1) with j < k, (b j + (n : ℂ))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact hb j n
    have hcomm_lt : (∏ j : Fin (p - 1) with j < k, ((n : ℂ) + b j)) =
        ∏ j : Fin (p - 1) with j < k, (b j + (n : ℂ)) := by
      refine Finset.prod_congr rfl fun j _ => add_comm _ _
    rw [hsplit, hcomm_lt]
    have hcancel : stepCoeff a b k * (∏ j : Fin (p - 1) with j < k, (b j + (n : ℂ))) /
        ((∏ j : Fin (p - 1) with j < k, (b j + (n : ℂ))) *
          (∏ j : Fin (p - 1) with k ≤ j, (b j + (n : ℂ)))) =
        stepCoeff a b k / (∏ j : Fin (p - 1) with k ≤ j, (b j + (n : ℂ))) := by
      field_simp [hlt_ne]
    rw [hcancel]
    calc hypTerm a b n * (stepCoeff a b k / ∏ j : Fin (p - 1) with k ≤ j, (b j + (n : ℂ)))
        = stepCoeff a b k * (hypTerm a b n / ∏ j : Fin (p - 1) with k ≤ j, (b j + (n : ℂ))) := by
            ring
      _ = (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
            hypTerm a (shiftTail k b) n := by
            rw [hypTerm_div_prod_ge a hb k n]
            ring
  rw [← hpoly, ← hQ]
  ring

lemma pFq1_eq_analyticContinuation_one {p : ℕ} (hp : 2 ≤ p) (a : Fin p → ℂ)
    (b : Fin (p - 1) → ℂ) (hb : NonPole b) (hs : 0 < (excess a b).re) :
    pFq1 a b = analyticContinuation 1 a b := by
  have hs_ne : excess a b ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hsum_main : Summable (hypTerm a b) := summable_hypTerm hp a b hb hs
  have hsum_shift : ∀ k : Fin (p - 1), Summable (hypTerm a (shiftTail k b)) := by
    intro k
    refine summable_hypTerm hp a (shiftTail k b) (nonPole_shiftTail hb k) ?_
    have hex := excess_shiftTail a b k
    have hre : (excess a (shiftTail k b)).re = (excess a b).re + ((p - 1 - k.val : ℕ) : ℝ) := by
      rw [hex.1]
      simp
    have hge : (1 : ℝ) ≤ ((p - 1 - k.val : ℕ) : ℝ) := by exact_mod_cast hex.2
    linarith
  have hpartial : ∀ N : ℕ,
      -((N : ℂ) * hypTerm a b N) =
        excess a b * (∑ n ∈ Finset.range N, hypTerm a b n) +
          ∑ k : Fin (p - 1),
            (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
              (∑ n ∈ Finset.range N, hypTerm a (shiftTail k b) n) := by
    intro N
    have htel : ∑ n ∈ Finset.range N,
        ((n : ℂ) * hypTerm a b n - ((n + 1 : ℕ) : ℂ) * hypTerm a b (n + 1)) =
        -((N : ℂ) * hypTerm a b N) := by
      have h := Finset.sum_range_sub' (fun n : ℕ => (n : ℂ) * hypTerm a b n) N
      simpa using h
    rw [← htel]
    have hsum_id : ∑ n ∈ Finset.range N,
        ((n : ℂ) * hypTerm a b n - ((n + 1 : ℕ) : ℂ) * hypTerm a b (n + 1)) =
        ∑ n ∈ Finset.range N, (excess a b * hypTerm a b n +
          ∑ k : Fin (p - 1),
            (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
              hypTerm a (shiftTail k b) n) := by
      refine Finset.sum_congr rfl fun n _ => hypTerm_recurrence_id hp a hb n
    rw [hsum_id, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
  have hL : Tendsto (fun N : ℕ => -((N : ℂ) * hypTerm a b N)) atTop (𝓝 0) := by
    simpa using (tendsto_nat_mul_hypTerm hp a b hb hs).neg
  have hR : Tendsto (fun N : ℕ =>
      excess a b * (∑ n ∈ Finset.range N, hypTerm a b n) +
        ∑ k : Fin (p - 1),
          (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
            (∑ n ∈ Finset.range N, hypTerm a (shiftTail k b) n))
      atTop
      (𝓝 (excess a b * pFq1 a b +
        ∑ k : Fin (p - 1),
          (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
            pFq1 a (shiftTail k b))) := by
    refine Tendsto.add ?_ ?_
    · exact (hsum_main.hasSum.tendsto_sum_nat).const_mul (excess a b)
    · refine tendsto_finset_sum _ fun k _ => ?_
      exact ((hsum_shift k).hasSum.tendsto_sum_nat).const_mul _
  have hL' : Tendsto (fun N : ℕ =>
      excess a b * (∑ n ∈ Finset.range N, hypTerm a b n) +
        ∑ k : Fin (p - 1),
          (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
            (∑ n ∈ Finset.range N, hypTerm a (shiftTail k b) n))
      atTop (𝓝 0) := by
    refine hL.congr fun N => hpartial N
  have heq0 := tendsto_nhds_unique hL' hR
  change pFq1 a b = -(1 / excess a b) * ∑ k : Fin (p - 1),
      (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
        pFq1 a (shiftTail k b)
  have heq1 : excess a b * pFq1 a b = -(∑ k : Fin (p - 1),
      (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
        pFq1 a (shiftTail k b)) := by
    linear_combination -heq0
  calc pFq1 a b
      = (excess a b * pFq1 a b) / excess a b := by field_simp [hs_ne]
    _ = -(1 / excess a b) * ∑ k : Fin (p - 1),
          (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
            pFq1 a (shiftTail k b) := by
        rw [heq1]
        ring

lemma analyticContinuation_eq_pFq1 {p : ℕ} (hp : 2 ≤ p) :
    ∀ (m : ℕ) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ),
      NonPole b → 0 < (excess a b).re → analyticContinuation m a b = pFq1 a b
  | 0, _, _, _, _ => rfl
  | m + 1, a, b, hb, hs => by
    have hstep : analyticContinuation (m + 1) a b = analyticContinuation 1 a b := by
      simp only [analyticContinuation]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have ih := analyticContinuation_eq_pFq1 hp m a (shiftTail k b) (nonPole_shiftTail hb k) (by
        have hex := excess_shiftTail a b k
        have hre : (excess a (shiftTail k b)).re =
            (excess a b).re + ((p - 1 - k.val : ℕ) : ℝ) := by
          rw [hex.1]
          simp
        have hge : (1 : ℝ) ≤ ((p - 1 - k.val : ℕ) : ℝ) := by exact_mod_cast hex.2
        linarith)
      rw [ih]
    rw [hstep, ← pFq1_eq_analyticContinuation_one hp a b hb hs]

lemma analyticContinuation_succ_eq {p : ℕ} (hp : 2 ≤ p) :
    ∀ (m : ℕ) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ),
      ValidDomain (m + 1) a b → -(m : ℝ) < (excess a b).re →
      analyticContinuation (m + 1) a b = analyticContinuation m a b
  | 0, a, b, hval, hs => by
    have hs' : 0 < (excess a b).re := by simpa using hs
    exact (pFq1_eq_analyticContinuation_one hp a b hval.1 hs').symm
  | m + 1, a, b, hval, hs => by
    change -(1 / excess a b) * ∑ k : Fin (p - 1),
        (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
          analyticContinuation (m + 1) a (shiftTail k b) =
      -(1 / excess a b) * ∑ k : Fin (p - 1),
        (stepCoeff a b k / ∏ j : Fin (p - 1), if k ≤ j then b j else (1 : ℂ)) *
          analyticContinuation m a (shiftTail k b)
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hex := excess_shiftTail a b k
    have hre : (excess a (shiftTail k b)).re =
        (excess a b).re + ((p - 1 - k.val : ℕ) : ℝ) := by
      rw [hex.1]
      simp
    have hge : (1 : ℝ) ≤ ((p - 1 - k.val : ℕ) : ℝ) := by exact_mod_cast hex.2
    have hm_lt : -(m : ℝ) < (excess a (shiftTail k b)).re := by
      have hm1 : -((m + 1 : ℕ) : ℝ) < (excess a b).re := hs
      push_cast at hm1 ⊢
      linarith
    have hval_k : ValidDomain (m + 1) a (shiftTail k b) := by
      refine ⟨nonPole_shiftTail hval.1 k, ?_, ?_⟩
      · push_cast
        linarith
      · intro r hr hzero
        have hzero' : excess a b + ((p - 1 - k.val + r : ℕ) : ℂ) = 0 := by
          push_cast
          rw [hex.1] at hzero
          linear_combination hzero
        have hre_zero : (excess a b).re = -((p - 1 - k.val + r : ℕ) : ℝ) := by
          have := congrArg Complex.re hzero'
          simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
          linarith
        have hlt_nat : p - 1 - k.val + r < m + 2 := by
          have hlt_r : -((m + 1 : ℕ) : ℝ) < -((p - 1 - k.val + r : ℕ) : ℝ) := by
            rw [← hre_zero]
            exact hs
          have hlt_r' : ((p - 1 - k.val + r : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by linarith
          have : p - 1 - k.val + r < m + 1 := by exact_mod_cast hlt_r'
          omega
        exact hval.2.2 (p - 1 - k.val + r) hlt_nat hzero'
    rw [analyticContinuation_succ_eq hp m a (shiftTail k b) hval_k hm_lt]

lemma evaluable_of_pos_excess_add {p : ℕ} (hp : 2 ≤ p) :
    ∀ (j : ℕ) (a : Fin p → ℂ) (b : Fin (p - 1) → ℂ),
      NonPole b → (∀ n : ℕ, excess a b + (n : ℂ) ≠ 0) →
      0 < (excess a b).re + (j : ℝ) → Evaluable a j b
  | 0, a, b, hb, _, hs => by
    have hs' : 0 < (excess a b).re := by simpa using hs
    exact ⟨hb, summable_hypTerm hp a b hb hs'⟩
  | j + 1, a, b, hb, hne, hs => by
    refine ⟨hb, by simpa using hne 0, fun k => ⟨nonPole_prod_ne_zero hb k, ?_⟩⟩
    refine evaluable_of_pos_excess_add hp j a (shiftTail k b) (nonPole_shiftTail hb k) ?_ ?_
    · intro n
      have hex := excess_shiftTail a b k
      rw [hex.1, add_assoc]
      simpa [Nat.cast_add] using hne (p - 1 - k.val + n)
    · have hex := excess_shiftTail a b k
      have hre : (excess a (shiftTail k b)).re =
          (excess a b).re + ((p - 1 - k.val : ℕ) : ℝ) := by
        rw [hex.1]
        simp
      have hge : (1 : ℝ) ≤ ((p - 1 - k.val : ℕ) : ℝ) := by exact_mod_cast hex.2
      rw [hre]
      push_cast at hs ⊢
      linarith

end OMA.P_mo_51123

theorem OMA.solution : type_of% @OMA.S_mo_51123.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p a b hb hne
    rcases lt_trichotomy p 1 with hp0 | rfl | hp2
    · have hpz : p = 0 := by omega
      subst hpz
      exfalso
      have h0 : excess a b = 0 := by simp [excess]
      have := hne 0
      simp [h0] at this
    · refine ⟨1, fun j hj => ?_⟩
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
      refine ⟨hb, by simpa using hne 0, fun k => Fin.elim0 k⟩
    · obtain ⟨m, hm⟩ := exists_nat_gt (-(excess a b).re)
      refine ⟨m, fun j hj => ?_⟩
      refine OMA.P_mo_51123.evaluable_of_pos_excess_add hp2 j a b hb hne ?_
      have hmj : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
  · intro p hp a b hb hs
    exact OMA.P_mo_51123.summable_hypTerm hp a b hb hs
  · intro p a b k
    exact OMA.P_mo_51123.excess_shiftTail a b k
  · intro p hp a b hb hs
    exact OMA.P_mo_51123.pFq1_eq_analyticContinuation_one hp a b hb hs
  · intro p hp m a b
    exact ⟨OMA.P_mo_51123.analyticContinuation_eq_pFq1 hp m a b,
      OMA.P_mo_51123.analyticContinuation_succ_eq hp m a b⟩
  · intro m a b
    exact ⟨OMA.P_mo_51123.analyticContinuation_eq_pFq1 (by decide) m a b,
      OMA.P_mo_51123.analyticContinuation_succ_eq (by decide) m a b⟩
