import FormalConjectures.ErdosProblems.«990»
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace OMA.E990
open Polynomial Filter Set
open scoped Real Topology BigOperators Classical

noncomputable def rot (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
noncomputable def normP (f : ℂ[X]) (θ : ℝ) : ℂ[X] := f.sum fun n a => monomial n ((f.coeff 0)⁻¹ * (a * rot θ ^ n))
noncomputable def ang (z : ℂ) : ℝ := if Complex.arg z < 0 then Complex.arg z + 2 * π else Complex.arg z
noncomputable def ph (θ : ℝ) (r : ℂ) (t : ℝ) : ℝ := Complex.arg ((t : ℂ) - Complex.exp (-(θ : ℂ) * Complex.I) * r)
noncomputable def totPh (f : ℂ[X]) (θ t : ℝ) : ℝ := (f.roots.map fun r => ph θ r t - ph θ r 0).sum
noncomputable def rLim (s : Multiset ℂ) (θ : ℝ) : ℝ := (s.map fun r => -ph θ r 0).sum
noncomputable def imP (P : ℂ[X]) : ℝ[X] := ∑ k ∈ P.support, monomial k (P.coeff k).im
def reg (f : ℂ[X]) (a : ℝ) : Prop := ∀ z ∈ f.roots, ang z ≠ a ∧ -(2 * π) < ang z - a ∧ ang z - a < 2 * π
noncomputable def rEnd (β t : ℝ) : ℝ := β + (if β = 2 * π then -1 else 1) * t

lemma ang_range (z : ℂ) : 0 ≤ ang z ∧ ang z < 2 * π := by
  unfold ang; split_ifs with h
  · exact ⟨by linarith only [Complex.neg_pi_lt_arg z, Real.pi_pos], by linarith⟩
  · exact ⟨le_of_not_gt h, by linarith only [Complex.arg_le_pi z, Real.pi_pos]⟩

lemma normP_coeff (f : ℂ[X]) (θ : ℝ) (n : ℕ) : (normP f θ).coeff n = (f.coeff 0)⁻¹ * (f.coeff n * rot θ ^ n) := by
  unfold normP Polynomial.sum; rw [finsetSum_coeff]; simp only [coeff_monomial]
  by_cases hn : n ∈ f.support
  · simp [hn]
  · simp [hn, notMem_support_iff.1 hn]

lemma root_ne0 {f : ℂ[X]} (h0 : f.coeff 0 ≠ 0) {r : ℂ} (hr : r ∈ f.roots) : r ≠ 0 := by
  rintro rfl; exact h0 (by simpa [IsRoot, coeff_zero_eq_eval_zero] using (mem_roots (fun h => h0 (by simp [h]))).1 hr)

lemma evalIm_iff (f : ℂ[X]) (h0 : f.coeff 0 ≠ 0) (θ t : ℝ)
    (hsh : ∀ r ∈ f.roots, (t : ℂ) - Complex.exp (-(θ : ℂ) * Complex.I) * r ≠ 0) :
    ((normP f θ).eval (t : ℂ)).im = 0 ↔ Real.sin (totPh f θ t) = 0 := by
  let q := rot θ; let k := Complex.exp (-(θ : ℂ) * Complex.I)
  have hk : k ≠ 0 := Complex.exp_ne_zero _
  have hqk : q * k = 1 := by dsimp [q, k, rot]; rw [← Complex.exp_add]; simp
  have hs := IsAlgClosed.splits (k := ℂ) f; have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h => h0 (by simp [h])
  have hEv : (normP f θ).eval (t : ℂ) = (f.roots.map fun r => ((t : ℂ) - k * r) / (-(k * r))).prod := by
    have h1 : (normP f θ).eval (t : ℂ) = (f.coeff 0)⁻¹ * f.eval (q * t) := by
      unfold normP; rw [eval_eq_sum (p := f), Polynomial.sum, Polynomial.sum, eval_finsetSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by simp only [eval_monomial, mul_pow]; ring
    have h0' : f.coeff 0 = f.leadingCoeff * (f.roots.map fun r => -r).prod := by simpa [coeff_zero_eq_eval_zero] using hs.eval_eq_prod_roots 0
    rw [h1, hs.eval_eq_prod_roots, h0', mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hlc, mul_comm, ← div_eq_mul_inv, ← Multiset.prod_map_div]
    exact congrArg Multiset.prod <| Multiset.map_congr rfl fun r hr =>
      (div_eq_div_iff (neg_ne_zero.2 (root_ne0 h0 hr)) (neg_ne_zero.2 (mul_ne_zero hk (root_ne0 h0 hr)))).2 (by linear_combination -((t : ℂ) * r) * hqk)
  let amp (r : ℂ) := ‖(t : ℂ) - k * r‖ / ‖0 - k * r‖
  let φ (r : ℂ) := ph θ r t - ph θ r 0
  have hpos : 0 < (f.roots.map amp).prod := by
    refine Multiset.prod_pos fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    exact div_pos (norm_pos_iff.2 (hsh r hr)) (by rw [zero_sub]; exact norm_pos_iff.2 (neg_ne_zero.2 (mul_ne_zero hk (root_ne0 h0 hr))))
  have hprod (s : Multiset ℂ) : (s.map fun r => (amp r : ℂ) * Complex.exp ((φ r : ℂ) * Complex.I)).prod =
      ((s.map amp).prod : ℂ) * Complex.exp (((s.map φ).sum : ℂ) * Complex.I) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih => simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
  have he : (normP f θ).eval (t : ℂ) = ((f.roots.map amp).prod : ℂ) * Complex.exp (((f.roots.map φ).sum : ℂ) * Complex.I) := by
    rw [hEv, ← hprod]; congr 1; refine Multiset.map_congr rfl fun r _ => ?_
    have hr (z w : ℂ) : z / w = ((‖z‖ / ‖w‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg z - Complex.arg w : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I w]
      rw [Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_mul_div_comm]
    simpa only [amp, φ, ph, k, zero_sub, Complex.ofReal_zero] using hr ((t : ℂ) - k * r) (0 - k * r)
  rw [he, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, mul_eq_zero, hpos.ne', false_or]; rfl

lemma ph_zero {θ : ℝ} {r : ℂ} (hr : r ≠ 0) (hlo : -(2 * π) < ang r - θ) (hhi : ang r - θ < 2 * π) (hne : ang r ≠ θ) :
    ph θ r 0 = ang r - θ - π + (if ang r < θ then 2 * π else 0) := by
  have hnorm : (‖r‖ : ℂ) * Complex.exp ((ang r : ℂ) * Complex.I) = r := by
    unfold ang; split_ifs
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, show Complex.exp ((((2 * π : ℝ) : ℂ) * Complex.I)) = 1 by push_cast; exact Complex.exp_two_pi_mul_I, mul_one]
      exact Complex.norm_mul_exp_arg_mul_I r
    · exact Complex.norm_mul_exp_arg_mul_I r
  have hrot : Complex.exp (-(θ : ℂ) * Complex.I) * r = (‖r‖ : ℂ) * Complex.exp (((ang r - θ : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← hnorm]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  unfold ph; rw [Complex.ofReal_zero, zero_sub, hrot, ← mul_neg]
  have hn : 0 < ‖r‖ := norm_pos_iff.2 hr
  by_cases hlt : ang r < θ
  · rw [show -Complex.exp (((ang r - θ : ℝ) : ℂ) * Complex.I) = Complex.exp (((ang r - θ + π : ℝ) : ℂ) * Complex.I) by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one],
      Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I hn ⟨by linarith only [hlo], by linarith only [hlt]⟩, if_pos hlt]; ring
  · have hgt : θ < ang r := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    rw [show -Complex.exp (((ang r - θ : ℝ) : ℂ) * Complex.I) = Complex.exp (((ang r - θ - π : ℝ) : ℂ) * Complex.I) by
        symm; rw [Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one],
      Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I hn ⟨by linarith only [hgt], by linarith only [hhi]⟩, if_neg hlt, add_zero]

lemma slit {θ t : ℝ} {r : ℂ} (hr : r ≠ 0) (hlo : -(2 * π) < ang r - θ) (hhi : ang r - θ < 2 * π) (hne : ang r ≠ θ) (ht : 0 ≤ t) :
    (t : ℂ) - Complex.exp (-(θ : ℂ) * Complex.I) * r ∈ Complex.slitPlane := by
  let z := Complex.exp (-(θ : ℂ) * Complex.I) * r
  have harg : Complex.arg (-z) < π := by
    have h := ph_zero hr hlo hhi hne; change Complex.arg ((0 : ℂ) - z) = _ at h; rw [zero_sub] at h; rw [h]
    split_ifs with hlt
    · linarith only [hlt]
    · linarith only [hhi]
  have h0 := Complex.mem_slitPlane_iff.1 (Complex.mem_slitPlane_iff_arg.2 ⟨harg.ne, neg_ne_zero.2 (mul_ne_zero (Complex.exp_ne_zero _) hr)⟩)
  change (t : ℂ) - z ∈ Complex.slitPlane; rw [Complex.mem_slitPlane_iff]
  rcases h0 with h | h
  · left; simp only [Complex.neg_re] at h; simp only [Complex.sub_re, Complex.ofReal_re]; linarith
  · right; simpa only [Complex.neg_im, Complex.sub_im, Complex.ofReal_im, zero_sub] using h

lemma var_bound (P : ℂ[X]) (h0 : (P.coeff 0).im = 0) (hc : P.coeff 0 ≠ 0) (A : ℝ → ℝ) (a : ℝ)
    (hA : ContinuousOn A (Ici 0)) (hA0 : A 0 = 0) (hAt : Tendsto A atTop (𝓝 a))
    (hIm : ∀ t : ℝ, 0 ≤ t → ((P.eval (t : ℂ)).im = 0 ↔ Real.sin (A t) = 0)) :
    |a| ≤ ((P.support.card : ℝ) - 1) * π := by
  let Q := imP P; have hm0 : 0 ∈ P.support := mem_support_iff.2 hc
  have hPp : 0 < P.support.card := Finset.card_pos.2 ⟨0, hm0⟩
  let n := P.support.card - 1
  have hnR : (n : ℝ) = (P.support.card : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ P.support.card), Nat.cast_one]
  have hcQ (k : ℕ) : Q.coeff k = (P.coeff k).im := by
    dsimp [Q, imP]; rw [finsetSum_coeff, Finset.sum_eq_single k]
    · exact coeff_monomial_same ..
    · intro j _ hj; exact coeff_monomial_of_ne _ hj.symm
    · intro hk; rw [notMem_support_iff.1 hk]; simp
  have heQ (t : ℝ) : Q.eval t = (P.eval (t : ℂ)).im := by
    simp only [Q, imP, eval_finsetSum, eval_monomial, P.eval_eq_sum, Polynomial.sum_def, Complex.im_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [← Complex.ofReal_pow]; simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  have hQcard : Q.support.card ≤ n := by
    simpa only [n, Finset.card_erase_of_mem hm0] using Finset.card_le_card (show Q.support ⊆ P.support.erase 0 from fun k hk => by
      have hkn : (P.coeff k).im ≠ 0 := by simpa only [mem_support_iff, hcQ] using hk
      exact Finset.mem_erase.2 ⟨fun he => hkn (he.symm ▸ h0), mem_support_iff.2 fun he => hkn (by simp [he])⟩)
  have hsv (R : ℝ[X]) (hR : R ≠ 0) : R.signVariations < R.support.card := by
    generalize he : R.support.card = m
    induction m using Nat.strong_induction_on generalizing R with
    | h m ih =>
      have hc := R.card_support_eraseLead_add_one hR
      by_cases hE : R.eraseLead = 0
      · have hm := R.eraseLead_add_monomial_natDegree_leadingCoeff; rw [hE, zero_add] at hm
        rw [← hm, signVariations_monomial]; have : m = 1 := by simpa [hE, he] using hc.symm
        omega
      · have := ih _ (by omega) R.eraseLead hE rfl; have := R.signVariations_le_eraseLead_succ; omega
  let B (t : ℝ) := |A t|
  have hB : ContinuousOn B (Ici 0) := hA.abs
  have hB0 : B 0 = 0 := by simp [B, hA0]
  have hBt : Tendsto B atTop (𝓝 |a|) := hAt.abs
  have hZ (t : ℝ) (ht : 0 ≤ t) : Q.eval t = 0 ↔ Real.sin (B t) = 0 := by
    rw [heQ, hIm t ht]; change Real.sin (A t) = 0 ↔ Real.sin |A t| = 0
    by_cases h : 0 ≤ A t
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), Real.sin_neg, neg_eq_zero]
  have hIVT {y : ℝ} (hy0 : 0 < y) (hy : y < |a|) : ∃ t > 0, B t = y := by
    obtain ⟨T, hT, hyT⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hBt.eventually (Ioi_mem_nhds hy))).exists
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hT.le (hB.mono fun _ hx => hx.1) ⟨hB0.symm ▸ hy0.le, hyT.le⟩
    exact ⟨t, lt_of_le_of_ne ht.1 fun he => hy0.ne' (by rw [← he, hB0] at hty; exact hty.symm), hty⟩
  rw [← hnR]; by_contra! hbad
  have habs0 : 0 < |a| := (mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le).trans_lt hbad
  by_cases hQ : Q = 0
  · let y := min (|a| / 2) (π / 2)
    have hy0 : 0 < y := lt_min (by linarith) (by linarith [Real.pi_pos])
    obtain ⟨t, ht, hty⟩ := hIVT hy0 ((min_le_left ..).trans_lt (by linarith))
    have hsz := (hZ t ht.le).1 (by simp [hQ]); rw [hty] at hsz
    exact (Real.sin_pos_of_pos_of_lt_pi hy0 ((min_le_right ..).trans_lt (by linarith [Real.pi_pos]))).ne' hsz
  choose f hfpos hfB using fun (i : Fin n) =>
    hIVT (by positivity : 0 < ((i.val + 1 : ℕ) : ℝ) * π) ((mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt i.isLt) Real.pi_pos.le).trans_lt hbad)
  have hfi : Function.Injective f := fun i j he => Fin.ext (by
    have h1 : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := mul_right_cancel₀ Real.pi_pos.ne' ((hfB i).symm.trans ((congrArg B he).trans (hfB j)))
    have h2 : i.val + 1 = j.val + 1 := by exact_mod_cast h1
    omega)
  have hsub : Finset.univ.image f ⊆ (Q.roots.filter (0 < ·)).toFinset := fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    exact Multiset.mem_toFinset.2 (Multiset.mem_filter.2 ⟨(Polynomial.mem_roots hQ).2 ((hZ (f i) (hfpos i).le).2 (by rw [hfB i]; exact Real.sin_nat_mul_pi _)), hfpos i⟩)
  have hcard : n ≤ Q.roots.countP (0 < ·) := by
    rw [Multiset.countP_eq_card_filter]
    simpa only [Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin] using (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
  exact (not_lt_of_ge (hcard.trans Q.roots_countP_pos_le_signVariations)) ((hsv Q hQ).trans_le hQcard)

lemma limit_bound (f : ℂ[X]) (h0 : f.coeff 0 ≠ 0) (θ : ℝ) (hθ : reg f θ) :
    |rLim f.roots θ| ≤ ((f.support.card : ℝ) - 1) * π := by
  have hC : (normP f θ).coeff 0 = 1 := by simp [normP_coeff, h0]
  have hCont : ContinuousOn (totPh f θ) (Ici 0) := by
    have hsc (s : Multiset ℂ) (g : ℂ → ℝ → ℝ) (hg : ∀ r ∈ s, ContinuousOn (g r) (Ici 0)) : ContinuousOn (fun t => (s.map fun r => g r t).sum) (Ici 0) := by
      induction s using Multiset.induction_on with
      | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ici 0))
      | cons r s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (hg r (Multiset.mem_cons_self ..)).add (ih fun q hq => hg q (Multiset.mem_cons_of_mem hq))
    exact hsc f.roots (fun r t => ph θ r t - ph θ r 0) fun r hr => by
      obtain ⟨hne, hlo, hhi⟩ := hθ r hr
      exact (Complex.continuousOn_arg.comp (Complex.continuous_ofReal.sub continuous_const).continuousOn fun _ ht => slit (root_ne0 h0 hr) hlo hhi hne ht).sub continuousOn_const
  have hlim : Tendsto (totPh f θ) atTop (𝓝 (rLim f.roots θ)) := by
    have hst (s : Multiset ℂ) (g : ℂ → ℝ → ℝ) (l : ℂ → ℝ) (hg : ∀ r ∈ s, Tendsto (g r) atTop (𝓝 (l r))) : Tendsto (fun t => (s.map fun r => g r t).sum) atTop (𝓝 (s.map l).sum) := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons r s ih => simp only [Multiset.map_cons, Multiset.sum_cons]; exact (hg r (Multiset.mem_cons_self ..)).add (ih fun q hq => hg q (Multiset.mem_cons_of_mem hq))
    refine hst f.roots (fun r t => ph θ r t - ph θ r 0) (fun r => -ph θ r 0) fun r _ => ?_
    have hpt : Tendsto (ph θ r) atTop (𝓝 0) := by
      let z := Complex.exp (-(θ : ℂ) * Complex.I) * r
      have hsm : Tendsto (fun t : ℝ => (1 : ℂ) - ((t⁻¹ : ℝ) : ℂ) * z) atTop (𝓝 1) := by
        simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (((by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝 0))).mul_const z)
      have ha : Tendsto (fun t : ℝ => Complex.arg ((1 : ℂ) - ((t⁻¹ : ℝ) : ℂ) * z)) atTop (𝓝 0) := by
        simpa only [Complex.arg_one, Function.comp_def] using (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by simp)))).tendsto.comp hsm
      refine ha.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hsc : (t : ℂ) * (1 - ((t⁻¹ : ℝ) : ℂ) * z) = (t : ℂ) - z := by
        rw [mul_sub, mul_one, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne', Complex.ofReal_one, one_mul]
      exact (Complex.arg_real_mul _ ht).symm.trans (by rw [hsc]; rfl)
    simpa only [zero_sub] using hpt.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ => ph θ r 0) atTop (𝓝 (ph θ r 0)))
  have hh := var_bound (normP f θ) (by simp [hC]) (by simp [hC]) (totPh f θ) (rLim f.roots θ) hCont (by simp [totPh]) hlim fun t ht =>
    evalIm_iff f h0 θ t fun r hr => by obtain ⟨hne, hlo, hhi⟩ := hθ r hr; exact Complex.slitPlane_ne_zero (slit (root_ne0 h0 hr) hlo hhi hne ht)
  have hsupp : (normP f θ).support = f.support := by ext n; simp [mem_support_iff, normP_coeff, h0, rot, Complex.exp_ne_zero]
  rwa [hsupp] at hh

lemma open_bound (f : ℂ[X]) (h0 : f.coeff 0 ≠ 0) (a b : ℝ) (hab : a < b) (ha : reg f a) (hb : reg f b) :
    |(Erdos990.rootArgCount f (Ioo a b) : ℝ) - (b - a) / (2 * π) * (f.natDegree : ℝ)| ≤ (f.support.card : ℝ) - 1 := by
  have hdiff (s : Multiset ℂ) (hz0 : ∀ z ∈ s, z ≠ 0)
      (hsa : ∀ z ∈ s, ang z ≠ a ∧ -(2 * π) < ang z - a ∧ ang z - a < 2 * π)
      (hsb : ∀ z ∈ s, ang z ≠ b ∧ -(2 * π) < ang z - b ∧ ang z - b < 2 * π) :
      rLim s b - rLim s a = (b - a) * (s.card : ℝ) - 2 * π * (s.countP (fun r => a < ang r ∧ ang r < b) : ℝ) := by
    induction s using Multiset.induction_on with
    | empty => simp [rLim]
    | cons r s ih =>
      have hm := Multiset.mem_cons_self r s; have hta := hsa r hm; have htb := hsb r hm
      have h1 : -ph b r 0 - (-ph a r 0) = b - a - (if a < ang r ∧ ang r < b then 2 * π else 0) := by
        rw [ph_zero (hz0 r hm) hta.2.1 hta.2.2 hta.1, ph_zero (hz0 r hm) htb.2.1 htb.2.2 htb.1]
        rcases lt_or_gt_of_ne hta.1 with h | h
        · simp [h, h.trans hab, not_lt.2 h.le]
        · rcases lt_or_gt_of_ne htb.1 with h' | h'
          · simp [h, h', not_lt.2 h.le]; ring
          · simp [h, not_lt.2 h.le, not_lt.2 h'.le]
      have htail := ih (fun z hz => hz0 z (Multiset.mem_cons_of_mem hz)) (fun z hz => hsa z (Multiset.mem_cons_of_mem hz)) (fun z hz => hsb z (Multiset.mem_cons_of_mem hz))
      simp only [rLim, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.countP_cons, Nat.cast_add, Nat.cast_one] at *
      split_ifs at * with hx <;> norm_num at * <;> linarith
  have hd := hdiff f.roots (fun z hz => root_ne0 h0 hz) ha hb
  rw [← (IsAlgClosed.splits (k := ℂ) f).natDegree_eq_card_roots] at hd
  have hcnt : Erdos990.rootArgCount f (Ioo a b) = f.roots.countP (fun r => a < ang r ∧ ang r < b) := by
    unfold Erdos990.rootArgCount
    exact @Multiset.countP_congr ℂ f.roots f.roots rfl _ _ (fun _ => Classical.propDecidable _) (fun _ => inferInstance) fun _ _ => rfl
  rw [hcnt]; have hπ : 0 < 2 * π := by positivity
  have hn : ((f.roots.countP (fun r => a < ang r ∧ ang r < b) : ℝ) - (b - a) / (2 * π) * (f.natDegree : ℝ)) * (2 * π) = rLim f.roots a - rLim f.roots b := by
    have : ((f.roots.countP (fun r => a < ang r ∧ ang r < b) : ℝ) - (b - a) / (2 * π) * (f.natDegree : ℝ)) * (2 * π) =
        2 * π * (f.roots.countP (fun r => a < ang r ∧ ang r < b) : ℝ) - (b - a) * (f.natDegree : ℝ) := by field_simp
    linarith only [this, hd]
  have hn' := congrArg abs hn; rw [abs_mul, abs_of_pos hπ] at hn'
  refine (mul_le_mul_iff_of_pos_right hπ).1 (hn'.symm ▸ (abs_sub ..).trans ((add_le_add (limit_bound f h0 a ha) (limit_bound f h0 b hb)).trans_eq (by ring)))

end OMA.E990

open OMA.E990 Polynomial Filter Set
open scoped Real Topology Classical

theorem OMA.solution : type_of% @Erdos990.erdos_990.variants.hayman := fun f h0 α β hα hαβ hβ => by
  have hC : 0 ≤ (f.support.card : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast Finset.card_pos.2 ⟨0, mem_support_iff.2 h0⟩)
  by_cases hαT : α = 2 * π
  · have hβT : β = 2 * π := le_antisymm hβ (hαT ▸ hαβ)
    have hz : Erdos990.rootArgCount f (Icc (2 * π) (2 * π)) = 0 := by
      unfold Erdos990.rootArgCount
      exact (@Multiset.countP_eq_zero ℂ _ (fun _ => Classical.propDecidable _) f.roots).2 fun z _ hz => (not_le.2 (ang_range z).2) hz.1
    rw [hαT, hβT, hz]; simpa using hC
  · let D (t : ℝ) := |(Erdos990.rootArgCount f (Icc α β) : ℝ) - (rEnd β t - (α - t)) / (2 * π) * (f.natDegree : ℝ)|
    have hlim : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 (D 0)) := (by unfold D rEnd; fun_prop : Continuous D).continuousAt.mono_left nhdsWithin_le_nhds
    have hsm {d : ℝ} (hd : 0 < d) : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < d := nhdsWithin_le_nhds (Iio_mem_nhds hd)
    have hsmW {P : Prop} {d : ℝ} (hd : P → 0 < d) : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), P → t < d := by
      by_cases hp : P
      · filter_upwards [hsm (hd hp)] with t ht using fun _ => ht
      · exact Eventually.of_forall fun _ h => (hp h).elim
    have hAll : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ f.roots, t < 2 * π - ang z ∧ (ang z < α → t < α - ang z) ∧ (β < ang z → t < ang z - β) := by
      simp_rw [← Multiset.mem_toFinset]
      exact (eventually_all_finset f.roots.toFinset).2 fun z _ => (hsm (sub_pos.2 (ang_range z).2)).and ((hsmW sub_pos.2).and (hsmW sub_pos.2))
    have hBd : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), D t ≤ (f.support.card : ℝ) - 1 := by
      filter_upwards [hAll, self_mem_nhdsWithin, hsmW (P := β < 2 * π) sub_pos.2, hsm (by positivity : 0 < 2 * π)] with t hGap ht hSh htPi
      change 0 < t at ht
      have hαlt : α < 2 * π := lt_of_le_of_ne (hαβ.trans hβ) hαT
      have hR : α - t < rEnd β t ∧ 0 ≤ rEnd β t ∧ rEnd β t < 2 * π := by
        by_cases h : β = 2 * π
        · simp only [rEnd, if_pos h, neg_mul, one_mul]; exact ⟨by linarith, by linarith, by linarith⟩
        · have := hSh (lt_of_le_of_ne hβ h); simp only [rEnd, if_neg h, one_mul]; exact ⟨by linarith, by linarith, by linarith⟩
      have hL (z : ℂ) (hz : z ∈ f.roots) : (ang z < α ∧ ang z < α - t) ∨ (α ≤ ang z ∧ α - t < ang z) := by
        by_cases h : ang z < α
        · exact Or.inl ⟨h, by linarith [(hGap z hz).2.1 h]⟩
        · exact Or.inr ⟨le_of_not_gt h, by linarith [le_of_not_gt h]⟩
      have hRi (z : ℂ) (hz : z ∈ f.roots) : (β < ang z ∧ rEnd β t < ang z) ∨ (ang z ≤ β ∧ ang z < rEnd β t) := by
        by_cases h : β = 2 * π
        · right; simp only [rEnd, if_pos h, neg_mul, one_mul]; exact ⟨by linarith [(ang_range z).2], by linarith [(hGap z hz).1]⟩
        · simp only [rEnd, if_neg h, one_mul]
          by_cases hz' : β < ang z
          · exact Or.inl ⟨hz', by linarith [(hGap z hz).2.2 hz']⟩
          · exact Or.inr ⟨le_of_not_gt hz', by linarith [le_of_not_gt hz']⟩
      have ha : reg f (α - t) := fun z hz => ⟨by rcases hL z hz with ⟨_, h⟩ | ⟨_, h⟩; exact ne_of_lt h; exact ne_of_gt h,
        by linarith [(ang_range z).1], by linarith [(hGap z hz).1]⟩
      have hb : reg f (rEnd β t) := fun z hz => ⟨by rcases hRi z hz with ⟨_, h⟩ | ⟨_, h⟩; exact ne_of_gt h; exact ne_of_lt h,
        by linarith [(ang_range z).1], by linarith [(ang_range z).2]⟩
      have he : Erdos990.rootArgCount f (Ioo (α - t) (rEnd β t)) = Erdos990.rootArgCount f (Icc α β) := by
        unfold Erdos990.rootArgCount
        refine @Multiset.countP_congr ℂ f.roots f.roots rfl _ _ (fun _ => Classical.propDecidable _) (fun _ => Classical.propDecidable _) fun z hz => propext ?_
        change ang z ∈ Ioo (α - t) (rEnd β t) ↔ ang z ∈ Icc α β; simp only [mem_Ioo, mem_Icc]
        rcases hL z hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [not_le.2 h1, not_lt.2 h2.le]
        · rcases hRi z hz with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · simp [not_le.2 h3, not_lt.2 h4.le]
          · simp [h1, h2, h3, h4]
      simpa only [D, he] using open_bound f h0 (α - t) (rEnd β t) hR.1 ha hb
    simpa [D, rEnd] using le_of_tendsto hlim hBd
