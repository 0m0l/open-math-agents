import OMAReductions.R_mo_311650_R1

namespace PrimorialBound
open Finset Real

noncomputable def weight (x : ℝ) := 2 * (1 - x⁻¹)
noncomputable def curve (x : ℝ) := log (exp x - 1) - x + log 2

theorem curve_log {x : ℝ} (hx : 1 < x) : curve (log x) = log (weight x) := by
  have hp : 0 < x := by linarith
  have h : weight x = (x-1)/x * 2 := by unfold weight; field_simp
  rw [h, log_mul (by positivity) (by norm_num), log_div (by linarith) hp.ne', curve, exp_log hp]

theorem weight_pos {x : ℝ} (hx : 1 < x) : 0 < weight x := by
  unfold weight
  have := (inv_lt_one₀ (by linarith : 0 < x)).2 hx
  linarith

theorem weight_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : weight x ≤ weight y := by
  unfold weight
  linarith [inv_anti₀ hx h]

theorem curve_concave : ConcaveOn ℝ (Set.Ioi 0) curve := by
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt curve (1 / (exp x - 1)) x := by
    have he : 1 < exp x := one_lt_exp_iff.mpr hx
    convert (((Real.hasDerivAt_exp x).sub_const 1).log (by linarith)).sub (hasDerivAt_id x)
      |>.add_const (log 2) using 1
    all_goals try rfl
    all_goals change 1/(exp x-1) = exp x/(exp x-1) - 1
    all_goals field_simp [show exp x - 1 ≠ 0 by linarith]
    all_goals ring
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : 0 < x := interior_subset hx
    have hy' : 0 < y := interior_subset hy
    rw [(hd x hx').deriv, (hd y hy').deriv]
    exact one_div_le_one_div_of_le (sub_pos.mpr (one_lt_exp_iff.mpr hx')) (by gcongr)

-- Interpolate a lower affine bound, or extrapolate an upper affine bound.
theorem chord {a x b t c : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (h₁ : t*a+c ≤ curve a) (h₂ : t*b+c ≤ curve b) : t*x+c ≤ curve x := by
  rcases hax.eq_or_lt with rfl | hax
  · exact h₁
  rcases hxb.eq_or_lt with rfl | hxb
  · exact h₂
  have h := curve_concave.slope_anti_adjacent (show a ∈ Set.Ioi 0 from ha)
    (show b ∈ Set.Ioi 0 by exact ha.trans (hax.trans hxb)) hax hxb
  rw [div_le_div_iff₀ (sub_pos.mpr hxb) (sub_pos.mpr hax)] at h
  by_contra! hbad
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr h₁) (sub_pos.mpr hxb).le,
    mul_nonneg (sub_nonneg.mpr h₂) (sub_pos.mpr hax).le,
    mul_pos (sub_pos.mpr hbad) (sub_pos.mpr (hax.trans hxb))]

theorem extrapolate {a b x t c : ℝ} (ha : 0 < a) (hab : a < b) (hbx : b ≤ x)
    (h₁ : t*a+c ≤ curve a) (h₂ : curve b ≤ t*b+c) : curve x ≤ t*x+c := by
  rcases hbx.eq_or_lt with rfl | hbx
  · exact h₂
  have h := curve_concave.slope_anti_adjacent (show a ∈ Set.Ioi 0 from ha)
    (show x ∈ Set.Ioi 0 from ha.trans (hab.trans hbx)) hab hbx
  rw [div_le_div_iff₀ (sub_pos.mpr hbx) (sub_pos.mpr hab)] at h
  by_contra! hbad
  nlinarith only [h, mul_nonneg (sub_nonneg.mpr h₁) (sub_pos.mpr hbx).le,
    mul_nonneg (sub_nonneg.mpr h₂) (sub_pos.mpr (hab.trans hbx)).le,
    mul_pos (sub_pos.mpr hbad) (sub_pos.mpr hab)]

-- The exponent 13/50 separates the two endpoint slopes at 3 and 19/2.
theorem anchor (q : ℝ) (hq : 19/2 ≤ q) : curve (log q) ≤ (13/50) * log q ∧
    (13/50) * log 3 ≤ curve (log 3) := by
  have low : (13/50) * log 3 ≤ curve (log 3) := by
    rw [curve_log (by norm_num)]
    have h := Real.log_le_log (by positivity : 0 < (3:ℝ)^13)
      (show (3:ℝ)^13 ≤ (weight 3)^50 by norm_num [weight])
    rw [Real.log_pow, Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have high : curve (log (19/2)) ≤ (13/50)*log (19/2) := by
    rw [curve_log (by norm_num)]
    have h := Real.log_le_log (pow_pos (weight_pos (by norm_num : (1:ℝ)<19/2)) 50)
      (show (weight (19/2))^50 ≤ (19/2:ℝ)^13 by norm_num [weight])
    rw [Real.log_pow, Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith
  refine ⟨?_,low⟩
  simpa using extrapolate (t:=13/50) (c:=0) (Real.log_pos (by norm_num : (1:ℝ)<3))
    (Real.log_lt_log (by norm_num) (by norm_num : (3:ℝ)<19/2)) (Real.log_le_log (by norm_num) hq)
    (by simpa using low) (by simpa using high)
open Finset Real

-- Capping each summand at q costs at most d for each summand above q.
theorem cap_sum (A : Finset ℕ) (f : ℕ → ℝ) (l : ℕ) {q d : ℝ}
    (hq : 0 ≤ q) (hd : 0 ≤ d) (hf : ∀ i ∈ A, 0 ≤ f i ∧ f i ≤ q+d)
    (h : (l:ℝ)*(q+d)-d ≤ ∑ i ∈ A, f i) :
    (l:ℝ)*q ≤ ∑ i ∈ A, min (f i) q := by
  classical
  let C := A.filter (fun i => q < f i)
  have hc : ∀ i ∈ C, i ∈ A ∧ q < f i := fun i hi => mem_filter.mp hi
  have hC : C ⊆ A := filter_subset _ _
  have low : (C.card:ℝ)*q ≤ ∑ i ∈ A, min (f i) q := calc
    _ = ∑ i ∈ C, min (f i) q := by
      trans ∑ _i ∈ C, q
      · simp
      · exact sum_congr rfl fun i hi => (min_eq_right (hc i hi).2.le).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hC (fun i hi _ => le_min (hf i hi).1 hq)
  by_cases hl : l ≤ C.card
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hq).trans low
  have up : ∑ i ∈ A, f i ≤ (∑ i ∈ A, min (f i) q) + (C.card:ℝ)*d := calc
    _ ≤ ∑ i ∈ A, (min (f i) q + if q < f i then d else 0) := by
      apply sum_le_sum
      intro i hi
      split_ifs with hh
      · simpa [min_eq_right hh.le] using (hf i hi).2
      · simp [min_eq_left (le_of_not_gt hh)]
    _ = _ := by simp [sum_add_distrib, ← sum_filter, C]
  have hc' : (C.card:ℝ)+1 ≤ l := by exact_mod_cast (show C.card+1 ≤ l by omega)
  nlinarith only [up, h, mul_nonneg (sub_nonneg.mpr hc') hd]

-- Compare the missing odd primes A with the extra primes E. On logarithmic
-- coordinates the two chords through q and p+2 give the lower bound on A
-- and the upper bound on E. The factor 2 in the product budget costs
-- precisely the difference of the two endpoint values.
theorem log_comparison (A E : Finset ℕ) {p : ℝ} (hp : 17 ≤ p)
    (ha : ∀ i ∈ A, 3 ≤ (i:ℝ) ∧ (i:ℝ) ≤ p)
    (he : ∀ i ∈ E, p+2 ≤ (i:ℝ))
    (budget : ∑ i ∈ E, log (i:ℝ) ≤ log 2 + ∑ i ∈ A, log (i:ℝ)) :
    ∑ i ∈ E, log (weight i) ≤ (∑ i ∈ A, log (weight i)) + log (1+1/p) := by
  let q := (p+2)/2
  let Q := log q
  let B := log (p+2)
  let d := log 2
  have hq : 19/2 ≤ q := by dsimp [q]; linarith
  have qpos : 0 < Q := Real.log_pos (by linarith : 1 < q)
  have dpos : 0 < d := Real.log_pos (by norm_num)
  have hB : B = Q+d := by
    have hh : p+2=q*2 := by dsimp [q]; ring
    change log (p+2) = log q + log 2
    rw [hh,Real.log_mul (by linarith : q ≠ 0) (by norm_num)]
  let u := curve Q / Q
  let t := (curve B - curve Q) / d
  have hu : u*Q=curve Q := div_mul_cancel₀ _ qpos.ne'
  have ht : t*d=curve B-curve Q := div_mul_cancel₀ _ dpos.ne'
  have tq : t*Q+(u-t)*Q=curve Q := by rw [sub_mul,hu]; ring
  have tb : t*B+(u-t)*Q=curve B := by nth_rw 1 [hB]; rw [mul_add,sub_mul,hu,ht]; ring
  have h3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have h3q : log 3 < Q := Real.log_lt_log (by norm_num) (by linarith : 3<q)
  have qb : Q < B := by linarith
  obtain ⟨hhi,hlo⟩ := anchor q hq
  have hu' : u ≤ 13/50 := (div_le_iff₀ qpos).mpr hhi
  have hlow : u*log 3+0 ≤ curve (log 3) := by
    simpa using (mul_le_mul_of_nonneg_right hu' h3.le).trans hlo
  have hupper : curve B ≤ u*B+0 :=
    extrapolate h3 h3q qb.le hlow (by rw [hu,add_zero])
  have htu : t ≤ u := by
    apply (div_le_iff₀ dpos).mpr
    nth_rw 2 [hB] at hupper
    rw [mul_add,hu] at hupper
    linarith
  have tpos : 0 ≤ t := by
    apply div_nonneg _ dpos.le
    apply sub_nonneg.mpr
    change curve (log q) ≤ curve (log (p+2))
    rw [curve_log (by linarith),curve_log (by linarith)]
    exact Real.log_le_log (weight_pos (by linarith)) (weight_mono (by linarith) (by dsimp [q];linarith))
  have lower (i : ℕ) (hi : i ∈ A) :
      t*log i + (u-t)*min (log i) Q ≤ log (weight i) := by
    obtain ⟨h3i,hip⟩ := ha i hi
    have hi3 : log 3 ≤ log i := Real.log_le_log (by norm_num) h3i
    have hib : log i ≤ B := Real.log_le_log (by linarith) (by linarith)
    rw [← curve_log (by linarith)]
    by_cases hh : log i ≤ Q
    · rw [min_eq_left hh]
      have hh' := chord h3 hi3 hh hlow (show u*Q+0 ≤ curve Q by rw [hu,add_zero])
      linarith
    · rw [min_eq_right (le_of_not_ge hh)]
      exact chord qpos (le_of_not_ge hh) hib tq.le tb.le
  have upper (i : ℕ) (hi : i ∈ E) :
      log (weight i) ≤ t*log i + (u-t)*Q := by
    have hpi := he i hi
    rw [← curve_log (by linarith)]
    exact extrapolate qpos qb (Real.log_le_log (by linarith) hpi) tq.le tb.ge
  have lsum : (E.card:ℝ)*B ≤ ∑ i ∈ E, log i := calc
    _ = ∑ _i ∈ E, B := by simp
    _ ≤ _ := sum_le_sum fun i hi => Real.log_le_log (by linarith) (he i hi)
  have hcap := cap_sum A (fun i => log i) E.card qpos.le dpos.le
    (fun i hi => ⟨Real.log_nonneg (by linarith [(ha i hi).1]),
      hB ▸ Real.log_le_log (by linarith [(ha i hi).1]) (by linarith [(ha i hi).2])⟩)
    (by rw [← hB]; dsimp [d] at *; linarith)
  have upsum := sum_le_sum upper
  have losum := sum_le_sum lower
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at upsum losum
  have hmargin : curve B - curve Q = log (1+1/p) := by
    change curve (log (p+2)) - curve (log q) = _
    rw [curve_log (by linarith),curve_log (by linarith),
      ← Real.log_div (weight_pos (by linarith)).ne' (weight_pos (by linarith)).ne']
    congr 1
    dsimp [weight,q]
    field_simp [show p ≠ 0 by linarith, show p+2 ≠ 0 by linarith]
    ring
  rw [← hmargin, ← ht]
  nlinarith only [losum, upsum, mul_nonneg tpos (sub_nonneg.mpr budget),
    mul_nonneg (sub_nonneg.mpr htu) (sub_nonneg.mpr hcap),
    (show d=log 2 from rfl)]
open Real Finset

theorem sum_parts (S T : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ S \ T, f i) + (∑ i ∈ S ∩ T, f i) = ∑ i ∈ S, f i := by
  rw [← sum_union (disjoint_sdiff_inter S T), sdiff_union_inter]

theorem large_bound (F T : Finset ℕ) (p : ℕ) (hp : 17 ≤ p)
    (hf : ∀ i ∈ F, i.Prime) (ht : ∀ i ∈ T, i.Prime ∧ i ≤ p)
    (he : ∀ i ∈ F \ T, p + 2 ≤ i)
    (hn : ∏ i ∈ F, i ≤ ∏ i ∈ T, i) :
    (∏ i ∈ F, weight i) ≤ (∏ i ∈ T, weight i) * (1+1/(p:ℝ)) := by
  classical
  let L (i : ℕ) := log (i:ℝ)
  let W (i : ℕ) := log (weight i)
  let D := T \ F
  let A := D.erase 2
  let E := F \ T
  have fpos (i) (hi : i ∈ F) : 1 < (i:ℝ) := by exact_mod_cast (hf i hi).one_lt
  have tpos (i) (hi : i ∈ T) : 1 < (i:ℝ) := by exact_mod_cast (ht i hi).1.one_lt
  have raw : (∑ i ∈ F, L i) ≤ ∑ i ∈ T, L i := by
    have h : (∏ i ∈ F, (i:ℝ)) ≤ ∏ i ∈ T, (i:ℝ) := by
      have hh : ((∏ i ∈ F, i : ℕ):ℝ) ≤ ((∏ i ∈ T, i : ℕ):ℝ) := by exact_mod_cast hn
      simpa only [Nat.cast_prod] using hh
    have g := Real.log_le_log (prod_pos fun i hi => (by linarith [fpos i hi])) h
    rwa [Real.log_prod (s:=F) (f:=fun i : ℕ => (i:ℝ)) (fun i hi => by linarith [fpos i hi]),
      Real.log_prod (s:=T) (f:=fun i : ℕ => (i:ℝ)) (fun i hi => by linarith [tpos i hi])] at g
  have diff : (∑ i ∈ E, L i) ≤ ∑ i ∈ D, L i := by
    have a := sum_parts F T L
    have b := sum_parts T F L
    rw [inter_comm T F] at b
    dsimp [D,E]
    linarith
  have derase : (∑ i ∈ D, L i) ≤ log 2 + ∑ i ∈ A, L i := by
    by_cases h : 2 ∈ D
    · have hh := D.add_sum_erase L h
      simpa [L,A,hh] using hh.ge
    · simp [A,erase_eq_of_notMem h,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have werase : (∑ i ∈ A, W i) = ∑ i ∈ D, W i := by
    by_cases h : 2 ∈ D
    · have hh := D.add_sum_erase W h
      have h2 : W 2 = 0 := by norm_num [W,weight]
      simpa [A,h2] using hh
    · simp [A,erase_eq_of_notMem h]
  have hag (i) (hi : i ∈ A) : 3 ≤ (i:ℝ) ∧ (i:ℝ) ≤ p := by
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    obtain ⟨hpr,hmax⟩ := ht i (mem_sdiff.mp hi').1
    exact ⟨by exact_mod_cast (show 3 ≤ i by have := hpr.two_le; omega), by exact_mod_cast hmax⟩
  have cmp := log_comparison A E (p:=(p:ℝ)) (by exact_mod_cast hp) hag
    (fun i hi => by exact_mod_cast he i hi) (diff.trans derase)
  change (∑ i ∈ E, W i) ≤ (∑ i ∈ A, W i) + _ at cmp
  rw [werase] at cmp
  have full : (∑ i ∈ F, W i) ≤ (∑ i ∈ T, W i) + log (1+1/(p:ℝ)) := by
    have a := sum_parts F T W
    have b := sum_parts T F W
    rw [inter_comm T F] at b
    dsimp [D,E] at cmp
    linarith
  have wf : 0 < ∏ i ∈ F, weight i := prod_pos fun i hi => weight_pos (fpos i hi)
  have wt : 0 < ∏ i ∈ T, weight i := prod_pos fun i hi => weight_pos (tpos i hi)
  apply (Real.log_le_log_iff wf (mul_pos wt (by positivity))).mp
  rw [Real.log_mul wt.ne' (by positivity), Real.log_prod (fun i hi => (weight_pos (fpos i hi)).ne'),
    Real.log_prod (fun i hi => (weight_pos (tpos i hi)).ne')]
  exact full
open Finset

-- Bound every squarefree product below N, branching only up to its square root.
def cert : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, N, m, u, v =>
    decide (v ≤ u) &&
    (decide (2*(N-1)*v ≤ N*u) ||
      (List.range (N+1)).all (fun x => decide (m ≤ x ∧ x.Prime → 2*(x-1)*v ≤ x*u))) &&
    (List.range (N.sqrt+1)).all (fun x =>
      if m ≤ x ∧ x.Prime then cert fuel (N/x) (x+1) (u*x) (v*(2*(x-1))) else true)

theorem single_weight {x u v : ℕ} (hx : 1 ≤ x) (h : 2*(x-1)*v ≤ x*u) :
    weight (x:ℝ) * v ≤ u := by
  have h' : 2*((x:ℝ)-1)*v ≤ x*u := by simpa [Nat.cast_sub hx] using
    (show ((2*(x-1)*v:ℕ):ℝ) ≤ ((x*u:ℕ):ℝ) by exact_mod_cast h)
  have xpos : 0 < (x:ℝ) := by exact_mod_cast (by omega : 0<x)
  unfold weight
  field_simp
  linarith

-- The least factor of a product of two or more distinct primes is at most
-- its square root. Removing it updates the budget and the rational bound.
theorem cert_sound (fuel N m u v : ℕ) (hc : cert fuel N m u v = true)
    (F : Finset ℕ) (hf : ∀ x ∈ F, m ≤ x ∧ x.Prime)
    (hn : ∏ x ∈ F, x ≤ N) : (∏ x ∈ F, weight x) * v ≤ u := by
  classical
  induction fuel generalizing N m u v F with
  | zero => simp [cert] at hc
  | succ fuel ih =>
    simp only [cert, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hc
    obtain ⟨⟨hvu,hs⟩,hr⟩ := hc
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simpa using (show (v:ℝ) ≤ u by exact_mod_cast hvu)
    let x := F.min' hF
    have hx : x ∈ F := F.min'_mem _
    have hxp := (hf x hx).2
    have xpos := hxp.pos
    have hxle (y) (hy : y ∈ F) : x ≤ y := F.min'_le y hy
    let G := F.erase x
    have prod_eq : x * ∏ y ∈ G, y = ∏ y ∈ F, y := mul_prod_erase _ id hx
    have wh : weight x * ∏ y ∈ G, weight y = ∏ y ∈ F, weight y :=
      mul_prod_erase _ (fun y : ℕ => weight y) hx
    have hg (y) (hy : y ∈ G) : x+1 ≤ y ∧ y.Prime := by
      obtain ⟨hne,hmem⟩ := mem_erase.mp hy
      exact ⟨by have := hxle y hmem; omega,(hf y hmem).2⟩
    rw [← prod_eq] at hn
    rw [← wh]
    rcases G.eq_empty_or_nonempty with hempty | hG
    · rw [hempty,prod_empty,mul_one] at hn ⊢
      rcases hs with hs | hs
      · have hw := weight_mono (show 0 < (x:ℝ) by exact_mod_cast xpos)
          (show (x:ℝ) ≤ N by exact_mod_cast hn)
        exact (mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg v)).trans
          (single_weight (by omega) hs)
      · apply single_weight (by omega)
        have hv := hs x (List.mem_range.mpr (by omega))
        exact hv (hf x hx)
    · obtain ⟨y,hy⟩ := hG
      have hyg : y ≤ ∏ a ∈ G, a := Nat.le_of_dvd
        (prod_pos (fun a ha => (hg a ha).2.pos)) (dvd_prod_of_mem id hy)
      have xx : x*x ≤ N := (Nat.mul_le_mul_left x ((by have := hxle y (mem_of_mem_erase hy); omega : x ≤ y).trans hyg)).trans hn
      have hrec := hr x (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr xx)))
      simp only [if_pos (hf x hx)] at hrec
      have w := ih _ _ _ _ hrec G hg ((Nat.le_div_iff_mul_le xpos).mpr (by simpa [mul_comm] using hn))
      have rx : 0 < (x:ℝ) := by exact_mod_cast xpos
      have predx : 1 ≤ x := by omega
      push_cast [Nat.cast_sub predx] at w
      apply (le_of_mul_le_mul_right _ rx)
      unfold weight at w ⊢
      simp only [inv_eq_one_div] at w
      field_simp [rx.ne']
      nlinarith only [w]
open Finset

theorem nth_five : Nat.nth Nat.Prime 5 = 13 := by
  have h : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← h]
  exact Nat.nth_count (by decide)

theorem nth_six : Nat.nth Nat.Prime 6 = 17 := by
  have h : Nat.count Nat.Prime 17 = 6 := by decide
  rw [← h]
  exact Nat.nth_count (by decide)

theorem small_bound (F : Finset ℕ) (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 6)
    (hf : ∀ i ∈ F, i.Prime) (hn : ∏ i ∈ F, i ≤ ∏ j ∈ range k, Nat.nth Nat.Prime j) :
    (∏ i ∈ F, weight i) ≤ (∏ j ∈ range k, weight (Nat.nth Nat.Prime j)) *
      (1+1/(Nat.nth Nat.Prime (k-1):ℝ)) := by
  have hf' (i) (hi : i ∈ F) := And.intro (hf i hi).two_le (hf i hi)
  interval_cases k <;> norm_num [prod_range_succ,nth_five,weight] at hn ⊢
  · have h := cert_sound 8 6 2 16 9 (by decide +kernel) F hf' hn
    norm_num only [Nat.cast_ofNat] at h
    unfold weight at h
    linarith only [h]
  · have h := cert_sound 8 30 2 64 25 (by decide +kernel) F hf' hn
    norm_num only [Nat.cast_ofNat] at h
    unfold weight at h
    linarith only [h]
  · have h := cert_sound 8 210 2 1024 245 (by decide +kernel) F hf' hn
    norm_num only [Nat.cast_ofNat] at h
    unfold weight at h
    linarith only [h]
  · have h := cert_sound 8 2310 2 6144 847 (by decide +kernel) F hf' hn
    norm_num only [Nat.cast_ofNat] at h
    unfold weight at h
    linarith only [h]
  · have h := cert_sound 8 30030 2 24576 1859 (by decide +kernel) F hf' hn
    norm_num only [Nat.cast_ofNat] at h
    unfold weight at h
    linarith only [h]
open Finset
theorem normalized (n : ℕ) (hn : 0 < n) :
    (∏ i ∈ n.primeFactors, weight i) = (2:ℝ)^n.primeFactors.card * ((n.totient:ℝ)/n) := by
  have h := congrArg (fun r : ℚ => (r:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  have e : (n.totient:ℝ) / n = ∏ i ∈ n.primeFactors, (1-(i:ℝ)⁻¹) := by
    apply (div_eq_iff (by positivity : (n:ℝ) ≠ 0)).mpr
    simpa [mul_comm] using h
  rw [e]
  simp [weight,prod_mul_distrib]

end PrimorialBound

open Finset PrimorialBound OMA.S_mo_311650 in
theorem OMA.solution : OMA.R_mo_311650_R1.H2 := by
  classical
  intro n hn
  let k := s n
  let P (j : ℕ) := ∏ i ∈ range j, Nat.nth Nat.Prime i
  let T := (range k).image (Nat.nth Nat.Prime)
  let p := Nat.nth Nat.Prime (k-1)
  have pr (i : ℕ) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have inc := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have pos (j : ℕ) : 0 < P j := prod_pos fun i _ => (pr i).pos
  have mono : StrictMono P := strictMono_nat_of_lt_succ fun j => by
    change P j < ∏ i ∈ range (j+1), Nat.nth Nat.Prime i
    rw [prod_range_succ]
    exact lt_mul_of_one_lt_right (pos j) (pr j).one_lt
  have covers : n ≤ P k := Nat.sInf_mem (s := {j | n ≤ P j}) ⟨n,mono.le_apply⟩
  have hk : 2 ≤ k := by
    by_contra! h
    have h1 := covers.trans (mono.monotone (show k ≤ 1 by omega))
    have pone : P 1 = 2 := by simp [P]
    omega
  have pf (x) (hx : x ∈ T) : x.Prime := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact pr i
  have prodT : ∏ i ∈ T, i = P k := prod_image fun _ _ _ _ h => inc.injective h
  have facT : (P k).primeFactors = T := by rw [← prodT,Nat.primeFactors_prod pf]
  have sizeT : (P k).primeFactors.card = k := by
    rw [facT,show T.card = k from (card_image_of_injective _ inc.injective).trans (card_range _)]
  have sizeN := (Nat.le_of_dvd (show 0 < n by omega) (Nat.prod_primeFactors_dvd n)).trans covers
  have bound : (∏ i ∈ n.primeFactors, weight i) ≤ (∏ i ∈ T, weight i) * (1+1/(p:ℝ)) := by
    by_cases hsmall : k ≤ 6
    · have hh := small_bound n.primeFactors k hk hsmall (fun _ => Nat.prime_of_mem_primeFactors) sizeN
      simpa only [T,prod_image (fun _ _ _ _ h => inc.injective h)] using hh
    have h17 : 17 ≤ p := by
      rw [← nth_six]
      exact inc.monotone (by omega : 6 ≤ k-1)
    have hppr : p.Prime := pr _
    apply large_bound n.primeFactors T p h17 (fun _ => Nat.prime_of_mem_primeFactors)
    · intro x hx
      refine ⟨pf x hx,?_⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact inc.monotone (by have := mem_range.mp hi; omega)
    · intro x hx
      obtain ⟨hxf,hxt⟩ := mem_sdiff.mp hx
      have hpr := Nat.prime_of_mem_primeFactors hxf
      have hgt : p < x := by
        by_contra! h
        apply hxt
        have eqx := Nat.nth_count hpr
        have hi : Nat.count Nat.Prime x ≤ k-1 := inc.le_iff_le.mp (by rw [eqx]; exact h)
        exact mem_image.mpr ⟨_,mem_range.mpr (by omega),eqx⟩
      obtain ⟨a,ha⟩ := hppr.odd_of_ne_two (by omega)
      obtain ⟨b,hb⟩ := hpr.odd_of_ne_two (by omega)
      omega
    · simpa only [prodT] using sizeN
  rw [← facT,normalized _ (by omega), normalized _ (pos k),sizeT] at bound
  change (n.totient:ℝ)/n ≤ (2:ℝ)^((k:ℤ)-n.primeFactors.card) *
    (((P k).totient:ℝ)/P k*(1+1/(p:ℝ)))
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,zpow_natCast]
  apply (le_of_mul_le_mul_left _ (pow_pos (by norm_num : (0:ℝ)<2) n.primeFactors.card))
  calc
    _ ≤ _ := bound
    _ = _ := by field_simp
