import FormalConjectures.ErdosProblems.«704»

/-!
Frankl–Wilson incidence vectors of a color class have identity Gram matrix
modulo p. Pairing the factors of the binomial ratio gives the required
exponential bound whenever 6p ≤ n ≤ 8p. Chebyshev’s factorial combination,
evaluated on multiples of 30, supplies a prime in this interval.

Adapted from the merged proof by @Genbox.
-/

open Finset Filter Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_sum)
open scoped Topology Chebyshev

namespace OMA

private theorem choose_residue {p r : ℕ} (hp : p.Prime) :
    (r.choose (p-1) : ZMod p) = if r % p = p-1 then 1 else 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp' := hp.two_le
  have hlt : p-1 < p := by omega
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := r) (k := p-1) (p := p)
  rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.choose_zero_right, mul_one] at h
  have h' : (r.choose (p-1) : ZMod p) = ((r%p).choose (p-1) : ZMod p) := by
    exact (ZMod.natCast_eq_natCast_iff _ _ p).2 h
  rw [h']
  have hr' := Nat.mod_lt r hp.pos
  split_ifs with he
  · simp [he]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private theorem residue_iff {p r : ℕ} (hp : p.Prime) (hr : r < 2*p) :
    r % p = p-1 ↔ r = p-1 ∨ r = 2*p-1 := by
  have hp' := hp.two_le
  constructor
  · intro h
    have hdiv : r / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).2 (by omega)
    have he := Nat.mod_add_div r p
    interval_cases hqr : r / p <;> simp [h] at he <;> omega
  · rintro (rfl | rfl)
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show 2*p-1 = (p-1)+p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

private theorem family_card {p n : ℕ} (hp : p.Prime) (𝒜 : Finset (Finset (Fin n)))
    (hc : ∀ S ∈ 𝒜, S.card = 2*p-1)
    (hd : ∀ S ∈ 𝒜, ∀ T ∈ 𝒜, S ≠ T → (S ∩ T).card ≠ p-1) :
    𝒜.card ≤ n.choose (p-1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let 𝒝 := (univ : Finset (Fin n)).powersetCard (p-1)
  let f : Matrix 𝒜 𝒝 (ZMod p) := fun S B => if (B : Finset (Fin n)) ⊆ S then 1 else 0
  have hdot (S T : 𝒜) :
      ∑ B : 𝒝, f S B * f T B = (((S : Finset (Fin n)) ∩ T).card.choose (p-1) : ZMod p) := by
    simp only [f, ← ite_and, mul_ite, mul_one, mul_zero]
    let g (B : Finset (Fin n)) : ZMod p := if B ⊆ (T : Finset (Fin n)) ∧ B ⊆ (S : Finset (Fin n)) then 1 else 0
    change (∑ B : 𝒝, g B) = _
    have heq : 𝒝.filter (fun B => B ⊆ (T : Finset (Fin n)) ∧ B ⊆ (S : Finset (Fin n))) =
        ((S : Finset (Fin n)) ∩ T).powersetCard (p-1) := by
      ext B
      simp [mem_powersetCard, and_assoc, and_comm, 𝒝, subset_inter_iff]
    rw [← sum_subtype 𝒝 (fun _ => Iff.rfl) g]
    rw [show g = fun B => if B ⊆ (T : Finset (Fin n)) ∧ B ⊆ (S : Finset (Fin n)) then 1 else 0 from rfl,
      ← sum_filter, sum_const, nsmul_one, heq, card_powersetCard]
  have hdot' (S T : 𝒜) : ∑ B : 𝒝, f S B * f T B = if S = T then 1 else 0 := by
    rw [hdot]
    have hN := hc S S.property
    have hle : ((S : Finset (Fin n)) ∩ T).card ≤ (S : Finset (Fin n)).card := card_le_card inter_subset_left
    have hp' := hp.two_le
    have hl : ((S : Finset (Fin n)) ∩ T).card < 2*p := by omega
    simp only [choose_residue hp, residue_iff hp hl]
    by_cases hSame : S = T
    · subst T
      simp [hN]
    · have hne := hd S S.property T T.property (fun e => hSame (Subtype.ext e))
      have hbound : ((S : Finset (Fin n)) ∩ T).card ≠ 2*p-1 := by
        intro hE
        have hST : (S : Finset (Fin n)) ⊆ T := by
          have eq : (S : Finset (Fin n)) ∩ T = S := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact eq ▸ inter_subset_right
        exact hSame (Subtype.ext (eq_of_subset_of_card_le hST (by rw [hN, hc T T.property])))
      simp [hSame, hne, hbound]
  have gram : f * f.transpose = 1 := by
    ext S T
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using hdot' S T
  have hr := (Matrix.rank_mul_le_left f f.transpose).trans f.rank_le_card_width
  simpa [gram, 𝒝] using hr

private noncomputable def point {n : ℕ} (p : ℕ) (S : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if i ∈ S then (√(2*(p:ℝ)))⁻¹ else 0)

private theorem adjacent {n p : ℕ} (hp : 0 < p) (S T : Finset (Fin n))
    (hS : S.card = 2*p-1) (hT : T.card = 2*p-1) (hST : (S ∩ T).card = p-1) :
    (Erdos704.unitDistanceGraph n).Adj (point p S) (point p T) := by
  classical
  have hpos : 0 < 2 * (p : ℝ) := by positivity
  have hsq : (√(2*(p:ℝ)))⁻¹ ^ 2 = (2*(p:ℝ))⁻¹ := by
    rw [inv_pow, sq_sqrt hpos.le]
  have hc (U : Finset (Fin n)) :
      (∑ i : Fin n, if i ∈ U then (1:ℝ) else 0) = U.card := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_one]
  have he : dist (point p S) (point p T) ^ 2 = 1 := by
    rw [PiLp.dist_sq_eq_of_L2]
    calc
      _ = ∑ i : Fin n, (((if i ∈ S then (1:ℝ) else 0) +
          (if i ∈ T then 1 else 0) - 2*(if i ∈ S ∩ T then 1 else 0)) * (2*(p:ℝ))⁻¹) := by
        apply sum_congr rfl
        intro i _
        rw [Real.dist_eq, sq_abs]
        change ((if i ∈ S then (√(2*(p:ℝ)))⁻¹ else 0) -
          (if i ∈ T then (√(2*(p:ℝ)))⁻¹ else 0))^2 = _
        by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;>
          simp only [mem_inter, hi, hj, if_true, if_false, true_and, false_and, sub_self,
            sub_zero, zero_sub, neg_sq, hsq] <;> ring
      _ = 1 := by
        rw [← sum_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum, hc, hc, hc,
          hS, hT, hST]
        have hp' : (1:ℕ) ≤ p := by omega
        have hp'' : (1:ℕ) ≤ 2*p := by omega
        push_cast [Nat.cast_sub hp', Nat.cast_sub hp'']
        field_simp
        ring
  show dist (point p S) (point p T) = 1
  have hnon : 0 ≤ dist (point p S) (point p T) := dist_nonneg
  nlinarith

private theorem color_bound {n p k : ℕ} (hp : p.Prime)
    (h : (Erdos704.unitDistanceGraph n).Colorable k) :
    n.choose (2*p-1) ≤ k * n.choose (p-1) := by
  classical
  obtain ⟨c⟩ := h
  let U := (univ : Finset (Fin n)).powersetCard (2*p-1)
  let col (S : Finset (Fin n)) := c (point p S)
  have size {i S} (hS : S ∈ U.filter (fun S => col S = i)) :=
    (mem_powersetCard.mp (mem_filter.mp hS).1).2
  have h := card_le_mul_card_image_of_maps_to (s := U) (t := univ) (f := col)
    (fun _ _ => mem_univ _) (n.choose (p-1)) (fun i _ => family_card hp _
      (fun _ hS => size hS) (fun S hS T hT _ hST =>
        c.map_rel (adjacent hp.pos S T (size hS) (size hT) hST)
          ((mem_filter.mp hS).2.trans (mem_filter.mp hT).2.symm)))
  simpa [U, mul_comm] using h

-- Convexity bounds the exponential by the chord between the two rational endpoints.
private lemma chord {t : ℝ} (h₆ : 6 ≤ t) (h₈ : t ≤ 8) :
    (1.2 : ℝ) ^ t ≤ 2*t/3-1 := by
  let a := (8-t)/2
  let b := (t-6)/2
  have h := (convexOn_rpow_left (by norm_num : (0:ℝ) < 1.2)).2
    (Set.mem_univ (6:ℝ)) (Set.mem_univ (8:ℝ)) (show 0 ≤ a by dsimp [a]; linarith)
    (show 0 ≤ b by dsimp [b]; linarith) (show a+b=1 by dsimp [a,b]; ring)
  simp only [smul_eq_mul] at h
  rw [show a*6+b*8=t by dsimp [a,b]; ring] at h
  norm_num [Real.rpow_ofNat] at h
  dsimp [a,b] at h
  linarith

-- For reflected factors the denominators have a fixed sum.
private lemma paired {c N x y : ℝ} (hc : 1 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (h : (1+c)*(x+y) ≤ 2*N) :
    c*c ≤ ((N-x)/x)*((N-y)/y) := by
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos hx hy)]
  have hN : 0 ≤ N := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1+c) (by linarith : 0 ≤ x+y)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*N+(c-1)*(x+y) by positivity),
    mul_nonneg (show 0 ≤ c^2-1 by nlinarith [mul_nonneg (sub_nonneg.mpr hc) (by linarith : 0 ≤ c+1)]) (sq_nonneg (x-y))]

private lemma binomial_estimate {n p : ℕ} (hp : 0 < p) (h₆ : 6*p ≤ n) (h₈ : n ≤ 8*p) :
    (1.2:ℝ)^n * (n.choose (p-1):ℝ) ≤ n.choose (2*p-1) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  let t := (n:ℝ)/p
  let c := (1.2:ℝ)^t
  have ht : t*(p:ℝ)=n := div_mul_cancel₀ _ hp'.ne'
  have h₆' : 6 ≤ t := (le_div_iff₀ hp').2 (by exact_mod_cast h₆)
  have h₈' : t ≤ 8 := (div_le_iff₀ hp').2 (by exact_mod_cast h₈)
  have hc : 1 ≤ c := Real.one_le_rpow (by norm_num) (by linarith)
  have hlin := mul_le_mul_of_nonneg_right (chord h₆' h₈') hp'.le
  let f (i : ℕ) := ((n:ℝ)+1-(p+i))/(p+i)
  have hf (i : ℕ) (hi : i ∈ range p) : 0 ≤ f i := by
    have hi' := mem_range.mp hi
    dsimp [f]
    apply div_nonneg _ (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show p+i ≤ n+1 by omega))
  have hpair (i : ℕ) (hi : i ∈ range p) : c*c ≤ f i * f (p-1-i) := by
    have hi' := mem_range.mp hi
    have hs : (p+i:ℝ)+(p+(p-1-i:ℕ):ℝ) = 3*p-1 := by
      have hh : p+i+(p+(p-1-i))+1 = 3*p := by omega
      exact eq_sub_of_add_eq (by exact_mod_cast hh)
    apply paired hc (by positivity) (by positivity)
    rw [hs]
    dsimp [c] at *
    nlinarith
  have hprod := prod_le_prod (s := range p) (fun _ _ => mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hc)) hpair
  simp only [prod_mul_distrib, prod_range_reflect, prod_const, card_range] at hprod
  have hpow : c^p ≤ ∏ i ∈ range p, f i := by
    nlinarith [prod_nonneg hf, pow_nonneg (zero_le_one.trans hc) p]
  have telescopes (j : ℕ) (hj : p-1+j ≤ n) :
      (∏ i ∈ range j, f i) * (n.choose (p-1):ℝ) = n.choose (p-1+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ, mul_right_comm, ih (by omega)]
      have h := Nat.choose_succ_right_eq n (p-1+j)
      have hcast := congrArg (Nat.cast : ℕ → ℝ) h
      push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : p-1+j ≤ n)] at hcast
      dsimp [f]
      rw [mul_div_assoc', div_eq_iff (by positivity)]
      simp only [Nat.add_succ]
      convert hcast.symm using 1 <;> ring
  have hh := mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (α := ℝ) (n.choose (p-1)))
  rw [telescopes p (by omega), show p-1+p=2*p-1 by omega] at hh
  simpa only [c, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1.2), ht, Real.rpow_natCast] using hh

private theorem log_factorial_sum (n : ℕ) :
    log (n.factorial:ℝ) = ∑ d ∈ Icc 1 n, ((n/d:ℕ):ℝ) * vonMangoldt d := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let S := Icc 1 (n+1)
    have hS : S = insert (n+1) (Icc 1 n) := by
      ext d
      simp [S]
      omega
    have hz : (∑ d ∈ S, ((n/d:ℕ):ℝ) * vonMangoldt d) = log (n.factorial:ℝ) := by
      rw [hS, sum_insert (by simp : n+1 ∉ Icc 1 n), Nat.div_eq_of_lt (Nat.lt_succ_self n)]
      simp [← ih]
    have hd : S.filter (fun d => d ∣ n+1) = (n+1).divisors := by
      ext d
      simp only [S, mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, by omega⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), Nat.le_of_dvd (by omega) h.1⟩, h.1⟩⟩
    have hs : (∑ d ∈ S, if d ∣ n+1 then vonMangoldt d else 0) = log (n+1:ℕ) := by
      rw [← sum_filter, hd, vonMangoldt_sum]
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), ← hz, ← hs,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro d hd'
    by_cases he : d ∣ n+1
    · rw [Nat.succ_div_of_dvd he]
      simp [he]
      ring
    · rw [Nat.succ_div_of_not_dvd he]
      simp [he]

private noncomputable def combo (n : ℕ) : ℝ :=
  log (n.factorial:ℝ) + log ((n/30:ℕ).factorial:ℝ) -
    log ((n/2:ℕ).factorial:ℝ) - log ((n/3:ℕ).factorial:ℝ) - log ((n/5:ℕ).factorial:ℝ)

private def coef (q : ℕ) : ℤ :=
  (q:ℤ) + ((q/30:ℕ):ℤ) - ((q/2:ℕ):ℤ) - ((q/3:ℕ):ℤ) - ((q/5:ℕ):ℤ)

private theorem coef_bounds (q : ℕ) :
    0 ≤ coef q ∧ coef q ≤ 1 ∧ (1 ≤ q → q ≤ 5 → coef q = 1) := by
  have hmod := Nat.mod_lt q (by decide : 0 < 30)
  have hper : coef q = coef (q % 30) := by
    have h := Nat.mod_add_div q 30
    unfold coef
    omega
  constructor
  · rw [hper]
    interval_cases h : q%30 <;> norm_num [coef]
  constructor
  · rw [hper]
    interval_cases h : q%30 <;> norm_num [coef]
  · intro hq hq'
    interval_cases q <;> norm_num [coef]

private theorem combo_sum (n : ℕ) :
    combo n = ∑ d ∈ Icc 1 n, (coef (n/d):ℝ) * vonMangoldt d := by
  have h (k : ℕ) (hk : 0 < k) : log ((n/k:ℕ).factorial:ℝ) =
      ∑ d ∈ Icc 1 n, (((n/d/k:ℕ):ℝ) * vonMangoldt d) := by
    rw [log_factorial_sum]
    have hs : Icc 1 (n/k) ⊆ Icc 1 n := Icc_subset_Icc_right (Nat.div_le_self _ _)
    rw [sum_subset hs]
    · apply sum_congr rfl
      intro d _
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k d]
    · intro d hd hd'
      have hlt : n/k < d := by simp only [mem_Icc] at hd hd'; omega
      rw [Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.div_eq_of_lt hlt, Nat.cast_zero, zero_mul]
  have h1 := h 1 (by decide)
  simp only [Nat.div_one] at h1
  unfold combo
  rw [h1, h 30 (by decide), h 2 (by decide), h 3 (by decide), h 5 (by decide)]
  simp_rw [← sum_add_distrib, ← sum_sub_distrib, coef, Int.cast_sub, Int.cast_add,
    Int.cast_natCast]
  apply sum_congr rfl
  intro d _
  ring

private theorem combo_bounds (n : ℕ) :
    combo n ≤ ψ (n:ℝ) ∧ ψ (n:ℝ) ≤ combo n + ψ ((n/6:ℕ):ℝ) := by
  rw [combo_sum, Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
  simp only [Nat.floor_natCast]
  have hI (m : ℕ) :
      (∑ d ∈ Icc 0 m, vonMangoldt d) = ∑ d ∈ Icc 1 m, vonMangoldt d := by
    have he : Icc 0 m = insert 0 (Icc 1 m) := by ext d; simp; omega
    rw [he, sum_insert (by simp : 0 ∉ Icc 1 m)]
    simp
  rw [hI, hI]
  constructor
  · apply sum_le_sum
    intro d _
    have hd : (coef (n/d):ℝ) ≤ 1 := by exact_mod_cast (coef_bounds (n/d)).2.1
    simpa using mul_le_mul_of_nonneg_right hd (vonMangoldt_nonneg (n := d))
  · have hsub : Icc 1 (n/6) ⊆ Icc 1 n := Icc_subset_Icc_right (Nat.div_le_self _ _)
    have hpsi :
        (∑ d ∈ Icc 1 (n/6), vonMangoldt d) =
          ∑ d ∈ Icc 1 n, if d ≤ n/6 then vonMangoldt d else 0 := by
      rw [← sum_filter]
      congr 1
      ext d
      simp only [mem_Icc, mem_filter]
      have h := Nat.div_le_self n 6
      omega
    rw [hpsi, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    have hd1 := (mem_Icc.mp hd).1
    have hd2 := (mem_Icc.mp hd).2
    by_cases hle : d ≤ n/6
    · have hd' : 0 ≤ (coef (n/d):ℝ) := by exact_mod_cast (coef_bounds (n/d)).1
      have hp := mul_nonneg hd' (vonMangoldt_nonneg (n := d))
      simp [hle]
      linarith
    · have hq₁ : 1 ≤ n/d := (Nat.le_div_iff_mul_le (by omega)).2 (by simpa)
      have hq₂ : n/d ≤ 5 := by
        have h₁ : n < d*6 := (Nat.div_lt_iff_lt_mul (by norm_num)).mp (by omega : n/6 < d)
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [mul_comm] using h₁))
      simp [hle, (coef_bounds (n/d)).2.2 hq₁ hq₂]

-- The normalization removes the common m log m term before taking the limit.
private lemma factorial_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun m : ℕ => log ((k*m).factorial:ℝ)/m - k*log m) atTop
      (𝓝 ((k:ℝ)*log k-k)) := by
  have hn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp
    (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m hk) tendsto_id)).log
    (by positivity : √π ≠ 0)
  have h₁ := hlog.div_atTop hn
  have h₂ := (tendsto_const_nhds (x := log (2*(k:ℝ)))).div_atTop hn
  have h₃ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  have h := (h₁.add ((h₂.add h₃).const_mul (1/2))).add
    (tendsto_const_nhds (x := (k:ℝ)*log k-k))
  simp only [zero_add, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have he := Stirling.log_stirlingSeq_formula (k*m)
  push_cast at he
  rw [log_div (by positivity) (by positivity), log_exp, log_mul (by positivity : (k:ℝ) ≠ 0) (by positivity : (m:ℝ) ≠ 0),
    ← mul_assoc, log_mul (by positivity) (by positivity)] at he
  change log (Stirling.stirlingSeq (k*m))/m + 1/2*(log (2*(k:ℝ))/m + log m/m) + _ = _
  rw [he]
  field_simp
  ring

private noncomputable def slope : ℝ := 30*log 30-15*log 15-10*log 10-6*log 6

private lemma combo_limit : Tendsto (fun m : ℕ => combo (30*m)/m) atTop (𝓝 slope) := by
  have h := ((((factorial_limit 30 (by decide)).add (factorial_limit 1 (by decide))).sub
    (factorial_limit 15 (by decide))).sub (factorial_limit 10 (by decide))).sub (factorial_limit 6 (by decide))
  convert h using 1
  · ext m
    dsimp [combo]
    rw [show 30*m/30=m by omega, show 30*m/2=15*m by omega,
      show 30*m/3=10*m by omega, show 30*m/5=6*m by omega]
    simp only [one_mul, Nat.cast_one]; ring
  · norm_num [slope]; ring

private lemma prime_blocks : ∀ᶠ m : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ 300*m < p ∧ p ≤ 390*m := by
  have scaled (a : ℕ) (ha : 0 < a) :
      Tendsto (fun m : ℕ => combo (30*(a*m))/m) atTop (𝓝 (slope*a)) := by
    have h := (combo_limit.comp (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m ha) tendsto_id)).mul_const (a:ℝ)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    change combo _ / (↑(a*m):ℝ) * a = _
    push_cast
    field_simp
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have err (a : ℕ) : Tendsto (fun m : ℕ => C*√((a:ℝ)*m)/m) atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    apply ((tendsto_const_nhds (x := C*√(a:ℝ))).div_atTop h).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    rw [sqrt_mul (by positivity)]
    field_simp
    rw [sq_sqrt (by positivity)]
  have gap : 50*log 4 < 3*slope := by
    have h := log_lt_log (by positivity : (0:ℝ) < 4^50*15^45*10^30*6^18)
      (by norm_num1 : (4:ℝ)^50*15^45*10^30*6^18 < 30^90)
    simp (disch := positivity) only [log_mul, log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    unfold slope; linarith
  have h := (((scaled 13 (by decide)).sub (scaled 10 (by decide))).sub (err 390)).sub (err 50)
  have hg := h.eventually_const_lt (show 50*log 4 < _ by norm_num; linarith)
  filter_upwards [hg, eventually_gt_atTop (0:ℕ)] with m hm hm₀
  have hm' : (0:ℝ) < m := by exact_mod_cast hm₀
  have h₁ := (combo_bounds (390*m)).1
  have h₂ := (combo_bounds (300*m)).2
  rw [show 300*m/6=50*m by omega] at h₂
  push_cast at h₁ h₂
  have h₃ := Chebyshev.theta_le_log4_mul_x (show 0 ≤ 50*(m:ℝ) by positivity)
  have hd : θ (300*(m:ℝ)) < θ (390*(m:ℝ)) := by
    change _ < combo (30*(13*m))/m-combo (30*(10*m))/m-C*√((390:ℕ)*m)/m-C*√((50:ℕ)*m)/m at hm
    norm_num only [Nat.cast_ofNat, ← Nat.mul_assoc, Nat.reduceMul] at hm
    field_simp at hm
    rw [mul_comm (m:ℝ) 390] at hm
    linarith [hC (390*m), hC (50*m), Chebyshev.theta_le_psi (300*m)]
  have hn : θ (↑(300*m:ℕ)) < θ (↑(390*m:ℕ)) := by exact_mod_cast hd
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log] at hn
  by_contra! hnone
  have he : (390*m).primesLE = (300*m).primesLE := by
    ext p
    simp only [Nat.mem_primesLE]
    constructor <;> rintro ⟨hle,hp⟩
    · exact ⟨by by_contra! hh; exact (hnone p hp hh).not_ge hle, hp⟩
    · exact ⟨by omega,hp⟩
  simp [he] at hn

private lemma prime_interval : ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ 6*p ≤ n ∧ n ≤ 8*p := by
  have hd : Tendsto (fun n : ℕ => n/2340) atTop atTop := (map_div_atTop_eq_nat _ (by decide)).le
  filter_upwards [hd.eventually prime_blocks,
    eventually_ge_atTop (93600:ℕ)] with n hn hlarge
  obtain ⟨p,hp,hl,hu⟩ := hn
  exact ⟨p,hp,by omega,by omega⟩

end OMA

theorem OMA.solution : type_of% @Erdos704.erdos_704.variants.frankl_wilson := by
  intro ε hε
  filter_upwards [OMA.prime_interval] with n hn
  intro k hk
  obtain ⟨p,hp,h₆,h₈⟩ := hn
  have h : (n.choose (2*p-1):ℝ) ≤ k * (n.choose (p-1):ℝ) := by
    exact_mod_cast OMA.color_bound hp hk
  have hpos := Nat.choose_pos (show p-1 ≤ n by omega)
  exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans
    (le_of_mul_le_mul_right ((OMA.binomial_estimate hp.pos h₆ h₈).trans h) (by positivity))
