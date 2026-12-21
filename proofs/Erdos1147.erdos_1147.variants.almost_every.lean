import FormalConjectures.ErdosProblems.«1147»

namespace OMA.E1147
open MeasureTheory Set Finset Filter
open scoped Topology ENNReal Pointwise Classical

noncomputable section

def uM : Measure ℝ := volume.restrict (Icc 0 1)
instance : IsProbabilityMeasure uM := ⟨by simp [uM, Real.volume_Icc]⟩

def ctr (q : ℕ) (i : Fin q) : ℝ := ((i : ℕ) + 1 / 2) / q
def rad (c : ℝ) (q : ℕ) : ℝ := c / (q : ℝ) ^ 2
def cell (c : ℝ) (q : ℕ) (i : Fin q) : Set ℝ := Ioo (ctr q i - rad c q) (ctr q i + rad c q)
def ev (c : ℝ) (q : ℕ) : Set ℝ := ⋃ i : Fin q, cell c q i
def sep {p q : ℕ} (ij : Fin p × Fin q) : ℤ := (q : ℤ) * (ij.1 : ℕ) - (p : ℤ) * (ij.2 : ℕ) + ((q : ℤ) - p) / 2
def hit (c : ℝ) (q : ℕ) : ℝ → ℝ := (ev c q).indicator fun _ => 1
def totH (c : ℝ) (s : Finset ℕ) (x : ℝ) : ℝ := ∑ q ∈ s, hit c q x
def mnH (c : ℝ) (s : Finset ℕ) : ℝ := ∑ q ∈ s, 2 * c / q
def Approx (x : ℝ) : Prop := ∀ B m : ℕ, ∃ q : ℕ, q.Prime ∧ max B 3 ≤ q ∧ ∃ a : ℤ, Odd a ∧ |(q : ℝ) * x - (a : ℝ) / 2| < (1 / ((m : ℝ) + 2)) / q

lemma ev_meas (c : ℝ) (q : ℕ) : MeasurableSet (ev c q) := MeasurableSet.iUnion fun _ => measurableSet_Ioo
lemma hit_meas (c : ℝ) (q : ℕ) : Measurable (hit c q) := measurable_const.indicator (ev_meas ..)
lemma hit_mem (c : ℝ) (q : ℕ) (x : ℝ) : hit c q x ∈ Icc (0 : ℝ) 1 := by by_cases h : x ∈ ev c q <;> simp [hit, h]
lemma hit_int (c : ℝ) (q : ℕ) : Integrable (hit c q) uM := Integrable.of_mem_Icc 0 1 (hit_meas c q).aemeasurable (Eventually.of_forall (hit_mem c q))
lemma tot_meas (c : ℝ) (s : Finset ℕ) : Measurable (totH c s) := Finset.measurable_sum _ fun _ _ => hit_meas ..
lemma tot_mem (c : ℝ) (s : Finset ℕ) (x : ℝ) : totH c s x ∈ Icc (0 : ℝ) s.card :=
  ⟨sum_nonneg fun q _ => (hit_mem c q x).1, (sum_le_sum fun q _ => (hit_mem c q x).2).trans_eq (by simp)⟩
lemma tot_int (c : ℝ) (s : Finset ℕ) : Integrable (totH c s) uM := Integrable.of_mem_Icc 0 s.card (tot_meas c s).aemeasurable (Eventually.of_forall (tot_mem c s))
lemma tot_sq_int (c : ℝ) (s : Finset ℕ) : Integrable (fun x => totH c s x ^ 2) uM :=
  Integrable.of_mem_Icc 0 ((s.card : ℝ) ^ 2) ((tot_meas c s).pow_const _).aemeasurable
    (Eventually.of_forall fun x => ⟨sq_nonneg _, pow_le_pow_left₀ (tot_mem c s x).1 (tot_mem c s x).2 _⟩)

lemma rad_le {c : ℝ} (hc : c ≤ 1 / 2) {q : ℕ} (hq : 0 < q) : rad c q ≤ (1 / 2) / q := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  exact (div_le_iff₀ (sq_pos_of_pos hqR)).2 (by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hqR.ne']; linarith)

lemma cell_meas {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) {q : ℕ} (hq : 0 < q) (i : Fin q) : uM.real (cell c q i) = 2 * rad c q := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsub : cell c q i ⊆ Icc (0 : ℝ) 1 := fun x hx => by
    have hLo : (1 / 2) / (q : ℝ) ≤ ctr q i := div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]) hqR.le
    have hHi : ctr q i + (1 / 2) / (q : ℝ) ≤ 1 := by
      have : ((i : ℕ) : ℝ) + 1 ≤ q := by exact_mod_cast i.isLt
      rw [ctr, ← add_div]; exact (div_le_iff₀ hqR).2 (by linarith)
    exact ⟨by linarith [hx.1, rad_le hc' hq], by linarith [hx.2, rad_le hc' hq]⟩
  rw [measureReal_def, uM, Measure.restrict_apply (show MeasurableSet (cell c q i) from measurableSet_Ioo), inter_eq_left.2 hsub, cell, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by unfold rad; linarith [div_nonneg hc (sq_nonneg (q : ℝ))])]
  ring

lemma ev_measure {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) {q : ℕ} (hq : 0 < q) : uM.real (ev c q) = 2 * c / q := by
  have hdisj : Pairwise fun i j : Fin q => Disjoint (cell c q i) (cell c q j) := fun i j hij => disjoint_left.2 fun x hi hj => by
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
    change ctr q i - rad c q < x ∧ x < ctr q i + rad c q at hi
    change ctr q j - rad c q < x ∧ x < ctr q j + rad c q at hj
    have hnear : |ctr q i - ctr q j| < 2 * rad c q := abs_lt.2 ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩
    have hgap : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
      · have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
      · have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    have hm : 1 / (q : ℝ) ≤ |ctr q i - ctr q j| := by
      unfold ctr; rw [← sub_div, abs_div, abs_of_pos hqR]
      exact div_le_div_of_nonneg_right (by rwa [show ((i : ℕ) : ℝ) + 1 / 2 - (((j : ℕ) : ℝ) + 1 / 2) = ((i : ℕ) : ℝ) - (j : ℕ) by ring]) hqR.le
    exact (((mul_le_mul_of_nonneg_left (rad_le hc' hq) (by norm_num)).trans_eq (by ring)).trans hm).not_gt hnear
  unfold ev; rw [measureReal_iUnion_fintype (μ := uM) hdisj fun _ => measurableSet_Ioo]
  simp_rw [cell_meas hc hc' hq]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hqR : (q : ℝ) ≠ 0 := by positivity
  unfold rad; field_simp [hqR]

lemma joint_meas {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) {p q : ℕ} (hp : Odd p) (hq : Odd q) (hcop : p.Coprime q) :
    uM.real (ev c p ∩ ev c q) ≤ (2 * c / p) * (2 * c / q) + 4 * c ^ 2 * p / (q : ℝ) ^ 3 + 2 * c / (q : ℝ) ^ 2 := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  let S : Finset (Fin p × Fin q) := univ.filter fun ij => (cell c p ij.1 ∩ cell c q ij.2).Nonempty
  let X := c * ((q : ℝ) / p + (p : ℝ) / q); have hX : 0 ≤ X := by dsimp [X]; positivity
  have hinj : Function.Injective (sep (p := p) (q := q)) := fun i j hij => by
    have hd : (p : ℤ) ∣ (q : ℤ) * (((i.1 : ℕ) : ℤ) - (j.1 : ℕ)) := ⟨((i.2 : ℕ) : ℤ) - (j.2 : ℕ), by unfold sep at hij; linear_combination hij⟩
    have hd' := Int.dvd_of_dvd_mul_right_of_gcd_one hd (by simpa [Nat.Coprime] using hcop)
    have h0 : ((i.1 : ℕ) : ℤ) - (j.1 : ℕ) = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' (by have := i.1.isLt; have := j.1.isLt; omega)
    have hi : i.1 = j.1 := Fin.ext (by omega)
    unfold sep at hij; rw [hi] at hij
    have hj' : ((i.2 : ℕ) : ℤ) = (j.2 : ℕ) := mul_left_cancel₀ (by exact_mod_cast hp.pos.ne' : (p : ℤ) ≠ 0) (by omega)
    exact Prod.ext hi (Fin.ext (by exact_mod_cast hj'))
  have hseq (ij : Fin p × Fin q) : (sep ij : ℝ) = p * q * (ctr p ij.1 - ctr q ij.2) := by
    obtain ⟨u, hu⟩ := hp; obtain ⟨v, hv⟩ := hq
    have hhalf : ((((q : ℤ) - p) / 2 : ℤ) : ℝ) = ((q : ℝ) - p) / 2 := (eq_div_iff (by norm_num)).2 (by exact_mod_cast Int.ediv_mul_cancel (⟨(v : ℤ) - u, by omega⟩ : (2 : ℤ) ∣ (q : ℤ) - p))
    unfold sep ctr; push_cast; rw [hhalf]; field_simp [hpR.ne', hqR.ne']; ring
  have hdist (ij : Fin p × Fin q) (hij : ij ∈ S) : |(sep ij : ℝ)| ≤ X := by
    obtain ⟨x, ha, hb⟩ := (mem_filter.1 hij).2
    change ctr p ij.1 - rad c p < x ∧ x < ctr p ij.1 + rad c p at ha
    change ctr q ij.2 - rad c q < x ∧ x < ctr q ij.2 + rad c q at hb
    rw [hseq, abs_mul, abs_of_pos (mul_pos hpR hqR)]
    exact (mul_le_mul_of_nonneg_left (show |ctr p ij.1 - ctr q ij.2| ≤ rad c p + rad c q from abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩) (by positivity)).trans_eq (by dsimp [X, rad]; field_simp)
  have hcnt : (S.card : ℝ) ≤ 2 * X + 1 := by
    let T := Finset.Icc (-⌊X⌋) ⌊X⌋
    have h1 : S.card ≤ T.card := card_le_card_of_injOn sep (fun ij hij => by
      have hh := abs_le.1 (hdist ij (mem_coe.1 hij))
      exact mem_Icc.2 ⟨by have : -(sep ij) ≤ ⌊X⌋ := Int.le_floor.2 (by push_cast; linarith [hh.1]); omega, Int.le_floor.2 hh.2⟩) hinj.injOn
    have h2 : (T.card : ℤ) = 2 * ⌊X⌋ + 1 := by
      have := Int.floor_nonneg.2 hX; dsimp [T]; rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]; omega
    have h3 : (T.card : ℝ) = 2 * (⌊X⌋ : ℝ) + 1 := by exact_mod_cast h2
    exact (by exact_mod_cast h1 : (S.card : ℝ) ≤ T.card).trans (by linarith [Int.floor_le X])
  have hsub : ev c p ∩ ev c q ⊆ ⋃ ij ∈ S, cell c p ij.1 ∩ cell c q ij.2 := fun x ⟨hp', hq'⟩ => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp'; obtain ⟨j, hj⟩ := mem_iUnion.1 hq'
    exact mem_iUnion₂.2 ⟨(i, j), mem_filter.2 ⟨mem_univ _, x, hi, hj⟩, hi, hj⟩
  have hmass : uM.real (ev c p ∩ ev c q) ≤ (S.card : ℝ) * (2 * rad c q) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans <| (measureReal_biUnion_finset_le ..).trans <|
      (sum_le_sum (g := fun _ => 2 * rad c q) fun ij _ => by rw [← cell_meas hc hc' hq.pos ij.2]; exact measureReal_mono inter_subset_right).trans_eq (by simp)
  refine hmass.trans ((mul_le_mul_of_nonneg_right hcnt (by unfold rad; positivity)).trans_eq ?_)
  dsimp [X, rad]; field_simp; ring

lemma second_mom {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1 / 2) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p) :
    (∫ x, totH c s x ^ 2 ∂uM) ≤ mnH c s ^ 2 + 5 * mnH c s := by
  induction s using Finset.induction_on_max with
  | empty => simp [mnH, totH]
  | insert q s hlt ih =>
    have hqn : q ∉ s := fun h => (hlt q h).false
    have hq := hs q (mem_insert_self ..); have hs' p hp := hs p (mem_insert_of_mem hp)
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq.1.pos
    have hpair : (∫ x, totH c s x * hit c q x ∂uM) ≤ mnH c s * (2 * c / q) + 2 * (2 * c / q) := by
      have hmul : (∫ x, totH c s x * hit c q x ∂uM) = ∑ p ∈ s, uM.real (ev c p ∩ ev c q) := by
        simp_rw [totH, sum_mul, show ∀ p x, hit c p x * hit c q x = (ev c p ∩ ev c q).indicator (fun _ => (1 : ℝ)) x from
          fun p x => by by_cases hp : x ∈ ev c p <;> by_cases hq : x ∈ ev c q <;> simp [hit, hp, hq]]
        rw [integral_finsetSum _ fun _ _ => (integrable_const _).indicator ((ev_meas ..).inter (ev_meas ..))]
        exact sum_congr rfl fun _ _ => by rw [integral_indicator_const _ ((ev_meas ..).inter (ev_meas ..)), smul_eq_mul, mul_one]
      rw [hmul]; let E := (4 * c ^ 2 + 2 * c) / (q : ℝ) ^ 2
      have hcard : (s.card : ℝ) ≤ q := by exact_mod_cast (Finset.card_le_card (show s ⊆ range q from fun p hp => mem_range.2 (hlt p hp))).trans_eq (card_range q)
      calc _ ≤ ∑ p ∈ s, ((2 * c / p) * (2 * c / q) + E) := sum_le_sum fun p hp => by
            obtain ⟨hpp, hp3⟩ := hs' p hp
            have hcop : p.Coprime q := hpp.coprime_iff_not_dvd.2 fun h => hpp.ne_one ((Nat.dvd_prime hq.1).1 h |>.resolve_right (hlt p hp).ne)
            refine (joint_meas hc hc' (hpp.odd_of_ne_two (by omega)) (hq.1.odd_of_ne_two (by omega)) hcop).trans ?_
            rw [add_assoc]; refine add_le_add le_rfl ?_; dsimp [E]; rw [add_div]
            have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast (hlt p hp).le : (p : ℝ) ≤ q) (by positivity : 0 ≤ 4 * c ^ 2)) (by positivity : 0 ≤ (q : ℝ) ^ 3)
            rw [show 4 * c ^ 2 * q / (q : ℝ) ^ 3 = 4 * c ^ 2 / (q : ℝ) ^ 2 by field_simp] at hm
            exact add_le_add hm le_rfl
        _ = mnH c s * (2 * c / q) + (s.card : ℝ) * E := by simp [sum_add_distrib, ← sum_mul, mnH]
        _ ≤ _ := add_le_add le_rfl <| (mul_le_mul_of_nonneg_right hcard (by dsimp [E]; positivity)).trans <| by
            dsimp [E]; rw [show (q : ℝ) * ((4 * c ^ 2 + 2 * c) / (q : ℝ) ^ 2) = (4 * c ^ 2 + 2 * c) / q by field_simp, ← mul_div_assoc]
            exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hc' (show 0 ≤ 4 * c by positivity)]) hqR.le
    have hExp : (fun x => totH c (insert q s) x ^ 2) = fun x => (totH c s x ^ 2 + 2 * (totH c s x * hit c q x)) + hit c q x := by
      funext x; rw [totH, sum_insert hqn, ← totH, add_sq, show hit c q x ^ 2 = hit c q x by by_cases h : x ∈ ev c q <;> simp [hit, h]]; ring
    have iM : Integrable (fun x => totH c s x * hit c q x) uM :=
      Integrable.of_mem_Icc 0 s.card ((tot_meas c s).mul (hit_meas c q)).aemeasurable
        (Eventually.of_forall fun x => ⟨mul_nonneg (tot_mem c s x).1 (hit_mem c q x).1, (mul_le_mul (tot_mem c s x).2 (hit_mem c q x).2 (hit_mem c q x).1 (by positivity)).trans_eq (mul_one _)⟩)
    have hmn : mnH c (insert q s) = 2 * c / q + mnH c s := by rw [mnH, sum_insert hqn]; rfl
    have iAB : Integrable (fun x => totH c s x ^ 2 + 2 * (totH c s x * hit c q x)) uM := (tot_sq_int c s).add (iM.const_mul 2)
    have hhit : (∫ x, hit c q x ∂uM) = 2 * c / q := by
      rw [hit, integral_indicator_const _ (ev_meas ..), smul_eq_mul, mul_one, ev_measure hc hc' hq.1.pos]
    rw [hmn, hExp, integral_add iAB (hit_int c q), integral_add (tot_sq_int c s) (iM.const_mul 2), integral_const_mul, hhit]
    nlinarith only [ih hs', hpair, sq_nonneg (2 * c / (q : ℝ))]

lemma ae_approx : ∀ᵐ x : ℝ, Approx x := by
  have hu : ∀ᵐ x ∂uM, Approx x := by
    unfold Approx; rw [ae_all_iff]; intro B; rw [ae_all_iff]; intro m
    let c : ℝ := 1 / ((m : ℝ) + 2); have hc : 0 < c := by dsimp [c]; positivity
    have hc' : c ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have htail : ∀ᵐ x ∂uM, ∃ q : ℕ, q.Prime ∧ max B 3 ≤ q ∧ x ∈ ev c q := by
      let B' := max B 3
      let P (q : ℕ) := q.Prime ∧ B' ≤ q; let W := (⋃ q : Subtype P, ev c q)ᶜ
      have hW : MeasurableSet W := (MeasurableSet.iUnion fun _ => ev_meas ..).compl
      have hμ : uM.real W = 0 := by
        by_contra h; have hpos : 0 < uM.real W := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
        have hbig : ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ B' ≤ p) ∧ 5 / uM.real W < mnH c s := by
          let f (p : ℕ) := if p.Prime ∧ B' ≤ p then 1 / (p : ℝ) else 0
          let g (p : ℕ) := if p.Prime ∧ p < B' then 1 / (p : ℝ) else 0
          have hg : Summable g := summable_of_ne_finset_zero (s := range B') fun p hp => by simp [g, not_lt.2 (not_lt.1 (mem_range.not.1 hp))]
          have hnf : ¬ Summable f := fun hs => not_summable_one_div_on_primes <|
            (show (fun p => f p + g p) = Set.indicator {p : ℕ | p.Prime} (fun p => 1 / (p : ℝ)) by
              funext p; by_cases hP : p.Prime <;> by_cases hB : B' ≤ p <;> simp [f, g, hP, hB, not_lt.2, lt_of_not_ge]) ▸ hs.add hg
          obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, (5 / uM.real W) / (2 * c) < ∑ p ∈ s, f p := by
            by_contra! h; exact hnf (summable_of_sum_le (fun p => by simp [f]; split_ifs <;> positivity) h)
          refine ⟨s.filter fun p => p.Prime ∧ B' ≤ p, fun _ hp => (mem_filter.1 hp).2, ?_⟩
          have hmn : mnH c (s.filter fun p => p.Prime ∧ B' ≤ p) = 2 * c * ∑ p ∈ s, f p := by
            unfold mnH; rw [mul_sum, sum_filter]
            refine sum_congr rfl fun p _ => ?_
            by_cases h : p.Prime ∧ B' ≤ p
            · simp only [f, if_pos h]; ring
            · simp only [f, if_neg h, mul_zero]
          rw [hmn, mul_comm]; exact (div_lt_iff₀ (by positivity)).1 hs
        obtain ⟨s, hs, hmn⟩ := hbig; let M := mnH c s; have hM : 0 < M := (div_pos (by norm_num) hpos).trans hmn
        have hZ : (∫ x, totH c s x ∂uM) = M := by
          unfold totH M mnH; rw [integral_finsetSum _ fun _ _ => hit_int ..]
          exact sum_congr rfl fun q hq => by rw [hit, integral_indicator_const _ (ev_meas ..), smul_eq_mul, mul_one, ev_measure hc.le hc' (hs q hq).1.pos]
        have hZ2 := second_mom hc.le hc' s fun p hp => ⟨(hs p hp).1, (le_max_right B 3).trans (hs p hp).2⟩
        have heq : (fun x => (totH c s x - M) ^ 2) = fun x => totH c s x ^ 2 - 2 * M * totH c s x + M ^ 2 := by funext x; ring
        have hL : M ^ 2 * uM.real W ≤ ∫ x, (totH c s x - M) ^ 2 ∂uM := by
          rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const (μ := uM) (M ^ 2) hW]
          refine integral_mono ((integrable_const _).indicator hW) (heq ▸ ((tot_sq_int c s).sub ((tot_int c s).const_mul _)).add (integrable_const _)) fun x => ?_
          by_cases hx : x ∈ W
          · simp [hx, show totH c s x = 0 from sum_eq_zero fun q hq => by simp [hit, show x ∉ ev c q from fun hm => hx (mem_iUnion.2 ⟨⟨q, hs q hq⟩, hm⟩)]]
          · simpa only [indicator_of_notMem hx] using sq_nonneg (totH c s x - M)
        have hR : (∫ x, (totH c s x - M) ^ 2 ∂uM) ≤ 5 * M := by
          have iAB : Integrable (fun x => totH c s x ^ 2 - 2 * M * totH c s x) uM := (tot_sq_int c s).sub ((tot_int c s).const_mul _)
          rw [heq, integral_add iAB (integrable_const (M ^ 2)), integral_sub (tot_sq_int c s) ((tot_int c s).const_mul _),
            integral_const_mul, hZ, integral_const]; simp [measureReal_def]; linarith only [hZ2]
        nlinarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ hpos).1 hmn) hM, hL.trans hR]
      rw [ae_iff, show {x : ℝ | ¬ ∃ q : ℕ, q.Prime ∧ max B 3 ≤ q ∧ x ∈ ev c q} = W by ext x; simp [W, P, B', and_assoc]]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 hμ
    filter_upwards [htail] with x ⟨q, hq, hqB, hx⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx; let a : ℤ := 2 * ((i : ℕ) : ℤ) + 1
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    have hEq : (a : ℝ) / 2 = q * ctr q i := by unfold a ctr; push_cast; field_simp
    refine ⟨q, hq, hqB, a, ⟨(i : ℕ), by ring⟩, ?_⟩
    rw [hEq, ← mul_sub, abs_mul, abs_of_pos hqR]
    exact (mul_lt_mul_of_pos_left (show |x - ctr q i| < rad c q from abs_lt.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩) hqR).trans_eq (by dsimp [c, rad]; field_simp)
  have h1 := (ae_restrict_iff' measurableSet_Icc).1 hu
  have hAll : ∀ᵐ x : ℝ, ∀ z : ℤ, x - z ∈ Icc (0 : ℝ) 1 → Approx (x - z) := ae_all_iff.2 fun z => by
    have hp := measurePreserving_add_right (volume : Measure ℝ) (-(z : ℝ))
    simpa only [sub_eq_add_neg] using ae_of_ae_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact h1)
  filter_upwards [hAll] with x hx
  have hApp := hx ⌊x⌋ ⟨sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one x]⟩
  intro B m; obtain ⟨q, hq, hqB, p, ⟨u, hu'⟩, herr⟩ := hApp B m
  exact ⟨q, hq, hqB, p + 2 * ⌊x⌋ * q, ⟨u + ⌊x⌋ * q, by rw [hu']; ring⟩, by push_cast; convert herr using 2; ring⟩

lemma fails_basis {α : ℝ} (hi : Irrational α) (hApp : Approx α) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) :
    ¬ (Erdos1147.recurrenceSet α ε).IsAsymptoticAddBasisOfOrder 2 := fun hB => by
  rw [Set.isAsymptoticAddBasisOfOrder_two_iff, cofinite_eq_atTop] at hB
  obtain ⟨K, hK⟩ := eventually_atTop.1 hB
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hε.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  have irGap {x : ℝ} (hx : Irrational x) : ∃ d > (0 : ℝ), ∀ z : ℤ, d ≤ |x - z| := by
    have hl : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le _) (hx.ne_int _).symm
    refine ⟨min (x - ⌊x⌋) (⌊x⌋ + 1 - x), lt_min (sub_pos.2 hl) (sub_pos.2 (Int.lt_floor_add_one _)), fun z => ?_⟩
    by_cases hz : z ≤ ⌊x⌋
    · have : (z : ℝ) ≤ ⌊x⌋ := by exact_mod_cast hz
      rw [abs_of_nonneg (by linarith)]; exact (min_le_left ..).trans (by linarith)
    · have : (⌊x⌋ : ℝ) + 1 ≤ z := by exact_mod_cast (by omega : ⌊x⌋ + 1 ≤ z)
      have := Int.lt_floor_add_one x
      rw [abs_of_nonpos (by linarith)]; exact (min_le_right ..).trans (by linarith)
  have uGap : ∀ M : ℕ, ∃ d > (0 : ℝ), ∀ n, 1 ≤ n → n ≤ M → ∀ z : ℤ, d ≤ |α * (n : ℝ) ^ 2 + 1 / 2 - z| := fun M => by
    induction M with
    | zero => exact ⟨1, by norm_num, fun _ h1 h2 => by omega⟩
    | succ M ih =>
      obtain ⟨d, hd, h⟩ := ih
      have hin : Irrational (α * ((M + 1 : ℕ) : ℝ) ^ 2 + 1 / 2) := by
        convert irrational_add_ratCast_iff (q := (1 / 2 : ℚ)).2 (show Irrational (α * (((M + 1) ^ 2 : ℕ) : ℝ)) from irrational_mul_natCast_iff.2 ⟨pow_ne_zero _ (by omega), hi⟩) using 1
        push_cast; norm_num
      obtain ⟨e, he, hnew⟩ := irGap hin
      refine ⟨min d e, lt_min hd he, fun n hn hnM z => ?_⟩
      by_cases h1 : n ≤ M
      · exact (min_le_left ..).trans (h n hn h1 z)
      · have : n = M + 1 := by omega
        subst this; exact (min_le_right ..).trans (hnew z)
  obtain ⟨d, hd, hSmall⟩ := uGap N
  let T := min (1 / 8 : ℝ) (d / 4); have hT : 0 < T := lt_min (by norm_num) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hε.eventually (gt_mem_nhds hT))
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hT
  have hc : (1 : ℝ) / ((j : ℝ) + 2) < T := (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hj
  obtain ⟨q, hq, hqB, p, hp, hErr⟩ := hApp (max K (N + M)) j
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  obtain ⟨n, hn, m, hm, hnm⟩ := mem_add.1 (hK q (by omega))
  have noPair (n m : ℕ) (hn : n ∈ Erdos1147.recurrenceSet α ε) (hm : m ∈ Erdos1147.recurrenceSet α ε) (hle : n ≤ m) (hs : n + m = q) : False := by
    let z := round (α * (n : ℝ) ^ 2); let w := round (α * (m : ℝ) ^ 2); let e := ((q : ℝ) * α - (p : ℝ) / 2) * (q - 2 * n)
    have he : |e| < T := by
      have hqn : (n : ℝ) ≤ q := by exact_mod_cast (by omega : n ≤ q)
      have ha : |(q : ℝ) - 2 * n| ≤ q := abs_le.2 ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
      calc |e| ≤ |(q : ℝ) * α - (p : ℝ) / 2| * q := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
        _ < (1 / ((j : ℝ) + 2) / q) * q := mul_lt_mul_of_pos_right hErr hqR
        _ = 1 / ((j : ℝ) + 2) := div_mul_cancel₀ _ hqR.ne'
        _ < T := hc
    obtain ⟨a, ha⟩ := hq.odd_of_ne_two (by omega); obtain ⟨r, hr⟩ := hp.mul (⟨(a : ℤ) - n, by omega⟩ : Odd ((q : ℤ) - 2 * n))
    have hrR : (p : ℝ) * (q - 2 * n) = 2 * (r : ℝ) + 1 := by exact_mod_cast hr
    have hEq : α * (m : ℝ) ^ 2 = α * (n : ℝ) ^ 2 + r + 1 / 2 + e := by
      dsimp [e]; rw [show (q : ℝ) = n + m by exact_mod_cast hs.symm] at hrR ⊢; linear_combination (1 / 2 : ℝ) * hrR
    have he' := abs_lt.1 he
    by_cases hlg : N ≤ n
    · have hz := abs_lt.1 (hn.2.trans (hN n hlg)); have hw := abs_lt.1 (hm.2.trans (hN m (hlg.trans hle)))
      have hh : (1 / 2 : ℝ) ≤ |((w - z - r : ℤ) : ℝ) - 1 / 2| := by
        by_cases h0 : w - z - r ≤ 0
        · have : ((w - z - r : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h0
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : (1 : ℝ) ≤ ((w - z - r : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ w - z - r)
          rw [abs_of_nonneg (by linarith)]; linarith
      push_cast at hh
      exact (abs_lt.2 ⟨by linarith [he'.1, hz.1, hw.2, min_le_left (1 / 8 : ℝ) (d / 4)], by linarith [he'.2, hz.2, hw.1, min_le_left (1 / 8 : ℝ) (d / 4)]⟩ : |(w : ℝ) - z - r - 1 / 2| < 1 / 2).not_ge hh
    · have hw := abs_lt.1 (hm.2.trans (hM m (by omega)))
      have hG := hSmall n hn.1 (by omega) (w - r); rw [Int.cast_sub] at hG
      exact (abs_lt.2 ⟨by linarith [he'.2, hw.1, min_le_right (1 / 8 : ℝ) (d / 4)], by linarith [he'.1, hw.2, min_le_right (1 / 8 : ℝ) (d / 4)]⟩ : |α * (n : ℝ) ^ 2 + 1 / 2 - ((w : ℝ) - r)| < d).not_ge hG
  rcases le_total n m with h | h
  · exact noPair n m hn hm h hnm
  · exact noPair m n hm hn h (by omega)

end
end OMA.E1147

open MeasureTheory Filter

theorem OMA.solution : type_of% @Erdos1147.erdos_1147.variants.almost_every := fun ε hε => by
  have hi : ∀ᵐ x : ℝ, Irrational x := by
    rw [ae_iff, show {x : ℝ | ¬ Irrational x} = Set.range (fun q : ℚ => (q : ℝ)) by ext x; simp [Irrational]]
    exact (Set.countable_range _).measure_zero volume
  filter_upwards [OMA.E1147.ae_approx, hi] with x hA hI _
  exact OMA.E1147.fails_basis hI hA ε hε
