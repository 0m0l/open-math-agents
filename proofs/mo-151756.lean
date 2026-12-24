import OMAStatements.S_mo_151756
import Mathlib

open OMA.S_mo_151756
open Set MeasureTheory
open scoped BigOperators

namespace OMA.P_mo_151756

theorem pointwise (x : ℝ) (n : ℤ) :
    (x - 1 / 2 - (⌊x⌋ : ℝ)) ^ 2 ≤ (x - 1 / 2 - (n : ℝ)) ^ 2 ∧
    ((⌊x⌋ : ℝ) < x → n ≠ ⌊x⌋ →
      (x - 1 / 2 - (⌊x⌋ : ℝ)) ^ 2 < (x - 1 / 2 - (n : ℝ)) ^ 2) ∧
    (x - 1 / 2 - (⌊x⌋ : ℝ)) ^ 2 ≤ 1 / 4 := by
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  have hb : (x - 1 / 2 - (⌊x⌋ : ℝ)) ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂.le)]
  refine ⟨?_, ?_, hb⟩
  · rcases lt_trichotomy n ⌊x⌋ with h | rfl | h
    · have hn : (n : ℝ) + 1 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast (show n + 1 ≤ ⌊x⌋ by omega)
      exact hb.trans (by nlinarith [sq_nonneg (x - 1 - n)])
    · exact le_rfl
    · have hn : (⌊x⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show ⌊x⌋ + 1 ≤ n by omega)
      exact hb.trans (by nlinarith [sq_nonneg ((n : ℝ) - x)])
  · intro hx hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hc : (n : ℝ) + 1 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast (show n + 1 ≤ ⌊x⌋ by omega)
      exact hb.trans_lt (by nlinarith [sq_nonneg (x - 1 - n)])
    · have hc : (⌊x⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show ⌊x⌋ + 1 ≤ n by omega)
      exact hb.trans_lt (by nlinarith [sq_nonneg ((n : ℝ) - x)])

theorem lower {a : ℕ → ℝ} (ha : IsBeurlingSystem a) (i : ℕ) : 2 ≤ a i :=
  ha.2.1.trans (ha.1.monotone (Nat.zero_le i))

theorem factor_le {a : ℕ → ℝ} (ha : IsBeurlingSystem a) {e : ℕ →₀ ℕ}
    {i : ℕ} (hi : i ∈ e.support) : a i ^ e i ≤ beurlingVal a e := by
  classical
  unfold beurlingVal Finsupp.prod
  rw [← Finset.prod_erase_mul _ _ hi]
  exact le_mul_of_one_le_left (pow_nonneg (by linarith [lower ha i]) _)
    (Finset.one_le_prod fun j _ => one_le_pow₀ (by linarith [lower ha j]))

theorem atom_le {a : ℕ → ℝ} (ha : IsBeurlingSystem a) {e : ℕ →₀ ℕ}
    {i : ℕ} (hi : i ∈ e.support) : a i ≤ beurlingVal a e :=
  (le_self_pow₀ (by linarith [lower ha i]) (Finsupp.mem_support_iff.mp hi)).trans (factor_le ha hi)

theorem count_finite {a : ℕ → ℝ} (ha : IsBeurlingSystem a) (x : ℝ) :
    {e : ℕ →₀ ℕ | beurlingVal a e ≤ x}.Finite := by
  obtain ⟨N, hN⟩ := ha.2.2 x
  obtain ⟨B, hB⟩ := exists_nat_gt x
  have hs (e : {e : ℕ →₀ ℕ | beurlingVal a e ≤ x}) {i : ℕ} (hi : i ∈ e.val.support) : i < N :=
    lt_of_not_ge fun h => (hN.trans_le (ha.1.monotone h)).not_ge ((atom_le ha hi).trans e.property)
  have hb (e : {e : ℕ →₀ ℕ | beurlingVal a e ≤ x}) (i : ℕ) : e.val i < B + 1 := by
    by_cases hi : i ∈ e.val.support
    · have hp : ((e.val i : ℕ) : ℝ) < (2 : ℝ) ^ e.val i := by exact_mod_cast (e.val i).lt_two_pow_self
      have hq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (lower ha i) (e.val i)
      exact (Nat.cast_lt.mp (hp.trans ((hq.trans ((factor_le ha hi).trans e.property)).trans_lt hB))).step
    · simp [Finsupp.notMem_support_iff.mp hi]
  let f (e : {e : ℕ →₀ ℕ | beurlingVal a e ≤ x}) (i : Fin N) : Fin (B + 1) :=
    ⟨e.val i, hb e i⟩
  refine Set.finite_coe_iff.mp (Finite.of_injective f ?_)
  intro e g h
  apply Subtype.ext
  ext i
  by_cases hi : i < N
  · exact congrArg Fin.val (congrFun h ⟨i, hi⟩)
  · rw [Finsupp.notMem_support_iff.mp (fun hm => hi (hs e hm)),
        Finsupp.notMem_support_iff.mp (fun hm => hi (hs g hm))]

theorem nth_mono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem prime_system : IsBeurlingSystem primeSeq := by
  refine ⟨fun _ _ h => Nat.cast_lt.mpr (nth_mono h), by simp [primeSeq], ?_⟩
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact ⟨n, hn.trans_le (Nat.cast_le.mpr (nth_mono.id_le n))⟩

theorem prime_count (x : ℝ) (hx : 1 ≤ x) : beurlingCount primeSeq x = Nat.floor x := by
  let p := Nat.nth Nat.Prime
  have hp : p.Injective := nth_mono.injective
  let m (e : ℕ →₀ ℕ) := e.mapDomain p
  let v (e : ℕ →₀ ℕ) : ℕ := (m e).prod (· ^ ·)
  have hv (e) : (v e : ℝ) = beurlingVal primeSeq e := by
    change (↑((e.mapDomain p).prod (· ^ ·)) : ℝ) = _
    rw [Finsupp.prod_mapDomain_index_inj hp]
    simp only [Finsupp.prod, Nat.cast_prod, Nat.cast_pow, beurlingVal, primeSeq, p]
  have hf (e) : (v e).factorization = m e := by
    apply Nat.prod_pow_factorization_eq_self
    intro i hi
    rw [show m e = e.embDomain ⟨p, hp⟩ from (Finsupp.embDomain_eq_mapDomain ⟨p, hp⟩ e).symm,
      Finsupp.support_embDomain] at hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  unfold beurlingCount
  calc
    _ = (Icc 1 (Nat.floor x)).ncard := ?_
    _ = _ := by simp
  refine Set.ncard_congr (fun e _ => v e) (fun e he => ⟨?_, ?_⟩) (fun e g _ _ h => ?_) ?_
  · change 1 ≤ (e.mapDomain p).prod (· ^ ·)
    rw [Finsupp.prod_mapDomain_index_inj hp]
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).ne_zero)
  · exact Nat.le_floor ((hv e).trans_le he)
  · exact Finsupp.mapDomain_injective hp ((hf e).symm.trans ((congrArg Nat.factorization h).trans (hf g)))
  · intro n hn
    have hn₀ : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn.1
    have hr : ↑n.factorization.support ⊆ Set.range p := fun _ hi =>
      Nat.subset_range_nth (Nat.prime_of_mem_primeFactors hi)
    let e := Finsupp.comapDomain p n.factorization hp.injOn
    have he : v e = n := by
      change (Finsupp.mapDomain p e).prod (· ^ ·) = n
      rw [Finsupp.mapDomain_comapDomain p hp _ hr, Nat.prod_factorization_pow_eq_self hn₀]
    exact ⟨e, by rw [Set.mem_setOf_eq, ← hv, he]; exact (Nat.le_floor_iff (by linarith)).mp hn.2, he⟩

theorem count_gap {a b : ℕ → ℝ} (ha : IsBeurlingSystem a) (hb : IsBeurlingSystem b)
    {k : ℕ} (hprev : ∀ i < k, a i = b i) {x : ℝ} (hx : a k ≤ x) (hy : x < b k) :
    beurlingCount b x < beurlingCount a x := by
  classical
  have support_lt (e : ℕ →₀ ℕ) (he : beurlingVal b e ≤ x) (i) (hi : i ∈ e.support) : i < k :=
    lt_of_not_ge fun h => hy.not_ge ((hb.1.monotone h).trans ((atom_le hb hi).trans he))
  unfold beurlingCount
  apply Set.ncard_lt_ncard _ (count_finite ha x)
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro e he
    have hv : beurlingVal a e = beurlingVal b e := by
      exact Finset.prod_congr rfl fun i hi => by
        change a i ^ e i = b i ^ e i
        rw [hprev i (support_lt e he i hi)]
    exact hv.trans_le he
  · intro heq
    have hs : (Finsupp.single k 1 : ℕ →₀ ℕ) ∈ {e | beurlingVal a e ≤ x} := by
      simpa [beurlingVal, Finsupp.prod_single_index] using hx
    rw [← heq] at hs
    exact hy.not_ge (by simpa [beurlingVal, Finsupp.prod_single_index] using hs)

theorem mismatch {a : ℕ → ℝ} (ha : IsBeurlingSystem a) (hne : a ≠ primeSeq) :
    ∃ l u : ℝ, 1 ≤ l ∧ l < u ∧ ∀ x ∈ Ioo l u, beurlingCount a x ≠ Nat.floor x := by
  classical
  have h : ∃ k, a k ≠ primeSeq k := by simpa [funext_iff] using hne
  have hp : ∀ i < Nat.find h, a i = primeSeq i := fun i hi => not_not.mp (Nat.find_min h hi)
  rcases lt_or_gt_of_ne (Nat.find_spec h) with hlt | hlt
  · exact ⟨_, _, by linarith [lower ha (Nat.find h)], hlt, fun x hx => by
      rw [← prime_count x (by linarith [hx.1, lower ha (Nat.find h)])]
      exact (count_gap ha prime_system hp hx.1.le hx.2).ne.symm⟩
  · exact ⟨_, _, by linarith [lower prime_system (Nat.find h)], hlt, fun x hx => by
      rw [← prime_count x (by linarith [hx.1, lower prime_system (Nat.find h)])]
      exact (count_gap prime_system ha (fun i hi => (hp i hi).symm) hx.1.le hx.2).ne⟩

theorem integrand_measurable {a : ℕ → ℝ} (ha : IsBeurlingSystem a) (s : ℝ) :
    Measurable (fun x => ENNReal.ofReal (beurlingFrac a x ^ 2 / x ^ (2 * s + 1))) := by
  have h : Monotone (fun x : ℝ => (beurlingCount a x : ℝ)) := fun x y hxy =>
    Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ he => he.trans hxy) (count_finite ha y))
  unfold beurlingFrac
  have hm := h.measurable
  apply Measurable.ennreal_ofReal
  apply Measurable.div
  · exact ((measurable_id.sub measurable_const).sub hm).pow_const 2
  · fun_prop

theorem interval_witness {P : ℝ → Prop} (hP : ∀ᵐ x ∂volume.restrict (Ioi (1 : ℝ)), P x)
    {l u : ℝ} (hl : 1 ≤ l) (hu : l < u) :
    ∃ x ∈ Ioo l u, P x ∧ (⌊x⌋ : ℝ) < x := by
  have hs : Ioo l u ⊆ Ioi 1 := fun _ hx => hl.trans_lt hx.1
  haveI : (ae (volume.restrict (Ioo l u))).NeBot :=
    ae_restrict_neBot.mpr (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hu)).ne')
  have hQ : ∀ᵐ x ∂volume, (⌊x⌋ : ℝ) < x := by
    simpa only [Int.floor_lt_self_iff] using (countable_range (Int.cast : ℤ → ℝ)).ae_notMem volume
  exact ((ae_restrict_mem measurableSet_Ioo).and
    ((hP.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))).and
      (hQ.filter_mono ae_restrict_le))).exists

end OMA.P_mo_151756

open OMA.P_mo_151756

theorem OMA.solution : type_of% @OMA.S_mo_151756.main := by
  refine ⟨fun x _ n => pointwise x n, ⟨prime_system, fun _ => count_finite, prime_count, ?_⟩, ?_⟩
  · intro a ha
    constructor
    · intro h
      by_contra hne
      obtain ⟨l, u, hl, hu, hd⟩ := mismatch ha hne
      exact hd ((l + u) / 2) ⟨by linarith, by linarith⟩ (h _ (by linarith))
    · rintro rfl
      exact prime_count
  intro s hs
  let μ := volume.restrict (Ioi (1 : ℝ))
  let f (a : ℕ → ℝ) (x : ℝ) := ENNReal.ofReal (beurlingFrac a x ^ 2 / x ^ (2 * s + 1))
  have hf {a} (ha : IsBeurlingSystem a) : Measurable (f a) := integrand_measurable ha s
  have hbase (x : ℝ) (hx : 1 < x) :
      beurlingFrac primeSeq x = x - 1 / 2 - (⌊x⌋ : ℝ) := by
    rw [beurlingFrac, prime_count x hx.le, natCast_floor_eq_intCast_floor (by linarith)]
  have hpos (x : ℝ) (hx : 1 < x) : 0 < x ^ (2 * s + 1) := Real.rpow_pos_of_pos (by linarith) _
  have hfinite : j2Criterion primeSeq s < ⊤ := by
    have hi : Integrable (fun x : ℝ => (1 / 4 : ℝ) * x ^ (-(2 * s + 1))) μ :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -(2 * s + 1) < -1)
        (by norm_num : (0 : ℝ) < 1)).const_mul _
    have hb : ∫⁻ x, ENNReal.ofReal ((1 / 4 : ℝ) * x ^ (-(2 * s + 1))) ∂μ < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi
        (fun x hx => mul_nonneg (by norm_num)
          (Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)))).mp hi.2
    refine lt_of_le_of_lt (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi ?_)) hb
    intro x hx
    change f primeSeq x ≤ _
    apply ENNReal.ofReal_le_ofReal
    rw [hbase x hx, Real.rpow_neg (by linarith [mem_Ioi.mp hx]), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (pointwise x 0).2.2 (hpos x hx).le
  refine ⟨?_, hfinite, ?_, ?_⟩
  · by_contra hn
    have hz : ∫⁻ x, f primeSeq x ∂μ = 0 := le_antisymm (not_lt.mp hn) bot_le
    obtain ⟨x, hx, he, _⟩ :=
      interval_witness ((lintegral_eq_zero_iff (hf prime_system)).mp hz)
        (le_refl 1) (by norm_num : (1 : ℝ) < 3 / 2)
    have hfloor : ⌊x⌋ = 1 := Int.floor_eq_iff.mpr ⟨by simpa using hx.1.le, by norm_num; linarith [hx.2]⟩
    exact (show 0 < f primeSeq x from ENNReal.ofReal_pos.mpr
      (div_pos (sq_pos_of_ne_zero (by rw [hbase x hx.1, hfloor]; push_cast; linarith [hx.2]))
        (hpos x hx.1))).ne' he
  all_goals
    intro a ha
    have hle : f primeSeq ≤ᵐ[μ] f a := ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      apply ENNReal.ofReal_le_ofReal
      rw [hbase x hx]
      exact div_le_div_of_nonneg_right
        (by simpa [beurlingFrac] using (pointwise x (beurlingCount a x)).1) (hpos x hx).le
  · exact lintegral_mono_ae hle
  · refine ⟨?_, fun h => h ▸ rfl⟩
    intro h
    by_contra hne
    have hz : ∫⁻ x, f a x - f primeSeq x ∂μ = 0 := by
      rw [lintegral_sub (hf prime_system) hfinite.ne hle]
      exact tsub_eq_zero_of_le h.le
    obtain ⟨l, u, hl, hu, hd⟩ := mismatch ha hne
    obtain ⟨x, hx, he, hfloor⟩ :=
      interval_witness ((lintegral_eq_zero_iff ((hf ha).sub (hf prime_system))).mp hz) hl hu
    have hx' := hl.trans_lt hx.1
    have hne' : (beurlingCount a x : ℤ) ≠ ⌊x⌋ := by
      rw [← Int.natCast_floor_eq_floor (by linarith : 0 ≤ x)]
      exact_mod_cast hd x hx
    have hlt : f primeSeq x < f a x := by
      apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
      rw [hbase x hx']
      exact div_lt_div_of_pos_right
        (by simpa [beurlingFrac] using (pointwise x (beurlingCount a x)).2.1 hfloor hne') (hpos x hx')
    exact hlt.not_ge (tsub_eq_zero_iff_le.mp he)
