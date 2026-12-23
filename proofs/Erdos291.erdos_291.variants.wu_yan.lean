import FormalConjectures.ErdosProblems.«291»
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Fourier.AddCircleMulti

namespace OMA.E291
open Set Filter Finset MeasureTheory UnitAddTorus
open scoped Topology BigOperators Classical
noncomputable section

private lemma good_digit {p n e : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (he : 1 ≤ e) (hn₁ : (p - 1) * p ^ e ≤ n) (hn₂ : n < p * p ^ e) :
    1 < (Erdos291.a n).gcd (Erdos291.L n) := by
  let : Fact p.Prime := ⟨hp⟩
  let D := p ^ e; let C := Erdos291.L n
  have hD : 0 < D := pow_pos hp.pos _
  have dvdL {t} (h1 : 1 ≤ t) (h2 : t ≤ n) : t ∣ C := Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨h1, h2⟩)
  have hDn : D ≤ n := (show D ≤ (p - 1) * D by simpa using Nat.mul_le_mul_right D (show 1 ≤ p - 1 by omega)).trans hn₁
  have hpD : p ∣ D := dvd_pow_self p (by omega); have hDC : D ∣ C := dvdL (by omega) hDn
  have hdiv : n / D = p - 1 := le_antisymm (by have := (Nat.div_lt_iff_lt_mul hD).2 hn₂; omega) ((Nat.le_div_iff_mul_le hD).2 hn₁)
  have hzero (k) (hk : k ∈ Finset.Icc 1 n) (h : ¬ D ∣ k) : ((C / k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 <| by
    by_contra! hc; exact h (((hp.coprime_iff_not_dvd.2 hc).pow_left e).dvd_of_dvd_mul_right <| by rw [Nat.mul_div_cancel' (dvdL (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2)]; exact hDC)
  have hnz (m) (hm : m ∈ Finset.Icc 1 (p - 1)) : ((C / (m * D) : ℕ) : ZMod p) = ((C / D : ℕ) : ZMod p) * (m : ZMod p)⁻¹ := by
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_Icc.1 hm
    have hmd : m * D ∣ C := dvdL (Nat.mul_pos (by omega) hD) ((Nat.mul_le_mul_right D hm₂).trans hn₁)
    have hmZ : (m : ZMod p) ≠ 0 := fun H => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 H)
    refine mul_right_cancel₀ hmZ ?_; rw [mul_assoc, inv_mul_cancel₀ hmZ, mul_one, ← Nat.cast_mul]; congr 1
    exact Nat.eq_of_mul_eq_mul_left hD (by calc D * (C / (m * D) * m) = (m * D) * (C / (m * D)) := by ring
      _ = C := Nat.mul_div_cancel' hmd
      _ = D * (C / D) := (Nat.mul_div_cancel' hDC).symm)
  have hinv : (∑ m ∈ Finset.Icc 1 (p - 1), ((m : ZMod p)⁻¹)) = 0 := by
    have heq : (∑ m ∈ Finset.Icc 1 (p - 1), ((m : ZMod p)⁻¹)) = ∑ m ∈ Finset.Icc 1 (p - 1), -((m : ZMod p)⁻¹) :=
      sum_bij (fun m _ => p - m) (fun m hm => Finset.mem_Icc.2 (by have := Finset.mem_Icc.1 hm; omega))
        (fun a ha b hb h => by have := (Finset.mem_Icc.1 ha).2; have := (Finset.mem_Icc.1 hb).2; omega)
        (fun b hb => ⟨p - b, Finset.mem_Icc.2 (by have := Finset.mem_Icc.1 hb; omega), by have := Finset.mem_Icc.1 hb; omega⟩)
        (fun m hm => by rw [Nat.cast_sub (((Finset.mem_Icc.1 hm).2).trans (Nat.sub_le _ _)), ZMod.natCast_self, zero_sub, inv_neg, neg_neg])
    rw [sum_neg_distrib] at heq
    have h2 : (2 : ZMod p) ≠ 0 := fun h => not_le_of_gt hp₂ (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).1 (show ((2 : ℕ) : ZMod p) = 0 from h)))
    exact mul_left_cancel₀ h2 (by linear_combination heq)
  have hsum : ((Erdos291.a n : ℕ) : ZMod p) = 0 := by
    simp only [Erdos291.a, Nat.cast_sum]; change (∑ k ∈ Finset.Icc 1 n, ((C / k : ℕ) : ZMod p)) = 0
    rw [← sum_filter_add_sum_filter_not (Finset.Icc 1 n) (D ∣ ·), sum_eq_zero fun k hk => hzero k (mem_filter.1 hk).1 (mem_filter.1 hk).2, add_zero]
    have ssum : (∑ k ∈ (Finset.Icc 1 n).filter (D ∣ ·), ((C / k : ℕ) : ZMod p)) = ∑ m ∈ Finset.Icc 1 (p - 1), ((C / (m * D) : ℕ) : ZMod p) :=
      (sum_bij (fun m _ => m * D) (fun m hm => mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.mul_pos (by have := (Finset.mem_Icc.1 hm).1; omega) hD, (Nat.mul_le_mul_right D (Finset.mem_Icc.1 hm).2).trans hn₁⟩, dvd_mul_left _ _⟩)
        (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hD h)
        (fun k hk => by
          obtain ⟨hm, m, rfl⟩ := mem_filter.1 hk; obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hm
          exact ⟨m, Finset.mem_Icc.2 ⟨by by_contra! h; simp [show m = 0 by omega] at h₁, by rw [← hdiv, Nat.le_div_iff_mul_le hD, mul_comm]; exact h₂⟩, mul_comm _ _⟩)
        (fun _ _ => rfl)).symm
    rw [ssum, sum_congr rfl hnz, ← mul_sum, hinv, mul_zero]
  have hLpos : 0 < C := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun k hk => Nat.ne_of_gt (Finset.mem_Icc.1 hk).1)
  exact lt_of_lt_of_le (by omega : 1 < p) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hLpos) (Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ _).1 hsum) (hpD.trans hDC)))

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

private def flow {ι : Type*} (α : ι → ℝ) (t : ℝ) : UnitAddTorus ι := fun i => ((t * α i : ℝ) : UnitAddCircle)

private lemma flow_hits {ι : Type*} [Fintype ι] (α : ι → ℝ) (hα : LinearIndependent ℚ α)
    {U : Set (UnitAddTorus ι)} (hU : IsOpen U) (hne : U.Nonempty) : ∃ᶠ t : ℝ in atTop, flow α t ∈ U := by
  have fadd (s t : ℝ) : flow α (s + t) = flow α s + flow α t := funext fun i => by
    change (((s + t) * α i : ℝ) : UnitAddCircle) = ↑(s * α i) + ↑(t * α i); rw [add_mul, QuotientAddGroup.mk_add]
  let K : Set (UnitAddTorus ι) := ⋂ R : ℝ, closure {z | ∃ t ≥ R, flow α t = z}
  have hK : K.Nonempty := by
    dsimp [K]
    apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    · exact fun R S => ⟨max R S, closure_mono fun _ ⟨t, ht, e⟩ => ⟨t, (le_max_left _ _).trans ht, e⟩, closure_mono fun _ ⟨t, ht, e⟩ => ⟨t, (le_max_right _ _).trans ht, e⟩⟩
    · exact fun R => ⟨flow α R, subset_closure ⟨R, le_rfl, rfl⟩⟩
    · exact fun _ => isClosed_closure.isCompact
    · exact fun _ => isClosed_closure
  have hsh (t : ℝ) : (· + flow α t) '' K = K := by
    have hm (s : ℝ) : MapsTo (· + flow α s) K K := fun z hz => mem_iInter.2 fun R =>
      (show MapsTo (· + flow α s) {x | ∃ u ≥ R - s, flow α u = x} {x | ∃ u ≥ R, flow α u = x} from fun _ ⟨u, hu, e⟩ => ⟨u + s, by linarith, by rw [← e, fadd]⟩).closure
        (continuous_id.add continuous_const) (mem_iInter.1 hz (R - s))
    refine subset_antisymm (hm t).image_subset fun x hx => ⟨x + flow α (-t), hm (-t) hx, ?_⟩
    change (x + flow α (-t)) + flow α t = x
    rw [add_assoc, ← fadd, neg_add_cancel, show flow α 0 = 0 from funext fun i => by change (((0 : ℝ) * α i : ℝ) : UnitAddCircle) = 0; simp, add_zero]
  let g : C(UnitAddTorus ι, ℂ) := ⟨fun z => (Metric.infDist z K : ℂ), Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt K)⟩
  have hg (z t) : g (z + flow α t) = g z := by
    change (Metric.infDist (z + flow α t) K : ℂ) = _; congr 1
    have ht := Metric.infDist_image (x := z) (t := K) (isometry_add_right (flow α t)); rwa [hsh t] at ht
  have hzero (n : ι → ℤ) (hn : n ≠ 0) : mFourierCoeff g n = 0 := by
    have hfr : (∑ i : ι, ((-n i : ℤ) : ℝ) * α i) ≠ 0 := fun h => neg_ne_zero.2 hn <| funext fun i => by
      have hZ := (linearIndependent_iff'.1 hα) univ (fun i => ((-n i : ℤ) : ℚ)) (by simpa [Rat.smul_def] using h)
      exact_mod_cast hZ i (mem_univ i)
    let t := 1 / (2 * ∑ i : ι, ((-n i : ℤ) : ℝ) * α i)
    have ht : mFourier (-n) (flow α t) ≠ 1 := by
      have he : (∑ i : ι, 2 * (Real.pi : ℂ) * Complex.I * ((-n i : ℤ) : ℂ) * ((t * α i : ℝ) : ℂ)) = (Real.pi : ℂ) * Complex.I := by
        have ht' : 2 * t * (∑ i : ι, ((-n i : ℤ) : ℝ) * α i) = 1 := by dsimp [t]; field_simp
        have htC := congrArg (fun x : ℝ => (x : ℂ)) ht'; push_cast at htC
        calc _ = (Real.pi : ℂ) * Complex.I * (2 * (t : ℂ) * ∑ i : ι, ((-n i : ℤ) : ℂ) * (α i : ℂ)) := by
              simp only [mul_sum, Complex.ofReal_mul]; exact sum_congr rfl fun _ _ => by ring
          _ = _ := by push_cast; rw [htC, mul_one]
      simp only [flow, mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Pi.neg_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum, he, Complex.exp_pi_mul_I]
      norm_num
    unfold mFourierCoeff
    have H := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus ι))) (fun x => mFourier (-n) x • g x) (flow α t)
    simp only [hg, smul_eq_mul] at H
    have hmul (x) : mFourier (-n) (x + flow α t) = mFourier (-n) (flow α t) * mFourier (-n) x := by
      simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, prod_mul_distrib]; exact mul_comm _ _
    simp only [hmul, mul_assoc, integral_const_mul] at H
    simpa [smul_eq_mul] using (mul_eq_zero.1 (by linear_combination H : (mFourier (-n) (flow α t) - 1) * ∫ x, mFourier (-n) x * g x = 0)).resolve_left (sub_ne_zero.2 ht)
  have hconst (z) : g z = mFourierCoeff g 0 :=
    (hasSum_mFourier_series_apply_of_summable (hasSum_single 0 hzero).summable z).unique
      (by simpa [mFourier_zero] using hasSum_single (f := fun n => mFourierCoeff g n • mFourier n z) 0 fun n hn => by rw [hzero n hn, zero_smul])
  obtain ⟨y, hy⟩ := hK
  have hKall (z) : z ∈ K := ((isClosed_iInter fun _ => isClosed_closure).mem_iff_infDist_zero ⟨y, hy⟩).2 <|
    (Complex.ofReal_injective ((hconst z).trans (hconst y).symm)).trans (Metric.infDist_zero_of_mem hy)
  rw [frequently_atTop]; intro R; obtain ⟨z, hz⟩ := hne
  obtain ⟨_, hy', t, ht, rfl⟩ := mem_closure_iff.1 (mem_iInter.1 (hKall z) R) U hU hz
  exact ⟨t, ht, hy'⟩

private def goodCount (N : ℕ) := ((Finset.Icc 1 N).filter fun n => 1 < Nat.gcd (Erdos291.a n) (Erdos291.L n)).card

private lemma freq_good (hα : LinearIndependent ℚ fun p : Nat.Primes => 1 / Real.log (p : ℝ))
    {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 2) : ∃ᶠ N : ℕ in atTop, 1 - 2 * η ≤ (goodCount N : ℝ) / N := by
  let two : Nat.Primes := ⟨2, Nat.prime_two⟩
  have ⟨S0, hS0⟩ : ∃ S : Finset Nat.Primes, 2 * (-Real.log η) + 1 < ∑ p ∈ S, 1 / (p : ℝ) := by
    by_contra! h; exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) h)
  let S := S0.erase two
  have hS : ∀ p ∈ S, 2 < (p : ℕ) := fun p hp => by
    have : (p : ℕ) ≠ 2 := fun h => (mem_erase.1 hp).1 (Subtype.ext h); have := p.2.two_le; omega
  have hsum : -Real.log η ≤ ∑ p ∈ S, 1 / (2 * (p : ℝ)) := by
    have h1 : (∑ p ∈ S0, 1 / (p : ℝ)) ≤ (∑ p ∈ S, 1 / (p : ℝ)) + 1 := by
      by_cases ht : two ∈ S0
      · rw [← sum_erase_add _ _ ht]; exact add_le_add_right (by norm_num [two]) _
      · rw [show S = S0 from erase_eq_of_notMem ht]; linarith
    have h2 : (∑ p ∈ S, 1 / (p : ℝ)) = 2 * ∑ p ∈ S, 1 / (2 * (p : ℝ)) := by
      rw [mul_sum]; refine sum_congr rfl fun p _ => ?_
      have : (p : ℝ) ≠ 0 := by exact_mod_cast p.2.ne_zero
      field_simp
    linarith
  let d (p : Nat.Primes) := 1 / (2 * (p : ℝ))
  have ⟨b, hb⟩ : ∃ b : Nat.Primes → ℝ, ∀ u ∈ Ico (-(∑ i ∈ S, d i)) 0, ∃ i ∈ S, u ∈ Icc (b i - d i) (b i) := by
    induction S using Finset.induction with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | insert i S hi ih =>
      obtain ⟨b, hb⟩ := ih; let T := ∑ j ∈ S, d j
      refine ⟨Function.update b i (-T), fun u hu => ?_⟩
      have lo : -(d i + T) ≤ u := by simpa [sum_insert hi, T] using hu.1
      by_cases h : -T ≤ u
      · obtain ⟨j, hj, hU⟩ := hb u ⟨h, hu.2⟩
        exact ⟨j, mem_insert_of_mem hj, by simpa [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))] using hU⟩
      · exact ⟨i, mem_insert_self _ _, by rw [Function.update_self]; exact ⟨by linarith, le_of_not_ge h⟩⟩
  have hfreq : ∃ᶠ t : ℝ in atTop, ∀ p ∈ S, ∃ k : ℕ, 2 ≤ k ∧
      (k : ℝ) * Real.log (p : ℝ) - 1 / (p : ℝ) ≤ t + b p - 1 / (2 * (p : ℝ)) ∧ t + b p < (k : ℝ) * Real.log (p : ℝ) := by
    let α (p : ↥S) : ℝ := 1 / Real.log ((p : Nat.Primes) : ℝ)
    let ctr (p : ↥S) := (-b p - 1 / (4 * ((p : Nat.Primes) : ℝ))) * α p
    let rad (p : ↥S) := (1 / (8 * ((p : Nat.Primes) : ℝ))) * α p
    have hlog (p : ↥S) : 0 < Real.log ((p : Nat.Primes) : ℝ) := Real.log_pos (by exact_mod_cast p.1.2.one_lt)
    have hrad (p : ↥S) : 0 < rad p := by
      have : (0 : ℝ) < p.1 := by exact_mod_cast p.1.2.pos
      exact mul_pos (by positivity) (one_div_pos.2 (hlog p))
    let U : Set (UnitAddTorus ↥S) := Set.pi Set.univ fun p => (fun x : ℝ => (x : UnitAddCircle)) '' Ioo (ctr p - rad p) (ctr p + rad p)
    have hU : IsOpen U := isOpen_set_pi finite_univ fun _ _ => QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have hUne : U.Nonempty := ⟨fun p => (ctr p : UnitAddCircle), fun p _ => ⟨ctr p, ⟨by linarith [hrad p], by linarith [hrad p]⟩, rfl⟩⟩
    have hlg : ∀ᶠ t : ℝ in atTop, ∀ p : ↥S, Real.log ((p : Nat.Primes) : ℝ) ≤ t + b p := by
      simpa using (eventually_all_finite (I := (Set.univ : Set ↥S)) finite_univ).2 fun p _ =>
        (eventually_ge_atTop (Real.log ((p : Nat.Primes) : ℝ) - b p)).mono fun t ht => show Real.log ((p : Nat.Primes) : ℝ) ≤ t + b p by linarith
    refine ((flow_hits α (hα.comp _ Subtype.val_injective) hU hUne).and_eventually hlg).mono ?_
    rintro t ⟨ht, hlg'⟩ p hp
    let i : ↥S := ⟨p, hp⟩
    obtain ⟨v, hv, hvEq⟩ := ht i (mem_univ i)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hvEq.symm)
    rw [zsmul_eq_mul, mul_one] at hk
    have hl : 0 < Real.log (p : ℝ) := hlog i
    have hc : ctr i * Real.log (p : ℝ) = -b p - 1 / (4 * (p : ℝ)) := by dsimp [ctr, α, i]; field_simp
    have hr : rad i * Real.log (p : ℝ) = 1 / (8 * (p : ℝ)) := by dsimp [rad, α, i]; field_simp
    have hk' : t = v * Real.log (p : ℝ) + (k : ℝ) * Real.log (p : ℝ) := by
      have h := congrArg (· * Real.log (p : ℝ)) (show t * α i = v + k by linarith)
      dsimp [α, i] at h; rw [mul_assoc, one_div_mul_cancel hl.ne', mul_one, add_mul] at h; exact h
    have hlow := mul_lt_mul_of_pos_right hv.1 hl; have hhigh := mul_lt_mul_of_pos_right hv.2 hl
    rw [sub_mul, hc, hr] at hlow; rw [add_mul, hc, hr] at hhigh
    have hpR : (0 : ℝ) < p := by exact_mod_cast p.2.pos
    have hf2 : (1 : ℝ) / (2 * (p : ℝ)) = 4 * (1 / (8 * (p : ℝ))) := by field_simp; norm_num
    have hf4 : (1 : ℝ) / (4 * (p : ℝ)) = 2 * (1 / (8 * (p : ℝ))) := by field_simp; norm_num
    have hf8 : (1 : ℝ) / (p : ℝ) = 8 * (1 / (8 * (p : ℝ))) := by field_simp
    have hku : t + b p < (k : ℝ) * Real.log (p : ℝ) := by linarith
    have hk2 : 2 ≤ k := by
      by_contra! h; have h1 : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
      exact not_lt_of_ge (mul_le_of_le_one_left hl.le h1) ((hlg' i).trans_lt hku)
    have hcast : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ k)
    exact ⟨k.toNat, by omega, by rw [hcast, hf2, hf8]; linarith, by rw [hcast]; exact hku⟩
  rw [frequently_atTop]; intro M
  obtain ⟨t, hbands, ht⟩ := (hfreq.and_eventually (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (3 / η + (M : ℝ) + 2)))).exists
  let E := Real.exp t; let N := ⌊E⌋₊; let L := ⌈η * E⌉₊
  have hE : 0 < E := Real.exp_pos t
  have hE₁ : E < (N : ℝ) + 1 := Nat.lt_floor_add_one E; have hE₂ : (N : ℝ) ≤ E := Nat.floor_le hE.le
  have hL₁ : η * E ≤ L := Nat.le_ceil _; have hL₂ : (L : ℝ) < η * E + 1 := Nat.ceil_lt_add_one (by positivity)
  have hnM : (M : ℝ) ≤ N := by linarith [show 0 < 3 / η by positivity]
  have hηN : 3 ≤ η * N := by linarith [(div_le_iff₀ hη).1 (show 3 / η ≤ N by linarith [show (0 : ℝ) ≤ M by positivity])]
  have hL : 1 ≤ L := by
    have : 0 < L := by exact_mod_cast (mul_pos hη hE).trans_le hL₁
    omega
  have hLle : (L : ℝ) ≤ 2 * η * N := by nlinarith [mul_lt_mul_of_pos_left hE₁ hη]
  have hLN : L ≤ N := by exact_mod_cast hLle.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  have hN : (0 : ℝ) < N := by by_contra! h; linarith [mul_nonpos_of_nonneg_of_nonpos hη.le h]
  have hsub : Finset.Ico L N ⊆ (Finset.Icc 1 N).filter fun n => 1 < Nat.gcd (Erdos291.a n) (Erdos291.L n) := fun n hn => by
    obtain ⟨hln, hnn⟩ := Finset.mem_Ico.1 hn
    have hn0 : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hlo : Real.log η + t ≤ Real.log n := by
      have h := (Real.strictMonoOn_log.le_iff_le (mul_pos hη hE) hnR).2 (hL₁.trans (by exact_mod_cast hln))
      rwa [Real.log_mul hη.ne' hE.ne', Real.log_exp] at h
    have hhi : Real.log n < t := by simpa [E] using Real.log_lt_log hnR ((show (n : ℝ) < N by exact_mod_cast hnn).trans_le hE₂)
    obtain ⟨p, hp, hpu⟩ := hb (Real.log n - t) ⟨by linarith, by linarith⟩
    obtain ⟨k, hk, hkl, hkh⟩ := hbands p hp
    have hp2 := hS p hp; have pp : (0 : ℝ) < p := by exact_mod_cast p.2.pos
    have hp' : 0 < (p : ℝ) - 1 := by exact_mod_cast (show 0 < (p : ℤ) - 1 by omega)
    have hr : 0 < 1 - 1 / (p : ℝ) := sub_pos.2 ((div_lt_one pp).2 (by exact_mod_cast (show 1 < (p : ℕ) by omega)))
    have hl : Real.log ((p : ℝ) - 1) ≤ Real.log p - 1 / (p : ℝ) := by
      have H := Real.log_le_sub_one_of_pos hr; rw [show (p : ℝ) - 1 = p * (1 - 1 / p) by field_simp, Real.log_mul pp.ne' hr.ne']; linarith
    have hkc : ((k - 1 : ℕ) : ℝ) + 1 = k := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    have hrlo : (p - 1) * (p : ℕ) ^ (k - 1) ≤ n := by
      have h : Real.log (((p - 1) * (p : ℕ) ^ (k - 1) : ℕ) : ℝ) ≤ Real.log n := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ (p : ℕ)), Nat.cast_one, Nat.cast_pow, Real.log_mul hp'.ne' (pow_ne_zero _ pp.ne'), Real.log_pow]
        have := hpu.1; dsimp [d] at this; nlinarith only [hl, hkl, this, congrArg (· * Real.log p) hkc]
      have hpos : (0 : ℝ) < (((p - 1) * (p : ℕ) ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (show 0 < (p : ℕ) - 1 by omega) (pow_pos p.2.pos _)
      exact_mod_cast (Real.strictMonoOn_log.le_iff_le hpos hnR).1 h
    have hrhi : n < (p : ℕ) * (p : ℕ) ^ (k - 1) := by
      have h : Real.log n < Real.log (((p : ℕ) * (p : ℕ) ^ (k - 1) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul pp.ne' (pow_ne_zero _ pp.ne'), Real.log_pow]
        have := hpu.2; nlinarith only [hkh, this, congrArg (· * Real.log p) hkc]
      have hpos : (0 : ℝ) < (((p : ℕ) * (p : ℕ) ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos p.2.pos (pow_pos p.2.pos _)
      exact_mod_cast (Real.strictMonoOn_log.lt_iff_lt hnR hpos).1 h
    exact mem_filter.2 ⟨Finset.mem_Icc.2 (by omega), good_digit p.2 hp2 (by omega) hrlo hrhi⟩
  have hR : ((N - L : ℕ) : ℝ) ≤ goodCount N := by exact_mod_cast (by simpa [goodCount, Nat.card_Ico] using Finset.card_le_card hsub : N - L ≤ goodCount N)
  rw [Nat.cast_sub hLN] at hR
  exact ⟨N, by exact_mod_cast hnM, (le_div_iff₀ hN).2 (by nlinarith)⟩

theorem main : type_of% @Erdos291.erdos_291.variants.wu_yan := fun hα => by
  change atTop.limsup (fun N : ℕ => ((goodCount N : ℝ) / (N : ℝ) : EReal)) = 1
  refine le_antisymm (limsup_le_of_le (h := ?_)) ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hc : goodCount N ≤ N := by simpa [goodCount, Nat.card_Icc] using card_filter_le (s := Finset.Icc 1 N) fun n => 1 < Nat.gcd (Erdos291.a n) (Erdos291.L n)
    rw [← EReal.coe_div, ← EReal.coe_one, EReal.coe_le_coe_iff]
    exact (div_le_one (by exact_mod_cast (show 0 < N by omega))).2 (by exact_mod_cast hc)
  · by_contra! h
    obtain ⟨y, hyl, hyu⟩ := EReal.exists_between_coe_real h
    have hy : y < 1 := EReal.coe_lt_coe_iff.1 (by simpa using hyu)
    let η := min (1 / 4 : ℝ) ((1 - y) / 4)
    have hη : 0 < η := lt_min (by norm_num) (by linarith)
    exact not_le_of_gt hyl (le_limsup_of_frequently_le' <|
      (freq_good hα hη ((min_le_left _ _).trans_lt (by norm_num))).mono fun _ hn =>
        EReal.coe_le_coe_iff.2 ((show y ≤ 1 - 2 * η by linarith [min_le_right (1 / 4 : ℝ) ((1 - y) / 4)]).trans hn))

end
end OMA.E291

theorem OMA.solution : type_of% @Erdos291.erdos_291.variants.wu_yan := OMA.E291.main
