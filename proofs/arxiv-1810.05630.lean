import OMAStatements.S_arxiv_1810_05630

-- The indefinite parameter region admits coherent rank-one packets on the unit time interval.

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology BigOperators
noncomputable section
namespace X1Strich
open OMA.S_arxiv_1810_05630

private abbrev CircleR := AddCircle (1 : ℝ)
private abbrev Tor (n : ℕ) := Fin n → CircleR

local instance circleProb : IsProbabilityMeasure (volume : Measure CircleR) :=
  ⟨UnitAddCircle.measure_univ⟩

private def row (i j : ℤ) : Tor 3 →+ CircleR where
  toFun x := i • x 0 + j • x 1 + x 2
  map_zero' := by simp
  map_add' x y := by simp [smul_add]; abel

private theorem row_cont (i j : ℤ) : Continuous (row i j) := by
  change Continuous fun x : Tor 3 => i • x 0 + j • x 1 + x 2
  fun_prop

private theorem row_pres (i j : ℤ) :
    MeasurePreserving (row i j) volume volume := by
  apply AddMonoidHom.measurePreserving (row_cont i j)
  · intro x
    exact ⟨![0,0,x], by simp [row]⟩
  · simp

private theorem row_pair_pres (i j k l : ℤ) (hd : i ≠ k ∨ j ≠ l) :
    MeasurePreserving ((row i j).prod (row k l)) volume volume := by
  change MeasurePreserving _ volume ((volume : Measure CircleR).prod volume)
  apply AddMonoidHom.measurePreserving
  · exact (row_cont i j).prodMk (row_cont k l)
  · rintro ⟨x,y⟩
    rcases hd with h | h
    · let u : CircleR := DivisibleBy.div (y-x) (k-i)
      have hu : k • u - i • u = y-x := by
        rw [← sub_smul]
        exact DivisibleBy.div_cancel _ (sub_ne_zero.mpr h.symm)
      refine ⟨![u,0,x-i • u], Prod.ext ?_ ?_⟩
      · simp [row]
      · change k • u + l • (0 : CircleR) + (x-i • u) = y
        simp only [smul_zero, add_zero]
        calc
          _ = x + (k • u - i • u) := by abel
          _ = y := by rw [hu]; abel
    · let u : CircleR := DivisibleBy.div (y-x) (l-j)
      have hu : l • u - j • u = y-x := by
        rw [← sub_smul]
        exact DivisibleBy.div_cancel _ (sub_ne_zero.mpr h.symm)
      refine ⟨![0,u,x-j • u], Prod.ext ?_ ?_⟩
      · simp [row]
      · change k • (0 : CircleR) + l • u + (x-j • u) = y
        simp only [smul_zero, zero_add]
        calc
          _ = x + (l • u - j • u) := by abel
          _ = y := by rw [hu]; abel
  · simp

private theorem row_indep (i j k l : ℤ) (hd : i ≠ k ∨ j ≠ l) :
    IndepFun (row i j) (row k l) (volume : Measure (Tor 3)) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  have h := (row_pair_pres i j k l hd).measure_preimage (hA.prod hB).nullMeasurableSet
  change volume ((row i j) ⁻¹' A ∩ (row k l) ⁻¹' B) = volume (A ×ˢ B) at h
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, (row_pres i j).measure_preimage hA.nullMeasurableSet,
    (row_pres k l).measure_preimage hB.nullMeasurableSet]

private def charRow {d : ℕ} (v : Fin d → ℤ) : Tor d →+ CircleR where
  toFun x := ∑ i, v i • x i
  map_zero' := by simp
  map_add' x y := by simp [smul_add, Finset.sum_add_distrib]

private theorem character_pres {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) :
    MeasurePreserving (charRow v) volume volume := by
  apply AddMonoidHom.measurePreserving
  · change Continuous fun x : Tor d => ∑ i, v i • x i
    fun_prop
  · have hi : ∃ i, v i ≠ 0 := by simpa [funext_iff] using hv
    obtain ⟨i,hi⟩ := hi
    intro x
    let u : CircleR := DivisibleBy.div x (v i)
    refine ⟨Pi.single i u, ?_⟩
    simp only [charRow, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single i]
    · simpa [u] using (DivisibleBy.div_cancel x hi)
    · intro j hj hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  · simp


private def slopeBall {M : ℕ} (c : Fin M × Fin M → CircleR) (h : ℝ)
    (k : Fin M × Fin M) : Set (Tor 3) :=
  row k.1.val k.2.val ⁻¹' Metric.closedBall (c k) h

private lemma no_slope_bound (M : ℕ) (h : ℝ) (hm : 0 < M) (hh : 0 < h) (hs : 2*h ≤ 1)
    (c : Fin M × Fin M → CircleR) :
    volume {s : Tor 3 | ∀ k, s ∉ slopeBall c h k} ≤
      ENNReal.ofReal (1 / ((M : ℝ)^2 * (2*h))) := by
  classical
  let I := Fin M × Fin M
  let E (k : I) := slopeBall c h k
  let X (k : I) := (E k).indicator (fun _ => (1 : ℝ))
  let S := ∑ k, X k
  let m : ℝ := (M:ℝ)^2 * (2*h)
  have hpos : 0 < m := by dsimp [m]; positivity
  have hE (k : I) : MeasurableSet (E k) :=
    measurableSet_closedBall.preimage (row_cont _ _).measurable
  have hLp (k : I) : MemLp (X k) 2 volume :=
    memLp_indicator_const 2 (hE k) 1 (Or.inr (measure_ne_top _ _))
  have hmean (k : I) : (∫ x, X k x) = 2*h := by
    rw [show (∫ x, X k x) = volume.real (E k) from integral_indicator_one (hE k)]
    change (volume ((row _ _) ⁻¹' Metric.closedBall (c k) h)).toReal = _
    rw [(row_pres _ _).measure_preimage measurableSet_closedBall.nullMeasurableSet,
      AddCircle.volume_closedBall, min_eq_right hs, ENNReal.toReal_ofReal (by positivity)]
  have hvar (k : I) : variance (X k) volume ≤ 2*h := by
    apply (variance_le_expectation_sq (hLp k).aestronglyMeasurable).trans_eq
    have heq : X k ^ 2 = X k := by
      funext x
      by_cases hx : x ∈ E k <;> simp [X,hx]
    rw [heq]
    exact hmean k
  have hinde : Set.Pairwise (↑(Finset.univ : Finset I)) fun k l => IndepFun (X k) (X l) volume := by
    intro k _ l _ hkl
    have hd : (k.1.val : ℤ) ≠ l.1.val ∨ (k.2.val : ℤ) ≠ l.2.val := by
      by_contra! hn
      apply hkl
      exact Prod.ext (Fin.ext (by exact_mod_cast hn.1)) (Fin.ext (by exact_mod_cast hn.2))
    have hi := row_indep _ _ _ _ hd
    let g (o : I) := (Metric.closedBall (c o) h).indicator (fun _ => (1 : ℝ))
    have hg (o : I) : Measurable (g o) := measurable_const.indicator measurableSet_closedBall
    have he (o : I) : X o = g o ∘ row o.1.val o.2.val := by
      funext x
      by_cases hx : row o.1.val o.2.val x ∈ Metric.closedBall (c o) h <;>
        simp [X,E,slopeBall,g,hx]
    rw [he k, he l]
    exact hi.comp (hg k) (hg l)
  have hsum : (∫ x, S x) = m := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ (fun k _ => (hLp k).integrable (by norm_num))]
    simp [hmean, m, I, sq, Nat.cast_mul]
  have hv : variance S volume ≤ m := by
    change variance (∑ k, X k) volume ≤ _
    rw [IndepFun.variance_sum (fun k _ => hLp k) hinde]
    calc
      _ ≤ ∑ _k : I, 2*h := Finset.sum_le_sum fun k _ => hvar k
      _ = m := by simp [m, I, sq, Nat.cast_mul]
  have hSlp : MemLp S 2 volume := memLp_finsetSum' _ fun k _ => hLp k
  have hc := meas_ge_le_variance_div_sq hSlp hpos
  rw [hsum] at hc
  refine (measure_mono (t := {x | m ≤ |S x - m|}) ?_).trans <| hc.trans ?_
  · intro x hx
    have hx' : ∀ k, x ∉ E k := hx
    have hz : S x = 0 := by simp [S,X,hx']
    simp [hz,abs_of_pos hpos]
  · apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ m / m^2 := div_le_div_of_nonneg_right hv (sq_nonneg _)
      _ = _ := by change m / m^2 = 1 / m; field_simp

private theorem ae_frequent_hits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : ℕ → Ω → Prop) (b : ℕ → ℝ≥0∞) (hb : Tendsto b atTop (𝓝 0))
    (hp : ∀ n, μ {x | ¬ P n x} ≤ b n) :
    ∀ᵐ x ∂μ, ∃ᶠ n in atTop, P n x := by
  rw [ae_iff]
  let B (k : ℕ) : Set Ω := {x | ∀ n ≥ k, ¬ P n x}
  have hz (k : ℕ) : μ (B k) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply ge_of_tendsto hb
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (measure_mono (s := B k) (t := {x | ¬ P n x}) (fun x hx => hx n hn)).trans (hp n)
  apply measure_mono_null (t := ⋃ k, B k) _ (measure_iUnion_null hz)
  intro x hx
  change ¬ (∃ᶠ n in atTop, P n x) at hx
  simpa [B,Filter.Frequently,Filter.eventually_atTop] using hx

private def gridSize (n : ℕ) : ℕ := (n+1)^4
private def radius (n : ℕ) : ℝ := 1/(1000000 * (gridSize n : ℝ) * (n+1:ℝ)^2)

private theorem ae_torus_rows (c : (n : ℕ) → Fin (gridSize n) × Fin (gridSize n) → CircleR) :
    ∀ᵐ s : Tor 3, ∃ᶠ n in atTop, ∃ k, s ∈ slopeBall (c n) (radius n) k := by
  apply ae_frequent_hits _ (fun n => ENNReal.ofReal (500000 / (n+1 : ℝ)^2))
  · have hN : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hl : Tendsto (fun n : ℕ => (500000 : ℝ)/(n+1:ℝ)^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hN)
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hl
  · intro n
    have hm : 0 < gridSize n := by unfold gridSize; positivity
    have hl : (1 : ℝ) ≤ (n+1:ℝ)^2 := by nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
    have hm' : (1 : ℝ) ≤ gridSize n := by exact_mod_cast hm
    have hr : 2*radius n ≤ 1 := by
      dsimp [radius]
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hm' (sq_nonneg (n+1:ℝ))]
    simp only [not_exists]
    apply (no_slope_bound _ _ hm (by unfold radius; positivity) hr (c n)).trans_eq
    congr 1
    simp [radius,gridSize]
    <;> field_simp
    <;> ring


private def torusProjection (d : ℕ) (x : Fin d → ℝ) : Tor d := fun i => (x i : CircleR)

private theorem cube_pres (d : ℕ) : MeasurePreserving (torusProjection d)
    (volume.restrict (Set.Icc (0 : Fin d → ℝ) 1)) volume := by
  have h : MeasurePreserving ((↑) : ℝ → CircleR) (volume.restrict (Icc (0:ℝ) 1)) volume := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    simpa using UnitAddCircle.measurePreserving_mk 0
  change MeasurePreserving _ ((Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict _) _
  rw [← Set.pi_univ_Icc, Measure.restrict_pi_pi]
  exact measurePreserving_pi (fun _ => _) (fun _ => _) (fun _ => h)

private def dotInt {d : ℕ} (v : Fin d → ℤ) (x : Fin d → ℝ) : ℝ := ∑ i, (v i : ℝ) * x i

private theorem charRow_project {d : ℕ} (v : Fin d → ℤ) (x : Fin d → ℝ) :
    charRow v (torusProjection d x) = (dotInt v x : CircleR) := by
  let f : ℝ →+ CircleR := QuotientAddGroup.mk' _
  change (∑ i, v i • f (x i)) = f (∑ i, (v i : ℝ)*x i)
  rw [map_sum]
  simp_rw [← zsmul_eq_mul, map_zsmul]

private theorem row_project (k l : ℤ) (y : Fin 3 → ℝ) :
    row k l (torusProjection 3 y) = (((k:ℝ)*y 0+(l:ℝ)*y 1+y 2 : ℝ) : CircleR) := by
  let f : ℝ →+ CircleR := QuotientAddGroup.mk' _
  change k • f (y 0) + l • f (y 1) + f (y 2) = f _
  rw [map_add,map_add,← zsmul_eq_mul,← zsmul_eq_mul,map_zsmul,map_zsmul]

private theorem ae_real_rows
    (c : (n : ℕ) → Fin (gridSize n) × Fin (gridSize n) → ℝ) :
    ∀ᵐ y : Fin 3 → ℝ ∂volume.restrict (Icc 0 1), ∃ᶠ n in atTop,
      ∃ (k : Fin (gridSize n) × Fin (gridSize n)) (z : ℤ),
        |(z:ℝ) + ((k.1.val:ℝ)*y 0+(k.2.val:ℝ)*y 1+y 2) - c n k| ≤ radius n := by
  have hf := (cube_pres 3).quasiMeasurePreserving.ae (ae_torus_rows (fun n k => (c n k : CircleR)))
  filter_upwards [hf] with y hy
  apply hy.mono
  rintro n ⟨k,hk⟩
  let a := (k.1.val:ℝ)*y 0+(k.2.val:ℝ)*y 1+y 2
  refine ⟨k, -round (a-c n k), ?_⟩
  change dist (row _ _ (torusProjection 3 y)) (c n k : CircleR) ≤ radius n at hk
  rw [row_project, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at hk
  push_cast at hk ⊢
  simp only [inv_one,one_mul,mul_one] at hk
  convert hk using 2 <;> dsimp [a] <;> ring

private theorem spatial_strip {d : ℕ} (v : Fin d → ℤ) (hv : v ≠ 0) (r : ℝ) (hr : 2*r ≤ 1) :
    (volume.restrict (Icc (0:Fin d → ℝ) 1)) {x | ‖(dotInt v x : CircleR)‖ ≤ r} =
      ENNReal.ofReal (2*r) := by
  have h := ((character_pres hv).comp (cube_pres d)).measure_preimage
    (measurableSet_closedBall (x := (0 : CircleR)) (ε := r)).nullMeasurableSet
  rw [AddCircle.volume_closedBall, min_eq_right hr] at h
  simpa only [Function.comp_def, Set.preimage_setOf_eq, Metric.closedBall, dist_zero_right, charRow_project] using h


private def qform {d : ℕ} (a : Upper d → ℝ) (v : Fin d → ℤ) : ℝ :=
  ∑ i, ∑ j, entry a i j * (v i : ℝ) * (v j : ℝ)

private def mode {d : ℕ} (v : Fin d → ℤ) (m : ℕ) : Fin d → ℤ := fun i => (m:ℤ)*v i

private lemma mode_inj {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) : Function.Injective (mode v) := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by simpa [funext_iff] using hv
  intro a b hab
  have h := congrFun hab i
  change (a:ℤ)*v i = (b:ℤ)*v i at h
  exact_mod_cast mul_right_cancel₀ hi h

private def modes {d : ℕ} (L : ℕ) (v : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  (Finset.range L).image (mode v)

private def packet {d : ℕ} (L : ℕ) (v : Fin d → ℤ) : (Fin d → ℤ) →₀ ℂ :=
  Finsupp.onFinset (modes L v) (fun k => if k ∈ modes L v then 1 else 0)
    (fun k hk => by by_contra hn; simp [hn] at hk)

private lemma packet_supp {d : ℕ} (L : ℕ) (v : Fin d → ℤ) :
    (packet L v).support = modes L v := by
  ext k
  simp [Finsupp.mem_support_iff,packet]

private lemma packet_eval {d : ℕ} {L : ℕ} {v : Fin d → ℤ} {k} (hk : k ∈ modes L v) :
    packet L v k = 1 := by simp [packet,hk]

private lemma packet_mass {d : ℕ} {v : Fin d → ℤ} (hv : v ≠ 0) (L : ℕ) :
    (∑ k ∈ (packet L v).support, ‖packet L v k‖ ^ 2) = L := by
  rw [packet_supp]
  calc
    _ = ∑ _k ∈ modes L v, (1:ℝ) := Finset.sum_congr rfl (fun k hk => by simp [packet_eval hk])
    _ = _ := by simp [modes,Finset.card_image_of_injective _ (mode_inj hv)]

private lemma dot_mode {d : ℕ} (v : Fin d → ℤ) (m : ℕ) (x : Fin d → ℝ) :
    dotInt (mode v m) x = (m:ℝ) * dotInt v x := by
  simp only [dotInt, mode, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma qform_mode {d : ℕ} (a : Upper d → ℝ) (v : Fin d → ℤ) (m : ℕ) :
    qform a (mode v m) = (m:ℝ)^2 * qform a v := by
  simp only [qform, mode, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private def oscillate (r : ℝ) : ℂ := Complex.exp (((2*Real.pi*r : ℝ):ℂ) * Complex.I)

private lemma packet_evolution {d : ℕ} (a : Upper d → ℝ) {v : Fin d → ℤ} (hv : v ≠ 0)
    (L : ℕ) (t : ℝ) (x : Fin d → ℝ) :
    evolution a (packet L v) t x = ∑ m ∈ Finset.range L,
      oscillate ((m:ℝ)*dotInt v x - t*((m:ℝ)^2*qform a v)) := by
  unfold evolution
  rw [packet_supp]
  change (∑ k ∈ modes L v, packet L v k * oscillate (dotInt k x - t*qform a k)) = _
  trans ∑ k ∈ modes L v, oscillate (dotInt k x - t*qform a k)
  · exact Finset.sum_congr rfl fun k hk => by rw [packet_eval hk,one_mul]
  · rw [modes, Finset.sum_image (fun _ _ _ _ h => mode_inj hv h)]
    simp_rw [dot_mode,qform_mode]

private lemma oscillate_re (r : ℝ) (z : ℤ) (hr : |r-(z:ℝ)| ≤ 1/6) :
    (1:ℝ)/2 ≤ (oscillate r).re := by
  have h₁ : |2*Real.pi*(r-z)| ≤ Real.pi/3 := by
    rw [abs_mul, abs_of_pos (show 0 < 2*Real.pi by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*Real.pi by positivity)]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (show Real.pi/3 ≤ Real.pi by linarith [Real.pi_pos]) h₁
  rw [Real.cos_pi_div_three, Real.cos_abs] at hcos
  have h₂ : 2*Real.pi*r = 2*Real.pi*(r-z) + z*(2*Real.pi) := by ring
  simpa [oscillate, Complex.exp_re, h₂,Real.cos_add_int_mul_two_pi] using hcos

private lemma coherent {d : ℕ} (a : Upper d → ℝ) {v : Fin d → ℤ} (hv : v ≠ 0)
    {L : ℕ} (hL : 0 < L) (hq : |qform a v| ≤ 1/(100*(L:ℝ)^2))
    {t : ℝ} (ht : t ∈ Icc 0 1) {x : Fin d → ℝ} (hx : ‖(dotInt v x : CircleR)‖ ≤ 1/(100*L)) :
    (L:ℝ)/2 ≤ ‖evolution a (packet L v) t x‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [packet_evolution a hv, Complex.re_sum]
  let s := dotInt v x
  have hs : |s-round s| ≤ 1/(100*(L:ℝ)) := by
    simpa only [AddCircle.norm_eq, inv_one, one_mul, mul_one,s] using hx
  calc
    (L:ℝ)/2 = ∑ _m ∈ Finset.range L, (1:ℝ)/2 := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      have hmL : (m:ℝ) ≤ L := by exact_mod_cast (Finset.mem_range.mp hm).le
      have h₁ : (m:ℝ)*|s-round s| ≤ 1/100 := by
        calc
          _ ≤ (L:ℝ)*(1/(100*L)) := mul_le_mul hmL hs (abs_nonneg _) (by positivity)
          _ = _ := by field_simp
      have h₂ : |t| * (m:ℝ)^2*|qform a v| ≤ 1/100 := by
        have h₂a : |t| * (m:ℝ)^2 ≤ (L:ℝ)^2 := by
          rw [abs_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)).trans
            (by simpa using pow_le_pow_left₀ (by positivity : 0 ≤ (m:ℝ)) hmL 2)
        calc
          _ ≤ (L:ℝ)^2*(1/(100*L^2)) := mul_le_mul h₂a hq (abs_nonneg _) (sq_nonneg _)
          _ = _ := by field_simp
      apply oscillate_re _ ((m:ℤ)*round s)
      have h₃ := abs_sub_le ((m:ℝ)*(s-round s)) 0 (t*((m:ℝ)^2*qform a v))
      simp only [sub_zero,zero_sub,abs_neg] at h₃
      simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),abs_of_nonneg (sq_nonneg (m:ℝ))] at h₃
      push_cast
      change |(m:ℝ)*s - t*((m:ℝ)^2*qform a v) - (m:ℝ)*round s| ≤ _
      rw [show (m:ℝ)*s - t*((m:ℝ)^2*qform a v) - (m:ℝ)*round s =
        (m:ℝ)*(s-round s) - t*((m:ℝ)^2*qform a v) by ring]
      linarith only [h₁,h₂,h₃, mul_assoc |t| ((m:ℝ)^2) |qform a v|]

private def cubeIntegral {d : ℕ} (a : Upper d → ℝ) (f : (Fin d → ℤ) →₀ ℂ) : ℝ :=
  ∫ t in Icc (0:ℝ) 1, ∫ x in Icc (0 : Fin d → ℝ) 1, ‖evolution a f t x‖ ^ (3:ℕ)

private lemma packet_integral {d : ℕ} (a : Upper d → ℝ) {v : Fin d → ℤ} (hv : v ≠ 0)
    {L : ℕ} (hL : 0 < L) (hq : |qform a v| ≤ 1/(100*(L:ℝ)^2)) :
    (L:ℝ)^2/400 ≤ cubeIntegral a (packet L v) := by
  let μ := (volume : Measure (Fin d → ℝ)).restrict (Icc 0 1)
  let r : ℝ := 1/(100*(L:ℝ))
  let A := {x : Fin d → ℝ | ‖(dotInt v x : CircleR)‖ ≤ r}
  let F (t : ℝ) (x : Fin d → ℝ) := ‖evolution a (packet L v) t x‖ ^ (3:ℕ)
  have hC : Continuous F.uncurry := by
    dsimp [F,Function.uncurry,evolution]
    fun_prop
  have hm : MeasurableSet A := by
    apply isClosed_le _ continuous_const |>.measurableSet
    dsimp [dotInt]
    fun_prop
  have hr : 2*r ≤ 1 := by
    dsimp [r]
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    have : (1:ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hmA : μ A = ENNReal.ofReal (2*r) := spatial_strip v hv _ hr
  have hi (t : ℝ) : Integrable (F t) μ :=
    ((hC.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact isCompact_Icc
  have hinner (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (L:ℝ)^2/400 ≤ ∫ x, F t x ∂μ := by
    calc
      _ = ((L:ℝ)/2)^3 * μ.real A := by
        rw [measureReal_def,hmA,ENNReal.toReal_ofReal (by dsimp [r]; positivity)]
        dsimp [r]
        field_simp
        <;> ring
      _ ≤ ∫ x in A, F t x ∂μ := by
        apply setIntegral_ge_of_const_le_real hm (hmA ▸ ENNReal.ofReal_ne_top) _ (hi t).integrableOn
        intro x hx
        exact pow_le_pow_left₀ (by positivity) (coherent a hv hL hq ht hx) 3
      _ ≤ _ := setIntegral_le_integral (hi t) (.of_forall (fun x => by dsimp [F]; positivity))
  have houter : Continuous fun t => ∫ x, F t x ∂μ :=
    continuous_parametric_integral_of_continuous hC isCompact_Icc
  have h := setIntegral_ge_of_const_le_real (μ := (volume : Measure ℝ)) measurableSet_Icc isCompact_Icc.measure_ne_top hinner
    (houter.continuousOn.integrableOn_compact isCompact_Icc)
  simpa [cubeIntegral,F,μ,Real.volume_real_Icc] using h


private abbrev Rest := Fin 7 → ℝ
private abbrev Shear := Fin 3 → ℝ
private abbrev Raw := Rest × Shear
private abbrev Slots := Fin 7 ⊕ Fin 3

private def slot (u : Upper 4) : Slots :=
  !![Sum.inl 0,Sum.inr 0,Sum.inr 1,Sum.inr 2;
     Sum.inr 0,Sum.inl 1,Sum.inl 2,Sum.inl 3;
     Sum.inr 1,Sum.inl 2,Sum.inl 4,Sum.inl 5;
     Sum.inr 2,Sum.inl 3,Sum.inl 5,Sum.inl 6] u.1.1 u.1.2

private def address : Slots → Upper 4 := Sum.elim
  ![⟨(0,0),by decide⟩,⟨(1,1),by decide⟩,⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,
    ⟨(2,2),by decide⟩,⟨(2,3),by decide⟩,⟨(3,3),by decide⟩]
  ![⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩]

private def slotEquiv : Slots ≃ Upper 4 where
  toFun := address
  invFun := slot
  left_inv := by decide
  right_inv := by decide

private def unpack (p : Raw) (u : Upper 4) : ℝ := Sum.elim p.1 p.2 (slot u)

private theorem unpack_pres : MeasurePreserving unpack volume volume := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Upper 4 => ℝ) slotEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Slots => ℝ))
  convert h using 1
  funext p u
  obtain ⟨i,rfl⟩ := slotEquiv.surjective u
  rw [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  change Sum.elim p.1 p.2 (slotEquiv.symm (slotEquiv i)) = _
  rw [slotEquiv.symm_apply_apply]
  cases i <;> rfl

private def chart (p : Raw) : Raw :=
  let t := p.1
  let y := p.2
  let b := t 0
  (![b,b*y 0*y 0-t 1,b*y 0*y 1-t 2,b*y 0*y 2-t 3,
    b*y 1*y 1-t 4,b*y 1*y 2-t 5,b*y 2*y 2-t 6], fun i => b*y i)

private def inverseChart (p : Raw) : Raw :=
  let a := p.1
  let x := p.2
  let b := a 0
  (![b,x 0*x 0/b-a 1,x 0*x 1/b-a 2,x 0*x 2/b-a 3,
    x 1*x 1/b-a 4,x 1*x 2/b-a 5,x 2*x 2/b-a 6], fun i => x i / b)

private theorem inverse_chart (p : Raw) (hb : p.1 0 ≠ 0) : inverseChart (chart p) = p := by
  apply Prod.ext <;> funext i
  · fin_cases i <;> dsimp [chart,inverseChart] <;> field_simp <;> ring
  · change p.1 0 * p.2 i / p.1 0 = p.2 i
    field_simp

private theorem inverse_diff (p : Raw) (hp : p.1 0 ≠ 0) : DifferentiableAt ℝ inverseChart p := by
  apply DifferentiableAt.prodMk
  · apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> dsimp [inverseChart] <;> fun_prop (disch := assumption)
  · apply differentiableAt_pi.mpr
    intro i
    change DifferentiableAt ℝ (fun q : Raw => q.2 i / q.1 0) p
    fun_prop (disch := assumption)

private theorem ae_chart {P : Raw → Prop} (h : ∀ᵐ p : Raw, P p) :
    ∀ᵐ p : Raw, p.1 0 ≠ 0 → P (chart p) := by
  let B : Set Raw := {p | ¬ P p ∧ p.1 0 ≠ 0}
  have hb : volume B = 0 := measure_mono_null (t := {p | ¬ P p}) (fun _ hx => hx.1) (ae_iff.mp h)
  have hd : DifferentiableOn ℝ inverseChart B := fun p hp => (inverse_diff p hp.2).differentiableWithinAt
  letI : (volume : Measure Raw).IsAddHaarMeasure := by
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure Rest) (volume : Measure Shear)
  rw [ae_iff]
  apply measure_mono_null (t := inverseChart '' B) _
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd hb)
  intro p hp
  change ¬ (p.1 0 ≠ 0 → P (chart p)) at hp
  push Not at hp
  exact ⟨chart p, ⟨hp.2,hp.1⟩,inverse_chart p hp.1⟩

private def center : Rest := ![3/2,3/2,0,0,3/2,0,3/2]
private def restBox : Set Rest := Icc center (fun i => center i + 1/100)
private def shearBox : Set Shear := Icc 0 (fun _ => 1/100)

private lemma restBox_mass : volume restBox ≠ 0 := by
  rw [restBox,Real.volume_Icc_pi]
  simp
private lemma shearBox_mass : volume shearBox ≠ 0 := by
  rw [shearBox,Real.volume_Icc_pi]
  norm_num

private lemma shearBox_sub : shearBox ⊆ Icc (0:Shear) 1 :=
  fun _ h => ⟨h.1, fun i => (h.2 i).trans (by norm_num)⟩

private def diag0 (i : Fin 4) : ℝ := if i = 0 then 3/2 else -(3/2)

private lemma safe_region (a : Upper 4 → ℝ)
    (h : ∀ i j, |entry a i j - (if j=i then diag0 i else 0)| ≤ 1/10) :
    InRegion a := by
  have hd (i) : |diag0 i| = 3/2 := by by_cases hi : i = 0 <;> norm_num [diag0,hi]
  constructor
  · intro u
    obtain ⟨⟨i,j⟩,hij⟩ := u
    have he : entry a i j = a ⟨(i,j),hij⟩ := by simp [entry,min_eq_left hij,max_eq_right hij]
    rw [← he]
    have hh := h i j
    have ha := abs_add_le (entry a i j - (if j=i then diag0 i else 0)) (if j=i then diag0 i else 0)
    rw [sub_add_cancel] at ha
    by_cases hj : j=i <;> simp [hj,hd] at hh ha ⊢ <;> linarith
  · intro e v hv hev
    obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
      (fun i => |v i|) Finset.univ_nonempty
    have hmax (i) : |v i| ≤ |v k| := hk i (Finset.mem_univ _)
    have hkpos : 0 < |v k| := by
      obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by simpa [funext_iff] using hv
      exact (abs_pos.mpr hi).trans_le (hmax i)
    let d (j : Fin 4) := if j=k then diag0 k else 0
    have hq : (e-diag0 k)*v k = ∑ j, (entry a k j-d j)*v j := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hev]
      simp [d,ite_mul]
    have ht : |(e-diag0 k)*v k| ≤ 4/10*|v k| := by
      rw [hq]
      calc
        _ ≤ ∑ j, |(entry a k j-d j)*v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 4, (1/10:ℝ)*|v k| := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul (h k j) (hmax j) (abs_nonneg _) (by norm_num)
        _ = _ := by simp; ring
    rw [abs_mul] at ht
    have he := (mul_le_mul_iff_left₀ hkpos).mp ht
    have hD : |diag0 k| ≤ |e|+|e-diag0 k| := by
      simpa only [sub_sub_cancel,sub_zero,zero_sub,abs_neg] using abs_sub_le e 0 (e-diag0 k)
    linarith [hd k]


private theorem rest_bounds {t : Rest} (ht : t ∈ restBox) :
    (1 ≤ t 0 ∧ t 0 ≤ 2) ∧ ∀ i, 0 ≤ t i ∧ t i ≤ 2 := by
  have hb (i) := And.intro (ht.1 i) (ht.2 i)
  constructor
  · have h := hb 0
    norm_num [center] at h
    constructor <;> linarith
  · intro i
    have hc : 0 ≤ center i ∧ center i ≤ 3/2 := by fin_cases i <;> norm_num [center]
    obtain ⟨lo,hi⟩ := hb i
    change t i ≤ center i + 1/100 at hi
    constructor <;> linarith

private lemma chart_region {t : Rest} {y : Shear} (ht : t ∈ restBox) (hy : y ∈ shearBox) :
    InRegion (unpack (chart (t,y))) := by
  have hb := (rest_bounds ht).1
  have hY (i) : 0 ≤ y i ∧ y i ≤ 1/100 := ⟨hy.1 i,hy.2 i⟩
  have hR (i) : 0 ≤ t 0*y i ∧ t 0*y i ≤ 2/100 := by
    constructor
    · exact mul_nonneg (by linarith [hb.1]) (hY i).1
    · calc
        _ ≤ 2*(1/100:ℝ) := mul_le_mul hb.2 (hY i).2 (hY i).1 (by norm_num)
        _ = _ := by norm_num
  have hC (i) : |t 0 * y i| ≤ 1/10 := by rw [abs_of_nonneg (hR i).1]; linarith [(hR i).2]
  have hB (i j : Fin 3) (k : Fin 7) : |t 0*y i*y j - t k - (-center k)| ≤ 1/10 := by
    have hl := mul_nonneg (hR i).1 (hY j).1
    have hu := mul_le_mul (hR i).2 (hY j).2 (hY j).1 (by norm_num : (0:ℝ)≤2/100)
    have h₁ := ht.1 k
    have h₂ := ht.2 k
    change t k ≤ center k + 1/100 at h₂
    rw [abs_le]
    constructor <;> linarith
  have hA : |t 0-3/2| ≤ 1/10 := by
    have h := And.intro (ht.1 0) (ht.2 0)
    change (3:ℝ)/2 ≤ t 0 ∧ t 0 ≤ 3/2+1/100 at h
    rw [abs_le]; constructor <;> linarith
  apply safe_region
  intro i j
  fin_cases i <;> fin_cases j
  · exact hA
  · change |t 0*y 0 - 0| ≤ 1/10
    simpa using hC 0
  · change |t 0*y 1 - 0| ≤ 1/10
    simpa using hC 1
  · change |t 0*y 2 - 0| ≤ 1/10
    simpa using hC 2
  · change |t 0*y 0 - 0| ≤ 1/10
    simpa using hC 0
  · change |t 0*y 0*y 0 - t 1 - (-(3/2))| ≤ 1/10
    simpa [center] using hB 0 0 1
  · change |t 0*y 0*y 1 - t 2 - 0| ≤ 1/10
    simpa [center] using hB 0 1 2
  · change |t 0*y 0*y 2 - t 3 - 0| ≤ 1/10
    simpa [center] using hB 0 2 3
  · change |t 0*y 1 - 0| ≤ 1/10
    simpa using hC 1
  · change |t 0*y 0*y 1 - t 2 - 0| ≤ 1/10
    simpa [center] using hB 0 1 2
  · change |t 0*y 1*y 1 - t 4 - (-(3/2))| ≤ 1/10
    simpa [center] using hB 1 1 4
  · change |t 0*y 1*y 2 - t 5 - 0| ≤ 1/10
    simpa [center] using hB 1 2 5
  · change |t 0*y 2 - 0| ≤ 1/10
    simpa using hC 2
  · change |t 0*y 0*y 2 - t 3 - 0| ≤ 1/10
    simpa [center] using hB 0 2 3
  · change |t 0*y 1*y 2 - t 5 - 0| ≤ 1/10
    simpa [center] using hB 1 2 5
  · change |t 0*y 2*y 2 - t 6 - (-(3/2))| ≤ 1/10
    simpa [center] using hB 2 2 6

private def light (t : Rest) (i j : ℕ) : ℝ :=
  t 1 * (i:ℝ)^2 + 2*t 2*i*j + 2*t 3*i + t 4*(j:ℝ)^2 + 2*t 5*j + t 6

private def target (t : Rest) (i j : ℕ) : ℝ := Real.sqrt (light t i j / t 0)

private def ray (z : ℤ) (i j : ℕ) : Fin 4 → ℤ := ![z, (i:ℤ), (j:ℤ), 1]

private lemma ray_q (t : Rest) (y : Shear) (z : ℤ) (i j : ℕ) :
    qform (unpack (chart (t,y))) (ray z i j) =
    t 0 * ((z:ℝ) + ((i:ℝ)*y 0+(j:ℝ)*y 1+y 2))^2 - light t i j := by
  simp only [qform, Fin.sum_univ_four, show ray z i j 0 = z from rfl,
    show ray z i j 1 = (i:ℤ) from rfl, show ray z i j 2 = (j:ℤ) from rfl,
    show ray z i j 3 = 1 from rfl, Int.cast_natCast, Int.cast_one]
  change ((t 0)*(z:ℝ)*(z:ℝ) + (t 0*y 0)*(z:ℝ)*(i:ℝ) + (t 0*y 1)*(z:ℝ)*(j:ℝ) + (t 0*y 2)*(z:ℝ)*(1:ℝ)) +
      ((t 0*y 0)*(i:ℝ)*(z:ℝ) + (t 0*y 0*y 0-t 1)*(i:ℝ)*(i:ℝ) + (t 0*y 0*y 1-t 2)*(i:ℝ)*(j:ℝ) + (t 0*y 0*y 2-t 3)*(i:ℝ)*(1:ℝ)) +
      ((t 0*y 1)*(j:ℝ)*(z:ℝ) + (t 0*y 0*y 1-t 2)*(j:ℝ)*(i:ℝ) + (t 0*y 1*y 1-t 4)*(j:ℝ)*(j:ℝ) + (t 0*y 1*y 2-t 5)*(j:ℝ)*(1:ℝ)) +
      ((t 0*y 2)*(1:ℝ)*(z:ℝ) + (t 0*y 0*y 2-t 3)*(1:ℝ)*(i:ℝ) + (t 0*y 1*y 2-t 5)*(1:ℝ)*(j:ℝ) + (t 0*y 2*y 2-t 6)*(1:ℝ)*(1:ℝ)) = _
  unfold light
  ring

private lemma target_bounds {t : Rest} (ht : t ∈ restBox) {i j M : ℕ}
    (hi : i ≤ M) (hj : j ≤ M) (hM : 0 < M) :
    0 ≤ target t i j ∧ target t i j ≤ 5*M ∧ t 0*(target t i j)^2 = light t i j := by
  obtain ⟨hb,hb'⟩ := rest_bounds ht
  have ht0 : 0 < t 0 := lt_of_lt_of_le zero_lt_one hb.1
  have hp (k) := (hb' k).1
  have hw : 0 ≤ light t i j := by
    have h₁ := hp 1
    have h₂ := hp 2
    have h₃ := hp 3
    have h₄ := hp 4
    have h₅ := hp 5
    have h₆ := hp 6
    dsimp [light]; positivity
  have hsq := Real.sq_sqrt (div_nonneg hw ht0.le)
  have hId : t 0*(target t i j)^2 = light t i j := by
    rw [target,hsq]
    field_simp
  have hi' : (i:ℝ) ≤ M := by exact_mod_cast hi
  have hj' : (j:ℝ) ≤ M := by exact_mod_cast hj
  have hM' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
  have hm2 : (M:ℝ) ≤ (M:ℝ)^2 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (sub_nonneg.mpr hM')]
  have hupper : light t i j ≤ 2*(M:ℝ)^2+2*2*M*M+2*2*M+2*(M:ℝ)^2+2*2*M+2 := by
    unfold light
    gcongr <;> first | exact (hb' _).2 | assumption
  refine ⟨Real.sqrt_nonneg _,?_,hId⟩
  have hlow := mul_le_mul_of_nonneg_right hb.1 (sq_nonneg (target t i j))
  nlinarith [sq_nonneg (target t i j),mul_nonneg (show 0≤5*(M:ℝ) by positivity)
    (Real.sqrt_nonneg (light t i j/t 0))]

private def small (a : Upper 4 → ℝ) (n : ℕ) : Prop :=
  ∃ v : Fin 4 → ℤ, v ≠ 0 ∧ (∑ i, (v i : ℝ)^2) ≤ (20*(gridSize n : ℝ))^2 ∧
    |qform a v| ≤ 1/(100*(n+1:ℝ)^2)

private lemma ray_small {t : Rest} {y : Shear} (ht : t ∈ restBox) (hy : y ∈ shearBox)
    {n : ℕ} (k : Fin (gridSize n) × Fin (gridSize n)) (z : ℤ)
    (hz : |(z:ℝ) + ((k.1.val:ℝ)*y 0+(k.2.val:ℝ)*y 1+y 2) - target t k.1.val k.2.val| ≤ radius n) :
    small (unpack (chart (t,y))) n := by
  let M : ℝ := gridSize n
  let i := k.1.val
  let j := k.2.val
  let g := target t i j
  let s := (i:ℝ)*y 0+(j:ℝ)*y 1+y 2
  have hM : 0 < gridSize n := by dsimp [gridSize]; positivity
  have hM' : 1 ≤ M := by dsimp [M]; exact_mod_cast hM
  have hi : (i:ℝ) ≤ M := by dsimp [i,M]; exact_mod_cast k.1.isLt.le
  have hj : (j:ℝ) ≤ M := by dsimp [j,M]; exact_mod_cast k.2.isLt.le
  obtain ⟨hg0,hg,hid⟩ := target_bounds ht k.1.isLt.le k.2.isLt.le hM
  change 0 ≤ g at hg0
  change g ≤ 5*M at hg
  change t 0*g^2 = light t i j at hid
  change |(z:ℝ)+s-g| ≤ radius n at hz
  have hl : 1 ≤ (n+1:ℝ)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)]
  have hrad : 0 < radius n := by unfold radius; positivity
  have hr1 : radius n ≤ 1 := by
    change 1/(1000000*M*(n+1:ℝ)^2) ≤ 1
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hM' (sq_nonneg (n+1:ℝ))]
  have hY (u) : 0 ≤ y u ∧ y u ≤ 1 := ⟨hy.1 u,(hy.2 u).trans (by norm_num)⟩
  have hs₁ : 0 ≤ s := by dsimp [s]; have := (hY 0).1; have := (hY 1).1; have := (hY 2).1; positivity
  have hs₂ : s ≤ 3*M := by
    have hi' := mul_le_mul hi (hY 0).2 (hY 0).1 (by positivity : 0 ≤ M)
    have hj' := mul_le_mul hj (hY 1).2 (hY 1).1 (by positivity : 0 ≤ M)
    dsimp [s]
    linarith [(hY 2).2]
  have hab := abs_le.mp hz
  have hza : |(z:ℝ)| ≤ 9*M := abs_le.mpr ⟨by linarith,by linarith⟩
  have hplus : |(z:ℝ)+s+g| ≤ 12*M := abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨hb,_⟩ := rest_bounds ht
  refine ⟨ray z i j, fun h => (by simpa [ray] using congrFun h (3 : Fin 4)), ?_, ?_⟩
  · change (∑ u, ((ray z i j u : ℤ):ℝ)^2) ≤ (20*M)^2
    norm_num [ray,Fin.sum_univ_succ]
    have hz2 := pow_le_pow_left₀ (abs_nonneg (z:ℝ)) hza 2
    rw [sq_abs] at hz2
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) i) hi 2,
      pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) j) hj 2, mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hM']
  · rw [ray_q,← hid]
    change |t 0*((z:ℝ)+s)^2-t 0*g^2| ≤ _
    rw [show t 0*((z:ℝ)+s)^2-t 0*g^2 = t 0*((z:ℝ)+s-g)*((z:ℝ)+s+g) by ring,
      abs_mul,abs_mul,abs_of_nonneg (by linarith [hb.1] : 0 ≤ t 0)]
    calc
      _ ≤ (2 * radius n)*(12*M) := mul_le_mul (mul_le_mul hb.2 hz (abs_nonneg _) (by norm_num))
        hplus (abs_nonneg _) (by positivity)
      _ ≤ _ := by
        change 2*(1/(1000000*M*(n+1:ℝ)^2))*(12*M) ≤ 1/(100*(n+1:ℝ)^2)
        field_simp
        nlinarith [mul_pos (show 0 < M by positivity) (sq_pos_of_pos (show 0 < (n+1:ℝ) by positivity))]


private def good (a : Upper 4 → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ N : ℝ, 1 ≤ N → ∀ f : (Fin 4 → ℤ) →₀ ℂ,
    (∀ k ∈ f.support, ∑ i, (k i:ℝ)^2 ≤ N^2) →
    (cubeIntegral a f) ^ (1/3:ℝ) ≤ K*N^(1/60:ℝ)*6*Real.sqrt (∑ k ∈ f.support, ‖f k‖^2)

private lemma good_of_claim (hc : (type_of% @OMA.S_arxiv_1810_05630.main)) : ∀ᵐ a : Upper 4 → ℝ, InRegion a → good a := by
  filter_upwards [hc 4 (by decide)] with a ha
  intro hr
  obtain ⟨K,hK,hk⟩ := ha hr 3 (1/60) (by norm_num) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro N hN f hf
  have h0 := hk N 1 hN le_rfl f hf
  have h3 (x : ℝ) : x^(3:ℝ) = x^(3:ℕ) := Real.rpow_natCast _ 3
  have hs : (∑ n ∈ Finset.range 5,
      N^((n:ℝ)/2-((n:ℝ)^2+2*n)/3)) ≤ 5 := by
    calc
      _ ≤ ∑ _n ∈ Finset.range 5, (1:ℝ) := Finset.sum_le_sum fun n _ =>
        Real.rpow_le_one_of_one_le_of_nonpos hN (by nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (n:ℝ)])
      _ = _ := by norm_num
  have hb : N^((4:ℝ)/2-(4+2)/3) + (1:ℝ)^(1/3:ℝ) *
      (∑ n ∈ Finset.range 5, N^((n:ℝ)/2-((n:ℝ)^2+2*n)/3)) ≤ 6 := by
    norm_num
    linarith
  apply le_trans (b := K*N^(1/60:ℝ)*(N^((4:ℝ)/2-(4+2)/3) + (1:ℝ)^(1/3:ℝ) *
      (∑ n ∈ Finset.range 5, N^((n:ℝ)/2-((n:ℝ)^2+2*n)/3)))*Real.sqrt (∑ k ∈ f.support, ‖f k‖^2))
  · simpa only [cubeIntegral,h3,Nat.cast_ofNat,Nat.reduceAdd] using h0
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (Real.sqrt_nonneg _)

private lemma support_bound (n : ℕ) (v : Fin 4 → ℤ)
    (hv : (∑ i, (v i:ℝ)^2) ≤ (20*(gridSize n:ℝ))^2) :
    ∀ k ∈ (packet (n+1) v).support, ∑ i, (k i:ℝ)^2 ≤ (20*(n+1:ℝ)^5)^2 := by
  intro k hk
  rw [packet_supp] at hk
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hk
  have hml : (m:ℝ) ≤ n+1 := by exact_mod_cast (Finset.mem_range.mp hm).le
  simp only [mode,Int.cast_mul, Int.cast_natCast, mul_pow, ← Finset.mul_sum]
  calc
    _ ≤ (n+1:ℝ)^2 * (20*(gridSize n:ℝ))^2 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hml 2) hv (Finset.sum_nonneg (fun i _ => sq_nonneg _))
        (sq_nonneg _)
    _ = _ := by push_cast [gridSize]; ring

private lemma incompatible_scales {a : Upper 4 → ℝ} (hg : good a) :
    ¬ ∃ᶠ n in atTop, small a n := by
  obtain ⟨K,hK,hg⟩ := hg
  let C := (400:ℝ)^(1/3:ℝ) * K * (20:ℝ)^(1/60:ℝ) * 6
  have hN : Tendsto (fun n : ℕ => (n+1:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ => (n+1:ℝ)^(1/12:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).comp hN
  intro hf
  obtain ⟨n, ⟨v,hv,hs,hq⟩, hbig⟩ := (hf.and_eventually (hdiv.eventually_gt_atTop C)).exists
  let L : ℝ := (n:ℝ)+1
  let f := packet (n+1) v
  have hL : 0 < L := by dsimp [L]; positivity
  have hN1 : 1 ≤ 20*L^5 := by
    have : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [one_le_pow₀ this (n:=5)]
  have hup := hg (20*L^5) hN1 f (support_bound n v hs)
  have hm : (∑ k ∈ f.support, ‖f k‖^2) = L := by simpa [f,L] using packet_mass hv (n+1)
  rw [hm] at hup
  have hlo : L^2/400 ≤ cubeIntegral a f := by
    apply le_trans (b := ((n+1:ℕ):ℝ)^2/400)
    · simp [L]
    · apply packet_integral a hv (Nat.succ_pos n)
      simpa only [Nat.cast_succ] using hq
  have hI : 0 ≤ cubeIntegral a f := (by positivity : 0 ≤ L^2/400).trans hlo
  have hone : L^(2/3:ℝ) ≤ (400:ℝ)^(1/3:ℝ) * (cubeIntegral a f)^(1/3:ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hI]
    have h := Real.rpow_le_rpow (sq_nonneg L)
      (by linarith only [hlo] : L^2 ≤ 400*cubeIntegral a f) (by norm_num : (0:ℝ) ≤ 1/3)
    rw [← Real.rpow_natCast_mul hL.le] at h
    convert h using 2 <;> norm_num
  have hfactor : (20*L^5)^(1/60:ℝ) = (20:ℝ)^(1/60:ℝ)*L^(1/12:ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hL.le]
    norm_num
  have hls : L^(1/12:ℝ)*L^(7/12:ℝ) = L^(2/3:ℝ) := by
    rw [←Real.rpow_add hL]; norm_num
  have hrs : (400:ℝ)^(1/3:ℝ) * (K*(20*L^5)^(1/60:ℝ)*6*Real.sqrt L) =
      C*L^(7/12:ℝ) := by
    have he : L^(1/12:ℝ)*L^(1/2:ℝ) = L^(7/12:ℝ) := by
      rw [← Real.rpow_add hL]; norm_num
    rw [hfactor,Real.sqrt_eq_rpow,← he]
    dsimp [C]; ring
  have hcontra : L^(1/12:ℝ)*L^(7/12:ℝ) ≤ C*L^(7/12:ℝ) := by
    rw [hls,← hrs]
    exact hone.trans (mul_le_mul_of_nonneg_left hup (by positivity))
  exact (not_lt_of_ge ((mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hL _)).mp hcontra)) hbig

private theorem incompatible : ¬ (type_of% @OMA.S_arxiv_1810_05630.main) := by
  intro hc
  have hg := ae_chart (unpack_pres.quasiMeasurePreserving.ae (good_of_claim hc))
  have hpair := Measure.ae_ae_of_ae_prod (μ := (volume : Measure Rest)) (ν := (volume : Measure Shear)) hg
  obtain ⟨t,ht,hyt⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae restBox_mass
    (ae_restrict_of_ae hpair)
  have hy := ae_real_rows (fun _ k => target t k.1.val k.2.val)
  obtain ⟨y,hY,hyG,hA⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae shearBox_mass
    ((ae_restrict_of_ae hyt).and (ae_restrict_of_ae_restrict_of_subset shearBox_sub hy))
  have hb : t 0 ≠ 0 := by linarith [(rest_bounds ht).1.1]
  have hgood := hyG hb (chart_region ht hY)
  apply incompatible_scales hgood
  apply hA.mono
  rintro n ⟨k,z,hz⟩
  exact ray_small ht hY k z hz

end X1Strich

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1810_05630.main) := by
  exact X1Strich.incompatible
