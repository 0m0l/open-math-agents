import OMAStatements.S_mo_385441
import Mathlib

open Set Metric MeasureTheory
open scoped ENNReal
open OMA.S_mo_385441

namespace OMA.Aux385441

abbrev X (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem spread {n : ℕ} {E B : Set (X n)} (hE : MeasurableSet E)
    (fin : volume B ≠ ∞) {b t : ℝ} (bp : 0 < b) (tp : 0 < t)
    (holes : ∀ y ∈ E, ∃ w, ball w (b*t) ⊆ ball y (2*t) ∩ B) :
    (b/2)^n * volume.real E ≤ volume.real B := by
  let μ := (volume : Measure (X n)).restrict E
  let ν := (volume : Measure (X n)).restrict B
  let T : Set (X n × X n) := {p | dist p.1 p.2 < 2*t}
  have meas : MeasurableSet T :=
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have low : volume (ball (0 : X n) (b*t)) * volume E ≤ μ.prod ν T := by
    rw [Measure.prod_apply meas]
    calc
      _ = ∫⁻ _ : X n, volume (ball (0 : X n) (b*t)) ∂μ := by simp [μ]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) hE] with y hy
        obtain ⟨w,hw⟩ := holes y hy
        have fiber : Prod.mk y ⁻¹' T = ball y (2*t) := by ext z; simp [T,dist_comm]
        rw [fiber,show ν (ball y (2*t)) = volume (ball y (2*t) ∩ B) from
          Measure.restrict_apply isOpen_ball.measurableSet,←Measure.addHaar_ball_center volume w]
        exact measure_mono hw
  have high : μ.prod ν T ≤ volume (ball (0 : X n) (2*t)) * volume B := by
    rw [Measure.prod_apply_symm meas]
    calc
      _ ≤ ∫⁻ _ : X n, volume (ball (0 : X n) (2*t)) ∂ν := by
        apply lintegral_mono
        intro y
        have fiber : (fun z : X n => (z,y)) ⁻¹' T = ball y (2*t) := by rfl
        change μ ((fun z : X n => (z,y)) ⁻¹' T) ≤ volume (ball (0 : X n) (2*t))
        rw [fiber,←Measure.addHaar_ball_center volume y]
        exact Measure.restrict_le_self _
      _ = _ := by simp [ν]
  have cmp := ENNReal.toReal_mono (ENNReal.mul_ne_top measure_ball_ne_top fin) (low.trans high)
  have ratio : volume (ball (0 : X n) (b*t)) =
      ENNReal.ofReal ((b/2)^n) * volume (ball (0 : X n) (2*t)) := by
    convert! Measure.addHaar_ball_mul_of_pos (volume : Measure (X n)) 0
      (show 0 < b/2 by positivity) (2*t) using 1 <;> simp [X,finrank_euclideanSpace] <;> ring
  rw [ratio] at cmp
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0 ≤ (b/2)^n)] at cmp
  have hp : 0 < (volume (ball (0 : X n) (2*t))).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity)).ne' measure_ball_ne_top
  unfold Measure.real
  apply le_of_mul_le_mul_left (a := (volume (ball (0 : X n) (2*t))).toReal) _ hp
  linarith only [cmp, mul_comm ((b/2)^n) (volume (ball (0 : X n) (2*t))).toReal,
    mul_assoc (volume (ball (0 : X n) (2*t))).toReal ((b/2)^n) (volume E).toReal]

theorem make_hole {n : ℕ} {D : Set (X n)} {x y : X n} {r a b R δ t : ℝ}
    (screw : ∀ z ∈ frontier D, ∀ t : ℝ, 0 < t → t ≤ R →
      ∃ w, ball w (a*t) ⊆ ball z t ∩ D)
    (noext : ¬ ∃ w, ball w (δ*r) ⊆ ball x r ∩ Dᶜ)
    (_rp : 0 < r) (tp : 0 < t) (tr : t ≤ R) (small : t ≤ r/8)
    (dr : δ*r ≤ t) (bp : 0 < b) (ba : 2*b ≤ a) (hy : y ∈ ball x (r/2) \ D) :
    ∃ w, ball w (b*t) ⊆ ball y (2*t) ∩
      (ball x r ∩ {v | infDist v Dᶜ ∈ Ico (b*t) (2*t)}) := by
  have dy : dist y x < r/2 := hy.1
  have near : ∃ z ∈ D, dist y z < δ*r := by
    by_contra! ht
    apply noext
    refine ⟨y,fun z hz => ⟨?_,?_⟩⟩
    · change dist z x < r
      have hzy := Metric.mem_ball.mp hz
      linarith [dist_triangle z y x]
    · intro hD
      have h := ht z hD
      exact (not_lt.mpr h) (by simpa [dist_comm] using hz)
  obtain ⟨z,hz,hyz⟩ := near
  have dne : Dᶜ ≠ univ := by
    intro he
    have : z ∈ Dᶜ := he.symm ▸ mem_univ z
    exact this hz
  obtain ⟨z',hz',distz⟩ := exists_mem_frontier_infDist_compl_eq_dist (s := Dᶜ) hy.2 dne
  rw [compl_compl] at distz
  rw [frontier_compl] at hz'
  have dyz : dist y z' < t := by
    have h := infDist_le_dist_of_mem (x := y) hz
    linarith
  obtain ⟨w,hw⟩ := screw z' hz' t tp tr
  refine ⟨w,fun v hv => ?_⟩
  have vw : dist v w < b*t := hv
  have vin := hw (show v ∈ ball w (a*t) by
    apply Metric.mem_ball.mpr
    exact vw.trans_le (mul_le_mul_of_nonneg_right (by linarith) tp.le))
  have vz : dist v z' < t := vin.1
  have vy : dist v y < 2*t := by
    rw [dist_comm y z'] at dyz
    linarith [dist_triangle v z' y]
  refine ⟨vy,show dist v x < r by linarith [dist_triangle v y x],?_,?_⟩
  · apply (le_infDist ⟨y,hy.2⟩).2
    intro z hz
    by_contra! hsmall
    apply hz
    apply (hw ?_).2
    change dist z w < a*t
    rw [dist_comm v z] at hsmall
    nlinarith only [dist_triangle z v w,hsmall,vw,mul_le_mul_of_nonneg_right ba tp.le]
  · exact (infDist_le_dist_of_mem (x := v) hy.2).trans_lt vy

theorem scale_ball {n : ℕ} (x y : X n) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    volume (ball y (a*r)) = ENNReal.ofReal (a^n) * volume (ball x r) := by
  rw [Measure.addHaar_ball_mul_of_pos volume y ha,Measure.addHaar_ball_center volume x r]
  simp [X]

end OMA.Aux385441

open OMA.Aux385441

theorem OMA.solution : type_of% @OMA.S_mo_385441.main := by
  intro n D hD hint
  constructor
  · rintro ⟨a,R,ha,hR,h⟩
    refine ⟨a^n,R,pow_pos ha _,hR,?_⟩
    intro x hx r hr hR'
    obtain ⟨y,hy⟩ := h x hx r hr hR'
    rw [←scale_ball x y ha r]
    exact measure_mono hy
  rintro ⟨c,R',cp,Rp',density⟩
  obtain ⟨a,R,ap,Rp,screw⟩ := hint
  let b := min a 1 / 4
  let g := b/4
  have bp : 0 < b := by dsimp [b]; positivity
  have ba : 2*b ≤ a := by dsimp [b]; linarith [min_le_left a 1,lt_min ap (by norm_num : (0:ℝ)<1)]
  have gp : 0 < g := by dsimp [g]; positivity
  have g1 : g ≤ 1 := by dsimp [g,b]; linarith [min_le_right a (1:ℝ)]
  let L := (b/2)^n * (c*(1/2:ℝ)^n)
  have Lp : 0 < L := by dsimp [L]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/L)
  have big : 1 < (N:ℝ)*L := (div_lt_iff₀ Lp).1 hN
  let δ := g^N/8
  refine ⟨δ,min R R',by dsimp [δ]; positivity,lt_min Rp Rp',?_⟩
  intro x hx r rp rr
  by_contra no
  let t := fun i : ℕ => r/8 * g^i
  let U := ball x r
  let E := ball x (r/2) \ D
  let B := fun i : ℕ => U ∩ {v | infDist v Dᶜ ∈ Ico (b*t i) (2*t i)}
  have tp (i : ℕ) : 0 < t i := by dsimp [t]; positivity
  have anti {i j : ℕ} (hij : i ≤ j) : t j ≤ t i :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one gp.le g1 hij) (by positivity)
  have upper (i : ℕ) : t i ≤ r/8 := by simpa [t] using (anti (Nat.zero_le i))
  have msE : MeasurableSet E := isOpen_ball.measurableSet.diff hD.measurableSet
  have msB (i : ℕ) : MeasurableSet (B i) :=
    isOpen_ball.measurableSet.inter ((continuous_infDist_pt _).measurable measurableSet_Ico)
  have finU : volume U ≠ ∞ := measure_ball_ne_top
  have finB (i : ℕ) : volume (B i) ≠ ∞ := measure_ne_top_of_subset inter_subset_left finU
  have en : c * (1/2:ℝ)^n * volume.real U ≤ volume.real E := by
    have h := density x hx (r/2) (by positivity) (by linarith [min_le_right R R'])
    rw [show r/2=(1/2)*r by ring,scale_ball x x (by norm_num : (0:ℝ)<1/2) r] at h
    have h' := ENNReal.toReal_mono (measure_ne_top_of_subset sdiff_subset
      (measure_ball_ne_top : volume (ball x ((1/2)*r)) ≠ ∞)) h
    simpa [E,U,measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal cp.le,mul_assoc,
      show (2:ℝ)⁻¹*r = r/2 by ring] using h'
  have lower (i : ℕ) (hi : i ∈ Finset.range N) : L*volume.real U ≤ volume.real (B i) := by
    have ti := upper i
    have rt : t i ≤ R := by linarith [min_le_left R R']
    have dr : δ*r ≤ t i := by
      have := anti (Nat.le_of_lt (Finset.mem_range.mp hi))
      dsimp [δ,t] at *
      linarith only [this]
    have holes := fun y hy => make_hole screw no rp (tp i) rt ti dr bp ba (y := y) hy
    have spread' := spread (B := B i) msE (finB i) bp (tp i) holes
    exact (show L*volume.real U ≤ (b/2)^n*volume.real E by
      dsimp [L]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left en (by positivity : 0 ≤ (b/2)^n)).trans spread'
  have dis {i j : ℕ} (hij : i < j) : Disjoint (B i) (B j) := by
    have st : 2*t j ≤ b*t i := calc
      2*t j ≤ 2*t (i+1) := by gcongr; exact anti hij
      _ ≤ b*t i := by
        have e : t (i+1) = t i * g := by simp [t,pow_succ,mul_assoc]
        rw [e]; dsimp [g]; nlinarith only [mul_pos bp (tp i)]
    apply Set.disjoint_left.mpr
    intro v hv hw
    exact (not_lt.mpr (st.trans hv.2.1)) hw.2.2
  have pd : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) B := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with hl|hl
    · exact dis hl
    · exact (dis hl).symm
  have ub : (⋃ i ∈ Finset.range N, B i) ⊆ U := by
    intro v hv
    obtain ⟨i,_,hb⟩ := Set.mem_iUnion₂.mp hv
    exact hb.1
  have sumle := measureReal_mono (μ := volume) ub finU
  rw [measureReal_biUnion_finset pd (fun i _ => msB i) (fun i _ => finB i)] at sumle
  have cmp := (Finset.sum_le_sum lower).trans sumle
  have vp : 0 < volume.real U := ENNReal.toReal_pos (measure_ball_pos volume x rp).ne' finU
  have ec : (N:ℝ) * (L*volume.real U) ≤ volume.real U := by simpa using cmp
  nlinarith only [ec,mul_lt_mul_of_pos_right big vp]


