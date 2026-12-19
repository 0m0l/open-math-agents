import OMAStatements.S_mo_311680

namespace StarProduct

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

abbrev F (n : ℕ) := Fin (2 * 4^n)
abbrev X := ∀ n, F n
def wt (n : ℕ) : ℝ := (1/4)^n

theorem wt_pos (n : ℕ) : 0 < wt n := by unfold wt; positivity
theorem wt_anti : Antitone wt := by
  intro i j h
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
theorem wt_succ (n : ℕ) : wt (n+1) = wt n / 4 := by simp [wt,pow_succ,div_eq_mul_inv]
theorem wt_small {r : ℝ} (hr : 0 < r) : ∃ n, wt n < r :=
  exists_pow_lt_of_lt_one hr (by norm_num)

def star {n : ℕ} (a b : F n) : ℝ :=
  if a=b then 0 else if a=0 ∨ b=0 then 1 else 2

theorem star_self {n} (a : F n) : star a a = 0 := by simp [star]
theorem star_comm {n} (a b : F n) : star a b = star b a := by
  unfold star
  split_ifs <;> simp_all [eq_comm, or_comm]
theorem star_nonneg {n} (a b : F n) : 0 ≤ star a b := by unfold star; split_ifs <;> norm_num
theorem star_le {n} (a b : F n) : star a b ≤ 2 := by unfold star; split_ifs <;> norm_num
theorem one_le_star {n} {a b : F n} (h : a ≠ b) : 1 ≤ star a b := by
  unfold star; split_ifs <;> simp_all
theorem star_triangle {n} (a b c : F n) : star a c ≤ star a b + star b c := by
  rcases eq_or_ne a b with rfl | hab
  · simp [star_self]
  rcases eq_or_ne b c with rfl | hbc
  · simp [star_self]
  linarith [star_le a c, one_le_star hab, one_le_star hbc]

def delta (x y : X) : ℝ := ⨆ i, wt i * star (x i) (y i)

theorem coord_le (x y : X) (i : ℕ) : wt i * star (x i) (y i) ≤ delta x y := by
  refine le_ciSup (f := fun j => wt j * star (x j) (y j)) ?_ i
  refine ⟨2, Set.forall_mem_range.2 fun j => ?_⟩
  have h1 : wt j ≤ 1 := by simpa [wt] using wt_anti (Nat.zero_le j)
  calc
    _ ≤ wt j * 2 := mul_le_mul_of_nonneg_left (star_le ..) (wt_pos _).le
    _ ≤ 2 := by linarith

theorem mismatch {x y : X} {i : ℕ} (h : x i ≠ y i) : wt i ≤ delta x y :=
  (le_mul_of_one_le_right (wt_pos _).le (one_le_star h)).trans (coord_le x y i)

theorem cylinder_bound {x y : X} {n} (h : x ∈ PiNat.cylinder y n) :
    delta x y ≤ 2 * wt n := by
  refine ciSup_le fun i => ?_
  by_cases hi : i < n
  · rw [h i hi, star_self, mul_zero]
    positivity [wt_pos n]
  · calc
      _ ≤ wt i * 2 := mul_le_mul_of_nonneg_left (star_le ..) (wt_pos _).le
      _ ≤ 2 * wt n := by linarith [wt_anti (le_of_not_gt hi)]

theorem delta_comm (x y : X) : delta x y = delta y x := by
  unfold delta
  congr 1
  funext i
  rw [star_comm]

theorem delta_triangle (x y z : X) : delta x z ≤ delta x y + delta y z := by
  refine ciSup_le fun i => ?_
  have h := mul_le_mul_of_nonneg_left (star_triangle (x i) (y i) (z i)) (wt_pos i).le
  linarith [coord_le x y i, coord_le y z i]

theorem delta_open (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, ∀ y, delta x y < r → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨_, ⟨y,n,rfl⟩, hxy, hsub⟩ := (PiNat.isTopologicalBasis_cylinders F).exists_subset_of_mem_open hx hs
    rw [← PiNat.mem_cylinder_iff_eq.1 hxy] at hsub
    refine ⟨wt n, wt_pos n, fun y hy => hsub fun i hi => ?_⟩
    by_contra h
    exact (wt_anti hi.le).not_gt ((mismatch (Ne.symm h)).trans_lt hy)
  · intro h
    refine (PiNat.isTopologicalBasis_cylinders F).isOpen_iff.2 fun x hx => ?_
    obtain ⟨r,hr,hs⟩ := h x hx
    obtain ⟨n,hn⟩ := wt_small (show 0 < r/2 by linarith)
    refine ⟨PiNat.cylinder x n, ⟨x,n,rfl⟩, PiNat.self_mem_cylinder x n, fun y hy => hs y ?_⟩
    rw [delta_comm]
    linarith [cylinder_bound hy]

instance metric : MetricSpace X := MetricSpace.ofDistTopology delta
  (fun x => by simp [delta, star_self]) delta_comm delta_triangle delta_open (by
    intro x y h
    funext i
    by_contra hn
    linarith [mismatch hn, wt_pos i])

theorem ball_fix {x y : X} {r : ℝ} {i : ℕ} (h : y ∈ Metric.ball x r) (hr : r ≤ wt i) :
    y i = x i := by
  change delta y x < r at h
  by_contra hn
  linarith [mismatch hn]

theorem leaf_ball (x : X) (n : ℕ) (hx : x n ≠ 0) :
    Metric.ball x (2*wt n) = PiNat.cylinder x (n+1) ∪
      PiNat.cylinder (Function.update x n 0) (n+1) := by
  classical
  ext y
  have prior (i : ℕ) (hi : i<n) : 2*wt n ≤ wt i := by
    have h := wt_anti (show i+1 ≤ n by omega)
    rw [wt_succ] at h
    linarith [wt_pos i]
  constructor
  · intro hy
    have hp (i : ℕ) (hi : i<n) := ball_fix hy (prior i hi)
    by_cases he : y n = x n
    · left
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|rfl
      · exact hp i ht
      · exact he
    · right
      have hz : y n = 0 := by
        by_contra h
        have hc := coord_le y x n
        simp [star,he,h,hx] at hc
        change delta y x < 2*wt n at hy
        linarith
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|rfl
      · simpa [Function.update_of_ne ht.ne] using hp i ht
      · simpa using hz
  · intro hy
    have hp : y ∈ PiNat.cylinder x n := by
      rcases hy with h|h
      · exact PiNat.cylinder_anti x (Nat.le_succ n) h
      · intro i hi
        simpa [Function.update_of_ne hi.ne] using h i (Nat.lt_succ_of_lt hi)
    have hn : y n = x n ∨ y n = 0 := by
      rcases hy with h|h
      · exact Or.inl (h n (Nat.lt_succ_self n))
      · exact Or.inr (by simpa using h n (Nat.lt_succ_self n))
    change delta y x < 2*wt n
    suffices delta y x ≤ wt n by linarith [wt_pos n]
    refine ciSup_le fun i => ?_
    rcases lt_trichotomy i n with hi|rfl|hi
    · simp [hp i hi,star_self,(wt_pos n).le]
    · rcases hn with he|he
      · simp [he,star_self,(wt_pos i).le]
      · simp [he,star,Ne.symm hx]
    · have h := wt_anti (show n+1 ≤ i by omega)
      rw [wt_succ] at h
      linarith [mul_le_mul_of_nonneg_left (star_le (y i) (x i)) (wt_pos i).le, wt_pos n]

def factor (n : ℕ) : Measure (F n) := (PMF.uniformOfFintype (F n)).toMeasure
instance (n : ℕ) : IsProbabilityMeasure (factor n) := by unfold factor; infer_instance
def μ : Measure X := Measure.infinitePi factor
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

theorem factor_single (n : ℕ) (a : F n) : factor n {a} = (2*(4:ℝ≥0∞)^n)⁻¹ := by
  simp [factor, PMF.uniformOfFintype_apply, F]

theorem cylinder_mass (x : X) (n : ℕ) :
    μ (PiNat.cylinder x n) = ∏ i ∈ Finset.range n, (2*(4:ℝ≥0∞)^i)⁻¹ := by
  rw [PiNat.cylinder_eq_pi, μ, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp only [factor_single]

theorem same_mass (x y : X) (n : ℕ) :
    μ.real (PiNat.cylinder x n) = μ.real (PiNat.cylinder y n) := by
  simp [Measure.real,cylinder_mass]

def Zset (i : ℕ) : Set X := {x | x i = 0}
def E : Set X := {x | ∀ i, x i ≠ 0}
theorem Zmeas (i : ℕ) : MeasurableSet (Zset i) :=
  (measurable_pi_apply i) (measurableSet_singleton 0)
theorem Ecompl : Eᶜ = ⋃ i, Zset i := by ext x; simp [E,Zset]
theorem Emeas : MeasurableSet E := by
  apply MeasurableSet.of_compl
  rw [Ecompl]
  exact MeasurableSet.iUnion Zmeas

theorem zero_mass (i : ℕ) : μ (Zset i) = (2*(4:ℝ≥0∞)^i)⁻¹ := by
  change μ ((fun x : X => x i) ⁻¹' {0}) = _
  rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 0)]
  exact (congrArg (fun m : Measure (F i) => m {0}) (Measure.infinitePi_map_eval factor i)).trans
    (factor_single i 0)

theorem Epositive : μ E ≠ 0 := by
  intro he
  have h : μ Eᶜ = 1 := (prob_compl_eq_one_iff Emeas).2 he
  rw [Ecompl] at h
  have hb := measure_iUnion_le (μ := μ) Zset
  rw [h] at hb
  simp_rw [zero_mass] at hb
  have f (i : ℕ) : (2*(4:ℝ≥0∞)^i)⁻¹ = (2:ℝ≥0∞)⁻¹*((4:ℝ≥0∞)⁻¹)^i := by
    rw [ENNReal.mul_inv, ENNReal.inv_pow] <;> norm_num
  simp_rw [f] at hb
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric] at hb
  have h4 : (4:ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by norm_num)
  have h0 : (1:ℝ≥0∞) - 4⁻¹ ≠ 0 := (tsub_pos_of_lt h4).ne'
  have hh := ENNReal.toReal_mono (by finiteness) hb
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le h4.le] at hh

theorem Ehalf : 2 * μ.real E ≤ 1 := by
  have h : E ⊆ (Zset 0)ᶜ := fun x hx => hx 0
  have m := measureReal_mono (μ := μ) h
  have c := probReal_add_probReal_compl (μ := μ) (Zmeas 0)
  have z : μ.real (Zset 0) = 1/2 := by norm_num [Measure.real,zero_mass,ENNReal.toReal_inv]
  linarith

def good : Set (Set X) := {B | (∃ (x : X) (r : ℝ), 0 < r ∧ B = Metric.ball x r) ∧
  2 * μ.real (B ∩ E) ≤ μ.real B}

theorem good_leaf (x : X) (n : ℕ) (hx : x n ≠ 0) : Metric.ball x (2*wt n) ∈ good := by
  refine ⟨⟨x, 2*wt n, by have := wt_pos n; positivity, rfl⟩, ?_⟩
  rw [leaf_ball x n hx]
  let A := PiNat.cylinder x (n+1)
  let B := PiNat.cylinder (Function.update x n 0) (n+1)
  have hb {y : X} (hy : y ∈ B) : y n = 0 := by simpa using hy n (Nat.lt_succ_self n)
  have hdis : Disjoint A B := Set.disjoint_left.2 fun y ha hy =>
    hx ((ha n (Nat.lt_succ_self n)).symm.trans (hb hy))
  have sub : (A ∪ B) ∩ E ⊆ A := by
    rintro y ⟨ha|hy, he⟩
    · exact ha
    · exact False.elim (he n (hb hy))
  have hB : MeasurableSet B := (PiNat.isOpen_cylinder F _ _).measurableSet
  change 2*μ.real ((A∪B)∩E) ≤ μ.real (A∪B)
  rw [measureReal_union hdis hB]
  have hm : μ.real A = μ.real B := same_mass .. 
  linarith [measureReal_mono (μ := μ) sub]

theorem comparison (x y : X) {r s : ℝ} (hr : 0 < r) (hs : 2*r < s) :
    μ.real (Metric.ball x r) ≤ μ.real (Metric.ball y s) := by
  classical
  let n := Nat.find (wt_small hr)
  have hn : wt n < r := Nat.find_spec (wt_small hr)
  have h1 : Metric.ball x r ⊆ PiNat.cylinder x n := by
    intro z hz i hi
    exact ball_fix hz (le_of_not_gt (Nat.find_min (wt_small hr) hi))
  have h2 : PiNat.cylinder y n ⊆ Metric.ball y s := by
    intro z hz
    change delta z y < s
    linarith [cylinder_bound hz]
  calc
    _ ≤ _ := measureReal_mono h1
    _ = _ := same_mass x y n
    _ ≤ _ := measureReal_mono h2

theorem centered (x : X) {t : ℝ} (ht : 0<t) :
    ∃ r : ℝ, 0<r ∧ r<t ∧ Metric.ball x r ∈ good := by
  classical
  by_cases hx : x ∈ E
  · obtain ⟨n,hn⟩ := wt_small (show 0<t/2 by linarith)
    exact ⟨2*wt n, by linarith [wt_pos n], by linarith, good_leaf x n (hx n)⟩
  · change ¬ ∀ i, x i ≠ 0 at hx
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    let r := min (t/2) (wt i)
    have hr : 0<r := lt_min (by linarith) (wt_pos i)
    refine ⟨r, hr, (min_le_left ..).trans_lt (show t/2<t by linarith), ⟨x,r,hr,rfl⟩, ?_⟩
    have he : Metric.ball x r ∩ E = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro y ⟨hy,he⟩
      exact he i ((ball_fix hy (min_le_right ..)).trans hi)
    rw [he]
    simp

theorem good_large (x : X) {r : ℝ} (hr : 2<r) : Metric.ball x r ∈ good := by
  refine ⟨⟨x,r,by linarith,rfl⟩, ?_⟩
  have hu : Metric.ball x r = univ := by
    apply Set.eq_univ_of_forall
    intro y
    have h := cylinder_bound (x := y) (y := x) (n := 0) (by simp)
    change delta y x < r
    simpa [wt] using h.trans_lt (by simpa [wt] using hr)
  simpa [hu] using Ehalf

theorem cover_level (x : X) (n : ℕ) :
    ∃ y : X, Metric.ball y (2*wt n) ∈ good ∧ x ∈ Metric.ball y (2*wt n) := by
  classical
  by_cases hx : x n = 0
  · let a : F n := ⟨1, by
      have h : 0 < (4:ℕ)^n := by positivity
      omega⟩
    have ha : a ≠ 0 := by intro h; have := congrArg Fin.val h; contradiction
    let y := Function.update x n a
    have hy : y n ≠ 0 := by simpa [y] using ha
    refine ⟨y, good_leaf y n hy, ?_⟩
    rw [leaf_ball y n hy]
    right
    intro i _
    by_cases h : i=n
    · subst i; simpa using hx
    · simp [y,Function.update_of_ne h]
  · exact ⟨x,good_leaf x n hx,Metric.mem_ball_self (by linarith [wt_pos n])⟩

theorem covering (x : X) {r : ℝ} (hr : 0<r) :
    ∃ y : X, ∃ s : ℝ, (1/8)*r ≤ s ∧ s ≤ (1/8:ℝ)⁻¹*r ∧
      Metric.ball y s ∈ good ∧ x ∈ Metric.ball y s := by
  classical
  by_cases hl : 2<r
  · exact ⟨x,r,by linarith,by norm_num; linarith,good_large x hl,Metric.mem_ball_self hr⟩
  have ex : ∃ n, 2*wt n ≤ r := by
    obtain ⟨n,h⟩ := wt_small (show 0 < r/2 by linarith)
    exact ⟨n,by linarith⟩
  let n := Nat.find ex
  have hn : 2*wt n ≤ r := Nat.find_spec ex
  have hlo : (1/8)*r ≤ 2*wt n := by
    cases hnd : n with
    | zero => norm_num [wt]; linarith
    | succ i =>
      have hprev := Nat.find_min ex (show i < n by omega)
      rw [wt_succ]
      push Not at hprev
      linarith
  obtain ⟨y,hy,hx⟩ := cover_level x n
  exact ⟨y,2*wt n,hlo,by norm_num; linarith,hy,hx⟩

theorem family_ok : OMA.S_mo_311680.admissible μ good := by
  refine ⟨fun B h => h.1, 1/2, 1, 1/8, by norm_num, by norm_num, by norm_num, ?_,
    fun _ hr x => covering x hr, fun x _ ht => centered x ht⟩
  intro x y r s hr _ _ _ hrs
  rw [one_mul]
  exact comparison x y hr (by linarith)

end
end StarProduct

open StarProduct MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_311680.main := by
  intro all
  have full := all X μ good family_ok E Emeas
  obtain ⟨x, hx, hlim⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae Epositive
    (ae_restrict_of_ae full)
  obtain ⟨r,hr,ht,hg,hd⟩ := hlim hx (1/4) 1 (by norm_num) (by norm_num)
  have hm := hg.2
  change 1-1/4 < μ.real (Metric.ball x r ∩ E) / μ.real (Metric.ball x r) at hd
  by_cases hz : μ.real (Metric.ball x r) = 0
  · rw [hz, div_zero] at hd
    norm_num at hd
  · have hp : 0 < μ.real (Metric.ball x r) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
    rw [lt_div_iff₀ hp] at hd
    linarith
