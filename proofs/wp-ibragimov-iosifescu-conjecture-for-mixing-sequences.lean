import OMAStatements.S_wp_ibragimov_iosifescu_conjecture_for_mixing_sequences

namespace OMA.S_wp_ibragimov_iosifescu_conjecture_for_mixing_sequences

open MeasureTheory ProbabilityTheory Filter


/- A counterexample to the formal statement main.
The argument first develops the real-valued process assuming the availability
of individual levels. It then constructs the levels from a sequence of
finite-memory chains and reduces the construction to one local perturbation.
The final theorem uses exactly the type of the imported main. -/
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

def standardized (P : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (S X n ω - P[S X n]) / Real.sqrt (variance (S X n) P)

def Collapses (P : Measure Ω) (X : ℕ → Ω → ℝ) (N : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun k =>
    (P {ω | ε ≤ |standardized P X (N k) ω|}).toReal) atTop (nhds 0)


/-! ## The Gaussian obstruction -/

theorem gaussian_gap : cdf (gaussianReal 0 1) 1 < 1 := by
  rw [cdf_eq_real, ← sub_pos, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
  refine lt_of_le_of_ne ENNReal.toReal_nonneg ?_
  intro he
  have hz := (measureReal_eq_zero_iff (by finiteness)).mp he.symm
  have hn := gaussianReal_absolutelyContinuous' 0 one_ne_zero hz
  rw [Real.volume_Ioi] at hn
  exact ENNReal.top_ne_zero hn


theorem collapse_cdf_one {N : ℕ → ℕ} (hX : ∀ j, Measurable (X j))
    (h : Collapses P X N) :
    Tendsto (fun k => (P {ω | standardized P X (N k) ω ≤ 1}).toReal) atTop (nhds 1) := by
  have hl := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h 1 one_pos)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro k
    have hm : Measurable (standardized P X (N k)) := by
      unfold standardized S
      fun_prop
    change 1 - P.real {ω | 1 ≤ |standardized P X (N k) ω|} ≤ _
    rw [← probReal_compl_eq_one_sub (measurableSet_le measurable_const hm.abs)]
    refine measureReal_mono ?_
    intro ω hω
    change ¬ 1 ≤ |standardized P X (N k) ω| at hω
    exact (le_abs_self _).trans (lt_of_not_ge hω).le
  · intro k
    exact measureReal_le_one

theorem violation_at_one {N : ℕ → ℕ} (hX : ∀ j, Measurable (X j))
    (hN : Tendsto N atTop atTop) (h : Collapses P X N) :
    ¬ Tendsto (fun n => (P {ω | standardized P X n ω ≤ 1}).toReal) atTop
      (nhds (cdf (gaussianReal 0 1) 1)) := by
  intro ht
  exact (ne_of_lt gaussian_gap) (tendsto_nhds_unique (ht.comp hN) (collapse_cdf_one hX h))


/-! ## Sparse scales and global variance divergence -/

def a (k : ℕ) : ℝ := (1/2 : ℝ)^k

theorem a_pos (k : ℕ) : 0 < a k := by unfold a; positivity

theorem a_zero : Tendsto a atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

structure Scales (N : ℕ → ℕ) : Prop where
  large : ∀ k, 4 ≤ N k
  mono : StrictMono N
  gap : ∀ k, (4 : ℝ)^k ≤ (N k : ℝ) * (a (k+1))^2 / 8

theorem variance_growth {N : ℕ → ℕ} {V : ℕ → ℝ} (hN : Scales N)
    (lower : ∀ k n : ℕ, n ≤ N k → (n : ℝ) * a k ^ 2 / 8 ≤ V n) :
    Tendsto V atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨j, hj⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 4 by norm_num)).eventually
      (eventually_ge_atTop b))
  filter_upwards [eventually_ge_atTop (N j)] with n hn
  have ex : ∃ k, n < N k := ⟨n + 1, hN.mono.id_le (n+1)⟩
  have h := Nat.find_spec ex
  have hp : j < Nat.find ex := hN.mono.lt_iff_lt.mp (hn.trans_lt h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  have hlo : N k ≤ n := le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega))
  rw [hk] at h
  exact (hj k (by omega)).trans ((hN.gap k).trans
    ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) (sq_nonneg _)) (by norm_num)).trans
        (lower (k+1) n h.le)))


/-! ## Single-level interface and independent array -/

abbrev Path := ℕ → Bool
abbrev Space := ℕ → Path

def shift (j : ℕ) (x : Path) : Path := fun t => x (j + t)
def bit (t : ℕ) (x : Path) : ℝ := if x t then 1 else 0
def count (n : ℕ) : Path → ℝ := S bit n

theorem bit_meas (t : ℕ) : Measurable (bit t) := by
  exact (show Measurable (fun b : Bool => if b then (1 : ℝ) else 0) from
    measurable_of_countable _).comp (measurable_pi_apply t)

theorem count_meas (n : ℕ) : Measurable (count n) := by
  have := bit_meas
  unfold count S
  fun_prop

def front (m : ℕ) (x : Path) : Fin (m+1) → Bool := fun t => x t
def back (m : ℕ) (x : Path) : Path := shift m x

structure Level (i r : ℕ) where
  law : Measure Path
  prob : IsProbabilityMeasure law
  inv : ∀ j, MeasurePreserving (shift j) law law
  mean_lo : 4 ≤ r → 1 ≤ 4 * (r : ℝ)^2 * law[bit 0]
  mean_hi : 4 ≤ r → (r : ℝ)^2 * law[bit 0] ≤ 2
  slow : Tendsto (fun n : ℕ => variance (count n) law / (n : ℝ)) atTop (nhds 0)
  β : ℕ → ℝ
  beta_bd : ∀ h, 0 ≤ β h ∧ β h ≤ a i
  decay : Tendsto β atTop (nhds 0)
  mix : ∀ h m : ℕ, 0 < h → ∀ (A : Set (Fin (m+1) → Bool)) (B : Set Path),
    MeasurableSet A → MeasurableSet B →
      |law.real (front m ⁻¹' A ∩ back (m+h) ⁻¹' B) -
        law.real (front m ⁻¹' A) * law.real (back (m+h) ⁻¹' B)| ≤
        β h * law.real (front m ⁻¹' A)

instance Level.prob_inst {i r : ℕ} (D : Level i r) : IsProbabilityMeasure D.law := D.prob



variable {N : ℕ → ℕ}

abbrev Rows (N : ℕ → ℕ) := ∀ i, Level i (N i)
def joint (D : Rows N) : Measure Space := Measure.infinitePi fun i => (D i).law

instance joint_prob (D : Rows N) : IsProbabilityMeasure (joint D) := by
  unfold joint
  infer_instance

def w (N : ℕ → ℕ) (i : ℕ) : ℝ := a i * (N i : ℝ)
def Xsum (N : ℕ → ℕ) (t : ℕ) (x : Space) : ℝ := ∑' i, w N i * bit t (x i)

theorem Xsum_meas (N : ℕ → ℕ) (t : ℕ) : Measurable (Xsum N t) := by
  exact Measurable.tsum fun i =>
    measurable_const.mul ((bit_meas t).comp (measurable_pi_apply i))

theorem stationary (D : Rows N) : StrictlyStationary (joint D) (Xsum N) := by
  intro k n
  let f : Space → Space := fun x i => shift k (x i)
  let g : Space → Fin (n+1) → ℝ := fun x t => Xsum N t x
  have hf : Measurable f := measurable_pi_lambda _ fun i =>
    ((D i).inv k).measurable.comp (measurable_pi_apply i)
  have hg : Measurable g := measurable_pi_lambda _ fun t => Xsum_meas N t
  have hmap : (joint D).map f = joint D := by
    unfold joint f
    rw [Measure.infinitePi_map_pi (f := fun _ => shift k) _ (fun i => ((D i).inv k).measurable)]
    simp_rw [fun i => ((D i).inv k).map_eq]
  change (joint D).map (g ∘ f) = (joint D).map g
  rw [← Measure.map_map hg hf, hmap]


def cost (i r n : ℕ) (D : Level i r) : ℝ :=
  (a i * (r : ℝ))^2 * variance (count n) D.law

def SmallHead (D : Rows N) : Prop :=
  ∀ k, ∑ i ∈ Finset.range k, cost i (N i) (N k) (D i) ≤ a k ^ 3 * (N k : ℝ)

theorem choose_scales (L : ∀ i r, Level i r) :
    ∃ N : ℕ → ℕ, Scales N ∧ SmallHead (N := N) (fun i => L i (N i)) := by
  have step (k m : ℕ) : ∃ n : ℕ, 4 ≤ n ∧ m < n ∧
      (4 : ℝ)^k ≤ (n : ℝ) * a (k+1)^2 / 8 ∧
      ∀ i ∈ Finset.range k, ∀ r ∈ Finset.range (m+1),
        cost i r n (L i r) / n ≤ a k ^ 3 / (k+1 : ℝ) := by
    have hu : Tendsto (fun n : ℕ => (n : ℝ) * a (k+1)^2 / 8) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by have := a_pos (k+1); positivity)
        ).atTop_div_const (by norm_num)
    have hv : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range k, ∀ r ∈ Finset.range (m+1),
        cost i r n (L i r) / n ≤ a k ^ 3 / (k+1 : ℝ) := by
      refine (Finset.eventually_all _).mpr fun i _ => (Finset.eventually_all _).mpr fun r _ => ?_
      have ht := ((L i r).slow).const_mul ((a i * (r : ℝ))^2)
      rw [mul_zero] at ht
      simpa only [cost, mul_div_assoc] using ht.eventually
        (ge_mem_nhds (show (0 : ℝ) < a k ^ 3 / (k+1 : ℝ) by have := a_pos k; positivity))
    exact ((eventually_ge_atTop 4).and ((eventually_gt_atTop m).and
      ((hu.eventually (eventually_ge_atTop _)).and hv))).exists
  choose f hf using step
  let N : ℕ → ℕ := Nat.rec (f 0 0) (fun k m => f (k+1) m)
  have hM : StrictMono N := strictMono_nat_of_lt_succ fun k => (hf (k+1) (N k)).2.1
  have h4 (k) : 4 ≤ N k := by
    cases k with
    | zero => exact (hf 0 0).1
    | succ i => exact (hf (i+1) (N i)).1
  refine ⟨N, ⟨h4, hM, ?_⟩, ?_⟩
  · intro k
    cases k with
    | zero => exact (hf 0 0).2.2.1
    | succ i => exact (hf (i+1) (N i)).2.2.1
  unfold SmallHead
  intro k
  have hn : (0 : ℝ) < Nat.cast (N k) := Nat.cast_pos.mpr (by have := h4 k; omega)
  have hb (i) (hi : i ∈ Finset.range k) :
      cost i (N i) (N k) (L i (N i)) / (Nat.cast (N k) : ℝ) ≤ a k ^ 3 / (k+1 : ℝ) := by
    cases k with
    | zero => simp at hi
    | succ j =>
      exact (hf (j+1) (N j)).2.2.2 i hi (N i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hM.monotone (Nat.le_of_lt_succ
          (Finset.mem_range.mp hi)))))
  apply (div_le_iff₀ hn).mp
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  nlinarith [pow_pos (a_pos k) 3]


/-! ## Mixing for the product, followed by restriction to the observed process -/

def observe {Y : Type} (g : Path → Y) (x : Space) : ℕ → Y := fun i => g (x i)


def replaceRow (i : ℕ) (p : Space × Path) : Space := Function.update p.1 i p.2

theorem replace_meas (i : ℕ) : Measurable (replaceRow i) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases hj : j = i
  · subst j
    simpa only [replaceRow, Function.update_self] using
      (show Measurable (fun p : Space × Path => p.2) from measurable_snd)
  · simp only [replaceRow, Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_fst

theorem resample (D : Rows N) (i : ℕ) :
    MeasurePreserving (replaceRow i) ((joint D).prod (D i).law) (joint D) := by
  refine ⟨replace_meas i, Measure.eq_infinitePi (fun j => (D j).law) ?_⟩
  intro s t ht
  have ms (u : Finset ℕ) : MeasurableSet ((↑u : Set ℕ).pi t) :=
    MeasurableSet.pi (Finset.countable_toSet _) (fun j _ => ht j)
  have hp (u : Finset ℕ) : joint D ((↑u : Set ℕ).pi t) = ∏ j ∈ u, (D j).law (t j) :=
    Measure.infinitePi_pi _ (fun j _ => ht j)
  rw [Measure.map_apply (replace_meas i) (ms s)]
  by_cases hi : i ∈ s
  · have he : replaceRow i ⁻¹' ((↑s : Set ℕ).pi t) =
        ((↑(s.erase i) : Set ℕ).pi t) ×ˢ t i := by
      ext p
      constructor
      · intro hx
        refine ⟨?_, ?_⟩
        · intro j hj
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
          simpa only [replaceRow, Function.update_of_ne hne] using hx j hmem
        · simpa only [replaceRow, Function.update_self] using hx i hi
      · intro hx j hj
        by_cases he : j = i
        · subst j
          simpa only [replaceRow, Function.update_self] using hx.2
        · simpa only [replaceRow, Function.update_of_ne he] using
            hx.1 j (Finset.mem_erase.mpr ⟨he, hj⟩)
    rw [he, Measure.prod_prod, hp, Finset.prod_erase_mul _ _ hi]
  · have he : replaceRow i ⁻¹' ((↑s : Set ℕ).pi t) =
        ((↑s : Set ℕ).pi t) ×ˢ (Set.univ : Set Path) := by
      ext p
      constructor
      · intro hx
        refine ⟨?_, Set.mem_univ _⟩
        intro j hj
        have hne : j ≠ i := by rintro rfl; exact hi hj
        simpa only [replaceRow, Function.update_of_ne hne] using hx j hj
      · intro hx j hj
        have hne : j ≠ i := by rintro rfl; exact hi hj
        simpa only [replaceRow, Function.update_of_ne hne] using hx.1 j hj
    rw [he, Measure.prod_prod, hp, measure_univ, mul_one]


abbrev History (m : ℕ) := Fin (m+1) → Bool

def hist (m : ℕ) (i : ℕ) (u : History m) : Set Space :=
  {x | front m (x i) = u}

theorem front_meas (m : ℕ) : Measurable (front m) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply j.val)

theorem hist_meas (m i : ℕ) (u : History m) : MeasurableSet (hist m i u) :=
  (front_meas m).comp (measurable_pi_apply i) (measurableSet_singleton u)

theorem obs_meas {Y : Type} [MeasurableSpace Y] {g : Path → Y} (hg : Measurable g) :
    Measurable (observe g) :=
  measurable_pi_lambda _ (fun j => hg.comp (measurable_pi_apply j))

theorem back_meas (m : ℕ) : Measurable (back m) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply (m+j))


def atom (m : ℕ) (s : Finset ℕ) (p : ℕ → History m) : Set Space :=
  {x | ∀ i ∈ s, front m (x i) = p i}

theorem atom_insert {m : ℕ} (s : Finset ℕ) (p : ℕ → History m) (i : ℕ) :
    atom m (insert i s) p = atom m s p ∩ hist m i (p i) := by
  ext x
  simp [atom, hist, and_comm]

theorem atom_meas {m : ℕ} (s : Finset ℕ) (p : ℕ → History m) :
    MeasurableSet (atom m s p) := by
  induction s using Finset.induction_on with
  | empty => simp [atom]
  | @insert i s hi ih =>
    rw [atom_insert]
    exact ih.inter (hist_meas m i _)

theorem atom_ignores {m : ℕ} (s : Finset ℕ) (p : ℕ → History m) (i : ℕ) (hi : i ∉ s)
    (x : Space) (z : Path) : replaceRow i (x,z) ∈ atom m s p ↔ x ∈ atom m s p := by
  have he (j : ℕ) (hj : j ∈ s) : replaceRow i (x,z) j = x j :=
    Function.update_of_ne (by rintro rfl; exact hi hj) _ _
  exact ⟨fun h j hj => by rw [← he j hj]; exact h j hj,
    fun h j hj => by rw [he j hj]; exact h j hj⟩


def secProb (D : Rows N) (i : ℕ) (E : Set Space) (x : Space) : ℝ :=
  (D i).law.real (Prod.mk x ⁻¹' (replaceRow i ⁻¹' E))

theorem sec_int (D : Rows N) (i : ℕ) {E : Set Space} (hE : MeasurableSet E) :
    Integrable (secProb D i E) (joint D) := by
  have hm : Measurable (secProb D i E) :=
    (measurable_measure_prodMk_left ((replace_meas i) hE)).ennreal_toReal
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ secProb D i E x from measureReal_nonneg)]
  exact measureReal_le_one

theorem sec_integral (D : Rows N) (i : ℕ) {E : Set Space} (hE : MeasurableSet E) :
    (joint D)[secProb D i E] = (joint D).real E := by
  rw [← (resample D i).measureReal_preimage hE.nullMeasurableSet, measureReal_def,
    Measure.prod_apply ((replace_meas i) hE),
    integral_eq_lintegral_of_nonneg_ae
      (show 0 ≤ᵐ[joint D] secProb D i E from Eventually.of_forall fun x => measureReal_nonneg)
      (sec_int D i hE).aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun x => ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem atom_prob (D : Rows N) {m : ℕ} (s : Finset ℕ) (p : ℕ → History m) (i : ℕ)
    (hi : i ∉ s) : (joint D).real (atom m (insert i s) p) =
      (D i).law.real (front m ⁻¹' {p i}) * (joint D).real (atom m s p) := by
  have he : replaceRow i ⁻¹' atom m (insert i s) p =
      atom m s p ×ˢ (front m ⁻¹' {p i}) := by
    rw [atom_insert]
    ext ⟨x,z⟩
    change (replaceRow i (x,z) ∈ atom m s p ∧ front m (replaceRow i (x,z) i) = p i) ↔
      (x ∈ atom m s p ∧ front m z = p i)
    rw [atom_ignores s p i hi, replaceRow, Function.update_self]
  rw [← (resample D i).measureReal_preimage (atom_meas _ _).nullMeasurableSet, he,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, mul_comm]
  rfl


theorem slice_step (D : Rows N) {m h : ℕ} (hh : 0 < h)
    (s : Finset ℕ) (p : ℕ → History m) (i : ℕ) (hi : i ∉ s)
    (B : Set Space) (hB : MeasurableSet B) (x : Space) :
    secProb D i (atom m (insert i s) p ∩ observe (back (m+h)) ⁻¹' B) x ≤
      (D i).law.real (front m ⁻¹' {p i}) *
        secProb D i (atom m s p ∩ observe (back (m+h)) ⁻¹' B) x +
      (D i).β h * secProb D i (atom m (insert i s) p) x := by
  let C := Function.update (observe (back (m+h)) x) i ⁻¹' B
  have hm : MeasurableSet C := measurable_update _ hB
  have hfuture (z : Path) :
      observe (back (m+h)) (replaceRow i (x,z)) =
        Function.update (observe (back (m+h)) x) i (back (m+h) z) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [observe, replaceRow]
    · simp [observe, replaceRow, Function.update_of_ne hj]
  have he : Prod.mk x ⁻¹' (replaceRow i ⁻¹' (observe (back (m+h)) ⁻¹' B)) =
      back (m+h) ⁻¹' C := by
    ext z
    simp only [Set.mem_preimage, hfuture, C]
  have hz : Prod.mk x ⁻¹' (replaceRow i ⁻¹' hist m i (p i)) = front m ⁻¹' {p i} := by
    ext z
    simp [hist, replaceRow]
  unfold secProb
  rw [atom_insert]
  simp only [Set.preimage_inter, he, hz]
  by_cases hx : x ∈ atom m s p
  · have ha : Prod.mk x ⁻¹' (replaceRow i ⁻¹' atom m s p) = Set.univ :=
      Set.eq_univ_of_forall fun z => (atom_ignores s p i hi x z).mpr hx
    simp only [ha, Set.univ_inter]
    have ht := (le_abs_self _).trans ((D i).mix h m hh {p i} C (measurableSet_singleton _) hm)
    linarith
  · have ha : Prod.mk x ⁻¹' (replaceRow i ⁻¹' atom m s p) = ∅ := by
      ext z
      exact iff_false_intro (fun hz => hx ((atom_ignores s p i hi x z).mp hz))
    simp [ha]


theorem atom_upper (D : Rows N) {m h : ℕ} (hh : 0 < h)
    (s : Finset ℕ) (p : ℕ → History m) (B : Set Space) (hB : MeasurableSet B) :
    (joint D).real (atom m s p ∩ observe (back (m+h)) ⁻¹' B) ≤
      (joint D).real (atom m s p) *
        ((joint D).real (observe (back (m+h)) ⁻¹' B) + ∑ i ∈ s, (D i).β h) := by
  let F := observe (back (m+h)) ⁻¹' B
  have hF : MeasurableSet F := obs_meas (back_meas _) hB
  induction s using Finset.induction_on with
  | empty => simp [atom]
  | @insert i s hi ih =>
    let q := (D i).law.real (front m ⁻¹' {p i})
    have h1 := (atom_meas (insert i s) p).inter hF
    have h2 := (atom_meas s p).inter hF
    have h3 := atom_meas (insert i s) p
    have h4 := (sec_int D i h2).const_mul q
    have h5 := (sec_int D i h3).const_mul ((D i).β h)
    have ht := integral_mono (sec_int D i h1) (h4.add h5) (slice_step D hh s p i hi B hB)
    simp only [Pi.add_apply] at ht
    rw [integral_add h4 h5, integral_const_mul, integral_const_mul,
      sec_integral D i h1, sec_integral D i h2, sec_integral D i h3, atom_prob D s p i hi] at ht
    rw [atom_prob D s p i hi, Finset.sum_insert hi]
    have hi' := mul_le_mul_of_nonneg_left ih (show 0 ≤ q from measureReal_nonneg)
    unfold F q at ht
    unfold q at hi'
    linarith


theorem beta_sum (D : Rows N) (h : ℕ) : Summable (fun i => (D i).β h) :=
  Summable.of_nonneg_of_le (fun i => ((D i).beta_bd h).1) (fun i => ((D i).beta_bd h).2)
    (show Summable a from summable_geometric_two)

theorem cylinder_upper (D : Rows N) {m h : ℕ} (hh : 0 < h)
    (A : Set (ℕ → History m)) (hA : A ∈ measurableCylinders (fun _ : ℕ => History m))
    (B : Set Space) (hB : MeasurableSet B) :
    (joint D).real (observe (front m) ⁻¹' A ∩ observe (back (m+h)) ⁻¹' B) ≤
      (joint D).real (observe (front m) ⁻¹' A) *
        ((joint D).real (observe (back (m+h)) ⁻¹' B) + ∑' i, (D i).β h) := by
  classical
  obtain ⟨s, U, _, rfl⟩ := (mem_measurableCylinders A).mp hA
  let pat (u : U) (i : ℕ) : History m := if hi : i ∈ s then u.val ⟨i,hi⟩ else fun _ => false
  let E (u : U) := atom m s (pat u)
  let F := observe (back (m+h)) ⁻¹' B
  have hm (u : U) : MeasurableSet (E u) := atom_meas _ _
  have hF : MeasurableSet F := obs_meas (back_meas _) hB
  have he (u : U) (x : Space) :
      x ∈ E u ↔ s.restrict (observe (front m) x) = u.val := by
    constructor
    · intro hx
      funext j
      simpa only [Finset.restrict_def, observe, pat, dif_pos j.property] using hx j.val j.property
    · intro hx i hi
      simpa only [Finset.restrict_def, observe, pat, dif_pos hi] using congrFun hx ⟨i,hi⟩
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro u v huv
    exact Set.disjoint_left.mpr fun x hu hv =>
      huv (Subtype.ext (((he u x).mp hu).symm.trans ((he v x).mp hv)))
  have hd' : Pairwise (Function.onFun Disjoint (fun u => E u ∩ F)) :=
    fun i j hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left
  have heq : observe (front m) ⁻¹' cylinder s U = ⋃ u, E u := by
    ext x
    rw [Set.mem_iUnion]
    change s.restrict (observe (front m) x) ∈ U ↔ _
    exact ⟨fun hx => ⟨⟨_,hx⟩, (he _ x).mpr rfl⟩, fun ⟨u,hu⟩ => (he u x).mp hu ▸ u.property⟩
  rw [heq, Set.iUnion_inter, measureReal_iUnion_fintype hd' (fun u => (hm u).inter hF),
    measureReal_iUnion_fintype hd hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun u _ => (atom_upper D hh s (pat u) B hB).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((beta_sum D h).sum_le_tsum _ (fun i _ => ((D i).beta_bd h).1))) measureReal_nonneg


theorem past_extension (Q : Measure Space) [IsProbabilityMeasure Q] {m : ℕ}
    (F : Set Space) (hf : MeasurableSet F) (c : ℝ) (hc : 0 ≤ c)
    (ht : ∀ T ∈ measurableCylinders (fun _ : ℕ => History m),
      Q.real (observe (front m) ⁻¹' T ∩ F) ≤ Q.real (observe (front m) ⁻¹' T) * c)
    (A : Set (ℕ → History m)) (hA : MeasurableSet A) :
    Q.real (observe (front m) ⁻¹' A ∩ F) ≤ Q.real (observe (front m) ⁻¹' A) * c := by
  let f := observe (front m)
  have hm : Measurable f := obs_meas (front_meas m)
  let R := Q.map f
  have : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map hm.aemeasurable
  let C := measurableCylinders (fun _ : ℕ => History m)
  have hcover : ∃ D, D.Countable ∧ D ⊆ C ∧ R (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _), ?_⟩
    simp
  by_contra! hlt
  let d := Q.real (f ⁻¹' A ∩ F) - Q.real (f ⁻¹' A) * c
  have hd : 0 < d := sub_pos.mpr hlt
  have hc' : 0 < c + 1 := by linarith
  obtain ⟨T, hT, hdiff⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hA
    (ENNReal.ofReal_pos.mpr (div_pos hd hc'))
  have htm := MeasurableSet.of_mem_measurableCylinders hT
  have hD : Q.real (symmDiff (f ⁻¹' T) (f ⁻¹' A)) < d / (c+1) := by
    rw [← Set.preimage_symmDiff, measureReal_def, ← Measure.map_apply hm (htm.symmDiff hA)]
    exact ENNReal.toReal_lt_of_lt_ofReal hdiff
  have hu := (abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff
    (μ := Q) (hm htm).nullMeasurableSet (hm hA).nullMeasurableSet)).2
  have hs : symmDiff (f ⁻¹' T ∩ F) (f ⁻¹' A ∩ F) ⊆ symmDiff (f ⁻¹' T) (f ⁻¹' A) := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hx ⊢
    tauto
  have hv := (abs_le.mp ((abs_measureReal_sub_le_measureReal_symmDiff
    ((hm htm).inter hf).nullMeasurableSet ((hm hA).inter hf).nullMeasurableSet).trans
      (measureReal_mono (μ := Q) hs))).1
  have hg : Q.real (f ⁻¹' T ∩ F) ≤ Q.real (f ⁻¹' T) * c := ht T hT
  have hw := (lt_div_iff₀ hc').mp hD
  unfold d at hw
  linarith [mul_le_mul_of_nonneg_right hu hc]

/-- Product estimate for histories of independent rows and arbitrary future events. -/
theorem product_bound (D : Rows N) (h m : ℕ) (hpos : 0 < h)
    (A : Set (ℕ → Fin (m+1) → Bool)) (B : Set Space)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |(joint D).real (observe (front m) ⁻¹' A ∩ observe (back (m+h)) ⁻¹' B) -
      (joint D).real (observe (front m) ⁻¹' A) * (joint D).real (observe (back (m+h)) ⁻¹' B)| ≤
      (∑' i, (D i).β h) * (joint D).real (observe (front m) ⁻¹' A) := by
  let F := observe (back (m+h)) ⁻¹' B
  let A' := observe (front m) ⁻¹' A
  let b := ∑' i, (D i).β h
  have hb : 0 ≤ b := tsum_nonneg (fun i => ((D i).beta_bd h).1)
  have step (V : Set Space) (hV : MeasurableSet V) :
      (joint D).real (A' ∩ observe (back (m+h)) ⁻¹' V) ≤
        (joint D).real A' * ((joint D).real (observe (back (m+h)) ⁻¹' V) + b) :=
    past_extension (joint D) _ (obs_meas (back_meas _) hV) _
      (add_nonneg measureReal_nonneg hb) (fun T hT => cylinder_upper D hpos T hT V hV) A hA
  have hF : MeasurableSet F := obs_meas (back_meas _) hB
  have hu := step B hB
  have hl := step Bᶜ hB.compl
  change (joint D).real (A' ∩ Fᶜ) ≤ (joint D).real A' * ((joint D).real Fᶜ + b) at hl
  rw [probReal_compl_eq_one_sub hF, ← Set.sdiff_eq] at hl
  change (joint D).real (A' ∩ F) ≤ (joint D).real A' * ((joint D).real F + b) at hu
  change |(joint D).real (A' ∩ F) - (joint D).real A' * (joint D).real F| ≤ b * (joint D).real A'
  rw [abs_le]
  constructor <;> linarith [measureReal_inter_add_sdiff (μ := joint D) (s := A') hF]

theorem past_le (N : ℕ → ℕ) (m : ℕ) : pastSigma (Xsum N) m ≤
    MeasurableSpace.comap (observe (front m)) inferInstance := by
  refine iSup_le fun j => iSup_le fun hj => ?_
  let t : Fin (m+1) := ⟨j, Finset.mem_range.mp hj⟩
  let g : (ℕ → Fin (m+1) → Bool) → ℝ := fun y =>
    ∑' i, w N i * (if y i t then 1 else 0)
  have hg : Measurable g := by
    refine Measurable.tsum fun i => measurable_const.mul ?_
    exact (show Measurable (fun b : Bool => if b then (1 : ℝ) else 0) from
      measurable_of_countable _).comp ((measurable_pi_apply t).comp (measurable_pi_apply i))
  intro A hA
  obtain ⟨B, hB, rfl⟩ := hA
  exact ⟨g ⁻¹' B, hg hB, rfl⟩

theorem future_le (N : ℕ → ℕ) (m : ℕ) : futureSigma (Xsum N) m ≤
    MeasurableSpace.comap (observe (back m)) inferInstance := by
  refine iSup_le fun j => iSup_le fun hj => ?_
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  intro A hA
  obtain ⟨B, hB, rfl⟩ := hA
  exact ⟨Xsum N t ⁻¹' B, Xsum_meas N t hB, rfl⟩

def phi (D : Rows N) (h : ℕ) := if h = 0 then (1 : ℝ) else ∑' i, (D i).β h

theorem a_sum : Summable a := summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem phi_decay (D : Rows N) : Tendsto (phi D) atTop (nhds 0) := by
  have ht := tendsto_tsum_of_dominated_convergence (f := fun h i => (D i).β h)
    (g := fun _ => (0 : ℝ)) a_sum (fun i => (D i).decay) (Eventually.of_forall fun h i => by
      rw [Real.norm_eq_abs, abs_of_nonneg ((D i).beta_bd h).1]
      exact ((D i).beta_bd h).2)
  rw [tsum_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with h hh
  simp [phi, hh.ne']

theorem phi_bound (D : Rows N) (h m : ℕ) (A B : Set Space)
    (hA : MeasurableSet[pastSigma (Xsum N) m] A)
    (hB : MeasurableSet[futureSigma (Xsum N) (m+h)] B) :
    |(joint D).real (A ∩ B) - (joint D).real A * (joint D).real B| ≤
      phi D h * (joint D).real A := by
  by_cases hz : h = 0
  · rw [phi, if_pos hz, one_mul]
    have hi : (joint D).real (A ∩ B) ≤ (joint D).real A :=
      measureReal_mono Set.inter_subset_left
    have hp : 0 ≤ (joint D).real A := ENNReal.toReal_nonneg
    have hq : 0 ≤ (joint D).real B := ENNReal.toReal_nonneg
    have hr : 0 ≤ (joint D).real (A ∩ B) := ENNReal.toReal_nonneg
    have hl : (joint D).real B ≤ 1 := measureReal_le_one
    rw [abs_le]
    constructor <;> nlinarith
  · obtain ⟨U, hU, rfl⟩ := past_le N m A hA
    obtain ⟨V, hV, rfl⟩ := future_le N (m+h) B hB
    rw [phi, if_neg hz]
    exact product_bound D h m (Nat.pos_of_ne_zero hz) U V hU hV

theorem phi_mixing (D : Rows N) : PhiMixing (joint D) (Xsum N) :=
  ⟨phi D, phi_decay D, phi_bound D⟩


/-! ## Variance from rare hits -/

section
variable {i r : ℕ}

theorem bit_lp (Q : Measure Path) [IsProbabilityMeasure Q] (t : ℕ) : MemLp (bit t) 2 Q := by
  refine MemLp.of_bound (bit_meas t).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  unfold bit
  split <;> simp

theorem count_lp (Q : Measure Path) [IsProbabilityMeasure Q] (n : ℕ) : MemLp (count n) 2 Q := by
  unfold count S
  exact memLp_finsetSum _ fun t _ => bit_lp Q t

omit [IsProbabilityMeasure P] in
theorem pull_integral {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} {f : Ω → Ω'}
    (hf : MeasurePreserving f P Q) {g : Ω' → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂P) = ∫ y, g y ∂Q := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

theorem mean_bit (D : Level i r) (t : ℕ) :
    D.law[bit t] = D.law[bit 0] := by
  exact pull_integral (D.inv t) (bit_meas 0)

theorem mean_count (D : Level i r) (n : ℕ) :
    D.law[count n] = (n : ℝ) * D.law[bit 0] := by
  unfold count S
  rw [integral_finsetSum _ (fun j _ => (bit_lp D.law j).integrable (by norm_num))]
  simp [mean_bit D]

theorem count_sq (x : Path) (n : ℕ) : count n x ≤ count n x ^ 2 := by
  have hex : ∃ c : ℕ, count n x = (c : ℝ) := by
    induction n with
    | zero => exact ⟨0, by simp [count, S]⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      have he : count (n+1) x = count n x + bit n x := Finset.sum_range_succ _ _
      rw [he, hc, bit]
      split
      · exact ⟨c+1, by push_cast; rfl⟩
      · exact ⟨c, by simp⟩
  obtain ⟨c, hc⟩ := hex
  rw [hc]
  exact_mod_cast (show c ≤ c ^ 2 from Nat.le_self_pow (by decide) _)

theorem rare_variance (D : Level i r) (hr : 4 ≤ r) {n : ℕ} (hn : n ≤ r) :
    (n : ℝ) / 8 ≤ (r : ℝ)^2 * variance (count n) D.law := by
  have hp : 0 ≤ D.law[bit 0] := integral_nonneg fun x => by simp only [Pi.zero_apply, bit]; split <;> norm_num
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (n : ℝ) ≤ r := by exact_mod_cast hn
  have hb : (n : ℝ) * D.law[bit 0] ≤ 1/2 := by
    have hq : 4 * (n : ℝ) ≤ (r : ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hq hp, D.mean_hi hr]
  have hc := count_lp D.law n
  have hh : D.law[count n] ≤ ∫ x, (count n ^ 2) x ∂D.law :=
    integral_mono (hc.integrable (by norm_num)) hc.integrable_sq (fun x => count_sq x n)
  have hl : D.law[count n] / 2 ≤ variance (count n) D.law := by
    rw [variance_eq_sub hc]
    have ht : D.law[count n] ≤ 1/2 := by rw [mean_count D]; exact hb
    have hs : 0 ≤ D.law[count n] := by rw [mean_count D]; positivity
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (sq_nonneg (r : ℝ)))
  rw [mean_count D]
  linarith [mul_le_mul_of_nonneg_left (D.mean_lo hr) (Nat.cast_nonneg (α := ℝ) n)]

end


/-! ## Square integrability of the weighted series -/

def Y (N : ℕ → ℕ) (t i : ℕ) (x : Space) := w N i * bit t (x i)
def Z (N : ℕ → ℕ) (t i : ℕ) (x : Space) := a i * (N i : ℝ)^2 * bit t (x i)

theorem a_total : ∑' i, a i = 2 := by
  unfold a
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem bit_nn (t : ℕ) (x : Path) : 0 ≤ bit t x := by
  unfold bit
  split <;> norm_num

theorem z_nn (N : ℕ → ℕ) (t i : ℕ) (x : Space) : 0 ≤ Z N t i x := by
  have := a_pos i
  have := bit_nn t (x i)
  unfold Z
  positivity

theorem y_nn (N : ℕ → ℕ) (t i : ℕ) (x : Space) : 0 ≤ Y N t i x := by
  have := a_pos i
  have := bit_nn t (x i)
  unfold Y w
  positivity

theorem proj (D : Rows N) (i : ℕ) :
    MeasurePreserving (fun x : Space => x i) (joint D) (D i).law :=
  measurePreserving_eval_infinitePi (fun j => (D j).law) i

theorem y_mean (D : Rows N) (t i : ℕ) :
    (joint D)[Y N t i] = w N i * (D i).law[bit 0] := by
  unfold Y
  rw [integral_const_mul, pull_integral (proj D i) (bit_meas t), mean_bit]

theorem z_mean (D : Rows N) (hN : Scales N) (t i : ℕ) :
    (joint D)[Z N t i] ≤ 2 * a i := by
  unfold Z
  rw [integral_const_mul, pull_integral (proj D i) (bit_meas t), mean_bit, mul_assoc, mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((D i).mean_hi (hN.large i)) (a_pos i).le


theorem y_le_z (N : ℕ → ℕ) (t i : ℕ) (x : Space) : Y N t i x ≤ Z N t i x := by
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast
      (show N i ≤ N i ^ 2 from Nat.le_self_pow (by decide) _)) (a_pos i).le) (bit_nn t _)

theorem z_meas (N : ℕ → ℕ) (t i : ℕ) : Measurable (Z N t i) :=
  measurable_const.mul ((bit_meas t).comp (measurable_pi_apply i))

theorem z_int (D : Rows N) (t i : ℕ) : Integrable (Z N t i) (joint D) :=
  (((bit_lp (D i).law t).comp_measurePreserving (proj D i)).integrable
    (by norm_num)).const_mul _

theorem square_bound (N : ℕ → ℕ) (t : ℕ) (x : Space)
    (hz : Summable (fun i => Z N t i x)) :
    Xsum N t x ^ 2 ≤ 2 * ∑' i, Z N t i x := by
  have hy : Summable (fun i => Y N t i x) :=
    Summable.of_nonneg_of_le (fun i => y_nn N t i x) (fun i => y_le_z N t i x) hz
  apply le_of_tendsto (hy.hasSum.tendsto_sum_nat.pow 2)
  refine Eventually.of_forall fun k => ?_
  let f := fun i => Real.sqrt (a i)
  let g := fun i => Real.sqrt (a i) * ((N i : ℝ) * bit t (x i))
  have hf (i) : f i ^ 2 = a i := Real.sq_sqrt (a_pos i).le
  have hg (i) : g i ^ 2 = Z N t i x := by
    unfold g Z
    rw [mul_pow, Real.sq_sqrt (a_pos i).le]
    unfold bit
    split <;> ring
  have he (i) : f i * g i = Y N t i x := by
    change f i * (f i * _) = _
    rw [← mul_assoc, ← sq, hf]
    unfold Y w
    ring
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) f g
  simp_rw [he, hf, hg] at hh
  refine hh.trans (mul_le_mul ?_ (hz.sum_le_tsum _ (fun i _ => z_nn N t i x))
    (Finset.sum_nonneg (fun i _ => z_nn N t i x)) (by norm_num))
  exact (a_sum.sum_le_tsum _ (fun i _ => (a_pos i).le)).trans a_total.le


/-! ## Variance of a finite set of levels -/

def component (N : ℕ → ℕ) (n i : ℕ) (x : Space) := w N i * count n (x i)

def initial (N : ℕ → ℕ) (n k : ℕ) : Space → ℝ := ∑ i ∈ Finset.range k, component N n i

theorem component_meas (N : ℕ → ℕ) (n i : ℕ) : Measurable (component N n i) :=
  measurable_const.mul ((count_meas n).comp (measurable_pi_apply i))

theorem component_lp (D : Rows N) (n i : ℕ) : MemLp (component N n i) 2 (joint D) :=
  ((count_lp (D i).law n).comp_measurePreserving (proj D i)).const_mul _

theorem initial_lp (D : Rows N) (n k : ℕ) : MemLp (initial N n k) 2 (joint D) :=
  memLp_finsetSum' _ (fun i _ => component_lp D n i)

theorem component_nn (N : ℕ → ℕ) (n i : ℕ) (x : Space) : 0 ≤ component N n i x := by
  have hw : 0 ≤ w N i := mul_nonneg (a_pos i).le (Nat.cast_nonneg _)
  unfold component count S
  exact mul_nonneg hw (Finset.sum_nonneg (fun j _ => bit_nn j (x i)))

theorem component_mean (D : Rows N) (n i : ℕ) :
    (joint D)[component N n i] = w N i * ((n : ℝ) * (D i).law[bit 0]) := by
  unfold component
  rw [integral_const_mul, pull_integral (proj D i) (count_meas n), mean_count]

theorem component_var (D : Rows N) (n i : ℕ) :
    variance (component N n i) (joint D) = cost i (N i) n (D i) := by
  let f := fun x : Space => x i
  have hv : variance (count n ∘ f) (joint D) = variance (count n) (D i).law := by
    rw [← variance_map (count_meas n).aemeasurable (proj D i).measurable.aemeasurable,
      (proj D i).map_eq]
  unfold component cost
  rw [variance_const_mul]
  exact congrArg (fun v => w N i ^ 2 * v) hv

theorem initial_var (D : Rows N) (n k : ℕ) :
    variance (initial N n k) (joint D) =
      ∑ i ∈ Finset.range k, cost i (N i) n (D i) := by
  have hi : iIndepFun (component N n) (joint D) :=
    iIndepFun_infinitePi (P := fun i => (D i).law)
      (X := fun i x => w N i * count n x)
      (fun i => measurable_const.mul (count_meas n))
  unfold initial
  rw [IndepFun.variance_sum (fun i _ => component_lp D n i)
    (fun i _ j _ hij => hi.indepFun hij)]
  exact Finset.sum_congr rfl fun i _ => component_var D n i


theorem z_series (D : Rows N) (hN : Scales N) (t : ℕ) :
    (∀ᵐ x ∂joint D, Summable fun i => Z N t i x) ∧
    Integrable (fun x => ∑' i, Z N t i x) (joint D) := by
  let g := fun i x => ENNReal.ofReal (Z N t i x)
  have hm (i) : Measurable (g i) := (z_meas N t i).ennreal_ofReal
  have hfin : (∫⁻ x, ∑' i, g i x ∂joint D) < ⊤ := by
    rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
    have he (i) : (∫⁻ x, g i x ∂joint D) = ENNReal.ofReal ((joint D)[Z N t i]) :=
      (ofReal_integral_eq_lintegral_ofReal (z_int D t i)
        (Eventually.of_forall (z_nn N t i))).symm
    simp_rw [he]
    have hp (i) : 0 ≤ (joint D)[Z N t i] := integral_nonneg (z_nn N t i)
    have hs := Summable.of_nonneg_of_le hp (z_mean D hN t) (a_sum.mul_left 2)
    rw [← ENNReal.ofReal_tsum_of_nonneg hp hs]
    exact ENNReal.ofReal_lt_top
  have hz : ∀ᵐ x ∂joint D, Summable (fun i => Z N t i x) := by
    filter_upwards [ae_lt_top (Measurable.tsum hm) hfin.ne] with x hx
    have hs := ENNReal.summable_toReal hx.ne
    simpa only [g, fun i => ENNReal.toReal_ofReal (z_nn N t i x)] using hs
  refine ⟨hz, (Measurable.tsum (z_meas N t)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall
    (show ∀ x, 0 ≤ ∑' i, Z N t i x from fun x => tsum_nonneg fun i => z_nn N t i x))]
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hfin
  filter_upwards [hz] with x hx
  exact ENNReal.ofReal_tsum_of_nonneg (fun i => z_nn N t i x) hx

theorem Xsum_lp (D : Rows N) (hN : Scales N) (t : ℕ) :
    MemLp (Xsum N t) 2 (joint D) := by
  obtain ⟨hz, hi⟩ := z_series D hN t
  apply (memLp_two_iff_integrable_sq (Xsum_meas N t).aestronglyMeasurable).mpr
  refine (hi.const_mul (2 : ℝ)).mono' ((Xsum_meas N t).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hz] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact square_bound N t x hx

theorem S_lp (D : Rows N) (hN : Scales N) (n : ℕ) :
    MemLp (S (Xsum N) n) 2 (joint D) :=
  memLp_finsetSum _ fun i _ => Xsum_lp D hN i


/-! ## Infinite sums and preservation of lower bounds -/

theorem component_series (D : Rows N) (hN : Scales N) (n : ℕ) :
    ∀ᵐ x ∂joint D, HasSum (fun i => component N n i x) (S (Xsum N) n x) := by
  induction n with
  | zero =>
    exact Eventually.of_forall fun x => by simp [component, count, S]
  | succ n ih =>
    filter_upwards [ih, (z_series D hN n).1] with x hx hz
    have hy : Summable (fun i => Y N n i x) :=
      Summable.of_nonneg_of_le (fun i => y_nn N n i x) (fun i => y_le_z N n i x) hz
    have hrec (i) : component N (n+1) i x = component N n i x + Y N n i x := by
      simp only [component, count, S, Finset.sum_range_succ, mul_add, Y]
    simp_rw [hrec]
    rw [show S (Xsum N) (n+1) x = S (Xsum N) n x + Xsum N n x from Finset.sum_range_succ _ _]
    exact hx.add hy.hasSum

theorem initial_nn (N : ℕ → ℕ) (n k : ℕ) (x : Space) : 0 ≤ initial N n k x := by
  rw [initial, Finset.sum_apply]
  exact Finset.sum_nonneg fun i _ => component_nn N n i x

theorem initial_le (D : Rows N) (hN : Scales N) (n k : ℕ) :
    initial N n k ≤ᵐ[joint D] S (Xsum N) n := by
  filter_upwards [component_series D hN n] with x hx
  rw [initial, Finset.sum_apply, ← hx.tsum_eq]
  exact hx.summable.sum_le_tsum _ fun i _ => component_nn N n i x

theorem initial_mean_limit (D : Rows N) (hN : Scales N) (n : ℕ) :
    Tendsto (fun k => (joint D)[initial N n k]) atTop (nhds ((joint D)[S (Xsum N) n])) := by
  refine tendsto_integral_of_dominated_convergence (S (Xsum N) n)
    (fun k => (initial_lp D n k).aestronglyMeasurable)
    ((S_lp D hN n).integrable (by norm_num)) ?_ ?_
  · intro k
    filter_upwards [initial_le D hN n k] with x hx
    rwa [Real.norm_eq_abs, abs_of_nonneg (initial_nn N n k x)]
  · filter_upwards [component_series D hN n] with x hx
    simp only [initial, Finset.sum_apply]
    exact hx.tendsto_sum_nat

theorem variance_floor (D : Rows N) (hN : Scales N) (k n : ℕ) (hn : n ≤ N k) :
    (n : ℝ) * a k ^ 2 / 8 ≤ variance (S (Xsum N) n) (joint D) := by
  have hc : (n : ℝ) * a k ^ 2 / 8 ≤ cost k (N k) n (D k) := by
    unfold cost
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_left (rare_variance (D k) (hN.large k) hn)
      (sq_nonneg (a k))]
  refine hc.trans ?_
  rw [variance_eq_sub (S_lp D hN n)]
  apply ge_of_tendsto ((tendsto_const_nhds).sub ((initial_mean_limit D hN n).pow 2))
  filter_upwards [eventually_gt_atTop k] with j hj
  have hl : cost k (N k) n (D k) ≤ variance (initial N n j) (joint D) := by
    rw [initial_var]
    exact Finset.single_le_sum (f := fun i => cost i (N i) n (D i))
      (fun i _ => mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) (Finset.mem_range.mpr hj)
  rw [variance_eq_sub (initial_lp D n j)] at hl
  refine hl.trans (sub_le_sub ?_ le_rfl)
  refine integral_mono_ae (initial_lp D n j).integrable_sq (S_lp D hN n).integrable_sq ?_
  filter_upwards [initial_le D hN n j] with x hx
  exact pow_le_pow_left₀ (initial_nn N n j x) hx 2


/-! ## Controlling the tail in first moment -/

theorem tail_mean (D : Rows N) (hN : Scales N) (k : ℕ) :
    (joint D)[S (Xsum N) (N k)] ≤ (joint D)[initial N (N k) k] + 4 := by
  have hb (i : ℕ) (hi : k ≤ i) : (joint D)[component N (N k) i] ≤ 2 * a i := by
    have hp : 0 ≤ (D i).law[bit 0] := integral_nonneg (bit_nn 0)
    have hm : (N k : ℝ) ≤ (N i : ℝ) := by exact_mod_cast hN.mono.monotone hi
    rw [component_mean]
    calc
      _ ≤ w N i * ((N i : ℝ) * (D i).law[bit 0]) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hp)
          (mul_nonneg (a_pos i).le (Nat.cast_nonneg _))
      _ = a i * ((N i : ℝ)^2 * (D i).law[bit 0]) := by unfold w; ring
      _ ≤ 2 * a i := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left ((D i).mean_hi (hN.large i)) (a_pos i).le
  have he (l : ℕ) : (joint D)[initial N (N k) l] =
      ∑ i ∈ Finset.range l, (joint D)[component N (N k) i] := by
    simp only [initial, Finset.sum_apply]
    exact integral_finsetSum _ (fun i _ => (component_lp D (N k) i).integrable (by norm_num))
  apply le_of_tendsto (initial_mean_limit D hN (N k))
  filter_upwards [eventually_ge_atTop k] with l hl
  rw [he, he, ← Finset.sum_range_add_sum_Ico _ hl]
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_sum (fun i hi => hb i (Finset.mem_Ico.mp hi).1)).trans ?_
  rw [← Finset.mul_sum]
  have ha := a_sum.sum_le_tsum (Finset.Ico k l) (fun i _ => (a_pos i).le)
  rw [a_total] at ha
  linarith

theorem abs_center_mean {F : Ω → ℝ} (hf : MemLp F 2 P) :
    (∫ x, |F x - P[F]| ∂P) ≤ Real.sqrt (variance F P) := by
  let T := fun x => |F x - P[F]|
  have ht : MemLp T 2 P := (hf.sub (memLp_const _)).abs
  have hv := variance_nonneg T P
  rw [variance_eq_sub ht] at hv
  have he : (∫ x, (T ^ 2) x ∂P) = variance F P := by
    rw [variance_eq_integral hf.aemeasurable]
    simp only [Pi.pow_apply, T, sq_abs]
  rw [he] at hv
  exact (Real.le_sqrt (integral_nonneg (fun x => abs_nonneg _)) (variance_nonneg F P)).mpr
    (sub_nonneg.mp hv)

theorem center_bound {F H : Ω → ℝ} (hf : MemLp F 2 P) (hh : MemLp H 2 P)
    (hle : H ≤ᵐ[P] F) (ht : P[F] ≤ P[H] + 4) :
    (∫ x, |F x - P[F]| ∂P) ≤ Real.sqrt (variance H P) + 8 := by
  have fi := hf.integrable (by norm_num)
  have hi := hh.integrable (by norm_num)
  have hm := integral_mono_ae hi fi hle
  have ih : Integrable (fun x => |H x - P[H]|) P := (hi.sub (integrable_const _)).abs
  have it : Integrable (fun x => F x - H x) P := fi.sub hi
  calc
    _ ≤ ∫ x, |H x - P[H]| + (F x - H x) + (P[F] - P[H]) ∂P := by
      refine integral_mono_ae ((fi.sub (integrable_const _)).abs)
        ((ih.add it).add (integrable_const _)) ?_
      filter_upwards [hle] with x hx
      change |F x - P[F]| ≤ |H x - P[H]| + (F x - H x) + (P[F] - P[H])
      rw [abs_le]
      constructor <;> linarith [le_abs_self (H x - P[H]), neg_le_abs (H x - P[H])]
    _ ≤ _ := by
      have ih' : Integrable (fun x => |H x - P[H]| + (F x - H x)) P := ih.add it
      rw [integral_add ih' (integrable_const _), integral_add ih it,
        integral_sub fi hi, integral_const, probReal_univ, one_smul]
      linarith [abs_center_mean hh]


theorem head_small (D : Rows N) (hN : Scales N) (hs : SmallHead D) (k : ℕ) :
    Real.sqrt (variance (initial N (N k) k) (joint D)) ≤
    Real.sqrt (8 * a k) * Real.sqrt (variance (S (Xsum N) (N k)) (joint D)) := by
  rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (a_pos k).le), initial_var]
  apply Real.sqrt_le_sqrt
  refine (hs k).trans ?_
  have hv := variance_floor D hN k (N k) le_rfl
  linarith [mul_le_mul_of_nonneg_left hv (a_pos k).le]

theorem standardized_mean (D : Rows N) (hN : Scales N) (hs : SmallHead D) (k : ℕ)
    (hv : 0 < Real.sqrt (variance (S (Xsum N) (N k)) (joint D))) :
    (∫ x, |standardized (joint D) (Xsum N) (N k) x| ∂joint D) ≤
      Real.sqrt (8 * a k) + 8 / Real.sqrt (variance (S (Xsum N) (N k)) (joint D)) := by
  simp only [standardized, abs_div, abs_of_pos hv, integral_div]
  rw [div_le_iff₀ hv, add_mul, div_mul_cancel₀ _ hv.ne']
  exact (center_bound (S_lp D hN _) (initial_lp D _ k) (initial_le D hN _ k)
    (tail_mean D hN k)).trans (add_le_add (head_small D hN hs k) le_rfl)

theorem collapse (D : Rows N) (hN : Scales N) (hs : SmallHead D) :
    Collapses (joint D) (Xsum N) N := by
  intro ε hε
  let V := fun n => variance (S (Xsum N) n) (joint D)
  let σ := fun k => Real.sqrt (V (N k))
  have hv : Tendsto V atTop atTop := variance_growth hN (variance_floor D hN)
  have hσ : Tendsto σ atTop atTop := Real.tendsto_sqrt_atTop.comp
    (hv.comp hN.mono.tendsto_atTop)
  have hl := (((a_zero.const_mul 8).sqrt).add
    ((tendsto_const_nhds (x := (8 : ℝ))).div_atTop hσ)).div_const ε
  simp only [mul_zero, Real.sqrt_zero, add_zero, zero_div] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_
  filter_upwards [hσ.eventually (eventually_gt_atTop 0)] with k hk
  let T := fun x => |standardized (joint D) (Xsum N) (N k) x|
  have hi : Integrable T (joint D) :=
    ((((S_lp D hN (N k)).integrable (by norm_num)).sub
      (integrable_const _)).div_const _).abs
  rw [le_div_iff₀ hε, mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => abs_nonneg _) hi ε).trans (standardized_mean D hN hs k hk)


/-! ## Limits of finite-memory laws -/

abbrev Law := ProbabilityMeasure Path

def freq (Q : Law) : ℝ := ∫ x, bit 0 x ∂(Q : Measure Path)
def rate (Q : Law) (n : ℕ) : ℝ := variance (count n) (Q : Measure Path) / (n : ℝ)

theorem path_average {Q : Law} {L : ℕ → Law} (h : Tendsto L atTop (nhds Q))
    {f : Path → ℝ} (hf : Continuous f) :
    Tendsto (fun j => ∫ x, f x ∂(L j : Measure Path)) atTop (nhds (∫ x, f x ∂(Q : Measure Path))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
    (BoundedContinuousFunction.mkOfCompact ⟨f,hf⟩)

theorem bit_cts (t : ℕ) : Continuous (bit t) :=
  (show Continuous (fun b : Bool => if b then (1 : ℝ) else 0) from
    continuous_of_discreteTopology).comp (continuous_apply t)

theorem limit_rate {Q : Law} {L : ℕ → Law} (h : Tendsto L atTop (nhds Q)) (n : ℕ) :
    Tendsto (fun j => rate (L j) n) atTop (nhds (rate Q n)) := by
  have hc : Continuous (count n) := by
    unfold count S
    exact continuous_finsetSum _ fun t _ => bit_cts t
  have he (R : Law) : rate R n = ((∫ x, count n x ^ 2 ∂(R : Measure Path)) -
      (∫ x, count n x ∂(R : Measure Path)) ^ 2) / n := by
    rw [rate, variance_eq_sub (count_lp _ _)]
    rfl
  simp_rw [he]
  exact ((path_average h (hc.pow 2)).sub ((path_average h hc).pow 2)).div_const _

theorem limit_stationary {Q : Law} {L : ℕ → Law} (h : Tendsto L atTop (nhds Q))
    (hi : ∀ j t, (L j : Measure Path).map (shift t) = (L j : Measure Path))
    (t : ℕ) : MeasurePreserving (shift t) (Q : Measure Path) (Q : Measure Path) := by
  have hc : Continuous (shift t) := continuous_pi fun j => continuous_apply (t+j)
  refine ⟨hc.measurable, ?_⟩
  have ht := ((ProbabilityMeasure.continuous_map hc).tendsto Q).comp h
  have he (j) : (L j).map hc.measurable.aemeasurable = L j :=
    ProbabilityMeasure.toMeasure_injective (hi j t)
  have heq : Q.map hc.measurable.aemeasurable = Q :=
    tendsto_nhds_unique (ht.congr' (Eventually.of_forall he)) h
  exact congrArg ProbabilityMeasure.toMeasure heq


/-! ## Iteration estimates and decay of the limiting variance rate -/

theorem shrinking_rate (v d : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j) (hd : ∀ j, 0 ≤ d j)
    (hdec : ∀ j, v (j+1) ≤ (1 - d j) * v j)
    (hdiv : Tendsto (fun n => ∑ j ∈ Finset.range n, d j) atTop atTop) :
    Tendsto v atTop (nhds 0) := by
  have hm : Antitone v := antitone_nat_of_succ_le fun j => by
    nlinarith [hv j, hd j, hdec j]
  have he (n : ℕ) : (∑ j ∈ Finset.range n, d j) * v n ≤ v 0 := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ j ∈ Finset.range n, (v j - v (j+1)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hle := mul_le_mul_of_nonneg_left (hm (Finset.mem_range.mp hj).le) (hd j)
        linarith [hdec j]
      _ = v 0 - v n := Finset.sum_range_sub' _ _
      _ ≤ _ := sub_le_self _ (hv n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := v 0)).div_atTop hdiv) (Eventually.of_forall hv) ?_
  filter_upwards [hdiv.eventually (eventually_gt_atTop 0)] with n hn
  rw [le_div_iff₀ hn, mul_comm]
  exact he n


def envelope (i R : ℕ) (e : ℝ) (h : ℕ) := min (a i) (a ((h-1)/R) + e)

/-- The tests needed on the stationary laws of the finite-memory chains.
The cost d is the decrement in the rate bound. R and e index the coupling tests. -/
structure Tower (i r : ℕ) where
  law : ℕ → Law
  inv : ∀ j t, (law j : Measure Path).map (shift t) = (law j : Measure Path)
  start : 4 ≤ r → 1/2 ≤ (r : ℝ)^2 * freq (law 0) ∧ (r : ℝ)^2 * freq (law 0) ≤ 1
  close : ∀ j, |(r : ℝ)^2 * freq (law (j+1)) - (r : ℝ)^2 * freq (law j)| ≤ a j / 8
  T : ℕ → ℕ
  grow : StrictMono T
  v : ℕ → ℝ
  d : ℕ → ℝ
  vpos : ∀ j, 0 ≤ v j
  dpos : ∀ j, 0 ≤ d j
  drop : ∀ j, v (j+1) ≤ (1 - d j) * v j
  budget : Tendsto (fun n => ∑ j ∈ Finset.range n, d j) atTop atTop
  short : ∀ j n : ℕ, n ≤ T j → rate (law (j+1)) n ≤ rate (law j) n + a j
  long : ∀ j n : ℕ, T j ≤ n → rate (law (j+1)) n ≤ 16 * v j
  R : ℕ → ℕ
  Rpos : ∀ l, 0 < R l
  e : ℕ → ℝ
  epos : ∀ l, 0 ≤ e l
  small : Tendsto e atTop (nhds 0)
  finite_mix : ∀ j l, l < j → ∀ h m : ℕ, 0 < h →
    ∀ (A : Set (History m)) (B : Set Path), B ∈ measurableCylinders (fun _ : ℕ => Bool) →
      let P : Measure Path := law j
      |P.real (front m ⁻¹' A ∩ back (m+h) ⁻¹' B) -
        P.real (front m ⁻¹' A) * P.real (back (m+h) ⁻¹' B)| ≤
        envelope i (R l) (e l) h * P.real (front m ⁻¹' A)


variable {i r : ℕ} {Q : Law} {u : ℕ → ℕ}

theorem a_half (n : ℕ) : a (n+1) = a n / 2 := by
  simp only [a, pow_succ]
  ring

theorem stage_freq (D : Tower i r) (hr : 4 ≤ r) (j : ℕ) :
    1/4 + a j / 4 ≤ (r : ℝ)^2 * freq (D.law j) ∧
    (r : ℝ)^2 * freq (D.law j) ≤ 5/4 - a j / 4 := by
  induction j with
  | zero =>
    have hb := D.start hr
    rw [show a 0 = 1 by simp [a]]
    constructor <;> linarith
  | succ j ih =>
    have h := abs_le.mp (D.close j)
    rw [a_half]
    constructor <;> linarith

theorem limit_freq (D : Tower i r) (ht : Tendsto (D.law ∘ u) atTop (nhds Q)) (hr : 4 ≤ r) :
    1 ≤ 4 * (r : ℝ)^2 * freq Q ∧ (r : ℝ)^2 * freq Q ≤ 2 := by
  have h : Tendsto (fun j => (r : ℝ)^2 * freq (D.law (u j))) atTop
      (nhds ((r : ℝ)^2 * freq Q)) := (path_average ht (bit_cts 0)).const_mul _
  have hlo : 1/4 ≤ (r : ℝ)^2 * freq Q := by
    apply ge_of_tendsto h
    exact Eventually.of_forall fun j => by linarith [(stage_freq D hr (u j)).1, a_pos (u j)]
  refine ⟨by linarith, le_of_tendsto h ?_⟩
  exact Eventually.of_forall fun j => by linarith [(stage_freq D hr (u j)).2, a_pos (u j)]


theorem rate_bound (D : Tower i r) (k n : ℕ) (hn : D.T k ≤ n) (j : ℕ) (hj : k ≤ j) :
    rate (D.law (j+1)) n + 2 * a (j+1) ≤ 16 * D.v k + 2 * a k := by
  have hm : Antitone D.v := antitone_nat_of_succ_le fun z => by
    nlinarith [D.vpos z, D.dpos z, D.drop z]
  have ha : Antitone a := antitone_nat_of_succ_le fun z => by rw [a_half]; linarith [a_pos z]
  induction j, hj using Nat.le_induction with
  | base => linarith [D.long k n hn, ha (Nat.le_succ k)]
  | succ j hj ih =>
    rcases le_total n (D.T (j+1)) with he|he
    · rw [a_half (j+1)]
      linarith [D.short (j+1) n he]
    · linarith [D.long (j+1) n he, hm (show k ≤ j+1 by omega), ha (show k ≤ j+1+1 by omega)]

theorem zero_rate (D : Tower i r) (hu : StrictMono u)
    (ht : Tendsto (D.law ∘ u) atTop (nhds Q)) :
    Tendsto (rate Q) atTop (nhds 0) := by
  have hd := shrinking_rate D.v D.d D.vpos D.dpos D.drop D.budget
  have hb := (hd.const_mul 16).add (a_zero.const_mul 2)
  rw [mul_zero, mul_zero, add_zero] at hb
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le
    (div_nonneg (variance_nonneg _ _) (Nat.cast_nonneg _)), ?_⟩
  intro b hpos
  obtain ⟨k,hk⟩ := (hb.eventually (gt_mem_nhds hpos)).exists
  filter_upwards [eventually_ge_atTop (D.T k)] with n hn
  refine lt_of_le_of_lt (le_of_tendsto (limit_rate ht n) ?_) hk
  filter_upwards [hu.tendsto_atTop.eventually (eventually_gt_atTop k)] with j hj
  change rate (D.law (u j)) n ≤ 16 * D.v k + 2 * a k
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (show u j ≠ 0 by omega)
  rw [hl]
  linarith [rate_bound D k n hn l (by omega), a_pos (l+1)]

def beta (D : Tower i r) (h : ℕ) := ⨅ l, envelope i (D.R l) (D.e l) h

theorem beta_lower (D : Tower i r) (h : ℕ) : 0 ≤ beta D h :=
  le_ciInf fun l => le_min (a_pos i).le (add_nonneg (a_pos _).le (D.epos l))

theorem beta_upper (D : Tower i r) (h l : ℕ) : beta D h ≤ envelope i (D.R l) (D.e l) h := by
  refine ciInf_le ⟨0, ?_⟩ l
  rintro _ ⟨j, rfl⟩
  exact le_min (a_pos i).le (add_nonneg (a_pos _).le (D.epos _))

theorem beta_zero (D : Tower i r) : Tendsto (beta D) atTop (nhds 0) := by
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun h => hb.trans_le (beta_lower D h),
    fun b hb => ?_⟩
  obtain ⟨l,hl⟩ := (D.small.eventually (gt_mem_nhds (half_pos hb))).exists
  obtain ⟨k,hk⟩ := eventually_atTop.1 (a_zero.eventually (gt_mem_nhds (half_pos hb)))
  filter_upwards [eventually_ge_atTop (k * D.R l + 1)] with h hh
  refine lt_of_le_of_lt ((beta_upper D h l).trans (min_le_right _ _)) ?_
  have he := hk ((h-1)/D.R l) ((Nat.le_div_iff_mul_le (D.Rpos l)).mpr (by omega))
  change a ((h-1)/D.R l) < b / 2 at he
  change D.e l < b / 2 at hl
  linarith


theorem clopen_limit {L : ℕ → Law} (ht : Tendsto L atTop (nhds Q))
    {E : Set Path} (he : IsClopen E) :
    Tendsto (fun j => (L j : Measure Path).real E) atTop (nhds ((Q : Measure Path).real E)) := by
  have hc : Continuous (E.indicator (1 : Path → ℝ)) := he.continuous_indicator continuous_const
  simpa only [integral_indicator_one he.isOpen.measurableSet] using path_average ht hc

theorem clopen_cylinder {B : Set Path}
    (hB : B ∈ measurableCylinders (fun _ : ℕ => Bool)) : IsClopen B := by
  obtain ⟨s, U, _, rfl⟩ := (mem_measurableCylinders B).mp hB
  exact (isClopen_discrete U).preimage
    (show Continuous (s.restrict : Path → (s → Bool)) from
      continuous_pi fun j => continuous_apply j.val)

theorem limit_mix_cyl (D : Tower i r) (hu : StrictMono u)
    (ht : Tendsto (D.law ∘ u) atTop (nhds Q)) (h m : ℕ) (hh : 0 < h)
    (A : Set (History m)) (B : Set Path) (hB : B ∈ measurableCylinders (fun _ : ℕ => Bool))
    (l : ℕ) :
    let P : Measure Path := Q
    |P.real (front m ⁻¹' A ∩ back (m+h) ⁻¹' B) -
      P.real (front m ⁻¹' A) * P.real (back (m+h) ⁻¹' B)| ≤
      envelope i (D.R l) (D.e l) h * P.real (front m ⁻¹' A) := by
  have ha : IsClopen (front m ⁻¹' A) :=
    (isClopen_discrete _).preimage (continuous_pi fun j => continuous_apply j.val)
  have hb : IsClopen (back (m+h) ⁻¹' B) :=
    (clopen_cylinder hB).preimage (continuous_pi fun j => continuous_apply (m+h+j))
  refine le_of_tendsto_of_tendsto
    (((clopen_limit ht (ha.inter hb)).sub ((clopen_limit ht ha).mul (clopen_limit ht hb))).abs)
    ((clopen_limit ht ha).const_mul _) ?_
  filter_upwards [hu.tendsto_atTop.eventually (eventually_gt_atTop l)] with j hj
  exact D.finite_mix (u j) l hj h m hh A B hB


theorem future_extension (P : Measure Path) [IsProbabilityMeasure P]
    {E : Set Path} (hE : MeasurableSet E) (n : ℕ) (b : ℝ)
    (ht : ∀ T ∈ measurableCylinders (fun _ : ℕ => Bool),
      |P.real (E ∩ back n ⁻¹' T) - P.real E * P.real (back n ⁻¹' T)| ≤ b)
    {B : Set Path} (hB : MeasurableSet B) :
    |P.real (E ∩ back n ⁻¹' B) - P.real E * P.real (back n ⁻¹' B)| ≤ b := by
  let R := P.map (back n)
  have : IsProbabilityMeasure R := Measure.isProbabilityMeasure_map (back_meas n).aemeasurable
  let C := measurableCylinders (fun _ : ℕ => Bool)
  have hcover : ∃ D, D.Countable ∧ D ⊆ C ∧ R (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _), ?_⟩
    simp
  by_contra! hlt
  obtain ⟨T, hT, hdiff⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hB
    (ENNReal.ofReal_pos.mpr (half_pos (sub_pos.mpr hlt)))
  have htm := MeasurableSet.of_mem_measurableCylinders hT
  have hd := ENNReal.toReal_lt_of_lt_ofReal hdiff
  unfold R at hd
  rw [Measure.map_apply (back_meas n) (htm.symmDiff hB), Set.preimage_symmDiff,
    ← measureReal_def] at hd
  have hm := back_meas n htm
  have hn := back_meas n hB
  have hu := abs_measureReal_sub_le_measureReal_symmDiff
    (μ := P) hm.nullMeasurableSet hn.nullMeasurableSet
  have hs : symmDiff (E ∩ back n ⁻¹' T) (E ∩ back n ⁻¹' B) ⊆
      symmDiff (back n ⁻¹' T) (back n ⁻¹' B) := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hx ⊢
    tauto
  have hv := (abs_measureReal_sub_le_measureReal_symmDiff
    (hE.inter hm).nullMeasurableSet (hE.inter hn).nullMeasurableSet).trans
      (measureReal_mono (μ := P) hs)
  have hw := (mul_le_mul_of_nonneg_left hu (measureReal_nonneg (μ := P) (s := E))).trans
    (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one)
  rw [← abs_of_nonneg (measureReal_nonneg (μ := P) (s := E)), ← abs_mul, mul_sub] at hw
  rcases le_total 0 (P.real (E ∩ back n ⁻¹' B) - P.real E * P.real (back n ⁻¹' B)) with hh|hh
  · rw [abs_of_nonneg hh] at hd
    linarith [abs_le.mp (ht T hT), abs_le.mp hw, abs_le.mp hv]
  · rw [abs_of_nonpos hh] at hd
    linarith [abs_le.mp (ht T hT), abs_le.mp hw, abs_le.mp hv]


/- Finite-memory data. The past is listed most recent bit first. -/
def agrees (n : ℕ) (x y : Path) := ∀ t < n, x t = y t
def word (n : ℕ) (x : Path) : Fin n → Bool := fun j => x j
def extendPast {n : ℕ} (x : Path) (w : Fin n → Bool) : Path :=
  fun t => if ht : t < n then w ⟨n-1-t,by omega⟩ else x (t-n)
def cell {n : ℕ} (w : Fin n → Bool) : Set Path := word n ⁻¹' {w}
def weight (Q : Law) {n : ℕ} (w : Fin n → Bool) := (Q : Measure Path).real (cell w)
def later (Q : Law) (g : ℕ) (B : Set Path) := (Q : Measure Path).real (back g ⁻¹' B)

theorem word_meas (n : ℕ) : Measurable (word n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

theorem cell_meas {n : ℕ} (w : Fin n → Bool) : MeasurableSet (cell w) :=
  word_meas n (measurableSet_singleton w)

theorem weights_total (Q : Law) (n : ℕ) : ∑ w : Fin n → Bool, weight Q w = 1 := by
  have hd : Pairwise (Function.onFun Disjoint (@cell n)) := by
    intro u v huv
    exact Set.disjoint_left.mpr fun x (hu : word n x = u) (hv : word n x = v) =>
      huv (hu.symm.trans hv)
  have he : ⋃ w : Fin n → Bool, cell w = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨word n x,rfl⟩
  unfold weight
  rw [← measureReal_iUnion_fintype hd cell_meas, he, probReal_univ]

/-- Positive finite-memory binary transition law and stationary realization.
The mixture inequality states that conditional predictions given an observed
past lie in every closed interval containing all the state predictions. -/
structure Chain where
  Q : Law
  K : Path → Law
  mem : ℕ
  inv : ∀ t, (Q : Measure Path).map (shift t) = (Q : Measure Path)
  memory : ∀ x y, agrees mem x y → K x = K y
  pos : ∀ x n (w : Fin n → Bool), 0 < weight (K x) w
  markov : ∀ x n (w : Fin n → Bool) (B : Set Path), MeasurableSet B →
    (K x : Measure Path).real (cell w ∩ back n ⁻¹' B) =
      weight (K x) w * (K (extendPast x w) : Measure Path).real B
  mixture : ∀ m g (A : Set (History m)) (B : Set Path), MeasurableSet B →
    ∀ z c : ℝ, (∀ x, |later (K x) g B - z| ≤ c) →
      |(Q : Measure Path).real (front m ⁻¹' A ∩ back (m+(g+1)) ⁻¹' B) -
      (Q : Measure Path).real (front m ⁻¹' A) * z| ≤ c * (Q : Measure Path).real (front m ⁻¹' A)
  v : ℝ
  vpos : 0 < v
  asymptotic : Tendsto (rate Q) atTop (nhds v)

def energy (C : Chain) (x y : Path) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Bool, (Real.sqrt (weight (C.K x) w) - Real.sqrt (weight (C.K y) w))^2

theorem forecast (C : Chain) (x : Path) (n g : ℕ) (B : Set Path) (hb : MeasurableSet B) :
    later (C.K x) (n+g) B =
      ∑ w : Fin n → Bool, weight (C.K x) w * later (C.K (extendPast x w)) g B := by
  have he : back (n+g) ⁻¹' B = ⋃ w : Fin n → Bool, cell w ∩ back n ⁻¹' (back g ⁻¹' B) := by
    have hr (z : Path) : back g (back n z) = back (n+g) z := by
      funext t
      simp [back, shift, Nat.add_assoc]
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, hr]
    exact ⟨fun hz => ⟨word n z, rfl, hz⟩, fun ⟨_,_,hv⟩ => hv⟩
  have hd : Pairwise (Function.onFun Disjoint
      (fun w : Fin n → Bool => cell w ∩ back n ⁻¹' (back g ⁻¹' B))) := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro z hz ht
    exact huv ((show word n z = u from hz.1).symm.trans ht.1)
  unfold later
  rw [he, measureReal_iUnion_fintype hd (fun w =>
    (cell_meas w).inter (back_meas n (back_meas g hb)))]
  exact Finset.sum_congr rfl fun w _ => C.markov x n w _ (back_meas g hb)


/-! ## Hellinger distance on future words -/

/-- Squared Hellinger discrepancy of the two n-bit distributions. -/
def H2 (P Q : Law) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Bool, (Real.sqrt (weight P w) - Real.sqrt (weight Q w))^2

theorem H2_nn (P Q : Law) (n : ℕ) : 0 ≤ H2 P Q n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem H2_symm (P Q : Law) (n : ℕ) : H2 P Q n = H2 Q P n :=
  Finset.sum_congr rfl (fun w _ => by rw [sub_sq_comm])

theorem H2_triangle (P Q R : Law) (n : ℕ) :
    Real.sqrt (H2 P R n) ≤ Real.sqrt (H2 P Q n) + Real.sqrt (H2 Q R n) := by
  let f := fun w : Fin n → Bool => Real.sqrt (weight P w) - Real.sqrt (weight Q w)
  let g := fun w : Fin n → Bool => Real.sqrt (weight Q w) - Real.sqrt (weight R w)
  have he : H2 P R n = H2 P Q n + H2 Q R n + 2 * ∑ w, f w * g w := by
    unfold H2
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by unfold f g; ring
  have hc : (∑ w, f w * g w)^2 ≤ H2 P Q n * H2 Q R n :=
    Finset.sum_mul_sq_le_sq_mul_sq _ f g
  have hl : (∑ w, f w * g w) ≤ Real.sqrt (H2 P Q n) * Real.sqrt (H2 Q R n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (H2_nn _ _ _), Real.sq_sqrt (H2_nn _ _ _)]
    exact hc
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [Real.sq_sqrt (H2_nn P Q n), Real.sq_sqrt (H2_nn Q R n)]⟩

def affinity (P Q : Law) (n : ℕ) :=
  ∑ w : Fin n → Bool, Real.sqrt (weight P w) * Real.sqrt (weight Q w)

theorem H2_affinity (P Q : Law) (n : ℕ) : H2 P Q n = 2 - 2 * affinity P Q n := by
  have he : (2 : ℝ) = (∑ w : Fin n → Bool, weight P w) + ∑ w : Fin n → Bool, weight Q w := by
    rw [weights_total, weights_total]; norm_num
  unfold affinity H2
  conv_rhs => lhs; rw [he]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [sub_sq, Real.sq_sqrt (show 0 ≤ weight P w from measureReal_nonneg),
    Real.sq_sqrt (show 0 ≤ weight Q w from measureReal_nonneg)]
  ring

theorem H2_le (P Q : Law) (n : ℕ) : H2 P Q n ≤ 2 := by
  rw [H2_affinity]
  exact sub_le_self _ (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => by positivity)))

theorem affinity_le (P Q : Law) (n : ℕ) : affinity P Q n ≤ 1 := by
  linarith [H2_affinity P Q n, H2_nn P Q n]


theorem energy_estimate (P Q : Law) (n : ℕ) (f : (Fin n → Bool) → ℝ)
    (M b : ℝ) (hM : 0 ≤ M) (hb : H2 P Q n ≤ b) (hf : ∀ w, |f w| ≤ M) :
    |(∑ w, weight P w * f w) - ∑ w, weight Q w * f w| ≤
      2 * Real.sqrt b * M := by
  let p := @weight P n
  let q := @weight Q n
  let u := fun w => Real.sqrt (p w) - Real.sqrt (q w)
  let v := fun w => (Real.sqrt (p w) + Real.sqrt (q w)) * f w
  have hp (w) : 0 ≤ p w := measureReal_nonneg
  have hq (w) : 0 ≤ q w := measureReal_nonneg
  have huv (w) : p w * f w - q w * f w = u w * v w := by
    unfold u v
    linear_combination -f w * (Real.sq_sqrt (hp w)) + f w * (Real.sq_sqrt (hq w))
  have hv : (∑ w, v w ^ 2) ≤ (2 * M)^2 := by
    calc
      _ ≤ ∑ w, (2 * (p w + q w)) * M^2 := by
        refine Finset.sum_le_sum fun w _ => ?_
        unfold v
        rw [mul_pow]
        refine mul_le_mul ?_ (sq_le_sq.mpr ((hf w).trans (le_abs_self _))) (sq_nonneg _) ?_
        · nlinarith [Real.sq_sqrt (hp w), Real.sq_sqrt (hq w),
            sq_nonneg (Real.sqrt (p w) - Real.sqrt (q w))]
        · exact mul_nonneg (by norm_num) (add_nonneg (hp w) (hq w))
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
          show (∑ w, p w) = 1 from weights_total _ _, show (∑ w, q w) = 1 from weights_total _ _]
        ring
  have hu : (∑ w, u w ^ 2) ≤ b := hb
  have hb' := (Finset.sum_nonneg (s := Finset.univ) fun w _ => sq_nonneg (u w)).trans hu
  change |(∑ w, p w * f w) - ∑ w, q w * f w| ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [huv]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  have he : (2 * Real.sqrt b * M)^2 = b * (2 * M)^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hb']
    ring
  rw [he]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ u v).trans
    (mul_le_mul hu hv (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hb')


/-! ## From conditional word laws to mixing across a gap -/

theorem cylinder_depends (g : ℕ) {B : Set Path}
    (hb : B ∈ measurableCylinders (fun _ : ℕ => Bool)) :
    ∃ (n : ℕ) (f : (Fin n → Bool) → ℝ), (∀ w, |f w| ≤ 1) ∧
      ∀ Q : Law, later Q g B = ∑ w, weight Q w * f w := by
  classical
  obtain ⟨s,U,_,rfl⟩ := (mem_measurableCylinders B).mp hb
  obtain ⟨k,hk⟩ := Finset.exists_nat_subset_range s
  let n := g+k
  let ix : s → Fin n := fun j => ⟨g+j.val,
    Nat.add_lt_add_left (Finset.mem_range.mp (hk j.property)) g⟩
  let W : Set (Fin n → Bool) := {w | (fun j => w (ix j)) ∈ U}
  let f (w : Fin n → Bool) : ℝ := if w ∈ W then 1 else 0
  refine ⟨n,f,fun w => by unfold f; split <;> norm_num, ?_⟩
  intro Q
  let E (w : Fin n → Bool) := if w ∈ W then cell w else ∅
  have hm (w) : MeasurableSet (E w) := by
    unfold E
    split
    · exact cell_meas _
    · exact MeasurableSet.empty
  have hx (w) (x : Path) : x ∈ E w ↔ (w ∈ W ∧ word n x = w) := by
    unfold E
    by_cases h : w ∈ W <;> simp [cell,h]
  have he : back g ⁻¹' cylinder s U = ⋃ w, E w := by
    ext x
    rw [Set.mem_iUnion]
    change word n x ∈ W ↔ _
    exact ⟨fun h => ⟨word n x, (hx _ x).mpr ⟨h,rfl⟩⟩, fun ⟨w,hw⟩ =>
      ((hx w x).mp hw).2.symm ▸ ((hx w x).mp hw).1⟩
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro u v hne
    exact Set.disjoint_left.mpr fun x hu hv =>
      hne (((hx u x).mp hu).2.symm.trans ((hx v x).mp hv).2)
  rw [later, he, measureReal_iUnion_fintype hd hm]
  exact Finset.sum_congr rfl fun w _ => by
    by_cases h : w ∈ W <;> simp [f, E, h, weight]

theorem energy_later (C : Chain) (x y : Path) (g : ℕ) {B : Set Path}
    (hb : B ∈ measurableCylinders (fun _ : ℕ => Bool)) {b : ℝ}
    (he : ∀ n, energy C x y n ≤ b) :
    |later (C.K x) g B - later (C.K y) g B| ≤ 2 * Real.sqrt b := by
  obtain ⟨n,f,hf,hQ⟩ := cylinder_depends g hb
  rw [hQ, hQ]
  simpa only [mul_one] using energy_estimate (C.K x) (C.K y) n f 1 b zero_le_one (he n) hf


theorem block_bound (C : Chain) (R : ℕ) (b c : ℝ)
    (hsmall : 2 * Real.sqrt b ≤ 1/2)
    (he : ∀ x y n, energy C x y n ≤ b)
    (hc : ∀ x y, agrees R x y → ∀ n, energy C x y n ≤ c)
    {B : Set Path} (hb : B ∈ measurableCylinders (fun _ : ℕ => Bool))
    (k g : ℕ) (hg : k * R ≤ g) (x y : Path) :
    |later (C.K x) g B - later (C.K y) g B| ≤ a k + 4 * Real.sqrt c := by
  induction k generalizing g x y with
  | zero =>
    have h := (energy_later C x y g hb (he x y)).trans hsmall
    rw [show a 0 = 1 by simp [a]]
    linarith [Real.sqrt_nonneg c]
  | succ k ih =>
    rw [Nat.succ_mul] at hg
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show R ≤ g by omega)
    have hkr : k * R ≤ t := by omega
    let p := @weight (C.K x) R
    let q := @weight (C.K y) R
    let f := fun w : Fin R → Bool => later (C.K (extendPast x w)) t B
    let v := fun w : Fin R → Bool => later (C.K (extendPast y w)) t B
    let z := later (C.K y) t B
    let M := a k + 4 * Real.sqrt c
    have hM : 0 ≤ M := add_nonneg (a_pos k).le (by positivity)
    have h1 := energy_estimate (C.K x) (C.K y) R (fun w => f w - z) M b hM (he x y R)
      (fun _ => ih t hkr _ y)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, weights_total, one_mul,
      sub_sub_sub_cancel_right] at h1
    have h1' : |(∑ w, p w * f w) - ∑ w, q w * f w| ≤ 1/2 * M :=
      h1.trans (mul_le_mul_of_nonneg_right hsmall hM)
    have h2 : |(∑ w, q w * f w) - ∑ w, q w * v w| ≤ 2 * Real.sqrt c := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ w, q w * (2 * Real.sqrt c) := by
          refine Finset.sum_le_sum fun w _ => ?_
          have hq : 0 ≤ q w := (C.pos y _ _).le
          rw [← mul_sub, abs_mul, abs_of_nonneg hq]
          refine mul_le_mul_of_nonneg_left (energy_later C _ _ t hb (hc _ _ ?_)) hq
          intro j hj
          simp [extendPast,hj]
        _ = _ := by rw [← Finset.sum_mul, show (∑ w, q w) = 1 from weights_total _ _, one_mul]
    have hm := MeasurableSet.of_mem_measurableCylinders hb
    rw [forecast C x R t B hm, forecast C y R t B hm, a_half]
    refine (abs_sub_le _ (∑ w, q w * f w) _).trans ((add_le_add h1' h2).trans ?_)
    unfold M
    linarith


theorem lift_mixture (C : Chain) (m g : ℕ) (A : Set (History m)) (B : Set Path)
    (hb : MeasurableSet B) (c : ℝ) (hc : ∀ x y, |later (C.K x) g B - later (C.K y) g B| ≤ c) :
    let P := (C.Q : Measure Path)
    |P.real (front m ⁻¹' A ∩ back (m+(g+1)) ⁻¹' B) -
      P.real (front m ⁻¹' A) * P.real (back (m+(g+1)) ⁻¹' B)| ≤ c * P.real (front m ⁻¹' A) := by
  refine C.mixture m g A B hb _ c fun x => ?_
  have h := C.mixture m g Set.univ B hb (later (C.K x) g B) c (fun y => hc y x)
  rw [Set.preimage_univ, Set.univ_inter, probReal_univ, one_mul, mul_one, abs_sub_comm] at h
  exact h


/-! ## Chain rule and accumulation of Hellinger errors -/

theorem weight_join (C : Chain) (x : Path) {n k : ℕ} (w : Fin n → Bool) (u : Fin k → Bool) :
    weight (C.K x) (Fin.appendEquiv n k (w,u)) =
      weight (C.K x) w * weight (C.K (extendPast x w)) u := by
  have he : cell (Fin.appendEquiv n k (w,u)) = cell w ∩ back n ⁻¹' cell u := by
    ext z
    change word (n+k) z = Fin.appendEquiv n k (w,u) ↔ word n z = w ∧ word k (back n z) = u
    rw [← (Fin.appendEquiv n k).symm_apply_eq, Fin.appendEquiv_symm_apply, Prod.mk.injEq]
    rfl
  unfold weight
  rw [he]
  exact C.markov x n w _ (cell_meas _)

theorem affinity_split (C D : Chain) (x y : Path) (n k : ℕ) :
    affinity (C.K x) (D.K y) (n+k) =
      ∑ w : Fin n → Bool, Real.sqrt (weight (C.K x) w) * Real.sqrt (weight (D.K y) w) *
        affinity (C.K (extendPast x w)) (D.K (extendPast y w)) k := by
  unfold affinity
  rw [← (Fin.appendEquiv (α := Bool) n k).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [weight_join, weight_join, Real.sqrt_mul (C.pos x n w).le, Real.sqrt_mul (D.pos y n w).le]
  ring

theorem H2_split (C D : Chain) (x y : Path) (n k : ℕ) :
    H2 (C.K x) (D.K y) (n+k) = H2 (C.K x) (D.K y) n +
      ∑ w : Fin n → Bool, Real.sqrt (weight (C.K x) w) * Real.sqrt (weight (D.K y) w) *
        H2 (C.K (extendPast x w)) (D.K (extendPast y w)) k := by
  simp_rw [H2_affinity]
  rw [affinity_split]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp_rw [← mul_assoc, mul_comm _ (2:ℝ), mul_assoc (2:ℝ), ← Finset.mul_sum]
  unfold affinity
  ring


theorem H2_mono (C D : Chain) (x y : Path) :
    Monotone (H2 (C.K x) (D.K y)) := by
  intro n m h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [H2_split C D x y n k]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ =>
    mul_nonneg (by positivity) (H2_nn _ _ _))

theorem memory_cut (C : Chain) (x y : Path) {n : ℕ} (hn : C.mem ≤ n) :
    H2 (C.K x) (C.K y) n = H2 (C.K x) (C.K y) C.mem := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [H2_split C C x y C.mem k]
  have he (w : Fin C.mem → Bool) : C.K (extendPast x w) = C.K (extendPast y w) :=
    C.memory _ _ (fun t ht => by simp [extendPast,ht])
  simp [he, H2]


theorem improve_comparison (C D : Chain) (d : ℝ) (hd : 0 < d) (h1 : d ≤ 1)
    (near : ∀ x, H2 (D.K x) (C.K x) C.mem ≤ (d^2)^2)
    (far : ∀ x, H2 (D.K x) (C.K x) D.mem ≤ (4*d)^2)
    (x y : Path) (n : ℕ) :
    energy D x y n ≤ energy C x y n + 4096 * d^2 := by
  have pref (k : ℕ) (hk : k ≤ C.mem) :
      H2 (D.K x) (D.K y) k ≤ H2 (C.K x) (C.K y) k + 12 * d^2 := by
    have h (z) : Real.sqrt (H2 (D.K z) (C.K z) k) ≤ d^2 :=
      Real.sqrt_le_iff.mpr ⟨sq_nonneg _, (H2_mono D C z z hk).trans (near z)⟩
    have he : Real.sqrt (H2 (D.K x) (D.K y) k) ≤
        Real.sqrt (H2 (C.K x) (C.K y) k) + 2 * d^2 := by
      have ht := H2_triangle (C.K x) (C.K y) (D.K y) k
      rw [H2_symm (C.K y) (D.K y)] at ht
      linarith [H2_triangle (D.K x) (C.K x) (D.K y) k, h x, h y]
    have hS : Real.sqrt (H2 (C.K x) (C.K y) k) ≤ 2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, (H2_le _ _ _).trans (by norm_num)⟩
    have ht := (Real.sqrt_le_iff.mp he).2
    have hm := mul_le_mul_of_nonneg_right hS (sq_nonneg d)
    have hd2 : d^2 ≤ 1 := pow_le_one₀ hd.le h1
    nlinarith [Real.sq_sqrt (H2_nn (C.K x) (C.K y) k), mul_le_mul_of_nonneg_left hd2 (sq_nonneg d)]
  have tail (k : ℕ) (w : Fin C.mem → Bool) : H2 (D.K (extendPast x w)) (D.K (extendPast y w)) k ≤
      64 * d^2 := by
    let z := extendPast x w
    let z' := extendPast y w
    have he : C.K z = C.K z' := C.memory z z' fun t ht => by simp [z,z',extendPast,ht]
    have hb (l : ℕ) (hl : l ≤ D.mem) : H2 (D.K z) (D.K z') l ≤ 64 * d^2 := by
      have h (u) : Real.sqrt (H2 (D.K u) (C.K u) l) ≤ 4*d :=
        Real.sqrt_le_iff.mpr ⟨by positivity, (H2_mono D C u u hl).trans (far u)⟩
      have ht := H2_triangle (D.K z) (C.K z) (D.K z') l
      rw [H2_symm (C.K z) (D.K z'), he] at ht
      have hh := h z
      rw [he] at hh
      have hu : Real.sqrt (H2 (D.K z) (D.K z') l) ≤ 8*d := by linarith [h z']
      linarith [(Real.sqrt_le_iff.mp hu).2]
    rcases le_total k D.mem with hk|hk
    · exact hb _ hk
    · rw [memory_cut D _ _ hk]
      exact hb _ le_rfl
  unfold energy
  change H2 (D.K x) (D.K y) n ≤ H2 (C.K x) (C.K y) n + _
  rcases le_total n C.mem with hn|hn
  · linarith [pref n hn, sq_nonneg d]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [memory_cut C x y (Nat.le_add_right _ _), H2_split D D x y C.mem k]
  have hb : (∑ w : Fin C.mem → Bool, Real.sqrt (weight (D.K x) w) * Real.sqrt (weight (D.K y) w) *
      H2 (D.K (extendPast x w)) (D.K (extendPast y w)) k) ≤ 64 * d^2 := by
    refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (tail k w)
      (show 0 ≤ Real.sqrt (weight (D.K x) w) * Real.sqrt (weight (D.K y) w) by positivity)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (by positivity) (affinity_le _ _ _)
  linarith [pref C.mem le_rfl, sq_nonneg d]


/-- One-step Hellinger control with a nonnegative bounded potential. -/
structure Control (C D : Chain) (b F : ℝ) where
  H : Path → ℝ
  bounds : ∀ x, 0 ≤ H x ∧ H x ≤ F
  step : ∀ x, H2 (D.K x) (C.K x) 1 ≤
    b * (1 + H x - ∑ w : Fin 1 → Bool, weight (C.K x) w * H (extendPast x w))

theorem controlled_path (C D : Chain) {b F : ℝ} (h : Control C D b F)
    (hb : 0 ≤ b) (hF : 0 ≤ F) (hs : Real.sqrt (b * (1+F)) * F ≤ 1)
    (x : Path) (n : ℕ) : H2 (D.K x) (C.K x) n ≤ b * (2 * (n : ℝ) + F) := by
  suffices hs' : ∀ y, H2 (D.K y) (C.K y) n ≤ b * (2 * (n : ℝ) + h.H y) from
    (hs' x).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h.bounds x).2) hb)
  induction n with
  | zero =>
    intro y
    have hw (Q : Law) (w : Fin 0 → Bool) : weight Q w = 1 := by
      have he : cell w = Set.univ := Set.eq_univ_of_forall fun z =>
        (show word 0 z = w from Subsingleton.elim _ _)
      rw [weight, he, probReal_univ]
    have hn := (h.bounds y).1
    simp only [H2, hw, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Nat.cast_zero, mul_zero, zero_add]
    exact mul_nonneg hb hn
  | succ n ih =>
    intro y
    let p := @weight (C.K y) 1
    let q := @weight (D.K y) 1
    let Z := fun w : Fin 1 → Bool => h.H (extendPast y w)
    let W := fun w => Real.sqrt (q w) * Real.sqrt (p w)
    have hp (w) : 0 ≤ p w := (C.pos _ _ _).le
    have hw (w) : 0 ≤ W w := by unfold W; positivity
    have hz (w) : 0 ≤ Z w ∧ Z w ≤ F := h.bounds _
    have h1 : H2 (D.K y) (C.K y) 1 ≤ b * (1 + h.H y - ∑ w, p w * Z w) := h.step y
    have h2 : H2 (D.K y) (C.K y) 1 ≤ b * (1+F) := by
      have nn := Finset.sum_nonneg (s := Finset.univ) (fun w _ => mul_nonneg (hp w) (hz w).1)
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith [(h.bounds y).2]) hb)
    have herr : (∑ w, W w * Z w) - (∑ w, p w * Z w) ≤ 1 := by
      let f := fun w => Real.sqrt (q w) - Real.sqrt (p w)
      let g := fun w => Real.sqrt (p w) * Z w
      have hsq : (∑ w, g w ^ 2) ≤ F^2 := by
        calc
          _ ≤ ∑ w, p w * F^2 := by
            refine Finset.sum_le_sum fun w _ => ?_
            unfold g
            rw [mul_pow, Real.sq_sqrt (hp w)]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hz w).1 (hz w).2 _) (hp w)
          _ = _ := by rw [← Finset.sum_mul, show (∑ w, p w) = 1 from weights_total _ _, one_mul]
      have he (w) : W w * Z w - p w * Z w = f w * g w := by
        unfold W f g
        linear_combination Z w * (Real.sq_sqrt (hp w))
      rw [← Finset.sum_sub_distrib]
      simp_rw [he]
      refine le_trans (b := Real.sqrt (b*(1+F)) * F) ?_ hs
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact (Finset.sum_mul_sq_le_sq_mul_sq _ f g).trans
        (mul_le_mul h2 hsq (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
    have htotal : (∑ w, W w) ≤ 1 := affinity_le _ _ _
    rw [Nat.add_comm n 1, H2_split D C y y 1 n]
    refine (add_le_add h1 (Finset.sum_le_sum (fun w _ =>
      mul_le_mul_of_nonneg_left (ih (extendPast y w)) (hw w)))).trans ?_
    have he (w) : W w * (b * (2 * (n : ℝ) + Z w)) =
        W w * (b * (2 * (n : ℝ))) + b * (W w * Z w) := by ring
    change b * (1 + h.H y - ∑ w, p w * Z w) +
      (∑ w, W w * (b * (2 * (n : ℝ) + Z w))) ≤ _
    simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    push_cast
    linarith [mul_le_mul_of_nonneg_left herr hb, mul_le_mul_of_nonneg_right htotal
      (show 0 ≤ b * (2 * (n : ℝ)) by positivity)]


/-! ## Forgetting the starting state and passing to stationary projections -/

/-- A fixed positive finite kernel forgets its starting past. -/
theorem forget_rate (C : Chain) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (B : Set Path), MeasurableSet B →
      ∀ k (x y : Path), |later (C.K x) (k * C.mem) B - later (C.K y) (k * C.mem) B| ≤ ρ^k := by
  classical
  let r := C.mem
  let z : Fin r → Bool := fun _ => false
  let rep (w : Fin r → Bool) : Path := fun t => if ht : t < r then w ⟨t,ht⟩ else false
  let p (x) := @weight (C.K x) r
  have hp (x w) : 0 ≤ p x w := (C.pos x r w).le
  have hs (x) : ∑ w, p x w = 1 := weights_total _ _
  obtain ⟨w,_,hw⟩ := Finset.exists_min_image Finset.univ (fun w => p (rep w) z)
    (Finset.univ_nonempty)
  let e := p (rep w) z
  have he : 0 < e := C.pos _ _ _
  have he' : e ≤ 1 := measureReal_le_one
  have hm (x : Path) : e ≤ p x z := by
    have hr : C.K (rep (word r x)) = C.K x :=
      C.memory _ _ fun j hj => by simp [rep, r, hj, word]
    have ht := hw (word r x) (Finset.mem_univ _)
    unfold p at ht
    rw [hr] at ht
    exact ht
  let ρ := 1 - e^2
  have hρ : 0 ≤ ρ := by unfold ρ; nlinarith
  refine ⟨ρ, hρ, by unfold ρ; nlinarith, ?_⟩
  intro B hb k
  induction k with
  | zero =>
    intro x y
    rw [pow_zero, abs_sub_le_iff]
    exact ⟨(sub_le_self _ measureReal_nonneg).trans measureReal_le_one,
      (sub_le_self _ measureReal_nonneg).trans measureReal_le_one⟩
  | succ k ih =>
    let M := ρ^k
    have hn : 0 ≤ M := pow_nonneg hρ k
    let f := fun w : Fin r → Bool => later (C.K (extendPast (fun _ => false) w)) (k * r) B
    have hf (u v) : f u - f v ≤ M := (le_abs_self _).trans (ih _ _)
    have hF (x) : later (C.K x) ((k+1) * C.mem) B = ∑ w, p x w * f w := by
      rw [Nat.succ_mul, Nat.add_comm (k*C.mem), forecast C _ _ _ B hb]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hx : C.K (extendPast x u) = C.K (extendPast (fun _ => false) u) :=
        C.memory _ _ fun j hj => by simp [extendPast, hj]
      rw [hx]
    have hdir (x y) : (∑ u, p x u * f u) - (∑ v, p y v * f v) ≤ ρ^(k+1) := by
      let G := fun u v => p x u * p y v * (M - (f u - f v))
      have hg (u v) : 0 ≤ G u v := mul_nonneg (mul_nonneg (hp _ _) (hp _ _))
        (sub_nonneg.mpr (hf u v))
      have hl : e^2 * M ≤ ∑ u, ∑ v, G u v := by
        refine le_trans (b := G z z) ?_ ((Finset.single_le_sum (s := Finset.univ)
          (fun v _ => hg z v) (Finset.mem_univ z)).trans
          (Finset.single_le_sum (fun u _ => Finset.sum_nonneg fun v _ => hg u v)
            (Finset.mem_univ z)))
        simp only [G, sub_self, sub_zero, sq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hm x) (hm y) he.le (hp _ _)) hn
      have heq (u) : ∑ v, G u v =
          p x u * M - p x u * f u + p x u * (∑ v, p y v * f v) := by
        have hrew (v) : G u v = (p x u * M - p x u * f u) * p y v +
            p x u * (p y v * f v) := by unfold G; ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hs, mul_one]
      simp_rw [heq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul] at hl
      rw [pow_succ]
      change _ ≤ M * (1 - e^2)
      linarith
    intro x y
    rw [hF x, hF y, abs_sub_le_iff]
    exact ⟨hdir x y, hdir y x⟩


theorem cell_cylinder {n : ℕ} (w : Fin n → Bool) :
    cell w ∈ measurableCylinders (fun _ : ℕ => Bool) := by
  let s := Finset.range n
  let e (j : Fin n) : s := ⟨j, Finset.mem_range.mpr j.isLt⟩
  let U : Set (s → Bool) := {v | ∀ j, v (e j) = w j}
  refine (mem_measurableCylinders _).mpr ⟨s,U,(Set.toFinite _).measurableSet,?_⟩
  ext x
  exact funext_iff

theorem stationary_center (C : Chain) (g : ℕ) (B : Set Path) (hb : MeasurableSet B) (z c : ℝ)
    (he : ∀ x, |later (C.K x) g B - z| ≤ c) : |(C.Q : Measure Path).real B - z| ≤ c := by
  have ht := C.mixture 0 g Set.univ B hb z c he
  have hp : MeasurePreserving (back (0+(g+1))) (C.Q : Measure Path) (C.Q : Measure Path) :=
    ⟨back_meas _, C.inv _⟩
  rwa [Set.preimage_univ, Set.univ_inter, probReal_univ, one_mul, mul_one,
    hp.measureReal_preimage hb.nullMeasurableSet] at ht

theorem word_average (P : Law) {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (∫ x, f (word n x) ∂(P : Measure Path)) = ∑ w, weight P w * f w := by
  have hi : Integrable f ((P : Measure Path).map (word n)) :=
    (integrable_const (∑ w, ‖f w‖)).mono' (measurable_of_countable f).aestronglyMeasurable
      (Eventually.of_forall fun w => Finset.single_le_sum (fun v _ => norm_nonneg (f v))
        (Finset.mem_univ w))
  rw [← integral_map (word_meas n).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, integral_fintype hi]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.map_apply (word_meas n) (measurableSet_singleton w)]
  rfl


theorem stationary_continuity (C : Chain) (D : ℕ → Chain)
    (he : ∀ n, ∃ b : ℕ → ℝ, Tendsto b atTop (nhds 0) ∧
      ∀ j x, H2 ((D j).K x) (C.K x) n ≤ b j)
    (B : Set Path) (hb : B ∈ measurableCylinders (fun _ : ℕ => Bool)) :
    Tendsto (fun j => ((D j).Q : Measure Path).real B) atTop
      (nhds ((C.Q : Measure Path).real B)) := by
  obtain ⟨ρ,hρ,hlt,hforget⟩ := forget_rate C
  have hm := MeasurableSet.of_mem_measurableCylinders hb
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hlt).eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  let g := k * C.mem
  let z := fun _ : ℕ => false
  have hc := stationary_center C g B hm (later (C.K z) g B) (ρ^k) (fun x => hforget B hm k x z)
  obtain ⟨n,f,hf,hfQ⟩ := cylinder_depends g hb
  obtain ⟨b,ht,hb'⟩ := he n
  have ht' := ht.sqrt.const_mul 2
  rw [Real.sqrt_zero,mul_zero] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds (half_pos hε))] with j hj
  have hd : |((D j).Q : Measure Path).real B - later (C.K z) g B| ≤ ε/2 + ρ^k := by
    apply stationary_center (D j) g B hm
    intro x
    refine (abs_sub_le _ (later (C.K x) g B) _).trans
      (add_le_add ?_ (hforget B hm k x z))
    rw [hfQ, hfQ]
    have hdiff := energy_estimate _ _ n f 1 (b j) zero_le_one (hb' j x) hf
    rw [mul_one] at hdiff
    exact hdiff.trans (le_of_lt hj)
  rw [Real.dist_eq]
  change ρ^k < ε/4 at hk
  linarith [abs_sub_le (((D j).Q : Measure Path).real B) (later (C.K z) g B)
    ((C.Q : Measure Path).real B), abs_sub_comm ((C.Q : Measure Path).real B) (later (C.K z) g B)]

theorem projection_limit {D : ℕ → Chain} {C : Chain}
    (h : ∀ (n : ℕ) (w : Fin n → Bool),
      Tendsto (fun j => weight (D j).Q w) atTop (nhds (weight C.Q w)))
    (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    Tendsto (fun j => ∫ x, f (word n x) ∂((D j).Q : Measure Path)) atTop
      (nhds (∫ x, f (word n x) ∂(C.Q : Measure Path))) := by
  simp_rw [word_average]
  exact tendsto_finsetSum _ fun w _ => (h n w).mul_const _

theorem projection_rate {D : ℕ → Chain} {C : Chain}
    (h : ∀ (n : ℕ) (w : Fin n → Bool),
      Tendsto (fun j => weight (D j).Q w) atTop (nhds (weight C.Q w))) (n : ℕ) :
    Tendsto (fun j => rate (D j).Q n) atTop (nhds (rate C.Q n)) := by
  let f := fun w : Fin n → Bool => ∑ j : Fin n, if w j then (1 : ℝ) else 0
  have he (x) : count n x = f (word n x) := by
    unfold count S f
    rw [← Fin.sum_univ_eq_sum_range (fun j => bit j x)]
    rfl
  have hv (P : Law) : rate P n = ((∫ x, (fun w => f w ^ 2) (word n x) ∂(P : Measure Path)) -
      (∫ x, f (word n x) ∂(P : Measure Path)) ^ 2) / n := by
    rw [rate, variance_eq_sub (count_lp _ _)]
    simp only [Pi.pow_apply,he]
  simp_rw [hv]
  exact ((projection_limit h n (fun w => f w ^ 2)).sub
    ((projection_limit h n f).pow 2)).div_const _


theorem sqrt_ratio_cost {p q z : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hr : q = p * (1-z)) :
    (Real.sqrt q - Real.sqrt p)^2 ≤ p * z^2 := by
  have hn : 0 ≤ 1-z := nonneg_of_mul_nonneg_right (hr ▸ hq) hp
  have he : (Real.sqrt (1-z) - 1)^2 ≤ z^2 := by
    have hx : (Real.sqrt (1-z) - 1) * (Real.sqrt (1-z) + 1) = -z := by
      nlinarith [Real.sq_sqrt hn]
    have hh := congrArg (fun v : ℝ => v^2) hx
    simp only [mul_pow, neg_sq] at hh
    rw [← hh]
    exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith [Real.sqrt_nonneg (1-z)])
  rw [hr, Real.sqrt_mul hp.le, ← mul_sub_one, mul_pow, Real.sq_sqrt hp.le]
  exact mul_le_mul_of_nonneg_left he hp.le

abbrev Score := Path → (Fin 1 → Bool) → ℝ

theorem control_of_tilt (C D : Chain) (b F : ℝ)
    (H : Path → ℝ) (s : Score) (z : Score)
    (hH : ∀ x, 0 ≤ H x ∧ H x ≤ F)
    (poisson : ∀ x, (∑ w, weight (C.K x) w * s x w ^ 2) =
      1 + H x - ∑ w : Fin 1 → Bool, weight (C.K x) w * H (extendPast x w))
    (tilt : ∀ x w, weight (D.K x) w = weight (C.K x) w * (1 - z x w))
    (small : ∀ x w, z x w ^ 2 ≤ b * s x w ^ 2) : Nonempty (Control C D b F) := by
  refine ⟨⟨H,hH,fun x => ?_⟩⟩
  rw [← poisson x, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  refine (sqrt_ratio_cost (C.pos x 1 w) (D.pos x 1 w).le (tilt x w)).trans ?_
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (small x w) (C.pos x 1 w).le


/-! ## The two variance estimates from a block decomposition -/

/-- Moment bounds needed from the martingale decomposition. We may use any
shift of the observed block thanks to stationarity. The boundary term may
include an arbitrary constant so that all identities use uncentered counts. -/
structure Blocks (C D : Chain) (d : ℝ) (T : ℕ) where
  M : ℕ → Path → ℝ
  W : ℕ → Path → ℝ
  R : ℕ → Path → ℝ
  m2 : ∀ n, MemLp (M n) 2 (D.Q : Measure Path)
  w2 : ∀ n, MemLp (W n) 2 (D.Q : Measure Path)
  r2 : ∀ n, MemLp (R n) 2 (D.Q : Measure Path)
  decomp : ∀ n, variance (count n) (D.Q : Measure Path) =
    variance (Real.sqrt C.v • (M n - (2*d) • W n) + R n) (D.Q : Measure Path)
  boundR : ∀ n, variance (R n) (D.Q : Measure Path) ≤ C.v * T
  boundM : ∀ n, T ≤ n → variance (M n) (D.Q : Measure Path) ≤ 4 * (n : ℝ)
  boundW : ∀ n, T ≤ n → variance (W n) (D.Q : Measure Path) ≤ 64 * (n : ℝ)
  gain : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧
    variance (M n) (D.Q : Measure Path) ≤ (1 + d/8) * (n : ℝ) ∧
    (3/8 : ℝ) * n ≤ covariance (M n) (W n) (D.Q : Measure Path)


theorem weighted_variance {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (z : ℝ) (hz : 0 < z) :
    variance (X + Y) P ≤ (1+z) * variance X P + (1+1/z) * variance Y P := by
  have hs : MemLp (z • X) 2 P := hx.const_mul z
  have hv := variance_nonneg (z • X - Y) P
  rw [variance_sub hs hy, variance_smul, covariance_smul_left] at hv
  rw [variance_add hx hy]
  field_simp
  linarith

variable {C D : Chain} {d : ℝ} {T : ℕ}

theorem block_upper (B : Blocks C D d T) (n : ℕ) (z : ℝ) (hz : 0 < z) :
    variance (count n) (D.Q : Measure Path) ≤
      (1+z) * (C.v * variance (B.M n - (2*d) • B.W n) (D.Q : Measure Path)) +
      (1+1/z) * (C.v * T) := by
  have h : MemLp (Real.sqrt C.v • (B.M n - (2*d) • B.W n)) 2 (D.Q : Measure Path) :=
    ((B.m2 n).sub (show MemLp ((2*d) • B.W n) 2 _ from (B.w2 n).const_mul _)).const_mul _
  rw [B.decomp]
  refine (weighted_variance h (B.r2 n) z hz).trans ?_
  rw [variance_smul, Real.sq_sqrt C.vpos.le]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (B.boundR _) (by positivity))

theorem drift_variance (B : Blocks C D d T) (n : ℕ) :
    variance (B.M n - (2*d) • B.W n) (D.Q : Measure Path) =
      variance (B.M n) (D.Q : Measure Path) -
      4*d * covariance (B.M n) (B.W n) (D.Q : Measure Path) +
      (2*d)^2 * variance (B.W n) (D.Q : Measure Path) := by
  have hw : MemLp ((2*d) • B.W n) 2 (D.Q : Measure Path) := (B.w2 n).const_mul _
  rw [variance_sub (B.m2 n) hw, covariance_smul_right, variance_smul]
  ring

theorem long_bound (B : Blocks C D d T) (hd : 0 < d) (hu : d ≤ 1/100000000)
    (n : ℕ) (hn : T ≤ n) : rate D.Q n ≤ 16 * C.v := by
  have hp := C.vpos
  by_cases he : n = 0
  · subst n; simp [rate, hp.le]
  have hM := B.boundM n hn
  have hW := B.boundW n hn
  have hv := variance_nonneg (B.M n + B.W n) (D.Q : Measure Path)
  rw [variance_add (B.m2 n) (B.w2 n)] at hv
  have hh : variance (B.M n - (2*d) • B.W n) (D.Q : Measure Path) ≤ 6 * n := by
    rw [drift_variance B]
    have hc : -(covariance (B.M n) (B.W n) (D.Q : Measure Path)) ≤ 34 * n := by linarith
    have hcoef : 4 + 4*d*34 + (2*d)^2 * 64 ≤ 6 := by nlinarith [mul_le_mul_of_nonneg_left hu hd.le]
    linarith [mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*d by positivity),
      mul_le_mul_of_nonneg_left hW (sq_nonneg (2*d))]
  rw [rate, div_le_iff₀ (by positivity)]
  refine (block_upper B n 1 one_pos).trans ?_
  have ht : (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [mul_le_mul_of_nonneg_left ht hp.le, mul_le_mul_of_nonneg_left hh hp.le,
    mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)]

theorem asymptotic_drop (B : Blocks C D d T) (hd : 0 < d) (hu : d ≤ 1/100000000) :
    D.v ≤ (1-d) * C.v := by
  let z := d / 8
  have hz : 0 < z := by unfold z; positivity
  have hp := C.vpos
  have ha := (tendsto_const_nhds (x := (1+1/z)*(C.v*T))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall : ∀ᶠ n : ℕ in atTop, (1+1/z)*(C.v*T)/(n : ℝ) ≤ z*C.v :=
    ha.eventually (ge_mem_nhds (by positivity))
  by_contra! h
  have hbig := D.asymptotic.eventually (lt_mem_nhds h)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hsmall.and (hbig.and
    ((eventually_ge_atTop T).and (eventually_gt_atTop 0))))
  obtain ⟨n,hkn,hM,hcov⟩ := B.gain k
  obtain ⟨ha',hb',hn,hp'⟩ := hk n hkn
  have hW := B.boundW n hn
  have hh : variance (B.M n - (2*d) • B.W n) (D.Q : Measure Path) ≤
      (1-5*d/4) * n := by
    rw [drift_variance B]
    have hcoef : 1+d/8 - 4*d*(3/8) + (2*d)^2*64 ≤ 1-5*d/4 := by
      nlinarith [mul_le_mul_of_nonneg_left hu hd.le]
    linarith [mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hcov (show 0 ≤ 4*d by positivity),
      mul_le_mul_of_nonneg_left hW (sq_nonneg (2*d))]
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hp'
  have hc : (1+z)*(1-5*d/4) + z ≤ 1-d := by unfold z; nlinarith [sq_nonneg d]
  have hs := (div_le_iff₀ hn').mp ha'
  have ht : (1-d) * C.v < rate D.Q n := hb'
  rw [rate, lt_div_iff₀ hn'] at ht
  linarith [block_upper B n z hz,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ (1+z)*C.v by positivity),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ C.v * n by positivity)]


/-! ## The tilted kernel, score, drift, and telescoping boundary -/

def signo (t : ℝ) : ℝ := if t < 0 then -1 else if t = 0 then 0 else 1

def pastScore (s : Score) (x : Path) (k : ℕ) : ℝ :=
  s (fun j => x (k+1+j)) (fun _ => x k)

def direction (s : Score) (L : ℕ) (x : Path) :=
  signo (∑ k ∈ Finset.range L, pastScore s x k)

def change (s : Score) (d : ℝ) (L : ℕ) (x : Path) (w : Fin 1 → Bool) :=
  direction s L x * ((2*d / Real.sqrt L) * s x w)

theorem change_sq (s : Score) (d : ℝ) (L : ℕ) (x : Path) (w : Fin 1 → Bool) :
    change s d L x w ^ 2 ≤ (2*d / Real.sqrt L)^2 * s x w ^ 2 := by
  unfold change
  rw [mul_pow, mul_pow]
  apply mul_le_of_le_one_left (by positivity)
  unfold direction signo
  split
  · norm_num
  · split <;> norm_num



/-- The Poisson correction for the bit and the normalized transition score. -/
structure Corrections (C : Chain) where
  g : Path → ℝ
  G : ℝ
  bound : ∀ x, |g x| ≤ G
  s : Score
  score : ∀ x w, Real.sqrt C.v * s x w =
    (if w 0 then (1 : ℝ) else 0) - freq C.Q + g (extendPast x w) - g x

def history (n : ℕ) (x : Path) : Path :=
  fun t => if t < n then x (n-1-t) else false

theorem history_eq (x : Path) (n : ℕ) :
    extendPast (history n x) (fun _ : Fin 1 => x n) = history (n+1) x := by
  funext j
  cases j with
  | zero => simp [history,extendPast]
  | succ j =>
    simp [history,extendPast]
    rw [show n - 1 - j = n - (j+1) by omega]

def qval (C : Chain) (s : Score) (x : Path) :=
  ∑ w : Fin 1 → Bool, weight (C.K x) w * s x w ^ 2

namespace Corrections

variable (U : Corrections C) (d : ℝ) (L : ℕ)

def drift (U : Corrections C) (L t : ℕ) (x : Path) :=
  let y := history (L + C.mem + t) x
  qval C U.s y * direction U.s L y / Real.sqrt L

def incr (U : Corrections C) (d : ℝ) (L t : ℕ) (x : Path) :=
  let j := L + C.mem + t
  U.s (history j x) (fun _ => x j) + (2*d) * U.drift L t x

def W (U : Corrections C) (L n : ℕ) := ∑ t ∈ Finset.range n, U.drift L t
def M (U : Corrections C) (d : ℝ) (L n : ℕ) := ∑ t ∈ Finset.range n, U.incr d L t
def endpoint (U : Corrections C) (L n : ℕ) (x : Path) :=
  U.g (history (L + C.mem) x) - U.g (history (L + C.mem + n) x)
def R (U : Corrections C) (L n : ℕ) := U.endpoint L n + fun _ : Path => (n : ℝ) * freq C.Q

theorem telescope (n : ℕ) (x : Path) :
    count n (shift (L+C.mem) x) =
      Real.sqrt C.v * (U.M d L n x - (2*d) * U.W L n x) + U.R L n x := by
  induction n with
  | zero => simp [count,S,M,W,R,endpoint]
  | succ n ih =>
    have hs := U.score (history (L+C.mem+n) x) (fun _ => x (L+C.mem+n))
    rw [history_eq] at hs
    have he : count (n+1) (shift (L+C.mem) x) =
        count n (shift (L+C.mem) x) + bit (L+C.mem+n) x := Finset.sum_range_succ _ _
    rw [he, ih]
    simp only [M, W, R, Finset.sum_range_succ, Pi.add_apply, Nat.cast_add, Nat.cast_one,
      incr, endpoint, bit, ← Nat.add_assoc]
    linear_combination -hs


theorem finite_mem (P : Law) (n : ℕ) (f : Path → ℝ)
    (hf : ∀ x y, agrees n x y → f x = f y) : MemLp f 2 (P : Measure Path) := by
  let u (w : Fin n → Bool) : Path := fun j => if h : j < n then w ⟨j,h⟩ else false
  let F := fun w => f (u w)
  have he : f = F ∘ word n := by
    funext x
    exact hf x (u (word n x)) fun j hj => by simp [u,word,hj]
  rw [he]
  exact MemLp.of_bound ((measurable_of_countable F).comp (word_meas n)).aestronglyMeasurable
    (∑ w, ‖F w‖) (Eventually.of_forall fun x =>
      Finset.single_le_sum (fun v _ => norm_nonneg (F v)) (Finset.mem_univ (word n x)))

theorem history_congr {x y : Path} {m n : ℕ} (hm : m ≤ n) (ha : agrees n x y) :
    history m x = history m y := by
  funext j
  unfold history
  split
  · exact ha _ (by omega)
  · rfl

theorem drift_mem (P : Law) (t : ℕ) : MemLp (U.drift L t) 2 (P : Measure Path) := by
  apply finite_mem P (L+C.mem+t)
  intro x y ha
  simp only [drift, history_congr le_rfl ha]

theorem incr_mem (P : Law) (t : ℕ) : MemLp (U.incr d L t) 2 (P : Measure Path) := by
  apply finite_mem P (L+C.mem+t+1)
  intro x y ha
  have he := history_congr (Nat.le_succ _) ha
  simp only [incr, drift, he, ha (L+C.mem+t) (Nat.lt_succ_self _)]

theorem W_mem (P : Law) (n : ℕ) : MemLp (U.W L n) 2 (P : Measure Path) :=
  memLp_finsetSum' _ (fun t _ => U.drift_mem L P t)

theorem M_mem (P : Law) (n : ℕ) : MemLp (U.M d L n) 2 (P : Measure Path) :=
  memLp_finsetSum' _ (fun t _ => U.incr_mem d L P t)

theorem endpoint_mem (P : Law) (n : ℕ) : MemLp (U.endpoint L n) 2 (P : Measure Path) := by
  apply finite_mem P (L+C.mem+n)
  intro x y ha
  simp only [endpoint, history_congr le_rfl ha, history_congr (Nat.le_add_right _ _) ha]

theorem endpoint_var (P : Law) (n : ℕ) :
    variance (U.R L n) (P : Measure Path) ≤ (2 * U.G)^2 := by
  change variance (fun x => U.endpoint L n x + (n : ℝ) * freq C.Q) _ ≤ _
  have hm := U.endpoint_mem L P n
  have hb (x) : |U.endpoint L n x| ≤ 2 * U.G := by
    unfold endpoint
    exact (abs_sub _ _).trans (by linarith [U.bound (history (L+C.mem) x), U.bound (history (L+C.mem+n) x)])
  rw [variance_add_const hm.aestronglyMeasurable]
  refine (variance_le_sq_of_bounded (Eventually.of_forall fun x => abs_le.mp (hb x))
    hm.aemeasurable).trans ?_
  exact le_of_eq (by ring)

theorem variance_identity (D : Chain) (n : ℕ) :
    variance (count n) (D.Q : Measure Path) =
      variance (Real.sqrt C.v • (U.M d L n - (2*d) • U.W L n) + U.R L n) (D.Q : Measure Path) := by
  have he : count n ∘ shift (L+C.mem) =
      Real.sqrt C.v • (U.M d L n - (2*d) • U.W L n) + U.R L n := by
    funext x
    exact U.telescope d L n x
  rw [← he, ← variance_map (count_meas n).aemeasurable (show Measurable (shift (L+C.mem)) from back_meas _).aemeasurable]
  exact congrArg (variance (count n)) (D.inv _).symm

end Corrections


/-! ## Block moment inequalities -/

/-- Inputs from the finite-chain block calculation. The process starts
with a full new memory window before the first score is evaluated. -/
structure Tests (C D : Chain) (U : Corrections C) (d : ℝ) (T L : ℕ) where
  large : (2 * U.G)^2 ≤ C.v * T
  orthog : ∀ n, covariance (U.M d L n) (U.incr d L n) (D.Q : Measure Path) = 0
  second : ∀ n, variance (U.incr d L n) (D.Q : Measure Path) ≤ 1+d/8
  partialW : ∀ n, T ≤ n → n ≤ L → variance (U.W L n) (D.Q : Measure Path) ≤ 4 * (n : ℝ)
  fullW : ∀ k : ℕ, variance (U.W L (k*L)) (D.Q : Measure Path) ≤ 30 * ((k*L : ℕ) : ℝ)
  remainder : ∀ k n : ℕ, k*L ≤ n → n < k*L+L →
    variance (U.W L n - U.W L (k*L)) (D.Q : Measure Path) ≤ 4 * (L : ℝ)
  γ : ℕ → ℝ
  cross : ∀ k : ℕ, covariance (U.M d L (k*L)) (U.W L (k*L)) (D.Q : Measure Path) =
    (L : ℝ) * ∑ j ∈ Finset.range k, ((k : ℝ) - j) * γ j
  shortGain : 1/2 ≤ ∑ j ∈ Finset.range 4, γ j
  tail : ∀ k : ℕ, ∑ j ∈ Finset.Ico 4 k, |γ j| ≤ 1/16

namespace Tests

variable {U : Corrections C} {L : ℕ} (E : Tests C D U d T L)
include E

theorem totalM (n : ℕ) : variance (U.M d L n) (D.Q : Measure Path) ≤ (1+d/8) * n := by
  induction n with
  | zero => simp [Corrections.M]
  | succ n ih =>
    have he : U.M d L (n+1) = U.M d L n + U.incr d L n := Finset.sum_range_succ _ _
    rw [he, variance_add (U.M_mem d L D.Q _) (U.incr_mem d L D.Q _), E.orthog]
    push_cast
    linarith [E.second n]

theorem totalW (hl : 0 < L) (n : ℕ) (hn : T ≤ n) :
    variance (U.W L n) (D.Q : Measure Path) ≤ 64 * n := by
  rcases le_total n L with h|h
  · linarith [E.partialW n hn h, Nat.cast_nonneg (α := ℝ) n]
  let k := n/L
  have hk : k*L ≤ n := Nat.div_mul_le_self _ _
  have hk' : n < k*L+L := by
    have ha : n % L + k*L = n := by rw [Nat.mul_comm k]; exact Nat.mod_add_div _ _
    have := Nat.mod_lt n hl
    omega
  have h1 := U.W_mem L D.Q (k*L)
  have h2 := (U.W_mem L D.Q n).sub h1
  have ht := weighted_variance h1 h2 (1/2) (by norm_num)
  rw [show U.W L (k*L) + (U.W L n - U.W L (k*L)) = U.W L n by abel] at ht
  have he : ((k*L : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
  have he' : (L : ℝ) ≤ n := by exact_mod_cast h
  linarith [E.fullW k, E.remainder k n hk hk', Nat.cast_nonneg (α := ℝ) n]


theorem cross_lower (k : ℕ) (hk : 4 ≤ k)
    (hm : (∑ j ∈ Finset.range 4, (j : ℝ) * E.γ j) ≤ k / 16) :
    3/8 * ((k*L : ℕ) : ℝ) ≤
      covariance (U.M d L (k*L)) (U.W L (k*L)) (D.Q : Measure Path) := by
  have ha : -(k : ℝ) * (1/16) ≤ ∑ j ∈ Finset.Ico 4 k, ((k : ℝ)-j)*E.γ j := by
    refine (mul_le_mul_of_nonpos_left (E.tail k) (by simp)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).2.le
    have hh := mul_le_mul_of_nonneg_left (neg_le_abs (E.γ j)) (sub_nonneg.mpr hj')
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (abs_nonneg (E.γ j))]
  rw [E.cross, Nat.cast_mul, ← mul_assoc, mul_comm _ (L : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have he : ∑ j ∈ Finset.range 4, ((k : ℝ)-j)*E.γ j =
      (k : ℝ) * (∑ j ∈ Finset.range 4, E.γ j) - ∑ j ∈ Finset.range 4, (j : ℝ)*E.γ j := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [he]
  linarith [mul_le_mul_of_nonneg_left E.shortGain (Nat.cast_nonneg (α := ℝ) k)]

theorem toBlocks (hl : 0 < L) (hu : d ≤ 1/100000000) : Nonempty (Blocks C D d T) := by
  refine ⟨{
    M := U.M d L
    W := U.W L
    R := U.R L
    m2 := U.M_mem d L D.Q
    w2 := U.W_mem L D.Q
    r2 := fun n => (U.endpoint_mem L D.Q n).add (memLp_const _)
    decomp := U.variance_identity d L D
    boundR := fun n => (U.endpoint_var L D.Q n).trans E.large
    boundM := fun n _ => (E.totalM n).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Nat.cast_nonneg _))
    boundW := E.totalW hl
    gain := ?_ }⟩
  intro n
  obtain ⟨k,hk,hk',hk''⟩ := ((eventually_ge_atTop 4).and ((eventually_ge_atTop n).and
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (16 * ∑ j ∈ Finset.range 4, (j : ℝ)*E.γ j))))).exists
  exact ⟨k*L,hk'.trans (Nat.le_mul_of_pos_right k hl),E.totalM _,E.cross_lower k hk (by linarith)⟩

end Tests


def increment (Y : ℕ → Path → ℝ) (L k : ℕ) := Y ((k+1)*L) - Y (k*L)

theorem block_sum (Y : ℕ → Path → ℝ) (L k : ℕ) (h0 : Y 0 = 0) :
    (∑ j ∈ Finset.range k, increment Y L j) = Y (k*L) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, increment]
    abel



/-! ## Short-lag gain and remote covariance bounds -/

/-- A polynomial minorant suffices in place of the sharp Hölder inequality. -/
theorem moment_minorant (x : ℝ) : 18 * x^2 - 2 * x^4 ≤ 21 * |x| := by
  let u := |x|
  have hu : 0 ≤ u := abs_nonneg _
  have h : 0 ≤ 2*u^3 - 18*u + 21 := by
    rcases le_total u (7/6) with he|he
    · linarith [pow_nonneg hu 3]
    · linarith [mul_nonneg (sq_nonneg (u - 7/4)) (show 0 ≤ u+7/2 by linarith)]
  have hp : 18*u^2 - 2*u^4 ≤ 21*u := by linarith [mul_nonneg hu h]
  unfold u at hp
  rwa [show |x|^4 = x^4 by rw [show 4 = 2*2 from rfl, pow_mul, sq_abs]; ring, sq_abs] at hp

theorem moment_abs {X : Ω → ℝ} (hx : MemLp X 2 P)
    (hs : (∫ x, X x ^ 2 ∂P) = 1)
    (hf : (∫ x, X x ^ 4 ∂P) ≤ 31/10) (hi : Integrable (fun x => X x ^ 4) P) :
    14/25 ≤ ∫ x, |X x| ∂P := by
  have h2 := hx.integrable_sq.const_mul (18 : ℝ)
  have h4 := hi.const_mul (2 : ℝ)
  have ha := (hx.integrable (by norm_num)).abs.const_mul (21 : ℝ)
  have he : (∫ x, 18 * (X x)^2 - 2 * (X x)^4 ∂P) ≤ ∫ x, 21 * |X x| ∂P :=
    integral_mono (h2.sub h4) ha fun x => moment_minorant _
  rw [integral_sub h2 h4, integral_const_mul, integral_const_mul, integral_const_mul] at he
  linarith

def testScore (U : Corrections C) (L : ℕ) (x : Path) :=
  U.M 0 L L x / Real.sqrt L

theorem testScore_mem (U : Corrections C) (L : ℕ) :
    MemLp (testScore U L) 2 (C.Q : Measure Path) ∧
    Integrable (fun x => testScore U L x ^ 4) (C.Q : Measure Path) := by
  have he (x y) (hxy : agrees (L+C.mem+L) x y) : testScore U L x = testScore U L y := by
    simp only [testScore, Corrections.M, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hs := Corrections.history_congr (show L+C.mem+j ≤ L+C.mem+L by omega) hxy
    simp only [Corrections.incr, hs, hxy (L+C.mem+j) (by omega), mul_zero, zero_mul, add_zero]
  exact ⟨Corrections.finite_mem C.Q _ _ he,
    ((Corrections.finite_mem C.Q _ (fun x => testScore U L x ^ 4)
      (fun x y h => congrArg (fun z : ℝ => z^4) (he x y h))).integrable (by norm_num))⟩

def oldLag (U : Corrections C) (L k : ℕ) :=
  covariance (U.M 0 L L) (increment (U.W L) L k) (C.Q : Measure Path) / L

theorem from_old_gain (U : Corrections C) (γ : ℕ → ℝ) (L : ℕ)
    (hs : (∫ x, testScore U L x ^ 2 ∂(C.Q : Measure Path)) = 1)
    (hf : (∫ x, testScore U L x ^ 4 ∂(C.Q : Measure Path)) ≤ 31/10)
    (hcompare : ∀ j < 4, |γ j - oldLag U L j| ≤ 1/100)
    (hg : (∫ x, |testScore U L x| ∂(C.Q : Measure Path)) ≤
      (∑ j ∈ Finset.range 4, oldLag U L j) + 1/100) :
    1/2 ≤ ∑ j ∈ Finset.range 4, γ j := by
  have ht := testScore_mem U L
  have hb := moment_abs ht.1 hs hf ht.2
  have he := Finset.sum_le_sum (s := Finset.range 4)
    (fun j hj => (abs_le.mp (hcompare j (Finset.mem_range.mp hj))).1)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at he
  norm_num at he
  linarith


theorem lag_tail (f : ℕ → ℝ) (m : ℕ)
    (hb : ∀ j : ℕ, m ≤ j → |f j| ≤ 8 * (1 / 1000000 : ℝ) ^ ((j-m)/3+1)) (k : ℕ) :
    ∑ j ∈ Finset.Ico m k, |f j| ≤ 1/16 := by
  have he (n : ℕ) : 8 * (1/1000000 : ℝ)^(n/3+1) ≤ 1/1000 * a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 3
      · interval_cases n <;> norm_num [a]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
      have ht := ih j (by omega)
      rw [show (3+j)/3 = j/3 + 1 by omega, pow_succ, show a (3+j) = a j / 8 by
        unfold a; rw [pow_add]; ring]
      linarith [a_pos j]
  rcases le_total m k with hk|hk
  · rw [Finset.sum_Ico_eq_sum_range]
    have ht (j : ℕ) : |f (m+j)| ≤ (1/1000) * a j := by
      refine (hb (m+j) (by omega)).trans ?_
      rw [Nat.add_sub_cancel_left]
      exact he j
    have hh := Finset.sum_le_sum (s := Finset.range (k-m)) (fun j _ => ht j)
    rw [← Finset.mul_sum] at hh
    have ha := a_sum.sum_le_tsum (Finset.range (k-m)) (fun j _ => (a_pos j).le)
    rw [a_total] at ha
    linarith
  · rw [Finset.Ico_eq_empty_of_le hk, Finset.sum_empty]
    norm_num


/-- A one-word Markov prediction identity for the stationary trajectory,
once a full memory has been seen. -/
def Predicts (D : Chain) (j : ℕ) : Prop :=
  ∀ (x : Path) (b : Fin 1 → Bool),
    weight D.Q (Fin.appendEquiv j 1 (word j x, b)) =
    weight D.Q (word j x) * weight (D.K (history j x)) b

def pad {n : ℕ} (w : Fin n → Bool) : Path :=
  fun t => if h : t < n then w ⟨t,h⟩ else false

theorem agrees_pad (n : ℕ) (x : Path) : agrees n (pad (word n x)) x :=
  fun j hj => by simp [pad,word,hj]

theorem predict_zero (D : Chain) (j : ℕ) (hp : Predicts D j)
    (F : Path → ℝ) (f : Score)
    (hpast : ∀ x y, agrees j x y → F x = F y)
    (hz : ∀ x, ∑ w, weight (D.K x) w * f x w = 0) :
    (∫ x, F x * f (history j x) (fun _ => x j) ∂(D.Q : Measure Path)) = 0 := by
  let g (u : Fin (j+1) → Bool) :=
    let w := ((Fin.appendEquiv j 1).symm u).1
    let b := ((Fin.appendEquiv j 1).symm u).2
    F (pad w) * f (history j (pad w)) b
  have he (x) : F x * f (history j x) (fun _ => x j) = g (word (j+1) x) := by
    have hs : (Fin.appendEquiv j 1).symm (word (j+1) x) =
        (word j x, fun _ => x j) := by
      rw [Fin.appendEquiv_symm_apply]
      refine Prod.ext rfl ?_
      funext i
      fin_cases i
      rfl
    simp only [g,hs,hpast _ _ (agrees_pad j x),Corrections.history_congr le_rfl (agrees_pad j x)]
  simp_rw [he]
  rw [word_average, ← (Fin.appendEquiv (α := Bool) j 1).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun w _ => ?_
  have hw : word j (pad w) = w := by funext i; simp [word,pad,i.isLt]
  have ht := hp (pad w)
  rw [hw] at ht
  simp only [ht,g,Equiv.symm_apply_apply]
  have hrew (b : Fin 1 → Bool) :
      weight D.Q w * weight (D.K (history j (pad w))) b *
      (F (pad w) * f (history j (pad w)) b) =
      (weight D.Q w * F (pad w)) *
        (weight (D.K (history j (pad w))) b * f (history j (pad w)) b) := by ring
  simp_rw [hrew, ← Finset.mul_sum, hz, mul_zero]

def innovation (U : Corrections C) (d : ℝ) (L : ℕ) : Score :=
  fun x w => U.s x w + (2*d) * (qval C U.s x * direction U.s L x / Real.sqrt L)

theorem innovation_center (U : Corrections C) (d : ℝ) (L : ℕ) (D : Chain)
    (hs : ∀ x, ∑ w, weight (C.K x) w * U.s x w = 0)
    (ht : ∀ x (w : Fin 1 → Bool), weight (D.K x) w =
      weight (C.K x) w * (1 - change U.s d L x w)) (x : Path) :
    ∑ w, weight (D.K x) w * innovation U d L x w = 0 := by
  have hw (w : Fin 1 → Bool) : weight (D.K x) w * U.s x w =
      weight (C.K x) w * U.s x w - (direction U.s L x * (2*d / Real.sqrt L)) *
        (weight (C.K x) w * U.s x w ^ 2) := by
    rw [ht,change]
    ring
  simp only [innovation,mul_add,Finset.sum_add_distrib, ← Finset.sum_mul,weights_total,one_mul]
  simp_rw [hw, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]
  unfold qval
  ring


theorem past_cov (U : Corrections C) (D : Chain) (d : ℝ) (L n : ℕ)
    (hp : Predicts D (L+C.mem+n))
    (hz : ∀ x, ∑ w, weight (D.K x) w * innovation U d L x w = 0)
    (F : Path → ℝ) (hm : MemLp F 2 (D.Q : Measure Path))
    (ha : ∀ x y, agrees (L+C.mem+n) x y → F x = F y) :
    covariance F (U.incr d L n) (D.Q : Measure Path) = 0 := by
  have he : (∫ x, (F * U.incr d L n) x ∂(D.Q : Measure Path)) = 0 :=
    predict_zero D _ hp F _ ha hz
  have hu : (∫ x, U.incr d L n x ∂(D.Q : Measure Path)) = 0 := by
    have h := predict_zero D _ hp (fun _ => 1) _ (fun _ _ _ => rfl) hz
    simp only [one_mul] at h
    exact h
  rw [covariance_eq_sub hm (U.incr_mem d L D.Q n), he, hu, mul_zero, sub_zero]

theorem past_M (U : Corrections C) (D : Chain) (d : ℝ) (L n : ℕ)
    (hp : Predicts D (L+C.mem+n))
    (hz : ∀ x, ∑ w, weight (D.K x) w * innovation U d L x w = 0) :
    covariance (U.M d L n) (U.incr d L n) (D.Q : Measure Path) = 0 := by
  refine past_cov U D d L n hp hz _ (U.M_mem d L D.Q n) ?_
  intro x y ha
  simp only [Corrections.M,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have he := Corrections.history_congr (show L+C.mem+j ≤ L+C.mem+n by omega) ha
  simp only [Corrections.incr,Corrections.drift,he,ha (L+C.mem+j) (by omega)]

theorem past_W (U : Corrections C) (D : Chain) (d : ℝ) (L k : ℕ)
    (hp : ∀ n, Predicts D (L+C.mem+n))
    (hz : ∀ x, ∑ w, weight (D.K x) w * innovation U d L x w = 0) :
    covariance (increment (U.M d L) L k) (U.W L (k*L)) (D.Q : Measure Path) = 0 := by
  have he : increment (U.M d L) L k = ∑ j ∈ Finset.Ico (k*L) ((k+1)*L), U.incr d L j := by
    have hle : k*L ≤ (k+1)*L := Nat.mul_le_mul_right _ (Nat.le_succ _)
    unfold increment Corrections.M
    rw [← Finset.sum_range_add_sum_Ico _ hle]
    abel
  rw [he, covariance_sum_left' (fun j _ => U.incr_mem d L D.Q j) (U.W_mem L D.Q _)]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [covariance_comm]
  refine past_cov U D d L n (hp _) hz _ (U.W_mem L D.Q _) ?_
  intro x y ha
  simp only [Corrections.W,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hk := (Finset.mem_Ico.mp hn).1
  have hj' := Finset.mem_range.mp hj
  have heq := Corrections.history_congr (show L+C.mem+j ≤ L+C.mem+n by omega) ha
  simp only [Corrections.drift,heq]

/-- Local block estimates before summing covariances over many blocks. -/
structure LocalTests (C D : Chain) (U : Corrections C) (d : ℝ) (T L : ℕ) where
  large : (2 * U.G)^2 ≤ C.v * T
  predicts : ∀ n, Predicts D (L+C.mem+n)
  second : ∀ n, variance (U.incr d L n) (D.Q : Measure Path) ≤ 1+d/8
  partialW : ∀ n, T ≤ n → n ≤ L → variance (U.W L n) (D.Q : Measure Path) ≤ 4 * (n : ℝ)
  remainder : ∀ k n : ℕ, k*L ≤ n → n ≤ k*L+L →
    variance (U.W L n - U.W L (k*L)) (D.Q : Measure Path) ≤ 4 * (L : ℝ)
  ζ : ℕ → ℝ
  γ : ℕ → ℝ
  ww : ∀ j k, j < k → covariance (increment (U.W L) L j) (increment (U.W L) L k)
    (D.Q : Measure Path) ≤ L * ζ (k-1-j)
  mw : ∀ j k, j ≤ k → covariance (increment (U.M d L) L j) (increment (U.W L) L k)
    (D.Q : Measure Path) = L * γ (k-j)
  ζsmall : ∀ j, j < 3 → ζ j ≤ 4
  ζtail : ∀ j : ℕ, 3 ≤ j → |ζ j| ≤ 8 * (1 / 1000000 : ℝ) ^ ((j-3)/3+1)
  tail : ∀ j : ℕ, 4 ≤ j → |γ j| ≤ 8 * (1 / 1000000 : ℝ) ^ ((j-4)/3+1)
  normalized : (∫ x, testScore U L x ^ 2 ∂(C.Q : Measure Path)) = 1
  fourth : (∫ x, testScore U L x ^ 4 ∂(C.Q : Measure Path)) ≤ 31/10
  compare : ∀ j < 4, |γ j - oldLag U L j| ≤ 1/100
  old_gain : (∫ x, |testScore U L x| ∂(C.Q : Measure Path)) ≤
      (∑ j ∈ Finset.range 4, oldLag U L j) + 1/100


namespace LocalTests

variable {U : Corrections C} {L : ℕ} (E : LocalTests C D U d T L)
include E

theorem zeta_bound (k : ℕ) : ∑ j ∈ Finset.range k, E.ζ j ≤ 13 := by
  have he (n : ℕ) (hn : n ≤ 3) : ∑ j ∈ Finset.range n, E.ζ j ≤ 12 := by
    have h := Finset.sum_le_sum (s := Finset.range n)
      (fun j hj => E.ζsmall j (lt_of_lt_of_le (Finset.mem_range.mp hj) hn))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    linarith [show (n : ℝ) ≤ 3 by exact_mod_cast hn]
  rcases le_total k 3 with hk|hk
  · linarith [he k hk]
  rw [← Finset.sum_range_add_sum_Ico _ hk]
  have ht := (Finset.sum_le_sum (s := Finset.Ico 3 k) fun j _ =>
    le_abs_self (E.ζ j)).trans (lag_tail E.ζ 3 E.ζtail k)
  linarith [he 3 le_rfl]

theorem full_bound (k : ℕ) :
    variance (U.W L (k*L)) (D.Q : Measure Path) ≤ 30 * ((k*L : ℕ) : ℝ) := by
  have hw (j) : MemLp (increment (U.W L) L j) 2 (D.Q : Measure Path) :=
    (U.W_mem L _ _).sub (U.W_mem L _ _)
  induction k with
  | zero => simp [Corrections.W]
  | succ k ih =>
    have hc : covariance (U.W L (k*L)) (increment (U.W L) L k) (D.Q : Measure Path) ≤
        (L : ℝ) * 13 := by
      rw [← block_sum (U.W L) L k (by simp [Corrections.W]),
        covariance_sum_left' (fun j _ => hw j) (hw k)]
      refine (Finset.sum_le_sum fun j hj => E.ww j k (Finset.mem_range.mp hj)).trans ?_
      rw [← Finset.mul_sum, Finset.sum_range_reflect]
      exact mul_le_mul_of_nonneg_left (E.zeta_bound k) (Nat.cast_nonneg _)
    have hv : variance (increment (U.W L) L k) (D.Q : Measure Path) ≤ 4 * (L : ℝ) :=
      E.remainder k _ (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul])
    have ht := variance_add (U.W_mem L D.Q (k*L)) (hw k)
    rw [show U.W L (k*L) + increment (U.W L) L k = U.W L ((k+1)*L) by unfold increment; abel] at ht
    rw [ht, Nat.succ_mul, Nat.cast_add]
    linarith

theorem cross_eq (hz : ∀ x, ∑ w, weight (D.K x) w * innovation U d L x w = 0) (k : ℕ) :
    covariance (U.M d L (k*L)) (U.W L (k*L)) (D.Q : Measure Path) =
      (L : ℝ) * ∑ j ∈ Finset.range k, ((k : ℝ)-j)*E.γ j := by
  have hm (j) : MemLp (increment (U.M d L) L j) 2 (D.Q : Measure Path) :=
    (U.M_mem d L _ _).sub (U.M_mem d L _ _)
  induction k with
  | zero => simp [Corrections.W, Corrections.M]
  | succ k ih =>
    have hx : covariance (U.M d L ((k+1)*L)) (increment (U.W L) L k)
        (D.Q : Measure Path) = (L : ℝ) * ∑ j ∈ Finset.range (k+1), E.γ j := by
      have hw : MemLp (increment (U.W L) L k) 2 (D.Q : Measure Path) :=
        (U.W_mem L _ _).sub (U.W_mem L _ _)
      rw [← block_sum (U.M d L) L (k+1) (by simp [Corrections.M]),
        covariance_sum_left' (fun j _ => hm j) hw]
      rw [← Finset.sum_range_reflect E.γ (k+1), Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => E.mw j k (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hy := past_W U D d L k E.predicts hz
    unfold increment at hx hy
    rw [covariance_sub_right (U.M_mem d L _ _) (U.W_mem L _ _) (U.W_mem L _ _)] at hx
    rw [covariance_sub_left (U.M_mem d L _ _) (U.M_mem d L _ _) (U.W_mem L _ _)] at hy
    have he : ∑ j ∈ Finset.range (k+1), (((k+1 : ℕ) : ℝ)-j)*E.γ j =
        (∑ j ∈ Finset.range k, ((k : ℝ)-j)*E.γ j) + ∑ j ∈ Finset.range (k+1), E.γ j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ E.γ, ← add_assoc, ← Finset.sum_add_distrib]
      push_cast
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · ring
    rw [he]
    linarith

theorem toTests (hz : ∀ x, ∑ w, weight (D.K x) w * innovation U d L x w = 0) : Nonempty (Tests C D U d T L) :=
  ⟨⟨E.large, fun n => past_M U D d L n (E.predicts n) hz, E.second, E.partialW, E.full_bound,
    fun k n h h' => E.remainder k n h h'.le, E.γ, E.cross_eq hz, from_old_gain U E.γ L E.normalized E.fourth E.compare E.old_gain,
    lag_tail E.γ 4 E.tail⟩⟩

end LocalTests


/-! ## The local perturbation problem -/
/-- A family of stationary sign-feedback trials. The free parameter d is half
the perturbation size used in the packet. The bounds on H allow a constant
translation of the solution of the second Poisson equation. -/
structure Feedback (C : Chain) (d : ℝ) (t : ℕ) where
  cut : ℕ
  valid : t ≤ cut
  H : Path → ℝ
  F : ℝ
  hF : 0 ≤ F
  bounds : ∀ x, 0 ≤ H x ∧ H x ≤ F
  U : Corrections C
  centered : ∀ x, ∑ w, weight (C.K x) w * U.s x w = 0
  poisson : ∀ x, (∑ w, weight (C.K x) w * U.s x w ^ 2) =
      1 + H x - ∑ w : Fin 1 → Bool, weight (C.K x) w * H (extendPast x w)
  L : ℕ → ℕ
  lengths : ∀ j, j+1 ≤ L j
  size : ∀ j, 2 * (C.mem : ℝ) + F ≤ 2 * (L j : ℝ)
  D : ℕ → Chain
  order : ∀ j, (D j).mem = L j + C.mem
  transition : ∀ j x (w : Fin 1 → Bool), weight ((D j).K x) w =
    weight (C.K x) w * (1 - change U.s d (L j) x w)
  estimates : ∀ j, LocalTests C (D j) U d cut (L j)


/- A positive binary transition with a specified memory bound. -/
abbrev Letter := Fin 1 → Bool
abbrev State (r : ℕ) := Fin r → Bool
def LocalAt {α : Type} (r : ℕ) (f : Path → α) :=
  ∀ x y, agrees r x y → f x = f y

theorem word_pad {n} (u : State n) : word n (pad u) = u := by
  funext i
  simp [word,pad,i.isLt]

theorem loc_bound {r} {f : Path → ℝ} (hf : LocalAt r f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ (fun w : State r => |f (pad w)|)
    Finset.univ_nonempty
  refine ⟨_, abs_nonneg (f (pad w)), fun x => ?_⟩
  simpa only [hf _ _ (agrees_pad r x)] using hw (word r x) (Finset.mem_univ _)

theorem push_agree {x y : Path} {n} (h : agrees n x y) (w : Letter) :
    agrees (n+1) (extendPast x w) (extendPast y w) := by
  intro j hj
  cases j with
  | zero => rfl
  | succ j => simp [extendPast, h j (by omega)]

theorem push_loc {x y : Path} {n} (h : agrees n x y) (w : Letter) :
    agrees n (extendPast x w) (extendPast y w) :=
  fun j hj => push_agree h w j (by omega)

structure Kernel1 (r : ℕ) where
  p : Score
  pos : ∀ x b, 0 < p x b
  total : ∀ x, ∑ b, p x b = 1
  loc : LocalAt r p

def kernel (C : Chain) : Kernel1 C.mem :=
  ⟨fun x => @weight (C.K x) 1, fun _ _ => C.pos _ _ _, fun _ => weights_total _ _,
    fun x y h => by dsimp only; rw [C.memory x y h]⟩

namespace Kernel1
variable {r : ℕ} (A : Kernel1 r)
def nxt (x : State r) (b : Letter) : State r := word r (extendPast (pad x) b)
def basePt (r : ℕ) : State r := fun _ => false

def system : (State r → ℝ) →ₗ[ℝ] (State r → ℝ) where
  toFun g x := g x + g (basePt r) - ∑ b, A.p (pad x) b * g (nxt x b)
  map_add' g h := by
    funext x
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' z g := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ z, ← Finset.mul_sum]
    ring

theorem reachable (x y : State r) (s : State r → Prop)
    (hx : s x) (h : ∀ z, s z → ∀ b, s (nxt z b)) : s y := by
  have H (n : ℕ) (hn : n ≤ r) (u : Path) :
      ∃ z : State r, s z ∧ agrees n (pad z) u := by
    induction n generalizing u with
    | zero => exact ⟨x,hx,fun j hj => by omega⟩
    | succ n ih =>
      obtain ⟨z,hz,ha⟩ := ih (by omega) (fun i => u (i+1))
      let b : Letter := fun _ => u 0
      refine ⟨nxt z b,h z hz b,fun j hj => ?_⟩
      rw [show pad (nxt z b) j = extendPast (pad z) b j from agrees_pad r _ _ (by omega)]
      cases j with
      | zero => rfl
      | succ j => simpa [extendPast] using ha j (by omega)
  obtain ⟨z,hz,ha⟩ := H r le_rfl (pad y)
  have he : z = y := by
    rw [← word_pad z, ← word_pad y]
    exact funext fun j => ha j j.isLt
  rwa [← he]

theorem unique_zero (g : State r → ℝ) (h : A.system g = 0) : g = 0 := by
  have he (x) : g x + g (basePt r) - (∑ b, A.p (pad x) b * g (nxt x b)) = 0 :=
    congrFun h x
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ g Finset.univ_nonempty
  obtain ⟨y,_,hy⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have hu (z) (b : Letter) (_ : b ∈ Finset.univ) :
      A.p (pad z) b * g (nxt z b) ≤ A.p (pad z) b * g x :=
    mul_le_mul_of_nonneg_left (hx _ (Finset.mem_univ _)) (A.pos _ _).le
  have L := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    mul_le_mul_of_nonneg_left (hy (nxt y b) (Finset.mem_univ _)) (A.pos (pad y) b).le)
  have U := Finset.sum_le_sum (hu x)
  rw [← Finset.sum_mul,A.total,one_mul] at L U
  have hz : g (basePt r) = 0 := by linarith [he x, he y]
  have ha (z) : g z = g x := by
    apply reachable x z (fun t => g t = g x) rfl
    intro t ht b
    apply mul_left_cancel₀ (A.pos (pad t) b).ne'
    apply (Finset.sum_eq_sum_iff_of_le (hu t)).mp _ b (Finset.mem_univ _)
    rw [← Finset.sum_mul,A.total,one_mul]
    change g t = g x at ht
    linarith [he t]
  exact funext fun t => (ha t).trans ((ha _).symm.trans hz)

def act (f : Path → ℝ) (x : Path) := ∑ b, A.p x b * f (extendPast x b)

theorem solve (u : Path → ℝ) (hu : LocalAt r u) :
    ∃ (c : ℝ) (g : Path → ℝ), LocalAt r g ∧
      ∀ x, u x = c + g x - A.act g x := by
  have hi : Function.Injective A.system := by
    intro f g h
    apply sub_eq_zero.mp
    apply A.unique_zero
    rw [map_sub,h,sub_self]
  obtain ⟨g,hg⟩ := LinearMap.surjective_of_injective hi (fun x => u (pad x))
  have hl : LocalAt r (fun x => g (word r x)) :=
    fun _ _ h => congrArg g (funext fun i => h i i.isLt)
  refine ⟨g (basePt r),_,hl, fun x => ?_⟩
  have he : g (word r x) + g (basePt r) -
      (∑ b, A.p (pad (word r x)) b * g (nxt (word r x) b)) = u (pad (word r x)) :=
    congrFun hg (word r x)
  rw [hu _ _ (agrees_pad r x), A.loc _ _ (agrees_pad r x), add_comm] at he
  rw [← he, act]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  exact congrArg (_ * ·) (hl _ _ (push_loc (agrees_pad r x) b))

end Kernel1


/- Finite expectations. The arguments of ev are functions of the reversed word. -/
structure Mean (α : Type) where
  ap : (α → ℝ) → ℝ
  const : ∀ c, ap (fun _ => c) = c
  sub : ∀ f g, ap (fun x => f x - g x) = ap f - ap g
  mul : ∀ c f, ap (fun x => c * f x) = c * ap f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → ap f ≤ ap g

instance {α} : CoeFun (Mean α) (fun _ => (α → ℝ) → ℝ) := ⟨Mean.ap⟩

namespace Mean
variable {α : Type} (E : Mean α)

theorem add (f g) : E (fun x => f x + g x) = E f + E g := by
  have h := E.sub (fun x => f x + g x) g
  simp only [add_sub_cancel_right] at h
  linarith

theorem mul' (f : α → ℝ) (c) : E (fun x => f x * c) = E f * c := by
  simp only [mul_comm _ c, E.mul]

theorem cong {f g} (h : ∀ x, f x = g x) : E f = E g := congrArg E.ap (funext h)

theorem le {f : α → ℝ} {c} (h : ∀ x, f x ≤ c) : E f ≤ c :=
  (E.mono (g := fun _ => c) h).trans_eq (E.const c)

theorem ge {f : α → ℝ} {c} (h : ∀ x, c ≤ f x) : c ≤ E f :=
  (E.const c).symm.trans_le (E.mono (f := fun _ => c) h)

theorem abs_le_avg (f : α → ℝ) : |E f| ≤ E (fun x => |f x|) := by
  rw [abs_le]
  have h := E.mono (f := fun x => (-1) * f x) (g := fun x => |f x|) (by
    intro x; simpa using neg_le_abs (f x))
  rw [E.mul] at h
  exact ⟨by linarith,E.mono (fun x => le_abs_self _)⟩

theorem bound {f : α → ℝ} {c} (h : ∀ x, |f x| ≤ c) : |E f| ≤ c :=
  (E.abs_le_avg _).trans (E.le h)

theorem sum {ι : Type} (s : Finset ι) (f : ι → α → ℝ) :
    E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E.const]
  | @insert a s ha ih => simp only [Finset.sum_insert ha,E.add,ih]

def dist {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (X : ι → α) : Mean α where
  ap f := ∑ i, p i * f (X i)
  const c := by rw [← Finset.sum_mul, hs, one_mul]
  sub f g := by simp only [mul_sub, Finset.sum_sub_distrib]
  mul c f := by simp_rw [mul_left_comm _ c, ← Finset.mul_sum]
  mono h := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (hp i)
end Mean

def ev (Q : Law) (n : ℕ) : Mean Path :=
  Mean.dist (@weight Q n) (fun _ => measureReal_nonneg) (weights_total Q n)
    (fun w => history n (pad w))

def Kernel1.row {r} (A : Kernel1 r) (x : Path) : Mean Letter :=
  Mean.dist (A.p x) (fun b => (A.pos x b).le) (A.total x) id

theorem ev_integral (Q : Law) (n : ℕ) (f : Path → ℝ) :
    ev Q n f = ∫ x, f (history n x) ∂(Q : Measure Path) := by
  have he (x) : f (history n x) = f (history n (pad (word n x))) :=
    congrArg f (Corrections.history_congr le_rfl (agrees_pad n x)).symm
  exact ((word_average Q (fun w : State n => f (history n (pad w)))).symm.trans
    (congrArg (fun g : Path → ℝ => ∫ x, g x ∂(Q : Measure Path)) (funext he).symm))

def Invar (Q : Law) := ∀ t, (Q : Measure Path).map (shift t) = (Q : Measure Path)
def NextLaw {r} (Q : Law) (A : Kernel1 r) :=
  ∀ j, r ≤ j → ∀ (x : Path) (b : Letter),
    weight Q (Fin.appendEquiv j 1 (word j x,b)) =
      weight Q (word j x) * A.p (history j x) b

theorem ev_next {r} {A : Kernel1 r} (hp : NextLaw Q A) (n : ℕ) (hn : r ≤ n)
    (f : Path → ℝ) :
    ev Q (n+1) f = ev Q n (fun x => A.row x (fun b => f (extendPast x b))) := by
  change (∑ u : State (n+1), weight Q u * f (history (n+1) (pad u))) = _
  rw [← (Fin.appendEquiv (α := Bool) n 1).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw := hp n hn (pad w)
  rw [word_pad] at hw
  change _ = weight Q w * (∑ b, A.p (history n (pad w)) b *
    f (extendPast (history n (pad w)) b))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  let z := pad (Fin.appendEquiv n 1 (w,b))
  have he : (word n z,word 1 (back n z)) = (w,b) := by
    change (Fin.appendEquiv n 1).symm (word (n+1) z) = _
    rw [show word (n+1) z = _ from word_pad _,Equiv.symm_apply_apply]
  have h1 : history n z = history n (pad w) := by
    have h := Corrections.history_congr le_rfl (agrees_pad n z)
    rw [(Prod.mk.inj he).1] at h
    exact h.symm
  have h2 : (fun _ : Fin 1 => z n) = b := by
    rw [← (Prod.mk.inj he).2]
    funext i; fin_cases i; rfl
  have hz := history_eq z n
  rw [h1,h2] at hz
  rw [hw, ← mul_assoc, hz]


theorem hist_measurable (n : ℕ) (f : Path → ℝ) : Measurable (fun x => f (history n x)) := by
  have he : (fun x => f (history n x)) =
      (fun w => f (history n (pad w))) ∘ word n :=
    funext fun x => congrArg f (Corrections.history_congr le_rfl (agrees_pad n x)).symm
  rw [he]
  exact (measurable_of_countable _).comp (word_meas n)

theorem ev_loc (hi : Invar Q) {r n} (hn : r ≤ n) {f : Path → ℝ} (hf : LocalAt r f) :
    ev Q n f = ev Q r f := by
  have he (x) : f (history n x) = f (history r (shift (n-r) x)) := by
    apply hf
    intro j hj
    simp only [history,if_pos hj,if_pos (show j < n by omega),shift]
    congr 1; omega
  rw [ev_integral,ev_integral]
  simp_rw [he]
  exact pull_integral (g := fun x => f (history r x)) ⟨back_meas _,hi (n-r)⟩ (hist_measurable r f)

theorem hist_shift (n k : ℕ) (x : Path) :
    shift k (history (n+k) x) = history n x := by
  funext i
  simp only [shift,history,show k+i < n+k ↔ i < n by omega,
    show n+k-1-(k+i) = n-1-i by omega]

theorem ev_shift (Q : Law) (n k : ℕ) (f : Path → ℝ) :
    ev Q (n+k) (fun x => f (shift k x)) = ev Q n f := by
  rw [ev_integral,ev_integral]; simp only [hist_shift]

theorem later_zero (P : Law) (B : Set Path) : later P 0 B = (P : Measure Path).real B := by
  simp [later,show back 0 = id by ext x i; simp [back,shift]]


theorem predict_all (C : Chain) : NextLaw C.Q (kernel C) := by
  intro j hj x b
  have hnew (y) :
      weight (C.K y) (Fin.appendEquiv j 1 (word j x,b)) =
        weight (C.K y) (word j x) * (kernel C).p (history j x) b := by
    rw [weight_join]
    have he : C.K (extendPast y (word j x)) = C.K (history j x) :=
      C.memory _ _ fun i hi => by
        have h : i < j := by omega
        simp [extendPast,word,history,h]
    rw [he]; rfl
  obtain ⟨ρ,hρ,hlt,hf⟩ := forget_rate C
  let z : Path := fun _ => false
  have ht {n} (w : State n) :
      Tendsto (fun k : ℕ => later (C.K z) (k*C.mem) (cell w)) atTop (nhds (weight C.Q w)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hρ hlt).eventually
      (gt_mem_nhds hε)] with k hk
    rw [Real.dist_eq,abs_sub_comm]
    exact lt_of_le_of_lt (stationary_center C _ _ (cell_meas w) _ (ρ^k)
      (fun y => hf _ (cell_meas w) k y z)) hk
  refine tendsto_nhds_unique (ht _) (((ht (word j x)).mul_const
    ((kernel C).p (history j x) b)).congr' (Eventually.of_forall fun k => ?_))
  have hh {n} (u : State n) : later (C.K z) (k*C.mem) (cell u) =
      ∑ v : State (k*C.mem), weight (C.K z) v * weight (C.K (extendPast z v)) u := by
    simpa only [Nat.add_zero,later_zero,weight] using forecast C z (k*C.mem) 0 _ (cell_meas u)
  dsimp only
  rw [hh,hh,Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hnew,mul_assoc]


def roll (s : Score) (n : ℕ) (x : Path) := ∑ j ∈ Finset.range n, pastScore s x j

theorem shift_push (x : Path) (b : Letter) :
    shift 1 (extendPast x b) = x := by
  funext i
  simp [shift,extendPast, Nat.add_comm 1]

theorem roll_step (s : Score) (n : ℕ) (x : Path) (b : Letter) :
    roll s (n+1) (extendPast x b) = roll s n x + s x b := by
  have he (i : ℕ) : extendPast x b (1+i) = x i := congrFun (shift_push x b) i
  have hb : (fun _ : Fin 1 => extendPast x b 0) = b := by funext i; fin_cases i; rfl
  rw [roll,Finset.sum_range_succ',roll]
  have ha : pastScore s (extendPast x b) 0 = s x b := by
    simp only [pastScore,Nat.zero_add,hb,he]
  rw [ha]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [pastScore,Nat.add_assoc,he,
    show j+1 = 1+j by omega]

theorem roll_loc {s : Score} {r} (hs : LocalAt r s) (n) : LocalAt (n+r) (roll s n) := by
  intro x y h
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have he : s (fun i => x (j+1+i)) = s (fun i => y (j+1+i)) :=
    hs _ _ (fun i hi => h _ (by omega))
  simp only [pastScore,he,h j (by omega)]

namespace Kernel1
variable {r : ℕ} (A : Kernel1 r)
def sqMean (s : Score) (x : Path) := A.row x fun b => s x b ^ 2
def center (s : Score) := ∀ x, A.row x (s x) = 0
theorem sq_loc {s : Score} (hs : LocalAt r s) : LocalAt r (A.sqMean s) := by
  intro x y h
  change (∑ b, A.p x b * s x b ^ 2) = ∑ b, A.p y b * s y b ^ 2
  rw [A.loc _ _ h,hs _ _ h]

theorem act_loc {g : Path → ℝ} (hg : LocalAt r g) : LocalAt r (A.act g) := by
  intro x y h
  unfold act
  rw [A.loc _ _ h]
  exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (hg _ _ (push_loc h b))

variable {A}
theorem station (hi : Invar Q) (hp : NextLaw Q A) {g : Path → ℝ} (hg : LocalAt r g) :
    ev Q r (A.act g) = ev Q r g := by
  exact (ev_next hp r le_rfl g).symm.trans (ev_loc hi (Nat.le_succ _) hg)

theorem moments (hi : Invar Q) (hp : NextLaw Q A)
    {s : Score} (hs : LocalAt r s) (hz : A.center s) (n : ℕ) :
    ev Q (r+n) (roll s n) = 0 ∧
    ev Q (r+n) (fun x => roll s n x ^ 2) = n * ev Q r (A.sqMean s) := by
  induction n with
  | zero => rw [show roll s 0 = fun _ => 0 by funext x; simp [roll]]; simp only [Nat.cast_zero, zero_mul,
      Mean.const, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, and_self]
  | succ n ih =>
    have hj : r ≤ r+n := by omega
    rw [← Nat.add_assoc,ev_next hp _ hj,ev_next hp _ hj]
    have h1 (x) : A.row x (fun b => roll s (n+1) (extendPast x b)) = roll s n x := by
      simp only [roll_step,Mean.add,Mean.const,hz x,add_zero]
    have h2 (x) : A.row x (fun b => roll s (n+1) (extendPast x b) ^ 2) =
        roll s n x ^ 2 + A.sqMean s x := by
      simp only [roll_step,add_sq,Mean.add,Mean.const,Mean.mul,hz x,mul_zero,add_zero]
      rfl
    simp only [h1,h2,Mean.add,ih.1,ih.2,ev_loc hi hj (A.sq_loc hs),Nat.cast_succ]
    exact ⟨trivial,by ring⟩

end Kernel1


theorem Mean.cauchy {α : Type} (E : Mean α) (f g : α → ℝ) :
    E (fun x => f x * g x) ^ 2 ≤ E (fun x => f x ^ 2) * E (fun x => g x ^ 2) := by
  let a := E fun x => f x ^ 2
  let b := E fun x => f x * g x
  let c := E fun x => g x ^ 2
  have h (t : ℝ) : 0 ≤ t^2*a - 2*t*b + c := by
    have hp := E.ge (f := fun x => t^2 * f x ^ 2 - 2*t*(f x*g x) + g x ^ 2)
      (c := 0) (fun x => by nlinarith [sq_nonneg (t*f x - g x)])
    rw [Mean.add,Mean.sub,Mean.mul,Mean.mul] at hp
    exact hp
  have ha : 0 ≤ a := E.ge fun x => sq_nonneg _
  have hc : 0 ≤ c := E.ge fun x => sq_nonneg _
  change b^2 ≤ a*c
  rcases ha.eq_or_lt with h0|h0
  · have h1 := h ((c+1)/(2*b))
    rw [← h0,mul_zero] at h1
    by_cases hb : b = 0
    · simp [hb,← h0]
    simp only [mul_right_comm (2:ℝ) _ b, mul_div_cancel₀ _ (by exact mul_ne_zero (by norm_num) hb : 2*b ≠ 0)] at h1
    linarith
  · have he := h (b/a)
    field_simp at he
    nlinarith

theorem Mean.abs_cs {α : Type} (E : Mean α) (f : α → ℝ) :
    E (fun x => |f x|) ^ 2 ≤ E (fun x => f x ^ 2) := by
  simpa only [mul_one,one_pow,sq_abs,E.const] using E.cauchy (fun x => |f x|) (fun _ => 1)

def face (b : Letter) : ℝ := if b 0 then 1 else 0
def raw (μ : ℝ) (g : Path → ℝ) : Score :=
  fun x b => face b - μ + g (extendPast x b) - g x

theorem raw_loc {g : Path → ℝ} {r} (hg : LocalAt r g) (μ : ℝ) : LocalAt r (raw μ g) := by
  intro x y h
  funext b
  simp only [raw,hg x y h,hg _ _ (push_loc h b)]

theorem bit_solve {r} {A : Kernel1 r} (hi : Invar Q) (hp : NextLaw Q A) :
    ∃ g, LocalAt r g ∧ A.center (raw (freq Q) g) := by
  let u := fun x => A.row x face
  have hu : LocalAt r u := by
    intro x y h
    change (∑ b, A.p x b * face b) = ∑ b, A.p y b * face b
    rw [A.loc _ _ h]
  obtain ⟨c,g,hg,he⟩ := A.solve u hu
  have he' := (ev Q r).cong (f := u) (g := fun x => c + g x - A.act g x) he
  rw [Mean.sub,Mean.add,Mean.const,Kernel1.station hi hp hg,add_sub_cancel_right] at he'
  have hf : freq Q = c := by
    let f := fun x : Path => bit 0 x
    have h1 : freq Q = ev Q (r+1) f := by
      rw [ev_integral]
      have hh (x) : f (history (r+1) x) = bit r x := by simp [f,bit,history]
      simp only [hh]
      exact (pull_integral (g := bit 0) ⟨back_meas _,hi r⟩ (bit_meas 0)).symm
    rw [h1,ev_next hp _ le_rfl]
    exact he'
  refine ⟨g,hg,fun x => ?_⟩
  change A.row x (fun b => raw (freq Q) g x b) = 0
  simp only [raw,Mean.sub,Mean.add,Mean.const,hf]
  change u x - c + A.act g x - g x = 0
  linarith [he x]

theorem raw_roll (μ : ℝ) (g : Path → ℝ) (r n : ℕ) (x : Path) :
    roll (raw μ g) n (history (r+n) x) =
      count n (shift r x) - n * μ + g (history (r+n) x) - g (history r x) := by
  induction n with
  | zero => simp [roll,count,S]
  | succ n ih =>
    have hc : count (n+1) (shift r x) = count n (shift r x) + bit (r+n) x :=
      Finset.sum_range_succ _ _
    rw [← Nat.add_assoc,← history_eq,roll_step,ih,hc]
    simp only [raw,history_eq,face,bit,Nat.cast_succ]
    ring


def Mean.var {α : Type} (E : Mean α) (f : α → ℝ) := E (fun x => f x ^ 2) - (E f)^2

theorem ev_var (Q : Law) (n : ℕ) (f : Path → ℝ) :
    (ev Q n).var f = variance (fun x => f (history n x)) (Q : Measure Path) := by
  have hm := Corrections.finite_mem Q n (fun x => f (history n x))
    (fun x y h => congrArg f (Corrections.history_congr le_rfl h))
  rw [Mean.var,ev_integral,ev_integral,variance_eq_sub hm]
  rfl

theorem var_diff {α} (E : Mean α) (f g : α → ℝ) (c B : ℝ)
    (hf : E f = 0) (hb : ∀ x, |g x| ≤ B) :
    |E.var (fun x => f x + g x + c) - E (fun x => f x ^ 2)| ≤
      2 * Real.sqrt (E (fun x => f x ^ 2)) * B + B^2 := by
  have h1 : E (fun x => g x ^ 2) ≤ B^2 :=
    E.le fun x => sq_le_sq.mpr ((hb x).trans (le_abs_self _))
  have h2 : (E g)^2 ≤ B^2 := sq_le_sq.mpr ((E.bound hb).trans (le_abs_self _))
  have h3 : 0 ≤ E (fun x => g x ^ 2) := E.ge fun x => sq_nonneg _
  have h4 : 0 ≤ E (fun x => f x ^ 2) := E.ge fun x => sq_nonneg _
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (E.bound hb)
  have h5 : |E (fun x => 2 * (f x * g x))| ≤
      2 * Real.sqrt (E (fun x => f x ^ 2)) * B := by
    rw [Mean.mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt h4]
    exact (E.cauchy f g).trans (mul_le_mul_of_nonneg_left h1 h4)
  have he (x) : (f x + g x + c)^2 =
      f x ^ 2 + 2*(f x*g x) + g x ^ 2 + 2*c*(f x+g x) + c^2 := by ring
  unfold Mean.var
  simp_rw [he]
  simp only [Mean.add,Mean.mul,Mean.const,hf,zero_add] at h5 ⊢
  rw [abs_le] at h5 ⊢
  constructor <;> linarith [sq_nonneg (E g)]

theorem rate_raw {r} {A : Kernel1 r} (hi : Invar Q) (hp : NextLaw Q A)
    {g : Path → ℝ} (hg : LocalAt r g) (hz : A.center (raw (freq Q) g)) :
    Tendsto (rate Q) atTop (nhds (ev Q r (A.sqMean (raw (freq Q) g)))) := by
  let s := raw (freq Q) g
  let v := ev Q r (A.sqMean s)
  obtain ⟨G,hG,hb⟩ := loc_bound hg
  have hm (n : ℕ) := Kernel1.moments hi hp (raw_loc hg _) hz n
  have he (n : ℕ) :
      |variance (count n) (Q : Measure Path) - n * v| ≤
        2 * Real.sqrt (n * v) * (2 * G) + (2*G)^2 := by
    let u := fun x => g (shift n x) - g x
    have h := var_diff (ev Q (r+n)) (roll s n) u (n*freq Q) (2*G) (hm n).1
      (fun x => (abs_sub _ _).trans (by linarith [hb (shift n x),hb x]))
    have ha : (fun x => roll s n (history (r+n) x) + u (history (r+n) x) + n * freq Q) =
        count n ∘ shift r := by
      funext x
      simp only [s,u,raw_roll,hist_shift,Function.comp_apply]
      ring
    rw [ev_var,ha,← variance_map (count_meas n).aemeasurable (show Measurable (shift r) from back_meas r).aemeasurable,
      hi r] at h
    rw [show ev Q (r+n) (fun x => roll s n x ^ 2) = n * v from (hm n).2] at h
    exact h
  have ht : Tendsto (fun n : ℕ => 2*Real.sqrt v*(2*G)/Real.sqrt n + (2*G)^2 / (n:ℝ))
      atTop (nhds 0) := by
    have h := tendsto_natCast_atTop_atTop (R := ℝ)
    simpa only [zero_add,Function.comp_apply] using ((tendsto_const_nhds (x := 2*Real.sqrt v*(2*G))).div_atTop
      (Real.tendsto_sqrt_atTop.comp h)).add ((tendsto_const_nhds (x := (2*G)^2)).div_atTop h)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n hn hn'
  rw [Real.dist_eq]
  change |variance (count n) (Q : Measure Path) / n - v| < ε
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn'
  have hrt := Real.sq_sqrt hn0.le
  refine lt_of_le_of_lt ?_ hn
  rw [div_sub' hn0.ne',abs_div,abs_of_pos hn0,div_le_iff₀ hn0]
  refine (he n).trans ?_
  rw [Real.sqrt_mul hn0.le,add_mul,div_mul_cancel₀ _ hn0.ne']
  apply le_of_eq
  have hpos := Real.sqrt_pos.mpr hn0
  field_simp
  linear_combination G * Real.sqrt v * hrt


theorem solve_center {r} {A : Kernel1 r} (hi : Invar Q) (hp : NextLaw Q A)
    {u : Path → ℝ} (hu : LocalAt r u) :
    ∃ (g : Path → ℝ), LocalAt r g ∧ ∀ x, u x = ev Q r u + g x - A.act g x := by
  obtain ⟨c,g,hg,he⟩ := A.solve u hu
  have h := (ev Q r).cong (f := u) (g := fun x => c + g x - A.act g x) he
  rw [Mean.sub,Mean.add,Mean.const,Kernel1.station hi hp hg,add_sub_cancel_right] at h
  exact ⟨g,hg,fun x => by rw [h,he]⟩

theorem square_pos {r} {A : Kernel1 r} (hi : Invar Q) (hp : NextLaw Q A)
    {g : Path → ℝ} (hg : LocalAt r g) (μ : ℝ) : 0 < ev Q r (A.sqMean (raw μ g)) := by
  let s := raw μ g
  let u := A.sqMean s
  have hu : LocalAt r u := A.sq_loc (raw_loc hg μ)
  have hn (x) : 0 ≤ u x := (A.row x).ge fun b => sq_nonneg _
  obtain ⟨f,hf,he⟩ := solve_center hi hp hu
  by_contra! h
  have hc : ev Q r u = 0 := le_antisymm h ((ev Q r).ge hn)
  obtain ⟨w,_,hw⟩ := Finset.exists_min_image Finset.univ (fun z : State r => f (pad z))
    Finset.univ_nonempty
  have hm (x) : f (pad w) ≤ f x := by
    simpa only [hf _ _ (agrees_pad r x)] using hw (word r x) (Finset.mem_univ _)
  have ha (x) : f (pad w) ≤ A.act f x :=
    (A.row x).ge (f := fun b => f (extendPast x b)) (fun b => hm _)
  have hall (x) : f x = f (pad w) := by
    rw [← hf _ _ (agrees_pad r x)]
    apply Kernel1.reachable w (word r x) (fun z => f (pad z) = f (pad w)) rfl
    intro z hz b
    change f (pad z) = f (pad w) at hz
    change f (pad (word r (extendPast (pad z) b))) = _
    rw [hf _ _ (agrees_pad _ _)]
    have hle (a : Letter) (_ : a ∈ Finset.univ) :
        A.p (pad z) a * f (pad w) ≤ A.p (pad z) a * f (extendPast (pad z) a) :=
      mul_le_mul_of_nonneg_left (hm _) (A.pos _ _).le
    apply mul_left_cancel₀ (A.pos (pad z) b).ne'
    symm
    apply (Finset.sum_eq_sum_iff_of_le hle).mp _ b (Finset.mem_univ _)
    rw [← Finset.sum_mul,A.total,one_mul]
    change f (pad w) = A.act f (pad z)
    linarith [he (pad z),hn (pad z),ha (pad z)]
  have zero (x) (b) : raw μ g x b = 0 := by
    have hh : ∑ a, A.p x a * s x a ^ 2 = 0 := show u x = 0 from
      by linarith [he x,hn x,hall x,ha x]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => mul_nonneg (A.pos x a).le (sq_nonneg _))).mp hh b (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (A.pos x b).ne')
  have loop (b : Bool) : extendPast (fun _ => b) (fun _ : Fin 1 => b) = (fun _ => b) := by
    funext i; simp [extendPast]
  have hm0 := zero (fun _ => false) (fun _ => false)
  have hm1 := zero (fun _ => true) (fun _ => true)
  simp only [raw,face,loop,Bool.false_eq_true,if_false,if_true] at hm0 hm1
  linarith


structure Standard (C : Chain) where
  U : Corrections C
  loc : LocalAt C.mem U.s
  centered : (kernel C).center U.s
  unit : ev C.Q C.mem (qval C U.s) = 1
  F : ℝ
  hF : 0 ≤ F
  H : Path → ℝ
  hloc : LocalAt C.mem H
  bounds : ∀ x, 0 ≤ H x ∧ H x ≤ F
  poisson : ∀ x, qval C U.s x = 1 + H x - (kernel C).act H x

theorem standardize (C : Chain) : Nonempty (Standard C) := by
  let A := kernel C
  have hi : Invar C.Q := C.inv
  have hp := predict_all C
  obtain ⟨g,hg,hz⟩ := bit_solve hi hp
  obtain ⟨G,_,hb⟩ := loc_bound hg
  let a := raw (freq C.Q) g
  let s : Score := fun x b => (Real.sqrt C.v)⁻¹ * a x b
  have hr := Real.sqrt_pos.mpr C.vpos
  have hl := raw_loc hg (freq C.Q)
  have hs : LocalAt C.mem s := by
    intro x y h
    funext b
    simp only [s,a,hl _ _ h]
  have hn : A.center s := by
    intro x
    change A.row x (fun b => (Real.sqrt C.v)⁻¹ * a x b) = 0
    rw [Mean.mul, show A.row x (a x) = 0 from hz x,mul_zero]
  have hv : ev C.Q C.mem (A.sqMean a) = C.v :=
    tendsto_nhds_unique (rate_raw hi hp hg hz) C.asymptotic
  have hq : ev C.Q C.mem (A.sqMean s) = 1 := by
    have he : A.sqMean s = fun x => C.v⁻¹ * A.sqMean a x := by
      funext x
      simp only [Kernel1.sqMean,s,mul_pow,inv_pow,Real.sq_sqrt C.vpos.le,Mean.mul]
    rw [he,Mean.mul,hv,inv_mul_cancel₀ C.vpos.ne']
  obtain ⟨f,hf,he⟩ := solve_center hi hp (A.sq_loc hs)
  obtain ⟨B,hB,hfB⟩ := loc_bound hf
  let U : Corrections C := ⟨g,G,hb,s,fun x b => by
    unfold s
    rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
    rfl⟩
  refine ⟨⟨U,hs,hn,hq,2*B,by positivity,fun x => B + f x,
    fun x y h => congrArg (B + ·) (hf x y h), fun x => ?_,fun x => ?_⟩⟩
  · constructor <;> linarith [abs_le.mp (hfB x)]
  · change A.sqMean s x = 1 + (B + f x) - A.row x (fun b => B + f (extendPast x b))
    rw [he,hq,Mean.add,Mean.const]
    change 1 + f x - A.act f x = 1 + (B + f x) - (B + A.act f x)
    ring


/- Finite mixtures and the law of the path from a specified initial history. -/
structure ProbVec (ι : Type) [Fintype ι] where
  p : ι → ℝ
  nn : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

namespace ProbVec
variable {ι : Type} [Fintype ι] (p : ProbVec ι)
def avg : Mean ι := Mean.dist p.p p.nn p.total id
def mix (L : ι → Law) : Law :=
  ⟨Measure.sum (fun i => ENNReal.ofReal (p.p i) • (L i : Measure Path)), by
    constructor
    rw [Measure.sum_apply_of_countable,tsum_fintype]
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.nn i),p.total,ENNReal.ofReal_one]⟩

theorem mix_real (L : ι → Law) (B : Set Path) :
    (p.mix L : Measure Path).real B = p.avg (fun i => (L i : Measure Path).real B) := by
  change (Measure.sum _ B).toReal = ∑ i, p.p i * (L i : Measure Path).real B
  rw [Measure.sum_apply_of_countable,tsum_fintype,ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.smul_apply,smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (p.nn i)]
    rfl
  · intro i _
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
end ProbVec

theorem same_law {P Q : Law} (h : ∀ n (w : State n), weight P w = weight Q w) : P = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : ℕ => Bool))
    (fun _ => Set.univ) generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨0,Set.mem_univ x⟩)
    (fun _ => univ_mem_measurableCylinders _) (fun _ => measure_ne_top _ _)
  intro B hB
  obtain ⟨n,f,_,he⟩ := cylinder_depends 0 hB
  have hh : (P : Measure Path).real B = (Q : Measure Path).real B := by
    rw [← later_zero,← later_zero Q,he,he]
    simp only [h n]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hh

def prepend (b : Letter) (x : Path) := extendPast x b
theorem pre_meas (b) : Measurable (prepend b) := by
  refine measurable_pi_lambda _ fun i => ?_
  cases i with
  | zero => exact measurable_const
  | succ i =>
    simp only [prepend,extendPast, Nat.succ_lt_succ_iff,Nat.not_lt_zero,
      Nat.add_sub_cancel]
    exact measurable_pi_apply _
def put (b : Letter) (Q : Law) : Law := Q.map (pre_meas b).aemeasurable

theorem put_apply (b) (Q : Law) (B : Set Path) (hb : MeasurableSet B) :
    (put b Q : Measure Path).real B = (Q : Measure Path).real (prepend b ⁻¹' B) := by
  unfold put
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map, Measure.map_apply (pre_meas b) hb]
  rfl


def headL {n} (w : State (n+1)) : Letter := fun _ => w 0
def tailL {n} (w : State (n+1)) : State n := fun i => w i.succ

theorem prepend_cell {n} (w : State (n+1)) (b : Letter) :
    prepend b ⁻¹' cell w = if b = headL w then cell (tailL w) else ∅ := by
  ext x
  have h1 : word (n+1) (prepend b x) = w ↔ b = headL w ∧ word n x = tailL w := by
    constructor
    · intro h
      rw [← h]
      constructor
      · funext i; fin_cases i; rfl
      · funext i
        simp [word,tailL,prepend,extendPast]
    · rintro ⟨rfl,h⟩
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      simpa [word,prepend,extendPast,tailL] using congrFun h j
  change word (n+1) (prepend b x) = w ↔ _
  rw [h1]
  by_cases h : b = headL w <;> simp [cell,h]

namespace Kernel1
variable {r : ℕ} (A : Kernel1 r)
def vec (x : Path) : ProbVec Letter := ⟨A.p x,fun b => (A.pos x b).le,A.total x⟩
def emit (f : Path → Law) (x : Path) : Law :=
  (A.vec x).mix (fun b => put b (f (extendPast x b)))
theorem emit_w (f : Path → Law) (x : Path) {n} (w : State (n+1)) :
    weight (A.emit f x) w = A.p x (headL w) * weight (f (extendPast x (headL w))) (tailL w) := by
  classical
  rw [weight,emit,ProbVec.mix_real]
  change (∑ b, A.p x b * (put b (f (extendPast x b)) : Measure Path).real (cell w)) = _
  simp_rw [put_apply _ _ _ (cell_meas w),prepend_cell]
  rw [Finset.sum_eq_single (headL w)]
  · simp [weight]
  · intro b _ hb; simp [hb]
  · simp
def grow : ℕ → Path → Law
  | 0 => fun _ => ⟨Measure.dirac (fun _ => false),inferInstance⟩
  | n+1 => A.emit (grow n)
theorem grow_same (x) {n} (w : State n) (k : ℕ) (hk : n ≤ k) :
    weight (A.grow k x) w = weight (A.grow n x) w := by
  induction n generalizing x k with
  | zero =>
    have he : cell w = Set.univ := Set.eq_univ_of_forall fun x =>
      (show word 0 x = w from Subsingleton.elim _ _)
    simp [weight,he]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [grow,grow,emit_w,emit_w,ih _ _ k (by omega)]
theorem grow_lim (x : Path) :
    ∃ P : Law, ∀ n (w : State n), weight P w = weight (A.grow n x) w := by
  obtain ⟨P,u,hu,ht⟩ := CompactSpace.tendsto_subseq (fun n => A.grow n x)
  refine ⟨P,fun n w => ?_⟩
  have h := clopen_limit ht (clopen_cylinder (cell_cylinder w))
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [hu.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
  exact (A.grow_same x w _ hk).symm
def paths (x) := (A.grow_lim x).choose
theorem paths_eq (x) : A.paths x = A.emit A.paths x := by
  apply same_law
  intro n w
  cases n with
  | zero =>
    have he : cell w = Set.univ := Set.eq_univ_of_forall fun x =>
      (show word 0 x = w from Subsingleton.elim _ _)
    simp [weight,he]
  | succ n =>
    change weight (A.grow_lim x).choose w = _
    rw [(A.grow_lim x).choose_spec _ _,grow,emit_w,emit_w]
    exact congrArg (_ * ·) ((A.grow_lim _).choose_spec _ _).symm


theorem paths_w (x : Path) {n} (w : State (n+1)) :
    weight (A.paths x) w = A.p x (headL w) * weight (A.paths (extendPast x (headL w))) (tailL w) :=
  (congrArg (fun P => weight P w) (A.paths_eq x)).trans (A.emit_w _ _ _)

theorem paths_one (x : Path) (b : Letter) : weight (A.paths x) b = A.p x b := by
  have he : cell (tailL b) = Set.univ := Set.eq_univ_of_forall fun x =>
    (show word 0 x = tailL b from Subsingleton.elim _ _)
  have hb : headL b = b := by funext i; fin_cases i; rfl
  rw [A.paths_w, weight, he, probReal_univ,mul_one,hb]

theorem paths_mem : LocalAt r A.paths := by
  intro x y h
  apply same_law
  intro n w
  induction n generalizing x y with
  | zero =>
    have he : cell w = Set.univ := Set.eq_univ_of_forall fun x =>
      (show word 0 x = w from Subsingleton.elim _ _)
    simp [weight,he]
  | succ n ih =>
    rw [A.paths_w,A.paths_w y,A.loc _ _ h,ih _ _ (push_loc h _) _]

theorem paths_pos (x) (n) (w : State n) : 0 < weight (A.paths x) w := by
  induction n generalizing x with
  | zero =>
    have he : cell w = Set.univ := Set.eq_univ_of_forall fun x =>
      (show word 0 x = w from Subsingleton.elim _ _)
    simp [weight,he]
  | succ n ih =>
    rw [A.paths_w]
    exact mul_pos (A.pos _ _) (ih _ _)

theorem extend_head (x) {n} (w : State (n+1)) :
    extendPast (extendPast x (headL w)) (tailL w) = extendPast x w := by
  funext i
  by_cases h : i < n
  · simp only [extendPast,dif_pos h,dif_pos (show i < n+1 by omega),tailL]
    congr 1
    apply Fin.ext; simp; omega
  · by_cases e : i = n
    · subst i; simp [extendPast,headL]
    · simp [extendPast,h,show ¬i < n+1 by omega, show ¬i-n < 1 by omega,
        show i-n-1 = i-(n+1) by omega]

theorem paths_mark (x) (n) (w : State n) (B : Set Path) (hb : MeasurableSet B) :
    (A.paths x : Measure Path).real (cell w ∩ back n ⁻¹' B) =
      weight (A.paths x) w * (A.paths (extendPast x w) : Measure Path).real B := by
  classical
  induction n generalizing x with
  | zero =>
    have he : cell w = Set.univ := Set.eq_univ_of_forall fun x =>
      (show word 0 x = w from Subsingleton.elim _ _)
    have hx : extendPast x w = x := by funext j; simp [extendPast]
    simp [weight,he,hx,show back 0 = id by ext x i; simp [back,shift]]
  | succ n ih =>
    have he (b : Letter) : prepend b ⁻¹' (back (n+1) ⁻¹' B) = back n ⁻¹' B := by
      have heq : back (n+1) ∘ prepend b = back n := by
        funext y i
        simp [back,shift,prepend,extendPast,show n+1+i = (n+i)+1 by omega]
      rw [← Set.preimage_comp,heq]
    rw [A.paths_w,A.paths_eq x,emit,ProbVec.mix_real]
    change (∑ b, A.p x b * (put b (A.paths (extendPast x b)) : Measure Path).real
      (cell w ∩ back (n+1) ⁻¹' B)) = _
    simp_rw [put_apply _ _ _ ((cell_meas w).inter (back_meas _ hb)),
      Set.preimage_inter,prepend_cell,he]
    rw [Finset.sum_eq_single (headL w)]
    · rw [if_pos rfl,ih,extend_head,mul_assoc]
    · intro b _ hn; simp [hn]
    · simp


def equilibrate : (State r → ℝ) ≃ₗ[ℝ] (State r → ℝ) :=
  let hi : Function.Injective A.system := by
    intro f g h
    apply sub_eq_zero.mp
    apply A.unique_zero
    rw [map_sub,h,sub_self]
  LinearEquiv.ofBijective A.system ⟨hi,LinearMap.surjective_of_injective hi⟩

def invariant : (State r → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (basePt r)).comp A.equilibrate.symm.toLinearMap

theorem inv_system (g) : A.invariant (A.system g) = g (basePt r) :=
  congrFun (A.equilibrate.symm_apply_apply g) (basePt r)

theorem inv_nn {u : State r → ℝ} (hu : ∀ x, 0 ≤ u x) : 0 ≤ A.invariant u := by
  obtain ⟨g,rfl⟩ := A.equilibrate.surjective u
  rw [show A.equilibrate g = A.system g from rfl,inv_system]
  obtain ⟨y,_,hy⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
  have L := Finset.sum_le_sum (s := Finset.univ) (fun b _ =>
    mul_le_mul_of_nonneg_left (hy (nxt y b) (Finset.mem_univ _)) (A.pos (pad y) b).le)
  rw [← Finset.sum_mul,A.total,one_mul] at L
  have he : 0 ≤ g y + g (basePt r) - (∑ b, A.p (pad y) b * g (nxt y b)) := hu y
  linarith

theorem inv_const (c : ℝ) : A.invariant (fun _ => c) = c := by
  have he : A.system (fun _ => c) = fun _ => c := by
    funext x
    change c + c - (∑ b, A.p (pad x) b * c) = c
    rw [← Finset.sum_mul,A.total,one_mul,add_sub_cancel_right]
  exact (congrArg A.invariant he.symm).trans (A.inv_system _)


def spike (u : State r) (v : State r) : ℝ := if u = v then 1 else 0
theorem sum_spike (f : State r → ℝ) :
    ∑ w, A.invariant (spike w) * f w = A.invariant f := by
  have he : (∑ w, f w • spike w) = f := by
    funext x
    simp [Finset.sum_apply,Pi.smul_apply,spike]
  have h := congrArg A.invariant he
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  simpa only [mul_comm] using h

def stationaryVec : ProbVec (State r) where
  p w := A.invariant (spike w)
  nn w := A.inv_nn fun v => by unfold spike; split <;> norm_num
  total := by simpa only [mul_one,A.inv_const] using A.sum_spike (fun _ => 1)

theorem stationaryVec_apply (f : State r → ℝ) :
    A.stationaryVec.avg (fun w => A.row (pad w) (fun b => f (nxt w b))) =
      A.stationaryVec.avg f := by
  let pf := fun w => A.row (pad w) (fun b => f (nxt w b))
  have hpf : A.system f = f + (fun _ => f (basePt r)) - pf := rfl
  have he := A.inv_system f
  rw [hpf,map_sub,map_add,A.inv_const] at he
  exact (A.sum_spike pf).trans ((show A.invariant pf = A.invariant f by linarith).trans
    (A.sum_spike f).symm)

def stationaryQ : Law := A.stationaryVec.mix fun w => A.paths (pad w)

theorem paths_first (x) (B : Set Path) (hb : MeasurableSet B) :
    (A.paths x : Measure Path).real (shift 1 ⁻¹' B) =
      A.row x (fun b => (A.paths (extendPast x b) : Measure Path).real B) := by
  rw [A.paths_eq x,emit,ProbVec.mix_real]
  refine (A.vec x).avg.cong fun b => ?_
  have he : prepend b ⁻¹' (shift 1 ⁻¹' B) = B := by
    ext y
    change shift 1 (extendPast y b) ∈ B ↔ _
    rw [shift_push]

  rw [put_apply b _ _ ((show Measurable (shift 1) from back_meas _) hb),he]

theorem stationaryQ_inv : Invar A.stationaryQ := by
  have h1 (B : Set Path) (hb : MeasurableSet B) :
      (A.stationaryQ : Measure Path).real (shift 1 ⁻¹' B) = (A.stationaryQ : Measure Path).real B := by
    rw [stationaryQ,ProbVec.mix_real,ProbVec.mix_real,← A.stationaryVec_apply
      (fun w => (A.paths (pad w) : Measure Path).real B)]
    refine Mean.cong _ fun w => ?_
    rw [A.paths_first _ _ hb]
    refine Mean.cong _ fun b => ?_
    rw [show A.paths (pad (nxt w b)) = A.paths (extendPast (pad w) b) from
      A.paths_mem _ _ (agrees_pad r _)]
  have ht (n : ℕ) (B : Set Path) (hb : MeasurableSet B) :
      (A.stationaryQ : Measure Path).real (shift n ⁻¹' B) = (A.stationaryQ : Measure Path).real B := by
    induction n with
    | zero => simp [show shift 0 = id by ext x i; simp [shift]]
    | succ n ih =>
      have he : shift (n+1) = shift n ∘ shift 1 := by
        funext x i
        simp [shift,show n+1+i = 1+(n+i) by omega]
      rw [he,Set.preimage_comp,h1 _ ((show Measurable (shift n) from back_meas _) hb),ih]
  intro t
  ext B hB
  rw [Measure.map_apply (show Measurable (shift t) from back_meas t) hB]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (ht t B hB)


theorem stationaryQ_next : NextLaw A.stationaryQ A := by
  intro j hj x b
  have he : cell (Fin.appendEquiv j 1 (word j x,b)) =
      cell (word j x) ∩ back j ⁻¹' cell b := by
    ext z
    change word (j+1) z = Fin.appendEquiv j 1 (word j x,b) ↔
      word j z = word j x ∧ word 1 (back j z) = b
    rw [← (Fin.appendEquiv j 1).symm_apply_eq, Fin.appendEquiv_symm_apply, Prod.mk.injEq]
    rfl
  rw [weight,weight,stationaryQ,he,ProbVec.mix_real,ProbVec.mix_real,← Mean.mul']
  apply Mean.cong
  intro w
  have hh : A.paths (extendPast (pad w) (word j x)) = A.paths (history j x) :=
    A.paths_mem _ _ fun i hi => by
      have h : i < j := by omega
      simp [extendPast,word,history,h]
  rw [A.paths_mark _ _ _ _ (cell_meas b),hh,← A.paths_one]
  rfl

theorem paths_mix (x : Path) (m g : ℕ) (U : Set (History m)) (B : Set Path)
    (hb : MeasurableSet B) (z c : ℝ) (he : ∀ y, |later (A.paths y) g B - z| ≤ c) :
    |(A.paths x : Measure Path).real (front m ⁻¹' U ∩ back (m+(g+1)) ⁻¹' B) -
      (A.paths x : Measure Path).real (front m ⁻¹' U) * z| ≤
      c * (A.paths x : Measure Path).real (front m ⁻¹' U) := by
  classical
  let V := U.toFinite.toFinset
  let E := fun w : History m => cell w ∩ back (m+1) ⁻¹' (back g ⁻¹' B)
  have h1 : front m ⁻¹' U = ⋃ w ∈ V, cell w := by
    ext y
    simp [cell,V,show front m = word (m+1) from rfl]
  have h2 : front m ⁻¹' U ∩ back (m+(g+1)) ⁻¹' B = ⋃ w ∈ V, E w := by
    have hh : back (m+(g+1)) = back g ∘ back (m+1) := by
      funext y i
      simp only [back,shift,Function.comp_apply]
      congr 1; omega
    rw [h1,hh,Set.preimage_comp,Set.iUnion_inter]
    simp only [Set.iUnion_inter,E]
  have hd : Pairwise (Function.onFun Disjoint (@cell (m+1))) := by
    intro u v huv
    exact Set.disjoint_left.mpr fun y (hu : word (m+1) y = u) (hv : word (m+1) y = v) =>
      huv (hu.symm.trans hv)
  have hd' : Pairwise (Function.onFun Disjoint E) :=
    fun _ _ h => (hd h).mono Set.inter_subset_left Set.inter_subset_left
  rw [h2,h1,measureReal_biUnion_finset (s := V) (f := E) (hd'.set_pairwise _) (fun w _ =>
    (cell_meas w).inter (back_meas _ (back_meas _ hb))),
    measureReal_biUnion_finset (s := V) (f := cell) (hd.set_pairwise _) (fun w _ => cell_meas w),
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  unfold E
  rw [A.paths_mark _ _ _ _ (back_meas g hb)]
  change |weight (A.paths x) w * later (A.paths (extendPast x w)) g B -
    weight (A.paths x) w * z| ≤ c * weight (A.paths x) w
  rw [← mul_sub,abs_mul,abs_of_pos (A.paths_pos _ _ _),mul_comm c]
  exact mul_le_mul_of_nonneg_left (he _) (A.paths_pos _ _ _).le

theorem stationaryQ_mix (m g : ℕ) (U : Set (History m)) (B : Set Path)
    (hb : MeasurableSet B) (z c : ℝ) (he : ∀ y, |later (A.paths y) g B - z| ≤ c) :
    |(A.stationaryQ : Measure Path).real (front m ⁻¹' U ∩ back (m+(g+1)) ⁻¹' B) -
      (A.stationaryQ : Measure Path).real (front m ⁻¹' U) * z| ≤
      c * (A.stationaryQ : Measure Path).real (front m ⁻¹' U) := by
  rw [stationaryQ,ProbVec.mix_real,ProbVec.mix_real,← Mean.mul', ← Mean.sub,← Mean.mul]
  exact (Mean.abs_le_avg _ _).trans (Mean.mono _ fun i => A.paths_mix _ m g U B hb z c he)

theorem realize : ∃ C : Chain, C.mem = r ∧ ∀ x (b : Letter), weight (C.K x) b = A.p x b := by
  have hp := A.stationaryQ_next
  have hi := A.stationaryQ_inv
  obtain ⟨g,hg,hz⟩ := bit_solve hi hp
  exact ⟨⟨A.stationaryQ,A.paths,r,hi,A.paths_mem,A.paths_pos,A.paths_mark,A.stationaryQ_mix,
    _,square_pos hi hp hg _, rate_raw hi hp hg hz⟩,rfl,A.paths_one⟩

end Kernel1


theorem sign_bound (u : ℝ) : |signo u| ≤ 1 := by
  unfold signo; split; · norm_num
  split <;> norm_num

theorem score_bound {r} {s : Score} (hs : LocalAt r s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x b, |s x b| ≤ B := by
  let f := fun x => ∑ b, |s x b|
  have hl : LocalAt r f := fun x y h => by unfold f; rw [hs _ _ h]
  obtain ⟨B,hB,hf⟩ := loc_bound hl
  refine ⟨B,hB, fun x b => le_trans ?_ ((le_abs_self _).trans (hf x))⟩
  exact Finset.single_le_sum (s := Finset.univ) (f := fun i => |s x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ b)

theorem LocalAt.up {α} {m n} {f : Path → α} (hf : LocalAt m f)
    (h : m ≤ n) : LocalAt n f := fun x y he => hf x y (fun j hj => he j (by omega))

namespace Standard
variable (V : Standard C)
def q (V : Standard C) := qval C V.U.s
def w (V : Standard C) (L : ℕ) (x : Path) :=
  V.q x * direction V.U.s L x / Real.sqrt L
theorem q_loc : LocalAt C.mem V.q := (kernel C).sq_loc V.loc
theorem qnn (x : Path) : 0 ≤ V.q x := ((kernel C).row x).ge
  (f := fun b => V.U.s x b ^ 2) (fun _ => sq_nonneg _)
theorem dir_loc (L : ℕ) : LocalAt (L+C.mem) (direction V.U.s L) :=
  fun _ _ h => congrArg signo (roll_loc V.loc L _ _ h)
theorem w_loc (L : ℕ) : LocalAt (L+C.mem) (V.w L) := by
  intro x y h
  unfold w
  rw [(V.q_loc.up (show C.mem ≤ L+C.mem by omega)) _ _ h,V.dir_loc _ _ _ h]
theorem in_loc (d : ℝ) (L : ℕ) : LocalAt (L+C.mem) (innovation V.U d L) := by
  intro x y h
  funext b
  change V.U.s x b + (2*d)*V.w L x = V.U.s y b + (2*d)*V.w L y
  rw [(V.loc.up (show C.mem ≤ L+C.mem by omega)) _ _ h,V.w_loc _ _ _ h]

theorem small (d : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ x b, |change V.U.s d L x b| ≤ ε := by
  obtain ⟨B,hB,hb⟩ := score_bound V.loc
  have h := ((tendsto_const_nhds (x := 2*d)).div_atTop
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).abs.mul_const B
  rw [abs_zero,zero_mul] at h
  filter_upwards [h.eventually (ge_mem_nhds he)] with L hL
  intro x b
  rw [change,abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (sign_bound _)).trans
    ((mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _)).trans hL)

def Tilt (V : Standard C) (d : ℝ) (L : ℕ) (D : Chain) :=
  D.mem = L + C.mem ∧ ∀ x (b : Letter), weight (D.K x) b =
    weight (C.K x) b * (1 - change V.U.s d L x b)

theorem trials (d : ℝ) : ∀ᶠ L : ℕ in atTop, ∃ D, V.Tilt d L D := by
  filter_upwards [V.small d (1/2) (by norm_num)] with L hL
  let p : Score := fun x b => weight (C.K x) b * (1 - change V.U.s d L x b)
  have hp (x b) : 0 < p x b :=
    mul_pos (C.pos _ _ _) (by linarith [abs_le.mp (hL x b)])
  have ht (x) : ∑ b, p x b = 1 := by
    have h (b) : p x b = weight (C.K x) b - (direction V.U.s L x * (2*d / Real.sqrt L)) *
        (weight (C.K x) b * V.U.s x b) := by unfold p change; ring
    have hz : ∑ b, weight (C.K x) b * V.U.s x b = 0 := V.centered x
    simp_rw [h,Finset.sum_sub_distrib,← Finset.mul_sum,hz,mul_zero,sub_zero,weights_total]
  have hl : LocalAt (L+C.mem) p := by
    intro x y h
    have ha : agrees C.mem x y := fun i hi => h i (by omega)
    funext b
    simp only [p,change,C.memory _ _ ha,V.loc _ _ ha,V.dir_loc _ _ _ h]
  exact (Kernel1.mk p hp ht hl).realize


variable {V : Standard C} {L : ℕ}
namespace Tilt

theorem predicts (h : V.Tilt d L D) (n) : Predicts D (L+C.mem+n) :=
  predict_all D _ (by rw [h.1]; omega)

theorem center (h : V.Tilt d L D) : (kernel D).center (innovation V.U d L) :=
  innovation_center V.U d L D V.centered h.2

theorem row_diff (h : V.Tilt d L D) {ε : ℝ} (_he : 0 ≤ ε)
    (hs : ∀ x b, |change V.U.s d L x b| ≤ ε)
    (x : Path) (f : Letter → ℝ) (hf : ∀ b, 0 ≤ f b) :
    |(kernel D).row x f - (kernel C).row x f| ≤ ε * (kernel C).row x f := by
  change |(∑ b, weight (D.K x) b * f b) - (∑ b, weight (C.K x) b * f b)| ≤
    ε * (∑ b, weight (C.K x) b * f b)
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have heq : weight (D.K x) b * f b - weight (C.K x) b * f b =
      -(change V.U.s d L x b * (weight (C.K x) b * f b)) := by rw [h.2]; ring
  have hn := mul_nonneg (C.pos x 1 b).le (hf b)
  rw [heq,abs_neg,abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right (hs _ _) hn

theorem potential (h : V.Tilt d L D) {ε : ℝ} (he : 0 ≤ ε)
    (hs : ∀ x b, |change V.U.s d L x b| ≤ ε) (x) :
    |V.q x - 1 - V.H x + (kernel D).act V.H x| ≤ ε * V.F := by
  have h1 : |(kernel D).act V.H x - (kernel C).act V.H x| ≤ ε * (kernel C).act V.H x :=
    h.row_diff he hs x (fun b => V.H (extendPast x b)) (fun _ => (V.bounds _).1)
  have h2 : (kernel C).act V.H x ≤ V.F := ((kernel C).row x).le
    (f := fun b => V.H (extendPast x b)) fun _ => (V.bounds _).2
  rw [q,V.poisson,show 1 + V.H x - (kernel C).act V.H x - 1 - V.H x +
    (kernel D).act V.H x = (kernel D).act V.H x - (kernel C).act V.H x by ring]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 he)

theorem second_local (h : V.Tilt d L D) {ε : ℝ} (he : 0 ≤ ε)
    (hs : ∀ x b, |change V.U.s d L x b| ≤ ε) (x) :
    (kernel D).sqMean (innovation V.U d L) x ≤ (1+ε) * V.q x := by
  let m := innovation V.U d L
  let a := (2*d) * V.w L x
  let R := (kernel D).row x
  have he' (b) : V.U.s x b ^ 2 = m x b ^ 2 - (2*a)*m x b + a^2 := by
    change _ = (V.U.s x b + a)^2 - (2*a)*(V.U.s x b+a) + a^2
    ring
  have hb : |R (fun b => V.U.s x b ^ 2) - V.q x| ≤ ε * V.q x :=
    h.row_diff he hs x (fun b => V.U.s x b ^ 2) (fun _ => sq_nonneg _)
  simp_rw [he'] at hb
  rw [Mean.add,Mean.sub,Mean.mul,Mean.const,show R (m x) = 0 from h.center x] at hb
  change R (fun b => m x b ^ 2) ≤ _
  linarith [(abs_le.mp hb).2,sq_nonneg a]

theorem second (h : V.Tilt d L D) {ε : ℝ} (he : 0 ≤ ε)
    (hs : ∀ x b, |change V.U.s d L x b| ≤ ε)
    (ht : (1+ε)*(1+ε*V.F) ≤ 1+d/8) (n : ℕ) :
    variance (V.U.incr d L n) (D.Q : Measure Path) ≤ 1+d/8 := by
  let j := L+C.mem+n
  let m := innovation V.U d L
  have hj : D.mem ≤ j := by unfold j; rw [h.1]; omega
  have hf : V.U.incr d L n = fun x => roll m 1 (history (j+1) x) := by
    funext x
    rw [← history_eq,roll_step]
    simp only [roll, Finset.range_zero,Finset.sum_empty,zero_add]
    rfl
  have hi : Invar D.Q := D.inv
  have hH : LocalAt D.mem V.H := V.hloc.up (by rw [h.1]; omega)
  have ha : ev D.Q j ((kernel D).act V.H) = ev D.Q j V.H := by
    rw [ev_loc hi hj ((kernel D).act_loc hH),ev_loc hi hj hH]
    exact Kernel1.station hi (predict_all D) hH
  have hq := (ev D.Q j).bound (f := fun x => V.q x - 1 - V.H x + (kernel D).act V.H x)
    (h.potential he hs)
  rw [Mean.add,Mean.sub,Mean.sub,Mean.const,ha,sub_add_cancel] at hq
  rw [hf,← ev_var,Mean.var]
  apply le_trans (sub_le_self _ (sq_nonneg _))
  rw [ev_next (predict_all D) _ hj]
  have heq (x b) : roll m 1 (extendPast x b) = m x b := by
    rw [roll_step]; simp [roll]
  simp only [heq]
  refine ((ev D.Q j).mono (h.second_local he hs)).trans ?_
  rw [Mean.mul]
  exact (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hq).2] :
    ev D.Q j V.q ≤ 1+ε*V.F) (by positivity : 0 ≤ 1+ε)).trans ht

end Tilt

theorem second_eventually (V : Standard C) (hd : 0 < d) :
    ∀ᶠ L : ℕ in atTop, ∀ D, V.Tilt d L D → ∀ n,
      variance (V.U.incr d L n) (D.Q : Measure Path) ≤ 1+d/8 := by
  have hc : Continuous (fun ε : ℝ => (1+ε)*(1+ε*V.F)) := by fun_prop
  obtain ⟨ε,hε,hm⟩ := ((show ∀ᶠ ε in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < ε from self_mem_nhdsWithin).and
    ((hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (ge_mem_nhds (show (1+(0:ℝ))*(1+0*V.F) < 1+d/8 by linarith)))).exists
  filter_upwards [V.small d ε hε] with L hL
  exact fun D h => h.second (le_of_lt hε) hL hm
end Standard


/- Local functionals read backwards at the end of a stationary window. -/
def acc (f : Path → ℝ) (n : ℕ) (x : Path) := ∑ i ∈ Finset.range n, f (shift (i+1) x)
theorem shift_shift (j k) (x : Path) : shift k (shift j x) = shift (j+k) x := by
  funext i; simp [shift,Nat.add_assoc]

theorem acc_step (f : Path → ℝ) (n) (x) (b : Letter) :
    acc f (n+1) (extendPast x b) = acc f n x + f x := by
  have he (j) : shift (j+1) (extendPast x b) = shift j x := by
    rw [Nat.add_comm,← shift_shift,shift_push]
  rw [acc,Finset.sum_range_succ',acc]
  simp only [he,show shift 0 = id by ext z i; simp [shift],id_eq]

theorem acc_loc {f : Path → ℝ} {r} (hf : LocalAt r f) (n) :
    LocalAt (r+n) (acc f n) := by
  intro x y h
  refine Finset.sum_congr rfl fun i hi => hf _ _ ?_
  have hi' := Finset.mem_range.mp hi
  intro j hj
  exact h (i+1+j) (by omega)

theorem past_shift (s : Score) (n j) (x : Path) :
    pastScore s (shift n x) j = pastScore s x (n+j) := by
  simp only [pastScore,shift,Nat.add_assoc]

theorem roll_split (s : Score) (n k) (x) :
    roll s (n+k) x = roll s n x + roll s k (shift n x) := by
  simp only [roll,Finset.sum_range_add,past_shift]

theorem acc_split (f : Path → ℝ) (n k) (x) :
    acc f (n+k) x = acc f n x + acc f k (shift n x) := by
  simp only [acc,Finset.sum_range_add,shift_shift,Nat.add_assoc]

theorem acc_nn {f : Path → ℝ} (hf : ∀ x, 0 ≤ f x) (n x) : 0 ≤ acc f n x :=
  Finset.sum_nonneg fun _ _ => hf _

namespace Standard
variable (V : Standard C) (d : ℝ) (L : ℕ)

theorem w_abs (x) : |V.w L x| ≤ V.q x / Real.sqrt L := by
  rw [w,abs_div,abs_mul,abs_of_nonneg (V.qnn x),abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (V.qnn x) (sign_bound _))
    (Real.sqrt_nonneg _)

theorem acc_abs (n x) : |acc (V.w L) n x| ≤ acc V.q n x / Real.sqrt L := by
  unfold acc
  rw [Finset.sum_div]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => V.w_abs _ _)

theorem W_eq (n : ℕ) :
    V.U.W L n = fun x => acc (V.w L) n (history (L+C.mem+n) x) := by
  induction n with
  | zero => funext x; simp [Corrections.W,acc]
  | succ n ih =>
    have he : V.U.W L (n+1) = V.U.W L n + V.U.drift L n := Finset.sum_range_succ _ _
    rw [he,ih]
    funext x
    rw [← Nat.add_assoc,← history_eq,acc_step]
    rfl

theorem M_eq (n : ℕ) :
    V.U.M d L n = fun x => roll (innovation V.U d L) n (history (L+C.mem+n) x) := by
  induction n with
  | zero => funext x; simp [Corrections.M,roll]
  | succ n ih =>
    have he : V.U.M d L (n+1) = V.U.M d L n + V.U.incr d L n := Finset.sum_range_succ _ _
    rw [he,ih]
    funext x
    rw [← Nat.add_assoc,← history_eq,roll_step]
    rfl

theorem W_diff (j n : ℕ) :
    V.U.W L (j+n) - V.U.W L j =
      fun x => acc (V.w L) n (history (L+C.mem+(j+n)) x) := by
  rw [V.W_eq,V.W_eq]
  funext x
  simp only [Pi.sub_apply]
  rw [Nat.add_comm j n,acc_split,Nat.add_comm n j,← Nat.add_assoc,hist_shift,add_sub_cancel_right]

theorem M_diff (j n : ℕ) :
    V.U.M d L (j+n) - V.U.M d L j =
      fun x => roll (innovation V.U d L) n (history (L+C.mem+(j+n)) x) := by
  rw [V.M_eq,V.M_eq]
  funext x
  simp only [Pi.sub_apply]
  rw [Nat.add_comm j n,roll_split,Nat.add_comm n j,← Nat.add_assoc,hist_shift,add_sub_cancel_right]

theorem roll_in (n x) : roll (innovation V.U d L) n x =
    roll V.U.s n x + (2*d)*acc (V.w L) n x := by
  simp only [roll,acc,Finset.mul_sum,← Finset.sum_add_distrib]
  rfl

theorem roll_old (n x) : roll (innovation V.U 0 L) n x = roll V.U.s n x := by
  rw [roll_in, mul_zero,zero_mul,add_zero]
end Standard


namespace Standard
variable (V : Standard C)
def noise (V : Standard C) (D : Chain) : Score :=
  fun x b => V.H (extendPast x b) - (kernel D).act V.H x

def Stable (V : Standard C) (D : Chain) :=
  C.mem ≤ D.mem ∧ ∀ x, |V.q x - 1 - V.H x + (kernel D).act V.H x| ≤ 1/10000000

theorem stable_old : V.Stable C := by
  refine ⟨le_rfl,fun x => ?_⟩
  rw [q,V.poisson]
  ring_nf; norm_num

theorem stable_new (d : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ D, V.Tilt d L D → V.Stable D := by
  have hf := V.hF
  let ε := (1/10000000) / (V.F+1)
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [V.small d ε hε] with L hL
  intro D h
  refine ⟨by rw [h.1]; omega,fun x => (h.potential hε.le hL x).trans ?_⟩
  unfold ε
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

variable {V}
namespace Stable
theorem noise_loc (h : V.Stable D) : LocalAt D.mem (V.noise D) := by
  have hf := V.hloc.up h.1
  intro x y ha
  funext b
  rw [noise,noise,hf _ _ (push_loc ha b),(kernel D).act_loc hf x y ha]

theorem noise_sq (h : V.Stable D) (n : ℕ) :
    ev D.Q (D.mem+n) (fun x => roll (V.noise D) n x ^ 2) ≤ n * V.F^2 := by
  have hz : (kernel D).center (V.noise D) := by
    intro x
    change (kernel D).row x (fun b => V.H (extendPast x b) - (kernel D).act V.H x) = 0
    rw [Mean.sub,Mean.const]
    exact sub_self _
  rw [(Kernel1.moments D.inv (predict_all D) h.noise_loc hz n).2]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Mean.le
  intro x
  unfold Kernel1.sqMean
  apply Mean.le
  intro b
  have h1 : 0 ≤ (kernel D).act V.H x := ((kernel D).row x).ge
    (f := fun b => V.H (extendPast x b)) fun _ => (V.bounds _).1
  have h2 : (kernel D).act V.H x ≤ V.F := ((kernel D).row x).le
    (f := fun b => V.H (extendPast x b)) fun _ => (V.bounds _).2
  apply sq_le_sq.mpr
  refine le_trans ?_ (le_abs_self _)
  rw [abs_le,noise]
  constructor <;> linarith [V.bounds (extendPast x b)]

theorem decompose (h : V.Stable D) (n : ℕ) (x : Path) :
    |acc V.q n x - n - roll (V.noise D) n x - V.H (shift n x) + V.H x| ≤ n * (1/10000000) := by
  induction n generalizing x with
  | zero => simp [acc,roll,show shift 0 = id by ext z i; simp [shift]]
  | succ n ih =>
    let y := shift 1 x
    let b : Letter := fun _ => x 0
    have he : extendPast y b = x := by
      funext i
      cases i with
      | zero => rfl
      | succ i => simp [extendPast,y,shift,add_comm]
    have h1 := acc_step V.q n y b
    have h2 := roll_step (V.noise D) n y b
    have h3 : shift (n+1) x = shift n y := by rw [Nat.add_comm,← shift_shift]
    rw [he] at h1
    rw [he,noise,he] at h2
    rw [h1,h2,h3,Nat.cast_succ,add_mul,one_mul]
    have hh := add_le_add (ih y) (h.2 y)
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (ih y),abs_le.mp (h.2 y)]


theorem dev (h : V.Stable D) (n : ℕ) (hn : 1 ≤ n) (hs : 100000000000000 * V.F^2 ≤ n) :
    ev D.Q (D.mem+n) (fun x => (acc V.q n x - n)^2) ≤ (n:ℝ)^2 / 1000000000000 := by
  have hb (x) : (acc V.q n x - n)^2 ≤ 2 * roll (V.noise D) n x ^ 2 +
      (4*V.F^2 + 4*((n:ℝ)*(1/10000000))^2) := by
    have ha : |acc V.q n x - n - roll (V.noise D) n x| ≤ V.F + n*(1/10000000) := by
      rw [abs_le]
      constructor <;> linarith [V.bounds (shift n x),V.bounds x,abs_le.mp (h.decompose n x)]
    have hc := sq_le_sq.mpr (ha.trans (le_abs_self _))
    nlinarith [sq_nonneg (V.F - n*(1/10000000)),
      sq_nonneg (acc V.q n x - n - 2*roll (V.noise D) n x)]
  refine ((ev D.Q (D.mem+n)).mono hb).trans ?_
  rw [Mean.add,Mean.mul,Mean.const]
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith [h.noise_sq n, sq_nonneg (n:ℝ), mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_right ht (sq_nonneg V.F)]

theorem q2 (h : V.Stable D) (n : ℕ) (hn : 1 ≤ n) (hs : 100000000000000 * V.F^2 ≤ n) :
    ev D.Q (D.mem+n) (fun x => acc V.q n x ^ 2) ≤ 4 * (n:ℝ)^2 := by
  have h1 := (ev D.Q (D.mem+n)).mono (f := fun x => acc V.q n x ^ 2)
    (g := fun x => 2 * (acc V.q n x - n)^2 + 2 * (n:ℝ)^2)
    (fun x => by nlinarith [sq_nonneg (acc V.q n x - 2 * n)])
  rw [Mean.add,Mean.mul,Mean.const] at h1
  linarith [h.dev n hn hs,sq_nonneg (n:ℝ)]

theorem drift2 (h : V.Stable D) {L n : ℕ} (hn : 1 ≤ n)
    (hs : 100000000000000 * V.F^2 ≤ n) (hl : n ≤ L) :
    ev D.Q (D.mem+n) (fun x => acc (V.w L) n x ^ 2) ≤ 4 * n := by
  have hb (x) : acc (V.w L) n x ^ 2 ≤ (acc V.q n x) ^ 2 * (L : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,← Real.sq_sqrt (Nat.cast_nonneg L),← div_pow]
    exact sq_le_sq.mpr ((V.acc_abs L n x).trans (le_abs_self _))
  refine ((ev D.Q (D.mem+n)).mono hb).trans ?_
  rw [Mean.mul',← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast (show 0 < L by omega))]
  have hle : (n:ℝ) ≤ L := by exact_mod_cast hl
  nlinarith [h.q2 n hn hs,mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n)]

theorem remainder2 (h : V.Stable D) {L n : ℕ} (hL : 1 ≤ L)
    (hs : 100000000000000 * V.F^2 ≤ L) (hn : n ≤ L) :
    ev D.Q (D.mem+n) (fun x => acc (V.w L) n x ^ 2) ≤ 4 * L := by
  have hf := acc_loc (V.q_loc.up h.1) n
  have hf2 : LocalAt (D.mem+n) (fun x => acc V.q n x ^ 2) :=
    fun x y ha => congrArg (· ^ 2) (hf x y ha)
  have hb (x) : acc (V.w L) n x ^ 2 ≤ (acc V.q n x) ^ 2 * (L : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,← Real.sq_sqrt (Nat.cast_nonneg L),← div_pow]
    exact sq_le_sq.mpr ((V.acc_abs L n x).trans (le_abs_self _))
  refine ((ev D.Q (D.mem+n)).mono hb).trans ?_
  rw [Mean.mul',← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast (show 0 < L by omega)),
    ← ev_loc D.inv (show D.mem+n ≤ D.mem+L by omega) hf2]
  have he (x) : acc V.q n x ^ 2 ≤ acc V.q L x ^ 2 := by
    have hh : acc V.q n x ≤ acc V.q L x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hn) (fun _ _ _ => V.qnn _)
    exact pow_le_pow_left₀ (acc_nn V.qnn n x) hh 2
  exact ((ev D.Q (D.mem+L)).mono he).trans ((h.q2 L hL hs).trans_eq (by ring))
end Stable

namespace Tilt
variable {L : ℕ}

theorem partialW (h : V.Tilt d L D) (st : V.Stable D) (n : ℕ) (hn : 1 ≤ n)
    (hs : 100000000000000 * V.F^2 ≤ n) (hl : n ≤ L) :
    variance (V.U.W L n) (D.Q : Measure Path) ≤ 4 * n := by
  rw [V.W_eq,← ev_var,← h.1,Mean.var]
  exact (sub_le_self _ (sq_nonneg _)).trans (st.drift2 hn hs hl)

theorem remainder (h : V.Tilt d L D) (st : V.Stable D) (hl : 1 ≤ L)
    (hs : 100000000000000 * V.F^2 ≤ L) (k n : ℕ) (hk : k*L ≤ n) (hn : n ≤ k*L+L) :
    variance (V.U.W L n - V.U.W L (k*L)) (D.Q : Measure Path) ≤ 4 * L := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hf := acc_loc (V.w_loc L) l
  have hf2 : LocalAt (L+C.mem+l) (fun x => acc (V.w L) l x ^ 2) :=
    fun x y ha => congrArg (· ^ 2) (hf x y ha)
  rw [V.W_diff,← ev_var,Mean.var,ev_loc D.inv (show L+C.mem+l ≤ L+C.mem+(k*L+l) by omega) hf2]
  apply le_trans (sub_le_self _ (sq_nonneg _))
  rw [← h.1]
  exact st.remainder2 hl hs (by omega)
end Tilt
end Standard

def Mean.bind {α β} (E : Mean α) (F : α → Mean β) : Mean β where
  ap g := E fun i => F i g
  const c := by simp only [Mean.const]
  sub f g := by simp only [Mean.sub]
  mul c f := by simp only [Mean.mul]
  mono h := E.mono fun i => (F i).mono h

def chainStep (C : Chain) (x : Path) : Mean Path where
  ap f := (kernel C).row x (fun b => f (extendPast x b))
  const _ := Mean.const _ _
  sub _ _ := Mean.sub _ _ _
  mul _ _ := Mean.mul _ _ _
  mono h := Mean.mono _ fun _ => h _

def runP (C : Chain) : ℕ → Path → Mean Path
  | 0, x => ⟨fun f => f x,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun h => h x⟩
  | n+1, x => (runP C n x).bind (chainStep C)

theorem run_zero (C : Chain) (x f) : runP C 0 x f = f x := rfl
theorem run_succ (C : Chain) (n x f) : runP C (n+1) x f =
    runP C n x (fun y => (kernel C).row y (fun b => f (extendPast y b))) := rfl

theorem run_split (C : Chain) (n k : ℕ) (x f) :
    runP C (n+k) x f = runP C n x (fun y => runP C k y f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,run_succ,ih]; rfl

theorem ev_run (C : Chain) {n} (hn : C.mem ≤ n) (k : ℕ) (f g : Path → ℝ) :
    ev C.Q (n+k) (fun x => f (shift k x) * g x) =
      ev C.Q n (fun x => f x * runP C k x g) := by
  induction k generalizing g with
  | zero =>
    simp only [Nat.add_zero,show shift 0 = id by ext x i; simp [shift],id_eq,run_zero]
  | succ k ih =>
    have hs (x : Path) (b : Letter) : shift (k+1) (extendPast x b) = shift k x := by
      rw [Nat.add_comm,← shift_shift,shift_push]
    rw [← Nat.add_assoc,ev_next (predict_all C) _ (by omega)]
    simp only [hs,Mean.mul]
    rw [ih]; rfl

theorem ev_run' (C : Chain) {n} (hn : C.mem ≤ n) (k : ℕ) (g : Path → ℝ) :
    ev C.Q (n+k) g = ev C.Q n (fun x => runP C k x g) := by
  simpa only [one_mul] using ev_run C hn k (fun _ => 1) g

theorem extend_append (x : Path) {n} (w : State n) (b : Letter) :
    extendPast x (Fin.appendEquiv n 1 (w,b)) = extendPast (extendPast x w) b := by
  let z := Fin.appendEquiv n 1 (w,b)
  have h1 (i : Fin n) : z (Fin.castAdd 1 i) = w i := by
    have he : (Fin.appendEquiv n 1).symm z = (w,b) := Equiv.symm_apply_apply _ _
    rw [Fin.appendEquiv_symm_apply] at he
    exact congrFun (Prod.mk.inj he).1 i
  have h2 : z (Fin.natAdd n (0 : Fin 1)) = b 0 := by
    have he : (Fin.appendEquiv n 1).symm z = (w,b) := Equiv.symm_apply_apply _ _
    rw [Fin.appendEquiv_symm_apply] at he
    exact congrFun (Prod.mk.inj he).2 0
  change extendPast x z = _
  funext j
  cases j with
  | zero =>
    simp only [extendPast, Nat.zero_lt_succ,dif_pos]
    convert h2 using 2
    apply Fin.ext; simp
  | succ j =>
    by_cases h : j < n
    · have hv : extendPast (extendPast x w) b (j+1) = w ⟨n-1-j,by omega⟩ := by
        simp [extendPast,h]
      rw [hv,← h1,extendPast,dif_pos (by omega)]
      apply congrArg z
      apply Fin.ext
      change n+1-1-(j+1) = n-1-j
      omega
    · simp [extendPast,h]

theorem run_word (C : Chain) (x : Path) (n : ℕ) (f : Path → ℝ) :
    runP C n x f = ∑ w : State n, weight (C.K x) w * f (extendPast x w) := by
  induction n generalizing f with
  | zero =>
    have he (w : State 0) : cell w = Set.univ := Set.eq_univ_of_forall fun x =>
      (show word 0 x = w from Subsingleton.elim _ _)
    have hx (w : State 0) : extendPast x w = x := by funext j; simp [extendPast]
    simp [run_zero,weight,he,hx]
  | succ n ih =>
    rw [run_succ,ih,← (Fin.appendEquiv (α := Bool) n 1).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    change weight (C.K x) w * (∑ b : Letter, weight (C.K (extendPast x w)) b *
      f (extendPast (extendPast x w) b)) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [weight_join,extend_append,mul_assoc]

def Osc (f : Path → ℝ) (M : ℝ) := ∀ x y, |f x - f y| ≤ M
def projP (C : Chain) (n : ℕ) (f : Path → ℝ) (x : Path) := runP C n x f

theorem Osc.proj {f : Path → ℝ} {M} (h : Osc f M) (C : Chain) (k : ℕ) :
    Osc (projP C k f) M := by
  intro x y
  unfold projP
  rw [← (runP C k x).const (runP C k y f),← Mean.sub]
  apply Mean.bound
  intro z
  rw [← (runP C k y).const (f z),← Mean.sub]
  exact Mean.bound _ (fun u => h z u)

theorem proj_loc {f : Path → ℝ} {R} (hf : LocalAt R f) (C : Chain) {k}
    (hk : R ≤ k) : LocalAt C.mem (projP C k f) := by
  intro x y h
  rw [projP,projP,run_word,run_word,C.memory _ _ h]
  refine Finset.sum_congr rfl fun w _ => congrArg (_ * ·) (hf _ _ ?_)
  intro j hj
  simp only [extendPast,dif_pos (show j < k by omega)]

theorem run_loc_add {C : Chain} {f : Path → ℝ} {r} (hr : C.mem ≤ r)
    {n : ℕ} (h : LocalAt (r+n) f) : LocalAt r (projP C n f) := by
  intro x y ha
  rw [projP,projP,run_word,run_word,C.memory _ _ (fun j hj => ha j (by omega))]
  refine Finset.sum_congr rfl fun w _ => congrArg (_ * ·) (h _ _ ?_)
  intro j hj
  unfold extendPast
  split
  · rfl
  · exact ha _ (by omega)

theorem run_loc {C : Chain} {f : Path → ℝ} {r} (hr : C.mem ≤ r) (h : LocalAt r f)
    (n : ℕ) : LocalAt r (projP C n f) := run_loc_add hr (h.up (by omega))

theorem shrink_weights {ι : Type} [Fintype ι] (p q f : ι → ℝ) (z : ι)
    {M e : ℝ} (hf : ∀ i j, |f i - f j| ≤ M) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h1 : ∑ i, p i = 1) (h2 : ∑ i, q i = 1) (he : e ≤ p z) (he' : e ≤ q z) :
    |(∑ i, p i * f i) - ∑ i, q i * f i| ≤ (1-e)*M := by
  classical
  let : Nonempty ι := ⟨z⟩
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  obtain ⟨v,_,hv⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hr (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) (hz : e ≤ a z) :
      (1-e)*f v ≤ (∑ i, a i * f i) - e*f z ∧
        (∑ i, a i * f i) - e*f z ≤ (1-e)*f u := by
    let b := fun i => a i - (if i=z then e else 0)
    have hb (i) : 0 ≤ b i := by
      by_cases h : i=z
      · subst i; simp [b,hz]
      · simp [b,h,ha i]
    have hs' : ∑ i, b i = 1-e := by simp [b,Finset.sum_sub_distrib,hs]
    have heq : ∑ i, b i * f i = (∑ i, a i * f i) - e*f z := by
      simp [b,sub_mul,Finset.sum_sub_distrib,ite_mul]
    rw [← heq,← hs', Finset.sum_mul, Finset.sum_mul]
    exact ⟨Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hv _ (Finset.mem_univ i)) (hb _),
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu _ (Finset.mem_univ i)) (hb _)⟩
  have he1 : e ≤ 1 := he.trans ((Finset.single_le_sum (fun i _ => hp i)
    (Finset.mem_univ z)).trans_eq h1)
  have hd := mul_le_mul_of_nonneg_left (abs_le.mp (hf u v)).2 (sub_nonneg.mpr he1)
  rw [abs_le]
  constructor <;> linarith [hr p hp h1 he, hr q hq h2 he']

theorem old_contract (C : Chain) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ (f : Path → ℝ) (M : ℝ), LocalAt C.mem f → Osc f M →
      Osc (projP C C.mem f) (ρ*M) := by
  let z := Kernel1.basePt C.mem
  obtain ⟨w,_,hw⟩ := Finset.exists_min_image Finset.univ
    (fun w : State C.mem => weight (C.K (pad w)) z) Finset.univ_nonempty
  let e := weight (C.K (pad w)) z
  have he : 0 < e := C.pos _ _ _
  have hu : e ≤ 1 := measureReal_le_one
  have hm (x) : e ≤ weight (C.K x) z := by
    have h := hw (word C.mem x) (Finset.mem_univ _)
    rw [C.memory _ _ (agrees_pad _ x)] at h
    exact h
  refine ⟨1-e,by linarith,by linarith,fun f M hf ho x y => ?_⟩
  have hxy (b : State C.mem) : f (extendPast y b) = f (extendPast x b) :=
    hf _ _ fun j hj => by simp [extendPast,hj]
  rw [projP,projP,run_word,run_word]
  simp_rw [hxy]
  exact shrink_weights _ _ _ z (fun i j => ho _ _) (fun _ => measureReal_nonneg)
    (fun _ => measureReal_nonneg) (weights_total _ _) (weights_total _ _) (hm x) (hm y)

theorem iterate_contract (C : Chain) (R k : ℕ) (ρ : ℝ)
    (hc : ∀ (f : Path → ℝ) (M : ℝ), LocalAt C.mem f → Osc f M →
      Osc (projP C R f) (ρ*M)) {f : Path → ℝ} {M} (hf : LocalAt C.mem f) (ho : Osc f M)
    (n : ℕ) (hn : k*R ≤ n) : Osc (projP C n f) (ρ^k*M) := by
  induction k generalizing n with
  | zero => rw [pow_zero,one_mul]; exact ho.proj _ _
  | succ k ih =>
    rw [Nat.succ_mul] at hn
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show R ≤ n by omega)
    have hd := hc _ _ (run_loc le_rfl hf l) (ih l (by omega))
    have he : projP C (R+l) f = projP C R (projP C l f) := funext fun x => run_split C _ _ _ _
    rw [he,pow_succ',mul_assoc]
    exact hd

theorem old_burn (C : Chain) {ε : ℝ} (he : 0 < ε) : ∃ a : ℕ, ∀ R n,
    a + R ≤ n → ∀ (f : Path → ℝ) (M : ℝ), LocalAt R f → Osc f M →
      Osc (projP C n f) (ε*M) := by
  obtain ⟨ρ,hρ,hlt,hc⟩ := old_contract C
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hlt).eventually (ge_mem_nhds he)).exists
  refine ⟨k*C.mem,fun R n hn f M hf ho x y => ?_⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show R ≤ n by omega)
  have h := iterate_contract C C.mem k ρ hc (proj_loc hf C le_rfl) (ho.proj C R) l (by omega)
  rw [Nat.add_comm]
  have hu : projP C (l+R) f = projP C l (projP C R f) := funext fun z => run_split C _ _ _ _
  rw [hu]
  exact (h x y).trans (mul_le_mul_of_nonneg_right hk ((abs_nonneg _).trans (ho x y)))

namespace Standard
variable (V : Standard C)
def Close (_V : Standard C) (D : Chain) (L : ℕ) :=
  ∀ n, n ≤ 8*L → ∀ (f : Path → ℝ) (M : ℝ), (∀ x, |f x| ≤ M) → ∀ x,
    |runP D n x f - runP C n x f| ≤ 1/5000000 * M

theorem close (hd : 0 < d) (hu : d ≤ 1/100000000) :
    ∀ᶠ L : ℕ in atTop, ∀ D, V.Tilt d L D → V.Close D L := by
  let b := fun L : ℕ => (2*d / Real.sqrt L)^2
  have hb : Tendsto b atTop (nhds 0) := by
    have h := ((tendsto_const_nhds (x := 2*d)).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at h
    exact h
  have ht := ((hb.mul_const (1+V.F)).sqrt).mul_const V.F
  rw [zero_mul,Real.sqrt_zero,zero_mul] at ht
  filter_upwards [ht.eventually (ge_mem_nhds one_pos),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop V.F),eventually_gt_atTop 0]
    with L hL hF hl
  intro D hD n hn f M hf x
  obtain ⟨hc⟩ := control_of_tilt C D (b L) V.F V.H V.U.s (change V.U.s d L)
    V.bounds V.poisson hD.2 (change_sq _ _ _)
  have hr := controlled_path C D hc (sq_nonneg _) V.hF hL x n
  have hl' : (0 : ℝ) < L := by exact_mod_cast hl
  have hn' : (n : ℝ) ≤ 8*L := by exact_mod_cast hn
  have he : b L * (2 * n + V.F) ≤ (1/10000000:ℝ)^2 := by
    rw [show b L = (2*d)^2/L by unfold b; rw [div_pow,Real.sq_sqrt hl'.le],div_mul_eq_mul_div,div_le_iff₀ hl']
    have h1 : (2*d)^2 ≤ (2*(1/100000000):ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 2 * n + V.F ≤ 17*(L:ℝ) := by linarith
    have h3 := V.hF
    linarith [mul_le_mul h1 h2 (by positivity) (sq_nonneg _)]
  have hm : 0 ≤ M := (abs_nonneg _).trans (hf x)
  rw [run_word,run_word]
  have hu' := energy_estimate (D.K x) (C.K x) n (fun w => f (extendPast x w))
    M _ hm (hr.trans he) (fun w => hf _)
  rw [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/10000000)] at hu'
  linarith

structure Mixing (C D : Chain) (L : ℕ) : Prop where
  shrink : ∀ (f : Path → ℝ) (M : ℝ), LocalAt D.mem f → Osc f M →
    Osc (projP D (3*L) f) ((1/1000000)*M)
  compare : ∀ n, n ≤ 6*L → ∀ (f : Path → ℝ) (M : ℝ), LocalAt n f → (∀ x, |f x| ≤ M) →
    |ev D.Q n f - ev C.Q n f| ≤ 1/1000000 * M

theorem mixing_eventually (hd : 0 < d) (hu : d ≤ 1/100000000) :
    ∀ᶠ L : ℕ in atTop, ∀ D, V.Tilt d L D → Mixing C D L := by
  obtain ⟨k,hk⟩ := old_burn C (show (0:ℝ) < 1/10000000 by norm_num)
  filter_upwards [V.close hd hu,eventually_ge_atTop k,eventually_ge_atTop C.mem]
    with L hL ha hb
  intro D hD
  have hh := hL D hD
  constructor
  · intro f M hf ho x y
    have hn : k + D.mem ≤ 3*L := by rw [hD.1]; omega
    have he (z : Path) : |runP D (3*L) z f - runP C (3*L) z f| ≤ 1/5000000 * M := by
      have ht := hh (3*L) (by omega) (fun u => f u - f x) M (fun u => ho u x) z
      rw [Mean.sub,Mean.sub,Mean.const,Mean.const,sub_sub_sub_cancel_right] at ht
      exact ht
    have hc := hk _ _ hn f M hf ho x y
    unfold projP at hc ⊢
    have hM := (abs_nonneg _).trans (ho x y)
    rw [abs_le]
    constructor <;> linarith [abs_le.mp hc,abs_le.mp (he x),abs_le.mp (he y)]
  · intro n hn f M hf hM
    have ho : Osc f (2*M) := fun x y => (abs_sub _ _).trans (by linarith [hM x,hM y])
    have hc := hk n (k+n) le_rfl f _ hf ho
    rw [← ev_loc D.inv (show n ≤ D.mem+(k+n) by omega) hf,ev_run' D le_rfl,
      ← ev_loc C.inv (show n ≤ C.mem+(k+n) by omega) hf,ev_run' C le_rfl,
      ← (ev D.Q D.mem).const (ev C.Q C.mem _),← Mean.sub]
    apply Mean.bound
    intro x
    rw [← (ev C.Q C.mem).const (runP D (k+n) x f),← Mean.sub]
    apply Mean.bound
    intro y
    have h := hh (k+n) (by omega) f M hM x
    have h1 := hc x y
    unfold projP at h1
    have hm := (abs_nonneg _).trans (hM x)
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h,abs_le.mp h1]
end Standard

def Mean.cov {α} (E : Mean α) (f g : α → ℝ) := E (fun x => f x * g x) - E f * E g

theorem Mean.prod {α} (E : Mean α) (f g : α → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : E (fun x => f x ^ 2) ≤ a^2)
    (hg : E (fun x => g x ^ 2) ≤ b^2) : |E (fun x => f x * g x)| ≤ a*b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact (E.cauchy f g).trans (mul_le_mul hf hg (E.ge fun _ => sq_nonneg _) (sq_nonneg _))

theorem Mean.cov_center {α} (E : Mean α) (f g : α → ℝ) :
    E.cov f g = E (fun x => (f x - E f) * g x) := by
  simp only [Mean.cov,sub_mul,Mean.sub,Mean.mul]

theorem Mean.variance {α} (E : Mean α) (f : α → ℝ) :
    E (fun x => (f x - E f)^2) ≤ E (fun x => f x ^ 2) := by
  have h (x) : (f x - E f)^2 = f x ^ 2 - 2 * E f * f x + (E f)^2 := by ring
  simp_rw [h]
  rw [Mean.add,Mean.sub,Mean.mul,Mean.const]
  nlinarith [sq_nonneg (E f)]

theorem ev_cov (Q : Law) (n : ℕ) (f g : Path → ℝ) :
    (ev Q n).cov f g =
      covariance (fun x => f (history n x)) (fun x => g (history n x)) (Q : Measure Path) := by
  have hm (u : Path → ℝ) := Corrections.finite_mem Q n (fun x => u (history n x))
    (fun x y h => congrArg u (Corrections.history_congr le_rfl h))
  rw [Mean.cov,ev_integral,ev_integral,ev_integral,covariance_eq_sub (hm f) (hm g)]
  rfl

theorem ev_cov_loc (hi : Invar Q) {r n} (hn : r ≤ n) {f g : Path → ℝ}
    (hf : LocalAt r f) (hg : LocalAt r g) : (ev Q n).cov f g = (ev Q r).cov f g := by
  have hm : LocalAt r (fun x => f x * g x) :=
    fun x y h => by simp only [hf x y h,hg x y h]
  rw [Mean.cov,ev_loc hi hn hf,ev_loc hi hn hg,ev_loc hi hn hm]
  rfl

theorem ev_cov_hist (Q : Law) (n k) (f g : Path → ℝ) :
    covariance (fun x => f (history n x)) (fun x => g (history (n+k) x)) (Q : Measure Path) =
      (ev Q (n+k)).cov (fun x => f (shift k x)) g := by
  rw [ev_cov]
  simp only [hist_shift]

theorem loc_shift {r} {f : Path → ℝ} (hf : LocalAt r f) (k) :
    LocalAt (r+k) (fun x => f (shift k x)) :=
  fun _ _ h => hf _ _ (fun j hj => h (k+j) (by omega))

theorem cov_run (C : Chain) {n} (hn : C.mem ≤ n) (k : ℕ) (f g : Path → ℝ) :
    (ev C.Q (n+k)).cov (fun x => f (shift k x)) g = (ev C.Q n).cov f (projP C k g) := by
  rw [Mean.cov,ev_run C hn,ev_shift,ev_run' C hn k g]
  rfl

theorem cov_osc {α} (E : Mean α) (f g : α → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : E (fun x => f x ^ 2) ≤ a^2)
    (hg : ∀ x y, |g x - g y| ≤ b) : |E.cov f g| ≤ a*b := by
  have hh : E.cov f g = E (fun x => f x * (g x - E g)) := by
    simp only [Mean.cov,mul_sub,Mean.sub,Mean.mul']
  rw [hh]
  refine E.prod _ _ ha hb hf (E.le fun x => sq_le_sq.mpr (le_trans ?_ (le_abs_self _)))
  rw [← E.const (g x),← E.sub]
  exact E.bound (hg x)

namespace Standard
variable (V : Standard C)
def pair (V : Standard C) (D : Chain) (L k : ℕ) (f : Path → ℝ) :=
  (ev D.Q (L+C.mem+L+k*L)).cov (fun x => f (shift (k*L) x)) (acc (V.w L) L)

theorem pair_shift (D : Chain) {L : ℕ} (j k : ℕ) (f : Path → ℝ)
    (hf : LocalAt (L+C.mem+L) f) :
    covariance (fun x => f (history (L+C.mem+(j*L+L)) x))
      (fun x => acc (V.w L) L (history (L+C.mem+((j+k)*L+L)) x)) (D.Q : Measure Path) =
        V.pair D L k f := by
  rw [show L+C.mem+((j+k)*L+L) = L+C.mem+(j*L+L)+k*L by rw [Nat.add_mul]; omega,
    ev_cov_hist]
  have hg := acc_loc (V.w_loc L) L
  exact ev_cov_loc D.inv (by omega) (loc_shift hf (k*L)) (hg.up (by omega))

theorem mw (D : Chain) (d : ℝ) (L j k : ℕ) (hj : j ≤ k) :
    covariance (increment (V.U.M d L) L j) (increment (V.U.W L) L k) (D.Q : Measure Path) =
      V.pair D L (k-j) (roll (innovation V.U d L) L) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [increment,increment,Nat.succ_mul,Nat.succ_mul,V.W_diff,V.M_diff,Nat.add_sub_cancel_left]
  apply V.pair_shift
  rw [Nat.add_comm (L+C.mem)]
  exact roll_loc (V.in_loc d L) L

theorem ww (D : Chain) (L j k : ℕ) (hj : j ≤ k) :
    covariance (increment (V.U.W L) L j) (increment (V.U.W L) L k) (D.Q : Measure Path) =
      V.pair D L (k-j) (acc (V.w L) L) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [increment,increment,Nat.succ_mul,Nat.succ_mul,V.W_diff,V.W_diff,Nat.add_sub_cancel_left]
  exact V.pair_shift _ _ _ _ (acc_loc (V.w_loc L) L)

theorem pair_old (L k : ℕ) :
    oldLag V.U L k = V.pair C L k (roll V.U.s L) / L := by
  have he (x) : roll (innovation V.U 0 L) L x = roll V.U.s L x := V.roll_old _ _ _
  have h0 : increment (V.U.M 0 L) L 0 = V.U.M 0 L L := by
    simp [increment,Corrections.M]
  have h := V.mw C 0 L 0 k (Nat.zero_le _)
  rw [h0,Nat.sub_zero,funext he] at h
  rw [oldLag,h]
end Standard

namespace Standard
variable {V : Standard C} {L : ℕ}

theorem Stable.q_run (h : V.Stable D) (n x) :
    runP D n x (fun y => acc V.q n y + V.H y) ≤ V.H x + (3/2)*n := by
  induction n with
  | zero => simp [run_zero,acc]
  | succ n ih =>
    have he (y) : (kernel D).row y (fun b => acc V.q (n+1) (extendPast y b) +
        V.H (extendPast y b)) ≤ acc V.q n y + V.H y + 3/2 := by
      simp only [acc_step,Mean.add,Mean.const]
      change acc V.q n y + V.q y + (kernel D).act V.H y ≤ _
      linarith [abs_le.mp (h.2 y)]
    rw [run_succ]
    refine ((runP D n x).mono he).trans ?_
    rw [Mean.add,Mean.const,Nat.cast_succ]
    linarith

theorem Stable.w_run (h : V.Stable D) (hl : 0 < L) (hf : 2*V.F ≤ L) (x) :
    |projP D L (acc (V.w L) L) x| ≤ 2*Real.sqrt L := by
  have he (y) : |acc (V.w L) L y| ≤ (Real.sqrt L)⁻¹ * (acc V.q L y + V.H y) := by
    rw [← div_eq_inv_mul]
    exact (V.acc_abs _ _ _).trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (V.bounds _).1) (Real.sqrt_nonneg _))
  refine ((runP D L x).abs_le_avg _).trans (((runP D L x).mono he).trans ?_)
  rw [Mean.mul,← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_assoc,← sq,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  linarith [h.q_run L x,(V.bounds x).2]

structure Good (V : Standard C) (d : ℝ) (L : ℕ) (D : Chain) : Prop where
  tilt : V.Tilt d L D
  st : V.Stable D
  mix : Mixing C D L
  second : ∀ n, variance (V.U.incr d L n) (D.Q : Measure Path) ≤ 1+d/8
  pos : 0 < L
  large : 100000000000000 * V.F^2 ≤ L
  big : 2*V.F ≤ L
  length : C.mem ≤ L
  hd : 0 < d
  hu : d ≤ 1/100000000

theorem good (V : Standard C) (hd : 0 < d) (hu : d ≤ 1/100000000) :
    ∀ᶠ L : ℕ in atTop, ∃ D, V.Good d L D := by
  filter_upwards [V.trials d,V.stable_new d,V.mixing_eventually hd hu,V.second_eventually hd,
    eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (100000000000000 * V.F^2)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*V.F)),eventually_ge_atTop C.mem]
    with L ht hs hm he hl h1 h2 h3
  obtain ⟨D,hD⟩ := ht
  exact ⟨D,hD,hs D hD,hm D hD,he D hD,hl,h1,h2,h3,hd,hu⟩

namespace Good
theorem w2 (h : V.Good d L D) :
    ev D.Q (L+C.mem+L) (fun x => acc (V.w L) L x ^ 2) ≤ 4 * L := by
  rw [← h.tilt.1]
  exact h.st.drift2 h.pos h.large le_rfl

theorem m2 (h : V.Good d L D) :
    ev D.Q (L+C.mem+L) (roll (innovation V.U d L) L) = 0 ∧
    ev D.Q (L+C.mem+L) (fun x => roll (innovation V.U d L) L x ^ 2) ≤ 2 * L := by
  let m := innovation V.U d L
  have hm : LocalAt D.mem m := by rw [h.tilt.1]; exact V.in_loc d L
  have he := Kernel1.moments D.inv (predict_all D) hm h.tilt.center
  have hf : V.U.incr d L 0 = fun x => roll m 1 (history (D.mem+1) x) := by
    rw [h.tilt.1, ← V.M_eq]
    simp [Corrections.M]
  have h1 := h.second 0
  rw [hf,← ev_var,Mean.var,(he 1).1,(he 1).2,Nat.cast_one,one_mul] at h1
  have hb : ev D.Q D.mem ((kernel D).sqMean m) ≤ 2 := by linarith [h.hu]
  rw [← h.tilt.1]
  refine ⟨(he L).1,?_⟩
  refine (he L).2.trans_le ?_
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

theorem ww_small (h : V.Good d L D) (k : ℕ) :
    |V.pair D L k (acc (V.w L) L)| ≤ 4*L := by
  let f := acc (V.w L) L
  let E := ev D.Q (L+C.mem+L+k*L)
  have hf := acc_loc (V.w_loc L) L
  have h2 : LocalAt (L+C.mem+L) (fun x => f x ^ 2) :=
    fun x y ha => congrArg (· ^ 2) (hf x y ha)
  have h3 : E (fun x => f x ^ 2) ≤ 4 * L :=
    (ev_loc D.inv (Nat.le_add_right _ _) h2).trans_le h.w2
  have h4 : E (fun x => f (shift (k*L) x) ^ 2) ≤ 4 * L :=
    (ev_shift D.Q _ _ (fun x => f x ^ 2)).trans_le h.w2
  rw [pair, Mean.cov_center]
  have he : 4*(L:ℝ) = (2*Real.sqrt L)^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rw [he, sq]
  exact E.prod _ _ (by positivity) (by positivity)
    (((E.variance _).trans h4).trans_eq he) (h3.trans_eq he)


theorem lag (h : V.Good d L D) (k : ℕ) (hk : 1 ≤ k) (f : Path → ℝ)
    (hf : ev D.Q (L+C.mem+L) (fun x => f x ^ 2) ≤ 4 * L) :
    |V.pair D L k f| ≤ L * (8 * (1/1000000 : ℝ)^((k-1)/3)) := by
  let g := projP D L (acc (V.w L) L)
  let ρ := (1/1000000 : ℝ)
  have ho : Osc g (4*Real.sqrt L) := by
    intro x y
    have hb : ∀ z, |g z| ≤ 2 * Real.sqrt L := h.st.w_run h.pos h.big
    exact (abs_sub _ _).trans (by linarith [hb x,hb y])
  have hg : LocalAt D.mem g := by
    apply run_loc_add (C := D) le_rfl
    rw [h.tilt.1]
    exact acc_loc (V.w_loc L) L
  have hn : (k-1)/3 * (3*L) ≤ (k-1)*L := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hs := iterate_contract D (3*L) _ ρ h.mix.shrink hg ho _ hn
  have he : projP D (k*L) (acc (V.w L) L) = projP D ((k-1)*L) g := by
    funext x
    have hh : k*L = (k-1)*L+L := by rw [← Nat.succ_mul,show (k-1).succ = k by omega]
    rw [hh]
    exact run_split _ _ _ _ _
  have hR : D.mem ≤ L+C.mem+L := by rw [h.tilt.1]; omega
  have hf' : ev D.Q (L+C.mem+L) (fun x => f x ^ 2) ≤ (2 * Real.sqrt L)^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  rw [pair,cov_run D hR,he]
  refine (cov_osc _ _ _ (by positivity : 0 ≤ 2 * Real.sqrt L) (by unfold ρ; positivity)
    hf' hs).trans_eq ?_
  unfold ρ
  linear_combination 8 * (1/1000000 : ℝ)^((k-1)/3) * Real.sq_sqrt (Nat.cast_nonneg L)

end Good
end Standard

namespace Standard
variable (V : Standard C)
theorem unit_roll (n k : ℕ) (hk : C.mem+n ≤ k) :
    ev C.Q k (roll V.U.s n) = 0 ∧ ev C.Q k (fun x => roll V.U.s n x ^ 2) = n := by
  have hf : LocalAt (C.mem+n) (roll V.U.s n) := by rw [Nat.add_comm]; exact roll_loc V.loc n
  have hg : LocalAt (C.mem+n) (fun x => roll V.U.s n x ^ 2) :=
    fun x y h => congrArg (· ^ 2) (hf x y h)
  rw [ev_loc C.inv hk hf,ev_loc C.inv hk hg]
  have h := Kernel1.moments C.inv (predict_all C) V.loc V.centered n
  rw [show ev C.Q C.mem ((kernel C).sqMean V.U.s) = 1 from V.unit,mul_one] at h
  exact h

theorem test_moment (L : ℕ) (f : ℝ → ℝ) :
    (∫ x, f (testScore V.U L x) ∂(C.Q : Measure Path)) =
      ev C.Q (L+C.mem+L) (fun x => f (roll V.U.s L x / Real.sqrt L)) := by
  rw [ev_integral]
  simp only [testScore,V.M_eq,roll_old]

theorem unit_test {L} (hl : 0 < L) :
    (∫ x, testScore V.U L x ^ 2 ∂(C.Q : Measure Path)) = 1 := by
  rw [V.test_moment L (fun z => z^2)]
  simp only [div_pow,Real.sq_sqrt (Nat.cast_nonneg L)]
  simp only [div_eq_mul_inv,Mean.mul']
  rw [(V.unit_roll _ _ (by omega)).2,mul_inv_cancel₀ (by positivity)]

theorem fourth_one : ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Path) (t : ℝ),
    (kernel C).row x (fun b => (t+V.U.s x b)^4 +
      6 * (t+V.U.s x b)^2 * V.H (extendPast x b)) ≤
      (t^4 + 6*t^2*V.H x) + 6*t^2 + K * (|t|+1) := by
  obtain ⟨B,hB,hb⟩ := score_bound V.loc
  have hF := V.hF
  let K := 4*B^3+B^4+12*B*V.F+6*B^2*V.F
  refine ⟨K,by unfold K; positivity,fun x t => ?_⟩
  let R := (kernel C).row x
  let f := fun b => V.U.s x b
  let g := fun b : Letter => V.H (extendPast x b)
  have he (b) : (t+f b)^4 + 6*(t+f b)^2*g b ≤
      t^4 + 4*t^3*f b + 6*t^2*(f b ^ 2 + g b) + K*(|t|+1) := by
    have hf : |f b| ≤ B := hb _ _
    have hg : |g b| ≤ V.F := (abs_of_nonneg (V.bounds _).1).trans_le (V.bounds _).2
    have h1 : t * f b ^ 3 ≤ |t| * B^3 := by
      apply le_trans (le_abs_self _)
      rw [abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hf _) (abs_nonneg _)
    have h2 : f b ^ 4 ≤ B^4 := by
      apply le_trans (le_abs_self _)
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hf _
    have h3 : t*f b*g b ≤ |t| * B*V.F := by
      apply le_trans (le_abs_self _)
      rw [abs_mul,abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hf (abs_nonneg _)) hg (abs_nonneg _) (by positivity)
    have h4 : f b ^ 2*g b ≤ B^2*V.F :=
      mul_le_mul (sq_le_sq.mpr (hf.trans (le_abs_self _))) (V.bounds _).2
        (V.bounds _).1 (sq_nonneg _)
    unfold K
    linarith [show 0 ≤ B^4 * |t| by positivity,show 0 ≤ B^2*V.F*|t| by positivity,
      show 0 ≤ B*V.F by positivity,show 0 ≤ B^3 by positivity]
  refine (R.mono he).trans_eq ?_
  rw [Mean.add,Mean.add,Mean.add,Mean.const,Mean.mul,Mean.mul,Mean.add,Mean.const]
  have hp : R (fun b => f b ^ 2) = 1 + V.H x - R g := V.poisson x
  rw [hp,show R f = 0 from V.centered x]
  ring

theorem fourth_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℕ,
      ev C.Q (C.mem+L) (fun x => roll V.U.s L x ^ 4) ≤
        3 * (L:ℝ)^2 + L * K * (Real.sqrt L + 1) := by
  obtain ⟨K,hK,h⟩ := V.fourth_one
  refine ⟨K,hK,fun L => ?_⟩
  let f := fun n x => roll V.U.s n x ^ 4 + 6 * roll V.U.s n x ^ 2 * V.H x
  have h1 (n : ℕ) (hn : n ≤ L) :
      ev C.Q (C.mem+n) (f n) ≤ 3 * (n:ℝ)^2 + n*K*(Real.sqrt L+1) := by
    induction n with
    | zero =>
      have he : f 0 = fun _ => 0 := by funext x; simp [f,roll]
      simp [he,Mean.const]
    | succ n ih =>
      let E := ev C.Q (C.mem+n)
      have h2 := (V.unit_roll n (C.mem+n) le_rfl).2
      have ha : E (fun x => |roll V.U.s n x|) ≤ Real.sqrt L := by
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        exact (E.abs_cs _).trans (h2.trans_le (by exact_mod_cast (show n ≤ L by omega)))
      have he (x) : (kernel C).row x (fun b => f (n+1) (extendPast x b)) ≤
          f n x + 6 * roll V.U.s n x ^ 2 + K*(|roll V.U.s n x|+1) := by
        simp only [f,roll_step]
        exact h _ _
      rw [← Nat.add_assoc,ev_next (predict_all C) _ (by omega)]
      refine (E.mono he).trans ?_
      rw [Mean.add,Mean.add,Mean.mul,Mean.mul,
        E.add (fun x => |roll V.U.s n x|) (fun _ => 1),Mean.const,Nat.cast_succ]
      change E (f n) + 6 * E (fun x => roll V.U.s n x ^ 2) +
        K * (E (fun x => |roll V.U.s n x|)+1) ≤ _
      change E (fun x => roll V.U.s n x ^ 2) = n at h2
      have hi : E (f n) ≤ _ := ih (by omega)
      linarith [mul_le_mul_of_nonneg_left ha hK]
  refine le_trans ?_ (h1 L le_rfl)
  exact Mean.mono _ fun x => le_add_of_nonneg_right
    (mul_nonneg (by positivity) (V.bounds _).1)


theorem fourth_test :
    ∀ᶠ L : ℕ in atTop, (∫ x, testScore V.U L x ^ 4 ∂(C.Q : Measure Path)) ≤ 31/10 := by
  obtain ⟨K,hK,h⟩ := V.fourth_bound
  filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (20*K+1)),eventually_gt_atTop 0] with L hL hl
  have hf : LocalAt (C.mem+L) (fun x => roll V.U.s L x ^ 4) := by
    rw [Nat.add_comm]
    exact fun x y ha => congrArg (· ^ 4) (roll_loc V.loc L _ _ ha)
  have hr : 20*K + 1 ≤ Real.sqrt L := hL
  have h1 : K*(Real.sqrt L+1) ≤ (L:ℝ)/10 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg L),Real.sqrt_nonneg L]
  have he : (Real.sqrt L)^4 = (L:ℝ)^2 := by
    rw [show 4 = 2*2 from rfl,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [V.test_moment L (fun z => z^4)]
  simp only [div_pow,he]
  simp only [div_eq_mul_inv,Mean.mul']
  rw [ev_loc C.inv (show C.mem+L ≤ L+C.mem+L by omega) hf,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  linarith [h L,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) L)]
end Standard

theorem run_center (C : Chain) {s : Score} (hz : (kernel C).center s)
    (n x) : runP C n x (roll s n) = 0 := by
  induction n with
  | zero => simp [run_zero,roll]
  | succ n ih =>
    rw [run_succ]
    simp only [roll_step,Mean.add,Mean.const,hz _,add_zero]
    exact ih

theorem prod_roll_past (C : Chain) {s : Score} (hz : (kernel C).center s)
    {i} (hi : C.mem ≤ i) (n : ℕ) (g : Path → ℝ) :
    ev C.Q (i+n) (fun x => g (shift n x) * roll s n x) = 0 := by
  rw [ev_run C hi]
  simp only [run_center C hz,mul_zero,Mean.const]

namespace Standard
variable (V : Standard C)
def jointMW (V : Standard C) (L n : ℕ) :=
  ev C.Q (L+C.mem+n) (fun x => roll V.U.s n x * acc (V.w L) n x)

theorem growMW (L n : ℕ) : V.jointMW L (n+1) = V.jointMW L n +
    ev C.Q (L+C.mem+n) (fun x => roll V.U.s n x * V.w L x) := by
  rw [jointMW,← Nat.add_assoc,ev_next (predict_all C) _ (by omega),jointMW,← Mean.add]
  refine Mean.cong _ fun x => ?_
  simp only [roll_step,acc_step,add_mul,Mean.add,Mean.const,Mean.mul',V.centered x,zero_mul,add_zero]
  ring

theorem diffMW (L n : ℕ) :
    (ev C.Q (L+C.mem+L+n)).cov (fun x => roll V.U.s L (shift n x))
      (acc (V.w L) (L+n)) = V.jointMW L (L+n) - V.jointMW L n := by
  let E := ev C.Q (L+C.mem+L+n)
  let F := ev C.Q (L+C.mem+n)
  let u := V.U.s
  let w := V.w L
  have hx : E (fun x => acc w L (shift n x) * roll u n x) = 0 :=
    prod_roll_past C V.centered (by omega) n (acc w L)
  have hs (x) : roll u (L+n) x * acc w (L+n) x =
      roll u L (shift n x) * acc w (L+n) x +
      (roll u n x * acc w n x + acc w L (shift n x) * roll u n x) := by
    rw [Nat.add_comm L n,roll_split,acc_split]
    ring
  have he : E (fun x => roll u (L+n) x * acc w (L+n) x) =
      E (fun x => roll u L (shift n x) * acc w (L+n) x) +
      (F (fun x => roll u n x * acc w n x) + 0) := by
    simp_rw [hs]
    rw [Mean.add,Mean.add,hx]
    have hu : LocalAt (L+C.mem+n) (roll u n) := (roll_loc V.loc n).up (by omega)
    have hw := acc_loc (V.w_loc L) n
    have hf : LocalAt (L+C.mem+n) (fun x => roll u n x * acc w n x) := by
      intro x y h
      change roll u n x * acc (V.w L) n x = _
      rw [hu _ _ h,hw _ _ h]
    rw [show E (fun x => roll u n x * acc w n x) = F (fun x => roll u n x * acc w n x)
      from ev_loc C.inv (by omega) hf]
  rw [Mean.cov,ev_shift,(V.unit_roll L _ (by omega)).1,zero_mul,sub_zero,jointMW,jointMW,
    ← Nat.add_assoc (L+C.mem) L n]
  change E (fun x => roll u L (shift n x) * acc w (L+n) x) =
    E (fun x => roll u (L+n) x * acc w (L+n) x) - F (fun x => roll u n x * acc w n x)
  rw [he,add_zero,add_sub_cancel_right]

theorem sum_oldLag (L : ℕ) :
    ∑ k ∈ Finset.range 4, oldLag V.U L k =
      (V.jointMW L (L+3*L) - V.jointMW L (3*L)) / L := by
  have h0 : V.U.W L 0 = 0 := by simp [Corrections.W]
  have hm := V.U.M_mem 0 L C.Q L
  have hw (k : ℕ) (_ : k ∈ Finset.range 4) :
      MemLp (increment (V.U.W L) L k) 2 (C.Q : Measure Path) :=
    (V.U.W_mem L C.Q _).sub (V.U.W_mem L C.Q _)
  unfold oldLag
  rw [← Finset.sum_div,← covariance_sum_right' hw hm,block_sum _ _ _ h0,
    V.M_eq,V.W_eq,show 4*L = L+3*L by omega,← Nat.add_assoc (L+C.mem) L (3*L)]
  simp only [roll_old]
  rw [ev_cov_hist,V.diffMW]

def dirQ (V : Standard C) (L : ℕ) (x : Path) := V.q x * direction V.U.s L x
theorem dirQ_loc (L) : LocalAt (L+C.mem) (V.dirQ L) := by
  intro x y h
  rw [dirQ,dirQ,(V.q_loc.up (show C.mem ≤ L+C.mem by omega)) _ _ h,V.dir_loc _ _ _ h]

theorem dirQ_abs (L x) : |V.dirQ L x| ≤ V.q x := by
  rw [dirQ,abs_mul,abs_of_nonneg (V.qnn _)]
  exact mul_le_of_le_one_right (V.qnn _) (sign_bound _)

theorem dirQ_sign (L x) :
    roll V.U.s L x * V.dirQ L x = |roll V.U.s L x| * V.q x := by
  change roll V.U.s L x * (V.q x * signo (roll V.U.s L x)) = _
  generalize roll V.U.s L x = t
  unfold signo
  split
  next h => rw [abs_of_neg h]; ring
  next h =>
    split
    next he => simp [he]
    next => rw [abs_of_nonneg (le_of_not_gt h)]; ring

theorem roll_abs (n k) (hk : C.mem+n ≤ k) :
    ev C.Q k (fun x => |roll V.U.s n x|) ≤ Real.sqrt n := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  exact ((ev C.Q k).abs_cs _).trans_eq (V.unit_roll _ _ hk).2

theorem burn_gain :
    ∃ (a : ℕ) (B : ℝ), 0 ≤ B ∧ (∀ x, V.q x ≤ B) ∧
      (∀ x, |runP C a x V.q - 1| ≤ 1/1000) ∧
      ∀ L, Osc (projP C (L+a) (V.dirQ L)) (1/1000) := by
  obtain ⟨B,hB,hb⟩ := loc_bound V.q_loc
  obtain ⟨k,hk⟩ := old_burn C (show 0 < (1/1000)/(2*B+1) by positivity)
  let a := k+C.mem
  have hu : (1/1000)/(2*B+1)*(2*B) ≤ 1/1000 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨a,B,hB,fun x => (le_abs_self _).trans (hb x),?_,?_⟩
  · have ho : Osc V.q (2*B) :=
      fun x y => (abs_sub _ _).trans (by linarith [hb x,hb y])
    have h1 := hk _ a le_rfl V.q _ V.q_loc ho
    have he : ev C.Q C.mem (fun x => runP C a x V.q) = 1 :=
      (ev_run' C le_rfl _ _).symm.trans ((ev_loc C.inv (by omega) V.q_loc).trans V.unit)
    intro x
    nth_rw 1 [← he]
    rw [← (ev C.Q C.mem).const (runP C a x V.q),← Mean.sub]
    exact Mean.bound _ fun y => (h1 x y).trans hu
  · intro L
    have h1 (x) := (V.dirQ_abs L x).trans ((le_abs_self _).trans (hb x))
    have ho : Osc (V.dirQ L) (2*B) :=
      fun x y => (abs_sub _ _).trans (by linarith [h1 x,h1 y])
    exact fun x y => (hk _ _ (show k+(L+C.mem) ≤ L+a by unfold a; omega) _ _
      (V.dirQ_loc L) ho x y).trans hu


theorem gain_q (a : ℕ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, V.q x ≤ B)
    (ha : ∀ x, |runP C a x V.q - 1| ≤ 1/1000)
    {L n : ℕ} (hL : a ≤ L) (hn : C.mem + L ≤ n) :
    ev C.Q n (fun x => |roll V.U.s L x|) ≤
      ev C.Q n (fun x => |roll V.U.s L x| * V.q x) +
      (B+1)*Real.sqrt a + (1/1000)*Real.sqrt L := by
  let u := V.U.s
  let i := n-a
  let m := L-a
  have hi : C.mem+m ≤ i := by unfold m i; omega
  have hia : i+a = n := by unfold i; omega
  let E := ev C.Q n
  let G := ev C.Q i
  let f := fun x => |roll u m x|
  have h1 (x) : |roll u L x| ≤ |roll u L x| * V.q x +
      (B+1)*|roll u a x| + (f (shift a x) - f (shift a x) * V.q x) := by
    have he : roll u L x = roll u a x + roll u m (shift a x) := by
      rw [← roll_split,show a+m = L by unfold m; omega]
    have h2 : |roll u L x| ≤ |roll u a x| + f (shift a x) :=
      by rw [he]; exact abs_add_le _ _
    have h3 : f (shift a x) ≤ |roll u L x| + |roll u a x| := by
      unfold f
      rw [show roll u m (shift a x) = roll u L x - roll u a x by linarith]
      exact abs_sub _ _
    linarith [mul_le_mul_of_nonneg_right h3 (V.qnn x),
      mul_le_mul_of_nonneg_right (hb x) (abs_nonneg (roll u a x))]
  have h4 := E.mono h1
  rw [Mean.add,Mean.add,Mean.mul,Mean.sub] at h4
  have h5 : E (fun x => f (shift a x)) = G f := by
    unfold E G; rw [← hia,ev_shift]
  have h6 : E (fun x => f (shift a x) * V.q x) = G (fun x => f x * runP C a x V.q) := by
    unfold E G; rw [← hia,ev_run C (show C.mem ≤ i by omega)]
  have h7 : G f - G (fun x => f x * runP C a x V.q) ≤ 1/1000 * Real.sqrt L := by
    rw [← Mean.sub]
    have h8 (x) : f x - f x * runP C a x V.q ≤ 1/1000 * f x := by
      have hx : 0 ≤ f x := abs_nonneg _
      nlinarith [(abs_le.mp (ha x)).1]
    refine (G.mono h8).trans ?_
    rw [Mean.mul]
    have hm : Real.sqrt m ≤ Real.sqrt L := Real.sqrt_le_sqrt (by exact_mod_cast
      (show m ≤ L by unfold m; omega))
    exact mul_le_mul_of_nonneg_left ((V.roll_abs m i hi).trans hm) (by norm_num)
  rw [h5,h6] at h4
  exact h4.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (V.roll_abs a n (by omega)) (by positivity))) h7)

theorem gain_extra (a : ℕ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, V.q x ≤ B)
    {L n : ℕ} (ho : Osc (projP C (L+a) (V.dirQ L)) (1/1000))
    (hn : L+a ≤ n) (hu : n ≤ 4*L) :
    let k := L+C.mem+n
    ev C.Q k (fun x => |roll V.U.s L x| * V.q x) ≤
      ev C.Q k (fun x => roll V.U.s n x * V.dirQ L x) +
      B*Real.sqrt a + (1/1000)*(2*Real.sqrt L) := by
  intro k
  let u := V.U.s
  let m := n-(L+a)
  let i := L+C.mem+m
  let E := ev C.Q k
  let G := ev C.Q i
  let f := V.dirQ L
  have hi : C.mem+m ≤ i := by unfold i; omega
  have he : i+(L+a) = k := by unfold i k m; omega
  have h1 : |E (fun x => roll u m (shift (L+a) x) * f x)| ≤ 1/1000*(2*Real.sqrt L) := by
    unfold E
    rw [← he,ev_run C (show C.mem ≤ i by omega)]
    have hz : G (roll u m) = 0 := (V.unit_roll m i hi).1
    have hm : G (fun x => roll u m x ^ 2) ≤ (2*Real.sqrt L)^2 := by
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      refine (V.unit_roll m i hi).2.trans_le ?_
      norm_num
      exact_mod_cast (show m ≤ 4*L by unfold m; omega)
    have hc := cov_osc G (roll u m) _ (by positivity : 0 ≤ 2*Real.sqrt L) (by norm_num) hm ho
    rw [Mean.cov,hz,zero_mul,sub_zero,mul_comm] at hc
    exact hc
  have h2 : E (fun x => |roll u a (shift L x)|) ≤ Real.sqrt a := by
    have hx := ev_shift C.Q (C.mem+n) L (fun x => |roll u a x|)
    rw [show C.mem+n+L = k by unfold k; omega] at hx
    exact hx.trans_le (V.roll_abs _ _ (by omega))
  have h3 (x) : |roll u L x| * V.q x ≤ roll u n x * f x +
      B * |roll u a (shift L x)| - roll u m (shift (L+a) x) * f x := by
    have heq : roll u n x = roll u L x + roll u a (shift L x) +
        roll u m (shift (L+a) x) := by
      rw [← roll_split,← roll_split,show L+a+m = n by unfold m; omega]
    have hd : roll u L x * f x = |roll u L x| * V.q x := V.dirQ_sign _ _
    have hh : -(roll u a (shift L x) * f x) ≤ B * |roll u a (shift L x)| := by
      apply le_trans (neg_le_abs _)
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right ((V.dirQ_abs L x).trans (hb x)) (abs_nonneg _)
    rw [heq]
    linarith
  have h4 := E.mono h3
  rw [Mean.sub,Mean.add,Mean.mul] at h4
  refine h4.trans ?_
  change E (fun x => roll u n x * f x) + B * E (fun x => |roll u a (shift L x)|) -
    E (fun x => roll u m (shift (L+a) x) * f x) ≤ E (fun x => roll u n x * f x) + _ + _
  linarith [mul_le_mul_of_nonneg_left h2 hB,abs_le.mp h1]


def gainGoal (V : Standard C) (L : ℕ) :=
  (∫ x, |testScore V.U L x| ∂(C.Q : Measure Path)) ≤
    (∑ j ∈ Finset.range 4, oldLag V.U L j) + 1/100

theorem old_gain : ∀ᶠ L : ℕ in atTop, V.gainGoal L := by
  obtain ⟨a,B,hB,hb,ha,ho⟩ := V.burn_gain
  filter_upwards [eventually_ge_atTop a,eventually_gt_atTop 0,
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1000*(2*B+1)*Real.sqrt a))] with L hL hp hbig
  let z := ∫ x, |testScore V.U L x| ∂(C.Q : Measure Path)
  have hf : LocalAt (C.mem+L) (fun x => |roll V.U.s L x|) := by
    rw [Nat.add_comm]; exact fun x y h => congrArg abs (roll_loc V.loc L _ _ h)
  have hz : z = ev C.Q (C.mem+L) (fun x => |roll V.U.s L x|) / Real.sqrt L := by
    unfold z
    rw [V.test_moment L abs]
    simp only [abs_div,abs_of_nonneg (Real.sqrt_nonneg L)]
    simp only [div_eq_mul_inv,Mean.mul']
    rw [ev_loc C.inv (show C.mem+L ≤ L+C.mem+L by omega) hf]
  have hi (n) (hn : 3*L ≤ n) (hu : n ≤ 4*L) :
      z - 1/100 ≤ V.jointMW L (n+1) - V.jointMW L n := by
    have h1 := V.gain_q a B hB hb ha hL (show C.mem+L ≤ L+C.mem+n by omega)
    have h2 := V.gain_extra a B hB hb (ho L) (show L+a ≤ n by omega) hu
    dsimp only at h2
    rw [ev_loc C.inv (show C.mem+L ≤ L+C.mem+n by omega) hf] at h1
    have he : ev C.Q (L+C.mem+n) (fun x => roll V.U.s n x * V.w L x) =
        ev C.Q (L+C.mem+n) (fun x => roll V.U.s n x * V.dirQ L x) / Real.sqrt L := by
      simp only [w,dirQ,div_eq_mul_inv,← mul_assoc,Mean.mul']
    rw [hz,growMW,add_sub_cancel_left,he]
    have hr : 0 < Real.sqrt L := by positivity
    rw [div_sub' hr.ne',div_le_div_iff_of_pos_right hr]
    change 1000*(2*B+1)*Real.sqrt a ≤ Real.sqrt L at hbig
    linarith
  have hj (k : ℕ) (hk : k ≤ L) :
      k * (z-1/100) ≤ V.jointMW L (3*L+k) - V.jointMW L (3*L) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← Nat.add_assoc]
      linarith [ih (by omega),hi (3*L+k) (by omega) (by omega)]
  have ht := hj L le_rfl
  rw [gainGoal,V.sum_oldLag,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  rw [Nat.add_comm L (3*L),mul_comm]
  exact ht
end Standard

/- A bounded product test for comparing the first four lags. -/
def truncR (R t : ℝ) := max (-R) (min R t)

theorem truncBound {R} (h : 0 ≤ R) (t) : |truncR R t| ≤ R := by
  rw [abs_le,truncR]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem truncErr {R} (h : 0 ≤ R) (t : ℝ) :
    |t - truncR R t| ≤ max (|t| - R) 0 := by
  unfold truncR
  rcases le_total R t with ht|ht
  · rw [min_eq_left ht,max_eq_right (by linarith : -R ≤ R),abs_of_nonneg (sub_nonneg.mpr ht),
      abs_of_nonneg (h.trans ht)]
    exact le_max_left _ _
  rw [min_eq_right ht]
  rcases le_total (-R) t with he|he
  · rw [max_eq_right he,sub_self,abs_zero]
    exact le_max_right _ _
  rw [max_eq_left he,abs_of_nonpos (by linarith : t - -R ≤ 0),
    abs_of_nonpos (by linarith : t ≤ 0)]
  linarith [le_max_left (-t-R) (0:ℝ)]

theorem truncProd {R} (h : 0 ≤ R) (s t : ℝ) :
    |(s - truncR (1000*R) s) * truncR R t| ≤ (1/1000)*s^2 := by
  rw [abs_mul]
  apply le_trans (mul_le_mul (truncErr (by positivity : 0 ≤ 1000*R) s) (truncBound h t)
    (abs_nonneg _) (le_max_right _ _))
  rcases le_total (|s| - 1000*R) 0 with hs|hs
  · rw [max_eq_right hs,zero_mul]; positivity
  rw [max_eq_left hs]
  nlinarith [sq_abs s, mul_le_mul_of_nonneg_left hs (abs_nonneg s)]

def truncTest (L : ℕ) (f g : Path → ℝ) (x : Path) :=
  truncR (1000*Real.sqrt L) (f x) * truncR (Real.sqrt L) (g x)

theorem trunc_mean (E : Mean Path) (L : ℕ) (f g : Path → ℝ)
    (h1 : E (fun x => f x ^ 2) ≤ 9*L)
    (h2 : E (fun x => (g x - truncR (Real.sqrt L) (g x))^2) ≤ (L:ℝ)/1000000000000) :
    |E (fun x => f x * g x) - E (truncTest L f g)| ≤
      3/1000000*L + (1/1000)*E (fun x => f x ^ 2) := by
  have h3 : E (fun x => f x ^ 2) ≤ (3*Real.sqrt L)^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have h4 : E (fun x => (g x - truncR (Real.sqrt L) (g x))^2) ≤
      (Real.sqrt L / 1000000)^2 := by
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    linarith
  have h5 := E.prod f (fun x => g x - truncR (Real.sqrt L) (g x))
    (by positivity) (by positivity) h3 h4
  rw [← E.sub]
  have he (x) : f x * g x - truncTest L f g x =
      f x * (g x - truncR (Real.sqrt L) (g x)) +
      (f x - truncR (1000 * Real.sqrt L) (f x)) * truncR (Real.sqrt L) (g x) := by
    unfold truncTest; ring
  simp_rw [he]
  rw [Mean.add]
  refine (abs_add_le _ _).trans (add_le_add (h5.trans_eq ?_) ?_)
  · linear_combination 3/1000000 * Real.sq_sqrt (Nat.cast_nonneg L)
  · exact (E.abs_le_avg _).trans ((E.mono (fun x => truncProd (Real.sqrt_nonneg L) (f x) (g x))).trans_eq
      (E.mul _ _))

namespace Standard
variable {V : Standard C} {L : ℕ}
theorem Stable.trunc2 (h : V.Stable D) (hD : D.mem ≤ L+C.mem)
    (hl : 0 < L) (hs : 100000000000000 * V.F^2 ≤ L) (n : ℕ) (hn : L+C.mem+L ≤ n) :
    ev D.Q n (fun x => (acc (V.w L) L x -
      truncR (Real.sqrt L) (acc (V.w L) L x))^2) ≤ (L:ℝ)/1000000000000 := by
  have hp : 0 < Real.sqrt L := by positivity
  have h1 (x) : (acc (V.w L) L x - truncR (Real.sqrt L) (acc (V.w L) L x))^2 ≤
      (acc V.q L x - L)^2 * (L:ℝ)⁻¹ := by
    have hb : |acc (V.w L) L x| - Real.sqrt L ≤ (acc V.q L x - L)/Real.sqrt L := by
      rw [sub_div,show (L:ℝ)/Real.sqrt L = Real.sqrt L from
        (div_eq_iff hp.ne').mpr (by rw [← sq,Real.sq_sqrt (Nat.cast_nonneg L)])]
      exact sub_le_sub (V.acc_abs L L x) le_rfl
    have he : ((acc V.q L x - L)/Real.sqrt L)^2 = (acc V.q L x - L)^2 * (L:ℝ)⁻¹ := by
      rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_eq_mul_inv]
    rw [← he]
    apply sq_le_sq.mpr
    exact (truncErr hp.le _).trans (max_le (hb.trans (le_abs_self _)) (abs_nonneg _))
  have ha := acc_loc (V.q_loc.up h.1) L
  have hf : LocalAt (D.mem+L) (fun x => (acc V.q L x - L)^2) :=
    fun x y e => congrArg (fun z : ℝ => (z-L)^2) (ha x y e)
  refine ((ev D.Q n).mono h1).trans ?_
  rw [Mean.mul',ev_loc D.inv (show D.mem+L ≤ n by omega) hf,← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  linarith [h.dev L hl hs]



theorem Good.compare (h : V.Good d L D) (k : ℕ) (hk : k < 4) :
    |V.pair D L k (roll (innovation V.U d L) L) / L - oldLag V.U L k| ≤ 1/100 := by
  let n := L+C.mem+L+k*L
  let E := ev D.Q n
  let G := ev C.Q n
  let f := fun x => roll V.U.s L (shift (k*L) x)
  let g := acc (V.w L) L
  let u := fun x => g (shift (k*L) x)
  let m := fun x => roll (innovation V.U d L) L (shift (k*L) x)
  let r := Real.sqrt L
  have hL := h.pos
  have hn : L+C.mem+L ≤ n := by unfold n; omega
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hh : n ≤ 6*L := by
    have hi := Nat.mul_le_mul_right L (show k ≤ 3 by omega)
    have h1 := h.length
    unfold n; omega
  have em : E m = 0 := (ev_shift D.Q _ _ _).trans h.m2.1
  have gf : G f = 0 := (ev_shift C.Q _ _ _).trans (V.unit_roll L (L+C.mem+L) (by omega)).1
  have hg := acc_loc (V.w_loc L) L
  have h2 : LocalAt (L+C.mem+L) (fun x => g x ^ 2) :=
    fun x y e => congrArg (· ^ 2) (hg _ _ e)
  have eg : E (fun x => g x ^ 2) ≤ 4*L := (ev_loc D.inv hn h2).trans_le h.w2
  have eu : E (fun x => u x ^ 2) ≤ 4*L :=
    (ev_shift D.Q _ _ (fun x => g x ^ 2)).trans_le h.w2
  have em2 : E (fun x => m x ^ 2) ≤ 2*L := (ev_shift D.Q _ _
    (fun x => roll (innovation V.U d L) L x ^ 2)).trans_le h.m2.2
  have gf2 : G (fun x => f x ^ 2) = L :=
    (ev_shift C.Q _ _ (fun x => roll V.U.s L x ^ 2)).trans
      (V.unit_roll L (L+C.mem+L) (by omega)).2
  have eqm (x) : m x = f x + (2*d)*u x := V.roll_in d L L _
  have hd := h.hd
  have hu := h.hu
  have ef : E (fun x => f x ^ 2) ≤ 5*L := by
    have ha (x) : f x ^ 2 ≤ 2 * m x ^ 2 + (1/4) * u x ^ 2 := by
      have hb : (2*d)^2 ≤ 1/8 := by nlinarith
      rw [eqm]
      nlinarith [sq_nonneg (f x + 4*d*u x),mul_le_mul_of_nonneg_right hb (sq_nonneg (u x))]
    have hb := E.mono ha
    rw [Mean.add,Mean.mul,Mean.mul] at hb
    linarith
  have hmul : |E (fun x => u x * g x)| ≤ 4*L := by
    have he : 4*(L:ℝ) = (2*Real.sqrt L)^2 := by
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    have h1 := E.prod u g (by positivity) (by positivity) (eu.trans_eq he) (eg.trans_eq he)
    rw [← sq,← he] at h1
    exact h1
  have hmg : |E (fun x => m x * g x) - E (fun x => f x * g x)| ≤ (1/1000000)*L := by
    have he (x) : m x * g x = f x * g x + (2*d)*(u x*g x) := by rw [eqm]; ring
    simp_rw [he]
    rw [Mean.add,Mean.mul,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < 2*d)]
    nlinarith [mul_le_mul_of_nonneg_left hmul hd.le,mul_le_mul_of_nonneg_right hu hl.le]
  have hD := trunc_mean E L f g (by linarith)
    (h.st.trunc2 h.tilt.1.le hL h.large n hn)
  have hC := trunc_mean G L f g (by linarith)
    (V.stable_old.trunc2 (by omega) hL h.large n hn)
  have hnear : |E (truncTest L f g) - G (truncTest L f g)| ≤ 1/1000000 * (1000*L) := by
    apply h.mix.compare n hh
    · have hf : LocalAt n f := (loc_shift (roll_loc V.loc L) (k*L)).up (by unfold n; omega)
      intro x y he
      rw [truncTest,truncTest,hf _ _ he, (show LocalAt n g from hg.up hn) x y he]
    · intro x
      rw [truncTest,abs_mul]
      have hp : 0 ≤ 1000*Real.sqrt L := by positivity
      refine (mul_le_mul (truncBound hp _) (truncBound (Real.sqrt_nonneg L) _)
        (abs_nonneg _) hp).trans_eq ?_
      rw [mul_assoc,← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [V.pair_old,← sub_div,abs_div,abs_of_pos hl,div_le_iff₀ hl]
  change |E.cov m g - G.cov f g| ≤ _
  rw [Mean.cov,Mean.cov,em,gf,zero_mul,zero_mul,sub_zero,sub_zero,abs_le]
  constructor <;> linarith [abs_le.mp hmg,abs_le.mp hD,abs_le.mp hC,abs_le.mp hnear]

end Standard


namespace Standard
variable {V : Standard C} {L : ℕ}

theorem Good.tests (h : V.Good d L D)
    (hl : (2*V.U.G)^2 ≤ C.v*T) (ht : 1 ≤ T) (hs : 100000000000000*V.F^2 ≤ T)
    (hf : (∫ x, testScore V.U L x ^ 4 ∂(C.Q : Measure Path)) ≤ 31/10)
    (hg : V.gainGoal L) :
    Nonempty (LocalTests C D V.U d T L) := by
  have hp : (0:ℝ) < L := by exact_mod_cast h.pos
  let m := roll (innovation V.U d L) L
  let w := acc (V.w L) L
  refine ⟨{
    large := hl
    predicts := h.tilt.predicts
    second := h.second
    partialW := fun n hn hn' => h.tilt.partialW h.st n (ht.trans hn)
      (hs.trans (by exact_mod_cast hn)) hn'
    remainder := h.tilt.remainder h.st h.pos h.large
    ζ := fun j => V.pair D L (j+1) w / L
    γ := fun j => V.pair D L j m / L
    ww := ?_
    mw := ?_
    ζsmall := ?_
    ζtail := ?_
    tail := ?_
    normalized := V.unit_test h.pos
    fourth := hf
    compare := h.compare
    old_gain := hg }⟩
  · intro j k hj
    rw [V.ww _ _ _ _ hj.le,show k-1-j+1 = k-j by omega,mul_div_cancel₀ _ hp.ne']
  · intro j k hj
    rw [V.mw _ _ _ _ _ hj,mul_div_cancel₀ _ hp.ne']
  · intro j _
    rw [div_le_iff₀ hp]
    exact (le_abs_self _).trans (h.ww_small _)
  · intro j hj
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ (L:ℝ),
      show (j-3)/3+1 = (j+1-1)/3 by omega]
    exact h.lag _ (by omega) w h.w2
  · intro j hj
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ (L:ℝ),
      show (j-4)/3+1 = (j-1)/3 by omega]
    exact h.lag _ (by omega) m (h.m2.2.trans (by linarith))
end Standard

theorem feedback_trials (C : Chain) (d : ℝ) (t : ℕ) (hd : 0 < d) (hu : d ≤ 1/100000000) :
    Nonempty (Feedback C d t) := by
  obtain ⟨V⟩ := standardize C
  obtain ⟨T,ht,h1,hg,hs⟩ := ((eventually_ge_atTop t).and
    ((eventually_ge_atTop 1).and ((tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((2*V.U.G)^2/C.v))).and
        (tendsto_natCast_atTop_atTop.eventually
          (eventually_ge_atTop (100000000000000 * V.F^2)))))).exists
  have hl : (2*V.U.G)^2 ≤ C.v*T := by
    rw [mul_comm C.v]
    exact (div_le_iff₀ C.vpos).mp hg
  have he (j : ℕ) : ∃ L : ℕ, ∃ D : Chain, j+1 ≤ L ∧
      2 * (C.mem:ℝ) + V.F ≤ 2*L ∧ V.Tilt d L D ∧ Nonempty (LocalTests C D V.U d T L) := by
    obtain ⟨L,hj,hL,hD,h4,ha⟩ := ((eventually_ge_atTop (j+1)).and
      ((tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop ((C.mem:ℝ)+V.F))).and
        ((V.good hd hu).and (V.fourth_test.and V.old_gain)))).exists
    obtain ⟨D,h⟩ := hD
    refine ⟨L,D,hj,?_,h.tilt,h.tests hl h1 hs h4 ha⟩
    change (C.mem:ℝ)+V.F ≤ L at hL
    linarith [V.hF]
  choose L D h using he
  exact ⟨⟨T,ht,V.H,V.F,V.hF,V.bounds,V.U,V.centered,V.poisson,L,
    fun j => (h j).1,fun j => (h j).2.1,D,fun j => (h j).2.2.1.1,
    fun j => (h j).2.2.1.2,fun j => Classical.choice (h j).2.2.2⟩⟩

/-! ## Selection of a single successful trial -/

/-- Sufficient local hypotheses on a sequence of perturbations of a fixed chain. -/
structure Perturbations (C : Chain) (d : ℝ) (t : ℕ) where
  D : ℕ → Chain
  cut : ℕ
  valid : t ≤ cut
  F : ℝ
  hF : 0 ≤ F
  b : ℕ → ℝ
  bpos : ∀ j, 0 ≤ b j
  vanishes : Tendsto b atTop (nhds 0)
  size : ∀ j, b j * (2 * ((D j).mem : ℝ) + F) ≤ (4*d)^2
  control : ∀ j, Control C (D j) (b j) F
  long : ∀ j n : ℕ, cut ≤ n → rate (D j).Q n ≤ 16 * C.v
  drop : ∀ j, (D j).v ≤ (1-d) * C.v

theorem perturbations (C : Chain) (d : ℝ) (t : ℕ) (hd : 0 < d) (hu : d ≤ 1/100000000) :
    Nonempty (Perturbations C d t) := by
  obtain ⟨V⟩ := feedback_trials C d t hd hu
  let E := fun j => Classical.choice ((Classical.choice ((V.estimates j).toTests
    (innovation_center V.U d (V.L j) (V.D j) V.centered (V.transition j)))).toBlocks
    (lt_of_lt_of_le (Nat.succ_pos _) (V.lengths j)) hu)
  refine ⟨{
    D := V.D
    cut := V.cut
    valid := V.valid
    F := V.F
    hF := V.hF
    b := fun j => (2*d / Real.sqrt (V.L j))^2
    bpos := fun _ => sq_nonneg _
    vanishes := ?_
    size := ?_
    control := fun j => Classical.choice (control_of_tilt C (V.D j) _ V.F V.H V.U.s
      (change V.U.s d (V.L j)) V.bounds V.poisson (V.transition j) (change_sq V.U.s d (V.L j)))
    long := fun j => long_bound (E j) hd hu
    drop := fun j => asymptotic_drop (E j) hd hu }⟩
  · have hl : Tendsto V.L atTop atTop :=
      tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (V.lengths j)) tendsto_id
    have he := ((tendsto_const_nhds (x := 2*d)).div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hl))).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at he
    exact he
  · intro j
    have hl : 0 < V.L j := lt_of_lt_of_le (Nat.succ_pos _) (V.lengths j)
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), V.order]
    push_cast
    field_simp
    linarith [V.size j]


/-- The two conditional word tests only use the old and new memory lengths. -/
structure Trial (C : Chain) (d η : ℝ) (t : ℕ) where
  new : Chain
  cut : ℕ
  valid : t ≤ cut
  close : |freq new.Q - freq C.Q| ≤ η
  short : ∀ n : ℕ, n ≤ cut → rate new.Q n ≤ rate C.Q n + η
  long : ∀ n : ℕ, cut ≤ n → rate new.Q n ≤ 16 * C.v
  drop : new.v ≤ (1-d) * C.v
  near : ∀ x, H2 (new.K x) (C.K x) C.mem ≤ (d^2)^2
  far : ∀ x, H2 (new.K x) (C.K x) new.mem ≤ (4*d)^2

theorem kernel_trial (C : Chain) (d η : ℝ) (t : ℕ)
    (hd : 0 < d) (hu : d ≤ 1/100000000) (hη : 0 < η) :
    Nonempty (Trial C d η t) := by
  obtain ⟨R⟩ := perturbations C d t hd hu
  have hs : ∀ᶠ j in atTop, Real.sqrt (R.b j * (1+R.F)) * R.F ≤ 1 := by
    have ht := ((R.vanishes.mul_const (1+R.F)).sqrt).mul_const R.F
    rw [zero_mul, Real.sqrt_zero, zero_mul] at ht
    exact ht.eventually (ge_mem_nhds zero_lt_one)
  have he (n) : ∃ b : ℕ → ℝ, Tendsto b atTop (nhds 0) ∧
      ∀ j x, H2 ((R.D j).K x) (C.K x) n ≤ b j := by
    let b := fun j => if Real.sqrt (R.b j * (1+R.F)) * R.F ≤ 1 then
      R.b j * (2 * (n : ℝ) + R.F) else 2
    refine ⟨b, ?_, ?_⟩
    · have ht := R.vanishes.mul_const (2 * (n : ℝ) + R.F)
      rw [zero_mul] at ht
      exact ht.congr' (hs.mono fun j hj => (if_pos hj).symm)
    · intro j x
      unfold b
      split
      · rename_i hj
        exact controlled_path C _ (R.control j) (R.bpos j) R.hF hj x n
      · exact H2_le _ _ _
  have hw (n : ℕ) (w : Fin n → Bool) :
      Tendsto (fun j => weight (R.D j).Q w) atTop (nhds (weight C.Q w)) :=
    stationary_continuity C R.D he _ (cell_cylinder w)
  have hm : Tendsto (fun j => freq (R.D j).Q) atTop (nhds (freq C.Q)) :=
    projection_limit hw 1 (fun w => if w 0 then 1 else 0)
  have hr : ∀ᶠ j in atTop, ∀ n ∈ Finset.range (R.cut+1),
      rate (R.D j).Q n ≤ rate C.Q n + η := by
    refine (Finset.eventually_all _).mpr fun n _ => ?_
    exact (projection_rate hw n).eventually (ge_mem_nhds (by linarith))
  have ht := R.vanishes.mul_const (2 * (C.mem : ℝ) + R.F)
  rw [zero_mul] at ht
  obtain ⟨j,hj,hclose,hshort,hnear⟩ := (hs.and (((Metric.tendsto_nhds.mp hm) η hη).and
    (hr.and (ht.eventually (ge_mem_nhds (show 0 < (d^2)^2 by positivity)))))).exists
  rw [Real.dist_eq] at hclose
  have hp := controlled_path C _ (R.control j) (R.bpos j) R.hF hj
  exact ⟨⟨R.D j, R.cut, R.valid, hclose.le, fun n hn =>
    hshort n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)), R.long j, R.drop j,
    fun x => (hp x C.mem).trans hnear, fun x => (hp x _).trans (R.size j)⟩⟩


/-- A single change of positive finite-memory kernel. All path discrepancy tests
use the squared Hellinger distance with no factor of one half. -/
structure Advance (C : Chain) (d η : ℝ) (t : ℕ) where
  new : Chain
  cut : ℕ
  valid : t ≤ cut
  close : |freq new.Q - freq C.Q| ≤ η
  short : ∀ n : ℕ, n ≤ cut → rate new.Q n ≤ rate C.Q n + η
  long : ∀ n : ℕ, cut ≤ n → rate new.Q n ≤ 16 * C.v
  drop : new.v ≤ (1-d) * C.v
  comparison : ∀ x y n, energy new x y n ≤ energy C x y n + 4096 * d^2

/-- The remaining perturbation problem for one fixed chain. -/
theorem improve (C : Chain) (d η : ℝ) (t : ℕ)
    (hd : 0 < d) (hu : d ≤ 1/100000000) (hη : 0 < η) :
    Nonempty (Advance C d η t) := by
  obtain ⟨S⟩ := kernel_trial C d η t hd hu hη
  exact ⟨⟨S.new,S.cut,S.valid,S.close,S.short,S.long,S.drop,
    improve_comparison C S.new d hd (by linarith) S.near S.far⟩⟩

def stepSize (i j : ℕ) := (a i / 100000000) * (1 / ((j : ℝ) + 1))
def tolerance (r j : ℕ) := a j / (8 * ((r : ℝ)^2 + 1))
def reserve (i j : ℕ) := (a i ^ 2 / 64) / ((j : ℝ) + 1)

theorem a_le (i : ℕ) : a i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem steps_diverge (i : ℕ) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, stepSize i j) atTop atTop := by
  simp only [stepSize, ← Finset.mul_sum]
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (by have := a_pos i; positivity)

theorem step_bounds (i j : ℕ) : 0 < stepSize i j ∧ stepSize i j ≤ 1/100000000 := by
  have := a_pos i
  unfold stepSize
  refine ⟨by positivity, ?_⟩
  have h : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
  exact (mul_le_of_le_one_right (by positivity) h).trans
    (div_le_div_of_nonneg_right (a_le i) (by norm_num))

theorem reserve_zero (i : ℕ) : Tendsto (reserve i) atTop (nhds 0) := by
  have ht : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop ht

theorem step_cost (i j : ℕ) :
    4096 * stepSize i j ^ 2 + reserve i (j+1) ≤ reserve i j := by
  unfold stepSize reserve
  push_cast
  field_simp
  nlinarith [sq_nonneg (a i), mul_nonneg (sq_nonneg (a i)) (Nat.cast_nonneg (α := ℝ) j)]

theorem first_cost (i : ℕ) : 2 * Real.sqrt (reserve i 0) ≤ a i / 2 := by
  unfold reserve
  simp only [Nat.cast_zero, zero_add, div_one]
  have := a_pos i
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq this.le, show Real.sqrt 64 = 8 by
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  linarith


/-! ## Independent starting kernel -/

def iid (p : unitInterval) : Law :=
  ⟨Measure.infinitePi fun _ : ℕ => bernoulliMeasure true false p, by infer_instance⟩

def readBit (i : ℕ) (x : Path) := x i

theorem iid_indep (p : unitInterval) : iIndepFun readBit (iid p : Measure Path) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => bernoulliMeasure true false p)
    (X := fun _ x => x) (fun _ => measurable_id)

theorem iid_eval (p : unitInterval) (j : ℕ) : MeasurePreserving (readBit j)
    (iid p : Measure Path) (bernoulliMeasure true false p) :=
  measurePreserving_eval_infinitePi _ j

theorem iid_shift (p : unitInterval) (n : ℕ) :
    (iid p : Measure Path).map (shift n) = (iid p : Measure Path) := by
  have hi := (iid_indep p).precomp (g := fun j => n+j) (fun a b h => Nat.add_left_cancel h)
  have hm (j : ℕ) : Measurable (readBit (n+j)) := measurable_pi_apply _
  have he := hi.map_fun_eq_infinitePi_map hm
  simp_rw [fun j => (iid_eval p (n+j)).map_eq] at he
  exact he

theorem iid_split (p : unitInterval) (n : ℕ) : IndepFun (word n) (back n) (iid p : Measure Path) := by
  let M := fun j => MeasurableSpace.comap (readBit j) inferInstance
  let S := Set.Iio n
  let T := Set.Ici n
  have hst : Disjoint S T := Set.disjoint_left.mpr fun j (hj : j < n) (h : n ≤ j) => (not_lt.mpr h) hj
  have h := indep_iSup_of_disjoint (m := M) (fun j =>
    (show Measurable (readBit j) from measurable_pi_apply _).comap_le) (iid_indep p).iIndep hst
  have hs : Measurable[⨆ j ∈ S, M j] (word n) := by
    refine @measurable_pi_lambda Path (Fin n) (fun _ => Bool) (⨆ j ∈ S, M j) _ (word n) (fun j => ?_)
    exact @Measurable.of_comap_le Path Bool (⨆ j ∈ S, M j) _ (readBit j.val) (le_iSup_of_le j.val (le_iSup_of_le (show j.val ∈ S from j.isLt) le_rfl))
  have ht : Measurable[⨆ j ∈ T, M j] (back n) := by
    refine @measurable_pi_lambda Path ℕ (fun _ => Bool) (⨆ j ∈ T, M j) _ (back n) (fun j => ?_)
    exact @Measurable.of_comap_le Path Bool (⨆ j ∈ T, M j) _ (readBit (n+j)) (le_iSup_of_le (n+j) (le_iSup_of_le (show n+j ∈ T from Nat.le_add_right _ _) le_rfl))
  rw [IndepFun_iff]
  exact fun A B ha hb => (Indep_iff _ _ _).mp h A B (hs.comap_le _ ha) (ht.comap_le _ hb)

theorem iid_factor (p : unitInterval) (n : ℕ) (A : Set (Fin n → Bool))
    (B : Set Path) (hb : MeasurableSet B) :
    (iid p : Measure Path).real (word n ⁻¹' A ∩ back n ⁻¹' B) =
      (iid p : Measure Path).real (word n ⁻¹' A) * (iid p : Measure Path).real B := by
  have hp : MeasurePreserving (back n) (iid p : Measure Path) (iid p : Measure Path) :=
    ⟨back_meas n, iid_shift p n⟩
  simp only [measureReal_def]
  rw [(iid_split p n).measure_inter_preimage_eq_mul _ _ (Set.toFinite A).measurableSet hb,
    ENNReal.toReal_mul, hp.measure_preimage hb.nullMeasurableSet]


theorem iid_positive (p : unitInterval) (hp : 0 < (p : ℝ)) (hl : (p : ℝ) < 1)
    (n : ℕ) (w : Fin n → Bool) : 0 < weight (iid p) w := by
  let v (i : ℕ) : Bool := if hi : i < n then w ⟨i,hi⟩ else false
  let t (i : ℕ) : Set Bool := {v i}
  have he : cell w = (↑(Finset.range n) : Set ℕ).pi t := by
    ext x
    change word n x = w ↔ _
    constructor
    · intro hx j hj
      have h := Finset.mem_range.mp hj
      change x j = v j
      rw [show v j = w ⟨j,h⟩ by simp [v,h]]
      exact congrFun hx ⟨j,h⟩
    · intro hx
      funext j
      have hj : x j.val = v j.val := hx j.val (Finset.mem_range.mpr j.isLt)
      simpa only [word, v, dif_pos j.isLt] using hj
  change 0 < (Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false p) (cell w)).toReal
  rw [he, Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton (v j)), ENNReal.toReal_prod]
  apply Finset.prod_pos
  intro i hi
  change 0 < (bernoulliMeasure true false p).real {v i}
  cases v i
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by simp) rfl]
    linarith
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by simp)]
    exact hp

theorem iid_mean (p : unitInterval) (j : ℕ) :
    (∫ x, bit j x ∂(iid p : Measure Path)) = (p : ℝ) := by
  let f : Bool → ℝ := fun b => if b then 1 else 0
  change (∫ x, f (readBit j x) ∂(iid p : Measure Path)) = _
  rw [pull_integral (iid_eval p j) (measurable_of_countable f), integral_bernoulliMeasure]
  simp [f]

theorem iid_rate (p : unitInterval) :
    Tendsto (rate (iid p)) atTop (nhds ((p : ℝ) - (p : ℝ)^2)) := by
  have hv (j) : variance (bit j) (iid p : Measure Path) = (p : ℝ) - (p : ℝ)^2 := by
    have he : bit j ^ 2 = bit j := by
      funext x
      simp only [Pi.pow_apply,bit]
      split <;> norm_num
    rw [variance_eq_sub (bit_lp _ _), he, iid_mean]
  have hi : iIndepFun bit (iid p : Measure Path) :=
    (iid_indep p).comp (fun _ b => if b then (1 : ℝ) else 0) (fun _ => measurable_of_countable _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : count n = ∑ j ∈ Finset.range n, bit j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [rate, he, IndepFun.variance_sum (fun j _ => bit_lp _ j) (fun i _ j _ hij => hi.indepFun hij)]
  simp_rw [hv]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _
    (show (n : ℝ) ≠ 0 by positivity)]

def startingChain (p : unitInterval) (hp : 0 < (p : ℝ)) (hl : (p : ℝ) < 1) : Chain where
  Q := iid p
  K := fun _ => iid p
  mem := 0
  inv := iid_shift p
  memory := fun _ _ _ => rfl
  pos := fun _ => iid_positive p hp hl
  markov := fun _ n w B hb => iid_factor p n {w} B hb
  mixture := by
    intro m g A B hb z c h
    have he : back (m+(g+1)) ⁻¹' B = back (m+1) ⁻¹' (back g ⁻¹' B) := by
      have eq : back (m+(g+1)) = back g ∘ back (m+1) := by
        funext x t
        simp only [Function.comp_apply, back, shift]
        congr 1
        omega
      rw [eq]
      rfl
    rw [he, show front m = word (m+1) from rfl, iid_factor p (m+1) A _ (back_meas g hb),
      ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg, mul_comm c]
    exact mul_le_mul_of_nonneg_left (h (fun _ => false)) measureReal_nonneg
  v := (p : ℝ) - (p : ℝ)^2
  vpos := by nlinarith
  asymptotic := iid_rate p


/-! ## Iteration of the local improvement -/

theorem seed (r : ℕ) :
    ∃ C : Chain, C.mem = 0 ∧
      (4 ≤ r → 1/2 ≤ (r : ℝ)^2 * freq C.Q ∧ (r : ℝ)^2 * freq C.Q ≤ 1) := by
  let b : ℝ := 1 / (1 + (r : ℝ)^2)
  let q := if 4 ≤ r then b else (1:ℝ)/2
  have hq : 0 < q ∧ q < 1 := by
    unfold q b
    split
    · rename_i hr
      have h : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩
    · norm_num
  let p : unitInterval := ⟨q,hq.1.le,hq.2.le⟩
  refine ⟨startingChain p hq.1 hq.2, rfl, ?_⟩
  intro hr
  have hf : freq (startingChain p hq.1 hq.2).Q = b :=
    (iid_mean p 0).trans (if_pos hr)
  rw [hf]
  have hh : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  unfold b
  constructor <;> field_simp <;> nlinarith

structure Iteration (i r : ℕ) where
  C : ℕ → Chain
  T : ℕ → ℕ
  start : (C 0).mem = 0
  mean : 4 ≤ r → 1/2 ≤ (r : ℝ)^2 * freq (C 0).Q ∧ (r : ℝ)^2 * freq (C 0).Q ≤ 1
  grow : StrictMono T
  close : ∀ j, |freq (C (j+1)).Q - freq (C j).Q| ≤ tolerance r j
  short : ∀ j n, n ≤ T j → rate (C (j+1)).Q n ≤ rate (C j).Q n + tolerance r j
  long : ∀ j n, T j ≤ n → rate (C (j+1)).Q n ≤ 16 * (C j).v
  drop : ∀ j, (C (j+1)).v ≤ (1-stepSize i j) * (C j).v
  comparison : ∀ j x y n,
    energy (C (j+1)) x y n ≤ energy (C j) x y n + 4096 * stepSize i j ^ 2

theorem iterate (i r : ℕ) : Nonempty (Iteration i r) := by
  obtain ⟨I,hm,hf⟩ := seed r
  let next (j : ℕ) (z : Chain × ℕ) : Advance z.1 (stepSize i j) (tolerance r j) z.2 :=
    Classical.choice (improve _ _ _ _ (step_bounds i j).1 (step_bounds i j).2
      (by have := a_pos j; unfold tolerance; positivity))
  let z : ℕ → Chain × ℕ := Nat.rec (I,1) fun j s => ((next j s).new, (next j s).cut + 1)
  let T := fun j => (next j (z j)).cut
  have hg : StrictMono T :=
    strictMono_nat_of_lt_succ fun j => (next (j+1) (z (j+1))).valid
  exact ⟨⟨fun j => (z j).1,T,hm,hf,hg,fun j => (next j (z j)).close,
    fun j => (next j (z j)).short, fun j => (next j (z j)).long,
    fun j => (next j (z j)).drop, fun j => (next j (z j)).comparison⟩⟩


theorem budget_energy (D : Iteration i r) {l j : ℕ} (hl : l ≤ j)
    (x y : Path) (ha : agrees (D.C l).mem x y) (n : ℕ) :
    energy (D.C j) x y n ≤ reserve i l := by
  have h : energy (D.C j) x y n + reserve i j ≤ reserve i l := by
    induction j, hl using Nat.le_induction with
    | base =>
      have he := (D.C l).memory x y ha
      simp [energy, he]
    | succ j hj ih => linarith [D.comparison j x y n, step_cost i j]
  have hp : 0 ≤ reserve i j := by unfold reserve; positivity
  linarith

theorem iteration_mix (D : Iteration i r) (j l : ℕ) (hl : l < j)
    (h m : ℕ) (hh : 0 < h) (A : Set (History m)) (B : Set Path)
    (hb : B ∈ measurableCylinders (fun _ : ℕ => Bool)) :
    let P := ((D.C j).Q : Measure Path)
    |P.real (front m ⁻¹' A ∩ back (m+h) ⁻¹' B) -
      P.real (front m ⁻¹' A) * P.real (back (m+h) ⁻¹' B)| ≤
      envelope i ((D.C (l+1)).mem + 1) (4 * Real.sqrt (reserve i (l+1))) h *
        P.real (front m ⁻¹' A) := by
  let C := D.C j
  let R := (D.C (l+1)).mem + 1
  have he : ∀ x y n, energy C x y n ≤ reserve i 0 := by
    intro x y
    exact budget_energy D (Nat.zero_le _) x y (by rw [D.start]; intro t ht; omega)
  have hc : ∀ x y, agrees R x y → ∀ n, energy C x y n ≤ reserve i (l+1) := by
    intro x y hxy
    exact budget_energy D hl x y (fun t ht => hxy t (Nat.lt_succ_of_lt ht))
  obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  refine lift_mixture C m g A B (MeasurableSet.of_mem_measurableCylinders hb) _ fun x y => ?_
  apply le_min
  · exact (energy_later C x y g hb (he x y)).trans
      ((first_cost i).trans (by linarith [a_pos i]))
  · exact block_bound C R _ _ ((first_cost i).trans (by linarith [a_le i])) he hc
      hb (g/R) g (Nat.div_mul_le_self _ _) x y

theorem finite_chain_estimates (i r : ℕ) : Nonempty (Tower i r) := by
  obtain ⟨D⟩ := iterate i r
  refine ⟨{
    law := fun j => (D.C j).Q
    inv := fun j => (D.C j).inv
    start := D.mean
    close := ?_
    T := D.T
    grow := D.grow
    v := fun j => (D.C j).v
    d := stepSize i
    vpos := fun j => (D.C j).vpos.le
    dpos := fun j => (step_bounds i j).1.le
    drop := D.drop
    budget := steps_diverge i
    short := ?_
    long := D.long
    R := fun l => (D.C (l+1)).mem + 1
    Rpos := fun l => Nat.succ_pos _
    e := fun l => 4 * Real.sqrt (reserve i (l+1))
    epos := fun _ => by positivity
    small := ?_
    finite_mix := iteration_mix D }⟩
  · intro j
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (D.close j) (sq_nonneg (r : ℝ))).trans ?_
    have := a_pos j
    unfold tolerance
    field_simp
    linarith
  · intro j n hn
    refine (D.short j n hn).trans (add_le_add le_rfl ?_)
    unfold tolerance
    have := a_pos j
    exact div_le_self this.le (by nlinarith [sq_nonneg (r : ℝ)])
  · have ht := (((reserve_zero i).comp (tendsto_add_atTop_nat 1)).sqrt).const_mul 4
    rw [Real.sqrt_zero, mul_zero] at ht
    exact ht


theorem level_from_tower (D : Tower i r) : Nonempty (Level i r) := by
  obtain ⟨Q, u, hu, ht⟩ := CompactSpace.tendsto_subseq D.law
  refine ⟨⟨Q, inferInstance, limit_stationary ht (fun j => D.inv (u j)),
    fun hr => (limit_freq D ht hr).1, fun hr => (limit_freq D ht hr).2,
    zero_rate D hu ht, beta D,
    fun h => ⟨beta_lower D h, (beta_upper D h 0).trans (min_le_left _ _)⟩,
    beta_zero D, ?_⟩⟩
  intro h m hh A B hA hB
  refine future_extension _ (front_meas m hA) _ _ ?_ hB
  intro T hT
  have hb := limit_mix_cyl D hu ht h m hh A T hT
  rcases (measureReal_nonneg (μ := (Q : Measure Path)) (s := front m ⁻¹' A)).eq_or_lt with hz|hp
  · have he := hb 0
    dsimp only at he
    rw [← hz, mul_zero] at he ⊢
    exact he
  · rw [← div_le_iff₀ hp]
    exact le_ciInf fun l => (div_le_iff₀ hp).mpr (hb l)

theorem single_level (i r : ℕ) : Nonempty (Level i r) := by
  obtain ⟨D⟩ := finite_chain_estimates i r
  exact level_from_tower D



end

theorem not_main : ¬ (type_of% @main) := by
  intro h
  let L := fun i r => Classical.choice (single_level i r)
  obtain ⟨N, hN, hs⟩ := choose_scales L
  let D : Rows N := fun i => L i (N i)
  have ht := h Space (joint D) (Xsum N) (Xsum_meas N) (stationary D) (phi_mixing D)
    (Xsum_lp D hN 0) (variance_growth hN (variance_floor D hN)) 1
  exact violation_at_one (Xsum_meas N) hN.mono.tendsto_atTop (collapse D hN hs) ht


end OMA.S_wp_ibragimov_iosifescu_conjecture_for_mixing_sequences
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_ibragimov_iosifescu_conjecture_for_mixing_sequences.main) := OMA.S_wp_ibragimov_iosifescu_conjecture_for_mixing_sequences.not_main
