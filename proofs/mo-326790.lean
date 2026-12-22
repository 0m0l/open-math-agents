import OMAStatements.S_mo_326790

namespace OMA.X_mo_326790

open OMA.S_mo_326790
open Set Matrix Filter MeasureTheory
open scoped Topology ENNReal

/- Integer basis changes preserve primitive vectors. -/
abbrev SLInt := Matrix.SpecialLinearGroup (Fin 2) ℤ

def intCastSL : SLInt →* LatticeGroup :=
  Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)

lemma gcd_dvd_mulVec {A : Matrix (Fin 2) (Fin 2) ℤ} (w : Fin 2 → ℤ) :
    Int.gcd (w 0) (w 1) ∣ Int.gcd ((A *ᵥ w) 0) ((A *ᵥ w) 1) := by
  rw [← Int.natCast_dvd_natCast, Int.dvd_coe_gcd_iff]
  constructor <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left ..) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right ..) _)

lemma gcd_mulVec (A : SLInt) (w : Fin 2 → ℤ) :
    Int.gcd (((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w) 0)
      (((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w) 1) = Int.gcd (w 0) (w 1) := by
  apply Nat.dvd_antisymm _ (gcd_dvd_mulVec w)
  have h := gcd_dvd_mulVec (A := (↑(A⁻¹) : Matrix (Fin 2) (Fin 2) ℤ))
    ((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w)
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h
  exact h

def slopes (g : LatticeGroup) : Set ℝ :=
  {t | ∃ w : Fin 2 → ℤ, Int.gcd (w 0) (w 1) = 1 ∧
    let v := (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun i => (w i : ℝ))
    0 < v 1 ∧ v 1 ≤ 1 ∧ t = v 0 / v 1}

lemma slopes_mul_right_subset (g : LatticeGroup) (A : SLInt) :
    slopes (g * intCastSL A) ⊆ slopes g := by
  rintro t ⟨w, hw, ht⟩
  refine ⟨(A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w, (gcd_mulVec A w).trans hw, ?_⟩
  have hv :
      (fun i => (((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w) i : ℝ)) =
        (intCastSL A : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun i => (w i : ℝ)) :=
    funext (RingHom.map_mulVec (Int.castRingHom ℝ) _ _)
  dsimp only at ht ⊢
  rwa [hv, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul]

lemma latticePoints_coe (g : LatticeGroup) : latticePoints (g : LatticeSpace) = slopes g := by
  ext t
  constructor
  · rintro ⟨g', w, hg', hw, ht⟩
    obtain ⟨A, hA⟩ := (QuotientGroup.eq (s := integerBasisChanges)).mp hg'.symm
    change intCastSL A = g⁻¹ * g' at hA
    rw [eq_inv_mul_iff_mul_eq] at hA
    exact slopes_mul_right_subset g A (hA.symm ▸ ⟨w, hw, ht⟩)
  · rintro ⟨w, hw, ht⟩
    exact ⟨g, w, rfl, hw, ht⟩

lemma reduced_fraction {p : ℤ} {q : ℕ} (hq : 0 < q) :
    ∃ a b : ℤ, 0 < b ∧ b ≤ q ∧ Int.gcd a b = 1 ∧
      (a : ℝ) / (b : ℝ) = (p : ℝ) / (q : ℝ) := by
  let d : ℕ := Int.gcd p (q : ℤ)
  have hd : d ≠ 0 := by
    intro h
    exact (Int.ofNat_ne_zero.mpr hq.ne') (Int.gcd_eq_zero_iff.mp h).2
  have hqd : (d : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_right ..
  have hpd : (d : ℤ) ∣ p := Int.gcd_dvd_left ..
  have hbmul := Int.ediv_mul_cancel hqd
  have hamul := Int.ediv_mul_cancel hpd
  have hdpos : (0 : ℤ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have hqpos : (0 : ℤ) < q := by exact_mod_cast hq
  have hbpos : 0 < (q : ℤ) / (d : ℤ) := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hdpos.le]
  refine ⟨p / (d : ℤ), (q : ℤ) / (d : ℤ), hbpos, ?_, ?_, ?_⟩
  · have hd₁ : (1 : ℤ) ≤ d := by omega
    nlinarith [mul_nonneg (show 0 ≤ (q : ℤ) / (d : ℤ) from hbpos.le)
      (show (0 : ℤ) ≤ (d : ℤ) - 1 from by omega)]
  · exact Int.gcd_ediv_gcd_ediv_gcd (Nat.pos_of_ne_zero hd)
  · have hbr : (((q : ℤ) / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) = (q : ℝ) := by
      exact_mod_cast hbmul
    have har : ((p / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) = (p : ℝ) := by
      exact_mod_cast hamul
    have hbr₀ : (((q : ℤ) / (d : ℤ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hbpos.ne'
    have hqr₀ : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
    rw [← hbr, ← har]
    ring

noncomputable def orbitMatrix (n : ℕ) (hn : n ≠ 0) (x : ℝ) : LatticeGroup :=
  ⟨!![(n : ℝ), -(n : ℝ) * x; 0, (n : ℝ)⁻¹], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, mul_inv_cancel₀]
    exact_mod_cast hn⟩

lemma orbitMatrix_mulVec (n : ℕ) (hn : n ≠ 0) (x : ℝ) (w : Fin 2 → ℤ) :
    ((orbitMatrix n hn x : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun i => (w i : ℝ))) =
      ![(n : ℝ) * ((w 0 : ℝ) - x * (w 1 : ℝ)), (w 1 : ℝ) / (n : ℝ)] := by
  ext i
  fin_cases i <;>
    simp [orbitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv] <;>
    ring

lemma orbit_slope_value {n : ℕ} (hn : n ≠ 0) {b : ℤ} (hb : 0 < b) (a : ℤ) (x : ℝ) :
    (n : ℝ) * ((a : ℝ) - x * (b : ℝ)) / ((b : ℝ) / (n : ℝ)) =
      (n : ℝ)^2 * ((a : ℝ) / (b : ℝ) - x) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp

lemma zoom_eq_orbit (n : ℕ) (hn : n ≠ 0) (x : ℝ) :
    zoom n x = latticePoints (orbitMatrix n hn x : LatticeSpace) := by
  rw [latticePoints_coe]
  ext t
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  constructor
  · rintro ⟨u, ⟨p, q, hq, hqn, rfl⟩, rfl⟩
    obtain ⟨a, b, hb, hbq, hg, hpq⟩ := reduced_fraction hq (p := p)
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hbn : (b : ℝ) ≤ n := by exact_mod_cast hbq.trans (Int.ofNat_le.mpr hqn)
    refine ⟨![a, b], hg, ?_⟩
    simp only [orbitMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨div_pos hb' hn', (div_le_one hn').mpr hbn, ?_⟩
    rw [orbit_slope_value hn hb, hpq]
  · rintro ⟨w, hw, ht⟩
    simp only [orbitMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one] at ht
    obtain ⟨hb, hbn, rfl⟩ := ht
    have hb' : 0 < w 1 := by exact_mod_cast (div_pos_iff_of_pos_right hn').mp hb
    have hbn' : w 1 ≤ (n : ℤ) := by exact_mod_cast (div_le_one hn').mp hbn
    have hcast : (↑(w 1).toNat : ℤ) = w 1 := Int.toNat_of_nonneg hb'.le
    rw [orbit_slope_value hn hb']
    refine ⟨(w 0 : ℝ) / (w 1 : ℝ), ⟨w 0, (w 1).toNat, ?_, ?_, ?_⟩, rfl⟩
    · omega
    · omega
    · exact_mod_cast congrArg (fun d : ℤ => (w 0 : ℝ) / (d : ℝ)) hcast.symm


lemma le_encard_iff_fin_embedding {T : Type} (s : Set T) (k : ℕ) :
    (k : ℕ∞) ≤ s.encard ↔ Nonempty (Fin k ↪ s) := by
  rw [Set.encard, ENat.card, Cardinal.natCast_le_toENat, ← Cardinal.mk_fin, Cardinal.le_def]

lemma measurable_count_image {A T J : Type} [MeasurableSpace A]
    [MeasurableSpace T] [MeasurableEq T] [Countable J]
    (f : J → A → T) (P : J → A → Prop)
    (hf : ∀ j, Measurable (f j)) (hP : ∀ j, MeasurableSet {a | P j a}) (k : ℕ) :
    MeasurableSet {a | ({v | ∃ j, P j a ∧ f j a = v} : Set T).encard = k} := by
  have measurable_ge (n : ℕ) :
      MeasurableSet {a | (n : ℕ∞) ≤ ({v | ∃ j, P j a ∧ f j a = v} : Set T).encard} := by
    classical
    have heq :
        {a | (n : ℕ∞) ≤ ({v | ∃ j, P j a ∧ f j a = v} : Set T).encard} =
          ⋃ js : Fin n → J, {a | (∀ i, P (js i) a) ∧
            ∀ i i' : Fin n, i ≠ i' → f (js i) a ≠ f (js i') a} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, le_encard_iff_fin_embedding]
      constructor
      · rintro ⟨e⟩
        have h (i : Fin n) := (e i).property
        choose js hp he using h
        refine ⟨js, hp, fun i i' hi hEq => hi (e.injective ?_)⟩
        exact Subtype.ext ((he i).symm.trans (hEq.trans (he i')))
      · rintro ⟨js, hj, hd⟩
        refine ⟨⟨fun i => ⟨f (js i) a, js i, hj i, rfl⟩, ?_⟩⟩
        intro i i' hEq
        by_contra hne
        exact hd i i' hne (congrArg Subtype.val hEq)
    rw [heq]
    refine MeasurableSet.iUnion fun js => Measurable.setOf ?_
    refine (Measurable.forall fun i => measurableSet_setOfPred.mp (hP (js i))).and
      (Measurable.forall fun i => Measurable.forall fun i' => ?_)
    exact measurable_const.imp ((hf (js i)).eq (hf (js i'))).not
  convert (measurable_ge k).diff (measurable_ge (k + 1)) using 1
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
  rw [not_le, Nat.cast_add, Nat.cast_one, ENat.lt_natCast_add_one_iff]
  exact eq_comm.trans le_antisymm_iff

lemma measurable_zoom_count (n : ℕ) {m : ℕ} (a b : Fin m → ℝ) (k : Fin m → ℕ) :
    MeasurableSet (Ico (0 : ℝ) 1 ∩ countEvent (zoom n) a b k) := by
  apply measurableSet_Ico.inter
  unfold countEvent
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter (fun i => ?_)
  let f (j : ℤ × ℕ) (x : ℝ) := (n : ℝ) ^ 2 * ((j.1 : ℝ) / (j.2 : ℝ) - x)
  have hf (j : ℤ × ℕ) : Measurable (f j) :=
    measurable_const.mul (measurable_const.sub measurable_id)
  let P (j : ℤ × ℕ) (x : ℝ) := (0 < j.2 ∧ j.2 ≤ n) ∧ f j x ∈ Ioc (a i) (b i)
  have hP (j : ℤ × ℕ) : MeasurableSet {x | P j x} := by
    have heq : {x | P j x} = {x | 0 < j.2 ∧ j.2 ≤ n} ∩ f j ⁻¹' Ioc (a i) (b i) := rfl
    rw [heq]
    exact (MeasurableSet.const _).inter (hf j measurableSet_Ioc)
  convert measurable_count_image f P hf hP (k i) using 1
  apply Set.ext
  intro x
  change (zoom n x ∩ Ioc (a i) (b i)).encard = _ ↔ _ = _
  suffices zoom n x ∩ Ioc (a i) (b i) = {v | ∃ j, P j x ∧ f j x = v} by rw [this]
  ext t
  constructor
  · rintro ⟨⟨u, ⟨p, q, hq, hqn, rfl⟩, rfl⟩, ht⟩
    exact ⟨(p, q), ⟨⟨hq, hqn⟩, ht⟩, rfl⟩
  · rintro ⟨⟨p, q⟩, ⟨⟨hq, hqn⟩, ht⟩, rfl⟩
    exact ⟨⟨_, ⟨p, q, hq, hqn, rfl⟩, rfl⟩, ht⟩

/- Count events on the group are measurable by countability, and descend to the quotient. -/
local instance : MeasurableSpace LatticeGroup := borel LatticeGroup
local instance : BorelSpace LatticeGroup := ⟨rfl⟩
local instance : MeasurableSpace LatticeSpace := borel LatticeSpace
local instance : BorelSpace LatticeSpace := ⟨rfl⟩

lemma continuous_matrix_entry (i j : Fin 2) :
    Continuous (fun g : LatticeGroup => (g : Matrix (Fin 2) (Fin 2) ℝ) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtype_val : Continuous fun g : LatticeGroup => g.val))

lemma closed_integerBasisChanges : IsClosed (integerBasisChanges : Set LatticeGroup) := by
  convert isClosed_iInter (fun i : Fin 2 => isClosed_iInter fun j : Fin 2 =>
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage
      (continuous_matrix_entry i j)) using 1
  ext g
  simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_range]
  constructor
  · rintro ⟨A, rfl⟩ i j
    exact ⟨(A : Matrix (Fin 2) (Fin 2) ℤ) i j, rfl⟩
  · intro h
    choose a ha using h
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of a
    have hmap : A.map (Int.castRingHom ℝ) = (g : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      exact ha i j
    have hdet : A.det = 1 := by
      have hd := congrArg Matrix.det hmap
      change ((Int.castRingHom ℝ).mapMatrix A).det = _ at hd
      rw [← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe] at hd
      change (A.det : ℝ) = 1 at hd
      exact_mod_cast hd
    exact ⟨⟨A, hdet⟩, Subtype.ext hmap⟩

lemma measurable_slopes_count {m : ℕ} (a b : Fin m → ℝ) (k : Fin m → ℕ) :
    MeasurableSet (countEvent slopes a b k) := by
  unfold countEvent
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter (fun i => ?_)
  let v (w : Fin 2 → ℤ) (g : LatticeGroup) :=
    (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun j => (w j : ℝ))
  have hv (w : Fin 2 → ℤ) (j : Fin 2) : Continuous (fun g => v w g j) := by
    simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ((continuous_matrix_entry j 0).mul continuous_const).add
      ((continuous_matrix_entry j 1).mul continuous_const)
  let f (w : Fin 2 → ℤ) (g : LatticeGroup) := v w g 0 / v w g 1
  have hf (w : Fin 2 → ℤ) : Measurable (f w) := (hv w 0).measurable.div (hv w 1).measurable
  let P (w : Fin 2 → ℤ) (g : LatticeGroup) :=
    Int.gcd (w 0) (w 1) = 1 ∧ (v w g 1 ∈ Ioc 0 1 ∧ f w g ∈ Ioc (a i) (b i))
  have hP (w : Fin 2 → ℤ) : MeasurableSet {g | P w g} :=
    (MeasurableSet.const _).inter
      (((hv w 1).measurable measurableSet_Ioc).inter (hf w measurableSet_Ioc))
  convert measurable_count_image f P hf hP (k i) using 1
  apply Set.ext
  intro g
  change (slopes g ∩ Ioc (a i) (b i)).encard = _ ↔ _ = _
  suffices slopes g ∩ Ioc (a i) (b i) = {v | ∃ w, P w g ∧ f w g = v} by rw [this]
  ext t
  constructor
  · rintro ⟨⟨w, hw, hlo, hhi, rfl⟩, ht⟩
    exact ⟨w, ⟨hw, ⟨hlo, hhi⟩, ht⟩, rfl⟩
  · rintro ⟨w, ⟨hw, ⟨hlo, hhi⟩, ht⟩, rfl⟩
    exact ⟨⟨w, hw, hlo, hhi, rfl⟩, ht⟩

lemma measurable_lattice_count {m : ℕ} (a b : Fin m → ℝ) (k : Fin m → ℕ) :
    MeasurableSet (countEvent latticePoints a b k) := by
  have : IsClosed (integerBasisChanges : Set LatticeGroup) := closed_integerBasisChanges
  have : PolishSpace LatticeGroup := by
    let : PolishSpace (Matrix (Fin 2) (Fin 2) ℝ) := inferInstanceAs (PolishSpace (Fin 2 → Fin 2 → ℝ))
    apply IsClosed.polishSpace
    exact isClosed_eq (by fun_prop : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ))
      continuous_const
  let π : LatticeGroup → LatticeSpace := QuotientGroup.mk
  have hπ : Measurable π := QuotientGroup.continuous_mk.measurable
  refine (hπ.measurableSet_preimage_iff_of_surjective QuotientGroup.mk_surjective).mp ?_
  have hE : π ⁻¹' countEvent latticePoints a b k = countEvent slopes a b k := by
    ext g
    change (∀ i, (latticePoints (g : LatticeSpace) ∩ _).encard = _) ↔ _
    rw [latticePoints_coe]
    rfl
  rw [hE]
  exact measurable_slopes_count a b k

lemma no_fraction_between {p q r s c d : ℤ} (hq : 0 < q) (hs : 0 < s)
    (hd : 0 < d) (hdet : r * q - p * s = 1)
    (hl : (p : ℝ) / (q : ℝ) < (c : ℝ) / (d : ℝ))
    (hr : (c : ℝ) / (d : ℝ) < (r : ℝ) / (s : ℝ)) :
    q + s ≤ d := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hl' : p * d < c * q := by exact_mod_cast (div_lt_div_iff₀ hqr hdr).mp hl
  have hr' : c * s < r * d := by exact_mod_cast (div_lt_div_iff₀ hdr hsr).mp hr
  have hm₁ : s ≤ s * (c * q - p * d) := by
    nlinarith [mul_nonneg hs.le (show 0 ≤ c * q - p * d - 1 by omega)]
  have hm₂ : q ≤ q * (r * d - c * s) := by
    nlinarith [mul_nonneg hq.le (show 0 ≤ r * d - c * s - 1 by omega)]
  have heq : s * (c * q - p * d) + q * (r * d - c * s) = d := by
    calc
      _ = (r * q - p * s) * d := by ring
      _ = d := by rw [hdet, one_mul]
  omega

lemma exists_farey_successor {p q n : ℤ} (hq : 0 < q) (hqn : q ≤ n)
    (hp : 0 ≤ p) (hpq : p < q) (hcop : Int.gcd p q = 1) :
    ∃ r s : ℤ, (0 < s ∧ s ≤ n ∧ n < q + s) ∧ (0 < r ∧ r ≤ s) ∧ r * q - p * s = 1 := by
  let a := Int.gcdA p q
  let b := Int.gcdB p q
  let s := n - (n + a) % q
  let t := (n + a) / q
  let r := p * t + b
  have hs : 0 < s ∧ s ≤ n ∧ n < q + s := by
    have h₁ := Int.emod_nonneg (n + a) hq.ne'
    have h₂ := Int.emod_lt_of_pos (n + a) hq
    dsimp only [s]
    omega
  have ha : s + a = q * t := by
    have := Int.emod_add_mul_ediv (n + a) q
    dsimp only [s, t]
    omega
  have hb : 1 = p * a + q * b := by simpa [a, b, hcop] using Int.gcd_eq_gcd_ab p q
  have hdet : r * q - p * s = 1 := by
    calc
      _ = p * (q * t - s) + q * b := by dsimp only [r]; ring
      _ = p * a + q * b := by rw [show q * t - s = a by omega]
      _ = 1 := hb.symm
  have hr : 0 < r := by
    by_contra! h
    have h₁ := mul_nonpos_of_nonpos_of_nonneg h hq.le
    have h₂ := mul_nonneg hp hs.1.le
    omega
  have hrs : r ≤ s := by
    have h₁ : 0 ≤ (q - p - 1) * s := mul_nonneg (by omega) hs.1.le
    by_contra! h
    have h₂ : 0 ≤ (r - s) * q := mul_nonneg (by omega) hq.le
    nlinarith
  exact ⟨r, s, hs, ⟨hr, hrs⟩, hdet⟩


lemma fraction_bracket (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : x ∈ Ico 0 1) :
    ∃ p q r s : ℤ, (0 ≤ p ∧ p < q ∧ 0 < q ∧ q ≤ n) ∧
      (0 < r ∧ r ≤ s ∧ 0 < s ∧ s ≤ n) ∧
      r * q - p * s = 1 ∧ (n : ℤ) < q + s ∧
      x ∈ Ico ((p : ℝ) / (q : ℝ)) ((r : ℝ) / (s : ℝ)) := by
  classical
  let C := Finset.Icc (0 : ℕ) n ×ˢ Finset.Icc 1 n
  let F := ((C.image fun u => (u.1 : ℝ) / (u.2 : ℝ))).filter (· ≤ x)
  have h₀ : 0 ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(0, 1), ?_, by simp⟩, hx.1⟩
    simp [C, Nat.one_le_iff_ne_zero.mpr hn.ne']
  let y := F.max' ⟨0, h₀⟩
  have hy : y ∈ F := Finset.max'_mem _ _
  obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy).1
  have huy : y ≤ x := (Finset.mem_filter.mp hy).2
  have hu' := Finset.mem_product.mp hu
  have hu₂ := Finset.mem_Icc.mp hu'.2
  have hu₂pos : 0 < u.2 := by omega
  obtain ⟨p, q, hq, hqu, hcop, hrep⟩ := reduced_fraction hu₂pos (p := (u.1 : ℤ))
  push_cast at hrep
  have hpqy : (p : ℝ) / (q : ℝ) = y := hrep.trans hux
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hp : 0 ≤ p := by
    have h : 0 ≤ (p : ℝ) / (q : ℝ) := by rw [hrep]; positivity
    exact_mod_cast (div_nonneg_iff.mp h).resolve_right (fun H => hqr.not_ge H.2) |>.1
  have hpq : p < q := by
    have h : (p : ℝ) / (q : ℝ) < 1 := hpqy ▸ huy.trans_lt hx.2
    exact_mod_cast (div_lt_one hqr).mp h
  have hqn : q ≤ n := hqu.trans (Int.ofNat_le.mpr hu₂.2)
  obtain ⟨r, s, ⟨hs, hsn, hsum⟩, ⟨hr, hrs⟩, hdet⟩ :=
    exists_farey_successor hq hqn hp hpq hcop
  refine ⟨p, q, r, s, ⟨hp, hpq, hq, hqn⟩, ⟨hr, hrs, hs, hsn⟩, hdet, hsum,
    hpqy ▸ huy, ?_⟩
  by_contra! hright
  have hra : (r : ℝ) / (s : ℝ) ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨(r.toNat, s.toNat), ?_, ?_⟩, hright⟩
    · simp only [C, Finset.mem_product, Finset.mem_Icc, Nat.zero_le, true_and]
      omega
    · change (r.toNat : ℝ) / (s.toNat : ℝ) = (r : ℝ) / (s : ℝ)
      have hrr : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr.le
      have hss : (s.toNat : ℝ) = (s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hs.le
      rw [hrr, hss]
  have hrasy := Finset.le_max' F _ hra
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hlt : (p : ℝ) / (q : ℝ) < (r : ℝ) / (s : ℝ) := by
    apply (div_lt_div_iff₀ hqr hsr).2
    have : p * s < r * q := by omega
    exact_mod_cast this
  apply (not_lt_of_ge hrasy)
  change y < _
  rwa [← hpqy]

lemma exists_numerators {q s : ℤ} (hq : 0 < q) (hs : 0 < s)
    (hcop : Int.gcd s q = 1) :
    ∃ p r : ℤ, 0 ≤ p ∧ p < q ∧ 0 < r ∧ r ≤ s ∧ r * q - p * s = 1 := by
  let a := Int.gcdA s q
  let b := Int.gcdB s q
  let p := (-a) % q
  let t := (-a) / q
  let r := b - t * s
  have hp : 0 ≤ p := Int.emod_nonneg _ hq.ne'
  have hpq : p < q := Int.emod_lt_of_pos _ hq
  have ha : p = -a - q * t := by
    have := Int.emod_add_mul_ediv (-a) q
    dsimp only [p, t]
    omega
  have hb : 1 = s * a + q * b := by simpa [a, b, hcop] using Int.gcd_eq_gcd_ab s q
  have hdet : r * q - p * s = 1 := by
    rw [ha]
    calc
      _ = s * a + q * b := by dsimp only [r]; ring
      _ = 1 := hb.symm
  have hr : 0 < r := by
    by_contra! h
    have h₁ := mul_nonpos_of_nonpos_of_nonneg h hq.le
    have h₂ := mul_nonneg hp hs.le
    omega
  have hrs : r ≤ s := by
    have h₁ : 0 ≤ (q - p - 1) * s := mul_nonneg (by omega) hs.le
    by_contra! h
    have h₂ : 0 ≤ (r - s) * q := mul_nonneg (by omega) hq.le
    nlinarith
  exact ⟨p, r, hp, hpq, hr, hrs, hdet⟩

noncomputable def sectionMatrix (a b s : ℝ) (ha : a ≠ 0) : LatticeGroup :=
  ⟨!![a⁻¹ - b * s, -a * s; b, a], by
    rw [Matrix.det_fin_two_of, sub_mul, inv_mul_cancel₀ ha]
    ring⟩

def fareyBasis (p q r s : ℤ) (hdet : r * q - p * s = 1) : SLInt :=
  ⟨!![r, p; s, q], by rwa [Matrix.det_fin_two_of]⟩

lemma intCast_fareyBasis (p q r s : ℤ) (hdet : r * q - p * s = 1) :
    (intCastSL (fareyBasis p q r s hdet) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(r : ℝ), (p : ℝ); (s : ℝ), (q : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma orbit_mul_fareyBasis (n : ℕ) (hn : n ≠ 0) (x : ℝ)
    {p q r s : ℤ} (hq : 0 < q) (hdet : r * q - p * s = 1) :
    (orbitMatrix n hn x : LatticeGroup) * intCastSL (fareyBasis p q r s hdet) =
      sectionMatrix ((q : ℝ) / n) ((s : ℝ) / n) ((n : ℝ)^2 * (x - (p : ℝ) / (q : ℝ)))
        (div_ne_zero (by exact_mod_cast hq.ne') (by exact_mod_cast hn)) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hd : (r : ℝ) * q - p * s = 1 := by exact_mod_cast hdet
  apply Subtype.ext
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [orbitMatrix, intCast_fareyBasis, sectionMatrix] <;>
    field_simp <;> nlinarith

/- Adjacent Farey fractions partition the unit interval. Their denominator pairs are exactly
the coprime pairs q, s ≤ n with q + s > n. -/
structure FareyGap (n : ℕ) where
  p : ℤ
  q : ℤ
  r : ℤ
  s : ℤ
  p_nonneg : 0 ≤ p
  p_lt_q : p < q
  q_le : q ≤ n
  r_pos : 0 < r
  r_le_s : r ≤ s
  s_le : s ≤ n
  det_eq : r * q - p * s = 1
  sum_gt : (n : ℤ) < q + s

namespace FareyGap

variable {n : ℕ} (g : FareyGap n)

lemma q_pos : 0 < g.q := g.p_nonneg.trans_lt g.p_lt_q
lemma s_pos : 0 < g.s := g.r_pos.trans_le g.r_le_s

noncomputable def left : ℝ := (g.p : ℝ) / (g.q : ℝ)
noncomputable def right : ℝ := (g.r : ℝ) / (g.s : ℝ)

def denominators : ℤ × ℤ := (g.q, g.s)

lemma left_lt_right : g.left < g.right := by
  apply (div_lt_div_iff₀ (by exact_mod_cast g.q_pos) (by exact_mod_cast g.s_pos)).2
  have h : g.p * g.s < g.r * g.q := by have := g.det_eq; omega
  exact_mod_cast h

lemma left_nonneg : 0 ≤ g.left := by
  exact div_nonneg (by exact_mod_cast g.p_nonneg) (by exact_mod_cast g.q_pos.le)

lemma right_le_one : g.right ≤ 1 :=
  (div_le_one (by exact_mod_cast g.s_pos)).2 (by exact_mod_cast g.r_le_s)

lemma left_primitive : Int.gcd g.q g.p = 1 := by
  apply Nat.dvd_one.mp
  apply Int.gcd_dvd_iff.mpr
  exact ⟨g.r, -g.s, by push_cast; nlinarith [g.det_eq]⟩

lemma right_primitive : Int.gcd g.s g.r = 1 := by
  apply Nat.dvd_one.mp
  apply Int.gcd_dvd_iff.mpr
  exact ⟨-g.p, g.q, by push_cast; nlinarith [g.det_eq]⟩

lemma denominator_primitive : Int.gcd g.s g.q = 1 := by
  apply Nat.dvd_one.mp
  apply Int.gcd_dvd_iff.mpr
  exact ⟨-g.p, g.r, by push_cast; nlinarith [g.det_eq]⟩

lemma not_inside {c d : ℤ} (hd : 0 < d) (hdn : d ≤ n) :
    ¬ (g.left < (c : ℝ) / (d : ℝ) ∧ (c : ℝ) / (d : ℝ) < g.right) := by
  rintro ⟨hl, hr⟩
  exact (not_le_of_gt g.sum_gt) ((no_fraction_between g.q_pos g.s_pos hd g.det_eq hl hr).trans hdn)

lemma unique_endpoints {g h : FareyGap n} {x : ℝ}
    (hg : x ∈ Ico g.left g.right) (hh : x ∈ Ico h.left h.right) :
    g.left = h.left ∧ g.right = h.right := by
  have hL : ∀ g h : FareyGap n, x ∈ Ico g.left g.right → x ∈ Ico h.left h.right →
      h.left ≤ g.left := by
    intro g h hg hh
    by_contra! hlt
    exact g.not_inside (c := h.p) h.q_pos h.q_le ⟨hlt, hh.1.trans_lt hg.2⟩
  have hR : ∀ g h : FareyGap n, x ∈ Ico g.left g.right → x ∈ Ico h.left h.right →
      g.right ≤ h.right := by
    intro g h hg hh
    by_contra! hlt
    exact g.not_inside (c := h.r) h.s_pos h.s_le ⟨hg.1.trans_lt hh.2, hlt⟩
  exact ⟨le_antisymm (hL h g hh hg) (hL g h hg hh),
    le_antisymm (hR g h hg hh) (hR h g hh hg)⟩

lemma equal_coords_of_ratio_eq {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d)
    (hcop : b.gcd a = 1) (hcop' : d.gcd c = 1)
    (heq : (a : ℝ) / (b : ℝ) = (c : ℝ) / (d : ℝ)) : a = c ∧ b = d := by
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hmul : a * d = c * b := by exact_mod_cast (div_eq_div_iff hbr hdr).1 heq
  have hbd : b ∣ d := Int.dvd_of_dvd_mul_right_of_gcd_one
    (hmul ▸ (dvd_mul_left b c) : b ∣ a * d) hcop
  have hdb : d ∣ b := Int.dvd_of_dvd_mul_right_of_gcd_one
    (hmul ▸ (dvd_mul_left d a) : d ∣ c * b) hcop'
  have hbd' := Int.dvd_antisymm hb.le hd.le hbd hdb
  subst d
  exact ⟨mul_right_cancel₀ hb.ne' hmul, rfl⟩

lemma unique_gap {g h : FareyGap n} {x : ℝ}
    (hg : x ∈ Ico g.left g.right) (hh : x ∈ Ico h.left h.right) : g = h := by
  obtain ⟨hl, hr⟩ := unique_endpoints hg hh
  obtain ⟨hp, hq⟩ := equal_coords_of_ratio_eq g.q_pos h.q_pos
    g.left_primitive h.left_primitive hl
  obtain ⟨hr, hs⟩ := equal_coords_of_ratio_eq g.s_pos h.s_pos
    g.right_primitive h.right_primitive hr
  cases g
  cases h
  congr

lemma existsUnique_gap {x : ℝ} (hn : 0 < n) (hx : x ∈ Ico 0 1) :
    ∃! g : FareyGap n, x ∈ Ico g.left g.right := by
  obtain ⟨p, q, r, s, ⟨hp, hpq, hq, hqn⟩, ⟨hr, hrs, hs, hsn⟩, hdet, hsum, hx⟩ :=
    fraction_bracket n hn hx
  exact ⟨⟨p, q, r, s, hp, hpq, hqn, hr, hrs, hsn, hdet, hsum⟩, hx,
    fun _ hx' => unique_gap hx' hx⟩

lemma denominators_injective : Function.Injective (denominators (n := n)) := by
  intro g h heq
  have hq : g.q = h.q := congrArg Prod.fst heq
  have hs : g.s = h.s := congrArg Prod.snd heq
  have hdet : (g.r - h.r) * g.q = (g.p - h.p) * g.s := by
    nlinarith [g.det_eq, hq ▸ hs ▸ h.det_eq]
  have hp : g.q ∣ g.p - h.p := by
    apply Int.dvd_of_dvd_mul_right_of_gcd_one _ (Int.gcd_comm .. ▸ g.denominator_primitive)
    rw [mul_comm, ← hdet]
    exact dvd_mul_left _ _
  have hqpos := g.q_pos
  have hpp : g.p = h.p := by
    have hg := g.p_lt_q
    have hh := h.p_lt_q
    have hgn := g.p_nonneg
    have hhn := h.p_nonneg
    rcases hp with ⟨k, hk⟩
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have hkneg : k < 0 := by
        by_contra! h'
        nlinarith [mul_nonneg hqpos.le h']
      nlinarith [mul_nonneg hqpos.le (show 0 ≤ -k - 1 by omega)]
    · have hkpos : 0 < k := by
        by_contra! h'
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hqpos.le h']
      nlinarith [mul_nonneg hqpos.le (show 0 ≤ k - 1 by omega)]
  have hrr : g.r = h.r := by
    rw [hpp, sub_self, zero_mul, mul_eq_zero] at hdet
    exact sub_eq_zero.mp (hdet.resolve_right hqpos.ne')
  cases g
  cases h
  congr

end FareyGap


lemma measurable_act (g : LatticeGroup) : Measurable (fun x : LatticeSpace => g • x) :=
  (continuous_const_smul g).measurable

lemma map_act_mul (g h : LatticeGroup) (μ : Measure LatticeSpace) :
    Measure.map (fun x : LatticeSpace => (g * h) • x) μ =
      Measure.map (fun x : LatticeSpace => g • x)
        (Measure.map (fun x : LatticeSpace => h • x) μ) := by
  rw [Measure.map_map (measurable_act g) (measurable_act h)]
  simp only [Function.comp_def, mul_smul]

def measureStabilizer (μ : Measure LatticeSpace) : Subgroup LatticeGroup where
  carrier := {g | Measure.map (fun x : LatticeSpace => g • x) μ = μ}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change _ = μ at hg hh ⊢
    rw [map_act_mul, hh, hg]
  inv_mem' := by
    intro g hg
    change _ = μ at hg ⊢
    calc
      _ = Measure.map (fun x : LatticeSpace => g⁻¹ • x)
          (Measure.map (fun x : LatticeSpace => g • x) μ) := by rw [hg]
      _ = μ := by rw [← map_act_mul, inv_mul_cancel]; simp

lemma stabilizer_of_contracting_conjugates (μ : Measure LatticeSpace) [IsFiniteMeasure μ]
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ g : LatticeGroup in 𝓝 1,
      ∀ E : Set LatticeSpace, MeasurableSet E →
        |((Measure.map (fun x : LatticeSpace => g • x) μ) E).toReal - (μ E).toReal| < ε)
    (g : LatticeGroup) (a : ℕ → LatticeGroup) (ha : ∀ n, a n ∈ measureStabilizer μ)
    (ht : Tendsto (fun n => a n * g * (a n)⁻¹) atTop (𝓝 1)) :
    g ∈ measureStabilizer μ := by
  change Measure.map (fun x : LatticeSpace => g • x) μ = μ
  ext E hE
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_lt_add
  intro ε hε
  have h := ht.eventually (hc ε hε)
  obtain ⟨n, hn⟩ := h.exists
  have ha' : Measure.map (fun x : LatticeSpace => (a n)⁻¹ • x) μ = μ :=
    Subgroup.inv_mem (measureStabilizer μ) (ha n)
  have hn' := hn ((fun x : LatticeSpace => (a n)⁻¹ • x) ⁻¹' E)
    (measurable_act (a n)⁻¹ hE)
  rw [← Measure.map_apply (measurable_act (a n)⁻¹)
      hE, ← Measure.map_apply (measurable_act (a n)⁻¹) hE, ← map_act_mul, ha'] at hn'
  have he : (a n)⁻¹ * (a n * g * (a n)⁻¹) = g * (a n)⁻¹ := by group
  rw [he, map_act_mul, ha'] at hn'
  simpa only [zero_add] using hn'


namespace FareyGap

def admissible (n : ℕ) : Set (ℤ × ℤ) :=
  {d | 0 < d.1 ∧ d.1 ≤ n ∧ 0 < d.2 ∧ d.2 ≤ n ∧ (n : ℤ) < d.1 + d.2 ∧
    Int.gcd d.2 d.1 = 1}

variable {n : ℕ}

def admissibleDenominators (g : FareyGap n) : admissible n :=
  ⟨g.denominators, g.q_pos, g.q_le, g.s_pos, g.s_le, g.sum_gt, g.denominator_primitive⟩

lemma admissibleDenominators_bijective : Function.Bijective (admissibleDenominators (n := n)) := by
  refine ⟨fun g h heq => denominators_injective (congrArg Subtype.val heq), ?_⟩
  rintro ⟨⟨q, s⟩, hq, hqn, hs, hsn, hsum, hcop⟩
  obtain ⟨p, r, hp, hpq, hr, hrs, hdet⟩ := exists_numerators hq hs hcop
  exact ⟨⟨p, q, r, s, hp, hpq, hqn, hr, hrs, hsn, hdet, hsum⟩, rfl⟩

noncomputable def denominatorsEquiv (n : ℕ) : FareyGap n ≃ admissible n :=
  Equiv.ofBijective admissibleDenominators admissibleDenominators_bijective

instance : Finite (FareyGap n) := by
  let box : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) (n : ℤ) ×ˢ Finset.Icc (1 : ℤ) (n : ℤ)
  let f (g : FareyGap n) : ↥box := ⟨g.denominators, by
    simp only [box, Finset.mem_product, Finset.mem_Icc, denominators]
    exact ⟨⟨by have := g.q_pos; omega, g.q_le⟩, ⟨by have := g.s_pos; omega, g.s_le⟩⟩⟩
  exact Finite.of_injective f (fun _ _ h => denominators_injective (congrArg Subtype.val h))

noncomputable instance : Fintype (FareyGap n) := Fintype.ofFinite _

noncomputable def interval (g : FareyGap n) : Set ℝ := Ico g.left g.right

lemma disjoint_intervals : Pairwise (fun g h : FareyGap n => Disjoint g.interval h.interval) := by
  intro g h hh
  exact disjoint_left.mpr fun _ hg hg' => hh (unique_gap hg hg')

lemma union_intervals (hn : 0 < n) : (⋃ g : FareyGap n, g.interval) = Ico 0 1 := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.left_nonneg.trans hg.1, hg.2.trans_le g.right_le_one⟩
  · intro hx
    obtain ⟨g, hg, -⟩ := existsUnique_gap hn hx
    exact ⟨g, hg⟩

lemma right_sub_left (g : FareyGap n) : g.right - g.left = ((g.q : ℝ) * (g.s : ℝ))⁻¹ := by
  have hq : (g.q : ℝ) ≠ 0 := by exact_mod_cast g.q_pos.ne'
  have hs : (g.s : ℝ) ≠ 0 := by exact_mod_cast g.s_pos.ne'
  have hd : (g.r : ℝ) * g.q - g.p * g.s = 1 := by exact_mod_cast g.det_eq
  unfold right left
  field_simp
  linarith

end FareyGap

lemma integral_over_gaps (n : ℕ) (hn : 0 < n) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ico 0 1)) :
    (∫ x in Ico (0 : ℝ) 1, f x) = ∑ g : FareyGap n, ∫ x in g.interval, f x := by
  rw [← FareyGap.union_intervals hn]
  refine integral_iUnion_fintype (fun _ => measurableSet_Ico) FareyGap.disjoint_intervals ?_
  intro g
  exact hf.mono_set fun _ hx => ⟨g.left_nonneg.trans hx.1, hx.2.trans_le g.right_le_one⟩

lemma section_of_orbit (n : ℕ) (hn : 0 < n) (x : ℝ) (g : FareyGap n) :
    ((orbitMatrix n hn.ne' x : LatticeGroup) : LatticeSpace) =
      (sectionMatrix ((g.q : ℝ) / n) ((g.s : ℝ) / n) ((n : ℝ)^2 * (x - g.left))
        (div_ne_zero (by exact_mod_cast g.q_pos.ne') (by exact_mod_cast hn.ne')) : LatticeGroup) := by
  unfold FareyGap.left
  rw [← orbit_mul_fareyBasis n hn.ne' x g.q_pos g.det_eq]
  apply QuotientGroup.eq.mpr
  rw [inv_mul_cancel_left]
  exact ⟨fareyBasis g.p g.q g.r g.s g.det_eq, rfl⟩


open Matrix.SpecialLinearGroup

lemma diag2_mul_explicit (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (diag2 u hu : LatticeGroup) * diag2 v hv = diag2 (u * v) (mul_ne_zero hu hv) := by
  apply Subtype.ext
  simp only [coe_mul, diag2_coe, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp [_root_.mul_inv_rev, mul_comm]

lemma diag2_pow_explicit (u : ℝ) (hu : u ≠ 0) (n : ℕ) :
    (diag2 u hu : LatticeGroup) ^ n = diag2 (u ^ n) (pow_ne_zero n hu) := by
  induction n with
  | zero =>
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2_coe']
  | succ n ih =>
    rw [pow_succ, ih, diag2_mul_explicit]
    simp only [pow_succ]

lemma conj_transvection_upper (a : ℝ) (ha : a ≠ 0) (t : ℝ) :
    (diag2 a ha : LatticeGroup) * SpecialLinearGroup.transvection zero_ne_one t *
      (diag2 a ha)⁻¹ = SpecialLinearGroup.transvection zero_ne_one (a ^ 2 * t) := by
  rw [diag2_inv a ha]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2_coe', SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, ha] <;> ring

lemma conj_transvection_lower (a : ℝ) (ha : a ≠ 0) (t : ℝ) :
    (diag2 a ha : LatticeGroup) * SpecialLinearGroup.transvection one_ne_zero t *
      (diag2 a ha)⁻¹ = SpecialLinearGroup.transvection one_ne_zero ((a⁻¹) ^ 2 * t) := by
  rw [diag2_inv a ha]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2_coe', SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, ha] <;> ring

lemma continuous_transvection {i j : Fin 2} (h : i ≠ j) :
    Continuous (fun t : ℝ => (SpecialLinearGroup.transvection h t : LatticeGroup)) := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ℝ =>
    ((SpecialLinearGroup.transvection h t : LatticeGroup) : Matrix (Fin 2) (Fin 2) ℝ))
  simp only [SpecialLinearGroup.transvection_coe]
  apply continuous_pi fun u => continuous_pi fun v => ?_
  by_cases hui : i = u <;> by_cases hvj : j = v <;>
    simp [Matrix.add_apply, Matrix.single_apply, hui, hvj] <;> fun_prop

/- Diagonal contraction reduces invariance to continuity under translations near the identity. -/
lemma invariant_of_diagonal (μ : Measure LatticeSpace) [IsFiniteMeasure μ]
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ g : LatticeGroup in 𝓝 1,
      ∀ E : Set LatticeSpace, MeasurableSet E →
        |((Measure.map (fun x : LatticeSpace => g • x) μ) E).toReal - (μ E).toReal| < ε)
    (hD : (diag2 (2 : ℝ) (by norm_num) : LatticeGroup) ∈ measureStabilizer μ) :
    ∀ g : LatticeGroup, g ∈ measureStabilizer μ := by
  have hlim (t : ℝ) : Tendsto (fun n : ℕ => (((1 / 2 : ℝ) ^ n) ^ 2) * t) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).pow 2).mul tendsto_const_nhds
  apply Matrix.SL2.transvection_induction (· ∈ measureStabilizer μ) _
    (fun _ _ => (measureStabilizer μ).mul_mem)
  intro i j hij t
  fin_cases i
  · obtain rfl : j = 1 := by fin_cases j <;> tauto
    let a (n : ℕ) := (diag2 (1 / 2 : ℝ) (by norm_num) : LatticeGroup) ^ n
    have ha (n : ℕ) : a n ∈ measureStabilizer μ := by
      apply Subgroup.pow_mem
      convert (measureStabilizer μ).inv_mem hD using 1
      rw [diag2_inv]
      congr 1
      norm_num
    apply stabilizer_of_contracting_conjugates μ hc _ a ha
    simp only [a, diag2_pow_explicit, conj_transvection_upper]
    simpa [Function.comp_def] using (continuous_transvection (zero_ne_one : (0 : Fin 2) ≠ 1)).continuousAt.tendsto.comp
      (hlim t)
  · obtain rfl : j = 0 := by fin_cases j <;> tauto
    let a (n : ℕ) := (diag2 (2 : ℝ) (by norm_num) : LatticeGroup) ^ n
    have ha (n : ℕ) : a n ∈ measureStabilizer μ := (measureStabilizer μ).pow_mem hD n
    apply stabilizer_of_contracting_conjugates μ hc _ a ha
    have hconj (n : ℕ) :
        a n * SpecialLinearGroup.transvection one_ne_zero t * (a n)⁻¹ =
          SpecialLinearGroup.transvection one_ne_zero (((1 / 2 : ℝ) ^ n) ^ 2 * t) := by
      simp [a, diag2_pow_explicit, conj_transvection_lower, inv_pow]
    simp_rw [hconj]
    simpa [Function.comp_def] using (continuous_transvection (one_ne_zero : (1 : Fin 2) ≠ 0)).continuousAt.tendsto.comp
      (hlim t)


noncomputable def sectionPoint (a b u : ℝ) : LatticeSpace :=
  if ha : a = 0 then ((1 : LatticeGroup) : LatticeSpace)
  else (sectionMatrix a b (u / (a * b)) ha : LatticeGroup)

noncomputable def orbitPoint (n : ℕ) (hn : 0 < n) (x : ℝ) : LatticeSpace :=
  (orbitMatrix n hn.ne' x : LatticeGroup)

lemma orbitPoint_gap_change (n : ℕ) (hn : 0 < n) (g : FareyGap n) (u : ℝ) :
    orbitPoint n hn (g.left + (g.right - g.left) * u) =
      sectionPoint ((g.q : ℝ) / n) ((g.s : ℝ) / n) u := by
  have hq : (g.q : ℝ) ≠ 0 := by exact_mod_cast g.q_pos.ne'
  have hs : (g.s : ℝ) ≠ 0 := by exact_mod_cast g.s_pos.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hqn := div_ne_zero hq hn'
  simp only [orbitPoint, sectionPoint, dif_neg hqn]
  rw [section_of_orbit n hn _ g]
  congr 2
  rw [g.right_sub_left, add_sub_cancel_left]
  field_simp

lemma orbitPoint_double (n : ℕ) (hn : 0 < n) (x : ℝ) :
    (diag2 (2 : ℝ) (by norm_num) : LatticeGroup) • orbitPoint n hn x =
      orbitPoint (2 * n) (by omega) x := by
  have h : (diag2 (2 : ℝ) (by norm_num) : LatticeGroup) * orbitMatrix n hn.ne' x =
      orbitMatrix (2 * n) (by omega) x := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, diag2_coe']
    ext i j
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    fin_cases i <;> fin_cases j <;>
      simp [orbitMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, Nat.cast_mul] <;> field_simp <;> ring
  exact congrArg (fun g : LatticeGroup => (g : LatticeSpace)) h

lemma integral_orbit_as_gap_sum (n : ℕ) (hn : 0 < n) (f : LatticeSpace → ℝ)
    (hf : IntegrableOn (fun x => f (orbitPoint n hn x)) (Ico 0 1)) :
    (∫ x in Ico (0 : ℝ) 1, f (orbitPoint n hn x)) =
      ∑ g : FareyGap n, ((g.q : ℝ) * (g.s : ℝ))⁻¹ *
        ∫ u in (0 : ℝ)..1, f (sectionPoint ((g.q : ℝ) / n) ((g.s : ℝ) / n) u) := by
  rw [integral_over_gaps n hn _ hf]
  apply Finset.sum_congr rfl
  intro g _
  simp_rw [← orbitPoint_gap_change n hn g]
  rw [← g.right_sub_left, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_add_mul (fun x => f (orbitPoint n hn x))]
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel]
  rw [intervalIntegral.integral_of_le g.left_lt_right.le, FareyGap.interval]
  apply setIntegral_congr_set
  exact (Ioo_ae_eq_Ico (μ := volume) (a := g.left) (b := g.right)).symm.trans Ioo_ae_eq_Ioc


noncomputable def scaledCell (e : ℝ) (i : ℤ) : Set ℝ :=
  Ioc (e * ((i : ℝ) - 1)) (e * i)

lemma mem_scaledCell_iff_ceil {e x : ℝ} (he : 0 < e) (i : ℤ) :
    x ∈ scaledCell e i ↔ ⌈x / e⌉ = i := by
  rw [le_antisymm_iff, Int.ceil_le, Int.le_ceil_iff]
  simp only [scaledCell, Set.mem_Ioc, lt_div_iff₀ he, div_le_iff₀ he]
  rw [mul_comm ((i : ℝ) - 1), mul_comm (i : ℝ), and_comm]

lemma volume_scaledCell (e : ℝ) (i : ℤ) :
    volume (scaledCell e i) = ENNReal.ofReal e := by
  rw [scaledCell, Real.volume_Ioc]
  congr 1
  ring

noncomputable def gridCells (e : ℝ) (k : ℤ × ℤ) : Set (ℝ × ℝ) :=
  scaledCell e k.1 ×ˢ scaledCell e k.2

noncomputable def lowerSquare (a : ℝ) : Set (ℝ × ℝ) :=
  Ioc 0 a ×ˢ Ioc 0 a

lemma measurable_gridCells (e : ℝ) (k : ℤ × ℤ) :
    MeasurableSet (gridCells e k) := measurableSet_Ioc.prod measurableSet_Ioc

lemma cell_union_eq_square (e : ℝ) (he : 0 < e) (m : ℤ) :
    (⋃ k : ↥(Finset.Icc (1 : ℤ) m ×ˢ Finset.Icc (1 : ℤ) m), gridCells e k.val) =
      lowerSquare (e * m) := by
  ext x
  simp only [Set.mem_iUnion, gridCells, scaledCell, lowerSquare, Set.mem_prod, Set.mem_Ioc]
  constructor
  · rintro ⟨k, hx, hy⟩
    have hk := Finset.mem_product.mp k.property
    have hk₁ := Finset.mem_Icc.mp hk.1
    have hk₂ := Finset.mem_Icc.mp hk.2
    have h₁ : (1 : ℝ) ≤ (k.val.1 : ℝ) := by exact_mod_cast hk₁.1
    have h₂ : (1 : ℝ) ≤ (k.val.2 : ℝ) := by exact_mod_cast hk₂.1
    have hm₁ : (k.val.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk₁.2
    have hm₂ : (k.val.2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk₂.2
    exact ⟨⟨(mul_nonneg he.le (sub_nonneg.mpr h₁)).trans_lt hx.1,
      hx.2.trans (mul_le_mul_of_nonneg_left hm₁ he.le)⟩,
      ⟨(mul_nonneg he.le (sub_nonneg.mpr h₂)).trans_lt hy.1,
      hy.2.trans (mul_le_mul_of_nonneg_left hm₂ he.le)⟩⟩
  · rintro ⟨hx, hy⟩
    have choose_cell (z : ℝ) (hz : 0 < z ∧ z ≤ e * m) :
        ∃ i ∈ Finset.Icc (1 : ℤ) m, z ∈ scaledCell e i := by
      refine ⟨⌈z / e⌉, Finset.mem_Icc.mpr ⟨Int.one_le_ceil_iff.mpr (div_pos hz.1 he),
        Int.ceil_le.mpr ?_⟩, (mem_scaledCell_iff_ceil he _).mpr rfl⟩
      rw [div_le_iff₀ he, mul_comm]
      exact hz.2
    obtain ⟨i, hi, hxi⟩ := choose_cell x.1 hx
    obtain ⟨j, hj, hyj⟩ := choose_cell x.2 hy
    exact ⟨⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩⟩, hxi, hyj⟩

lemma cell_disjoint {e : ℝ} (he : 0 < e) :
    Pairwise (fun k l : ℤ × ℤ => Disjoint (gridCells e k) (gridCells e l)) := by
  intro k l hkl
  apply disjoint_left.mpr
  rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨hx', hy'⟩
  exact hkl (Prod.ext
    (((mem_scaledCell_iff_ceil he _).mp hx).symm.trans ((mem_scaledCell_iff_ceil he _).mp hx'))
    (((mem_scaledCell_iff_ceil he _).mp hy).symm.trans ((mem_scaledCell_iff_ceil he _).mp hy')))

noncomputable def roundUp (e x : ℝ) : ℝ :=
  e * ((⌈x / e⌉ : ℤ) : ℝ)

lemma roundUp_bounds {e x : ℝ} (he : 0 < e) :
    x ≤ roundUp e x ∧ roundUp e x < x + e := by
  have hlo := Int.le_ceil (x / e)
  have hhi := Int.ceil_lt_add_one (x / e)
  have hm₁ := (div_le_iff₀ he).mp hlo
  have hm₂ := mul_lt_mul_of_pos_left hhi he
  have hx : e * (x / e) = x := by field_simp
  rw [mul_add, hx, mul_one] at hm₂
  exact ⟨by simpa [roundUp, mul_comm] using hm₁, by simpa [roundUp] using hm₂⟩

lemma roundUp_tendsto (x : ℝ) {e : ℕ → ℝ}
    (he : ∀ᶠ n in atTop, 0 < e n) (h₀ : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => roundUp (e n) x) atTop (𝓝 x) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ => x) (h := fun n => x + e n)
  · exact tendsto_const_nhds
  · simpa using tendsto_const_nhds.add h₀
  · exact he.mono fun _ hn => (roundUp_bounds hn).1
  · exact he.mono fun _ hn => (roundUp_bounds hn).2.le

lemma measurable_roundUp (e : ℝ) : Measurable (roundUp e) := by
  unfold roundUp
  exact measurable_const.mul ((measurable_of_countable (f := ((↑) : ℤ → ℝ))).comp (Int.measurable_ceil.comp
    (measurable_id.div_const e)))

lemma grid_integral_eq_sum (e : ℝ) (he : 0 < e) (m : ℤ) (f : ℝ × ℝ → ℝ) :
    (∫ x in lowerSquare (e * m), f (roundUp e x.1, roundUp e x.2)) =
      e ^ 2 * ∑ k ∈ Finset.Icc (1 : ℤ) m ×ˢ Finset.Icc (1 : ℤ) m,
        f (e * k.1, e * k.2) := by
  classical
  let I := Finset.Icc (1 : ℤ) m ×ˢ Finset.Icc (1 : ℤ) m
  have hconst (k : ↥I) :
      EqOn (fun x => f (roundUp e x.1, roundUp e x.2))
        (fun _ => f (e * k.val.1, e * k.val.2)) (gridCells e k) := by
    intro x hx
    dsimp only
    simp only [roundUp, (mem_scaledCell_iff_ceil he _).mp hx.1,
      (mem_scaledCell_iff_ceil he _).mp hx.2]
  rw [← cell_union_eq_square e he m]
  rw [integral_iUnion_fintype (ι := ↥I) (s := fun k => gridCells e k.val)
    (fun k => measurable_gridCells e k.val)
    (fun _ _ h => cell_disjoint he (Subtype.val_injective.ne h))]
  · rw [Finset.mul_sum, ← Finset.sum_attach I]
    change _ = ∑ k ∈ I.attach, e ^ 2 * f (e * (k.val.1 : ℝ), e * (k.val.2 : ℝ))
    rw [Finset.attach_eq_univ]
    apply Finset.sum_congr rfl
    intro k _
    rw [setIntegral_congr_fun (measurable_gridCells e k) (hconst k), setIntegral_const]
    rw [measureReal_def, gridCells, Measure.volume_eq_prod, Measure.prod_prod, volume_scaledCell,
      volume_scaledCell, ENNReal.toReal_mul, ENNReal.toReal_ofReal he.le, sq, smul_eq_mul]
  · intro k
    apply IntegrableOn.congr_fun _ (hconst k).symm (measurable_gridCells e k)
    apply integrableOn_const
    · change ((volume : Measure ℝ).prod volume) _ ≠ ⊤
      rw [gridCells, Measure.prod_prod, volume_scaledCell, volume_scaledCell]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · exact ENNReal.coe_ne_top


noncomputable def gridMesh (d n : ℕ) : ℝ := (d : ℝ) / (n : ℝ)

lemma gridMesh_tendsto (d : ℕ) : Tendsto (gridMesh d) atTop (𝓝 0) := by
  unfold gridMesh
  simp_rw [div_eq_mul_inv]
  simpa using
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (d : ℝ)

lemma gridMesh_mul_div_bounds {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    1 - gridMesh d n < gridMesh d n * ((n / d : ℕ) : ℝ) ∧
      gridMesh d n * ((n / d : ℕ) : ℝ) ≤ 1 := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hrem : ((n % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt n hd
  have hdiv : (d : ℝ) * ((n / d : ℕ) : ℝ) + (n % d : ℕ) = n := by
    exact_mod_cast (Nat.add_comm _ _).trans (Nat.mod_add_div n d)
  unfold gridMesh
  rw [div_mul_eq_mul_div]
  constructor
  · rw [sub_div' hnr.ne']
    exact (div_lt_div_iff_of_pos_right hnr).mpr (by linarith)
  · apply (div_le_one hnr).mpr
    have hrem₀ : (0 : ℝ) ≤ (n % d : ℕ) := by positivity
    linarith

lemma gridSquare_tendsto {d : ℕ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => gridMesh d n * ((n / d : ℕ) : ℝ)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n => 1 - gridMesh d n) (h := fun _ => 1)
  · simpa using tendsto_const_nhds.sub (gridMesh_tendsto d)
  · exact tendsto_const_nhds
  · exact (eventually_gt_atTop (0 : ℕ)).mono fun _ hn =>
      (gridMesh_mul_div_bounds hd hn).1.le
  · exact (eventually_gt_atTop (0 : ℕ)).mono fun _ hn =>
      (gridMesh_mul_div_bounds hd hn).2

noncomputable def gridAverage (d n : ℕ) (f : ℝ × ℝ → ℝ) : ℝ :=
  gridMesh d n ^ 2 * ∑ k ∈ Finset.Icc (1 : ℤ) (n / d : ℕ) ×ˢ
    Finset.Icc (1 : ℤ) (n / d : ℕ), f (gridMesh d n * k.1, gridMesh d n * k.2)

lemma gridAverage_tendsto {d : ℕ} (hd : 0 < d) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hcont : ∀ᵐ x ∂volume.restrict (lowerSquare 1), ContinuousAt f x) :
    Tendsto (fun n : ℕ => gridAverage d n f) atTop
      (𝓝 (∫ x in lowerSquare (1 : ℝ), f x)) := by
  let e := gridMesh d
  let u (n : ℕ) := e n * ((n / d : ℕ) : ℝ)
  let f' n := (lowerSquare (u n)).indicator
    (fun x : ℝ × ℝ => f (roundUp (e n) x.1, roundUp (e n) x.2))
  have hμ : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (lowerSquare 1)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    change ((volume : Measure ℝ).prod volume) (lowerSquare 1) < ⊤
    simp [lowerSquare, Measure.prod_prod, Real.volume_Ioc]
  have hu : Tendsto u atTop (𝓝 1) := gridSquare_tendsto hd
  have he0 : Tendsto e atTop (𝓝 0) := gridMesh_tendsto d
  have he : ∀ᶠ n in atTop, 0 < e n := (eventually_gt_atTop (0 : ℕ)).mono fun n hn =>
    div_pos (by exact_mod_cast hd) (by exact_mod_cast hn)
  have hm (n : ℕ) : Measurable (f' n) :=
    (hf.comp (((measurable_roundUp _).comp measurable_fst).prodMk
      ((measurable_roundUp _).comp measurable_snd))).indicator
      (measurableSet_Ioc.prod measurableSet_Ioc)
  have hae : ∀ᵐ x ∂volume.restrict (lowerSquare 1), x ∈ Ioo 0 1 ×ˢ Ioo 0 1 := by
    have hEq : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) =ᵐ[(volume : Measure (ℝ × ℝ))]
        lowerSquare 1 := by
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc
    rw [← Measure.restrict_congr_set hEq]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have ht : Tendsto (fun n => ∫ x in lowerSquare (1 : ℝ), f' n x)
      atTop (𝓝 (∫ x in lowerSquare (1 : ℝ), f x)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hm n).aestronglyMeasurable) (integrable_const C)
    · intro n
      apply ae_of_all
      intro x
      by_cases h : x ∈ lowerSquare (u n)
      · simpa [f', h] using hC (roundUp (e n) x.1, roundUp (e n) x.2)
      · simpa [f', h] using (norm_nonneg (f x)).trans (hC x)
    · filter_upwards [hae, hcont] with x hx hxcont
      have hmem : ∀ᶠ n in atTop, x ∈ lowerSquare (u n) := by
        filter_upwards [hu.eventually (lt_mem_nhds hx.1.2),
          hu.eventually (lt_mem_nhds hx.2.2)] with n hnx hny
        exact ⟨⟨hx.1.1, hnx.le⟩, ⟨hx.2.1, hny.le⟩⟩
      have hcomp := hxcont.tendsto.comp
        ((roundUp_tendsto x.1 he he0).prodMk_nhds (roundUp_tendsto x.2 he he0))
      exact hcomp.congr' (hmem.mono fun n hn => by simp [f', hn, Function.comp_def])
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hen : 0 < e n := div_pos (by exact_mod_cast hd) (by exact_mod_cast hn)
  have hu_le : u n ≤ 1 := (gridMesh_mul_div_bounds hd hn).2
  have hsub : lowerSquare (u n) ⊆ lowerSquare (1 : ℝ) := fun x hx =>
    ⟨⟨hx.1.1, hx.1.2.trans hu_le⟩, ⟨hx.2.1, hx.2.2.trans hu_le⟩⟩
  dsimp only [f']
  have hmeas : MeasurableSet (lowerSquare (u n)) := measurableSet_Ioc.prod measurableSet_Ioc
  rw [integral_indicator hmeas, Measure.restrict_restrict hmeas, inter_eq_left.mpr hsub]
  exact grid_integral_eq_sum (e n) hen (n / d : ℕ) f


def natSquare (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 n ×ˢ Finset.Icc 1 n

lemma gridAverage_as_nats (d n : ℕ) (f : ℝ × ℝ → ℝ) :
    gridAverage d n f =
      gridMesh d n ^ 2 * ∑ k ∈ natSquare (n / d),
        f (gridMesh d n * k.1, gridMesh d n * k.2) := by
  unfold gridAverage
  congr 1
  symm
  refine Finset.sum_bij (fun k _ => ((k.1 : ℤ), (k.2 : ℤ))) ?_ ?_ ?_ ?_
  · intro k hk
    simpa [natSquare, ← Int.natCast_ediv] using hk
  · intro k hk l hl h
    exact Prod.ext (Int.ofNat_inj.mp (congrArg Prod.fst h))
      (Int.ofNat_inj.mp (congrArg Prod.snd h))
  · intro k hk
    have ⟨hk₁, hk₂⟩ := Finset.mem_product.mp hk
    have ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk₁
    have ⟨hlo', hhi'⟩ := Finset.mem_Icc.mp hk₂
    refine ⟨(k.1.toNat, k.2.toNat), ?_, ?_⟩
    · simp only [natSquare, Finset.mem_product, Finset.mem_Icc]
      omega
    · exact Prod.ext (Int.toNat_of_nonneg (by omega)) (Int.toNat_of_nonneg (by omega))
  · simp

noncomputable def mobiusDensity : ℝ :=
  ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2

noncomputable def coprimeAverage (n : ℕ) (f : ℝ × ℝ → ℝ) : ℝ :=
  (∑ k ∈ (natSquare n).filter (fun k => Nat.Coprime k.1 k.2),
    f ((k.1 : ℝ) / n, (k.2 : ℝ) / n)) / (n : ℝ)^2

/- Möbius inversion converts the coprime sum to ordinary rectangular Riemann sums. -/
lemma mobius_coprime_sum {i j n : ℕ} (hi : 0 < i) (hi' : i ≤ n) :
    (∑ d ∈ Finset.Icc 1 n,
      (if d ∣ i ∧ d ∣ j then (ArithmeticFunction.moebius d : ℝ) else 0)) =
      if Nat.Coprime i j then 1 else 0 := by
  have hG : i.gcd j ≠ 0 := by
    intro h
    exact hi.ne' (Nat.gcd_eq_zero_iff.mp h).1
  have hD : (Finset.Icc 1 n).filter (fun d => d ∣ i ∧ d ∣ j) = (i.gcd j).divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · intro hd; exact ⟨hd.2, hG⟩
    · intro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hi, (Nat.le_of_dvd hi hd.1).trans hi'⟩, hd⟩
  rw [← Finset.sum_filter, hD, ← Int.cast_sum]
  have hm := congrArg (fun h : ArithmeticFunction ℤ => h (i.gcd j))
    ArithmeticFunction.coe_zeta_mul_moebius
  change ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * ArithmeticFunction.moebius)
    (i.gcd j) = _ at hm
  rw [ArithmeticFunction.coe_zeta_mul_apply] at hm
  rw [hm]
  simp [ArithmeticFunction.one_apply, Nat.Coprime]

lemma dilate_natSquare_sum (d n : ℕ) (hd : 0 < d) (f : ℝ × ℝ → ℝ) :
    (∑ k ∈ (natSquare n).filter (fun k => d ∣ k.1 ∧ d ∣ k.2),
        f ((k.1 : ℝ) / n, (k.2 : ℝ) / n)) =
      ∑ k ∈ natSquare (n / d), f (gridMesh d n * k.1, gridMesh d n * k.2) := by
  symm
  refine Finset.sum_bij (fun k _ => (d * k.1, d * k.2)) ?_ ?_ ?_ ?_
  · intro k hk
    have ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ :
        (1 ≤ k.1 ∧ k.1 ≤ n / d) ∧ (1 ≤ k.2 ∧ k.2 ≤ n / d) := by
      simpa [natSquare] using hk
    have hL (i : ℕ) (hi : 1 ≤ i) : 1 ≤ d * i := Nat.mul_pos hd hi
    have hR (i : ℕ) (hi : i ≤ n / d) : d * i ≤ n := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp hi
    simp [natSquare, hL _ h₁, hL _ h₃, hR _ h₂, hR _ h₄]
  · intro k _ l _ h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.fst h))
      (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.snd h))
  · rintro ⟨a, b⟩ hk
    obtain ⟨⟨⟨ha, han⟩, ⟨hb, hbn⟩⟩, ⟨⟨c, hc⟩, ⟨e, he⟩⟩⟩ :
        ((1 ≤ a ∧ a ≤ n) ∧ (1 ≤ b ∧ b ≤ n)) ∧ (d ∣ a ∧ d ∣ b) := by
      simpa [natSquare] using hk
    subst a
    subst b
    refine ⟨(c, e), ?_, rfl⟩
    simp only [natSquare, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨by by_contra! h; interval_cases c; simp at ha,
      (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩,
      ⟨by by_contra! h; interval_cases e; simp at hb,
      (Nat.le_div_iff_mul_le hd).mpr (by rwa [mul_comm])⟩⟩
  · intro k _
    simp only [gridMesh, Nat.cast_mul]
    congr 1 <;> ext <;> ring

lemma coprimeAverage_eq_mobius (n : ℕ) (hn : 0 < n) (f : ℝ × ℝ → ℝ) :
    coprimeAverage n f =
      ∑' d : ℕ, ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2) * gridAverage d n f := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [tsum_eq_sum (s := Finset.Icc 1 n)]
  · unfold coprimeAverage
    rw [Finset.sum_filter, Finset.sum_div]
    trans ∑ k ∈ natSquare n, ∑ d ∈ Finset.Icc 1 n,
      (if d ∣ k.1 ∧ d ∣ k.2 then (ArithmeticFunction.moebius d : ℝ) else 0) *
        (f ((k.1 : ℝ) / n, (k.2 : ℝ) / n) / (n : ℝ)^2)
    · apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_Icc.mp (Finset.mem_product.mp hk).1
      rw [← Finset.sum_mul, mobius_coprime_sum hk'.1 hk'.2]
      split_ifs <;> simp
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      have hd₀ := (Finset.mem_Icc.mp hd).1
      have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      simp only [ite_mul, zero_mul, mul_div_assoc]
      rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_div,
        dilate_natSquare_sum d n hd₀ f, gridAverage_as_nats]
      unfold gridMesh
      field_simp
  · intro d hd
    by_cases hd₀ : d = 0
    · simp [hd₀]
    · have hnd : n < d := by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hd
        omega
      simp [gridAverage, Nat.div_eq_of_lt hnd]


lemma norm_gridAverage_le {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {f : ℝ × ℝ → ℝ} {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖gridAverage d n f‖ ≤ C := by
  have hC₀ : 0 ≤ C := (norm_nonneg (f (0, 0))).trans (hC (0, 0))
  have he : 0 ≤ gridMesh d n := by unfold gridMesh; positivity
  have hprod := (gridMesh_mul_div_bounds hd hn).2
  rw [gridAverage_as_nats, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun k _ => hC _) (sq_nonneg _)).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, natSquare, Finset.card_product, Nat.card_Icc]
  rw [Nat.add_sub_cancel, Nat.cast_mul, ← sq]
  have hprodn : 0 ≤ gridMesh d n * ((n / d : ℕ) : ℝ) := by positivity
  calc
    _ = (gridMesh d n * ((n / d : ℕ) : ℝ)) ^ 2 * C := by ring
    _ ≤ 1 ^ 2 * C := by gcongr
    _ = C := by simp

lemma coprimeAverage_tendsto {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C)
    (hcont : ∀ᵐ x ∂volume.restrict (lowerSquare 1), ContinuousAt f x) :
    Tendsto (fun n : ℕ => coprimeAverage n f) atTop
      (𝓝 (mobiusDensity * ∫ x in lowerSquare (1 : ℝ), f x)) := by
  unfold mobiusDensity
  rw [← tsum_mul_right]
  have hconv (d : ℕ) : Tendsto
      (fun n : ℕ => ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2) * gridAverage d n f)
      atTop (𝓝 (((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2) *
        ∫ x in lowerSquare (1 : ℝ), f x)) := by
    by_cases hd : d = 0
    · subst d; simp
    · exact (gridAverage_tendsto (Nat.pos_of_ne_zero hd) hf hC hcont).const_mul _
  have hC₀ : 0 ≤ C := (norm_nonneg (f (0, 0))).trans (hC (0, 0))
  have hdom : ∀ᶠ n : ℕ in atTop, ∀ d : ℕ,
      ‖((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)^2) * gridAverage d n f‖ ≤
        (1 / (d : ℝ)^2) * C := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn d
    by_cases hd : d = 0
    · subst d; simp
    · have hμ : ‖(ArithmeticFunction.moebius d : ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, ← Int.cast_abs]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      rw [norm_mul, norm_div, Real.norm_of_nonneg (sq_nonneg _)]
      gcongr
      exact norm_gridAverage_le (Nat.pos_of_ne_zero hd) hn hC
  have hsum : Summable (fun d : ℕ => (1 / (d : ℝ)^2) * C) :=
    ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).mul_right C |>.congr
      (by simp [one_div])
  refine (tendsto_tsum_of_dominated_convergence hsum hconv hdom).congr' ?_
  exact (eventually_gt_atTop (0 : ℕ)).mono fun n hn => (coprimeAverage_eq_mobius n hn f).symm


abbrev ColumnPair := (Fin 2 → ℝ) × (Fin 2 → ℝ)

def columnsMatrix (c : ColumnPair) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j => ![c.1 i, c.2 i] j)

lemma continuous_columnsMatrix : Continuous columnsMatrix := by
  apply continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases j
  · exact (_root_.continuous_apply i).comp continuous_fst
  · exact (_root_.continuous_apply i).comp continuous_snd

def leftColumns (g : LatticeGroup) (c : ColumnPair) : ColumnPair :=
  ((g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ c.1, (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ c.2)

lemma columnsMatrix_leftColumns (g : LatticeGroup) (c : ColumnPair) :
    columnsMatrix (leftColumns g c) = (g : Matrix (Fin 2) (Fin 2) ℝ) * columnsMatrix c := by
  ext i j
  fin_cases j <;> rfl

lemma continuous_leftColumns_uncurry :
    Continuous (fun gc : LatticeGroup × ColumnPair => leftColumns gc.1 gc.2) := by
  have h (i : Fin 2) (f : ColumnPair → Fin 2 → ℝ) (hf : Continuous f) :
      Continuous (fun gc : LatticeGroup × ColumnPair =>
        ((gc.1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ f gc.2) i) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (((continuous_matrix_entry i 0).comp continuous_fst).mul
      ((_root_.continuous_apply 0).comp (hf.comp continuous_snd))).add
      (((continuous_matrix_entry i 1).comp continuous_fst).mul
        ((_root_.continuous_apply 1).comp (hf.comp continuous_snd)))
  exact (continuous_pi fun i => h i Prod.fst continuous_fst).prodMk
    (continuous_pi fun i => h i Prod.snd continuous_snd)

def leftColumnsMap (g : LatticeGroup) : C(ColumnPair, ColumnPair) :=
  ⟨leftColumns g, continuous_leftColumns_uncurry.comp (continuous_const.prodMk continuous_id)⟩

lemma continuous_leftColumnsMap : Continuous leftColumnsMap :=
  ContinuousMap.continuous_of_continuous_uncurry _ continuous_leftColumns_uncurry

lemma leftColumns_mul (g h : LatticeGroup) (c : ColumnPair) :
    leftColumns (g * h) c = leftColumns g (leftColumns h c) := by
  simp only [leftColumns, Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

lemma leftColumns_one (c : ColumnPair) : leftColumns 1 c = c := by
  simp [leftColumns]

lemma leftColumns_preserving (g : LatticeGroup) :
    MeasurePreserving (leftColumns g) volume volume := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := g
  have hdet : A.det = 1 := g.property
  have hp : MeasurePreserving (A *ᵥ ·) volume volume := by
    change MeasurePreserving (A.toLin') volume volume
    refine ⟨A.toLin'.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (hdet ▸ one_ne_zero), hdet]
    simp
  exact hp.prod hp

noncomputable def normalizePositiveColumns (c : ColumnPair)
    (h : 0 < (columnsMatrix c).det) : LatticeGroup :=
  ⟨(Real.sqrt (columnsMatrix c).det)⁻¹ • columnsMatrix c, by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']⟩

noncomputable def normalizeColumns (c : ColumnPair) : LatticeGroup :=
  if h : 0 < (columnsMatrix c).det then normalizePositiveColumns c h else 1

lemma det_leftColumns (g : LatticeGroup) (c : ColumnPair) :
    (columnsMatrix (leftColumns g c)).det = (columnsMatrix c).det := by
  rw [columnsMatrix_leftColumns, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, one_mul]

lemma normalizeColumns_left (g : LatticeGroup) (c : ColumnPair) (hc : 0 < (columnsMatrix c).det) :
    normalizeColumns (leftColumns g c) = g * normalizeColumns c := by
  have hc' : 0 < (columnsMatrix (leftColumns g c)).det := det_leftColumns g c ▸ hc
  rw [normalizeColumns, dif_pos hc', normalizeColumns, dif_pos hc]
  apply Subtype.ext
  change (Real.sqrt (columnsMatrix (leftColumns g c)).det)⁻¹ •
    columnsMatrix (leftColumns g c) = (g : Matrix (Fin 2) (Fin 2) ℝ) *
      ((Real.sqrt (columnsMatrix c).det)⁻¹ • columnsMatrix c)
  rw [det_leftColumns, columnsMatrix_leftColumns, Matrix.mul_smul]

lemma measurable_normalizeColumns : Measurable normalizeColumns := by
  let S : Set ColumnPair := {c | 0 < (columnsMatrix c).det}
  have hd : Continuous (fun c : ColumnPair => (columnsMatrix c).det) :=
    continuous_columnsMatrix.matrix_det
  have hS : MeasurableSet S := (isOpen_lt continuous_const hd).measurableSet
  refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
  · apply Continuous.measurable
    apply Continuous.subtype_mk
    have hp (c : S) : 0 < (columnsMatrix c.val).det := c.property
    change Continuous (fun c : S => (normalizeColumns c.val).val)
    have hx : (fun c : S => (normalizeColumns c.val).val) =
        (fun c : S => (Real.sqrt (columnsMatrix c.val).det)⁻¹ • columnsMatrix c.val) := by
      funext c
      rw [normalizeColumns, dif_pos (hp c)]
      rfl
    rw [hx]
    have ht : Continuous (fun c : S => Real.sqrt ((columnsMatrix c.val).det)) :=
      Real.continuous_sqrt.comp (hd.comp continuous_subtype_val)
    exact (ht.inv₀ (fun c => Real.sqrt_ne_zero'.mpr (hp c))).smul
      (continuous_columnsMatrix.comp continuous_subtype_val)
  · have hz (c : ↥(Sᶜ)) : ¬ 0 < (columnsMatrix c.val).det := c.property
    have hEq : (fun c : ↥(Sᶜ) => normalizeColumns c.val) = fun _ => 1 := by
      funext c
      rw [normalizeColumns, dif_neg (hz c)]
    change Measurable (fun c : ↥(Sᶜ) => normalizeColumns c.val)
    rw [hEq]
    exact measurable_const

noncomputable def quotientColumns (c : ColumnPair) : LatticeSpace :=
  (normalizeColumns c : LatticeGroup)

lemma measurable_quotientColumns : Measurable quotientColumns :=
  QuotientGroup.continuous_mk.measurable.comp measurable_normalizeColumns

lemma quotientColumns_left (g : LatticeGroup) (c : ColumnPair) (hc : 0 < (columnsMatrix c).det) :
    quotientColumns (leftColumns g c) = g • quotientColumns c := by
  unfold quotientColumns
  rw [normalizeColumns_left g c hc]
  rfl

def triangle : Set (ℝ × ℝ) :=
  {ab | ab ∈ lowerSquare 1 ∧ 1 < ab.1 + ab.2}

lemma measurable_triangle : MeasurableSet triangle := by
  exact (measurableSet_Ioc.prod measurableSet_Ioc).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))

def chartDomain : Set ColumnPair :=
  {c | (c.1 0, c.1 1) ∈ triangle ∧ c.2 0 ∈ Ioc 0 1 ∧ c.2 1 ∈ Ioc 1 2}

lemma measurable_chartDomain : MeasurableSet chartDomain := by
  refine (measurable_triangle.preimage ?_).inter
    ((measurableSet_Ioc.preimage ?_).inter (measurableSet_Ioc.preimage ?_))
  · exact ((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((measurable_pi_apply 1).comp measurable_fst)
  · exact (measurable_pi_apply 0).comp measurable_snd
  · exact (measurable_pi_apply 1).comp measurable_snd

noncomputable def liftChart (c : ColumnPair) : ColumnPair :=
  (![c.2 1 * (1 - c.2 0) / c.1 0, c.2 1 * c.1 1],
   ![-c.2 1 * c.2 0 / c.1 1, c.2 1 * c.1 0])

lemma measurable_liftChart : Measurable liftChart := by
  unfold liftChart
  fun_prop

noncomputable def unliftChart (c : ColumnPair) : ColumnPair :=
  let D := (columnsMatrix c).det
  (![c.2 1 / Real.sqrt D, c.1 1 / Real.sqrt D],
   ![-c.2 0 * c.1 1 / D, Real.sqrt D])

lemma det_liftChart (c : ColumnPair) (ha : c.1 0 ≠ 0) (hb : c.1 1 ≠ 0) :
    (columnsMatrix (liftChart c)).det = (c.2 1)^2 := by
  rw [Matrix.det_fin_two]
  simp [columnsMatrix, liftChart]
  field_simp
  ring

lemma unliftChart_liftChart (c : ColumnPair) (hc : c ∈ chartDomain) :
    unliftChart (liftChart c) = c := by
  have ha : 0 < c.1 0 := hc.1.1.1.1
  have hb : 0 < c.1 1 := hc.1.1.2.1
  have ht : 0 < c.2 1 := zero_lt_one.trans hc.2.2.1
  unfold unliftChart
  simp only [det_liftChart c ha.ne' hb.ne', Real.sqrt_sq ht.le]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [liftChart, ha.ne', hb.ne', ht.ne'] <;> field_simp <;> ring

lemma differentiableOn_unliftChart : DifferentiableOn ℝ unliftChart
    {c | 0 < (columnsMatrix c).det} := by
  have hdet : Differentiable ℝ (fun c : ColumnPair => (columnsMatrix c).det) := by
    simp only [Matrix.det_fin_two, columnsMatrix, of_apply, cons_val_zero, cons_val_one]
    fun_prop
  intro c hc
  have hc' : 0 < (columnsMatrix c).det := hc
  have hsqrt : DifferentiableAt ℝ (fun c : ColumnPair => Real.sqrt (columnsMatrix c).det) c :=
    (Real.hasDerivAt_sqrt hc'.ne').differentiableAt.comp c (hdet c)
  have hsqrt₀ : Real.sqrt (columnsMatrix c).det ≠ 0 := Real.sqrt_ne_zero'.mpr hc'
  apply DifferentiableAt.differentiableWithinAt
  unfold unliftChart
  apply DifferentiableAt.prodMk <;> apply differentiableAt_pi.2 <;> intro i <;> fin_cases i
  · change DifferentiableAt ℝ (fun z : ColumnPair => z.2 1 / Real.sqrt (columnsMatrix z).det) c
    have H : DifferentiableAt ℝ (fun z : ColumnPair => z.2 1) c := by fun_prop
    simp only [div_eq_mul_inv]
    exact H.fun_mul (hsqrt.fun_inv hsqrt₀)
  · change DifferentiableAt ℝ (fun z : ColumnPair => z.1 1 / Real.sqrt (columnsMatrix z).det) c
    have H : DifferentiableAt ℝ (fun z : ColumnPair => z.1 1) c := by fun_prop
    simp only [div_eq_mul_inv]
    exact H.fun_mul (hsqrt.fun_inv hsqrt₀)
  · change DifferentiableAt ℝ (fun z : ColumnPair => -z.2 0 * z.1 1 / (columnsMatrix z).det) c
    have H : DifferentiableAt ℝ (fun z : ColumnPair => -z.2 0 * z.1 1) c := by fun_prop
    simp only [div_eq_mul_inv]
    exact H.fun_mul ((hdet c).fun_inv hc'.ne')
  · exact hsqrt

lemma quotientColumns_liftChart (c : ColumnPair)
    (ha : 0 < c.1 0) (hb : 0 < c.1 1) (ht : 0 < c.2 1) :
    quotientColumns (liftChart c) = sectionPoint (c.1 0) (c.1 1) (c.2 0) := by
  have hd : 0 < (columnsMatrix (liftChart c)).det := by
    rw [det_liftChart c ha.ne' hb.ne']
    positivity
  unfold quotientColumns sectionPoint
  rw [normalizeColumns, dif_pos hd, dif_neg ha.ne']
  congr 1
  apply Subtype.ext
  change (Real.sqrt (columnsMatrix (liftChart c)).det)⁻¹ • columnsMatrix (liftChart c) =
    (sectionMatrix _ _ _ ha.ne').val
  rw [det_liftChart c ha.ne' hb.ne', Real.sqrt_sq ht.le]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sectionMatrix, columnsMatrix, liftChart] <;>
    field_simp <;> ring

/- Add a radial coordinate to the section chart to obtain an absolutely continuous
measure on the space of column pairs. -/
noncomputable def parameterMeasure : Measure ColumnPair :=
  (volume.restrict chartDomain).withDensity
    (fun c => ENNReal.ofReal ((c.1 0 * c.1 1)⁻¹))

noncomputable def liftedMeasure : Measure ColumnPair :=
  Measure.map liftChart parameterMeasure

lemma liftedMeasure_ac : liftedMeasure ≪ (volume : Measure ColumnPair) := by
  refine Measure.AbsolutelyContinuous.mk fun E hE hzero => ?_
  rw [liftedMeasure, Measure.map_apply measurable_liftChart hE]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (measurable_liftChart hE)]
  let S : Set ColumnPair := E ∩ {c | 0 < (columnsMatrix c).det}
  have hs : volume S = 0 := measure_mono_null inter_subset_left hzero
  have : (volume : Measure (Fin 2 → ℝ)).IsAddHaarMeasure :=
    isAddHaarMeasure_volume_pi (Fin 2)
  have : (volume : Measure ColumnPair).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (differentiableOn_unliftChart.mono (show S ⊆ _ from inter_subset_right)) hs
  apply measure_mono_null _ hnull
  intro c hc
  refine ⟨liftChart c, ⟨hc.1, ?_⟩, unliftChart_liftChart c hc.2⟩
  have ha : 0 < c.1 0 := hc.2.1.1.1.1
  have hb : 0 < c.1 1 := hc.2.1.1.2.1
  have ht : 0 < c.2 1 := zero_lt_one.trans hc.2.2.2.1
  change 0 < (columnsMatrix (liftChart c)).det
  rw [det_liftChart c ha.ne' hb.ne']
  positivity


noncomputable def triangleWeight (ab : ℝ × ℝ) : ℝ := (ab.1 * ab.2)⁻¹

lemma measurable_triangleWeight : Measurable triangleWeight :=
  (measurable_fst.mul measurable_snd).inv

noncomputable def triangleMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict triangle).withDensity (fun ab => ENNReal.ofReal (triangleWeight ab))

def firstCusp (δ : ℝ) : Set (ℝ × ℝ) := triangle ∩ {ab | ab.1 ≤ δ}
def secondCusp (δ : ℝ) : Set (ℝ × ℝ) := triangle ∩ {ab | ab.2 ≤ δ}

lemma measurable_firstCusp (δ : ℝ) : MeasurableSet (firstCusp δ) :=
  measurable_triangle.inter (measurableSet_le measurable_fst measurable_const)

lemma measurable_secondCusp (δ : ℝ) : MeasurableSet (secondCusp δ) :=
  measurable_triangle.inter (measurableSet_le measurable_snd measurable_const)

lemma measure_firstCusp_le (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    triangleMeasure (firstCusp δ) ≤ ENNReal.ofReal (2 * δ) := by
  rw [triangleMeasure, withDensity_apply _ (measurable_firstCusp δ),
    Measure.restrict_restrict (measurable_firstCusp δ),
    inter_eq_left.mpr (show firstCusp δ ⊆ triangle from inter_subset_left), ← lintegral_indicator (measurable_firstCusp δ),
    Measure.volume_eq_prod]
  let F := (firstCusp δ).indicator (fun ab => ENNReal.ofReal (triangleWeight ab))
  have hF : Measurable F :=
    measurable_triangleWeight.ennreal_ofReal.indicator (measurable_firstCusp δ)
  rw [lintegral_prod F hF.aemeasurable]
  have hinner (a : ℝ) :
      (∫⁻ b : ℝ, F (a, b)) ≤ (Ioc 0 δ).indicator (fun _ => ENNReal.ofReal 2) a := by
    by_cases ha : a ∈ Ioc 0 δ
    · have ha₀ : 0 < a := ha.1
      have ha₁ : a ≤ 1 / 2 := ha.2.trans hδ'
      rw [Set.indicator_of_mem ha]
      calc
        _ ≤ ∫⁻ b : ℝ, (Ioc (1 - a) 1).indicator (fun _ => ENNReal.ofReal (2 / a)) b := by
          apply lintegral_mono
          intro b
          by_cases hab : (a, b) ∈ firstCusp δ
          · have hb : b ∈ Ioc (1 - a) 1 := ⟨by have := hab.1.2; linarith, hab.1.1.2.2⟩
            have hb₀ : 0 < b := by linarith [hb.1]
            have hb₁ : (1 : ℝ) / 2 ≤ b := by linarith [hb.1]
            rw [Set.indicator_of_mem hb]
            simp only [F, Set.indicator_of_mem hab, triangleWeight]
            apply ENNReal.ofReal_le_ofReal
            rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos ha₀ hb₀) ha₀]
            nlinarith [mul_nonneg ha₀.le (sub_nonneg.mpr hb₁)]
          · simp [F, hab]
        _ = ENNReal.ofReal 2 := by
          rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc]
          rw [show (1 : ℝ) - (1 - a) = a by ring, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
    · rw [Set.indicator_of_notMem ha]
      have hzero : (fun b : ℝ => F (a, b)) = 0 := by
        funext b
        have hn : (a, b) ∉ firstCusp δ := fun h => ha ⟨h.1.1.1.1, h.2⟩
        simp [F, hn]
      rw [hzero]
      exact lintegral_zero.le
  refine (lintegral_mono hinner).trans_eq ?_
  rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

lemma triangleMeasure_swap :
    Measure.map (Prod.swap : ℝ × ℝ → ℝ × ℝ) triangleMeasure = triangleMeasure := by
  ext E hE
  rw [Measure.map_apply measurable_swap hE, triangleMeasure,
    withDensity_apply _ (measurable_swap hE), withDensity_apply _ hE,
    Measure.restrict_restrict (measurable_swap hE), Measure.restrict_restrict hE]
  have hp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    exact Measure.measurePreserving_swap
  have hmeas := measurable_triangleWeight.ennreal_ofReal.indicator (hE.inter measurable_triangle)
  rw [← lintegral_indicator ((measurable_swap hE).inter measurable_triangle),
    ← lintegral_indicator (hE.inter measurable_triangle), ← hp.lintegral_comp hmeas]
  apply lintegral_congr
  rintro ⟨a, b⟩
  change ((Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' E ∩ triangle).indicator _ (a, b) =
    (E ∩ triangle).indicator _ (b, a)
  by_cases h : (a, b) ∈ (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' E ∩ triangle
  · have hswap : (b, a) ∈ E ∩ triangle := by
      have ht := h.2
      exact ⟨h.1, ⟨⟨ht.1.2, ht.1.1⟩, by linarith [ht.2]⟩⟩
    rw [Set.indicator_of_mem h, Set.indicator_of_mem hswap]
    simp [triangleWeight, mul_comm]
  · have hswap : (b, a) ∉ E ∩ triangle := by
      rintro ⟨he, ht⟩
      exact h ⟨he, ⟨⟨ht.1.2, ht.1.1⟩, by linarith [ht.2]⟩⟩
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hswap]

lemma measure_secondCusp_le (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    triangleMeasure (secondCusp δ) ≤ ENNReal.ofReal (2 * δ) := by
  have h : (Prod.swap : ℝ × ℝ → ℝ × ℝ) ⁻¹' firstCusp δ = secondCusp δ := by
    ext ⟨a, b⟩
    simp [firstCusp, secondCusp, triangle, lowerSquare, and_left_comm, and_assoc, add_comm]
  rw [← h, ← Measure.map_apply measurable_swap (measurable_firstCusp δ), triangleMeasure_swap]
  exact measure_firstCusp_le δ hδ hδ'

lemma triangleMeasure_triangle_compl : triangleMeasure triangleᶜ = 0 := by
  rw [triangleMeasure, withDensity_apply _ measurable_triangle.compl,
    Measure.restrict_restrict measurable_triangle.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

lemma triangleMeasure_finite : IsFiniteMeasure triangleMeasure := by
  constructor
  have hInside : triangleMeasure triangle < ⊤ := by
    let T := triangle \ (firstCusp (1 / 2) ∪ secondCusp (1 / 2))
    have hm : MeasurableSet T :=
      measurable_triangle.diff ((measurable_firstCusp _).union (measurable_secondCusp _))
    have hT : triangleMeasure T ≤ 4 := by
      rw [triangleMeasure, withDensity_apply _ hm, Measure.restrict_restrict hm,
        inter_eq_left.mpr sdiff_subset]
      calc
        _ ≤ ∫⁻ _ : ℝ × ℝ in T, 4 := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hm] with p hp
          have hna : p ∉ firstCusp (1 / 2) := fun h => hp.2 (Or.inl h)
          have hnb : p ∉ secondCusp (1 / 2) := fun h => hp.2 (Or.inr h)
          have ha : 1 / 2 < p.1 := lt_of_not_ge fun h => hna ⟨hp.1, h⟩
          have hb : 1 / 2 < p.2 := lt_of_not_ge fun h => hnb ⟨hp.1, h⟩
          have hprod : 0 < p.1 * p.2 := by positivity
          rw [← ENNReal.ofReal_ofNat]
          apply ENNReal.ofReal_le_ofReal
          rw [triangleWeight, inv_eq_one_div, div_le_iff₀ hprod]
          nlinarith [mul_nonneg (show 0 ≤ p.1 - 1 / 2 by linarith)
            (show 0 ≤ p.2 - 1 / 2 by linarith)]
        _ ≤ 4 := by
          rw [lintegral_const, Measure.restrict_apply_univ]
          have hvol : volume T ≤ 1 := by
            refine (measure_mono (show T ⊆ lowerSquare 1 from fun p hp => hp.1.1)).trans_eq ?_
            rw [lowerSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero,
              ENNReal.ofReal_one, one_mul]
          simpa using mul_le_mul_right hvol (4 : ℝ≥0∞)
    have hA := measure_firstCusp_le (1 / 2) (by norm_num) le_rfl
    have hB := measure_secondCusp_le (1 / 2) (by norm_num) le_rfl
    have hcover : triangle ⊆ T ∪ (firstCusp (1 / 2) ∪ secondCusp (1 / 2)) := by
      intro p hp
      by_cases h : p ∈ firstCusp (1 / 2) ∪ secondCusp (1 / 2)
      · exact Or.inr h
      · exact Or.inl ⟨hp, h⟩
    refine ((measure_mono hcover).trans ((measure_union_le _ _).trans
      (add_le_add hT ((measure_union_le _ _).trans (add_le_add hA hB))))).trans_lt ?_
    exact ENNReal.add_lt_top.mpr ⟨by simp, ENNReal.add_lt_top.mpr ⟨by simp, by simp⟩⟩
  rw [← union_compl_self triangle]
  exact (measure_union_le _ _).trans_lt
    (by simpa [triangleMeasure_triangle_compl] using hInside)


noncomputable def evaluationPoint (p : (ℝ × ℝ) × ℝ) : LatticeSpace :=
  quotientColumns (liftChart (![p.1.1, p.1.2], ![p.2, 1]))

lemma measurable_evaluationPoint : Measurable evaluationPoint := by
  exact measurable_quotientColumns.comp (measurable_liftChart.comp (by fun_prop))

lemma evaluationPoint_eq (a b u : ℝ) (ha : 0 < a) (hb : 0 < b) :
    evaluationPoint ((a, b), u) = sectionPoint a b u :=
  quotientColumns_liftChart _ ha hb zero_lt_one

lemma continuousAt_normalizeColumns {c : ColumnPair} (h : 0 < (columnsMatrix c).det) :
    ContinuousAt normalizeColumns c := by
  apply (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr
  have hd : Continuous (fun c : ColumnPair => (columnsMatrix c).det) :=
    continuous_columnsMatrix.matrix_det
  have hb : ∀ᶠ p in 𝓝 c, 0 < (columnsMatrix p).det :=
    hd.continuousAt.eventually (lt_mem_nhds h)
  have hcont : ContinuousAt (fun p : ColumnPair =>
      (Real.sqrt (columnsMatrix p).det)⁻¹ • columnsMatrix p) c :=
    ((Real.continuous_sqrt.comp hd).continuousAt.inv₀ (Real.sqrt_ne_zero'.mpr h)).smul
      continuous_columnsMatrix.continuousAt
  apply hcont.congr_of_eventuallyEq
  apply hb.mono
  intro p hp
  change (normalizeColumns p).val = _
  rw [normalizeColumns, dif_pos hp]
  rfl

lemma continuousAt_evaluationPoint {p : (ℝ × ℝ) × ℝ} (ha : 0 < p.1.1) (hb : 0 < p.1.2) :
    ContinuousAt evaluationPoint p := by
  let T (z : (ℝ × ℝ) × ℝ) : ColumnPair := (![z.1.1, z.1.2], ![z.2, 1])
  have ht : Continuous T := by unfold T; fun_prop
  have hl : ContinuousAt (fun z => liftChart (T z)) p := by
    unfold T liftChart
    fun_prop (disch := first | exact ha.ne' | exact hb.ne')
  have hd : 0 < (columnsMatrix (liftChart (T p))).det := by
    rw [det_liftChart (T p) ha.ne' hb.ne']
    norm_num [T]
  have hnorm : ContinuousAt (fun z => normalizeColumns (liftChart (T z))) p :=
    (continuousAt_normalizeColumns hd).tendsto.comp hl.tendsto
  exact QuotientGroup.continuous_mk.continuousAt.comp hnorm

noncomputable def unitTime : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitTime := by
  constructor
  rw [unitTime, Measure.restrict_apply_univ, Real.volume_Ioc]
  simp

noncomputable def profile (f : LatticeSpace → ℝ) (ab : ℝ × ℝ) : ℝ :=
  ∫ u, f (evaluationPoint (ab, u)) ∂unitTime

lemma measurable_profile {f : LatticeSpace → ℝ} (hf : Measurable f) : Measurable (profile f) :=
  (hf.comp measurable_evaluationPoint).stronglyMeasurable.integral_prod_right'.measurable

lemma norm_profile_le {f : LatticeSpace → ℝ} {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (ab : ℝ × ℝ) : ‖profile f ab‖ ≤ C := by
  unfold profile
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun u => hC _) |>.trans_eq (by simp)

lemma continuousAt_profile {f : LatticeSpace → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) {ab : ℝ × ℝ}
    (hae : ∀ᵐ u ∂unitTime, ContinuousAt (fun z => f (evaluationPoint z)) (ab, u)) :
    ContinuousAt (profile f) ab := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact .of_forall fun x => ((hf.comp measurable_evaluationPoint).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact .of_forall fun x => ae_of_all _ fun u => hC _
  · exact integrable_const _
  · filter_upwards [hae] with u hu
    have h : ContinuousAt (fun v : ℝ × ℝ => (v, u)) ab :=
      continuousAt_id.prodMk continuousAt_const
    exact hu.tendsto.comp h.tendsto

def truncatedTriangle (δ : ℝ) : Set (ℝ × ℝ) :=
  triangle ∩ {ab | δ < ab.1 ∧ δ < ab.2}

lemma measurable_truncatedTriangle (δ : ℝ) : MeasurableSet (truncatedTriangle δ) :=
  measurable_triangle.inter ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd))

noncomputable def truncProfile (δ : ℝ) (f : LatticeSpace → ℝ) : ℝ × ℝ → ℝ :=
  (truncatedTriangle δ).indicator (fun ab => triangleWeight ab * profile f ab)

lemma measurable_truncProfile (δ : ℝ) {f : LatticeSpace → ℝ} (hf : Measurable f) :
    Measurable (truncProfile δ f) :=
  (measurable_triangleWeight.mul (measurable_profile hf)).indicator (measurable_truncatedTriangle δ)

lemma norm_truncProfile_le {δ : ℝ} (hδ : 0 < δ) {f : LatticeSpace → ℝ}
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) (ab : ℝ × ℝ) : ‖truncProfile δ f ab‖ ≤ C / δ^2 := by
  have hC₀ : 0 ≤ C := (norm_nonneg (f ((1 : LatticeGroup) : LatticeSpace))).trans (hC _)
  by_cases hab : ab ∈ truncatedTriangle δ
  · simp only [truncProfile, Set.indicator_of_mem hab, norm_mul]
    have hprod : 0 < ab.1 * ab.2 := mul_pos (hδ.trans hab.2.1) (hδ.trans hab.2.2)
    rw [triangleWeight, Real.norm_of_nonneg (inv_nonneg.mpr hprod.le), div_eq_mul_inv, mul_comm C]
    gcongr
    · rw [sq]
      exact mul_le_mul (le_of_lt hab.2.1) (le_of_lt hab.2.2) hδ.le (hδ.trans hab.2.1).le
    · exact norm_profile_le hC ab
  · simp [truncProfile, hab, div_nonneg hC₀ (sq_nonneg _)]


lemma eventually_lt_iff {α : Type*} [TopologicalSpace α] {f : α → ℝ} {p : α} {c : ℝ}
    (hf : ContinuousAt f p) (hne : f p ≠ c) :
    ∀ᶠ x in 𝓝 p, (f x < c ↔ f p < c) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hf.eventually (gt_mem_nhds h)).mono fun _ hx => iff_of_true hx h
  · exact (hf.eventually (lt_mem_nhds h)).mono fun _ hx =>
      iff_of_false (not_lt_of_ge hx.le) (not_lt_of_ge h.le)

lemma eventually_gt_iff {α : Type*} [TopologicalSpace α] {f : α → ℝ} {p : α} {c : ℝ}
    (hf : ContinuousAt f p) (hne : f p ≠ c) :
    ∀ᶠ x in 𝓝 p, (c < f x ↔ c < f p) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hf.eventually (gt_mem_nhds h)).mono fun _ hx =>
      iff_of_false (not_lt_of_ge hx.le) (not_lt_of_ge h.le)
  · exact (hf.eventually (lt_mem_nhds h)).mono fun _ hx => iff_of_true hx h

lemma ae_avoid_point {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [NullSingletonClass μ] (x : X) : ∀ᵐ y ∂μ, y ≠ x :=
  compl_mem_ae_iff.mpr (measure_singleton x)

lemma ae_coordinate_lines (δ : ℝ) : ∀ᵐ ab : ℝ × ℝ ∂volume,
    ab.1 ≠ 0 ∧ ab.1 ≠ 1 ∧ ab.2 ≠ 0 ∧ ab.2 ≠ 1 ∧
      ab.1 ≠ δ ∧ ab.2 ≠ δ ∧ ab.1 + ab.2 ≠ 1 := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae ?_).mpr
  · filter_upwards [ae_avoid_point (volume : Measure ℝ) (0 : ℝ),
        ae_avoid_point (volume : Measure ℝ) (1 : ℝ), ae_avoid_point (volume : Measure ℝ) δ]
        with a ha₀ ha₁ ha
    filter_upwards [ae_avoid_point (volume : Measure ℝ) (0 : ℝ),
      ae_avoid_point (volume : Measure ℝ) (1 : ℝ), ae_avoid_point (volume : Measure ℝ) δ,
      ae_avoid_point (volume : Measure ℝ) (1 - a)] with b hb₀ hb₁ hb hsum
    exact ⟨ha₀, ha₁, hb₀, hb₁, ha, hb, fun h => hsum (by linarith)⟩
  · exact Measurable.setOf (by fun_prop)

lemma continuousAt_truncProfile_ae (δ : ℝ) (f : LatticeSpace → ℝ)
    (hcont : ∀ᵐ ab ∂volume.restrict (lowerSquare 1), ab ∈ triangle →
      ContinuousAt (profile f) ab) :
    ∀ᵐ ab ∂volume.restrict (lowerSquare 1), ContinuousAt (truncProfile δ f) ab := by
  filter_upwards [ae_mono Measure.restrict_le_self (ae_coordinate_lines δ), hcont]
    with p hp hf
  obtain ⟨ha₀, ha₁, hb₀, hb₁, haδ, hbδ, hsum⟩ := hp
  have hstable : ∀ᶠ q in 𝓝 p, q ∈ truncatedTriangle δ ↔ p ∈ truncatedTriangle δ := by
    filter_upwards
      [eventually_gt_iff continuous_fst.continuousAt ha₀,
       eventually_gt_iff continuous_snd.continuousAt hb₀,
       eventually_gt_iff continuous_fst.continuousAt ha₁,
       eventually_gt_iff continuous_snd.continuousAt hb₁,
       eventually_gt_iff continuous_fst.continuousAt haδ,
       eventually_gt_iff continuous_snd.continuousAt hbδ,
       eventually_gt_iff ((continuous_fst.add continuous_snd).continuousAt) hsum]
      with q hqa hqb hqA hqB hqaδ hqbδ hqsum
    change 1 < q.1 + q.2 ↔ 1 < p.1 + p.2 at hqsum
    simp only [truncatedTriangle, triangle, lowerSquare, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_Ioc, hqa, hqb, ← not_lt, hqA, hqB, hqaδ, hqbδ, hqsum]
  by_cases hp : p ∈ truncatedTriangle δ
  · have hW : ContinuousAt triangleWeight p :=
      (continuous_fst.mul continuous_snd).continuousAt.inv₀ (mul_ne_zero ha₀ hb₀)
    refine (hW.mul (hf hp.1)).congr_of_eventuallyEq ?_
    exact hstable.mono fun q hq => (Set.indicator_of_mem (hq.mpr hp) _)
  · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact hstable.mono fun q hq => (Set.indicator_of_notMem (hp ∘ hq.mp) _)

namespace FareyGap

variable {n : ℕ}

noncomputable def normalized (g : FareyGap n) : ℝ × ℝ :=
  ((g.q : ℝ) / (n : ℝ), (g.s : ℝ) / (n : ℝ))

lemma normalized_mem_triangle (hn : 0 < n) (g : FareyGap n) :
    g.normalized ∈ triangle := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (n : ℝ) < (g.q : ℝ) + (g.s : ℝ) := by exact_mod_cast g.sum_gt
  exact ⟨⟨⟨div_pos (by exact_mod_cast g.q_pos) hn',
      (div_le_one hn').mpr (by exact_mod_cast g.q_le)⟩,
      ⟨div_pos (by exact_mod_cast g.s_pos) hn',
      (div_le_one hn').mpr (by exact_mod_cast g.s_le)⟩⟩,
    by rw [normalized, ← add_div]; exact (lt_div_iff₀ hn').mpr (by simpa using hsum)⟩

def naturalDenominators (g : FareyGap n) : ℕ × ℕ := (g.q.toNat, g.s.toNat)

lemma naturalDenominators_mem (g : FareyGap n) :
    g.naturalDenominators ∈ (natSquare n).filter (fun k => Nat.Coprime k.1 k.2 ∧ n < k.1 + k.2) := by
  simp only [naturalDenominators, natSquare, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have hqn := Int.toNat_of_nonneg g.q_pos.le
  have hsn := Int.toNat_of_nonneg g.s_pos.le
  have hcop := g.denominator_primitive
  have hcop' : Int.gcd (g.s.toNat : ℤ) (g.q.toNat : ℤ) = 1 := by
    rw [hqn, hsn]
    exact hcop
  have hqp := g.q_pos
  have hsp := g.s_pos
  have hql := g.q_le
  have hsl := g.s_le
  exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
    ⟨by simpa only [Nat.Coprime, Int.gcd_natCast_natCast, Nat.gcd_comm] using hcop',
      by have := g.sum_gt; omega⟩⟩

lemma naturalDenominators_injective :
    Function.Injective (naturalDenominators (n := n)) := by
  intro g h heq
  apply denominators_injective
  apply Prod.ext
  · have he := congrArg (fun k : ℕ × ℕ => (k.1 : ℤ)) heq
    simpa [naturalDenominators, denominators, Int.toNat_of_nonneg g.q_pos.le,
      Int.toNat_of_nonneg h.q_pos.le] using he
  · have he := congrArg (fun k : ℕ × ℕ => (k.2 : ℤ)) heq
    simpa [naturalDenominators, denominators, Int.toNat_of_nonneg g.s_pos.le,
      Int.toNat_of_nonneg h.s_pos.le] using he

lemma naturalDenominators_surjective {k : ℕ × ℕ}
    (hk : k ∈ (natSquare n).filter (fun k => Nat.Coprime k.1 k.2 ∧ n < k.1 + k.2)) :
    ∃ g : FareyGap n, g.naturalDenominators = k := by
  simp only [natSquare, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hk
  obtain ⟨p, r, hp, hpq, hr, hrs, hdet⟩ := exists_numerators
    (q := (k.1 : ℤ)) (s := (k.2 : ℤ)) (by exact_mod_cast hk.1.1.1)
    (by exact_mod_cast hk.1.2.1) (by simpa [Nat.Coprime, Nat.gcd_comm] using hk.2.1)
  exact ⟨⟨p, k.1, r, k.2, hp, hpq, by exact_mod_cast hk.1.1.2, hr, hrs,
    by exact_mod_cast hk.1.2.2, hdet, by exact_mod_cast hk.2.2⟩, by simp [naturalDenominators]⟩

lemma normalized_eq_natural_cast (g : FareyGap n) :
    g.normalized = ((g.naturalDenominators.1 : ℝ) / n,
      (g.naturalDenominators.2 : ℝ) / n) := by
  have hq : (g.q.toNat : ℝ) = (g.q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg g.q_pos.le
  have hs : (g.s.toNat : ℝ) = (g.s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg g.s_pos.le
  simp [normalized, naturalDenominators, hq, hs]

lemma normalized_weight (hn : 0 < n) (g : FareyGap n) :
    triangleWeight g.normalized / (n : ℝ)^2 = ((g.q : ℝ) * (g.s : ℝ))⁻¹ := by
  have hq : (g.q : ℝ) ≠ 0 := by exact_mod_cast g.q_pos.ne'
  have hs : (g.s : ℝ) ≠ 0 := by exact_mod_cast g.s_pos.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold triangleWeight normalized
  field_simp

end FareyGap

lemma average_eq_fareyGap_sum (n : ℕ) (hn : 0 < n) (f : ℝ × ℝ → ℝ)
    (hf : ∀ x ∉ triangle, f x = 0) :
    coprimeAverage n f = (∑ g : FareyGap n, f g.normalized) / (n : ℝ)^2 := by
  classical
  unfold coprimeAverage
  congr 1
  let K := (natSquare n).filter (fun k => Nat.Coprime k.1 k.2 ∧ n < k.1 + k.2)
  calc
    _ = ∑ k ∈ K, f ((k.1 : ℝ) / n, (k.2 : ℝ) / n) := by
      symm
      apply Finset.sum_subset
      · intro k hk
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.1⟩
      · intro k hk hbad
        apply hf
        intro htri
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have hc : 1 < ((k.1 : ℝ) + k.2) / n := by simpa [add_div] using htri.2
        have hc' : (n : ℝ) < (k.1 : ℝ) + k.2 := by simpa using (lt_div_iff₀ hn').mp hc
        exact hbad (Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2, by exact_mod_cast hc'⟩)
    _ = _ := by
      symm
      refine Finset.sum_bij (fun g _ => g.naturalDenominators) ?_ ?_ ?_ ?_
      · intro g _; exact g.naturalDenominators_mem
      · intro g _ h _ heq; exact FareyGap.naturalDenominators_injective heq
      · intro k hk
        obtain ⟨g, hg⟩ := FareyGap.naturalDenominators_surjective hk
        exact ⟨g, Finset.mem_univ g, hg⟩
      · intro g _; rw [g.normalized_eq_natural_cast]


def coprimePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (natSquare n).filter (fun k => Nat.Coprime k.1 k.2 ∧ n < k.1 + k.2)

noncomputable def gapLength (q s : ℕ) : ℝ := ((q : ℝ) * (s : ℝ))⁻¹

lemma gapLength_nonneg (q s : ℕ) : 0 ≤ gapLength q s := by
  unfold gapLength
  positivity

lemma firstDenominator_tail {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    (∑ k ∈ (coprimePairs n).filter (fun k => (k.1 : ℝ) / n ≤ δ), gapLength k.1 k.2) ≤ 2 * δ := by
  classical
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  let small : Finset ℕ := (Finset.Icc 1 n).filter (fun q : ℕ => (q : ℝ) / n ≤ δ)
  let large := Finset.Icc 1 n
  have hsub : (coprimePairs n).filter (fun k => (k.1 : ℝ) / n ≤ δ) ⊆
      (small ×ˢ large).filter (fun k => n < k.1 + k.2) := by
    intro p hp
    simp only [coprimePairs, natSquare, Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp.1.1.1, hp.2⟩, hp.1.1.2⟩,
        hp.1.2.2⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => gapLength_nonneg k.1 k.2)).trans ?_
  rw [Finset.sum_filter, Finset.sum_product]
  have hrow (q : ℕ) (hq : q ∈ small) :
      (∑ s ∈ large, if n < q + s then gapLength q s else 0) ≤ 2 / (n : ℝ) := by
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hqbound : (q : ℝ) ≤ (n : ℝ) / 2 := by
      have := (div_le_iff₀ hnr).mp (Finset.mem_filter.mp hq).2
      nlinarith
    have hinterval : large.filter (fun s => n < q + s) = Finset.Icc (n + 1 - q) n := by
      ext s
      simp only [large, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, hinterval]
    trans ∑ _s ∈ Finset.Icc (n + 1 - q) n, 2 / ((n : ℝ) * q)
    · apply Finset.sum_le_sum
      intro s hs
      have hsr : (n : ℝ) < (q : ℝ) + s := by
        exact_mod_cast (show n < q + s by have := Finset.mem_Icc.mp hs; omega)
      have hqr : (0 : ℝ) < q := by exact_mod_cast hqI.1
      have hsr₀ : (0 : ℝ) < s := by linarith
      rw [gapLength, inv_eq_one_div,
        div_le_div_iff₀ (mul_pos hqr hsr₀) (mul_pos hnr hqr)]
      have hb : (n : ℝ) ≤ 2 * s := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hb hqr.le]
    · rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      have hc : (n + 1 - (n + 1 - q) : ℕ) = q := by omega
      rw [hc]
      have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      apply le_of_eq
      field_simp
  refine (Finset.sum_le_sum hrow).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hsub' : small ⊆ Finset.Icc 1 ⌊δ * (n : ℝ)⌋₊ := by
    intro q hq
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
      (Nat.le_floor_iff (mul_nonneg hδ hnr.le)).mpr
        ((div_le_iff₀ hnr).mp (Finset.mem_filter.mp hq).2)⟩
  have hcard : (small.card : ℝ) ≤ δ * n := by
    have h := Finset.card_le_card hsub'
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (mul_nonneg hδ hnr.le))
  calc
    _ ≤ (δ * (n : ℝ)) * (2 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * δ := by field_simp

lemma secondDenominator_tail {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    (∑ k ∈ (coprimePairs n).filter (fun k => (k.2 : ℝ) / n ≤ δ), gapLength k.1 k.2) ≤ 2 * δ := by
  refine le_trans (le_of_eq ?_) (firstDenominator_tail hn hδ hδ')
  refine Finset.sum_bij (fun k _ => k.swap) ?_ ?_ ?_ ?_
  · intro k hk
    simpa [coprimePairs, natSquare, Nat.coprime_comm, add_comm, and_left_comm, and_comm, and_assoc]
      using hk
  · intro k _ l _ h
    exact Prod.swap_injective h
  · intro k hk
    exact ⟨k.swap, by simpa [coprimePairs, natSquare, Nat.coprime_comm, add_comm,
      and_left_comm, and_comm, and_assoc] using hk, by simp⟩
  · intro k _
    simp [gapLength, mul_comm]

lemma sum_fareyGap_eq_pair_sum (n : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ g : FareyGap n, f g.naturalDenominators) = ∑ k ∈ coprimePairs n, f k := by
  refine Finset.sum_bij (fun g _ => g.naturalDenominators) ?_ ?_ ?_ ?_
  · intro g _; exact g.naturalDenominators_mem
  · intro g _ h _ hEq; exact FareyGap.naturalDenominators_injective hEq
  · intro k hk
    obtain ⟨g, hg⟩ := FareyGap.naturalDenominators_surjective hk
    exact ⟨g, Finset.mem_univ g, hg⟩
  · simp

lemma orbit_trunc_difference {n : ℕ} (hn : 0 < n)
    {f : LatticeSpace → ℝ} (hf : IntegrableOn (fun x => f (orbitPoint n hn x)) (Ico 0 1))
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    ‖(∫ x in Ico (0 : ℝ) 1, f (orbitPoint n hn x)) -
      coprimeAverage n (truncProfile δ f)‖ ≤ C * (4 * δ) := by
  classical
  have hC₀ : 0 ≤ C := (norm_nonneg (f ((1 : LatticeGroup) : LatticeSpace))).trans (hC _)
  have horb := integral_orbit_as_gap_sum n hn f hf
  have hfProfile (g : FareyGap n) :
      (∫ u in (0 : ℝ)..1, f (sectionPoint ((g.q : ℝ) / n) ((g.s : ℝ) / n) u)) =
        profile f g.normalized := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    unfold profile unitTime
    apply integral_congr_ae
    apply ae_of_all
    intro u
    change f (sectionPoint g.normalized.1 g.normalized.2 u) = f (evaluationPoint (g.normalized, u))
    rw [show g.normalized = (g.normalized.1, g.normalized.2) from rfl,
      evaluationPoint_eq _ _ _ ((g.normalized_mem_triangle hn).1.1.1)
        ((g.normalized_mem_triangle hn).1.2.1)]
  simp_rw [hfProfile] at horb
  rw [horb, average_eq_fareyGap_sum n hn _ (fun ab h => by
    have h' : ab ∉ truncatedTriangle δ := h ∘ And.left
    simp [truncProfile, h']), Finset.sum_div, ← Finset.sum_sub_distrib]
  have hWeight (g : FareyGap n) : ((g.q : ℝ) * (g.s : ℝ))⁻¹ =
      gapLength g.naturalDenominators.1 g.naturalDenominators.2 := by
    have hq : (g.q.toNat : ℝ) = (g.q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg g.q_pos.le
    have hs : (g.s.toNat : ℝ) = (g.s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg g.s_pos.le
    simp [gapLength, FareyGap.naturalDenominators, hq, hs]
  let R (g : FareyGap n) := gapLength g.naturalDenominators.1 g.naturalDenominators.2
  have hterm (g : FareyGap n) :
      ‖((g.q : ℝ) * (g.s : ℝ))⁻¹ * profile f g.normalized -
        truncProfile δ f g.normalized / (n : ℝ)^2‖ ≤ C *
          ((if g.normalized.1 ≤ δ then R g else 0) +
           (if g.normalized.2 ≤ δ then R g else 0)) := by
    have hRg : 0 ≤ R g := gapLength_nonneg _ _
    by_cases h : g.normalized ∈ truncatedTriangle δ
    · have hp := h.2
      rw [truncProfile, Set.indicator_of_mem h, mul_comm (triangleWeight _), mul_div_assoc,
        g.normalized_weight hn, mul_comm (profile f _), sub_self, norm_zero,
        if_neg hp.1.not_ge, if_neg hp.2.not_ge, add_zero, mul_zero]
    · have hbad : g.normalized.1 ≤ δ ∨ g.normalized.2 ≤ δ := by
        by_contra! h'
        exact h ⟨g.normalized_mem_triangle hn, h'⟩
      rw [truncProfile, Set.indicator_of_notMem h, zero_div, sub_zero, hWeight,
        norm_mul, Real.norm_of_nonneg hRg]
      have hbound := mul_le_mul_of_nonneg_left (norm_profile_le hC g.normalized) hRg
      change _ ≤ _
      rw [mul_comm (R g) C] at hbound
      refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hC₀)
      rcases hbad with h₁ | h₂
      · rw [if_pos h₁]; exact le_add_of_nonneg_right (by split_ifs <;> positivity)
      · rw [if_pos h₂]; exact le_add_of_nonneg_left (by split_ifs <;> positivity)
  refine (norm_sum_le_of_le _ fun g _ => hterm g).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  simp_rw [FareyGap.normalized_eq_natural_cast]
  rw [sum_fareyGap_eq_pair_sum n (fun k => if (k.1 : ℝ) / n ≤ δ then gapLength k.1 k.2 else 0),
    sum_fareyGap_eq_pair_sum n (fun k => if (k.2 : ℝ) / n ≤ δ then gapLength k.1 k.2 else 0)]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have h₁ := firstDenominator_tail hn hδ hδ'
  have h₂ := secondDenominator_tail hn hδ hδ'
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC₀]


lemma triangleIntegral_trunc (δ : ℝ) (f : LatticeSpace → ℝ) :
    (∫ x in lowerSquare 1, truncProfile δ f x) =
      ∫ x in {x : ℝ × ℝ | δ < x.1 ∧ δ < x.2}, profile f x ∂triangleMeasure := by
  let S : Set (ℝ × ℝ) := {x | δ < x.1 ∧ δ < x.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hsub : truncatedTriangle δ ⊆ lowerSquare 1 := fun p hp => hp.1.1
  rw [truncProfile, integral_indicator (measurable_truncatedTriangle δ),
    Measure.restrict_restrict (measurable_truncatedTriangle δ), inter_eq_left.mpr hsub]
  change _ = ∫ x in S, profile f x ∂triangleMeasure
  rw [triangleMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    measurable_triangleWeight.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _
    hS, Measure.restrict_restrict hS, inter_comm S triangle]
  change (∫ x in truncatedTriangle δ, triangleWeight x * profile f x) =
    ∫ x in truncatedTriangle δ, (ENNReal.ofReal (triangleWeight x)).toReal • profile f x
  apply setIntegral_congr_fun (measurable_truncatedTriangle δ)
  intro x hx
  have hw : 0 ≤ triangleWeight x := inv_nonneg.mpr (mul_nonneg hx.1.1.1.1.le hx.1.1.2.1.le)
  dsimp only
  rw [ENNReal.toReal_ofReal hw, smul_eq_mul]

lemma triangle_trunc_difference {f : LatticeSpace → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    ‖(∫ x in lowerSquare 1, truncProfile δ f x) -
      ∫ x, profile f x ∂triangleMeasure‖ ≤ C * (4 * δ) := by
  haveI := triangleMeasure_finite
  let S : Set (ℝ × ℝ) := {x | δ < x.1 ∧ δ < x.2}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hfi : Integrable (profile f) triangleMeasure :=
    Integrable.of_bound (measurable_profile hf).aestronglyMeasurable C
      (ae_of_all _ (norm_profile_le hC))
  have hμ : triangleMeasure Sᶜ ≤ ENNReal.ofReal (4 * δ) := by
    have hsub : Sᶜ ⊆ (firstCusp δ ∪ secondCusp δ) ∪ triangleᶜ := by
      intro p hp
      by_cases h : p ∈ triangle
      · left
        have h' : p.1 ≤ δ ∨ p.2 ≤ δ := by
          change ¬ (δ < p.1 ∧ δ < p.2) at hp
          exact (not_and_or.mp hp).imp le_of_not_gt le_of_not_gt
        exact h'.elim (fun h₁ => Or.inl ⟨h, h₁⟩) (fun h₂ => Or.inr ⟨h, h₂⟩)
      · exact Or.inr h
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [triangleMeasure_triangle_compl, add_zero]
    refine (measure_union_le _ _).trans ((add_le_add (measure_firstCusp_le δ hδ hδ')
      (measure_secondCusp_le δ hδ hδ')).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [triangleIntegral_trunc]
  change ‖(∫ x in S, profile f x ∂triangleMeasure) -
    ∫ x, profile f x ∂triangleMeasure‖ ≤ _
  rw [← neg_sub, norm_neg, ← setIntegral_compl hS hfi]
  apply (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    (fun x _ => norm_profile_le hC x)).trans
  have hC₀ : 0 ≤ C := (norm_nonneg (f ((1 : LatticeGroup) : LatticeSpace))).trans (hC _)
  apply mul_le_mul_of_nonneg_left _ hC₀
  rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 4 * δ)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ

lemma continuous_orbitPoint (n : ℕ) (hn : 0 < n) :
    Continuous (orbitPoint n hn) := by
  apply QuotientGroup.continuous_mk.comp
  apply Continuous.subtype_mk
  apply continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [orbitMatrix] <;> fun_prop

noncomputable def orbitIntegral (n : ℕ) (f : LatticeSpace → ℝ) : ℝ :=
  if hn : 0 < n then ∫ x in Ico (0 : ℝ) 1, f (orbitPoint n hn x) else 0

/- Truncate the weighted coprime sum away from the coordinate axes and bound the tails separately. -/
lemma orbitIntegral_tendsto {f : LatticeSpace → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (hcont : ∀ᵐ ab ∂volume.restrict (lowerSquare 1), ab ∈ triangle →
      ContinuousAt (profile f) ab) :
    Tendsto (fun n : ℕ => orbitIntegral n f) atTop
      (𝓝 (mobiusDensity * ∫ x, profile f x ∂triangleMeasure)) := by
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hC₀ : 0 ≤ C := (norm_nonneg (f ((1 : LatticeGroup) : LatticeSpace))).trans (hC _)
  let A := 4 * C * (1 + |mobiusDensity|)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let δ := min (1 / 2 : ℝ) (ε / (4 * (A + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1 / 2 := min_le_left .. 
  have hsmall : A * δ ≤ ε / 4 := by
    have h := min_le_right (1 / 2 : ℝ) (ε / (4 * (A + 1)))
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (A + 1))).mp h
    nlinarith
  have ht := coprimeAverage_tendsto (measurable_truncProfile δ hf) (norm_truncProfile_le hδ hC)
    (continuousAt_truncProfile_ae δ f hcont)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (ε / 2) (by positivity)
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn₀ : 0 < n := (zero_lt_one : 0 < (1 : ℕ)).trans_le ((le_max_left ..).trans hn)
  have hfi : IntegrableOn (fun x => f (orbitPoint n hn₀ x)) (Ico 0 1) :=
    IntegrableOn.of_bound (by rw [Real.volume_Ico]; simp)
      (hf.comp (continuous_orbitPoint n hn₀).measurable).aestronglyMeasurable _ (ae_of_all _ fun _ => hC _)
  have h₁ := orbit_trunc_difference hn₀ hfi hC hδ.le hδ'
  have h₂ := hN n ((le_max_right ..).trans hn)
  have h₃ := triangle_trunc_difference hf hC hδ.le hδ'
  rw [orbitIntegral, dif_pos hn₀]
  refine (dist_triangle4 _ (coprimeAverage n (truncProfile δ f))
    (mobiusDensity * ∫ x in lowerSquare (1 : ℝ), truncProfile δ f x) _).trans_lt ?_
  rw [Real.dist_eq _ (coprimeAverage n _), ← Real.norm_eq_abs] 
  have h₄ :
      dist (mobiusDensity * ∫ x in lowerSquare (1 : ℝ), truncProfile δ f x)
        (mobiusDensity * ∫ x, profile f x ∂triangleMeasure) ≤ |mobiusDensity| * (C * (4 * δ)) := by
    rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.norm_eq_abs
      ((∫ x in lowerSquare 1, truncProfile δ f x) - ∫ x, profile f x ∂triangleMeasure)]
    exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)
  have hcalc : C * (4 * δ) + |mobiusDensity| * (C * (4 * δ)) = A * δ := by
    dsimp [A]
    ring
  linarith


def projectedVec (g : LatticeGroup) (w : Fin 2 → ℤ) : Fin 2 → ℝ :=
  (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (fun i => (w i : ℝ))

lemma continuous_projected (w : Fin 2 → ℤ) (i : Fin 2) :
    Continuous (fun g => projectedVec g w i) := by
  simp only [projectedVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((continuous_matrix_entry i 0).mul continuous_const).add
    ((continuous_matrix_entry i 1).mul continuous_const)

lemma inverse_projected (g : LatticeGroup) (w : Fin 2 → ℤ) :
    ((g⁻¹ : LatticeGroup) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (projectedVec g w) =
      (fun i => (w i : ℝ)) := by
  rw [projectedVec, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

def windowIndices (g : LatticeGroup) (a b : ℝ) : Set (Fin 2 → ℤ) :=
  {w | Int.gcd (w 0) (w 1) = 1 ∧
    0 < projectedVec g w 1 ∧ projectedVec g w 1 ≤ 1 ∧
    a * projectedVec g w 1 < projectedVec g w 0 ∧
    projectedVec g w 0 ≤ b * projectedVec g w 1}

noncomputable def projectedSlope (g : LatticeGroup) (w : Fin 2 → ℤ) : ℝ :=
  projectedVec g w 0 / projectedVec g w 1

lemma slopes_window (g : LatticeGroup) (a b : ℝ) :
    slopes g ∩ Ioc a b = projectedSlope g '' windowIndices g a b := by
  ext t
  constructor
  · rintro ⟨⟨w, hw, hy, hy₁, rfl⟩, ht⟩
    exact ⟨w, ⟨hw, hy, hy₁, (lt_div_iff₀ hy).mp ht.1, (div_le_iff₀ hy).mp ht.2⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hy, hy₁, ha, hb⟩, rfl⟩
    exact ⟨⟨w, hw, hy, hy₁, rfl⟩, ⟨(lt_div_iff₀ hy).mpr ha, (div_le_iff₀ hy).mpr hb⟩⟩

lemma primitive_multiple_ge_one {w z : Fin 2 → ℤ} (hw : Int.gcd (w 0) (w 1) = 1)
    {c : ℝ} (hc : 0 < c) (hmul : ∀ i, (z i : ℝ) = c * (w i : ℝ)) : 1 ≤ c := by
  let a := Int.gcdA (w 0) (w 1)
  let b := Int.gcdB (w 0) (w 1)
  have hab : (1 : ℤ) = w 0 * a + w 1 * b := by
    simpa [a, b, hw] using Int.gcd_eq_gcd_ab (w 0) (w 1)
  have hab' : (1 : ℝ) = (w 0 : ℝ) * (a : ℝ) + (w 1 : ℝ) * (b : ℝ) := by exact_mod_cast hab
  have hz : ((z 0 * a + z 1 * b : ℤ) : ℝ) = c := by
    push_cast
    rw [hmul 0, hmul 1]
    nlinarith
  have hz' : (0 : ℤ) < z 0 * a + z 1 * b := by exact_mod_cast (hz.symm ▸ hc)
  rw [← hz]
  exact_mod_cast (show (1 : ℤ) ≤ z 0 * a + z 1 * b by omega)

lemma projectedSlope_injOn (g : LatticeGroup) (a b : ℝ) :
    Set.InjOn (projectedSlope g) (windowIndices g a b) := by
  intro w hw z hz hratio
  let c := projectedVec g z 1 / projectedVec g w 1
  have hc : 0 < c := div_pos hz.2.1 hw.2.1
  have hvec : projectedVec g z = c • projectedVec g w := by
    ext i
    fin_cases i
    · change projectedVec g z 0 = c * projectedVec g w 0
      unfold projectedSlope at hratio
      unfold c
      field_simp [hw.2.1.ne']
      have h := (div_eq_div_iff hw.2.1.ne' hz.2.1.ne').mp hratio
      nlinarith
    · change projectedVec g z 1 = c * projectedVec g w 1
      exact (div_mul_cancel₀ _ hw.2.1.ne').symm
  have hv : (fun i => (z i : ℝ)) = c • fun i => (w i : ℝ) := by
    rw [← inverse_projected g z, hvec, Matrix.mulVec_smul, inverse_projected g w]
  have hv' (i : Fin 2) : (z i : ℝ) = c * (w i : ℝ) := congrFun hv i
  have hinv (i : Fin 2) : (w i : ℝ) = c⁻¹ * (z i : ℝ) := by
    rw [hv', ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have h₁ := primitive_multiple_ge_one hw.1 hc hv'
  have h₂ := primitive_multiple_ge_one hz.1 (inv_pos.mpr hc) hinv
  have hc₁ : c ≤ 1 := (one_le_inv₀ hc).mp h₂
  have hEq := le_antisymm hc₁ h₁
  funext i
  have hi := hv' i
  rw [hEq, one_mul] at hi
  exact_mod_cast hi.symm

lemma window_count_eq (g : LatticeGroup) (a b : ℝ) :
    (slopes g ∩ Ioc a b).encard = (windowIndices g a b).encard := by
  rw [slopes_window]
  exact (projectedSlope_injOn g a b).encard_image

/- Only finitely many integer indices can enter a bounded window in a neighborhood of any lattice. -/
lemma locally_bounded_indices (g : LatticeGroup) (a b : ℝ) :
    ∃ S : Set (Fin 2 → ℤ), S.Finite ∧
      ∀ᶠ h in 𝓝 g, windowIndices h a b ⊆ S := by
  classical
  let B := max 1 (max |a| |b|)
  let M := 1 + ∑ i : Fin 2, ∑ j : Fin 2,
    |((g⁻¹ : LatticeGroup) : Matrix (Fin 2) (Fin 2) ℝ) i j|
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hM (i j : Fin 2) :
      |((g⁻¹ : LatticeGroup) : Matrix (Fin 2) (Fin 2) ℝ) i j| < M := by
    let A := ((g⁻¹ : LatticeGroup) : Matrix (Fin 2) (Fin 2) ℝ)
    have hij : |A i j| ≤ ∑ k : Fin 2, |A i k| :=
      Finset.single_le_sum (f := fun k : Fin 2 => |A i k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hi : (∑ k : Fin 2, |A i k|) ≤ ∑ l : Fin 2, ∑ k : Fin 2, |A l k| :=
      Finset.single_le_sum (f := fun l : Fin 2 => ∑ k : Fin 2, |A l k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    change |A i j| < 1 + ∑ l : Fin 2, ∑ k : Fin 2, |A l k|
    linarith
  let R : ℤ := ⌈2 * M * B⌉
  let S : Set (Fin 2 → ℤ) := Set.pi Set.univ (fun _ : Fin 2 => Icc (-R) R)
  have hS : S.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine ⟨S, hS, ?_⟩
  have hnear (i j : Fin 2) : ∀ᶠ h in 𝓝 g,
      |((h⁻¹ : LatticeGroup) : Matrix (Fin 2) (Fin 2) ℝ) i j| < M :=
    (((continuous_matrix_entry i j).comp continuous_inv).abs.continuousAt).eventually
      (gt_mem_nhds (hM i j))
  have hAll : ∀ᶠ h in 𝓝 g, ∀ i j : Fin 2,
      |((h⁻¹ : LatticeGroup) : Matrix (Fin 2) (Fin 2) ℝ) i j| < M := by
    have hU : (Set.univ : Set (Fin 2)).Finite := Set.finite_univ
    simpa only [Set.mem_univ, true_implies] using hU.eventually_all.mpr
      (fun i _ => hU.eventually_all.mpr (fun j _ => hnear i j))
  filter_upwards [hAll] with h hh
  intro w hw i _
  have hy : |projectedVec h w 1| ≤ B := by
    rw [abs_of_pos hw.2.1]
    exact hw.2.2.1.trans (le_max_left ..)
  have hx : |projectedVec h w 0| ≤ B := by
    have hB₀ : 0 ≤ B := zero_le_one.trans (le_max_left ..)
    have hBₐ : |a| ≤ B := (le_max_left ..).trans (le_max_right ..)
    have hBᵦ : |b| ≤ B := (le_max_right ..).trans (le_max_right ..)
    apply abs_le.mpr
    constructor
    · have ha : -B ≤ a := (neg_le_neg hBₐ).trans (neg_abs_le a)
      have hh₀ := mul_le_mul_of_nonneg_right ha hw.2.1.le
      have hh₁ := mul_le_mul_of_nonpos_left hw.2.2.1 (neg_nonpos.mpr hB₀)
      linarith [hw.2.2.2.1]
    · have hb : b ≤ B := (le_abs_self b).trans hBᵦ
      have hh₀ := mul_le_mul_of_nonneg_right hb hw.2.1.le
      have hh₁ := mul_le_mul_of_nonneg_left hw.2.2.1 hB₀
      linarith [hw.2.2.2.2]
  have hb₁ := (hh i 0).le
  have hb₂ := (hh i 1).le
  have hv := congrFun (inverse_projected h w) i
  have hbound : |(w i : ℝ)| ≤ 2 * M * B := by
    rw [← hv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := mul_le_mul hb₁ hx (abs_nonneg _) hM₀
    have h₂ := mul_le_mul hb₂ hy (abs_nonneg _) hM₀
    linarith
  have hf : |(w i : ℝ)| ≤ (R : ℝ) := hbound.trans (Int.le_ceil _)
  exact ⟨by exact_mod_cast (abs_le.mp hf).1, by exact_mod_cast (abs_le.mp hf).2⟩

def GoodWindow (g : LatticeGroup) (a b : ℝ) : Prop :=
  ∀ w : Fin 2 → ℤ, Int.gcd (w 0) (w 1) = 1 →
    projectedVec g w 1 ≠ 0 ∧ projectedVec g w 1 ≠ 1 ∧
    projectedVec g w 0 ≠ a * projectedVec g w 1 ∧ projectedVec g w 0 ≠ b * projectedVec g w 1

lemma windowIndices_locally_const {g : LatticeGroup} {a b : ℝ} (hg : GoodWindow g a b) :
    ∀ᶠ h in 𝓝 g, windowIndices h a b = windowIndices g a b := by
  obtain ⟨S, hS, hnear⟩ := locally_bounded_indices g a b
  have hbase : windowIndices g a b ⊆ S := mem_of_mem_nhds hnear
  have hlocal (w : Fin 2 → ℤ) : ∀ᶠ h in 𝓝 g, w ∈ windowIndices h a b ↔ w ∈ windowIndices g a b := by
    by_cases hw : Int.gcd (w 0) (w 1) = 1
    · obtain ⟨h₀, h₁, ha, hb⟩ := hg w hw
      have hA : Continuous (fun h => projectedVec h w 0 - a * projectedVec h w 1) :=
        (continuous_projected w 0).sub ((continuous_projected w 1).const_mul a)
      have hB : Continuous (fun h => projectedVec h w 0 - b * projectedVec h w 1) :=
        (continuous_projected w 0).sub ((continuous_projected w 1).const_mul b)
      filter_upwards [eventually_gt_iff (continuous_projected w 1).continuousAt h₀,
        eventually_gt_iff (continuous_projected w 1).continuousAt h₁,
        eventually_gt_iff hA.continuousAt (sub_ne_zero.mpr ha),
        eventually_gt_iff hB.continuousAt (sub_ne_zero.mpr hb)] with h hz ho hα hβ
      simp only [sub_pos] at hα hβ
      simp only [windowIndices, Set.mem_ofPred_eq, hw, true_and, ← not_lt, hz, ho, hα, hβ]
    · exact .of_forall fun _ => by simp [windowIndices, hw]
  filter_upwards [hnear, hS.eventually_all.mpr fun w _ => hlocal w] with h hh hh'
  ext w
  by_cases hw : w ∈ S
  · exact hh' w hw
  · exact iff_of_false (fun hp => hw (hh hp)) (fun hp => hw (hbase hp))


noncomputable def evaluationMatrix (p : (ℝ × ℝ) × ℝ) : LatticeGroup :=
  normalizeColumns (liftChart (![p.1.1, p.1.2], ![p.2, 1]))

lemma continuousAt_evaluationMatrix {p : (ℝ × ℝ) × ℝ} (ha : 0 < p.1.1) (hb : 0 < p.1.2) :
    ContinuousAt evaluationMatrix p := by
  let T (z : (ℝ × ℝ) × ℝ) : ColumnPair := (![z.1.1, z.1.2], ![z.2, 1])
  have hl : ContinuousAt (fun z => liftChart (T z)) p := by
    unfold T liftChart
    fun_prop (disch := first | exact ha.ne' | exact hb.ne')
  have hd : 0 < (columnsMatrix (liftChart (T p))).det := by
    rw [det_liftChart (T p) ha.ne' hb.ne']
    norm_num [T]
  exact (continuousAt_normalizeColumns hd).tendsto.comp hl.tendsto

lemma projected_evaluationMatrix (ab : ℝ × ℝ) (u : ℝ) (ha : 0 < ab.1) (hb : 0 < ab.2)
    (w : Fin 2 → ℤ) :
    projectedVec (evaluationMatrix (ab, u)) w =
      ![(w 0 : ℝ) / ab.1 - u * (ab.2 * (w 0 : ℝ) + ab.1 * (w 1 : ℝ)) / (ab.1 * ab.2),
        ab.2 * (w 0 : ℝ) + ab.1 * (w 1 : ℝ)] := by
  let T : ColumnPair := (![ab.1, ab.2], ![u, 1])
  have hd : (columnsMatrix (liftChart T)).det = 1 := by
    rw [det_liftChart T ha.ne' hb.ne']
    norm_num [T]
  change projectedVec (normalizeColumns (liftChart T)) w = _
  rw [normalizeColumns, dif_pos (hd.symm ▸ zero_lt_one)]
  have hm : (normalizePositiveColumns (liftChart T) (hd.symm ▸ zero_lt_one)).val =
      columnsMatrix (liftChart T) := by
    simp [normalizePositiveColumns, hd]
  unfold projectedVec
  rw [hm]
  ext i
  fin_cases i <;>
    simp [T, columnsMatrix, liftChart, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    field_simp <;> ring

lemma ae_height_avoids (w : Fin 2 → ℤ) (hw : Int.gcd (w 0) (w 1) = 1) (c : ℝ) :
    ∀ᵐ ab : ℝ × ℝ ∂volume, ab.2 * (w 0 : ℝ) + ab.1 * (w 1 : ℝ) ≠ c := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (Measurable.setOf (by fun_prop))).mpr
  by_cases h : w 0 = 0
  · have hw' : w 1 ≠ 0 := by
      intro h'
      simp [h, h'] at hw
    have hwR : (w 1 : ℝ) ≠ 0 := by exact_mod_cast hw'
    filter_upwards [ae_avoid_point (volume : Measure ℝ) (c / (w 1 : ℝ))] with a ha
    exact ae_of_all _ fun b hb => ha ((eq_div_iff hwR).mpr (by simpa [h] using hb))
  · have hwR : (w 0 : ℝ) ≠ 0 := by exact_mod_cast h
    apply ae_of_all
    intro a
    filter_upwards [ae_avoid_point (volume : Measure ℝ) ((c - a * (w 1 : ℝ)) / (w 0 : ℝ))] with b hb
    intro hEq
    exact hb ((eq_div_iff hwR).mpr (by linarith))

lemma ae_good_window (a b : ℝ) :
    ∀ᵐ ab ∂volume.restrict (lowerSquare 1), ab ∈ triangle →
      ∀ᵐ u ∂unitTime, GoodWindow (evaluationMatrix (ab, u)) a b := by
  have hwin (w : Fin 2 → ℤ) :
      ∀ᵐ ab ∂volume.restrict (lowerSquare 1), ab ∈ triangle →
        ∀ᵐ u ∂unitTime, Int.gcd (w 0) (w 1) = 1 →
          projectedVec (evaluationMatrix (ab, u)) w 1 ≠ 0 ∧
          projectedVec (evaluationMatrix (ab, u)) w 1 ≠ 1 ∧
          projectedVec (evaluationMatrix (ab, u)) w 0 ≠ a * projectedVec (evaluationMatrix (ab, u)) w 1 ∧
          projectedVec (evaluationMatrix (ab, u)) w 0 ≠ b * projectedVec (evaluationMatrix (ab, u)) w 1 := by
    by_cases hw : Int.gcd (w 0) (w 1) = 1
    · filter_upwards [ae_mono Measure.restrict_le_self (ae_height_avoids w hw 0),
        ae_mono Measure.restrict_le_self (ae_height_avoids w hw 1)] with ab h₀ h₁
      intro ht
      let y := ab.2 * (w 0 : ℝ) + ab.1 * (w 1 : ℝ)
      have ha : 0 < ab.1 := ht.1.1.1
      have hb : 0 < ab.2 := ht.1.2.1
      have hy : y ≠ 0 := h₀
      have hden : ab.1 * ab.2 ≠ 0 := (mul_pos ha hb).ne'
      have hyden : y / (ab.1 * ab.2) ≠ 0 := div_ne_zero hy hden
      have hnull (d : ℝ) : ∀ᵐ u ∂unitTime,
          (w 0 : ℝ) / ab.1 - u * y / (ab.1 * ab.2) ≠ d * y := by
        filter_upwards [ae_mono Measure.restrict_le_self
          (ae_avoid_point (volume : Measure ℝ)
            (((w 0 : ℝ) / ab.1 - d * y) / (y / (ab.1 * ab.2))))] with u hu
        intro h
        exact hu ((eq_div_iff hyden).mpr (by rw [← mul_div_assoc]; linarith))
      filter_upwards [hnull a, hnull b] with u hu hu'
      intro _
      simpa only [projected_evaluationMatrix ab u ha hb, cons_val_zero, cons_val_one] using
        And.intro h₀ (And.intro h₁ (And.intro hu hu'))
    · exact ae_of_all _ fun _ _ => ae_of_all _ fun _ h => (hw h).elim
  filter_upwards [ae_all_iff.mpr hwin] with ab hab
  intro ht
  exact ae_all_iff.mpr (fun w => hab w ht)

/- Away from the strip and window boundaries, all the counts are locally constant. -/
lemma countEvent_profile_continuous {m : ℕ} (a b : Fin m → ℝ) (k : Fin m → ℕ) :
    ∀ᵐ ab ∂volume.restrict (lowerSquare 1), ab ∈ triangle →
      ContinuousAt (profile ((countEvent latticePoints a b k).indicator (fun _ => (1 : ℝ)))) ab := by
  let f := (countEvent latticePoints a b k).indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator (measurable_lattice_count a b k)
  have hbound (z : LatticeSpace) : ‖f z‖ ≤ 1 := by
    by_cases hz : z ∈ countEvent latticePoints a b k <;> simp [f, hz]
  filter_upwards [ae_all_iff.mpr (fun i : Fin m => ae_good_window (a i) (b i))] with ab hab
  intro ht
  apply continuousAt_profile hf hbound
  filter_upwards [ae_all_iff.mpr (fun i : Fin m => hab i ht)] with u hu
  let g := evaluationMatrix (ab, u)
  have hnear (i : Fin m) : ∀ᶠ h in 𝓝 g,
      windowIndices h (a i) (b i) = windowIndices g (a i) (b i) :=
    windowIndices_locally_const (hu i)
  have hconst : ∀ᶠ h : LatticeGroup in 𝓝 g, f (h : LatticeSpace) = f (g : LatticeSpace) := by
    filter_upwards [(finite_univ : (Set.univ : Set (Fin m)).Finite).eventually_all.mpr
      (fun i _ => hnear i)] with h hh
    have hE : (h : LatticeSpace) ∈ countEvent latticePoints a b k ↔
        (g : LatticeSpace) ∈ countEvent latticePoints a b k := by
      simp only [countEvent, Set.mem_ofPred_eq, latticePoints_coe, window_count_eq]
      exact forall_congr' fun i => by rw [hh i (Set.mem_univ i)]
    by_cases hE' : (g : LatticeSpace) ∈ countEvent latticePoints a b k
    · simp [f, hE', hE.mpr hE']
    · simp [f, hE', hE.not.mpr hE']
  have hcont := continuousAt_evaluationMatrix (p := (ab, u)) ht.1.1.1 ht.1.2.1
  have hE := hcont.tendsto.eventually hconst
  exact (continuousAt_const (y := f (g : LatticeSpace))).congr_of_eventuallyEq hE


abbrev ChartParameters := (ℝ × ℝ) × (ℝ × ℝ)

def chartCoordinates (c : ColumnPair) : ChartParameters :=
  ((c.1 0, c.1 1), (c.2 0, c.2 1))

lemma chartCoordinates_preserving : MeasurePreserving chartCoordinates volume volume := by
  exact (volume_preserving_finTwoArrow ℝ).prod (volume_preserving_finTwoArrow ℝ)

noncomputable def slabTime : Measure ℝ := volume.restrict (Ioc 1 2)

instance : IsProbabilityMeasure slabTime := by
  constructor
  rw [slabTime, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

lemma map_parameterMeasure :
    Measure.map chartCoordinates parameterMeasure =
      triangleMeasure.prod (unitTime.prod slabTime) := by
  let T : Set ChartParameters := triangle ×ˢ (Ioc 0 1 ×ˢ Ioc 1 2)
  have hT : MeasurableSet T := measurable_triangle.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hD : chartDomain = chartCoordinates ⁻¹' T := rfl
  let w (p : ChartParameters) := ENNReal.ofReal (triangleWeight p.1)
  have hw : Measurable w := measurable_triangleWeight.ennreal_ofReal.comp measurable_fst
  rw [triangleMeasure, prod_withDensity_left measurable_triangleWeight.ennreal_ofReal,
    unitTime, slabTime, Measure.prod_restrict, Measure.prod_restrict]
  change _ = (volume.restrict T).withDensity w
  ext E hE
  have hc := chartCoordinates_preserving
  rw [Measure.map_apply hc.measurable hE, parameterMeasure, withDensity_apply _ (hc.measurable hE),
    Measure.restrict_restrict (hc.measurable hE), hD, ← preimage_inter,
    withDensity_apply _ hE, Measure.restrict_restrict hE,
    ← lintegral_indicator (hc.measurable (hE.inter hT)), ← lintegral_indicator (hE.inter hT),
    ← hc.lintegral_comp (hw.indicator (hE.inter hT))]
  rfl

lemma parameterMeasure_finite : IsFiniteMeasure parameterMeasure := by
  have := triangleMeasure_finite
  constructor
  calc
    parameterMeasure univ = Measure.map chartCoordinates parameterMeasure univ := by
      rw [Measure.map_apply chartCoordinates_preserving.measurable MeasurableSet.univ, preimage_univ]
    _ < ∞ := by rw [map_parameterMeasure]; exact measure_lt_top _ _

lemma liftedMeasure_finite : IsFiniteMeasure liftedMeasure := by
  have := parameterMeasure_finite
  exact Measure.isFiniteMeasure_map _ _

lemma ae_parameterMeasure_mem : ∀ᵐ c ∂parameterMeasure, c ∈ chartDomain :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurable_chartDomain)

lemma liftedMeasure_positive_det :
    ∀ᵐ c ∂liftedMeasure, 0 < (columnsMatrix c).det := by
  have hD : MeasurableSet {c : ColumnPair | 0 < (columnsMatrix c).det} :=
    measurableSet_lt measurable_const continuous_columnsMatrix.matrix_det.measurable
  rw [liftedMeasure, ae_map_iff measurable_liftChart.aemeasurable hD]
  filter_upwards [ae_parameterMeasure_mem] with c hc
  have ha : 0 < c.1 0 := hc.1.1.1.1
  have hb : 0 < c.1 1 := hc.1.1.2.1
  have ht : 0 < c.2 1 := zero_lt_one.trans hc.2.2.1
  change 0 < (columnsMatrix (liftChart c)).det
  rw [det_liftChart c ha.ne' hb.ne']
  positivity

noncomputable def unscaledLaw : Measure LatticeSpace :=
  Measure.map quotientColumns liftedMeasure

lemma unscaledLaw_finite : IsFiniteMeasure unscaledLaw := by
  have := liftedMeasure_finite
  exact Measure.isFiniteMeasure_map _ _

lemma integral_unscaledLaw {f : LatticeSpace → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    (∫ z, f z ∂unscaledLaw) = ∫ ab, profile f ab ∂triangleMeasure := by
  have hlift : (∫ z, f z ∂unscaledLaw) =
      ∫ c, f (quotientColumns (liftChart c)) ∂parameterMeasure := by
    rw [unscaledLaw, integral_map measurable_quotientColumns.aemeasurable hf.aestronglyMeasurable,
      liftedMeasure]
    have hm : Measurable (fun c => f (quotientColumns c)) := hf.comp measurable_quotientColumns
    exact integral_map measurable_liftChart.aemeasurable hm.aestronglyMeasurable
  rw [hlift]
  let F (p : ChartParameters) := f (evaluationPoint (p.1, p.2.1))
  have hF : Measurable F := hf.comp (measurable_evaluationPoint.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  trans ∫ c, F (chartCoordinates c) ∂parameterMeasure
  · apply integral_congr_ae
    filter_upwards [ae_parameterMeasure_mem] with c hc
    have ha : 0 < c.1 0 := hc.1.1.1.1
    have hb : 0 < c.1 1 := hc.1.1.2.1
    have ht : 0 < c.2 1 := zero_lt_one.trans hc.2.2.1
    change f (quotientColumns (liftChart c)) = f (evaluationPoint ((c.1 0, c.1 1), c.2 0))
    rw [quotientColumns_liftChart c ha hb ht, evaluationPoint_eq _ _ _ ha hb]
  · rw [← integral_map chartCoordinates_preserving.measurable.aemeasurable hF.aestronglyMeasurable,
      map_parameterMeasure]
    have := triangleMeasure_finite
    rw [integral_prod F (Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun _ => hC _))]
    apply integral_congr_ae
    apply ae_of_all
    intro ab
    let G (u : ℝ) := f (evaluationPoint (ab, u))
    have hG : Measurable G := (hf.comp measurable_evaluationPoint).comp
      (measurable_const.prodMk measurable_id)
    have hp := measurePreserving_fst (μ := unitTime) (ν := slabTime)
    change (∫ y : ℝ × ℝ, G y.1 ∂unitTime.prod slabTime) = ∫ u, G u ∂unitTime
    have hi := integral_map (μ := unitTime.prod slabTime) hp.measurable.aemeasurable
      hG.aestronglyMeasurable
    rw [hp.map_eq] at hi
    exact hi.symm

lemma bounded_continuous_profile {f : LatticeSpace → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C) :
    ∀ᵐ ab ∂volume.restrict (lowerSquare 1), ab ∈ triangle →
      ContinuousAt (profile f) ab := by
  apply ae_of_all
  intro ab hab
  apply continuousAt_profile hf.measurable hC
  exact ae_of_all _ fun _ => hf.continuousAt.comp
    (continuousAt_evaluationPoint hab.1.1.1 hab.1.2.1)

lemma density_normalization :
    mobiusDensity * (unscaledLaw Set.univ).toReal = 1 := by
  have hconst : Continuous (fun _ : LatticeSpace => (1 : ℝ)) := continuous_const
  have hb (z : LatticeSpace) : ‖(fun _ : LatticeSpace => (1 : ℝ)) z‖ ≤ 1 := by simp
  have H := orbitIntegral_tendsto hconst.measurable hb (bounded_continuous_profile hconst hb)
  rw [← integral_unscaledLaw hconst.measurable hb, integral_const, smul_eq_mul, mul_one] at H
  have h₁ : Tendsto (fun n : ℕ => orbitIntegral n (fun _ => 1)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [orbitIntegral, hn, setIntegral_const, measureReal_def, Real.volume_Ico]
  exact tendsto_nhds_unique H h₁

lemma mobiusDensity_pos : 0 < mobiusDensity := by
  by_contra! h
  linarith [density_normalization, mul_nonpos_of_nonpos_of_nonneg h
    (ENNReal.toReal_nonneg (a := unscaledLaw univ))]

noncomputable def fareyLaw : Measure LatticeSpace :=
  ENNReal.ofReal mobiusDensity • unscaledLaw

lemma fareyLaw_probability : IsProbabilityMeasure fareyLaw := by
  have := unscaledLaw_finite
  constructor
  change (ENNReal.ofReal mobiusDensity • unscaledLaw : Measure LatticeSpace) univ = 1
  apply (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top unscaledLaw univ))
    ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal mobiusDensity_pos.le, ENNReal.toReal_one]
  exact density_normalization

lemma orbitIntegral_tendsto_fareyLaw {f : LatticeSpace → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, ‖f z‖ ≤ C)
    (hcont : ∀ᵐ ab ∂volume.restrict (lowerSquare 1), ab ∈ triangle →
      ContinuousAt (profile f) ab) :
    Tendsto (fun n => orbitIntegral n f) atTop (𝓝 (∫ z, f z ∂fareyLaw)) := by
  rw [fareyLaw, integral_smul_measure, ENNReal.toReal_ofReal mobiusDensity_pos.le,
    smul_eq_mul, integral_unscaledLaw hf hC]
  exact orbitIntegral_tendsto hf hC hcont

lemma fareyLaw_diagonal :
    (diag2 (2 : ℝ) (by norm_num) : LatticeGroup) ∈ measureStabilizer fareyLaw := by
  have := fareyLaw_probability
  have : IsClosed (integerBasisChanges : Set LatticeGroup) := closed_integerBasisChanges
  have : LocallyCompactSpace LatticeGroup := by
    let : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
      inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
    exact (isClosed_eq
      (by fun_prop : Continuous (Matrix.det : Matrix (Fin 2) (Fin 2) ℝ → ℝ))
      continuous_const).locallyCompactSpace
  have : T2Space LatticeSpace := QuotientGroup.instT2Space
  have : LocallyCompactSpace LatticeSpace := QuotientGroup.instLocallyCompactSpace integerBasisChanges
  have : RegularSpace LatticeSpace := inferInstance
  have : SecondCountableTopology LatticeGroup := by
    let : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
    exact TopologicalSpace.Subtype.secondCountableTopology {g : Matrix (Fin 2) (Fin 2) ℝ | g.det = 1}
  have : SecondCountableTopology LatticeSpace :=
    QuotientGroup.instSecondCountableTopology integerBasisChanges
  have : TopologicalSpace.PseudoMetrizableSpace LatticeSpace :=
    TopologicalSpace.PseudoMetrizableSpace.of_regularSpace_secondCountableTopology LatticeSpace
  let D : LatticeGroup := diag2 (2 : ℝ) (by norm_num)
  let d (z : LatticeSpace) := D • z
  change Measure.map d fareyLaw = fareyLaw
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (measurable_act D).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hf : ∀ z, ‖f z‖ ≤ ‖f‖ := f.norm_coe_le_norm
  have h₁ := orbitIntegral_tendsto_fareyLaw f.continuous.measurable hf
    (bounded_continuous_profile f.continuous hf)
  have h₂c : Continuous (fun z => f (d z)) := f.continuous.comp (continuous_const_smul D)
  have hb (z : LatticeSpace) : ‖f (d z)‖ ≤ ‖f‖ := hf (d z)
  have h₂ := orbitIntegral_tendsto_fareyLaw h₂c.measurable hb (bounded_continuous_profile h₂c hb)
  have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    change n ≤ 2 * n
    omega
  have h₁' := h₁.comp ht
  have h₃ : (fun n => orbitIntegral n (fun z => f (d z))) =ᶠ[atTop]
      (fun n => orbitIntegral (2 * n) f) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [orbitIntegral, dif_pos hn, orbitIntegral, dif_pos (by omega)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => congrArg f (orbitPoint_double n hn x)
  exact tendsto_nhds_unique (h₂.congr' h₃) h₁'


def leftColumnsMeasurableEquiv (g : LatticeGroup) : ColumnPair ≃ᵐ ColumnPair where
  toFun := leftColumns g
  invFun := leftColumns g⁻¹
  left_inv c := by rw [← leftColumns_mul, inv_mul_cancel, leftColumns_one]
  right_inv c := by rw [← leftColumns_mul, mul_inv_cancel, leftColumns_one]
  measurable_toFun := (leftColumns_preserving g).measurable
  measurable_invFun := (leftColumns_preserving g⁻¹).measurable

lemma translated_density_continuous (ν : Measure ColumnPair) [IsFiniteMeasure ν] :
    let V := (volume : Measure ColumnPair)
    let r := fun c => (ν.rnDeriv V c).toReal
    let f := (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := V)).toL1 r
    ContinuousAt (fun g : LatticeGroup =>
      Lp.compMeasurePreserving (leftColumnsMap g⁻¹) (leftColumns_preserving g⁻¹) f) 1 := by
  dsimp only
  exact continuousAt_const.compMeasurePreservingLp
    (continuous_leftColumnsMap.comp continuous_inv).continuousAt
    (fun g => leftColumns_preserving g⁻¹) ENNReal.one_ne_top

/- Translations of the lifted density are continuous in L¹. Its pushforward therefore
has uniformly small changes on measurable events near the identity. -/
lemma law_translation_continuous (ν : Measure ColumnPair) [IsFiniteMeasure ν]
    (hν : ν ≪ (volume : Measure ColumnPair))
    (hpos : ∀ᵐ c ∂ν, 0 < (columnsMatrix c).det) :
    let μ := Measure.map quotientColumns ν
    ∀ ε : ℝ, 0 < ε → ∀ᶠ g : LatticeGroup in 𝓝 1,
      ∀ E : Set LatticeSpace, MeasurableSet E →
        |((Measure.map (fun x : LatticeSpace => g • x) μ) E).toReal - (μ E).toReal| < ε := by
  dsimp only
  intro ε hε
  let φ := quotientColumns
  let V := (volume : Measure ColumnPair)
  let r := fun c => (ν.rnDeriv V c).toReal
  have hr : Integrable r V := Measure.integrable_toReal_rnDeriv
  let f := hr.toL1 r
  let f' (g : LatticeGroup) :=
    Lp.compMeasurePreserving (leftColumnsMap g⁻¹) (leftColumns_preserving g⁻¹) f
  have hcont : ContinuousAt f' 1 := translated_density_continuous ν
  have h1 : f' 1 = f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f (leftColumns_preserving
      ((1 : LatticeGroup)⁻¹))] with c hc
    simpa [f', leftColumnsMap, leftColumns_one] using hc
  have hlim : Tendsto (fun g => dist (f' g) f) (𝓝 1) (𝓝 0) := by
    simpa only [h1, dist_self] using (hcont.dist
      (continuousAt_const (y := f)))
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with g hg E hE
  let S := φ ⁻¹' E
  have hφ := measurable_quotientColumns
  have hS : MeasurableSet S := hφ hE
  have hmaps : (Measure.map (fun x : LatticeSpace => g • x) (Measure.map φ ν)) E =
      ν (leftColumns g ⁻¹' S) := by
    rw [Measure.map_map (measurable_act g) hφ, Measure.map_apply ((measurable_act g).comp hφ) hE]
    apply measure_congr
    filter_upwards [hpos] with c hc
    change (g • quotientColumns c ∈ E) = (quotientColumns (leftColumns g c) ∈ E)
    rw [quotientColumns_left g c hc]
  have hg' := (leftColumns_preserving g).setIntegral_preimage_emb
    (leftColumnsMeasurableEquiv g).measurableEmbedding (fun c => r (leftColumns g⁻¹ c)) S
  have hinv (c : ColumnPair) : leftColumns g⁻¹ (leftColumns g c) = c := by
    rw [← leftColumns_mul, inv_mul_cancel, leftColumns_one]
  have hg'' : (∫ c in leftColumns g ⁻¹' S, r c ∂V) =
      ∫ c in S, r (leftColumns g⁻¹ c) ∂V := by
    change (∫ c in leftColumns g ⁻¹' S, r (leftColumns g⁻¹ (leftColumns g c)) ∂V) = _ at hg'
    simpa only [hinv] using hg'
  rw [hmaps, Measure.map_apply hφ hE]
  change |ν.real (leftColumns g ⁻¹' S) - ν.real S| < ε
  rw [← Measure.setIntegral_toReal_rnDeriv hν, ← Measure.setIntegral_toReal_rnDeriv hν]
  change |(∫ c in leftColumns g ⁻¹' S, r c ∂V) - ∫ c in S, r c ∂V| < ε
  rw [hg'']
  have h₁ : (∫ c in S, r (leftColumns g⁻¹ c) ∂V) = ∫ c in S, f' g c ∂V := by
    apply integral_congr_ae
    have hfa := Lp.coeFn_compMeasurePreserving f (leftColumns_preserving g⁻¹)
    have hfb := (leftColumns_preserving g⁻¹).quasiMeasurePreserving.ae_eq_comp hr.coeFn_toL1
    exact ae_mono Measure.restrict_le_self (hfa.trans hfb).symm
  have h₂ : (∫ c in S, r c ∂V) = ∫ c in S, f c ∂V :=
    integral_congr_ae (ae_mono Measure.restrict_le_self hr.coeFn_toL1.symm)
  rw [h₁, h₂, ← integral_sub
    (L1.integrable_coeFn (f' g)).integrableOn (L1.integrable_coeFn f).integrableOn,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  rw [L1.dist_eq_integral_dist] at hg
  refine (setIntegral_le_integral (by fun_prop) (ae_of_all _ fun c => norm_nonneg _)).trans_lt ?_
  simpa only [dist_eq_norm] using hg

lemma fareyLaw_invariant (g : LatticeGroup) :
    Measure.map (fun z : LatticeSpace => g • z) fareyLaw = fareyLaw := by
  have := fareyLaw_probability
  have := liftedMeasure_finite
  refine invariant_of_diagonal fareyLaw ?_ fareyLaw_diagonal g
  intro ε hε
  have hρ := law_translation_continuous liftedMeasure liftedMeasure_ac liftedMeasure_positive_det
  filter_upwards [hρ (ε / mobiusDensity) (div_pos hε mobiusDensity_pos)] with h hh E hE
  rw [fareyLaw, Measure.map_smul, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal mobiusDensity_pos.le, ← mul_sub, abs_mul,
    abs_of_pos mobiusDensity_pos]
  exact (mul_lt_mul_of_pos_left (hh E hE) mobiusDensity_pos).trans_eq (by
    field_simp [mobiusDensity_pos.ne'])

lemma farey_count_limit {m : ℕ} (a b : Fin m → ℝ) (k : Fin m → ℕ) :
    Tendsto (fun n : ℕ => volume (Ico (0 : ℝ) 1 ∩ countEvent (zoom n) a b k))
      atTop (𝓝 (fareyLaw (countEvent latticePoints a b k))) := by
  have := fareyLaw_probability
  let E := countEvent latticePoints a b k
  let f := E.indicator (fun _ => (1 : ℝ))
  have hE : MeasurableSet E := measurable_lattice_count a b k
  have hC (z : LatticeSpace) : ‖f z‖ ≤ 1 := by by_cases h : z ∈ E <;> simp [f, h]
  have ht := orbitIntegral_tendsto_fareyLaw (measurable_const.indicator hE) hC
    (countEvent_profile_continuous a b k)
  have htarget : (∫ z, f z ∂fareyLaw) = (fareyLaw E).toReal := by
    change (∫ z, E.indicator (fun _ => (1 : ℝ)) z ∂fareyLaw) = _
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  rw [htarget] at ht
  have hl : Tendsto (fun n : ℕ => (volume (Ico (0 : ℝ) 1 ∩ countEvent (zoom n) a b k)).toReal)
      atTop (𝓝 (fareyLaw E).toReal) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [orbitIntegral, dif_pos hn]
    have hEq : orbitPoint n hn ⁻¹' E = countEvent (zoom n) a b k := by
      ext x
      change (∀ i, (latticePoints (orbitPoint n hn x) ∩ _).encard = _) ↔ _
      unfold orbitPoint
      rw [← zoom_eq_orbit n hn.ne' x]
      rfl
    change (∫ x in Ico (0 : ℝ) 1, (orbitPoint n hn ⁻¹' E).indicator (fun _ => (1 : ℝ)) x) = _
    have hm := (continuous_orbitPoint n hn).measurable hE
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.restrict_apply hm, inter_comm, hEq]
  have h₁ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h₁
  refine h₁.congr' (.of_forall fun n => ?_)
  apply ENNReal.ofReal_toReal
  exact measure_ne_top_of_subset inter_subset_left (by simp [Real.volume_Ico])

end OMA.X_mo_326790

theorem OMA.solution : type_of% @OMA.S_mo_326790.main := by
  open OMA.X_mo_326790 in
  exact ⟨fareyLaw, fareyLaw_probability, fareyLaw_invariant, fun _ a b k =>
    ⟨fun n => measurable_zoom_count n a b k, measurable_lattice_count a b k,
      farey_count_limit a b k⟩⟩
