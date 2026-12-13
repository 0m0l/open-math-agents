import OMAStatements.S_mo_453879

open OMA.S_mo_453879
open CategoryTheory MeasureTheory Limits

namespace OMA.P_mo_453879

/-! ### Part 1: Covering net bound -/

lemma part1 :
    ∀ (d n m : ℕ) (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
      (K : Set (Euclidean d)) (ε p : ℝ) (center : Fin m → Euclidean d),
      0 < n → K.Nonempty → IsCompact K → μ K = 1 → 0 < ε → 0 < p → p ≤ 1 →
      (∀ x ∈ K, ∃ i, dist x (center i) < ε / 2) →
      (∀ i, p ≤ μ.real (Metric.ball (center i) (ε / 2))) →
      failureProbability μ n K ε ≤ m * (1 - p) ^ n := by
  intro d n m μ _ K ε p center hn hKne hKcomp hμK hε hp0 hp1 hcov hball
  have : IsProbabilityMeasure (sampleLaw μ n) := by
    dsimp [sampleLaw]
    infer_instance
  let E : Set (Fin n → Euclidean d) := {x | ε < Metric.hausdorffDist K (Set.range x)}
  let B₀ : Set (Fin n → Euclidean d) := (Set.univ.pi fun _ : Fin n => K)ᶜ
  let B : Fin m → Set (Fin n → Euclidean d) :=
    fun i => Set.univ.pi fun _ : Fin n => (Metric.ball (center i) (ε / 2))ᶜ
  have hsub : E ⊆ B₀ ∪ ⋃ i : Fin m, B i := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨hxK, hxB⟩
    have hxK' : ∀ j : Fin n, x j ∈ K := by
      simp only [B₀, Set.mem_compl_iff, not_not, Set.mem_univ_pi] at hxK
      exact hxK
    have hhit : ∀ i : Fin m, ∃ j : Fin n, x j ∈ Metric.ball (center i) (ε / 2) := by
      intro i
      have hi := hxB i
      simp only [B, Set.mem_univ_pi, Set.mem_compl_iff, not_forall, not_not] at hi
      exact hi
    have hhd : Metric.hausdorffDist K (Set.range x) ≤ ε := by
      refine Metric.hausdorffDist_le_of_mem_dist hε.le ?_ ?_
      · intro y hy
        obtain ⟨i, hi⟩ := hcov y hy
        obtain ⟨j, hj⟩ := hhit i
        refine ⟨x j, ⟨j, rfl⟩, ?_⟩
        calc dist y (x j) ≤ dist y (center i) + dist (center i) (x j) := dist_triangle _ _ _
          _ = dist y (center i) + dist (x j) (center i) := by rw [dist_comm (center i) (x j)]
          _ ≤ ε / 2 + ε / 2 := add_le_add hi.le (Metric.mem_ball.mp hj).le
          _ = ε := by ring
      · intro y hy
        rcases hy with ⟨j, rfl⟩
        exact ⟨x j, hxK' j, by simp [hε.le]⟩
    exact not_lt_of_ge hhd hx
  have hB₀ : (sampleLaw μ n) B₀ = 0 := by
    have hpi : (sampleLaw μ n) (Set.univ.pi fun _ : Fin n => K) = 1 := by
      simp [sampleLaw, Measure.pi_pi, hμK]
    have h1 : (sampleLaw μ n) (Set.univ.pi fun _ : Fin n => K) + (sampleLaw μ n) B₀ = 1 := by
      rw [← measure_union disjoint_compl_right (MeasurableSet.univ_pi fun _ => hKcomp.measurableSet).compl]
      simp [B₀]
    rw [hpi] at h1
    have htop : (1 : ENNReal) ≠ ⊤ := ENNReal.one_ne_top
    exact ENNReal.add_right_inj htop |>.mp (by simpa using h1)
  have hB₀_real : (sampleLaw μ n).real B₀ = 0 := by
    simp [Measure.real, hB₀]
  have hBi : ∀ i : Fin m, (sampleLaw μ n).real (B i) ≤ (1 - p) ^ n := by
    intro i
    have hpi : (sampleLaw μ n) (B i) = (μ (Metric.ball (center i) (ε / 2))ᶜ) ^ n := by
      simp [sampleLaw, B, Measure.pi_pi]
    have hcompl : μ.real (Metric.ball (center i) (ε / 2))ᶜ = 1 - μ.real (Metric.ball (center i) (ε / 2)) := by
      rw [Measure.real, prob_compl_eq_one_sub Metric.isOpen_ball.measurableSet,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      rfl
    have hreal : (sampleLaw μ n).real (B i) = (μ.real (Metric.ball (center i) (ε / 2))ᶜ) ^ n := by
      simp [Measure.real, hpi, ENNReal.toReal_pow]
    have hle1 : μ.real (Metric.ball (center i) (ε / 2)) ≤ 1 := by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := μ) (s := Metric.ball (center i) (ε / 2)))
    rw [hreal, hcompl]
    exact pow_le_pow_left₀ (by linarith) (by linarith [hball i]) n
  calc failureProbability μ n K ε
      = (sampleLaw μ n).real E := rfl
    _ ≤ (sampleLaw μ n).real (B₀ ∪ ⋃ i : Fin m, B i) :=
        measureReal_mono hsub (measure_ne_top (sampleLaw μ n) _)
    _ ≤ (sampleLaw μ n).real B₀ + (sampleLaw μ n).real (⋃ i : Fin m, B i) :=
        measureReal_union_le _ _
    _ = (sampleLaw μ n).real (⋃ i : Fin m, B i) := by rw [hB₀_real, zero_add]
    _ ≤ ∑ i : Fin m, (sampleLaw μ n).real (B i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin m, (1 - p) ^ n := Finset.sum_le_sum fun i _ => hBi i
    _ = m * (1 - p) ^ n := by simp

/-! ### Part 2: Packing number bound -/

lemma exists_maximal_packing {d : ℕ} {K : Set (Euclidean d)} (hK : IsCompact K)
    {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset (Euclidean d),
      (↑S : Set (Euclidean d)) ⊆ K ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y) ∧
      (∀ x ∈ K, ∃ y ∈ S, dist x y < r) := by
  have htb : TotallyBounded K := hK.totallyBounded
  obtain ⟨t, htfin, htcov⟩ := Metric.totallyBounded_iff.mp htb (r / 2) (half_pos hr)
  let tfin : Finset (Euclidean d) := htfin.toFinset
  have hcard_le : ∀ S : Finset (Euclidean d),
      (↑S : Set (Euclidean d)) ⊆ K →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y) →
      S.card ≤ tfin.card := by
    intro S hSK hsep
    have hex : ∀ x : S, ∃ y ∈ tfin, dist x.1 y < r / 2 := by
      intro x
      have hxK : x.1 ∈ K := hSK x.2
      have hx := htcov hxK
      simp only [Set.mem_iUnion] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      exact ⟨y, htfin.mem_toFinset.mpr hy, Metric.mem_ball.mp hxy⟩
    choose f hf_mem hf_dist using hex
    have hinj : Function.Injective f := by
      intro x₁ x₂ heq
      by_contra hne
      have hne' : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
      have h1 := hsep x₁.1 x₁.2 x₂.1 x₂.2 hne'
      have h2 : dist x₁.1 x₂.1 < r := by
        calc dist x₁.1 x₂.1 ≤ dist x₁.1 (f x₁) + dist (f x₁) x₂.1 := dist_triangle _ _ _
          _ = dist x₁.1 (f x₁) + dist x₂.1 (f x₂) := by rw [heq, dist_comm (f x₂) x₂.1]
          _ < r / 2 + r / 2 := add_lt_add (hf_dist x₁) (hf_dist x₂)
          _ = r := by ring
      linarith
    have hcard : Fintype.card S ≤ tfin.card := by
      calc Fintype.card S = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ tfin.card := Finset.card_le_card (by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
            exact hf_mem x)
    simpa using hcard
  let P : ℕ → Prop := fun k =>
    ∃ S : Finset (Euclidean d), S.card = k ∧ (↑S : Set (Euclidean d)) ⊆ K ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y)
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  classical
  let kmax := Nat.findGreatest P tfin.card
  have hkmax : P kmax := Nat.findGreatest_spec (Nat.zero_le _) hP0
  rcases hkmax with ⟨S, hScard, hSK, hSsep⟩
  refine ⟨S, hSK, hSsep, ?_⟩
  intro x hxK
  by_contra hnot
  push_neg at hnot
  have hxnot : x ∉ S := fun hxS => by
    have := hnot x hxS
    simp only [dist_self] at this
    linarith
  let S' := insert x S
  have hS'K : (↑S' : Set (Euclidean d)) ⊆ K := by
    intro y hy
    simp only [S', Finset.coe_insert, Set.mem_insert_iff] at hy
    rcases hy with rfl | hy
    · exact hxK
    · exact hSK hy
  have hS'sep : ∀ a ∈ S', ∀ b ∈ S', a ≠ b → r ≤ dist a b := by
    intro a ha b hb hab
    simp only [S', Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hnot b hb
    · rw [dist_comm]; exact hnot a ha
    · exact hSsep a ha b hb hab
  have hS'card : S'.card = kmax + 1 := by
    rw [Finset.card_insert_of_notMem hxnot, hScard]
  have hS'le : kmax + 1 ≤ tfin.card := by
    rw [← hS'card]
    exact hcard_le S' hS'K hS'sep
  have hPk1 : P (kmax + 1) := ⟨S', hS'card, hS'K, hS'sep⟩
  have hle := Nat.le_findGreatest hS'le hPk1
  omega

lemma part2 :
    ∀ (d n q : ℕ) (μ : Measure (Euclidean d)) [IsProbabilityMeasure μ]
      (K : Set (Euclidean d)) (ε c : ℝ),
      0 < n → K.Nonempty → IsCompact K → μ K = 1 → 0 < ε → 0 < c →
      (∀ x ∈ K, ∀ r : ℝ, 0 < r → r ≤ ε / 2 → c * r ^ q ≤ μ.real (Metric.ball x r)) →
      failureProbability μ n K ε ≤
        Real.exp (-((n : ℝ) * c * (ε / 2) ^ q)) / (c * (ε / 4) ^ q) := by
  intro d n q μ _ K ε c hn hKne hKcomp hμK hε hc hvol
  obtain ⟨S, hSK, hSsep, hScov⟩ := exists_maximal_packing hKcomp (half_pos hε)
  let m := S.card
  let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let center : Fin m → Euclidean d := fun i => (e i).1
  have hcenter_mem : ∀ i, center i ∈ K := fun i => hSK (e i).2
  let p : ℝ := c * (ε / 2) ^ q
  have hp0 : 0 < p := by positivity
  have hKne' := hKne
  obtain ⟨x₀, hx₀⟩ := hKne'
  have hp1 : p ≤ 1 := by
    calc p = c * (ε / 2) ^ q := rfl
      _ ≤ μ.real (Metric.ball x₀ (ε / 2)) := hvol x₀ hx₀ (ε / 2) (half_pos hε) le_rfl
      _ ≤ 1 := by simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ))
  have hcov : ∀ x ∈ K, ∃ i : Fin m, dist x (center i) < ε / 2 := by
    intro x hx
    obtain ⟨y, hyS, hxy⟩ := hScov x hx
    refine ⟨e.symm ⟨y, hyS⟩, ?_⟩
    simpa [center] using hxy
  have hball : ∀ i : Fin m, p ≤ μ.real (Metric.ball (center i) (ε / 2)) :=
    fun i => hvol (center i) (hcenter_mem i) (ε / 2) (half_pos hε) le_rfl
  have h1 := part1 d n m μ K ε p center hn hKne hKcomp hμK hε hp0 hp1 hcov hball
  have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin m => Metric.ball (center i) (ε / 4)) := by
    intro i j hij
    change Disjoint (Metric.ball (center i) (ε / 4)) (Metric.ball (center j) (ε / 4))
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hne : center i ≠ center j := by
      intro heq
      apply hij
      exact e.injective (Subtype.ext heq)
    have hsep := hSsep (center i) (e i).2 (center j) (e j).2 hne
    have htri : dist (center i) (center j) < ε / 2 := by
      calc dist (center i) (center j)
          ≤ dist (center i) z + dist z (center j) := dist_triangle _ _ _
        _ = dist z (center i) + dist z (center j) := by rw [dist_comm (center i) z]
        _ < ε / 4 + ε / 4 := add_lt_add (Metric.mem_ball.mp hzi) (Metric.mem_ball.mp hzj)
        _ = ε / 2 := by ring
    linarith
  have hm_bound : (m : ℝ) * (c * (ε / 4) ^ q) ≤ 1 := by
    have hsum : (m : ℝ) * (c * (ε / 4) ^ q) ≤ ∑ i : Fin m, μ.real (Metric.ball (center i) (ε / 4)) := by
      calc (m : ℝ) * (c * (ε / 4) ^ q)
          = ∑ _i : Fin m, c * (ε / 4) ^ q := by simp
        _ ≤ ∑ i : Fin m, μ.real (Metric.ball (center i) (ε / 4)) :=
            Finset.sum_le_sum fun i _ =>
              hvol (center i) (hcenter_mem i) (ε / 4) (by positivity) (by linarith)
    have hunion : ∑ i : Fin m, μ.real (Metric.ball (center i) (ε / 4)) =
        μ.real (⋃ i : Fin m, Metric.ball (center i) (ε / 4)) := by
      rw [measureReal_iUnion_fintype hdisj (fun _ => Metric.isOpen_ball.measurableSet)
        (fun _ => measure_ne_top μ _)]
    calc (m : ℝ) * (c * (ε / 4) ^ q)
        ≤ μ.real (⋃ i : Fin m, Metric.ball (center i) (ε / 4)) := hsum.trans_eq hunion
      _ ≤ 1 := by simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ))
  have hdenom : 0 < c * (ε / 4) ^ q := by positivity
  have hm_le : (m : ℝ) ≤ 1 / (c * (ε / 4) ^ q) := (le_div_iff₀ hdenom).mpr hm_bound
  have hexp : (1 - p) ^ n ≤ Real.exp (-((n : ℝ) * p)) := by
    have hbase : 1 - p ≤ Real.exp (-p) := by
      linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ n ≤ (Real.exp (-p)) ^ n := pow_le_pow_left₀ (by linarith) hbase n
      _ = Real.exp ((n : ℝ) * (-p)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((n : ℝ) * p)) := by ring_nf
  calc failureProbability μ n K ε
      ≤ (m : ℝ) * (1 - p) ^ n := h1
    _ ≤ (1 / (c * (ε / 4) ^ q)) * Real.exp (-((n : ℝ) * p)) := by
        exact mul_le_mul hm_le hexp (pow_nonneg (by linarith) n) (by positivity)
    _ = Real.exp (-((n : ℝ) * c * (ε / 2) ^ q)) / (c * (ε / 4) ^ q) := by
        simp only [p]
        ring

/-! ### Part 3: Interleaving stability of persistent rank -/

lemma rank_comp_le_middle {A B C D : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    [AddCommGroup D] [Module ℚ D]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (h : C →ₗ[ℚ] D) :
    Module.rank ℚ (LinearMap.range ((h.comp g).comp f)) ≤
      Module.rank ℚ (LinearMap.range g) := by
  have hsub : LinearMap.range ((h.comp g).comp f) ≤ (LinearMap.range g).map h := by
    rintro y ⟨a, rfl⟩
    exact ⟨g (f a), ⟨f a, rfl⟩, rfl⟩
  calc Module.rank ℚ (LinearMap.range ((h.comp g).comp f))
      ≤ Module.rank ℚ ((LinearMap.range g).map h) := Submodule.rank_mono hsub
    _ ≤ Module.rank ℚ (LinearMap.range g) := rank_map_le h (LinearMap.range g)

lemma offset_subset_of_hausdorffDist {d : ℕ} {K S : Set (Euclidean d)} {ε r : ℝ}
    (hKne : K.Nonempty) (hSne : S.Nonempty) (hKcomp : IsCompact K) (hScomp : IsCompact S)
    (hKS : Metric.hausdorffDist K S ≤ ε) :
    offset K r ⊆ offset S (r + ε) := by
  intro x hx
  have hfin : Metric.hausdorffEDist K S ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hKne hSne hKcomp.isBounded hScomp.isBounded
  calc Metric.infDist x S ≤ Metric.infDist x K + Metric.hausdorffDist K S :=
        Metric.infDist_le_infDist_add_hausdorffDist hfin
    _ ≤ r + ε := add_le_add hx hKS

lemma persistentRank_le_of_interleave {d : ℕ} (k : ℕ) {K₁ K₂ : Set (Euclidean d)}
    {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (ha : offset K₁ a₁ ⊆ offset K₂ a₂) (hb : offset K₂ b₂ ⊆ offset K₁ b₁) :
    persistentRank k K₁ a₁ b₁ ≤ persistentRank k K₂ a₂ b₂ := by
  simp only [persistentRank, dif_pos h1, dif_pos h2]
  let f : TopCat.of (offset K₁ a₁) ⟶ TopCat.of (offset K₂ a₂) :=
    TopCat.ofHom ⟨fun x => ⟨x.val, ha x.property⟩,
      continuous_subtype_val.subtype_mk fun x => ha x.property⟩
  let g : TopCat.of (offset K₂ a₂) ⟶ TopCat.of (offset K₂ b₂) :=
    TopCat.ofHom ⟨fun x => ⟨x.val, le_trans x.property h2⟩,
      continuous_subtype_val.subtype_mk _⟩
  let h : TopCat.of (offset K₂ b₂) ⟶ TopCat.of (offset K₁ b₁) :=
    TopCat.ofHom ⟨fun x => ⟨x.val, hb x.property⟩,
      continuous_subtype_val.subtype_mk fun x => hb x.property⟩
  let inc : TopCat.of (offset K₁ a₁) ⟶ TopCat.of (offset K₁ b₁) :=
    TopCat.ofHom ⟨fun x => ⟨x.val, le_trans x.property h1⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hcomp : f ≫ g ≫ h = inc := rfl
  have hmap : ((rationalHomology k).map inc).hom =
      (((rationalHomology k).map h).hom.comp ((rationalHomology k).map g).hom).comp
        ((rationalHomology k).map f).hom := by
    rw [← hcomp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl
  rw [hmap]
  exact rank_comp_le_middle _ _ _

lemma part3 :
    ∀ (d k : ℕ) (K S : Set (Euclidean d)) (ε a b : ℝ),
      K.Nonempty → S.Nonempty → IsCompact K → IsCompact S → 0 ≤ ε →
      Metric.hausdorffDist K S ≤ ε → a + 2 * ε ≤ b →
      persistentRank k K (a - ε) (b + ε) ≤ persistentRank k S a b ∧
      persistentRank k S a b ≤ persistentRank k K (a + ε) (b - ε) := by
  intro d k K S ε a b hKne hSne hKcomp hScomp hε hKS hab
  have hSK : Metric.hausdorffDist S K ≤ ε := by rwa [Metric.hausdorffDist_comm]
  constructor
  · refine persistentRank_le_of_interleave k (by linarith) (by linarith) ?_ ?_
    · simpa [sub_add_cancel] using
        offset_subset_of_hausdorffDist hKne hSne hKcomp hScomp hKS (r := a - ε)
    · exact offset_subset_of_hausdorffDist hSne hKne hScomp hKcomp hSK (r := b)
  · refine persistentRank_le_of_interleave k (by linarith) (by linarith) ?_ ?_
    · exact offset_subset_of_hausdorffDist hSne hKne hScomp hKcomp hSK (r := a)
    · simpa [sub_add_cancel] using
        offset_subset_of_hausdorffDist hKne hSne hKcomp hScomp hKS (r := b - ε)

/-! ### Part 4: Circle H₁ = ℚ and adversarial no-atom measure -/

section S1Homology

open Simplicial

noncomputable abbrev T1 := AddCircle (1 : ℝ)

noncomputable def piCircle : ℝ → T1 := (↑)

lemma isCoveringMap_piCircle : IsCoveringMap piCircle :=
  AddCircle.isCoveringMap_coe (1 : ℝ)

lemma piCircle_add_int (x : ℝ) (k : ℤ) : piCircle (x + k) = piCircle x := by
  change (↑(x + (k : ℝ)) : AddCircle (1 : ℝ)) = ↑x
  rw [QuotientAddGroup.eq_iff_sub_mem]
  have : (x + (k : ℝ)) - x = (k : ℤ) • (1 : ℝ) := by simp
  rw [this]
  exact AddSubgroup.zsmul_mem_zmultiples _ _

lemma piCircle_eq_iff (x y : ℝ) : piCircle x = piCircle y ↔ ∃ k : ℤ, x - y = k := by
  change (↑x : AddCircle (1 : ℝ)) = ↑y ↔ ∃ k : ℤ, x - y = k
  rw [QuotientAddGroup.eq_iff_sub_mem]
  constructor
  · intro h
    rcases AddSubgroup.mem_zmultiples_iff.mp h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hk
    exact hk.symm
  · rintro ⟨k, hk⟩
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨k, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    exact hk.symm

noncomputable def sec (z : T1) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 z).1

lemma sec_spec (z : T1) : piCircle (sec z) = z := by
  exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z

lemma sec_zero : sec (0 : T1) = 0 := by
  dsimp [sec]
  have h : (AddCircle.equivIco (1 : ℝ) 0) (0 : T1) = ⟨0, by simp⟩ := by
    apply (AddCircle.equivIco (1 : ℝ) 0).symm.injective
    simp [AddCircle.equivIco]
  rw [h]

def stdVert {n : ℕ} (i : Fin (n + 1)) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨Pi.single i 1,
    fun j => by by_cases hj : j = i <;> simp [hj],
    by simp⟩

lemma stdSimplex_contractible (n : ℕ) : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨(stdVert 0).1, (stdVert 0).2⟩

lemma stdSimplex_simplyConnected (n : ℕ) : SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  haveI := stdSimplex_contractible n
  SimplyConnectedSpace.ofContractible _

lemma stdSimplex_locallyPathConnected (n : ℕ) :
    LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace

noncomputable def liftSimplex {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), T1)) :
    C(stdSimplex ℝ (Fin (n + 1)), ℝ) :=
  haveI := stdSimplex_simplyConnected n
  haveI := stdSimplex_locallyPathConnected n
  (isCoveringMap_piCircle.existsUnique_continuousMap_lifts f (a₀ := stdVert 0)
    (e₀ := sec (f (stdVert 0))) (sec_spec _)).choose

lemma liftSimplex_v0 {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), T1)) :
    liftSimplex f (stdVert 0) = sec (f (stdVert 0)) := by
  haveI := stdSimplex_simplyConnected n
  haveI := stdSimplex_locallyPathConnected n
  exact (isCoveringMap_piCircle.existsUnique_continuousMap_lifts f (a₀ := stdVert 0)
    (e₀ := sec (f (stdVert 0))) (sec_spec _)).choose_spec.1.1

lemma piCircle_comp_liftSimplex {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), T1)) :
    piCircle ∘ liftSimplex f = f := by
  haveI := stdSimplex_simplyConnected n
  haveI := stdSimplex_locallyPathConnected n
  exact (isCoveringMap_piCircle.existsUnique_continuousMap_lifts f (a₀ := stdVert 0)
    (e₀ := sec (f (stdVert 0))) (sec_spec _)).choose_spec.1.2

lemma liftSimplex_unique {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), T1))
    (g : C(stdSimplex ℝ (Fin (n + 1)), ℝ)) (hg : piCircle ∘ g = f) :
    ∃ k : ℤ, ∀ t, g t = liftSimplex f t + k := by
  have h0 : piCircle (g (stdVert 0)) = piCircle (liftSimplex f (stdVert 0)) := by
    have h1 := congr_fun hg (stdVert 0)
    have h2 := congr_fun (piCircle_comp_liftSimplex f) (stdVert 0)
    exact h1.trans h2.symm
  obtain ⟨k, hk⟩ := (piCircle_eq_iff _ _).mp h0
  refine ⟨k, fun t => ?_⟩
  haveI := stdSimplex_simplyConnected n
  haveI := stdSimplex_locallyPathConnected n
  let g' : C(stdSimplex ℝ (Fin (n + 1)), ℝ) :=
    ⟨fun x => liftSimplex f x + k, (liftSimplex f).continuous.add continuous_const⟩
  have hg'0 : g' (stdVert 0) = g (stdVert 0) := by
    change liftSimplex f (stdVert 0) + k = g (stdVert 0)
    linarith
  have hg'comp : piCircle ∘ g' = f := by
    ext x
    change piCircle (liftSimplex f x + k) = f x
    rw [piCircle_add_int]
    exact congr_fun (piCircle_comp_liftSimplex f) x
  have heq : g = g' :=
    (isCoveringMap_piCircle.existsUnique_continuousMap_lifts f (stdVert 0)
      (g (stdVert 0)) (congr_fun hg (stdVert 0))).unique ⟨rfl, hg⟩ ⟨hg'0, hg'comp⟩
  exact congr_fun (congr_arg DFunLike.coe heq) t

noncomputable def windingInt (f : C(stdSimplex ℝ (Fin 2), T1)) : ℤ :=
  ((piCircle_eq_iff (liftSimplex f (stdVert 1)) (sec (f (stdVert 1)))).mp (by
    rw [sec_spec]
    exact congr_fun (piCircle_comp_liftSimplex f) (stdVert 1))).choose

lemma windingInt_spec (f : C(stdSimplex ℝ (Fin 2), T1)) :
    (windingInt f : ℝ) = liftSimplex f (stdVert 1) - sec (f (stdVert 1)) := by
  exact ((piCircle_eq_iff (liftSimplex f (stdVert 1)) (sec (f (stdVert 1)))).mp (by
    rw [sec_spec]
    exact congr_fun (piCircle_comp_liftSimplex f) (stdVert 1))).choose_spec.symm

lemma windingInt_of_lift (f : C(stdSimplex ℝ (Fin 2), T1))
    (g : C(stdSimplex ℝ (Fin 2), ℝ)) (hg : piCircle ∘ g = f) :
    (windingInt f : ℝ) = (g (stdVert 1) - sec (f (stdVert 1))) - (g (stdVert 0) - sec (f (stdVert 0))) := by
  obtain ⟨k, hk⟩ := liftSimplex_unique f g hg
  rw [hk (stdVert 1), hk (stdVert 0), liftSimplex_v0, windingInt_spec]
  ring

noncomputable def affine1Real (a b : ℝ) : C(stdSimplex ℝ (Fin 2), ℝ) :=
  ⟨fun t => t.1 0 * a + t.1 1 * b,
    ((continuous_apply 0).comp continuous_subtype_val |>.mul continuous_const).add
      ((continuous_apply 1).comp continuous_subtype_val |>.mul continuous_const)⟩

noncomputable def affine2Real (a b c : ℝ) : C(stdSimplex ℝ (Fin 3), ℝ) :=
  ⟨fun t => t.1 0 * a + t.1 1 * b + t.1 2 * c,
    (((continuous_apply 0).comp continuous_subtype_val |>.mul continuous_const).add
      ((continuous_apply 1).comp continuous_subtype_val |>.mul continuous_const)).add
      ((continuous_apply 2).comp continuous_subtype_val |>.mul continuous_const)⟩

noncomputable def piCont : C(ℝ, T1) := ⟨piCircle, isCoveringMap_piCircle.continuous⟩

noncomputable def S1SSet : SSet.{0} := TopCat.toSSet.obj (TopCat.of T1)

noncomputable def toSimplex {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), T1)) : S1SSet _⦋n⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of T1) (.op ⦋n⦌)).symm f

noncomputable def ofSimplex {n : ℕ} (s : S1SSet _⦋n⦌) : C(stdSimplex ℝ (Fin (n + 1)), T1) :=
  (TopCat.toSSetObjEquiv (TopCat.of T1) (.op ⦋n⦌)) s

lemma ofSimplex_toSimplex {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), T1)) :
    ofSimplex (toSimplex f) = f :=
  Equiv.apply_symm_apply _ _

lemma toSimplex_ofSimplex {n : ℕ} (s : S1SSet _⦋n⦌) :
    toSimplex (ofSimplex s) = s :=
  Equiv.symm_apply_apply _ _

lemma ofSimplex_delta {n : ℕ} (i : Fin (n + 2)) (s : S1SSet _⦋n + 1⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    ofSimplex (S1SSet.δ i s) t = ofSimplex s (stdSimplex.map (SimplexCategory.δ i) t) :=
  rfl


lemma stdVert_eq_vertex {n : ℕ} (i : Fin (n + 1)) :
    stdVert i = stdSimplex.vertex i := rfl

lemma stdSimplex_map_delta_vert {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    stdSimplex.map (SimplexCategory.δ i) (stdVert j) = stdVert (i.succAbove j) := by
  rw [stdVert_eq_vertex, stdVert_eq_vertex, stdSimplex.map_vertex]
  rfl

lemma stdSimplex_map_delta1_0 (t : stdSimplex ℝ (Fin 1)) :
    stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) t = stdVert 1 := by
  obtain rfl : t = stdVert 0 := Subsingleton.elim _ _
  rw [stdSimplex_map_delta_vert]
  rfl

lemma stdSimplex_map_delta1_1 (t : stdSimplex ℝ (Fin 1)) :
    stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) t = stdVert 0 := by
  obtain rfl : t = stdVert 0 := Subsingleton.elim _ _
  rw [stdSimplex_map_delta_vert]
  rfl

noncomputable def affine1 (a b : ℝ) : S1SSet _⦋1⦌ :=
  toSimplex (piCont.comp (affine1Real a b))

lemma affine1_shift (a b : ℝ) (k : ℤ) : affine1 (a + k) (b + k) = affine1 a b := by
  apply (TopCat.toSSetObjEquiv (TopCat.of T1) (.op ⦋1⦌)).injective
  change ofSimplex (affine1 (a + k) (b + k)) = ofSimplex (affine1 a b)
  rw [affine1, affine1, ofSimplex_toSimplex, ofSimplex_toSimplex]
  ext t
  change piCircle (t.1 0 * (a + k) + t.1 1 * (b + k)) = piCircle (t.1 0 * a + t.1 1 * b)
  have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
  have heq : t.1 0 * (a + k) + t.1 1 * (b + k) = (t.1 0 * a + t.1 1 * b) + k := by
    calc t.1 0 * (a + k) + t.1 1 * (b + k)
        = (t.1 0 * a + t.1 1 * b) + (t.1 0 + t.1 1) * k := by ring
      _ = (t.1 0 * a + t.1 1 * b) + k := by rw [hsum, one_mul]
  rw [heq, piCircle_add_int]

/-! Chain complex isomorphism H₁(AddCircle 1; ℚ) ≅ ℚ -/

noncomputable abbrev RQ : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

noncomputable abbrev C1 : ChainComplex (ModuleCat.{0} ℚ) ℕ := S1SSet.chainComplex RQ

lemma d2_ι (τ : S1SSet _⦋2⦌) :
    S1SSet.ιChainComplex (R := RQ) τ ≫ C1.d 2 1 =
      S1SSet.ιChainComplex (S1SSet.δ 0 τ) -
      S1SSet.ιChainComplex (S1SSet.δ 1 τ) +
      S1SSet.ιChainComplex (S1SSet.δ 2 τ) := by
  rw [SSet.ιChainComplex_d]
  simp [Fin.sum_univ_three, sub_eq_add_neg, add_assoc]

lemma d1_ι (σ : S1SSet _⦋1⦌) :
    S1SSet.ιChainComplex (R := RQ) σ ≫ C1.d 1 0 =
      S1SSet.ιChainComplex (S1SSet.δ 0 σ) -
      S1SSet.ιChainComplex (S1SSet.δ 1 σ) := by
  rw [SSet.ιChainComplex_d]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

noncomputable def wMap : C1.X 1 ⟶ RQ :=
  Sigma.desc fun σ : S1SSet _⦋1⦌ => (windingInt (ofSimplex σ) : ℚ) • 𝟙 RQ

lemma ι_wMap (σ : S1SSet _⦋1⦌) :
    S1SSet.ιChainComplex (R := RQ) σ ≫ wMap = (windingInt (ofSimplex σ) : ℚ) • 𝟙 RQ :=
  Sigma.ι_desc (fun τ : S1SSet _⦋1⦌ => (windingInt (ofSimplex τ) : ℚ) • 𝟙 RQ) σ

lemma winding_face (τ : S1SSet _⦋2⦌) (i : Fin 3) (j0 j1 : Fin 3)
    (h0 : i.succAbove 0 = j0) (h1 : i.succAbove 1 = j1) :
    (windingInt (ofSimplex (S1SSet.δ i τ)) : ℝ) =
      (liftSimplex (ofSimplex τ) (stdVert j1) - sec (ofSimplex τ (stdVert j1))) -
      (liftSimplex (ofSimplex τ) (stdVert j0) - sec (ofSimplex τ (stdVert j0))) := by
  subst h0 h1
  have hg := piCircle_comp_liftSimplex (ofSimplex τ)
  let g_i : C(stdSimplex ℝ (Fin 2), ℝ) :=
    (liftSimplex (ofSimplex τ)).comp ⟨stdSimplex.map (SimplexCategory.δ i),
      stdSimplex.continuous_map _⟩
  have hg_i : piCircle ∘ g_i = ofSimplex (S1SSet.δ i τ) := by
    ext t
    exact congr_fun hg (stdSimplex.map (SimplexCategory.δ i) t)
  have hw := windingInt_of_lift (ofSimplex (S1SSet.δ i τ)) g_i hg_i
  have e : ∀ j : Fin 2, g_i (stdVert j) =
      liftSimplex (ofSimplex τ) (stdVert (i.succAbove j)) := by
    intro j
    change liftSimplex (ofSimplex τ) (stdSimplex.map (SimplexCategory.δ i) (stdVert j)) = _
    rw [stdSimplex_map_delta_vert]
  have f : ∀ j : Fin 2, ofSimplex (S1SSet.δ i τ) (stdVert j) =
      ofSimplex τ (stdVert (i.succAbove j)) := by
    intro j
    rw [ofSimplex_delta, stdSimplex_map_delta_vert]
  rw [hw, e, e, f, f]

lemma d2_wMap : C1.d 2 1 ≫ wMap = 0 := by
  apply SSet.chainComplex_hom_ext
  intro τ
  rw [comp_zero, ← Category.assoc, d2_ι, Preadditive.add_comp, Preadditive.sub_comp,
    ι_wMap, ι_wMap, ι_wMap]
  have h0 := winding_face τ 0 1 2 (by decide) (by decide)
  have h1 := winding_face τ 1 0 2 (by decide) (by decide)
  have h2 := winding_face τ 2 0 1 (by decide) (by decide)
  have hsum_real :
      (windingInt (ofSimplex (S1SSet.δ 0 τ)) : ℝ) -
      (windingInt (ofSimplex (S1SSet.δ 1 τ)) : ℝ) +
      (windingInt (ofSimplex (S1SSet.δ 2 τ)) : ℝ) = 0 := by
    rw [h0, h1, h2]
    ring
  have hsum_q :
      (windingInt (ofSimplex (S1SSet.δ 0 τ)) : ℚ) -
      (windingInt (ofSimplex (S1SSet.δ 1 τ)) : ℚ) +
      (windingInt (ofSimplex (S1SSet.δ 2 τ)) : ℚ) = 0 := by
    exact_mod_cast hsum_real
  rw [← sub_smul, ← add_smul, hsum_q, zero_smul]

noncomputable def γSimplex : S1SSet _⦋1⦌ := affine1 0 1

noncomputable def γMap : RQ ⟶ C1.X 1 := S1SSet.ιChainComplex γSimplex

lemma γMap_d1 : γMap ≫ C1.d 1 0 = 0 := by
  dsimp [γMap]
  rw [d1_ι]
  have heq : S1SSet.δ 0 γSimplex = S1SSet.δ 1 γSimplex := by
    apply (TopCat.toSSetObjEquiv (TopCat.of T1) (.op ⦋0⦌)).injective
    ext t
    change ofSimplex (S1SSet.δ 0 γSimplex) t = ofSimplex (S1SSet.δ 1 γSimplex) t
    rw [ofSimplex_delta, ofSimplex_delta, stdSimplex_map_delta1_0, stdSimplex_map_delta1_1,
      γSimplex, affine1, ofSimplex_toSimplex]
    change piCircle (0 * 0 + 1 * 1) = piCircle (1 * 0 + 0 * 1)
    simpa using piCircle_add_int 0 1
  rw [heq, sub_self]

lemma γMap_wMap : γMap ≫ wMap = 𝟙 RQ := by
  dsimp [γMap]
  rw [ι_wMap]
  have hw : windingInt (ofSimplex γSimplex) = 1 := by
    have hreal : (windingInt (ofSimplex γSimplex) : ℝ) = 1 := by
      have hg : piCircle ∘ affine1Real 0 1 = ofSimplex γSimplex := by
        ext t
        rw [γSimplex, affine1, ofSimplex_toSimplex]
        rfl
      rw [windingInt_of_lift _ (affine1Real 0 1) hg]
      have hv0 : ofSimplex γSimplex (stdVert 0) = 0 := by
        rw [γSimplex, affine1, ofSimplex_toSimplex]
        change piCircle (1 * 0 + 0 * 1) = 0
        simp [piCircle]
      have hv1 : ofSimplex γSimplex (stdVert 1) = 0 := by
        rw [γSimplex, affine1, ofSimplex_toSimplex]
        change piCircle (0 * 0 + 1 * 1) = 0
        simpa [piCircle] using piCircle_add_int 0 1
      rw [hv0, hv1, sec_zero]
      simp [affine1Real, stdVert]
    exact_mod_cast hreal
  rw [hw]
  simp

noncomputable def αSimplex (x : S1SSet _⦋0⦌) : S1SSet _⦋1⦌ :=
  affine1 0 (sec (ofSimplex x (stdVert 0)))

noncomputable def αMap : C1.X 0 ⟶ C1.X 1 :=
  Sigma.desc fun x : S1SSet _⦋0⦌ => S1SSet.ιChainComplex (αSimplex x)

/-! The real line: its singular chain complex is exact in degree one, and maps to the circle. -/

noncomputable def RSSet : SSet.{0} := TopCat.toSSet.obj (TopCat.of ℝ)

noncomputable def toSimplexR {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), ℝ)) : RSSet _⦋n⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of ℝ) (.op ⦋n⦌)).symm f

noncomputable def ofSimplexR {n : ℕ} (s : RSSet _⦋n⦌) : C(stdSimplex ℝ (Fin (n + 1)), ℝ) :=
  (TopCat.toSSetObjEquiv (TopCat.of ℝ) (.op ⦋n⦌)) s

lemma ofSimplexR_toSimplexR {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), ℝ)) :
    ofSimplexR (toSimplexR f) = f :=
  Equiv.apply_symm_apply _ _

lemma ofSimplexR_delta {n : ℕ} (i : Fin (n + 2)) (s : RSSet _⦋n + 1⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    ofSimplexR (RSSet.δ i s) t = ofSimplexR s (stdSimplex.map (SimplexCategory.δ i) t) :=
  rfl

noncomputable abbrev CR : ChainComplex (ModuleCat.{0} ℚ) ℕ := RSSet.chainComplex RQ

noncomputable def ptR (x : ℝ) : RSSet _⦋0⦌ := toSimplexR (ContinuousMap.const _ x)

lemma delta0_toSimplexR (g : C(stdSimplex ℝ (Fin 2), ℝ)) :
    RSSet.δ 0 (toSimplexR g) = ptR (g (stdVert 1)) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of ℝ) (.op ⦋0⦌)).injective
  ext t
  change ofSimplexR (RSSet.δ 0 (toSimplexR g)) t = ofSimplexR (ptR (g (stdVert 1))) t
  rw [ofSimplexR_delta, stdSimplex_map_delta1_0, ofSimplexR_toSimplexR, ptR, ofSimplexR_toSimplexR]
  rfl

lemma delta1_toSimplexR (g : C(stdSimplex ℝ (Fin 2), ℝ)) :
    RSSet.δ 1 (toSimplexR g) = ptR (g (stdVert 0)) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of ℝ) (.op ⦋0⦌)).injective
  ext t
  change ofSimplexR (RSSet.δ 1 (toSimplexR g)) t = ofSimplexR (ptR (g (stdVert 0))) t
  rw [ofSimplexR_delta, stdSimplex_map_delta1_1, ofSimplexR_toSimplexR, ptR, ofSimplexR_toSimplexR]
  rfl

lemma d1_ιR (g : C(stdSimplex ℝ (Fin 2), ℝ)) :
    RSSet.ιChainComplex (R := RQ) (toSimplexR g) ≫ CR.d 1 0 =
      RSSet.ιChainComplex (ptR (g (stdVert 1))) - RSSet.ιChainComplex (ptR (g (stdVert 0))) := by
  have h : RSSet.ιChainComplex (R := RQ) (toSimplexR g) ≫ CR.d 1 0 =
      RSSet.ιChainComplex (RSSet.δ 0 (toSimplexR g)) -
      RSSet.ιChainComplex (RSSet.δ 1 (toSimplexR g)) := by
    rw [SSet.ιChainComplex_d]
    simp [Fin.sum_univ_two, sub_eq_add_neg]
  rw [h, delta0_toSimplexR, delta1_toSimplexR]

noncomputable def pS : RSSet ⟶ S1SSet := TopCat.toSSet.map (TopCat.ofHom piCont)

noncomputable def PMap : CR ⟶ C1 := SSet.chainComplexMap pS RQ

lemma pS_app {n : ℕ} (g : C(stdSimplex ℝ (Fin (n + 1)), ℝ)) :
    pS.app (.op ⦋n⦌) (toSimplexR g) = toSimplex (piCont.comp g) := rfl

lemma ι_PMap {n : ℕ} (g : C(stdSimplex ℝ (Fin (n + 1)), ℝ)) :
    RSSet.ιChainComplex (R := RQ) (toSimplexR g) ≫ PMap.f n =
      S1SSet.ιChainComplex (toSimplex (piCont.comp g)) := by
  unfold PMap
  rw [SSet.ι_chainComplexMap_f, pS_app]

lemma isZero_rationalHomology_real : IsZero ((rationalHomology 1).obj (TopCat.of ℝ)) := by
  let c1 : TopCat.of ℝ ⟶ TopCat.of PUnit := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  let c2 : TopCat.of PUnit ⟶ TopCat.of ℝ := TopCat.ofHom ⟨fun _ => (0 : ℝ), continuous_const⟩
  let H : TopCat.Homotopy (c1 ≫ c2) (𝟙 (TopCat.of ℝ)) :=
    { toFun := fun q => ((q.1 : ℝ) * (q.2 : ℝ) : ℝ)
      continuous_toFun := by
        have h1 : Continuous (fun q : unitInterval × ℝ => (q.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        exact h1.mul continuous_snd
      map_zero_left := fun x => by simp [c1, c2]
      map_one_left := fun x => by simp }
  have hhom : (rationalHomology 1).map (c1 ≫ c2) = (rationalHomology 1).map (𝟙 (TopCat.of ℝ)) :=
    H.congr_homologyMap_singularChainComplexFunctor RQ 1
  have hzero : IsZero ((rationalHomology 1).obj (TopCat.of PUnit)) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℚ) 1 RQ (TopCat.of PUnit) one_ne_zero
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 ((rationalHomology 1).obj (TopCat.of ℝ))
      = (rationalHomology 1).map (𝟙 (TopCat.of ℝ)) := (CategoryTheory.Functor.map_id _ _).symm
    _ = (rationalHomology 1).map (c1 ≫ c2) := hhom.symm
    _ = (rationalHomology 1).map c1 ≫ (rationalHomology 1).map c2 :=
        CategoryTheory.Functor.map_comp _ _ _
    _ = 0 := by rw [hzero.eq_of_tgt ((rationalHomology 1).map c1) 0, zero_comp]

lemma exists_bdry_R (z : RQ ⟶ CR.X 1) (hz : z ≫ CR.d 1 0 = 0) :
    ∃ h : RQ ⟶ CR.X 2, h ≫ CR.d 2 1 = z := by
  have h0 : IsZero (CR.homology 1) := isZero_rationalHomology_real
  have hex : CR.ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact h0
  have hprev : (ComplexShape.down ℕ).prev 1 = 2 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)
  have hnext : (ComplexShape.down ℕ).next 1 = 0 :=
    (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
  rw [CR.exactAt_iff' 2 1 0 hprev hnext, ShortComplex.moduleCat_exact_iff] at hex
  have hz1 : (CR.d 1 0).hom (z.hom 1) = 0 := by
    have := congr_arg (fun f : RQ ⟶ CR.X 0 => f.hom (1 : ℚ)) hz
    simpa using this
  obtain ⟨y, hy⟩ := hex (z.hom 1) hz1
  refine ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ y), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change (CR.d 2 1).hom ((1 : ℚ) • y) = z.hom 1
  rw [one_smul]
  exact hy

lemma exists_bdry_push (z : RQ ⟶ CR.X 1) (hz : z ≫ CR.d 1 0 = 0) :
    ∃ s : RQ ⟶ C1.X 2, s ≫ C1.d 2 1 = z ≫ PMap.f 1 := by
  obtain ⟨h, hh⟩ := exists_bdry_R z hz
  refine ⟨h ≫ PMap.f 2, ?_⟩
  rw [Category.assoc, PMap.comm 2 1, ← Category.assoc, hh]

noncomputable def affR (a b : ℝ) : RSSet _⦋1⦌ := toSimplexR (affine1Real a b)

lemma affine1Real_v0 (a b : ℝ) : affine1Real a b (stdVert 0) = a := by
  simp [affine1Real, stdVert]

lemma affine1Real_v1 (a b : ℝ) : affine1Real a b (stdVert 1) = b := by
  simp [affine1Real, stdVert]

lemma d1_affR (a b : ℝ) :
    RSSet.ιChainComplex (R := RQ) (affR a b) ≫ CR.d 1 0 =
      RSSet.ιChainComplex (ptR b) - RSSet.ιChainComplex (ptR a) := by
  rw [affR, d1_ιR, affine1Real_v0, affine1Real_v1]

lemma ι_PMap_affR (a b : ℝ) :
    RSSet.ιChainComplex (R := RQ) (affR a b) ≫ PMap.f 1 =
      S1SSet.ιChainComplex (affine1 a b) := by
  rw [affR, ι_PMap]
  rfl

lemma exists_tri (a b c : ℝ) : ∃ s : RQ ⟶ C1.X 2, s ≫ C1.d 2 1 =
    S1SSet.ιChainComplex (affine1 a b) + S1SSet.ιChainComplex (affine1 b c) -
      S1SSet.ιChainComplex (affine1 a c) := by
  obtain ⟨s, hs⟩ := exists_bdry_push
    (RSSet.ιChainComplex (affR a b) + RSSet.ιChainComplex (affR b c) -
      RSSet.ιChainComplex (affR a c))
    (by
      simp only [Preadditive.sub_comp, Preadditive.add_comp, d1_affR]
      abel)
  refine ⟨s, ?_⟩
  rw [hs]
  simp only [Preadditive.sub_comp, Preadditive.add_comp, ι_PMap_affR]

def QStep (k : ℤ) : Prop :=
  ∃ s : RQ ⟶ C1.X 2, s ≫ C1.d 2 1 =
    S1SSet.ιChainComplex (affine1 0 (k : ℝ)) - (k : ℚ) • S1SSet.ιChainComplex γSimplex

lemma qstep_zero : QStep 0 := by
  obtain ⟨s, hs⟩ := exists_bdry_push (RSSet.ιChainComplex (affR 0 0))
    (by rw [d1_affR, sub_self])
  refine ⟨s, ?_⟩
  rw [hs, ι_PMap_affR]
  simp

lemma qstep_up (k : ℤ) (h : QStep k) : QStep (k + 1) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := exists_tri 0 (k : ℝ) ((k : ℝ) + 1)
  have hshift : affine1 (k : ℝ) ((k : ℝ) + 1) = γSimplex := by
    have := affine1_shift 0 1 k
    rw [zero_add, add_comm] at this
    exact this
  have e1 : ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have e2 : ((k + 1 : ℤ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
  refine ⟨s - t, ?_⟩
  rw [Preadditive.sub_comp, hs, ht, hshift, e1, e2, add_smul, one_smul]
  abel

lemma qstep_down (k : ℤ) (h : QStep k) : QStep (k - 1) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := exists_tri 0 ((k : ℝ) - 1) (k : ℝ)
  have hshift : affine1 ((k : ℝ) - 1) (k : ℝ) = γSimplex := by
    have := affine1_shift 0 1 (k - 1)
    have e : (1 : ℝ) + ((k - 1 : ℤ) : ℝ) = (k : ℝ) := by push_cast; ring
    have e' : (0 : ℝ) + ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
    rw [e, e'] at this
    exact this
  have e1 : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
  have e2 : ((k - 1 : ℤ) : ℚ) = (k : ℚ) - 1 := by push_cast; ring
  refine ⟨s + t, ?_⟩
  rw [Preadditive.add_comp, hs, ht, hshift, e1, e2, sub_smul, one_smul]
  abel

lemma exists_step (k : ℤ) : QStep k := by
  induction k using Int.induction_on with
  | zero => exact qstep_zero
  | succ i ih => exact qstep_up _ ih
  | pred i ih => exact qstep_down _ ih

lemma exists_hChain (σ : S1SSet _⦋1⦌) : ∃ h : RQ ⟶ C1.X 2, h ≫ C1.d 2 1 =
      S1SSet.ιChainComplex σ -
      (windingInt (ofSimplex σ) : ℚ) • S1SSet.ιChainComplex γSimplex -
      (S1SSet.ιChainComplex (αSimplex (S1SSet.δ 0 σ)) -
       S1SSet.ιChainComplex (αSimplex (S1SSet.δ 1 σ))) := by
  have hl0 : liftSimplex (ofSimplex σ) (stdVert 0) = sec (ofSimplex σ (stdVert 0)) :=
    liftSimplex_v0 (ofSimplex σ)
  have hl1 : liftSimplex (ofSimplex σ) (stdVert 1) =
      sec (ofSimplex σ (stdVert 1)) + (windingInt (ofSimplex σ) : ℝ) := by
    have := windingInt_spec (ofSimplex σ)
    linarith
  have hα0 : αSimplex (S1SSet.δ 0 σ) = affine1 0 (sec (ofSimplex σ (stdVert 1))) := by
    change affine1 0 (sec (ofSimplex (S1SSet.δ 0 σ) (stdVert 0))) = _
    rw [ofSimplex_delta, stdSimplex_map_delta1_0]
  have hα1 : αSimplex (S1SSet.δ 1 σ) = affine1 0 (sec (ofSimplex σ (stdVert 0))) := by
    change affine1 0 (sec (ofSimplex (S1SSet.δ 1 σ) (stdVert 0))) = _
    rw [ofSimplex_delta, stdSimplex_map_delta1_1]
  have hshift : affine1 (windingInt (ofSimplex σ) : ℝ)
      (sec (ofSimplex σ (stdVert 1)) + (windingInt (ofSimplex σ) : ℝ)) =
      affine1 0 (sec (ofSimplex σ (stdVert 1))) := by
    have := affine1_shift 0 (sec (ofSimplex σ (stdVert 1))) (windingInt (ofSimplex σ))
    rw [zero_add] at this
    exact this
  have hσ : toSimplex (piCont.comp (liftSimplex (ofSimplex σ))) = σ := by
    have h : piCont.comp (liftSimplex (ofSimplex σ)) = ofSimplex σ := by
      ext t
      exact congr_fun (piCircle_comp_liftSimplex (ofSimplex σ)) t
    rw [h, toSimplex_ofSimplex]
  obtain ⟨s, hs⟩ := exists_bdry_push
    (RSSet.ιChainComplex (toSimplexR (liftSimplex (ofSimplex σ)))
      - RSSet.ιChainComplex (affR (windingInt (ofSimplex σ) : ℝ)
          (sec (ofSimplex σ (stdVert 1)) + (windingInt (ofSimplex σ) : ℝ)))
      + RSSet.ιChainComplex (affR 0 (sec (ofSimplex σ (stdVert 0))))
      - RSSet.ιChainComplex (affR 0 (windingInt (ofSimplex σ) : ℝ)))
    (by
      simp only [Preadditive.sub_comp, Preadditive.add_comp, d1_affR, d1_ιR, hl0, hl1]
      abel)
  obtain ⟨t, ht⟩ := exists_step (windingInt (ofSimplex σ))
  refine ⟨s + t, ?_⟩
  rw [Preadditive.add_comp, hs, ht]
  simp only [Preadditive.sub_comp, Preadditive.add_comp, ι_PMap_affR, ι_PMap, hσ, hshift,
    hα0, hα1]
  abel

noncomputable def hChain (σ : S1SSet _⦋1⦌) : RQ ⟶ C1.X 2 := (exists_hChain σ).choose

lemma hChain_d2 (σ : S1SSet _⦋1⦌) :
    hChain σ ≫ C1.d 2 1 =
      S1SSet.ιChainComplex σ -
      (windingInt (ofSimplex σ) : ℚ) • S1SSet.ιChainComplex γSimplex -
      (S1SSet.ιChainComplex (αSimplex (S1SSet.δ 0 σ)) -
       S1SSet.ιChainComplex (αSimplex (S1SSet.δ 1 σ))) :=
  (exists_hChain σ).choose_spec

noncomputable def HMap : C1.X 1 ⟶ C1.X 2 :=
  Sigma.desc fun σ : S1SSet _⦋1⦌ => hChain σ

lemma HMap_d2 : HMap ≫ C1.d 2 1 = 𝟙 (C1.X 1) - wMap ≫ γMap - C1.d 1 0 ≫ αMap := by
  apply SSet.chainComplex_hom_ext
  intro σ
  have hL : S1SSet.ιChainComplex (R := RQ) σ ≫ HMap ≫ C1.d 2 1 = hChain σ ≫ C1.d 2 1 := by
    rw [← Category.assoc]
    congr 1
    exact Sigma.ι_desc (fun τ : S1SSet _⦋1⦌ => hChain τ) σ
  rw [hL, hChain_d2]
  simp only [Preadditive.comp_sub, Category.comp_id]
  have hw : S1SSet.ιChainComplex (R := RQ) σ ≫ wMap ≫ γMap =
      (windingInt (ofSimplex σ) : ℚ) • S1SSet.ιChainComplex γSimplex := by
    rw [← Category.assoc, ι_wMap]
    simp [γMap]
  have hα : S1SSet.ιChainComplex (R := RQ) σ ≫ C1.d 1 0 ≫ αMap =
      S1SSet.ιChainComplex (αSimplex (S1SSet.δ 0 σ)) -
      S1SSet.ιChainComplex (αSimplex (S1SSet.δ 1 σ)) := by
    rw [← Category.assoc, d1_ι, Preadditive.sub_comp]
    congr 1
    · exact Sigma.ι_desc (fun x : S1SSet _⦋0⦌ => S1SSet.ιChainComplex (αSimplex x)) (S1SSet.δ 0 σ)
    · exact Sigma.ι_desc (fun x : S1SSet _⦋0⦌ => S1SSet.ιChainComplex (αSimplex x)) (S1SSet.δ 1 σ)
  rw [hw, hα]

noncomputable def homologyT1Iso : (rationalHomology 1).obj (TopCat.of T1) ≅ RQ := by
  change C1.homology 1 ≅ RQ
  have hprev : (ComplexShape.down ℕ).prev 1 = 2 :=
    (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl)
  have hnext : (ComplexShape.down ℕ).next 1 = 0 :=
    (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)
  let φ : C1.homology 1 ⟶ RQ :=
    C1.homologyι 1 ≫ C1.descOpcycles wMap 2 hprev d2_wMap
  let ψ : RQ ⟶ C1.homology 1 :=
    C1.liftCycles γMap 0 hnext γMap_d1 ≫ C1.homologyπ 1
  refine ⟨φ, ψ, ?_, ?_⟩
  · rw [← cancel_epi (C1.homologyπ 1), Category.comp_id]
    have hcomp : C1.homologyπ 1 ≫ φ = C1.iCycles 1 ≫ wMap := by
      dsimp [φ]
      rw [← Category.assoc, C1.homology_π_ι, Category.assoc, C1.p_descOpcycles]
    rw [← Category.assoc, hcomp, Category.assoc]
    dsimp [ψ]
    rw [← Category.assoc]
    have hdiff : C1.iCycles 1 - C1.iCycles 1 ≫ wMap ≫ γMap =
        (C1.iCycles 1 ≫ HMap) ≫ C1.d 2 1 := by
      rw [Category.assoc, HMap_d2]
      simp only [Preadditive.comp_sub, Category.comp_id]
      have h0 : C1.iCycles 1 ≫ C1.d 1 0 ≫ αMap = 0 := by
        rw [← Category.assoc, C1.iCycles_d, zero_comp]
      rw [h0, sub_zero]
    have hbdry : (C1.liftCycles (C1.iCycles 1) 0 hnext (C1.iCycles_d 1 0) -
        C1.iCycles 1 ≫ wMap ≫ C1.liftCycles γMap 0 hnext γMap_d1) ≫ C1.homologyπ 1 = 0 := by
      have heq : C1.liftCycles (C1.iCycles 1) 0 hnext (C1.iCycles_d 1 0) -
          C1.iCycles 1 ≫ wMap ≫ C1.liftCycles γMap 0 hnext γMap_d1 =
          (C1.iCycles 1 ≫ HMap) ≫ C1.toCycles 2 1 := by
        rw [← cancel_mono (C1.iCycles 1)]
        simp [Preadditive.sub_comp, Category.assoc, hdiff]
      rw [heq, Category.assoc, C1.toCycles_comp_homologyπ, comp_zero]
    have hlid : C1.liftCycles (C1.iCycles 1) 0 hnext (C1.iCycles_d 1 0) = 𝟙 (C1.cycles 1) := by
      rw [← cancel_mono (C1.iCycles 1)]
      simp
    rw [hlid, Preadditive.sub_comp, Category.id_comp] at hbdry
    exact (sub_eq_zero.mp hbdry).symm
  · dsimp [φ, ψ]
    rw [Category.assoc, ← Category.assoc (C1.homologyπ 1), C1.homology_π_ι,
      Category.assoc, C1.p_descOpcycles, ← Category.assoc, C1.liftCycles_i, γMap_wMap]

end S1Homology

/-! Homeomorphism between `AddCircle 1` and `Metric.sphere (0 : Euclidean 2) 1` -/

noncomputable def complexToEuclidean2 : ℂ ≃ₗᵢ[ℝ] Euclidean 2 where
  toFun z := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]
  map_add' z w := by
    ext i; fin_cases i <;> simp
  map_smul' r z := by
    ext i; fin_cases i <;> simp
  invFun x := ⟨x 0, x 1⟩
  left_inv z := Complex.ext (by simp) (by simp)
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, sq]

noncomputable def circleHomeoSphere : T1 ≃ₜ Metric.sphere (0 : Euclidean 2) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    { toFun := fun z => ⟨complexToEuclidean2 z.1, by
        rw [Metric.mem_sphere, dist_zero_right, complexToEuclidean2.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.2⟩
      invFun := fun x => ⟨complexToEuclidean2.symm x.1, by
        change complexToEuclidean2.symm x.1 ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, complexToEuclidean2.symm.norm_map]
        exact mem_sphere_zero_iff_norm.mp x.2⟩
      left_inv := fun z => Subtype.ext (complexToEuclidean2.symm_apply_apply z.1)
      right_inv := fun x => Subtype.ext (complexToEuclidean2.apply_symm_apply x.1)
      continuous_toFun :=
        (complexToEuclidean2.continuous.comp continuous_subtype_val).subtype_mk (fun z => by
          dsimp only [Function.comp_apply]
          rw [Metric.mem_sphere, dist_zero_right, complexToEuclidean2.norm_map]
          exact mem_sphere_zero_iff_norm.mp z.2)
      continuous_invFun :=
        (complexToEuclidean2.symm.continuous.comp continuous_subtype_val).subtype_mk (fun x => by
          change complexToEuclidean2.symm x.1 ∈ Metric.sphere (0 : ℂ) 1
          rw [mem_sphere_zero_iff_norm, complexToEuclidean2.symm.norm_map]
          exact mem_sphere_zero_iff_norm.mp x.2) }

/-! InfDist to the unit sphere in `Euclidean 2` -/

lemma infDist_sphere_zero_one (x : Euclidean 2) :
    Metric.infDist x (Metric.sphere (0 : Euclidean 2) 1) = |‖x‖ - 1| := by
  have hne : (Metric.sphere (0 : Euclidean 2) 1).Nonempty :=
    ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0], by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩
  apply le_antisymm
  · by_cases hx : x = 0
    · subst hx
      obtain ⟨y, hy⟩ := hne
      calc Metric.infDist 0 (Metric.sphere (0 : Euclidean 2) 1)
          ≤ dist 0 y := Metric.infDist_le_dist_of_mem hy
        _ = 1 := by simpa [dist_comm] using Metric.mem_sphere.mp hy
        _ = |‖(0 : Euclidean 2)‖ - 1| := by simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : Euclidean 2 := ‖x‖⁻¹ • x
      have hy : y ∈ Metric.sphere (0 : Euclidean 2) 1 := by
        simp [y, norm_smul, inv_mul_cancel₀ hnx.ne']
      calc Metric.infDist x (Metric.sphere (0 : Euclidean 2) 1)
          ≤ dist x y := Metric.infDist_le_dist_of_mem hy
        _ = ‖x - ‖x‖⁻¹ • x‖ := dist_eq_norm _ _
        _ = ‖(1 - ‖x‖⁻¹) • x‖ := by rw [sub_smul, one_smul]
        _ = |1 - ‖x‖⁻¹| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = |(1 - ‖x‖⁻¹) * ‖x‖| := by rw [abs_mul, abs_of_pos hnx]
        _ = |‖x‖ - 1| := by
          congr 1
          field_simp [hnx.ne']
  · exact (Metric.le_infDist hne).mpr fun y hy => by
      have hny : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
      rw [dist_eq_norm, ← hny]
      exact abs_norm_sub_norm_le x y

lemma offset_sphere_mem_iff {r : ℝ} (x : Euclidean 2) :
    x ∈ offset (Metric.sphere (0 : Euclidean 2) 1) r ↔ |‖x‖ - 1| ≤ r := by
  simp [offset, infDist_sphere_zero_one]

/-! Homotopy equivalence between `Metric.sphere 0 1` and `offset (Metric.sphere 0 1) r` for `0 ≤ r < 1` -/

lemma mem_offset_sphere_of_mem_sphere {r : ℝ} (hr0 : 0 ≤ r)
    (x : Metric.sphere (0 : Euclidean 2) 1) :
    x.val ∈ offset (Metric.sphere (0 : Euclidean 2) 1) r := by
  rw [offset_sphere_mem_iff]
  have : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  simp [this, hr0]

noncomputable def sphereOffsetInc {r : ℝ} (hr0 : 0 ≤ r) :
    TopCat.of (Metric.sphere (0 : Euclidean 2) 1) ⟶
      TopCat.of (offset (Metric.sphere (0 : Euclidean 2) 1) r) :=
  TopCat.ofHom ⟨fun x => ⟨x.val, mem_offset_sphere_of_mem_sphere hr0 x⟩,
    continuous_subtype_val.subtype_mk (mem_offset_sphere_of_mem_sphere hr0)⟩

theorem sphereOffsetHomotopyEquiv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsIso ((rationalHomology 1).map (sphereOffsetInc hr0)) := by
  let K := Metric.sphere (0 : Euclidean 2) 1
  let inc : TopCat.of K ⟶ TopCat.of (offset K r) := sphereOffsetInc hr0
  have hnorm_pos : ∀ x : offset K r, 0 < ‖x.val‖ := by
    intro x
    have hx := (offset_sphere_mem_iff x.val).mp x.property
    linarith [(abs_le.mp hx).1]
  let ret : TopCat.of (offset K r) ⟶ TopCat.of K :=
    TopCat.ofHom ⟨fun x => ⟨‖x.val‖⁻¹ • x.val, by
      simp [K, norm_smul, inv_mul_cancel₀ (hnorm_pos x).ne']⟩,
      Continuous.subtype_mk
        ((continuous_norm.comp continuous_subtype_val |>.inv₀ fun x => (hnorm_pos x).ne').smul
          continuous_subtype_val)
        (fun x => by simp [K, norm_smul, inv_mul_cancel₀ (hnorm_pos x).ne'])⟩
  have h1 : inc ≫ ret = 𝟙 (TopCat.of K) := by
    ext x i
    have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    change (‖x.val‖⁻¹ • x.val) i = x.val i
    simp [hx]
  let H : TopCat.Homotopy (ret ≫ inc) (𝟙 (TopCat.of (offset K r))) :=
    { toFun := fun p =>
        let t : ℝ := p.1.1
        let x := p.2
        ⟨((1 - t) * ‖x.val‖⁻¹ + t) • x.val, by
          rw [offset_sphere_mem_iff]
          have hnx : 0 < ‖x.val‖ := hnorm_pos x
          have ht0 : 0 ≤ t := p.1.2.1
          have ht1 : t ≤ 1 := p.1.2.2
          have hcoef : 0 ≤ (1 - t) * ‖x.val‖⁻¹ + t := by positivity
          have hnorm : ‖((1 - t) * ‖x.val‖⁻¹ + t) • x.val‖ = (1 - t) + t * ‖x.val‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
            field_simp [hnx.ne']
          rw [hnorm]
          have hsub : (1 - t) + t * ‖x.val‖ - 1 = t * (‖x.val‖ - 1) := by ring
          rw [hsub, abs_mul, abs_of_nonneg ht0]
          have hx := (offset_sphere_mem_iff x.val).mp x.property
          calc t * |‖x.val‖ - 1| ≤ 1 * r := mul_le_mul ht1 hx (abs_nonneg _) zero_le_one
            _ = r := one_mul r⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        have h1 : Continuous (fun p : unitInterval × offset K r => (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous (fun p : unitInterval × offset K r => p.2.val) :=
          continuous_subtype_val.comp continuous_snd
        have h3 : Continuous (fun p : unitInterval × offset K r => ‖p.2.val‖⁻¹) :=
          (continuous_norm.comp h2).inv₀ fun p => (hnorm_pos p.2).ne'
        exact (((continuous_const.sub h1).mul h3).add h1).smul h2
      map_zero_left := fun x => by
        apply Subtype.ext
        change ((1 - 0) * ‖x.val‖⁻¹ + 0) • x.val = ‖x.val‖⁻¹ • x.val
        simp
      map_one_left := fun x => by
        apply Subtype.ext
        change ((1 - 1) * ‖x.val‖⁻¹ + 1) • x.val = x.val
        simp }
  have h2 : (rationalHomology 1).map (ret ≫ inc) = (rationalHomology 1).map (𝟙 _) :=
    H.congr_homologyMap_singularChainComplexFunctor RQ 1
  refine ⟨(rationalHomology 1).map ret, ?_, ?_⟩
  · rw [← CategoryTheory.Functor.map_comp, h1, CategoryTheory.Functor.map_id]
  · rw [← CategoryTheory.Functor.map_comp, h2, CategoryTheory.Functor.map_id]

noncomputable def moduleIsoToLinearEquiv {A B : ModuleCat.{0} ℚ} (e : A ≅ B) : A ≃ₗ[ℚ] B :=
  LinearEquiv.ofLinearMap e.hom.hom e.inv.hom
    (by ext x; exact congr_arg (fun f : B ⟶ B => f.hom x) e.inv_hom_id)
    (by ext x; exact congr_arg (fun f : A ⟶ A => f.hom x) e.hom_inv_id)

lemma part4_first :
    persistentRank 1 (Metric.sphere (0 : Euclidean 2) 1) (1 / 4) (1 / 2) = 1 := by
  let K := Metric.sphere (0 : Euclidean 2) 1
  have hle : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [persistentRank, dif_pos hle]
  let inc : TopCat.of (offset K (1 / 4)) ⟶ TopCat.of (offset K (1 / 2)) :=
    TopCat.ofHom ⟨fun x => ⟨x.val, le_trans x.property hle⟩,
      continuous_subtype_val.subtype_mk _⟩
  let inc1 : TopCat.of K ⟶ TopCat.of (offset K (1 / 4)) := sphereOffsetInc (by norm_num)
  let inc2 : TopCat.of K ⟶ TopCat.of (offset K (1 / 2)) := sphereOffsetInc (by norm_num)
  have hcomp : inc1 ≫ inc = inc2 := rfl
  have : IsIso ((rationalHomology 1).map inc1) :=
    sphereOffsetHomotopyEquiv (by norm_num) (by norm_num)
  have : IsIso ((rationalHomology 1).map inc2) :=
    sphereOffsetHomotopyEquiv (by norm_num) (by norm_num)
  have hiso_inc : IsIso ((rationalHomology 1).map inc) := by
    have heq : (rationalHomology 1).map inc =
        inv ((rationalHomology 1).map inc1) ≫ (rationalHomology 1).map inc2 := by
      rw [← hcomp, CategoryTheory.Functor.map_comp, IsIso.inv_hom_id_assoc]
    rw [heq]
    infer_instance
  let isoK : (rationalHomology 1).obj (TopCat.of K) ≅ RQ :=
    ((rationalHomology 1).mapIso (TopCat.isoOfHomeo circleHomeoSphere)).symm ≪≫ homologyT1Iso
  let iso2 : (rationalHomology 1).obj (TopCat.of (offset K (1 / 2))) ≅ RQ :=
    (asIso ((rationalHomology 1).map inc2)).symm ≪≫ isoK
  have hrange : LinearMap.range ((rationalHomology 1).map inc).hom = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact (moduleIsoToLinearEquiv (asIso ((rationalHomology 1).map inc))).surjective
  rw [hrange, rank_top]
  rw [(moduleIsoToLinearEquiv iso2).rank_eq]
  exact Module.rank_self ℚ

/-! Contractible closed ball has zero `rationalHomology 1` -/

lemma isZero_rationalHomology_closedBall (p : Euclidean 2) {r : ℝ} (hr : 0 ≤ r) :
    IsZero ((rationalHomology 1).obj (TopCat.of (Metric.closedBall p r))) := by
  let B := Metric.closedBall p r
  have hpB : p ∈ B := Metric.mem_closedBall_self hr
  let c1 : TopCat.of B ⟶ TopCat.of PUnit := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  let c2 : TopCat.of PUnit ⟶ TopCat.of B := TopCat.ofHom ⟨fun _ => ⟨p, hpB⟩, continuous_const⟩
  let H : TopCat.Homotopy (c1 ≫ c2) (𝟙 (TopCat.of B)) :=
    { toFun := fun q =>
        ⟨(1 - (q.1 : ℝ)) • p + (q.1 : ℝ) • q.2.val,
          (convex_closedBall p r) hpB q.2.property (sub_nonneg.mpr q.1.2.2) q.1.2.1 (by ring)⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        have h1 : Continuous (fun q : unitInterval × B => (q.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous (fun q : unitInterval × B => q.2.val) :=
          continuous_subtype_val.comp continuous_snd
        exact ((continuous_const.sub h1).smul continuous_const).add (h1.smul h2)
      map_zero_left := fun x => by apply Subtype.ext; simp [c1, c2]
      map_one_left := fun x => by apply Subtype.ext; simp }
  have hhom : (rationalHomology 1).map (c1 ≫ c2) = (rationalHomology 1).map (𝟙 (TopCat.of B)) :=
    H.congr_homologyMap_singularChainComplexFunctor RQ 1
  have hzero : IsZero ((rationalHomology 1).obj (TopCat.of PUnit)) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℚ) 1 RQ (TopCat.of PUnit) one_ne_zero
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 ((rationalHomology 1).obj (TopCat.of B))
      = (rationalHomology 1).map (𝟙 (TopCat.of B)) := (CategoryTheory.Functor.map_id _ _).symm
    _ = (rationalHomology 1).map (c1 ≫ c2) := hhom.symm
    _ = (rationalHomology 1).map c1 ≫ (rationalHomology 1).map c2 :=
        CategoryTheory.Functor.map_comp _ _ _
    _ = 0 := by rw [hzero.eq_of_tgt ((rationalHomology 1).map c1) 0, zero_comp]

lemma persistentRank_zero_of_subset_closedBall {S : Set (Euclidean 2)} (hSne : S.Nonempty)
    {p : Euclidean 2} (hS : S ⊆ Metric.closedBall p (1 / 8)) :
    persistentRank 1 S (1 / 4) (1 / 2) = 0 := by
  have hle : (1 / 4 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [persistentRank, dif_pos hle]
  let inc : TopCat.of (offset S (1 / 4)) ⟶ TopCat.of (offset S (1 / 2)) :=
    TopCat.ofHom ⟨fun x => ⟨x.val, le_trans x.property hle⟩,
      continuous_subtype_val.subtype_mk _⟩
  let B := Metric.closedBall p (3 / 8)
  have h1 : offset S (1 / 4) ⊆ B := by
    intro x hx
    have hfin : Metric.infDist x S ≤ 1 / 4 := hx
    have hlt : Metric.infDist x S < 1 / 4 + 1 / 16 := by linarith
    obtain ⟨y, hyS, hxy⟩ := (Metric.infDist_lt_iff hSne).mp hlt
    have hyp : dist y p ≤ 1 / 8 := Metric.mem_closedBall.mp (hS hyS)
    -- Wait: let's prove dist x p ≤ 3/8 directly via infDist_le_dist_of_mem!
    have hle' : dist x p ≤ Metric.infDist x S + 1 / 8 := by
      have : ∀ y ∈ S, dist x p - 1 / 8 ≤ dist x y := fun y hy => by
        have := Metric.mem_closedBall.mp (hS hy)
        linarith [dist_triangle x y p]
      linarith [(Metric.le_infDist hSne).mpr this]
    exact Metric.mem_closedBall.mpr (by linarith)
  have h2 : B ⊆ offset S (1 / 2) := by
    intro x hx
    obtain ⟨y, hyS⟩ := hSne
    have hxp : dist x p ≤ 3 / 8 := Metric.mem_closedBall.mp hx
    have hyp : dist y p ≤ 1 / 8 := Metric.mem_closedBall.mp (hS hyS)
    calc Metric.infDist x S ≤ dist x y := Metric.infDist_le_dist_of_mem hyS
      _ ≤ dist x p + dist p y := dist_triangle _ _ _
      _ = dist x p + dist y p := by rw [dist_comm p y]
      _ ≤ 3 / 8 + 1 / 8 := add_le_add hxp hyp
      _ = 1 / 2 := by norm_num
  let f1 : TopCat.of (offset S (1 / 4)) ⟶ TopCat.of B :=
    TopCat.ofHom ⟨fun x => ⟨x.val, h1 x.property⟩,
      continuous_subtype_val.subtype_mk fun x => h1 x.property⟩
  let f2 : TopCat.of B ⟶ TopCat.of (offset S (1 / 2)) :=
    TopCat.ofHom ⟨fun x => ⟨x.val, h2 x.property⟩,
      continuous_subtype_val.subtype_mk fun x => h2 x.property⟩
  have hcomp : f1 ≫ f2 = inc := rfl
  have hzero : IsZero ((rationalHomology 1).obj (TopCat.of B)) :=
    isZero_rationalHomology_closedBall p (by norm_num)
  have hmap0 : (rationalHomology 1).map inc = 0 := by
    rw [← hcomp, CategoryTheory.Functor.map_comp, hzero.eq_of_tgt ((rationalHomology 1).map f1) 0,
      zero_comp]
  rw [hmap0]
  simp

/-! Adversarial probability measure on `Metric.sphere (0 : Euclidean 2) 1` -/

noncomputable def circleParam (t : ℝ) : Euclidean 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t]

lemma continuous_circleParam : Continuous circleParam := by
  have h : Continuous (fun t : ℝ => (![Real.cos t, Real.sin t] : Fin 2 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp h

lemma circleParam_mem_sphere (t : ℝ) : circleParam t ∈ Metric.sphere (0 : Euclidean 2) 1 := by
  simp [circleParam, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma circleParam_dist_zero_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 16) :
    dist (circleParam t) (circleParam 0) ≤ 1 / 8 := by
  have hcos : |Real.cos t - 1| ≤ t := by
    calc |Real.cos t - 1| = |Real.cos t - Real.cos 0| := by simp
      _ ≤ |t - 0| := Real.abs_cos_sub_cos_le t 0
      _ = t := by simp [abs_of_nonneg ht0]
  have hsin : |Real.sin t| ≤ t := by
    calc |Real.sin t| = |Real.sin t - Real.sin 0| := by simp
      _ ≤ |t - 0| := Real.abs_sin_sub_sin_le t 0
      _ = t := by simp [abs_of_nonneg ht0]
  have hsq : (Real.cos t - 1) ^ 2 + (Real.sin t) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have h1 : (Real.cos t - 1) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs (Real.cos t - 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
    have h2 : (Real.sin t) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs (Real.sin t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have heq : ∑ i : Fin 2, ‖(circleParam t - circleParam 0) i‖ ^ 2 =
      (Real.cos t - 1) ^ 2 + (Real.sin t) ^ 2 := by
    simp [circleParam, Fin.sum_univ_two, Real.cos_zero, Real.sin_zero]
  rw [heq]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩

lemma circleParam_injOn : Set.InjOn circleParam (Set.Ico 0 (2 * Real.pi)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hcos : Real.cos t₁ = Real.cos t₂ := by
    have := congr_arg (fun v : Euclidean 2 => v 0) heq
    simpa [circleParam] using this
  have hsin : Real.sin t₁ = Real.sin t₂ := by
    have := congr_arg (fun v : Euclidean 2 => v 1) heq
    simpa [circleParam] using this
  have hexp : Complex.exp (t₁ * Complex.I) = Complex.exp (t₂ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hk' : t₁ = t₂ + k * (2 * Real.pi) := by
    have h1 := congr_arg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, Complex.add_im, Complex.intCast_im,
      Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at h1
    linarith
  have hk0 : k = 0 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [ht₁.1, ht₂.2, Real.pi_pos]
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
      nlinarith [ht₁.2, ht₂.1, Real.pi_pos]
  rw [hk0] at hk'
  simpa using hk'

lemma circleParam_surj_sphere (x : Euclidean 2) (hx : x ∈ Metric.sphere (0 : Euclidean 2) 1) :
    ∃ t ∈ Set.Ico 0 (2 * Real.pi), circleParam t = x := by
  let z : ℂ := ⟨x 0, x 1⟩
  have hz : ‖z‖ = 1 := by
    have hnx : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    have hnorm : ‖z‖ = ‖x‖ := (complexToEuclidean2.norm_map z).symm.trans (by
      congr 1; ext i; fin_cases i <;> simp [z, complexToEuclidean2])
    rw [hnorm, hnx]
  let θ := Complex.arg z
  have hθ1 : -Real.pi < θ := Complex.neg_pi_lt_arg z
  have hθ2 : θ ≤ Real.pi := Complex.arg_le_pi z
  have hre : Real.cos θ = x 0 := by
    have := Complex.cos_arg (show z ≠ 0 by intro h; simp [h] at hz)
    rw [hz, div_one] at this
    exact this
  have him : Real.sin θ = x 1 := by
    have := Complex.sin_arg z
    rw [hz, div_one] at this
    exact this
  by_cases h0 : 0 ≤ θ
  · refine ⟨θ, ⟨h0, by linarith [Real.pi_pos]⟩, ?_⟩
    ext i; fin_cases i <;> simp [circleParam, hre, him]
  · refine ⟨θ + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
    ext i; fin_cases i <;> simp [circleParam, Real.cos_add_two_pi, Real.sin_add_two_pi, hre, him]

lemma volume_preimage_singleton_zero (a b : ℝ) (hab : b - a ≤ 2 * Real.pi) (y : Euclidean 2) :
    volume (circleParam ⁻¹' {y} ∩ Set.Icc a b) = 0 := by
  have hsub : circleParam ⁻¹' {y} ∩ Set.Icc a b ⊆
      (circleParam ⁻¹' {y} ∩ Set.Ico a b) ∪ {b} := by
    intro t ⟨ht1, ht2⟩
    rcases eq_or_lt_of_le ht2.2 with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨ht1, ht2.1, hlt⟩
  have hsub1 : (circleParam ⁻¹' {y} ∩ Set.Ico a b).Subsingleton := by
    intro t₁ ht₁ t₂ ht₂
    have h1 : circleParam t₁ = circleParam t₂ := by
      rw [Set.mem_preimage.mp ht₁.1, Set.mem_preimage.mp ht₂.1]
    have hcos : Real.cos t₁ = Real.cos t₂ := by
      have := congr_arg (fun v : Euclidean 2 => v 0) h1
      simpa [circleParam] using this
    have hsin : Real.sin t₁ = Real.sin t₂ := by
      have := congr_arg (fun v : Euclidean 2 => v 1) h1
      simpa [circleParam] using this
    have hexp : Complex.exp (t₁ * Complex.I) = Complex.exp (t₂ * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hk' : t₁ = t₂ + k * (2 * Real.pi) := by
      have him := congr_arg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, Complex.add_im, Complex.intCast_im,
        Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat] at him
      linarith
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [ht₁.2.1, ht₂.2.2, Real.pi_pos]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith [ht₁.2.2, ht₂.2.1, Real.pi_pos]
    rw [hk0] at hk'
    simpa using hk'
  have hfin : (circleParam ⁻¹' {y} ∩ Set.Icc a b).Finite :=
    (hsub1.finite.union (Set.finite_singleton b)).subset hsub
  exact hfin.measure_zero volume

lemma part4_second :
    ∀ (n : ℕ) (α : ℝ), 0 < n → 0 < α → α < 1 →
      ∃ μ : Measure (Euclidean 2), IsProbabilityMeasure μ ∧
        μ.support = Metric.sphere (0 : Euclidean 2) 1 ∧
        (∀ y : Euclidean 2, μ {y} = 0) ∧
        1 - α < (sampleLaw μ n).real
          {x | persistentRank 1 (Set.range x) (1 / 4) (1 / 2) = 0} := by
  intro n α hn hα0 hα1
  have hcont : ContinuousAt (fun t : ℝ => (1 - t) ^ n) 0 :=
    ((continuous_const.sub continuous_id).pow n).continuousAt
  have hlt : 1 - α < (1 - (0 : ℝ)) ^ n := by simp [hα0]
  have hev := hcont.eventually (Ioi_mem_nhds hlt)
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_pow : 1 - α < (1 - δ) ^ n := by
    apply hr
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0)
  let θ : ℝ := 1 / 16
  have hθ0 : 0 < θ := by norm_num
  have h2pi : 0 < 2 * Real.pi := by positivity
  let μ₁ : Measure (Euclidean 2) :=
    (ENNReal.ofReal (1 / θ) • volume.restrict (Set.Icc 0 θ)).map circleParam
  let μ₂ : Measure (Euclidean 2) :=
    (ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Set.Icc 0 (2 * Real.pi))).map
      circleParam
  let μ : Measure (Euclidean 2) :=
    ENNReal.ofReal (1 - δ) • μ₁ + ENNReal.ofReal δ • μ₂
  have hμ₁_univ : μ₁ Set.univ = 1 := by
    rw [Measure.map_apply continuous_circleParam.measurable MeasurableSet.univ]
    simp only [Set.preimage_univ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hθ0.ne', ENNReal.ofReal_one]
  have hμ₂_univ : μ₂ Set.univ = 1 := by
    rw [Measure.map_apply continuous_circleParam.measurable MeasurableSet.univ]
    simp only [Set.preimage_univ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero]
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel h2pi.ne', ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hμ₁_univ, hμ₂_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hδ0.le]
    simp
  refine ⟨μ, hprob, ?_, ?_, ?_⟩
  · -- μ.support = Metric.sphere 0 1
    ext x
    rw [Measure.mem_support_iff_forall]
    constructor
    · intro hx
      by_contra hxnot
      have hopen : IsOpen (Metric.sphere (0 : Euclidean 2) 1)ᶜ := Metric.isClosed_sphere.isOpen_compl
      have hpos := hx _ (hopen.mem_nhds hxnot)
      have hpre : circleParam ⁻¹' (Metric.sphere (0 : Euclidean 2) 1)ᶜ = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
        exact circleParam_mem_sphere t
      have hzero : μ (Metric.sphere (0 : Euclidean 2) 1)ᶜ = 0 := by
        simp [μ, μ₁, μ₂, Measure.map_apply continuous_circleParam.measurable hopen.measurableSet,
          hpre]
      exact hpos.ne' hzero
    · intro hx U hU
      obtain ⟨t, ht, rfl⟩ := circleParam_surj_sphere x hx
      have hμ₂_pos : 0 < μ₂ U := by
        obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
        have hvolV : 0 < volume (circleParam ⁻¹' V ∩ Set.Icc 0 (2 * Real.pi)) := by
          have hnhdsV : circleParam ⁻¹' V ∈ nhds t :=
            continuous_circleParam.continuousAt.preimage_mem_nhds (hVopen.mem_nhds hxV)
          obtain ⟨ε₁, hε₁0, hball₁⟩ := Metric.mem_nhds_iff.mp hnhdsV
          let ε₁' := min ε₁ (2 * Real.pi - t)
          have hε₁'0 : 0 < ε₁' := lt_min hε₁0 (sub_pos.mpr ht.2)
          have hsub : Set.Ioo t (t + ε₁') ⊆ circleParam ⁻¹' V ∩ Set.Icc 0 (2 * Real.pi) := by
            intro s hs
            refine ⟨hball₁ ?_, ⟨by linarith [ht.1, hs.1],
              by linarith [hs.2, min_le_right ε₁ (2 * Real.pi - t)]⟩⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
            linarith [hs.2, min_le_left ε₁ (2 * Real.pi - t)]
          calc 0 < ENNReal.ofReal ((t + ε₁') - t) := by
                rw [add_sub_cancel_left]; exact ENNReal.ofReal_pos.mpr hε₁'0
            _ = volume (Set.Ioo t (t + ε₁')) := (Real.volume_Ioo).symm
            _ ≤ volume (circleParam ⁻¹' V ∩ Set.Icc 0 (2 * Real.pi)) := measure_mono hsub
        have hVpos : 0 < μ₂ V := by
          rw [Measure.map_apply continuous_circleParam.measurable hVopen.measurableSet]
          simp only [Measure.smul_apply, smul_eq_mul,
            Measure.restrict_apply (continuous_circleParam.measurable hVopen.measurableSet)]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hvolV.ne'
        exact lt_of_lt_of_le hVpos (measure_mono hVU)
      have hpos2 : 0 < ENNReal.ofReal δ * μ₂ U :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ0).ne' hμ₂_pos.ne'
      calc 0 < ENNReal.ofReal δ * μ₂ U := hpos2
        _ ≤ ENNReal.ofReal (1 - δ) * μ₁ U + ENNReal.ofReal δ * μ₂ U := le_add_self
        _ = μ U := rfl
  · -- ∀ y, μ {y} = 0
    intro y
    have h1 : μ₁ {y} = 0 := by
      rw [Measure.map_apply continuous_circleParam.measurable (measurableSet_singleton y)]
      simp only [Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (continuous_circleParam.measurable (measurableSet_singleton y))]
      rw [volume_preimage_singleton_zero 0 θ (by dsimp [θ]; linarith [Real.pi_gt_three]) y, mul_zero]
    have h2 : μ₂ {y} = 0 := by
      rw [Measure.map_apply continuous_circleParam.measurable (measurableSet_singleton y)]
      simp only [Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (continuous_circleParam.measurable (measurableSet_singleton y))]
      rw [volume_preimage_singleton_zero 0 (2 * Real.pi) (by linarith) y, mul_zero]
    simp [μ, h1, h2]
  · -- 1 - α < (sampleLaw μ n).real {x | persistentRank 1 (Set.range x) (1 / 4) (1 / 2) = 0}
    let A : Set (Euclidean 2) := circleParam '' Set.Icc 0 θ
    have hA_meas : MeasurableSet A :=
      (isCompact_Icc.image continuous_circleParam).isClosed.measurableSet
    have hA_sub : A ⊆ Metric.closedBall (circleParam 0) (1 / 8) := by
      rintro y ⟨t, ht, rfl⟩
      exact Metric.mem_closedBall.mpr (circleParam_dist_zero_le ht.1 ht.2)
    have hpi_sub : Set.univ.pi (fun _ : Fin n => A) ⊆
        {x | persistentRank 1 (Set.range x) (1 / 4) (1 / 2) = 0} := by
      intro x hx
      have hrange_ne : (Set.range x).Nonempty := ⟨x ⟨0, hn⟩, ⟨⟨0, hn⟩, rfl⟩⟩
      have hrange_sub : Set.range x ⊆ Metric.closedBall (circleParam 0) (1 / 8) := by
        rintro _ ⟨i, rfl⟩
        exact hA_sub (hx i (Set.mem_univ i))
      exact persistentRank_zero_of_subset_closedBall hrange_ne hrange_sub
    have hμ₁A : μ₁ A = 1 := by
      rw [Measure.map_apply continuous_circleParam.measurable hA_meas]
      simp only [Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (continuous_circleParam.measurable hA_meas)]
      have hsub : Set.Icc 0 θ ⊆ circleParam ⁻¹' A ∩ Set.Icc 0 θ :=
        fun t ht => ⟨Set.mem_image_of_mem circleParam ht, ht⟩
      have heq : circleParam ⁻¹' A ∩ Set.Icc 0 θ = Set.Icc 0 θ :=
        Set.Subset.antisymm Set.inter_subset_right hsub
      rw [heq, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
        one_div_mul_cancel hθ0.ne', ENNReal.ofReal_one]
    have hμA : ENNReal.ofReal (1 - δ) ≤ μ A := by
      calc ENNReal.ofReal (1 - δ) = ENNReal.ofReal (1 - δ) * μ₁ A := by rw [hμ₁A, mul_one]
        _ ≤ ENNReal.ofReal (1 - δ) * μ₁ A + ENNReal.ofReal δ * μ₂ A := le_self_add
        _ = μ A := rfl
    have hμA_real : 1 - δ ≤ μ.real A := by
      have hne : μ A ≠ ⊤ := measure_ne_top μ A
      have h := ENNReal.toReal_mono hne hμA
      rwa [ENNReal.toReal_ofReal (by linarith)] at h
    have hpi_real : (1 - δ) ^ n ≤ (sampleLaw μ n).real (Set.univ.pi fun _ : Fin n => A) := by
      have hpi : (sampleLaw μ n) (Set.univ.pi fun _ : Fin n => A) = (μ A) ^ n := by
        simp [sampleLaw, Measure.pi_pi]
      simp only [Measure.real, hpi, ENNReal.toReal_pow]
      exact pow_le_pow_left₀ (by linarith) hμA_real n
    have : IsProbabilityMeasure (sampleLaw μ n) := by
      dsimp [sampleLaw]
      infer_instance
    calc 1 - α < (1 - δ) ^ n := hδ_pow
      _ ≤ (sampleLaw μ n).real (Set.univ.pi fun _ : Fin n => A) := hpi_real
      _ ≤ (sampleLaw μ n).real {x | persistentRank 1 (Set.range x) (1 / 4) (1 / 2) = 0} :=
          measureReal_mono hpi_sub (measure_ne_top (sampleLaw μ n) _)

end OMA.P_mo_453879

theorem OMA.solution : type_of% @OMA.S_mo_453879.main :=
  ⟨OMA.P_mo_453879.part1, OMA.P_mo_453879.part2, OMA.P_mo_453879.part3,
    ⟨OMA.P_mo_453879.part4_first, OMA.P_mo_453879.part4_second⟩⟩

