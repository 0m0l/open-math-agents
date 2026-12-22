import OMAStatements.S_mo_260870
open OMA.S_mo_260870
open Set Topology MeasureTheory

namespace OMA.Mo260870

lemma approxReal {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : X → ℝ) (K : NNReal), LipschitzWith K g ∧ ∀ x, dist (g x) (f x) ≤ ε := by
  let A : Subalgebra ℝ C(X, ℝ) :=
    { carrier := {g | ∃ K : NNReal, LipschitzWith K g}
      zero_mem' := ⟨0, LipschitzWith.const _⟩
      one_mem' := ⟨0, LipschitzWith.const _⟩
      add_mem' := fun ⟨K, hK⟩ ⟨L, hL⟩ => ⟨K + L, hK.add hL⟩
      mul_mem' := by
        rintro g h ⟨K, hK⟩ ⟨L, hL⟩
        let a : NNReal := ⟨‖g‖, norm_nonneg _⟩
        let b : NNReal := ⟨‖h‖, norm_nonneg _⟩
        refine ⟨a * L + b * K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
        change |g x * h x - g y * h y| ≤ _
        have hg := ContinuousMap.norm_coe_le_norm g x
        have hh := ContinuousMap.norm_coe_le_norm h y
        have hk := hK.dist_le_mul x y
        have hl := hL.dist_le_mul x y
        rw [Real.dist_eq] at hk hl
        have he : g x * h x - g y * h y =
            g x * (h x - h y) + (g x - g y) * h y := by ring
        rw [he]
        calc
          _ ≤ |g x * (h x - h y)| + |(g x - g y) * h y| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_mul, abs_mul]
            push_cast
            change _ ≤ (‖g‖ * (L : ℝ) + ‖h‖ * (K : ℝ)) * dist x y
            calc
              _ ≤ ‖g‖ * ((L : ℝ) * dist x y) + ((K : ℝ) * dist x y) * ‖h‖ :=
                add_le_add (mul_le_mul hg hl (abs_nonneg _) (norm_nonneg _))
                  (mul_le_mul hk hh (abs_nonneg _) (by positivity))
              _ = _ := by ring
      algebraMap_mem' := fun r => ⟨0, LipschitzWith.const r⟩ }
  have hs : A.SeparatesPoints := by
    intro x y hxy
    let g : C(X, ℝ) := ⟨dist x, (LipschitzWith.dist_right x).continuous⟩
    refine ⟨g, ⟨g, ⟨1, LipschitzWith.dist_right x⟩, rfl⟩, ?_⟩
    change dist x x ≠ dist x y
    simpa using (dist_pos.mpr hxy).ne'
  have hf : f ∈ closure (A : Set C(X, ℝ)) := by
    change f ∈ A.topologicalClosure
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hs]
    trivial
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hf ε hε
  obtain ⟨K, hK⟩ := hg
  exact ⟨g, K, hK, fun x => (ContinuousMap.dist_le (f := g) (g := f) hε.le).mp
    (by simpa [dist_comm] using hd.le) x⟩

lemma approxPi {X : Type*} [MetricSpace X] [CompactSpace X] {ι : Type*} [Fintype ι]
    (f : C(X, ι → ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : X → ι → ℝ) (K : NNReal), LipschitzWith K g ∧ ∀ x, dist (g x) (f x) ≤ ε := by
  classical
  choose g K hg hd using fun i : ι =>
    approxReal (⟨fun x => f x i, (continuous_apply i).comp f.continuous⟩ : C(X, ℝ)) hε
  refine ⟨fun x i => g i x, ∑ i, K i, LipschitzWith.of_dist_le_mul fun x y => ?_, ?_⟩
  · apply (dist_pi_le_iff (by positivity)).2
    intro i
    have hk : K i ≤ ∑ j, K j :=
      Finset.single_le_sum (f := K) (fun _ _ => by positivity) (Finset.mem_univ i)
    exact ((hg i).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) dist_nonneg)
  · intro x
    exact (dist_pi_le_iff hε.le).2 (fun i => hd i x)

end OMA.Mo260870

namespace OMA.Mo260870

abbrev E (ι : Type*) := EuclideanSpace ℝ ι
abbrev I (n : ℕ) := Option (Fin n ⊕ Fin n)

lemma approxE {X : Type*} [MetricSpace X] [CompactSpace X] {ι : Type*} [Fintype ι]
    (f : C(X, E ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : X → E ι) (K : NNReal), LipschitzWith K g ∧ ∀ x, dist (g x) (f x) ≤ ε := by
  let e := EuclideanSpace.equiv ι ℝ
  let L := ‖e.symm.toContinuousLinearMap‖₊
  have hL : LipschitzWith L e.symm := e.symm.lipschitz
  let δ := ε / (↑L + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, K, hg, hd⟩ := approxPi
    (⟨e ∘ f, e.continuous.comp f.continuous⟩ : C(X, ι → ℝ)) hδ
  refine ⟨e.symm ∘ g, L * K, hL.comp hg, fun x => ?_⟩
  have hh := hL.dist_le_mul (g x) (e (f x))
  rw [e.symm_apply_apply] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left (hd x) (by positivity)).trans ?_)
  dsimp [δ]
  have hpos : (0 : ℝ) < ↑L + 1 := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  nlinarith

lemma nullProd (n : ℕ) (s t : Set (E (Fin n))) :
    (μH[(Module.finrank ℝ (E (I n)) : ℝ)] : Measure (s × t)) univ = 0 := by
  classical
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let p : E (I n) →ₗ[ℝ] E (Fin n) × E (Fin n) :=
    { toFun := fun z => (e.symm (fun i => z (some (.inl i))),
                       e.symm (fun i => z (some (.inr i))))
      map_add' := by intro x y; rw [Prod.mk_add_mk, ← map_add, ← map_add]; rfl
      map_smul' := by intro a x; rw [Prod.smul_mk, ← map_smul, ← map_smul]; rfl }
  let D := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (none : I n)).toLinearMap
  have hD : D ≠ ⊤ := by
    intro h
    have hh : EuclideanSpace.single (none : I n) (1 : ℝ) ∈ D := by rw [h]; trivial
    change EuclideanSpace.single (none : I n) (1 : ℝ) none = 0 at hh
    simpa using hh
  let μ : Measure (E (I n)) := μH[(Module.finrank ℝ (E (I n)) : ℝ)]
  haveI : μ.IsAddHaarMeasure := by dsimp [μ]; infer_instance
  have hn : μ D = 0 := μ.addHaar_submodule D hD
  have hp : p '' (D : Set (E (I n))) = univ := by
    apply eq_univ_of_forall
    intro x
    let z := (EuclideanSpace.equiv (I n) ℝ).symm
      (fun i => match i with
        | none => 0
        | some (.inl j) => x.1 j
        | some (.inr j) => x.2 j)
    exact ⟨z, rfl, by cases x; rfl⟩
  have h := p.toContinuousLinearMap.lipschitz.hausdorffMeasure_image_le
    (d := (Module.finrank ℝ (E (I n)) : ℝ)) (by positivity) (D : Set (E (I n)))
  change (μH[(Module.finrank ℝ (E (I n)) : ℝ)] : Measure (E (Fin n) × E (Fin n))) (p '' D)
    ≤ _ * μ D at h
  rw [hp, hn, mul_zero] at h
  let q : s × t → E (Fin n) × E (Fin n) := fun x => (x.1, x.2)
  have hq : Isometry q := by
    apply Isometry.of_dist_eq
    intro x y
    rfl
  rw [← hq.hausdorffMeasure_image (Or.inl (by positivity : 0 ≤ (Module.finrank ℝ (E (I n)) : ℝ)))]
  exact le_antisymm ((measure_mono (subset_univ _)).trans h) bot_le

end OMA.Mo260870

namespace OMA.Mo260870

lemma separateOpen {Y A B F : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] {a : A → Y} {b : B → Y}
    (ha : Continuous a) (hb : Continuous b) :
    IsOpen {f : C(Y, F) | ∀ x y, f (a x) ≠ f (b y)} := by
  apply Metric.isOpen_iff.mpr
  intro f hf
  by_cases hn : (univ : Set (A × B)).Nonempty
  · let d : A × B → ℝ := fun p => dist (f (a p.1)) (f (b p.2))
    have hd : Continuous d := ((f.continuous.comp ha).comp continuous_fst).dist
      ((f.continuous.comp hb).comp continuous_snd)
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn hn hd.continuousOn
    have hr : 0 < d p := dist_pos.mpr (hf p.1 p.2)
    refine ⟨d p / 3, by positivity, fun g hg x y hxy => ?_⟩
    have hgd := Metric.mem_ball.mp hg
    have hg' := (ContinuousMap.dist_le (f := g) (g := f) (dist_nonneg : 0 ≤ dist g f)).mp le_rfl
    have h₁ := hg' (a x)
    have h₂ := hg' (b y)
    have hh := dist_triangle4 (f (a x)) (g (a x)) (g (b y)) (f (b y))
    rw [dist_comm (f (a x)) (g (a x)), ← hxy, dist_self, add_zero] at hh
    rw [hxy] at hh
    rw [hxy] at h₁
    have hm : d p ≤ dist (f (a x)) (f (b y)) := hp (mem_univ (x, y))
    linarith
  · refine ⟨1, zero_lt_one, fun g hg x y => ?_⟩
    exact (hn ⟨(x, y), trivial⟩).elim

lemma separateDense {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {n : ℕ} {s t : Set (E (Fin n))} (hs : IsCompact s) (ht : IsCompact t)
    {a : s → Y} {b : t → Y} (ha : Continuous a) (hb : Continuous b)
    (hai : Function.Injective a) (hbi : Function.Injective b) (hab : ∀ x y, a x ≠ b y) :
    Dense {f : C(Y, E (I n)) | ∀ x y, f (a x) ≠ f (b y)} := by
  classical
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  letI : CompactSpace t := isCompact_iff_compactSpace.mp ht
  apply Metric.dense_iff.mpr
  intro f r hr
  let δ := r / 4
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, K, hg, hg'⟩ := approxE (⟨f ∘ a, f.continuous.comp ha⟩ : C(s, E (I n))) hd
  obtain ⟨h, L, hh, hh'⟩ := approxE (⟨f ∘ b, f.continuous.comp hb⟩ : C(t, E (I n))) hd
  let d : s × t → E (I n) := fun p => g p.1 - h p.2
  have hdl : LipschitzWith (K + L) d :=
    by simpa [d, Function.comp_def] using
      (hg.comp LipschitzWith.prod_fst).sub (hh.comp LipschitzWith.prod_snd)
  let μ : Measure (E (I n)) := μH[(Module.finrank ℝ (E (I n)) : ℝ)]
  haveI : μ.IsAddHaarMeasure := by dsimp [μ]; infer_instance
  have hz : μ (range d) = 0 := by
    have hle := hdl.hausdorffMeasure_image_le (by positivity : 0 ≤
      (Module.finrank ℝ (E (I n)) : ℝ)) univ
    rw [nullProd n s t, mul_zero, image_univ] at hle
    exact le_antisymm hle bot_le
  obtain ⟨z, hzball, hzd⟩ : ∃ z ∈ Metric.ball (0 : E (I n)) δ, z ∉ range d := by
    apply not_subset.mp
    intro hsub
    exact (Metric.isOpen_ball.measure_ne_zero μ ⟨0, Metric.mem_ball_self hd⟩)
      (measure_mono_null hsub hz)
  let j := Sum.elim a b
  have hj : IsClosedEmbedding j :=
    (ha.sumElim hb).isClosedEmbedding (hai.sumElim hbi hab)
  let w : C(s ⊕ t, E (I n)) :=
    ⟨Sum.elim (fun x => (2 * δ)⁻¹ • (g x - f (a x)))
      (fun y => (2 * δ)⁻¹ • (h y + z - f (b y))), by
        apply Continuous.sumElim
        · exact (hg.continuous.sub (f.continuous.comp ha)).const_smul ((2 * δ)⁻¹ : ℝ)
        · exact ((hh.continuous.add (continuous_const (y := z))).sub
            (f.continuous.comp hb)).const_smul ((2 * δ)⁻¹ : ℝ)⟩
  have hbound : ∀ u, w u ∈ Metric.closedBall 0 1 := by
    have hpos : 0 < 2 * δ := by positivity
    have hbnd : ∀ q : E (I n), ‖q‖ ≤ 2 * δ → ‖(2 * δ)⁻¹ • q‖ ≤ 1 := by
      intro q hq
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (inv_mul_cancel₀ hpos.ne')
    intro u
    rw [Metric.mem_closedBall, dist_zero_right]
    cases u with
    | inl x =>
      apply hbnd
      rw [← dist_eq_norm]
      exact (hg' x).trans (by linarith)
    | inr y =>
      apply hbnd
      rw [← dist_eq_norm]
      have htri := dist_triangle (h y + z) (h y) (f (b y))
      have hzg : dist (h y + z) (h y) < δ := by
        rw [dist_eq_norm, add_sub_cancel_left]
        simpa [Metric.mem_ball] using hzball
      have hy : dist (h y) (f (b y)) ≤ δ := hh' y
      linarith
  obtain ⟨W, hW, hWj⟩ := w.exists_extension_forall_mem hj hbound
  have hval (u : s ⊕ t) : W (j u) = w u := DFunLike.congr_fun hWj u
  let F : C(Y, E (I n)) := f + (2 * δ) • W
  have hF (u : Y) : dist (F u) (f u) ≤ 2 * δ := by
    change dist (f u + (2 * δ) • W u) (f u) ≤ _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (by simpa [Metric.mem_closedBall] using hW u)
  refine ⟨F, (ContinuousMap.dist_le (by positivity : 0 ≤ 2 * δ)).mpr hF |>.trans_lt ?_, ?_⟩
  · dsimp [δ]
    linarith
  · intro x y he
    have hx := hval (Sum.inl x)
    have hy := hval (Sum.inr y)
    change W (a x) = (2 * δ)⁻¹ • (g x - f (a x)) at hx
    change W (b y) = (2 * δ)⁻¹ • (h y + z - f (b y)) at hy
    change f (a x) + (2 * δ) • W (a x) = f (b y) + (2 * δ) • W (b y) at he
    have hne : 2 * δ ≠ 0 := by positivity
    rw [hx, hy, smul_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, one_smul,
      add_sub_cancel, add_sub_cancel] at he
    exact hzd ⟨(x, y), by change g x - h y = z; rw [he]; abel⟩

end OMA.Mo260870

namespace OMA.Mo260870

structure Patch (n : ℕ) (Y : Type*) [TopologicalSpace Y] where
  domain : Set (E (Fin n))
  compact : IsCompact domain
  map : domain → Y
  continuous : Continuous map
  injective : Function.Injective map

lemma embedByPatches {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {J : Type*} [Countable J] (P : J → Patch n Y)
    (hp : ∀ x y : Y, x ≠ y → ∃ i j, x ∈ range (P i).map ∧ y ∈ range (P j).map ∧
      Disjoint (range (P i).map) (range (P j).map)) :
    ∃ f : Y → E (I n), IsClosedEmbedding f := by
  let J' := {p : J × J // Disjoint (range (P p.1).map) (range (P p.2).map)}
  let S : J' → Set C(Y, E (I n)) :=
    fun p => {f | ∀ a b, f ((P p.val.1).map a) ≠ f ((P p.val.2).map b)}
  have ho (p : J') : IsOpen (S p) := by
    letI : CompactSpace (P p.val.1).domain := isCompact_iff_compactSpace.mp (P p.val.1).compact
    letI : CompactSpace (P p.val.2).domain := isCompact_iff_compactSpace.mp (P p.val.2).compact
    exact separateOpen (P p.val.1).continuous (P p.val.2).continuous
  have hd (p : J') : Dense (S p) :=
    separateDense (P p.val.1).compact (P p.val.2).compact
      (P p.val.1).continuous (P p.val.2).continuous (P p.val.1).injective (P p.val.2).injective
      (fun a b h => disjoint_left.mp p.property (mem_range_self a) (h ▸ mem_range_self b))
  obtain ⟨f, hf⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  refine ⟨f, f.continuous.isClosedEmbedding ?_⟩
  intro x y he
  by_contra hn
  obtain ⟨i, j, ⟨a, ha⟩, ⟨b, hb⟩, hj⟩ := hp x y hn
  exact (mem_iInter.mp hf ⟨(i, j), hj⟩) a b (by simpa [ha, hb] using he)

lemma patchOf {n : ℕ} {M : Type*} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (E (Fin n))) (K : Set M)
    (hK : IsCompact K) (hKe : K ⊆ e.source) :
    ∃ P : Patch n (OnePoint M), range P.map = OnePoint.some '' K := by
  let t := e '' K
  have ht : t ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hKe hx)
  let a : t → OnePoint M := fun y => OnePoint.some (e.symm y)
  have hc : Continuous a := OnePoint.isOpenEmbedding_coe.continuous.comp
    (continuousOn_iff_continuous_restrict.mp (e.symm.continuousOn.mono ht))
  refine ⟨⟨t, hK.image_of_continuousOn (e.continuousOn.mono hKe), a, hc, ?_⟩, ?_⟩
  · intro x y h
    apply Subtype.ext
    have hh := OnePoint.coe_injective h
    rw [← e.right_inv (ht x.property), ← e.right_inv (ht y.property), hh]
  · ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨x, hx, he⟩ := y.property
      exact ⟨x, hx, by change OnePoint.some x = OnePoint.some (e.symm y)
                       rw [← he, e.left_inv (hKe hx)]⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨e x, mem_image_of_mem e hx⟩, ?_⟩
      change OnePoint.some (e.symm (e x)) = _
      rw [e.left_inv (hKe hx)]

lemma embedCompactification (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (E (Fin n)) M] :
    ∃ f : OnePoint M → E (I n), IsClosedEmbedding f := by
  classical
  letI := ChartedSpace.locallyCompactSpace (E (Fin n)) M
  obtain ⟨B, hBc, _, hB⟩ := TopologicalSpace.exists_countable_basis M
  let G := {V : Set M | V ∈ B ∧ IsCompact (closure V) ∧
    ∃ x : M, closure V ⊆ (chartAt (E (Fin n)) x).source}
  have hGc : G.Countable := hBc.mono fun V h => h.1
  letI : Countable G := hGc.to_subtype
  have hex (V : G) : ∃ P : Patch n (OnePoint M),
      range P.map = OnePoint.some '' closure V.val := by
    obtain ⟨x, hx⟩ := V.property.2.2
    exact patchOf (chartAt (E (Fin n)) x) _ V.property.2.1 hx
  choose P hP using hex
  let Q : Patch n (OnePoint M) :=
    ⟨{0}, isCompact_singleton, fun _ => OnePoint.infty, continuous_const, by
      intro x y _
      apply Subtype.ext
      exact x.property.trans y.property.symm⟩
  have hQ : range Q.map = {OnePoint.infty} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      rfl
    · rintro (rfl : z = OnePoint.infty)
      exact ⟨⟨0, rfl⟩, rfl⟩
  let R : Option G → Patch n (OnePoint M) := fun j => j.elim Q P
  have hR (x : M) (U : Set M) (hU : IsOpen U) (hx : x ∈ U) :
      ∃ V : G, OnePoint.some x ∈ range (R (some V)).map ∧
        range (R (some V)).map ⊆ OnePoint.some '' U := by
    let e := chartAt (E (Fin n)) x
    obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset (hU.inter e.open_source)
      (show x ∈ U ∩ e.source from ⟨hx, mem_chart_source (E (Fin n)) x⟩)
    obtain ⟨V, hVB, hxV, hVK⟩ := hB.exists_subset_of_mem_open hxK isOpen_interior
    have hcl := closure_minimal (hVK.trans interior_subset) hK.isClosed
    let V' : G := ⟨V, hVB, hK.of_isClosed_subset isClosed_closure hcl,
      ⟨x, hcl.trans (hKU.trans inter_subset_right)⟩⟩
    refine ⟨V', ?_⟩
    change OnePoint.some x ∈ range (P V').map ∧ range (P V').map ⊆ _
    rw [hP]
    exact ⟨mem_image_of_mem _ (subset_closure hxV), image_mono
      (hcl.trans (hKU.trans inter_subset_left))⟩
  have hinf (x : M) : ∃ i j : Option G,
      OnePoint.some x ∈ range (R i).map ∧ OnePoint.infty ∈ range (R j).map ∧
      Disjoint (range (R i).map) (range (R j).map) := by
    obtain ⟨V, hx, hs⟩ := hR x univ isOpen_univ trivial
    refine ⟨some V, none, hx, ?_, ?_⟩
    · change OnePoint.infty ∈ range Q.map
      rw [hQ]
      rfl
    · change Disjoint (range (R (some V)).map) (range Q.map)
      rw [hQ]
      apply disjoint_left.mpr
      intro z hz hzi
      obtain ⟨w, _, hw⟩ := hs hz
      exact OnePoint.coe_ne_infty w (hw.trans hzi)
  refine embedByPatches R ?_
  intro x y hxy
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact (hxy rfl).elim
    | coe y =>
      obtain ⟨i, j, hi, hj, hd⟩ := hinf y
      exact ⟨j, i, hj, hi, hd.symm⟩
  | coe x =>
    induction y using OnePoint.rec with
    | infty => exact hinf x
    | coe y =>
      obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation (fun h => hxy (congrArg OnePoint.some h))
      obtain ⟨i, hi, hUi⟩ := hR x U hU hx
      obtain ⟨j, hj, hVj⟩ := hR y V hV hy
      exact ⟨some i, some j, hi, hj, (hd.image OnePoint.coe_injective.injOn (subset_univ _) (subset_univ _)).mono hUi hVj⟩

end OMA.Mo260870

namespace OMA.Mo260870

def shear {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    (g : B → A) (h : A → B) (hg : Continuous g) (hh : Continuous h) :
    (A × B) ≃ₜ (A × B) :=
  let S : (A × B) ≃ₜ (A × B) :=
    { toFun := fun p => (p.1 + g p.2, p.2)
      invFun := fun p => (p.1 - g p.2, p.2)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      continuous_toFun := (continuous_fst.add (hg.comp continuous_snd)).prodMk continuous_snd
      continuous_invFun := (continuous_fst.sub (hg.comp continuous_snd)).prodMk continuous_snd }
  let T : (A × B) ≃ₜ (A × B) :=
    { toFun := fun p => (p.1, p.2 - h p.1)
      invFun := fun p => (p.1, p.2 + h p.1)
      left_inv := by intro p; simp
      right_inv := by intro p; simp
      continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hh.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hh.comp continuous_fst)) }
  S.trans T

lemma radialSnd {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedSpace ℝ A] [NormedSpace ℝ B]
    (u : Metric.ball (0 : A × B) 1) :
    (Homeomorph.unitBall.symm u).2 = 0 ↔ u.val.2 = 0 := by
  rw [Homeomorph.unitBall_symm_apply]
  change ((OpenPartialHomeomorph.univUnitBall.symm (u : A × B)) : A × B).2 = 0 ↔ _
  rw [OpenPartialHomeomorph.univUnitBall_symm_apply]
  have hu : ‖(u : A × B)‖ < 1 := by
    have hu' : dist (u : A × B) 0 < 1 := u.property
    rwa [dist_zero_right] at hu'
  have hh : 0 < 1 - ‖(u : A × B)‖ ^ 2 := by nlinarith [norm_nonneg (u : A × B)]
  change (√(1 - ‖(u : A × B)‖ ^ 2))⁻¹ • u.val.2 = 0 ↔ _
  simp [smul_eq_zero, (Real.sqrt_pos.mpr hh).ne']

lemma flatProduct (n : ℕ) {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (E (Fin n)) M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : M → F) (hf : IsEmbedding f) (x : M) :
    ∃ (U : TopologicalSpace.Opens (E (Fin n) × F)) (H : U ≃ₜ (E (Fin n) × F)),
      (0, f x) ∈ U ∧ ∀ y : U, y.val ∈ range (fun z => ((0 : E (Fin n)), f z)) ↔
        (H y).2 = 0 := by
  let e := chartAt (E (Fin n)) x
  have hxs : x ∈ e.source := mem_chart_source (E (Fin n)) x
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp
    (e.open_target.mem_nhds (e.map_source hxs))
  let V := Metric.ball (e x) (r / 2)
  let B := Metric.closedBall (e x) (r / 2)
  have hVt : V ⊆ B := Metric.ball_subset_closedBall
  have hBt : B ⊆ e.target := by
    intro y hy
    exact hrt (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy)
      (by linarith : r / 2 < r)))
  let j : B → M := fun y => e.symm y
  have hj : Continuous j := continuousOn_iff_continuous_domRestrict.mp
    (e.symm.continuousOn.mono hBt)
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let a : B → F := f ∘ j
  have ha : Continuous a := hf.continuous.comp hj
  have hai : Function.Injective a := by
    intro u v huv
    apply Subtype.ext
    have he := congrArg e (hf.injective huv)
    change e (e.symm u.val) = e (e.symm v.val) at he
    rwa [e.right_inv (hBt u.property), e.right_inv (hBt v.property)] at he
  obtain ⟨g, hg⟩ := (show C(B, E (Fin n)) from ⟨Subtype.val, continuous_subtype_val⟩)
    |>.exists_extension (ha.isClosedEmbedding hai)
  obtain ⟨h, hh⟩ := (show C(B, F) from ⟨a, ha⟩)
    |>.exists_extension ((Metric.isClosed_closedBall : IsClosed B).isClosedEmbedding_subtypeVal)
  have hg' (y : B) : g (a y) = y.val := DFunLike.congr_fun hg y
  have hh' (y : B) : h y.val = a y := DFunLike.congr_fun hh y
  let A := e.source ∩ e ⁻¹' V
  have hA : IsOpen A := e.isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨W, hW, hWA⟩ := hf.isInducing.isOpen_iff.mp hA
  have hxV : e x ∈ V := Metric.mem_ball_self (by linarith)
  have hxW : f x ∈ W := by
    change x ∈ f ⁻¹' W
    rw [hWA]
    exact ⟨hxs, hxV⟩
  let T := shear g h g.continuous h.continuous
  let P := E (Fin n) × F
  let F₀ : M → P := fun t => (0, f t)
  have hTx (y : M) (hy : f y ∈ W) : T (F₀ y) = (e y, 0) := by
    have hyA : y ∈ A := hWA ▸ (show y ∈ f ⁻¹' W from hy)
    let u : B := ⟨e y, hVt hyA.2⟩
    have he : a u = f y := congrArg f (e.left_inv hyA.1)
    have hgu := hg' u
    have hhu := hh' u
    rw [he] at hgu hhu
    change (0 + g (f y), f y - h (0 + g (f y))) = (e y, 0)
    rw [zero_add, hgu, hhu, sub_self]
  let p : P := (e x, 0)
  have hTp : T (F₀ x) = p := hTx x hxW
  let O : Set P := Prod.fst ⁻¹' V ∩ (fun w => (T.symm w).2) ⁻¹' W
  have hO : IsOpen O := (Metric.isOpen_ball.preimage continuous_fst).inter
    (hW.preimage (continuous_snd.comp T.symm.continuous))
  have hp : p ∈ O := by
    refine ⟨hxV, ?_⟩
    change (T.symm p).2 ∈ W
    rw [← hTp, T.symm_apply_apply]
    exact hxW
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.mp hO p hp
  let L : P ≃ₜ P := (Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addRight p)
  let J := L.trans T.symm
  let C₀ := Metric.ball (0 : P) 1
  let U : TopologicalSpace.Opens P := ⟨J '' C₀, J.isOpenMap _ Metric.isOpen_ball⟩
  let K := J.image C₀
  let H : U ≃ₜ P := K.symm.trans Homeomorph.unitBall.symm
  refine ⟨U, H, ?_, ?_⟩
  · refine ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩
    change T.symm (ρ • (0 : P) + p) = F₀ x
    rw [smul_zero, zero_add, ← hTp, T.symm_apply_apply]
  · intro y
    let u := K.symm y
    have hy : T y.val = L u.val := by
      have hy' : J u.val = y.val := congrArg Subtype.val (K.apply_symm_apply y)
      change T.symm (L u.val) = y.val at hy'
      rw [← hy', T.apply_symm_apply]
    have hu : L u.val ∈ O := by
      apply hρO
      change dist (ρ • u.val + p) p < ρ
      rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      have hu' : dist u.val 0 < 1 := u.property
      rw [dist_zero_right] at hu'
      simpa only [mul_one] using mul_lt_mul_of_pos_left hu' hρ
    have hz : (L u.val).2 = 0 ↔ u.val.2 = 0 := by
      change ρ • u.val.2 + (0 : F) = 0 ↔ _
      simp [smul_eq_zero, hρ.ne']
    change y.val ∈ range F₀ ↔ (Homeomorph.unitBall.symm u).2 = 0
    rw [radialSnd, ← hz, ← hy]
    have hY : (T y.val).1 ∈ V := hy ▸ hu.1
    have hYW : y.val.2 ∈ W := by
      have hhW : (T.symm (L u.val)).2 ∈ W := hu.2
      simpa only [← hy, T.symm_apply_apply] using hhW
    constructor
    · rintro ⟨z, hz⟩
      have hzW : f z ∈ W := by rw [← hz] at hYW; exact hYW
      rw [← hz, hTx z hzW]
    · intro hz
      let z := e.symm (T y.val).1
      have hzt := hBt (hVt hY)
      have hzc : e z = (T y.val).1 := e.right_inv hzt
      have hzA : z ∈ A := ⟨e.map_target hzt, by
        change e z ∈ V
        rwa [hzc]⟩
      have hzW : f z ∈ W := by
        change z ∈ f ⁻¹' W
        rw [hWA]
        exact hzA
      refine ⟨z, T.injective ?_⟩
      rw [hTx z hzW, hzc, ← hz]

def reindex {α β : Type*} (e : α ≃ β) : (α → ℝ) ≃ₜ (β → ℝ) where
  toFun f i := f (e.symm i)
  invFun f i := f (e i)
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply (e.symm i)
  continuous_invFun := continuous_pi fun i => continuous_apply (e i)

noncomputable def join (n : ℕ) :
    (E (Fin n) × E (I n)) ≃ₜ E (Fin (n + Fintype.card (I n))) :=
  let i := (Equiv.sumCongr (Equiv.refl (Fin n)) (Fintype.equivFin (I n))).trans finSumFinEquiv
  ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.prodCongr
    (EuclideanSpace.equiv (I n) ℝ).toHomeomorph).trans
      ((Homeomorph.sumPiEquivProdPi (Fin n) (I n) (fun _ => ℝ)).symm.trans
        ((reindex i).trans
          (EuclideanSpace.equiv (Fin (n + Fintype.card (I n))) ℝ).toHomeomorph.symm))

lemma joinZero (n : ℕ) (p : E (Fin n) × E (I n)) :
    p.2 = 0 ↔ ∀ i : Fin (n + Fintype.card (I n)), n ≤ i.val → join n p i = 0 := by
  let e := (Equiv.sumCongr (Equiv.refl (Fin n)) (Fintype.equivFin (I n))).trans finSumFinEquiv
  have hright (j : I n) : e (.inr j) = Fin.natAdd n (Fintype.equivFin (I n) j) := by
    exact finSumFinEquiv_apply_right _
  have hleft (j : Fin n) : e (.inl j) = Fin.castAdd (Fintype.card (I n)) j := by
    exact finSumFinEquiv_apply_left _
  have hval (j : I n) : join n p (e (.inr j)) = p.2 j := by
    change Sum.elim (fun i => p.1 i) (fun i => p.2 i) (e.symm (e (.inr j))) = _
    rw [e.symm_apply_apply]
    rfl
  constructor
  · intro h i hi
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j with
    | inl j => rw [hleft] at hi; exact (Nat.not_le_of_lt j.isLt hi).elim
    | inr j => rw [hval, h]; rfl
  · intro h
    ext j
    rw [← hval]
    exact h _ (by rw [hright, Fin.val_natAdd]; omega)

end OMA.Mo260870

theorem OMA.solution : type_of% @OMA.S_mo_260870.main := by
  classical
  intro n M _ _ _ _
  obtain ⟨f, hf⟩ := OMA.Mo260870.embedCompactification n M
  let f' := f ∘ OnePoint.some
  have hf' : IsEmbedding f' := hf.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  let J := OMA.Mo260870.join n
  let F := fun x : M => J (0, f' x)
  refine ⟨_, F, J.isEmbedding.comp ?_, ?_⟩
  · have hprod : IsEmbedding (fun t : OMA.Mo260870.E (OMA.Mo260870.I n) =>
        ((0 : OMA.Mo260870.E (Fin n)), t)) := by
      exact?
    exact hprod.comp hf'
  · intro x
    obtain ⟨U, h, hx, hh⟩ := OMA.Mo260870.flatProduct n f' hf' x
    let V : TopologicalSpace.Opens _ := ⟨J '' (U : Set _), J.isOpenMap _ U.isOpen⟩
    let K := J.image (U : Set _)
    refine ⟨V, K.symm.trans (h.trans J), ⟨_, hx, rfl⟩, ?_⟩
    intro y
    let z := K.symm y
    have he : J z.val = y.val := congrArg Subtype.val (K.apply_symm_apply y)
    change y.val ∈ range F ↔ ∀ i, n ≤ i.val → J (h z) i = 0
    rw [← OMA.Mo260870.joinZero n (h z), ← hh z]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, J.injective (ht.trans he.symm)⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, (congrArg J ht).trans he⟩
