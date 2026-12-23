import OMAStatements.S_mo_410166

namespace OMA.Q410166
open S_mo_410166 MvPolynomial Set Topology TopologicalSpace Module
open scoped BigOperators

noncomputable instance : GradedAlgebra grading := MvPolynomial.gradedAlgebra
abbrev R := CoordinateRing
abbrev P₀ := ProjectiveSpectrum grading
abbrev P := {x : P₀ // IsClosed {x}}
abbrev Vzero (S : Set R) : Set P := Subtype.val ⁻¹' ProjectiveSpectrum.zeroLocus grading S

noncomputable def ray (v : Fin 5 → ℂ) : R →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.X * Polynomial.C (v i))

lemma ray_hom {f : R} {d : ℕ} (hf : f.IsHomogeneous d) (v : Fin 5 → ℂ) :
    ray v f = Polynomial.C (eval v f) * Polynomial.X ^ d := by
  classical
  change eval₂ Polynomial.C (fun i => Polynomial.X * Polynomial.C (v i)) f = _
  rw [eval₂_eq, eval_eq, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [map_mul, map_prod]
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_pow]
  rw [← hf.degree_eq_sum_deg_support hm]
  ring

lemma ray_coeff (v : Fin 5 → ℂ) (f : R) (d : ℕ) :
    (ray v f).coeff d = eval v (homogeneousComponent d f) := by
  induction f using DirectSum.Decomposition.inductionOn grading with
  | zero => simp
  | homogeneous f =>
    rw [ray_hom f.property, homogeneousComponent_of_mem f.property]
    split_ifs <;> simp [*]
  | add f g hf hg => simp [hf, hg]

lemma var_not_mem (p : P₀) : ∃ i : Fin 5, X i ∉ p.asHomogeneousIdeal := by
  classical
  by_contra! h
  apply p.not_irrelevant_le
  intro f hf
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hf
  change (↑(MvPolynomial.decomposition.decompose' f 0) : R) = 0 at hf
  rw [MvPolynomial.decomposition.decompose'_apply, homogeneousComponent_zero] at hf
  have he : f.coeff 0 = 0 := by simpa using hf
  change f ∈ p.asHomogeneousIdeal.toIdeal
  have hs : Ideal.span (X '' (univ : Set (Fin 5))) ≤ p.asHomogeneousIdeal.toIdeal :=
    Ideal.span_le.mpr (by rintro _ ⟨i, -, rfl⟩; exact h i)
  apply hs (mem_ideal_span_X_image.mpr ?_)
  intro m hm
  by_contra! hn
  have hz : m = 0 := Finsupp.ext fun i => hn i trivial
  subst m
  exact (mem_support_iff.mp hm) he

noncomputable def point0 (v : Fin 5 → ℂ) (hv : v ≠ 0) : P₀ where
  asHomogeneousIdeal := ⟨RingHom.ker (ray v), by
    intro d f hf
    change (ray v f = 0) at hf
    change ray v (↑(MvPolynomial.decomposition.decompose' f d)) = 0
    rw [MvPolynomial.decomposition.decompose'_apply]
    rw [ray_hom (homogeneousComponent_isHomogeneous d f), ← ray_coeff, hf]
    simp⟩
  isPrime := RingHom.ker_isPrime _
  not_irrelevant_le := by
    intro h
    apply hv
    ext i
    have hi := h (HomogeneousIdeal.mem_irrelevant_of_mem grading (i := 1) (by omega)
      (isHomogeneous_X ℂ i : X i ∈ grading 1))
    change ray v (X i) = 0 at hi
    simpa [ray, mul_eq_zero] using hi

lemma point0_mem (v : Fin 5 → ℂ) (hv : v ≠ 0) {f : R} {d : ℕ} (hf : f.IsHomogeneous d) :
    f ∈ (point0 v hv).asHomogeneousIdeal ↔ eval v f = 0 := by
  change ray v f = 0 ↔ _
  rw [ray_hom hf]
  simp [mul_eq_zero]

lemma exists_specialization (p : P₀) :
    ∃ (v : Fin 5 → ℂ) (hv : v ≠ 0), p.asHomogeneousIdeal ≤ (point0 v hv).asHomogeneousIdeal := by
  let I := p.asHomogeneousIdeal.toIdeal
  let : I.IsPrime := p.isPrime
  obtain ⟨i, hi⟩ := var_not_mem p
  have he : ∃ v ∈ MvPolynomial.zeroLocus ℂ I, v i ≠ 0 := by
    by_contra! hn
    apply hi
    change X i ∈ I
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I]
    intro v hv
    simpa using hn v hv
  obtain ⟨v, hv, hvi⟩ := he
  have hn : v ≠ 0 := fun h => hvi (congrFun h i)
  refine ⟨v, hn, ?_⟩
  intro f hf
  change ray v f = 0
  ext d
  rw [Polynomial.coeff_zero, ray_coeff]
  have hm : homogeneousComponent d f ∈ I :=
    homogeneousComponent_mem_of_mem p.asHomogeneousIdeal.isHomogeneous hf d
  simpa using hv _ hm

lemma homogeneous_eval_scale {f : R} {d : ℕ} (hf : f.IsHomogeneous d) (c : ℂ) (v : Fin 5 → ℂ) :
    eval (c • v) f = c ^ d * eval v f := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hf.degree_eq_sum_deg_support hm]
  ring

lemma point0_eq_of_le (v w : Fin 5 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hle : (point0 v hv).asHomogeneousIdeal ≤ (point0 w hw).asHomogeneousIdeal) :
    point0 v hv = point0 w hw := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hd (j : Fin 5) : w j = (w i / v i) * v j := by
    let f : R := X j - C (v j / v i) * X i
    have hf : f.IsHomogeneous 1 :=
      (isHomogeneous_X ℂ j).sub ((isHomogeneous_X ℂ i).C_mul _)
    have hz : eval v f = 0 := by simp [f, hi]
    have hm : f ∈ (point0 w hw).asHomogeneousIdeal :=
      hle ((point0_mem v hv hf).mpr hz)
    have hh := (point0_mem w hw hf).mp hm
    simp only [f, map_sub, map_mul, eval_X, eval_C, sub_eq_zero] at hh
    conv_lhs => rw [hh]
    ring
  have hscale : w = (w i / v i) • v := funext hd
  apply ProjectiveSpectrum.ext
  apply le_antisymm hle
  intro f hf
  change ray v f = 0
  have hfw : ray w f = 0 := hf
  ext d
  rw [Polynomial.coeff_zero, ray_coeff]
  have hh := ray_coeff w f d
  rw [hfw, Polynomial.coeff_zero, hscale,
    homogeneous_eval_scale (homogeneousComponent_isHomogeneous d f)] at hh
  have hwi : w i / v i ≠ 0 := by
    intro he
    apply hw
    simpa [he] using hscale
  exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hwi)

lemma point0_closed (v : Fin 5 → ℂ) (hv : v ≠ 0) : IsClosed ({point0 v hv} : Set P₀) := by
  rw [← closure_eq_iff_isClosed]
  apply subset_antisymm _ subset_closure
  intro p hp
  have hle : (point0 v hv).asHomogeneousIdeal ≤ p.asHomogeneousIdeal :=
    (ProjectiveSpectrum.le_iff_mem_closure grading _ _).mpr hp
  obtain ⟨w, hw, h⟩ := exists_specialization p
  have he := point0_eq_of_le v w hv hw (hle.trans h)
  rw [← he] at h
  exact Set.mem_singleton_iff.mpr (ProjectiveSpectrum.ext (le_antisymm h hle))

noncomputable def point (v : Fin 5 → ℂ) (hv : v ≠ 0) : P := ⟨point0 v hv, point0_closed v hv⟩

lemma exists_rep (p : P) : ∃ (v : Fin 5 → ℂ) (hv : v ≠ 0), point v hv = p := by
  obtain ⟨v, hv, h⟩ := exists_specialization p.val
  have he : point0 v hv ∈ closure ({p.val} : Set P₀) :=
    (ProjectiveSpectrum.le_iff_mem_closure grading _ _).mp h
  rw [p.property.closure_eq] at he
  exact ⟨v, hv, Subtype.ext (Set.mem_singleton_iff.mp he)⟩

noncomputable def rep (p : P) : Fin 5 → ℂ := (exists_rep p).choose

lemma rep_mem (p : P) {f : R} {d : ℕ} (hf : f.IsHomogeneous d) :
    f ∈ p.val.asHomogeneousIdeal ↔ eval (rep p) f = 0 := by
  obtain ⟨hn, he⟩ := (exists_rep p).choose_spec
  have h : point (rep p) hn = p := he
  conv_lhs => rw [← h]
  exact point0_mem (rep p) hn hf

noncomputable def toPrime (p : P₀) : PrimeSpectrum R := ⟨p.asHomogeneousIdeal.toIdeal, p.isPrime⟩

instance : NoetherianSpace P₀ := by
  apply Topology.IsInducing.noetherianSpace (i := toPrime)
  constructor
  apply TopologicalSpace.ext_iff_isClosed.mpr
  intro s
  rw [isClosed_induced_iff, ProjectiveSpectrum.isClosed_iff_zeroLocus]
  constructor
  · rintro ⟨I,rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus I, PrimeSpectrum.isClosed_zeroLocus _, rfl⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨I,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus t).mp ht
    exact ⟨I,rfl⟩

instance : NoetherianSpace P := Topology.IsInducing.subtypeVal.noetherianSpace

instance : T1Space P := ⟨fun p => by
  convert p.property.preimage (Topology.IsInducing.subtypeVal.continuous : Continuous (Subtype.val : P → P₀)) using 1
  ext x
  simp [Subtype.ext_iff]⟩

lemma subset_fiber_of_finite_cover {Y I : Type*} [TopologicalSpace Y]
    (f : Y → I) (hf : ∀ i, IsClosed (f ⁻¹' {i})) {S : Set Y} (hs : IsPreconnected S)
    (D : Finset I) (hc : S ⊆ ⋃ i ∈ D, f ⁻¹' {i}) (hne : S.Nonempty) :
    ∃ i, S ⊆ f ⁻¹' {i} := by
  classical
  induction D using Finset.induction_on with
  | empty => simpa using hne.ne_empty (subset_empty_iff.mp (by simpa using hc))
  | insert a D ha ih =>
    let A := f ⁻¹' {a}
    let B := ⋃ i ∈ D, f ⁻¹' {i}
    have hB : IsClosed B := isClosed_biUnion_finset fun i _ => hf i
    have hc' : S ⊆ A ∪ B := by simpa [A, B, Finset.set_biUnion_insert] using hc
    by_cases hA : (S ∩ A).Nonempty
    · use a
      intro x hx
      rcases hc' hx with h | h
      · exact h
      obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.mp hs A B (hf a) hB hc' hA ⟨x, hx, h⟩
      obtain ⟨i, hi, hzi⟩ : ∃ i ∈ D, f z = i := by simpa [B] using hzB
      have hza : f z = a := hzA
      exact (ha (hza.symm.trans hzi ▸ hi)).elim
    · apply ih (fun x hx => (hc' hx).resolve_left (fun h => hA ⟨x, hx, h⟩))

lemma connected_remove_fiber {Y I : Type*} [TopologicalSpace Y] [NoetherianSpace Y]
    [PreconnectedSpace Y] (f : Y → I) (hf : ∀ i, IsClosed (f ⁻¹' {i}))
    (hne : ∃ x y, f x ≠ f y) :
    ∃ x, IsPreconnected {y | f y ≠ f x} ∧ Dense {y | f y ≠ f x} := by
  classical
  obtain ⟨D, hD, hd, hi₀, hu⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible
    (s := (univ : Set Y)) isClosed_univ
  let J := ↥D
  let : Fintype J := hD.fintype
  have hi (i : J) : IsIrreducible (i.val : Set Y) := hi₀ _ i.property
  choose w hw using fun i j : J => fun (h : (i.val ∩ j.val).Nonempty) => h
  let pick (i j : J) : Y := if h : (i.val ∩ j.val).Nonempty then w i j h else hne.choose
  let A : Finset I := Finset.univ.image (fun ij : J × J => f (pick ij.1 ij.2))
  have hex : ∃ x, f x ∉ A := by
    by_contra! h
    have hcover : (univ : Set Y) ⊆ ⋃ i ∈ A, f ⁻¹' {i} := by
      intro x _
      simp [h x]
    obtain ⟨i, hi⟩ := subset_fiber_of_finite_cover f hf isPreconnected_univ A hcover
      ⟨hne.choose, trivial⟩
    obtain ⟨x,y,hxy⟩ := hne
    exact hxy ((hi (mem_univ x) : f x = i).trans (hi (mem_univ y) : f y = i).symm)
  obtain ⟨x, hx⟩ := hex
  let U := {y | f y ≠ f x}
  have ho : IsOpen U := (hf (f x)).isOpen_compl
  have hp (i j : J) (h : (i.val ∩ j.val).Nonempty) : pick i j ∈ (i.val ∩ j.val) ∩ U := by
    refine ⟨by simpa [pick, h] using hw i j h, ?_⟩
    intro he
    apply hx
    rw [← he]
    exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩
  have hU (i : J) : (i.val ∩ U).Nonempty := by
    have hh : (i.val ∩ i.val).Nonempty := by simpa using (hi i).nonempty
    exact ⟨pick i i, (hp i i hh).1.1, (hp i i hh).2⟩
  have hdense (i : J) : i.val ⊆ closure (i.val ∩ U) :=
    subset_closure_inter_of_isPreirreducible_of_isOpen (hi i).2 ho (hU i)
  have hcomp (z : Y) : ∃ i : J, z ∈ i.val := by
    have hz : z ∈ ⋃₀ D := by rw [← hu]; trivial
    obtain ⟨i, hmi, hzi⟩ := Set.mem_sUnion.mp hz
    exact ⟨⟨i,hmi⟩, hzi⟩
  refine ⟨x, ?_, ?_⟩
  · apply isPreconnected_closed_iff.mpr
    intro B C hb hc hcover hB hC
    by_contra hn
    have hor (i : J) : i.val ⊆ B ∨ i.val ⊆ C := by
      apply isPreirreducible_iff_isClosed_union_isClosed.mp (hi i).2 B C hb hc
      exact (hdense i).trans (closure_minimal (fun _ hz => hcover hz.2) (hb.union hc))
    let L := ⋃ i : {i : J // i.val ⊆ B}, i.val.val
    let M := ⋃ i : {i : J // i.val ⊆ C}, i.val.val
    have hL : IsClosed L := isClosed_iUnion_of_finite (fun i => hd _ i.val.property)
    have hM : IsClosed M := isClosed_iUnion_of_finite (fun i => hd _ i.val.property)
    have hcov : (univ : Set Y) ⊆ L ∪ M := by
      intro z _
      obtain ⟨i, hzi⟩ := hcomp z
      exact (hor i).elim (fun h => Or.inl (mem_iUnion.mpr ⟨⟨i,h⟩,hzi⟩))
        (fun h => Or.inr (mem_iUnion.mpr ⟨⟨i,h⟩,hzi⟩))
    have hl : (univ ∩ L).Nonempty := by
      obtain ⟨z,huz,hbz⟩ := hB
      obtain ⟨i,hzi⟩ := hcomp z
      have hb' := (hor i).resolve_right (fun h => hn ⟨z,huz,hbz,h hzi⟩)
      exact ⟨z,trivial,mem_iUnion.mpr ⟨⟨i,hb'⟩,hzi⟩⟩
    have hm : (univ ∩ M).Nonempty := by
      obtain ⟨z,huz,hcz⟩ := hC
      obtain ⟨i,hzi⟩ := hcomp z
      have hc' := (hor i).resolve_left (fun h => hn ⟨z,huz,h hzi,hcz⟩)
      exact ⟨z,trivial,mem_iUnion.mpr ⟨⟨i,hc'⟩,hzi⟩⟩
    obtain ⟨z,-,hzL,hzM⟩ := isPreconnected_closed_iff.mp isPreconnected_univ L M hL hM hcov hl hm
    obtain ⟨i, hiz⟩ := mem_iUnion.mp hzL
    obtain ⟨j, hjz⟩ := mem_iUnion.mp hzM
    have h := hp i.val j.val ⟨z,hiz,hjz⟩
    exact hn ⟨pick i.val j.val,h.2,i.property h.1.1,j.property h.1.2⟩
  · intro z
    obtain ⟨i, hi'⟩ := hcomp z
    exact closure_mono inter_subset_right (hdense i hi')

instance (d : ℕ) : FiniteDimensional ℂ (grading d) :=
  Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg _ _ d)

lemma fin_sub {V : Submodule ℂ R} {d : ℕ} (hV : V ≤ grading d) : FiniteDimensional ℂ V :=
  FiniteDimensional.of_injective (Submodule.inclusion hV) (Submodule.inclusion_injective hV)

lemma square_le {V : Submodule ℂ R} (hV : V ≤ grading 1) : V * V ≤ grading 2 :=
  Submodule.mul_le.mpr fun _ ha _ hb => (hV ha : IsHomogeneous _ 1).mul (hV hb)

lemma basis_combo {W : Submodule ℂ R} {n : ℕ} (b : Basis (Fin n) ℂ W) {f : R}
    (hf : f ∈ W * W) : ∃ u : Fin n → W, f = ∑ j, (u j : R) * b j := by
  classical
  let L : (Fin n → W) →ₗ[ℂ] R :=
    { toFun := fun u => ∑ j, (u j : R) * b j
      map_add' := by intro u v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c u; simp [Pi.smul_apply, Finset.smul_sum] }
  have hd : W * W ≤ LinearMap.range L := by
    apply Submodule.mul_le.mpr
    intro x hx y hy
    use fun j => (b.repr ⟨y,hy⟩ j) • (⟨x,hx⟩ : W)
    change ∑ j, (b.repr ⟨y, hy⟩ j • x) * (b j : R) = x * y
    simp only [smul_mul_assoc, ← mul_smul_comm (x := x)]
    rw [← Finset.mul_sum]
    congr 1
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨y,hy⟩)
  obtain ⟨u,hu⟩ := hd hf
  exact ⟨u,hu.symm⟩

lemma det_hom {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (hm : ∀ i j, (M i j).IsHomogeneous 1) : M.det.IsHomogeneous n := by
  classical
  rw [Matrix.det_apply]
  apply IsHomogeneous.sum
  intro σ hσ
  have h : (∏ i : Fin n, M (σ i) i).IsHomogeneous (∑ _i : Fin n, (1 : ℕ)) :=
    IsHomogeneous.prod _ _ _ (fun i _ => hm _ _)
  have h' : (∏ i : Fin n, M (σ i) i).IsHomogeneous n := by simpa using h
  change ((_ : ℤ) • ∏ i : Fin n, M (σ i) i) ∈ grading n
  exact (grading n).toAddSubgroup.zsmul_mem h' _

noncomputable def Ev {S : Set P} : R →ₐ[ℂ] (S → ℂ) := Pi.algHom ℂ (fun _ : S => ℂ) fun x => aeval (rep x.val)
@[simp] lemma Ev_apply {S : Set P} (f : R) (x : S) : Ev f x = eval (rep x.val) f := by rfl
noncomputable def oneEv (x : P) : R →ₗ[ℂ] ℂ := (aeval (rep x)).toLinearMap
noncomputable def vanAt (V : Submodule ℂ R) (x : P) := V ⊓ LinearMap.ker (oneEv x)
noncomputable def sqImage (S : Set P) (V : Submodule ℂ R) := Submodule.map (Ev (S := S)).toLinearMap (V * V)

lemma rk_vanAt {V : Submodule ℂ R} [FiniteDimensional ℂ V] {x : P}
    (ha : ∃ a ∈ V, eval (rep x) a ≠ 0) :
    finrank ℂ (vanAt V x) + 1 = finrank ℂ V := by
  let l := (oneEv x).domRestrict V
  have hne : l ≠ 0 := by
    obtain ⟨a, hV, hn⟩ := ha
    intro h
    exact hn (congrFun (congrArg (fun g : V →ₗ[ℂ] ℂ => ⇑g) h) ⟨a,hV⟩)
  have hsur : Function.Surjective l := LinearMap.surjective_of_ne_zero hne
  have heq : finrank ℂ l.ker = finrank ℂ (vanAt V x) := by
    let e : l.ker ≃ₗ[ℂ] vanAt V x :=
      { toFun := fun a => ⟨a.val.val, a.val.property, a.property⟩
        invFun := fun a => ⟨⟨a.val,a.property.1⟩,a.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have h := l.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_self, heq] at h
  omega

lemma mat_increment {S : Set P} {x : S} {W : Submodule ℂ R}
    (hW : W ≤ grading 1) [FiniteDimensional ℂ W] {a : R} (ha : a.IsHomogeneous 1)
    (hax : eval (rep x.val) a ≠ 0) (hwx : ∀ w ∈ W, eval (rep x.val) w = 0)
    (hd : Dense ({y : S | ∃ w ∈ W, eval (rep y.val) w ≠ 0} : Set S)) :
    ∃ w ∈ W, Ev (S := S) (a*w) ∉ sqImage S W := by
  classical
  by_contra! hn
  let n := finrank ℂ W
  let b : Basis (Fin n) ℂ W := Module.finBasis ℂ W
  have hbb (i : Fin n) : ∃ u : Fin n → W, Ev (S := S) (a * (b i : R)) =
      Ev (S := S) (∑ j, (u j : R) * b j) := by
    obtain ⟨f,hf,he⟩ := hn (b i) (b i).property
    obtain ⟨u,hu⟩ := basis_combo b hf
    exact ⟨u, by rw [← hu]; exact he.symm⟩
  choose u hu using hbb
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => (if i = j then a else 0) - (u i j : R)
  have hm : M.det.IsHomogeneous n := by
    apply det_hom
    intro i j
    change ((if i = j then a else 0) - (u i j : R)).IsHomogeneous 1
    split_ifs
    · exact ha.sub (hW (u i j).property)
    · exact (show (0 : R).IsHomogeneous 1 from (grading 1).zero_mem).sub (hW (u i j).property)
  let A (y : S) := (eval (rep y.val)).mapMatrix M
  have hA (y : S) (i j : Fin n) : A y i j =
      (if i = j then eval (rep y.val) a else 0) - eval (rep y.val) (u i j) := by
    change eval (rep y.val) ((if i = j then a else 0) - (u i j : R)) = _
    split_ifs <;> simp
  have hmul (y : S) : (A y).mulVec (fun i => eval (rep y.val) (b i)) = 0 := by
    ext i
    have hh := congrFun (hu i) y
    simp only [Ev_apply, map_mul, map_sum] at hh
    simp only [Matrix.mulVec, dotProduct, hA, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    rw [← hh]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      simp [Ne.symm hji]
    · simp
  let D : Set S := Subtype.val ⁻¹' Vzero {M.det}
  have hD : IsClosed D := ((ProjectiveSpectrum.isClosed_zeroLocus grading {M.det}).preimage
    Topology.IsInducing.subtypeVal.continuous).preimage Topology.IsInducing.subtypeVal.continuous
  have hDz (y : S) : y ∈ D ↔ (A y).det = 0 := by
    change ({M.det} : Set R) ⊆ ↑y.val.val.asHomogeneousIdeal ↔ _
    rw [singleton_subset_iff]
    change M.det ∈ y.val.val.asHomogeneousIdeal ↔ _
    rw [rep_mem y.val hm, RingHom.map_det]
  have hsub : ({y : S | ∃ w ∈ W, eval (rep y.val) w ≠ 0} : Set S) ⊆ D := by
    intro y hy
    obtain ⟨w, hw, hnw⟩ := hy
    apply (hDz y).mpr
    by_contra hdet
    have hz := Matrix.eq_zero_of_mulVec_eq_zero hdet (hmul y)
    apply hnw
    have he := congrArg Subtype.val (b.sum_repr ⟨w,hw⟩)
    change (↑(∑ i, b.repr ⟨w,hw⟩ i • b i) : R) = w at he
    rw [← he]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    change (aeval (rep y.val)) (_ • (b i : R)) = _
    rw [map_smul]
    change _ • (eval (rep y.val)) (b i) = _
    rw [congrFun hz i, Pi.zero_apply, smul_zero]
  have hx : x ∈ D := closure_minimal hsub hD (hd x)
  have hdiag : A x = Matrix.diagonal (fun _ => eval (rep x.val) a) := by
    ext i j
    rw [hA, hwx _ (u i j).property, sub_zero]
    by_cases hij : i = j <;> simp [hij]
  exact (Finset.prod_ne_zero_iff.mpr (fun _ _ => hax)) (by simpa only [hdiag, Matrix.det_diagonal] using (hDz x).mp hx)

lemma sq_zero_at {S : Set P} {x : S} {W : Submodule ℂ R}
    (hx : ∀ w ∈ W, eval (rep x.val) w = 0) {f : S → ℂ} (hf : f ∈ sqImage S W) : f x = 0 := by
  obtain ⟨g,hg,rfl⟩ := hf
  have h : W * W ≤ LinearMap.ker (oneEv x.val) := by
    apply Submodule.mul_le.mpr
    intro a ha b hb
    change eval (rep x.val) (a*b) = 0
    rw [map_mul, hx _ ha, zero_mul]
  exact h hg

lemma rank_inc {S : Set P} {x : S} {V W : Submodule ℂ R} (hV : V ≤ grading 1)
    (hWV : W ≤ V) {a w : R} (ha : a ∈ V) (hw : w ∈ W) (hax : eval (rep x.val) a ≠ 0)
    (hx : ∀ w ∈ W, eval (rep x.val) w = 0)
    (hw' : Ev (S := S) (a*w) ∉ sqImage S W) :
    finrank ℂ (sqImage S W) + 2 ≤ finrank ℂ (sqImage S V) := by
  let : FiniteDimensional ℂ (V * V : Submodule ℂ R) := fin_sub (square_le hV)
  let : FiniteDimensional ℂ (sqImage S V) := inferInstanceAs (FiniteDimensional ℂ (Submodule.map (Ev (S := S)).toLinearMap (V * V)))
  let U : Submodule ℂ (S → ℂ) := sqImage S V ⊓ LinearMap.ker (LinearMap.proj x)
  have hU : U ≤ sqImage S V := inf_le_left
  let : FiniteDimensional ℂ U := FiniteDimensional.of_injective (Submodule.inclusion hU) (Submodule.inclusion_injective hU)
  have hle : sqImage S W ≤ U := by
    intro f hf
    have hprod : W * W ≤ V * V := Submodule.mul_le.mpr fun _ h₁ _ h₂ => Submodule.mul_mem_mul (hWV h₁) (hWV h₂)
    exact ⟨Submodule.map_mono hprod hf, sq_zero_at hx hf⟩
  have hlt : sqImage S W < U := lt_of_le_not_ge hle fun h => hw' (h (show Ev (S := S) (a*w) ∈ U from
    ⟨⟨a*w, Submodule.mul_mem_mul ha (hWV hw), rfl⟩, by change eval (rep x.val) (a*w) = 0; simp [hx w hw]⟩))
  have hlt' : U < sqImage S V := lt_of_le_not_ge hU fun h => by
    have hh := h (show Ev (S := S) (a*a) ∈ sqImage S V from ⟨_, Submodule.mul_mem_mul ha ha, rfl⟩)
    have h0 : eval (rep x.val) (a*a) = 0 := hh.2
    exact mul_ne_zero hax hax (by simpa using h0)
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt'
  omega

lemma rank_res {S T : Set P} (hTS : T ⊆ S) (W : Submodule ℂ R)
    (hv : ∀ x : S, x.val ∉ T → ∀ w ∈ W, eval (rep x.val) w = 0) :
    finrank ℂ (sqImage S W) = finrank ℂ (sqImage T W) := by
  let L : (S → ℂ) →ₗ[ℂ] (T → ℂ) :=
    { toFun := fun f x => f ⟨x.val, hTS x.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : Submodule.map L (sqImage S W) = sqImage T W := by
    ext f
    constructor
    · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨g,hg,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨Ev g,⟨g,hg,rfl⟩,rfl⟩
  let l := L.domRestrict (sqImage S W)
  have hi : Function.Injective l := by
    intro f g h
    apply Subtype.ext
    funext x
    by_cases hx : x.val ∈ T
    · exact congrFun h ⟨x.val,hx⟩
    · exact (sq_zero_at (hv x hx) f.property).trans (sq_zero_at (hv x hx) g.property).symm
  have he := (LinearEquiv.ofInjective l hi).finrank_eq
  rwa [LinearMap.range_domRestrict, hr] at he

lemma ker_fiber {S : Set P} {V : Submodule ℂ R} (hV : V ≤ grading 1)
    (rk : ∀ p ∈ S, finrank ℂ (vanAt V p) + 1 = finrank ℂ V) (x y : S) :
    vanAt V y.val = vanAt V x.val ↔ ∀ w ∈ vanAt V x.val, eval (rep y.val) w = 0 := by
  constructor
  · intro eq w hw
    have hwy : w ∈ vanAt V y.val := eq.symm ▸ hw
    exact hwy.2
  · intro hyn
    have hy : vanAt V x.val ≤ vanAt V y.val := fun w hw => ⟨hw.1, hyn w hw⟩
    symm
    by_contra hn
    let : FiniteDimensional ℂ (vanAt V y.val) := fin_sub (inf_le_left.trans hV)
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hy hn)
    have hxrk := rk x.val x.property
    have hyrk := rk y.val y.property
    omega

lemma van_closed {V : Submodule ℂ R} (hV : V ≤ grading 1) {S : Set P}
    (rk : ∀ p ∈ S, finrank ℂ (vanAt V p) + 1 = finrank ℂ V)
    (J : Submodule ℂ R) : IsClosed ((fun x : S => vanAt V x.val) ⁻¹' {J}) := by
  by_cases h : ((fun x : S => vanAt V x.val) ⁻¹' {J}).Nonempty
  · obtain ⟨x,hx⟩ := h
    have he : vanAt V x.val = J := hx
    rw [← he]
    let W := vanAt V x.val
    have hz : (fun x : S => vanAt V x.val) ⁻¹' {W} = Subtype.val ⁻¹' Vzero (W : Set R) := by
      ext y
      change vanAt V y.val = W ↔ ∀ w ∈ W, w ∈ y.val.val.asHomogeneousIdeal
      rw [ker_fiber hV rk x y]
      exact forall_congr' fun w => forall_congr' fun hw => (rep_mem y.val (hV hw.1)).symm
    change IsClosed ((fun x : S => vanAt V x.val) ⁻¹' {W})
    rw [hz]
    exact ((ProjectiveSpectrum.isClosed_zeroLocus grading _).preimage Topology.IsInducing.subtypeVal.continuous).preimage Topology.IsInducing.subtypeVal.continuous
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact isClosed_empty

lemma upper_rank
    (n : ℕ) (S : Set P) (V : Submodule ℂ R) (hV : V ≤ grading 1) (hn : finrank ℂ V = n)
    (hs : IsConnected S) (hb : ∀ p ∈ S, ∃ a ∈ V, eval (rep p) a ≠ 0)
    (hnd : ∀ a ∈ V, (∀ p ∈ S, eval (rep p) a = 0) → a = 0) :
    2 * n ≤ finrank ℂ (sqImage S V) + 1 := by
  classical
  induction n generalizing S V with
  | zero => omega
  | succ n ih =>
    let : FiniteDimensional ℂ V := fin_sub hV
    let : FiniteDimensional ℂ (V * V : Submodule ℂ R) := fin_sub (square_le hV)
    let : FiniteDimensional ℂ (sqImage S V) := inferInstanceAs (FiniteDimensional ℂ (Submodule.map (Ev (S := S)).toLinearMap (V * V)))
    obtain ⟨p,hp⟩ := hs.nonempty
    obtain ⟨c,hc,hcp⟩ := hb p hp
    by_cases h0 : n = 0
    · suffices 0 < finrank ℂ (sqImage S V) by omega
      apply Module.finrank_pos_iff.mpr
      refine ⟨⟨Ev (c*c), ⟨c*c, Submodule.mul_mem_mul hc hc, rfl⟩⟩, 0, ?_⟩
      intro he
      have he' := congrFun (congrArg Subtype.val he) ⟨p,hp⟩
      exact mul_ne_zero hcp hcp (by simpa using he')
    let f := fun x : S => vanAt V x.val
    have rk (q : P) (hq : q ∈ S) := rk_vanAt (hb q hq)
    have hfr (x : S) : finrank ℂ (f x) = n := by
      have h := rk x.val x.property
      change finrank ℂ (f x) + 1 = finrank ℂ V at h
      omega
    have hne : ∃ x y : S, f x ≠ f y := by
      by_contra! h
      let z : S := ⟨p,hp⟩
      have hz : f z = ⊥ := by
        apply le_antisymm _ bot_le
        intro w hw
        change w = 0
        apply hnd w hw.1
        intro q hq
        have hh : w ∈ f ⟨q,hq⟩ := h z ⟨q,hq⟩ ▸ hw
        exact hh.2
      have hz' := hfr z
      rw [hz, finrank_bot] at hz'
      omega
    let : PreconnectedSpace S := Subtype.preconnectedSpace hs.2
    let : NoetherianSpace S := Topology.IsInducing.subtypeVal.noetherianSpace
    obtain ⟨x,hu,hdu⟩ := connected_remove_fiber f (van_closed hV rk) hne
    let W := f x
    have hWV : W ≤ V := inf_le_left
    have hW := hWV.trans hV
    let : FiniteDimensional ℂ W := fin_sub hW
    have hker (y : S) : f y = W ↔ ∀ w ∈ W, eval (rep y.val) w = 0 := ker_fiber hV rk x y
    let U : Set S := {y | f y ≠ W}
    let T : Set P := Subtype.val '' U
    have hTS : T ⊆ S := by rintro _ ⟨y,_,rfl⟩; exact y.property
    let : Nonempty S := ⟨⟨p,hp⟩⟩
    have hT : IsConnected T := ⟨hdu.nonempty.image _, hu.image _ Topology.IsInducing.subtypeVal.continuous.continuousOn⟩
    have hzero (y : S) (hy : y.val ∉ T) : ∀ w ∈ W, eval (rep y.val) w = 0 := by
      apply (hker y).mp
      by_contra hn
      exact hy ⟨y,hn,rfl⟩
    have hbT : ∀ p ∈ T, ∃ a ∈ W, eval (rep p) a ≠ 0 := by
      rintro p ⟨y,hy,rfl⟩
      by_contra! hn
      exact hy ((hker y).mpr hn)
    have hndT : ∀ w ∈ W, (∀ p ∈ T, eval (rep p) w = 0) → w = 0 := by
      intro w hw h
      apply hnd w (hWV hw)
      intro p hp
      by_cases ht : p ∈ T
      · exact h p ht
      · exact hzero ⟨p,hp⟩ ht w hw
    have h₁ := ih T W hW (hfr x) hT hbT hndT
    rw [← rank_res hTS W hzero] at h₁
    obtain ⟨a,ha,hax⟩ := hb x.val x.property
    have hd : Dense ({y : S | ∃ w ∈ W, eval (rep y.val) w ≠ 0} : Set S) := by
      apply hdu.mono
      intro y hy
      change ∃ w ∈ W, eval (rep y.val) w ≠ 0
      by_contra! hn
      exact hy ((hker y).mpr hn)
    have hwx : ∀ w ∈ W, eval (rep x.val) w = 0 := (hker x).mp rfl
    obtain ⟨w,hw,hwe⟩ := mat_increment hW (hV ha) hax hwx hd
    have h₂ := rank_inc hV hWV ha hw hax hwx hwe
    omega

lemma X_indep : LinearIndependent ℂ (X : Fin 5 → R) := by
  exact (MvPolynomial.basisMonomials (Fin 5) ℂ).linearIndependent.comp _ (Finsupp.single_left_injective one_ne_zero)

lemma dim1 : finrank ℂ (grading 1) = 5 := by
  change finrank ℂ (homogeneousSubmodule (Fin 5) ℂ 1) = 5
  rw [homogeneousSubmodule_one_eq_span_X, finrank_span_eq_card X_indep, Fintype.card_fin]

abbrev QIdx := {p : Fin 5 × Fin 5 // p.1 ≤ p.2}
noncomputable def exp2 (p : QIdx) : Fin 5 →₀ ℕ := Finsupp.single p.val.1 1 + Finsupp.single p.val.2 1

lemma deg2 (m : Fin 5 →₀ ℕ) (hm : m.degree = 2) : ∃ p : QIdx, exp2 p = m := by
  obtain ⟨g,hgm,hg⟩ := Finsupp.exists_le_degree_eq m 1 (by omega)
  have he : g + (m-g) = m := add_tsub_cancel_of_le hgm
  have hd := congrArg (fun h : Fin 5 →₀ ℕ => h.degree) he
  change Finsupp.degree (g + (m-g)) = _ at hd
  rw [map_add, hg, hm] at hd
  have h' : (m-g).degree = 1 := by omega
  obtain ⟨i,hi⟩ := (show g ∈ Set.range (fun i => Finsupp.single i 1) by
    rw [Finsupp.range_single_one]; exact hg)
  obtain ⟨j,hj⟩ := (show m-g ∈ Set.range (fun i => Finsupp.single i 1) by
    rw [Finsupp.range_single_one]; exact h')
  by_cases hij : i ≤ j
  · exact ⟨⟨(i,j),hij⟩, by simpa only [exp2,hi,hj] using he⟩
  · exact ⟨⟨(j,i),(le_of_not_ge hij)⟩, by simpa only [exp2,hi,hj,add_comm] using he⟩

lemma dim2 : finrank ℂ (grading 2) ≤ 15 := by
  let v : QIdx → R := fun p => monomial (exp2 p) 1
  have h : grading 2 = Submodule.span ℂ (range v) := by
    apply le_antisymm
    · intro f hf
      have h' : f.IsHomogeneous 2 := hf
      suffices homogeneousComponent 2 f ∈ Submodule.span ℂ (range v) by rwa [homogeneousComponent_eq_self h'] at this
      rw [homogeneousComponent_apply]
      apply Submodule.sum_mem
      intro m hm
      obtain ⟨p,hp⟩ := deg2 m (Finset.mem_filter.mp hm).2
      rw [← hp]
      have hv : v p ∈ Submodule.span ℂ (range v) := Submodule.subset_span (mem_range_self p)
      have hq : (monomial (exp2 p)) (coeff (exp2 p) f) = coeff (exp2 p) f • v p := by
        dsimp [v]
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hq]
      exact Submodule.smul_mem _ _ hv
    · apply Submodule.span_le.mpr
      rintro _ ⟨p,rfl⟩
      exact isHomogeneous_monomial _ (by simp [exp2])
  rw [h]
  have b := finrank_range_le_card (R := ℂ) v
  have e : Fintype.card QIdx = 15 := by decide
  rwa [e] at b

lemma upper {k : ℕ} (hk : Admissible k) : k ≤ 6 := by
  classical
  obtain ⟨Q,hQi,hQh,x,hx,hd,hC⟩ := hk
  let Z := Vzero (range Q)
  let S := connectedComponentIn Z x
  have hnd : ∀ a ∈ grading 1, (∀ p ∈ S, eval (rep p) a = 0) → a = 0 := by
    intro a ha h
    by_contra hn
    apply hC a ha hn
    intro p hp
    show ({a} : Set R) ⊆ ↑p.val.asHomogeneousIdeal
    intro b hb
    obtain rfl := mem_singleton_iff.mp hb
    exact (rep_mem p ha).mpr (h p hp)
  have hb : ∀ p ∈ S, ∃ a ∈ grading 1, eval (rep p) a ≠ 0 := by
    intro p _
    obtain ⟨i,hi⟩ := var_not_mem p.val
    exact ⟨X i, isHomogeneous_X ℂ i, fun h => hi ((rep_mem p (isHomogeneous_X ℂ i)).mpr h)⟩
  have hs := (isConnected_connectedComponentIn_iff (F := Z) (x := x)).mpr hx
  have hr := upper_rank 5 S (grading 1) le_rfl dim1 hs hb hnd
  have hprod : grading 1 * grading 1 = grading 2 := by
    simpa only [pow_two] using (homogeneousSubmodule_one_pow (σ := Fin 5) ℂ 2)
  let l := (Ev (S := S)).toLinearMap.domRestrict (grading 2)
  have hl : finrank ℂ l.range = finrank ℂ (sqImage S (grading 1)) := by
    change finrank ℂ ((Ev (S := S)).toLinearMap.domRestrict (grading 2)).range = _
    rw [LinearMap.range_domRestrict, sqImage, hprod]
  let q (i : Fin k) : l.ker := ⟨⟨Q i, hQh i⟩, by
    change Ev (S := S) (Q i) = 0
    funext p
    have hp := connectedComponentIn_subset Z x p.property
    exact (rep_mem p.val (hQh i)).mp (hp (mem_range_self i))⟩
  have hqi : LinearIndependent ℂ q := by
    let inc := (grading 2).subtype.comp l.ker.subtype
    apply LinearIndependent.of_comp (f := inc)
    exact hQi
  have hkc := hqi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hkc
  have hn := l.finrank_range_add_finrank_ker
  rw [hl] at hn
  change finrank ℂ (sqImage S (grading 1)) + finrank ℂ l.ker = finrank ℂ (grading 2) at hn
  have h15 := dim2
  omega

section
variable (mkP : (v : Fin 5 → ℂ) → v ≠ 0 → P)

noncomputable def lineV (i : Fin 4) (t : ℂ) (j : Fin 5) : ℂ :=
  if j = 0 then 1 else if j = i.succ then t else 0

lemma lineV_ne (i : Fin 4) (t : ℂ) : lineV i t ≠ 0 := by
  intro h
  have hh := congrFun h 0
  simp [lineV] at hh

noncomputable def lineP (i : Fin 4) (t : ℂ) : P := mkP (lineV i t) (lineV_ne i t)

noncomputable def lineHom (i : Fin 4) : R →+* Polynomial ℂ := eval₂Hom Polynomial.C
  (fun j : Fin 5 => if j = 0 then 1 else if j = i.succ then Polynomial.X else 0)

lemma line_eval (i : Fin 4) (f : R) (t : ℂ) :
    (eval (lineV i t)) f = (lineHom i f).eval t := by
  change eval (lineV i t) f = ((Polynomial.evalRingHom t).comp (lineHom i)) f
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [lineHom]
  · intro j
    change eval (lineV i t) (X j) = (Polynomial.evalRingHom t) (lineHom i (X j))
    rw [eval_X]
    have he : lineHom i (X j) = if j = 0 then 1 else if j = i.succ then Polynomial.X else 0 := by
      simp [lineHom]
    rw [he]
    unfold lineV
    split_ifs <;> simp

lemma line_irred (lineP_mem : ∀ (i : Fin 4) (t : ℂ) {f : R} {d : ℕ}, f.IsHomogeneous d →
    (f ∈ (lineP mkP i t).val.asHomogeneousIdeal ↔ eval (lineV i t) f = 0))
    (i : Fin 4) : IsIrreducible (range (lineP mkP i)) := by
  classical
  refine ⟨range_nonempty _, ?_⟩
  apply isPreirreducible_iff_isClosed_union_isClosed.mpr
  intro U V hU hV hcov
  by_contra! hn
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := not_subset.mp hn.1
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := not_subset.mp hn.2
  obtain ⟨U', hU', rfl⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hU
  obtain ⟨V', hV', rfl⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hV
  obtain ⟨I, rfl⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus grading U').mp hU'
  obtain ⟨J, rfl⟩ := (ProjectiveSpectrum.isClosed_iff_zeroLocus grading V').mp hV'
  change ¬ I ⊆ ↑(lineP mkP i s).val.asHomogeneousIdeal at hs
  change ¬ J ⊆ ↑(lineP mkP i t).val.asHomogeneousIdeal at ht
  obtain ⟨f, hfI, hfs⟩ := not_subset.mp hs
  obtain ⟨g, hgJ, hgt⟩ := not_subset.mp ht
  obtain ⟨d, hd⟩ : ∃ d, homogeneousComponent d f ∉ (lineP mkP i s).val.asHomogeneousIdeal := by
    by_contra! h
    apply hfs
    exact (mem_iff_homogeneousComponent_mem (lineP mkP i s).val.asHomogeneousIdeal.isHomogeneous f).mpr h
  obtain ⟨e, he⟩ : ∃ e, homogeneousComponent e g ∉ (lineP mkP i t).val.asHomogeneousIdeal := by
    by_contra! h
    apply hgt
    exact (mem_iff_homogeneousComponent_mem (lineP mkP i t).val.asHomogeneousIdeal.isHomogeneous g).mpr h
  let F := homogeneousComponent d f
  let G := homogeneousComponent e g
  have hF : F.IsHomogeneous d := homogeneousComponent_isHomogeneous _ _
  have hG : G.IsHomogeneous e := homogeneousComponent_isHomogeneous _ _
  have hnF : eval (lineV i s) F ≠ 0 := fun h => hd ((lineP_mem i s hF).mpr h)
  have hnG : eval (lineV i t) G ≠ 0 := fun h => he ((lineP_mem i t hG).mpr h)
  have hne : lineHom i (F*G) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (fun h => hnF (by rw [line_eval,h]; simp))
      (fun h => hnG (by rw [line_eval,h]; simp))
  obtain ⟨z,hz⟩ : ∃ z : ℂ, (lineHom i (F*G)).eval z ≠ 0 := by
    by_contra! h
    have he' : {x | (lineHom i (F*G)).IsRoot x} = univ := Set.eq_univ_of_forall h
    exact hne (Polynomial.eq_zero_of_infinite_isRoot _ (he'.symm ▸ Set.infinite_univ))
  have hc := hcov (mem_range_self z)
  have hz' : eval (lineV i z) (F * G) ≠ 0 := by simpa only [line_eval] using hz
  apply hz'
  rw [map_mul]
  rcases hc with h | h
  · have hm : f ∈ (lineP mkP i z).val.asHomogeneousIdeal := h hfI
    have hm' := homogeneousComponent_mem_of_mem (lineP mkP i z).val.asHomogeneousIdeal.isHomogeneous hm d
    rw [(lineP_mem i z hF).mp hm', zero_mul]
  · have hm : g ∈ (lineP mkP i z).val.asHomogeneousIdeal := h hgJ
    have hm' := homogeneousComponent_mem_of_mem (lineP mkP i z).val.asHomogeneousIdeal.isHomogeneous hm e
    rw [(lineP_mem i z hG).mp hm', mul_zero]
end

abbrev ii : Fin 6 → Fin 5 := ![1,1,1,2,2,3]
abbrev jj : Fin 6 → Fin 5 := ![2,3,4,3,4,4]
noncomputable def quad (i : Fin 6) : R := X (ii i) * X (jj i)

lemma quad_hom (i : Fin 6) : (quad i).IsHomogeneous 2 :=
  (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)

lemma quad_indep : LinearIndependent ℂ quad := by
  classical
  let e (i : Fin 6) : Fin 5 →₀ ℕ := Finsupp.single (ii i) 1 + Finsupp.single (jj i) 1
  have he : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; have h := congrArg (fun d : Fin 5 →₀ ℕ => (d 0, d 1, d 2, d 3, d 4)) hij; simp [e, ii, jj, Fin.isValue] at h)
  have hq (i : Fin 6) : quad i = monomial (e i) 1 := by
    simp [quad, e, X, monomial_mul]
  rw [show quad = fun i => monomial (e i) 1 from funext hq]
  exact (MvPolynomial.basisMonomials (Fin 5) ℂ).linearIndependent.comp e he

set_option maxHeartbeats 1500000 in
lemma lower_aux (mkP : (v : Fin 5 → ℂ) → v ≠ 0 → P)
    (lineP_mem : ∀ (i : Fin 4) (t : ℂ) {f : R} {d : ℕ}, f.IsHomogeneous d →
    (f ∈ (lineP mkP i t).val.asHomogeneousIdeal ↔ eval (lineV i t) f = 0)) : Admissible 6 := by
  classical
  refine ⟨quad, quad_indep, quad_hom, ?_⟩
  let x := lineP mkP 0 0
  let Z := Vzero (range quad)
  let C₁ := connectedComponentIn Z x
  have hmem (i : Fin 4) (t : ℂ) : lineP mkP i t ∈ Z := by
    rintro _ ⟨j,rfl⟩
    apply (lineP_mem i t (quad_hom j)).mpr
    simp only [quad, map_mul, eval_X, lineV]
    have h1 : ii j ≠ 0 := by fin_cases j <;> decide
    have h2 : jj j ≠ 0 := by fin_cases j <;> decide
    have h3 : ii j ≠ jj j := by fin_cases j <;> decide
    rw [if_neg h1, if_neg h2]
    split_ifs with a b b <;> simp_all
  have hx (i : Fin 4) : lineP mkP i 0 = x := by
    have hl : lineV i 0 = lineV 0 0 := by funext j; simp [lineV]
    have he : (⟨lineV i 0, lineV_ne i 0⟩ : {v : Fin 5 → ℂ // v ≠ 0}) = ⟨lineV 0 0,lineV_ne 0 0⟩ := Subtype.ext hl
    exact congrArg (fun v : {v : Fin 5 → ℂ // v ≠ 0} => mkP v.val v.property) he
  have hc (i : Fin 4) : range (lineP mkP i) ⊆ C₁ :=
    (line_irred mkP lineP_mem i).isConnected.isPreconnected.subset_connectedComponentIn
      ⟨0,hx i⟩ (by rintro _ ⟨t,rfl⟩; exact hmem i t)
  refine ⟨x, hmem 0 0, ?_, ?_⟩
  · change 0 < topologicalKrullDim C₁
    let z (t : ℂ) : C₁ := ⟨lineP mkP 0 t, hc 0 (mem_range_self t)⟩
    have hneq : z 1 ≠ z 0 := by
      intro h
      have h' := congrArg Subtype.val h
      change lineP mkP 0 1 = lineP mkP 0 0 at h'
      have hm : (X 1 : R) ∈ (lineP mkP 0 0).val.asHomogeneousIdeal :=
        (lineP_mem 0 0 (isHomogeneous_X ℂ _)).mpr (by simp [lineV])
      rw [← h'] at hm
      simpa [lineV] using (lineP_mem 0 1 (isHomogeneous_X ℂ _)).mp hm
    have hir : IsIrreducible (range z) := by
      let g : C₁ → P := Subtype.val
      have he : g '' range z = range (lineP mkP 0) := by
        ext a
        constructor
        · rintro ⟨_,⟨t,rfl⟩,rfl⟩; exact ⟨t,rfl⟩
        · rintro ⟨t,rfl⟩; exact ⟨z t,mem_range_self t,rfl⟩
      have h := line_irred mkP lineP_mem 0
      rw [← he] at h
      refine ⟨range_nonempty _, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
      intro U V hU hV hcov
      obtain ⟨U', hU', rfl⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hU
      obtain ⟨V', hV', rfl⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp hV
      have hc' : g '' range z ⊆ U' ∪ V' := by
        rintro _ ⟨t,ht,rfl⟩
        exact hcov ht
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp h.2 U' V' hU' hV' hc' with hh | hh
      · exact Or.inl (fun _ ht => hh ⟨_,ht,rfl⟩)
      · exact Or.inr (fun _ ht => hh ⟨_,ht,rfl⟩)
    apply Order.krullDim_pos_iff.mpr
    refine ⟨⟨{z 0},isIrreducible_singleton,isClosed_singleton⟩,⟨closure (range z),hir.closure,isClosed_closure⟩,?_⟩
    change ({z 0} : Set C₁) < closure (range z)
    exact lt_of_le_not_ge (singleton_subset_iff.mpr (subset_closure (mem_range_self 0)))
      (fun h => hneq (Set.mem_singleton_iff.mp (h (subset_closure (mem_range_self 1)))))
  · intro L hL hnL h
    have hls : L ∈ Submodule.span ℂ (range (X : Fin 5 → R)) := by
      rw [← homogeneousSubmodule_one_eq_span_X]
      exact hL
    obtain ⟨c,hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hls
    have hzero (i : Fin 4) (t : ℂ) : eval (lineV i t) L = 0 :=
      (lineP_mem i t hL).mp (h (hc i (mem_range_self t)) (mem_singleton L))
    have hval (i : Fin 4) (t : ℂ) : (∑ j, c j * lineV i t j) = 0 := by
      simpa [← hc', map_sum, eval_X, smul_eq_mul] using hzero i t
    have h0 : c 0 = 0 := by simpa [lineV, mul_ite, Finset.sum_ite_eq'] using hval 0 0
    have hcs (i : Fin 4) : c i.succ = 0 := by
      have hh := hval i 1
      rw [Finset.sum_eq_single i.succ] at hh
      · simpa [lineV] using hh
      · intro j hj hji
        by_cases hjo : j = 0 <;> simp [lineV, *]
      · simp
    apply hnL
    rw [← hc']
    apply Finset.sum_eq_zero
    intro i _
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h0]
    · simp [hcs]

lemma lower : Admissible 6 :=
  lower_aux point fun i t _ _ h => point0_mem (lineV i t) (lineV_ne i t) h
end OMA.Q410166

theorem OMA.solution : type_of% @OMA.S_mo_410166.main := by
  constructor
  · exact OMA.Q410166.lower
  · intro k hk
    exact OMA.Q410166.upper hk
