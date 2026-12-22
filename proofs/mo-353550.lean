import OMAStatements.S_mo_353550

/-
Crux.
  ∀ (k : Type u) [Field k], Nonempty (BlowupExample k)
Construct a smooth projective integral surface X over k and a proper
birational morphism f : X → ℙ²_k, with disjoint proper integral curves E₁
and E₂ over the origin o of the affine plane with coordinates x and y, such
that for every integral closed curve D ⊆ X with f(D) a curve through o and
every polynomial h ∈ k[x,y] vanishing on f(D) in that affine plane, if the
coefficient of x in h is nonzero then D avoids E₁, and if the coefficient
of y in h is nonzero then D avoids E₂.

Use the two disjoint exceptional curves obtained by blowing up the points
of the first exceptional line in the directions y = 0 and x = 0. For E₁,
the two charts give (x,y) = (u,u²v) and (x,y) = (uv,uv²), respectively.
After dividing h by u and uv, respectively, the result on E₁ in either
chart is the coefficient of x. The charts for E₂ interchange x and y.
Both residual identities were checked on 13440 evaluations over five finite fields.
The chart normalizations and their maps to the plane were also checked at 942
torus chart points over the fields of orders 2, 3, 5, 7 and 11.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order MvPolynomial
open OMA.S_mo_353550
open scoped OMA.S_mo_353550

universe u v

/-! ## The obstruction from smoothness and ampleness -/

private theorem smooth_quotient_not_le_sq
    {k : Type u} [CommRing k] {R : Type v} [CommRing R] [IsDomain R]
    [Algebra k R] (I m : Ideal R) (hI : I ≠ ⊥) (hm : m ≠ ⊤)
    (hfg : (I : Submodule R R).FG) [Algebra.FormallySmooth k (R ⧸ I)] :
    ¬ I ≤ m ^ 2 := by
  intro h
  have hIm : I ≤ m := h.trans (by rw [pow_two]; exact Ideal.mul_le_left)
  let J := m * I
  let q : R ⧸ J →ₐ[k] R ⧸ I := Ideal.Quotient.factorₐ k Ideal.mul_le_right
  have hq (a : R) : q (Ideal.Quotient.mk J a) = Ideal.Quotient.mk I a := rfl
  have hsurj : Function.Surjective q := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨Ideal.Quotient.mk J a, hq a⟩
  have hsq : RingHom.ker q.toRingHom ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    change q (Ideal.Quotient.mk J a) = 0 at hx
    change q (Ideal.Quotient.mk J b) = 0 at hy
    have ha : a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (hq a ▸ hx)
    have hb : b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (hq b ▸ hy)
    rw [← map_mul, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_mul (hIm ha) hb
  let s := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k (R ⧸ I)) q hsurj ⟨2, hsq⟩
  let F := s.comp (Ideal.Quotient.mkₐ k I)
  let G := Ideal.Quotient.mkₐ k J
  have hδ (a : R) : ∃ d ∈ I, F a = G a + Ideal.Quotient.mk J d := by
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (F a - G a)
    refine ⟨d, Ideal.Quotient.eq_zero_iff_mem.mp ?_, ?_⟩
    · rw [← hq, hd, map_sub]
      have hF : q (F a) = Ideal.Quotient.mk I a :=
        Algebra.FormallySmooth.liftOfSurjective_apply _ _ _ _ _
      rw [hF, show q (G a) = Ideal.Quotient.mk I a from hq a, sub_self]
    · rw [hd]
      abel
  have hFG : ∀ a ∈ m ^ 2, F a = G a := by
    rw [pow_two]
    intro a ha
    change a ∈ (m : Submodule R R) * (m : Submodule R R) at ha
    refine Submodule.mul_induction_on (C := fun a => F a = G a) ha ?_ ?_
    · intro x hx y hy
      obtain ⟨d, hd, hdx⟩ := hδ x
      obtain ⟨e, he, hey⟩ := hδ y
      have hxe : G x * Ideal.Quotient.mk J e = 0 :=
        ((Ideal.Quotient.mk J).map_mul x e).symm.trans
          (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul hx he))
      have hyd : G y * Ideal.Quotient.mk J d = 0 :=
        ((Ideal.Quotient.mk J).map_mul y d).symm.trans
          (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul hy hd))
      have hde : Ideal.Quotient.mk J d * Ideal.Quotient.mk J e = 0 :=
        ((Ideal.Quotient.mk J).map_mul d e).symm.trans
          (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul (hIm hd) he))
      rw [map_mul, map_mul, hdx, hey, add_mul, mul_add, mul_add, hxe, hde,
        mul_comm (Ideal.Quotient.mk J d), hyd]
      simp
    · intro x y hx hy
      simp only [map_add, hx, hy]
  have hIJ : I ≤ J := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change G a = 0
    rw [← hFG a (h ha)]
    change s (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  obtain ⟨r, hr, hzero⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
      (I : Submodule R R) hfg hIJ
  have hr' : r ≠ 0 := by
    intro hr'
    subst r
    apply hm
    apply Ideal.eq_top_of_isUnit_mem _ hr
    simpa using (isUnit_one.neg : IsUnit (-(1 : R)))
  apply hI
  rw [eq_bot_iff]
  intro a ha
  exact Ideal.mem_bot.mpr ((mul_eq_zero.mp (hzero a ha)).resolve_left hr')

private theorem ample_meets_proper {k : Type u} [Field k] {X E : Scheme.{u}}
    {pX : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData}
    (e : E ⟶ X) [IsClosedImmersion e] [IsIntegral E] [Nontrivial E]
    [IsProper (e ≫ pX)] (hI : IsAmpleDivisor pX I) :
    ∃ t : E, e t ∈ I.support := by
  classical
  obtain ⟨m, n, i, hm, hi, -, heq⟩ := hI
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  let x0 : MvPolynomial (Fin (n + 1)) k := MvPolynomial.X 0
  let U : (projectiveSpace k n).Opens := Proj.basicOpen A x0
  have h0 : x0 ∈ A 1 := MvPolynomial.isHomogeneous_X _ _
  have hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen A x0 h0 (by decide)
  by_contra! h
  have hsupport : I.support = (coordinateHyperplane k n).support.preimage i.continuous := by
    rw [← Scheme.IdealSheafData.support_comap, heq,
      Scheme.IdealSheafData.support_pow _ _ hm.ne']
  have hrange : Set.range (e ≫ i) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro y ⟨t, rfl⟩
    have ht := h t
    rw [hsupport] at ht
    change ¬ (i (e t)) ∈ ((coordinateHyperplane k n).support : Set _) at ht
    rw [coordinateHyperplane, Scheme.IdealSheafData.coe_support_vanishingIdeal] at ht
    exact not_not.mp ht
  let j : E ⟶ U.toScheme := IsOpenImmersion.lift U.ι (e ≫ i) hrange
  have hj : j ≫ U.ι = e ≫ i := IsOpenImmersion.lift_fac ..
  haveI : IsClosedImmersion (j ≫ U.ι) := hj ▸ (inferInstance : IsClosedImmersion (e ≫ i))
  haveI : IsClosedImmersion j := IsClosedImmersion.of_comp j U.ι
  haveI : IsAffine U.toScheme := hU
  haveI : IsAffine E := isAffine_of_isAffineHom j
  have hfield := isField_of_universallyClosed k (e ≫ pX)
  haveI : Subsingleton (Spec Γ(E, ⊤)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr hfield
  haveI : Subsingleton E := E.isoSpec.hom.homeomorph.injective.subsingleton
  exact not_nontrivial E inferInstance

private theorem ideal_of_affine_chart {R : Type u} [CommRing R]
    {Y : Scheme.{u}} (a : Spec (CommRingCat.of R) ⟶ Y)
    (J : Y.IdealSheafData) :
    ∃ P : Ideal R, ∃ e : pullback a J.subschemeι ≅ Spec (CommRingCat.of (R ⧸ P)),
      pullback.fst a J.subschemeι =
        e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P)) ∧
      ∀ x : Spec (CommRingCat.of R), a x ∈ J.support ↔ P ≤ x.asIdeal := by
  let q := pullback.fst a J.subschemeι
  obtain ⟨P, e, he⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion q)
  refine ⟨P, e, he, ?_⟩
  have hq : Set.range q = a ⁻¹' (J.support : Set Y) := by
    rw [Scheme.Pullback.range_fst, Scheme.IdealSheafData.range_subschemeι]
  have hr : Set.range e.hom = Set.univ := e.hom.homeomorph.surjective.range_eq
  rw [he, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hr, Set.image_univ] at hq
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk P)) = _ at hq
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker] at hq
  intro x
  change x ∈ a ⁻¹' (J.support : Set Y) ↔ _
  rw [← hq]
  rfl

private theorem formallySmooth_of_affine_chart {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] {Y : Scheme.{u}} {pY : Y ⟶ Spec (CommRingCat.of k)}
    (a : Spec (CommRingCat.of R) ⟶ Y) [IsOpenImmersion a]
    (ha : a ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (J : Y.IdealSheafData) [Smooth (J.subschemeι ≫ pY)]
    (P : Ideal R) (e : pullback a J.subschemeι ≅ Spec (CommRingCat.of (R ⧸ P)))
    (he : pullback.fst a J.subschemeι =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P))) :
    Algebra.FormallySmooth k (R ⧸ P) := by
  have h : Smooth (e.inv ≫ pullback.snd a J.subschemeι ≫ J.subschemeι ≫ pY) :=
    inferInstanceAs (Smooth (e.inv ≫ pullback.snd a J.subschemeι ≫ (J.subschemeι ≫ pY)))
  simp only [← pullback.condition_assoc, he, Category.assoc, Iso.inv_hom_id_assoc, ha,
    ← Spec.map_comp] at h
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (R ⧸ P)))) := h
  exact (RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)).formallySmooth


private abbrev A2Ring (k : Type u) [CommRing k] := MvPolynomial (Fin 2) k

private noncomputable def linearCoeff {k : Type u} [CommRing k] (i : Fin 2) (h : A2Ring k) : k :=
  coeff (Finsupp.single i 1) h

private theorem degree_lt_two (d : Fin 2 →₀ ℕ) (hd : d.degree < 2) :
    d = 0 ∨ d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
  rcases (show (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) by omega)
    with h | h | h
  · left
    ext i
    fin_cases i <;> simp [h.1, h.2]
  · right; left
    ext i
    fin_cases i <;> simp [h.1, h.2]
  · right; right
    ext i
    fin_cases i <;> simp [h.1, h.2]

private theorem lin_residual {k : Type u} [CommRing k] {h : A2Ring k}
    (h0 : h ∈ idealOfVars (Fin 2) k) :
    h - (C (linearCoeff 0 h) * X 0 + C (linearCoeff 1 h) * X 1) ∈ idealOfVars (Fin 2) k ^ 2 := by
  rw [mem_pow_idealOfVars_iff']
  intro d hd
  rw [← pow_one (idealOfVars (Fin 2) k), mem_pow_idealOfVars_iff'] at h0
  have hc := h0 0 (by simp)
  rcases degree_lt_two d hd with rfl | rfl | rfl <;>
    simp [linearCoeff, hc, coeff_X, Finsupp.single_eq_single_iff]

private theorem linearCoeff_exists {k : Type u} [CommRing k] {h : A2Ring k}
    (h0 : h ∈ idealOfVars (Fin 2) k) (h1 : h ∉ idealOfVars (Fin 2) k ^ 2) :
    ∃ i : Fin 2, linearCoeff i h ≠ 0 := by
  by_contra! h'
  have hr := lin_residual h0
  simp [h' 0, h' 1] at hr
  exact h1 hr

private theorem chart_factor {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    (ψ : A2Ring k →ₐ[k] R) (i : Fin 2) (w t : R) (N : Ideal R)
    (hw : w ∈ N) (ht : t ∈ N) (hψ : ψ (X i) = w) (hψ' : ψ (X i.rev) = w * t)
    {h : A2Ring k} (h0 : h ∈ idealOfVars (Fin 2) k) :
    ∃ z ∈ N, ψ h = w * (algebraMap k R (linearCoeff i h) + z) := by
  let M : Ideal R := Ideal.span {w}
  have hMN : M ≤ N := (Ideal.span_singleton_le_iff_mem N).mpr hw
  have hmap : idealOfVars (Fin 2) k ≤ M.comap ψ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change ψ (X j) ∈ M
    by_cases hj : j = i
    · subst j
      rw [hψ]
      exact Ideal.subset_span (Set.mem_singleton _)
    · have hj' : j = i.rev := by fin_cases j <;> fin_cases i <;> simp_all
      rw [hj', hψ', mul_comm]
      exact Ideal.mul_mem_left M t (Ideal.subset_span (Set.mem_singleton _))
  let l := C (linearCoeff i h) * X i + C (linearCoeff i.rev h) * X i.rev
  have hl : h - l ∈ idealOfVars (Fin 2) k ^ 2 := by
    fin_cases i
    · exact lin_residual h0
    · simpa [l, add_comm] using lin_residual h0
  have hres : ψ (h - l) ∈ M * N := by
    apply (show (idealOfVars (Fin 2) k) ^ 2 ≤ (M * N).comap ψ.toRingHom from ?_) hl
    rw [pow_two]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    change ψ (a * b) ∈ M * N
    rw [map_mul]
    exact Ideal.mul_mem_mul (hmap ha) (hMN (hmap hb))
  obtain ⟨z, hz, heq⟩ := Ideal.mem_span_singleton_mul.mp hres
  refine ⟨algebraMap k R (linearCoeff i.rev h) * t + z, N.add_mem (N.mul_mem_left _ ht) hz, ?_⟩
  have heql : ψ l = algebraMap k R (linearCoeff i h) * w + algebraMap k R (linearCoeff i.rev h) * (w * t) := by
    simp [l, hψ, hψ']
  rw [map_sub, heql] at heq
  linear_combination -heq

open MvPolynomial

private structure BlowupCharts (k : Type u) [Field k]
    {X Y : Scheme.{u}} (pX : X ⟶ Spec (CommRingCat.of k))
    (pY : Y ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y) where
  a : Spec (CommRingCat.of (A2Ring k)) ⟶ Y
  a_open : IsOpenImmersion a
  a_over : a ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap k (A2Ring k)))
  origin : Spec (CommRingCat.of (A2Ring k))
  origin_eq : origin.asIdeal = idealOfVars (Fin 2) k
  origin_maximal : origin.asIdeal.IsMaximal
  origin_closed : IsClosed ({a origin} : Set Y)
  origin_coheight : coheight (a origin) ≠ 1
  E : Fin 2 → Scheme.{u}
  e : ∀ i, E i ⟶ X
  e_closed : ∀ i, IsClosedImmersion (e i)
  e_integral : ∀ i, IsIntegral (E i)
  e_nontrivial : ∀ i, Nontrivial (E i)
  e_proper : ∀ i, IsProper (e i ≫ pX)
  e_origin : ∀ i t, f (e i t) = a origin
  chart : ∀ i (t : E i),
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R)
      (b : Spec (CommRingCat.of R) ⟶ X) (_ : IsOpenImmersion b)
      (x : Spec (CommRingCat.of R)) (ψ : A2Ring k →ₐ[k] R) (w v : R),
      b x = e i t ∧ b ≫ f = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ a ∧
        w ∈ x.asIdeal ∧ v ∈ x.asIdeal ∧ ψ (MvPolynomial.X i) = w ∧ ψ (MvPolynomial.X i.rev) = w * v

private theorem blowup_obstruction {k : Type u} [Field k]
    {S T : Scheme.{u}} {pS : S ⟶ Spec (CommRingCat.of k)}
    {pT : T ⟶ Spec (CommRingCat.of k)} {f : S ⟶ T}
    [IsProper f] (B : BlowupCharts k pS pT f)
    (I : S.IdealSheafData) (hI : IsPrimeDivisor I) (hA : IsAmpleDivisor pS I)
    (hJ : IsPrimeDivisor (I.map f).radical)
    [Smooth ((I.map f).radical.subschemeι ≫ pT)] : False := by
  classical
  let J := (I.map f).radical
  let o := B.a B.origin
  letI := B.a_open
  have htop : (J.support : Set T) = closure (f '' (I.support : Set S)) := by
    dsimp only [J]
    rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_map]
    rfl
  have hmaps : ∀ x ∈ I.support, f x ∈ J.support := by
    intro x hx
    change f x ∈ (J.support : Set T)
    rw [htop]
    exact subset_closure (Set.mem_image_of_mem f hx)
  have hmeet (i : Fin 2) : ∃ t : B.E i, B.e i t ∈ I.support := by
    letI := B.e_closed i
    letI := B.e_integral i
    letI := B.e_nontrivial i
    letI := B.e_proper i
    exact ample_meets_proper (B.e i) hA
  obtain ⟨t, ht⟩ := hmeet 0
  have ho : o ∈ J.support := by
    dsimp only [o]
    rw [← B.e_origin 0 t]
    exact hmaps _ ht
  obtain ⟨η, -, hη⟩ := hI.2
  obtain ⟨γ, hγc, hγ⟩ := hJ.2
  have hηg : IsGenericPoint η (I.support : Set S) := hη
  have hγg : IsGenericPoint γ (J.support : Set T) := hγ
  have hfη : f η ≠ o := by
    intro h
    have hsub : (J.support : Set T) ⊆ {o} := by
      rw [htop]
      apply closure_minimal _ B.origin_closed
      rintro _ ⟨x, hx, rfl⟩
      have hspec := (hηg.specializes hx).map f.continuous
      change f x ∈ ({o} : Set T)
      exact hspec.mem_closed B.origin_closed (by rw [h]; exact Set.mem_singleton o)
    have he := Set.mem_singleton_iff.mp (hsub hγg.mem)
    apply B.origin_coheight
    change coheight o = 1
    rwa [← he]
  obtain ⟨P, d, hd, hP⟩ := ideal_of_affine_chart B.a J
  have hPo : P ≤ B.origin.asIdeal := (hP _).mp ho
  have hPne : P ≠ ⊥ := by
    intro h
    obtain ⟨γ', hγ'⟩ : γ ∈ Set.range B.a :=
      (hγg.specializes ho).mem_open B.a.isOpenEmbedding.isOpen_range (Set.mem_range_self _)
    let q : Spec (CommRingCat.of (A2Ring k)) := ⟨⊥, Ideal.bot_prime⟩
    have hq : B.a q ∈ J.support := (hP _).mpr (h.symm ▸ bot_le)
    have hs : γ' ⤳ q := B.a.isOpenEmbedding.isInducing.specializes_iff.mp
      (hγ' ▸ hγg.specializes hq)
    have hγ'q : γ' = q := PrimeSpectrum.ext
      (le_antisymm ((PrimeSpectrum.le_iff_specializes _ _).mpr hs) bot_le)
    have hco := coheight_eq_of_isOpenImmersion (x := γ') B.a
    have hz : coheight q = 0 := by
      rw [← idealHeight_eq_coheight, show q.asIdeal = ⊥ from rfl, Ideal.height_bot]
    change coheight (B.a γ') = coheight γ' at hco
    rw [hγ', hγc, hγ'q, hz] at hco
    simp at hco
  haveI : Algebra.FormallySmooth k (A2Ring k ⧸ P) :=
    formallySmooth_of_affine_chart B.a B.a_over J P d hd
  obtain ⟨h, hhP, hhsq⟩ := SetLike.not_le_iff_exists.mp (smooth_quotient_not_le_sq (k := k) P
    B.origin.asIdeal hPne B.origin_maximal.ne_top (IsNoetherian.noetherian P))
  have hh0 : h ∈ idealOfVars (Fin 2) k := B.origin_eq ▸ hPo hhP
  have hh2 : h ∉ idealOfVars (Fin 2) k ^ 2 := B.origin_eq ▸ hhsq
  obtain ⟨i, hi⟩ := linearCoeff_exists hh0 hh2
  obtain ⟨s, hs⟩ := hmeet i
  obtain ⟨R, instR, instAlgebra, b, instb, x, ψ, w, v, hx, hb, hw, hv, hψ, hψ'⟩ :=
    B.chart i s
  letI := instR
  letI := instAlgebra
  letI := instb
  have ηin : η ∈ Set.range b := (hηg.specializes (hx.symm ▸ hs)).mem_open
    b.isOpenEmbedding.isOpen_range (Set.mem_range_self x)
  obtain ⟨η', hη'⟩ := ηin
  let q : Spec (CommRingCat.of (A2Ring k)) := PrimeSpectrum.comap ψ.toRingHom η'
  have hqf : B.a q = f η := by
    rw [← hη', ← Scheme.Hom.comp_apply, hb, Scheme.Hom.comp_apply]
    rfl
  have hwη : w ∉ η'.asIdeal := by
    intro hwη
    have hqge : B.origin.asIdeal ≤ q.asIdeal := by
      rw [B.origin_eq]
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change ψ (X j) ∈ η'.asIdeal
      by_cases hj : j = i
      · rw [hj, hψ]
        exact hwη
      · have hj' : j = i.rev := by fin_cases j <;> fin_cases i <;> simp_all
        rw [hj', hψ', mul_comm]
        exact η'.asIdeal.mul_mem_left _ hwη
    have hqo : q = B.origin := PrimeSpectrum.ext
      ((B.origin_maximal.eq_of_le q.isPrime.ne_top hqge).symm)
    exact hfη (hqf.symm.trans (congrArg B.a hqo))
  have hhη : ψ h ∈ η'.asIdeal := ((hP q).mp (hqf.symm ▸ hmaps η hηg.mem)) hhP
  obtain ⟨z, hz, heq⟩ := chart_factor ψ i w v x.asIdeal hw hv hψ hψ' hh0
  have hfac : algebraMap k R (linearCoeff i h) + z ∈ η'.asIdeal := by
    rw [heq] at hhη
    exact (η'.isPrime.mem_or_mem hhη).resolve_left hwη
  have hspec : η' ⤳ x := b.isOpenEmbedding.isInducing.specializes_iff.mp
    (by rw [hη', hx]; exact hηg.specializes hs)
  have hmem := x.asIdeal.sub_mem ((PrimeSpectrum.le_iff_specializes _ _).mpr hspec hfac) hz
  rw [add_sub_cancel_right] at hmem
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
    ((isUnit_iff_ne_zero.mpr hi).map (algebraMap k R)))

private structure BlowupExample (k : Type u) [Field k] where
  X : Scheme.{u}
  Y : Scheme.{u}
  pX : X ⟶ Spec (CommRingCat.of k)
  pY : Y ⟶ Spec (CommRingCat.of k)
  integral_X : IsIntegral X
  integral_Y : IsIntegral Y
  smooth_X : Smooth pX
  smooth_Y : Smooth pY
  projective_X : IsProjectiveOver pX
  projective_Y : IsProjectiveOver pY
  dim_X : 1 ≤ topologicalKrullDim X
  f : X ⟶ Y
  f_over : f ≫ pY = pX
  f_proper : IsProper f
  f_finite : IsGenericallyFinite f
  charts : BlowupCharts k pX pY f


noncomputable section

open HomogeneousLocalization
open scoped BigOperators


private theorem origin_ker (k : Type u) [CommRing k] :
    RingHom.ker (constantCoeff : A2Ring k →+* k) = idealOfVars (Fin 2) k := by
  ext p
  rw [← pow_one (idealOfVars (Fin 2) k), mem_pow_idealOfVars_iff']
  change coeff 0 p = 0 ↔ _
  constructor
  · intro h d hd
    have hdeg : d.degree = 0 := by omega
    rw [(Finsupp.degree_eq_zero_iff _).mp hdeg, h]
  · exact fun h => h 0 (by simp)

private theorem origin_isMaximal (k : Type u) [Field k] :
    (idealOfVars (Fin 2) k).IsMaximal := by
  rw [← origin_ker]
  exact RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨C a, by simp⟩)

private noncomputable def origin (k : Type u) [Field k] :
    Spec (CommRingCat.of (A2Ring k)) :=
  ⟨_, (origin_isMaximal k).isPrime⟩

private theorem origin_height (k : Type u) [Field k] :
    2 ≤ (origin k).asIdeal.height := by
  classical
  let π : A2Ring k →+* Polynomial k :=
    (aeval (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)).toRingHom
  have hπ (i : Fin 2) : π (X i) = if i = 0 then 0 else Polynomial.X := by simp [π]
  let P := RingHom.ker π
  letI : P.IsPrime := Ideal.comap_isPrime π ⊥
  letI : (origin k).asIdeal.IsPrime := (origin k).isPrime
  have hP : P ≤ (origin k).asIdeal := by
    change P ≤ idealOfVars (Fin 2) k
    rw [← origin_ker]
    intro a ha
    change π a = 0 at ha
    change constantCoeff a = 0
    have heq : Polynomial.constantCoeff.comp π = constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [π]
      · intro j
        change Polynomial.constantCoeff (π (X j)) = constantCoeff (X j)
        rw [hπ]
        split <;> simp
    rw [← heq, RingHom.comp_apply, ha, map_zero]
  have hbot : (⊥ : Ideal (A2Ring k)) < P := bot_lt_iff_ne_bot.mpr (by
    intro he
    have h : X 0 ∈ P := by change π (X 0) = 0; simp [hπ]
    exact (X_ne_zero (R := k) 0) (Ideal.mem_bot.mp (he ▸ h)))
  have htop : P < (origin k).asIdeal := hP.lt_of_ne (by
    intro he
    have h : X 1 ∈ (origin k).asIdeal := Ideal.subset_span ⟨1, rfl⟩
    rw [← he] at h
    change π (X 1) = 0 at h
    simpa [hπ] using h)
  have hh := Ideal.height_add_one_le_of_lt_of_isPrime hbot
  rw [Ideal.height_bot, zero_add] at hh
  calc
    2 = 1 + 1 := by norm_num
    _ ≤ P.height + 1 := add_le_add_left hh 1
    _ ≤ (origin k).asIdeal.height := Ideal.height_add_one_le_of_lt_of_isPrime htop

private theorem origin_in_chart {k : Type u} [Field k] {Y : Scheme.{u}}
    (pY : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated pY]
    (a : Spec (CommRingCat.of (A2Ring k)) ⟶ Y) [IsOpenImmersion a]
    (ha : a ≫ pY = Spec.map (CommRingCat.ofHom (algebraMap k (A2Ring k)))) :
    IsClosed ({a (origin k)} : Set Y) ∧ coheight (a (origin k)) ≠ 1 := by
  let j := Spec.map (CommRingCat.ofHom (constantCoeff : A2Ring k →+* k)) ≫ a
  have hj : j ≫ pY = 𝟙 _ := by
    simp only [j, Category.assoc, ha, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      constantCoeff_comp_algebraMap, CommRingCat.ofHom_id, Spec.map_id]
  haveI : IsProper (j ≫ pY) := hj ▸ inferInstance
  haveI : IsProper j := IsProper.of_comp j pY
  have hr : Set.range j = {a (origin k)} := by
    let p : Spec (CommRingCat.of k) := ⟨⊥, Ideal.bot_prime⟩
    have hp : j p = a (origin k) := by
      change a (PrimeSpectrum.comap constantCoeff p) = _
      congr 1
      apply PrimeSpectrum.ext
      exact origin_ker k
    rw [← hp]
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact congrArg j (Subsingleton.elim q p)
    · rintro (rfl : x = j p)
      exact Set.mem_range_self p
  constructor
  · rw [← hr]
    exact j.isClosedMap.isClosed_range
  · have h := coheight_eq_of_isOpenImmersion (x := origin k) a
    change coheight (a (origin k)) = _ at h
    rw [h, ← idealHeight_eq_coheight]
    exact fun he => (by norm_num : ¬ (2 : ℕ∞) ≤ 1) (he ▸ origin_height k)

private abbrev grading (k : Type u) [Field k] (n : ℕ) :=
  homogeneousSubmodule (Fin (n + 1)) k

private def constants (k : Type u) [Field k] (n : ℕ) : k →+* grading k n 0 :=
  (GradedRing.projZeroRingHom' (grading k n)).comp C

private theorem constants_apply {k : Type u} [Field k] {n : ℕ} (a : k) :
    (constants k n a).val = C a := by
  change (GradedRing.projZeroRingHom' (grading k n) (C a)).val = C a
  rw [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply]
  exact DirectSum.decompose_of_mem_same _ (isHomogeneous_C _ a)

private theorem constants_surj (k : Type u) [Field k] (n : ℕ) :
    Function.Surjective (constants k n) := by
  intro x
  have hx := x.property
  change x.val ∈ homogeneousSubmodule (Fin (n + 1)) k 0 at hx
  rw [homogeneousSubmodule_zero, Submodule.mem_one] at hx
  obtain ⟨a, ha⟩ := hx
  exact ⟨a, Subtype.ext ((constants_apply a).trans ha)⟩

private abbrev chartRing (k : Type u) [Field k] {n : ℕ} (i : Fin (n + 1)) :=
  Away (grading k n) (X i)

private def ratio {k : Type u} [Field k] {n : ℕ} (i j : Fin (n + 1)) : chartRing k i :=
  Away.isLocalizationElem (isHomogeneous_X k i) (isHomogeneous_X k j)

private theorem ratio_mk {k : Type u} [Field k] {n : ℕ} (i j : Fin (n + 1)) :
    ratio (k := k) i j = Away.mk (grading k n) (isHomogeneous_X k i) 1 (X j)
      (by simpa using isHomogeneous_X k j) := by
  apply val_injective
  change (Away.mk (grading k n) (isHomogeneous_X k i) 1 (X j ^ 1) _).val = _
  simp only [Away.val_mk, pow_one]

private theorem variables_generate (k : Type u) [Field k] (n : ℕ) :
    Algebra.adjoin (grading k n 0)
      (Set.range (X : Fin (n + 1) → MvPolynomial _ k)) = ⊤ := by
  let S := Algebra.adjoin (grading k n 0) (Set.range (X : Fin (n + 1) → MvPolynomial _ k))
  apply top_unique
  intro p hp
  clear hp
  change p ∈ S
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← constants_apply (n := n) a]
    exact S.algebraMap_mem (constants k n a)
  | add p q hp hq => exact S.add_mem hp hq
  | mul_X p j hp => exact S.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self j))

private theorem ratios_generate {k : Type u} [Field k] {n : ℕ} (i : Fin (n + 1)) :
    Algebra.adjoin (grading k n 0) (Set.range (ratio (k := k) i)) = ⊤ := by
  rw [← top_le_iff,
    ← Away.adjoin_mk_prod_pow_eq_top (isHomogeneous_X k i)
      (Fin (n+1)) X (variables_generate k n) (fun _ => 1) (isHomogeneous_X k), Algebra.adjoin_le_iff]
  rintro _ ⟨a, d, hd, -, rfl⟩
  have hd' : ∑ j, d j = a := by simpa using hd
  have heq : Away.mk (grading k n) (isHomogeneous_X k i) a (∏ j, X j ^ d j)
      (hd ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun j _ => isHomogeneous_X k j) =
      ∏ j, ratio (k := k) i j ^ d j := by
    apply (show Function.Injective (algebraMap (chartRing k i)
      (Localization.Away (X i : MvPolynomial (Fin (n + 1)) k))) from val_injective _)
    simp only [map_prod, map_pow, HomogeneousLocalization.algebraMap_apply, ratio,
      Away.isLocalizationElem, HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk]
    let x : MvPolynomial (Fin (n+1)) k := X i
    let den (e : ℕ) : Submonoid.powers x := ⟨x ^ e, ⟨e, rfl⟩⟩
    change Localization.mk (∏ j, X j ^ d j) (den a) =
      ∏ j, Localization.mk (X j ^ 1) (den 1) ^ d j
    simp only [Localization.mk_pow, Localization.mk_prod]
    congr 1
    · simp only [pow_one]
    · apply Subtype.ext
      simp [den, SubmonoidClass.coe_finsetProd, Finset.prod_pow_eq_pow_sum, hd']
  rw [heq]
  apply Subalgebra.prod_mem
  intro j hj
  apply pow_mem
  exact Algebra.subset_adjoin (Set.mem_range_self j)

private def evalChart {k : Type u} [Field k] {n : ℕ} {R : Type u}
    [CommRing R] [Algebra k R] (i : Fin (n + 1)) (v : Fin (n + 1) → R)
    (hi : IsUnit (v i)) : chartRing k i →+* R :=
  let x : MvPolynomial (Fin (n + 1)) k := X i
  let ev : MvPolynomial (Fin (n + 1)) k →+* R := (aeval v).toRingHom
  let lift : Localization.Away x →+* R := IsLocalization.Away.lift x (g := ev)
    (by simpa [ev, x] using hi)
  lift.comp (algebraMap (chartRing k i) (Localization.Away x))

private theorem evalChart_ratio {k : Type u} [Field k] {n : ℕ} {R : Type u}
    [CommRing R] [Algebra k R] (i j : Fin (n + 1)) (v : Fin (n + 1) → R)
    (hi : v i = 1) : evalChart (k := k) i v (show IsUnit (v i) by rw [hi]; exact isUnit_one) (ratio (k := k) i j) = v j := by
  rw [ratio_mk]
  let x : MvPolynomial (Fin (n + 1)) k := X i
  let g : MvPolynomial (Fin (n + 1)) k →+* R := (aeval v).toRingHom
  have H : ∀ y : Submonoid.powers x, IsUnit (g y.val) := by
    rintro ⟨y, l, rfl⟩
    simp [g, x, hi]
  let d : Submonoid.powers x := ⟨x ^ 1, ⟨1, rfl⟩⟩
  change IsLocalization.lift (S := Localization.Away x) H (Localization.mk (X j) d) = _
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp [d, g, x, hi]

private theorem evalChart_comp_constants {k : Type u} [Field k] {n : ℕ} {R : Type u}
    [CommRing R] [Algebra k R] (i : Fin (n + 1)) (v : Fin (n + 1) → R)
    (hi : IsUnit (v i)) :
    (evalChart (k := k) i v hi).comp ((algebraMap (grading k n 0) (chartRing k i)).comp
      (constants k n)) = algebraMap k R := by
  ext a
  let x : MvPolynomial (Fin (n+1)) k := X i
  have hx : IsUnit ((aeval v).toRingHom x) := by simpa [x] using hi
  change IsLocalization.Away.lift (S := Localization.Away x) (g := (aeval v).toRingHom)
    x hx (algebraMap (MvPolynomial _ k) (Localization.Away x) (constants k n a).val) = _
  rw [IsLocalization.Away.lift_eq]
  change aeval v ((constants k n a).val) = _
  simp [constants_apply]

private theorem evalChart_surj {k : Type u} [Field k] {n : ℕ} {R : Type u}
    [CommRing R] [Algebra k R] (i : Fin (n + 1)) (v : Fin (n + 1) → R)
    (hi : v i = 1) (hv : Algebra.adjoin k (Set.range v) = ⊤) :
    Function.Surjective (evalChart (k := k) i v (show IsUnit (v i) by rw [hi]; exact isUnit_one)) := by
  letI : Algebra k (chartRing k i) :=
    ((algebraMap (grading k n 0) (chartRing k i)).comp (constants k n)).toAlgebra
  have hunit : IsUnit (v i) := hi ▸ isUnit_one
  let F : chartRing k i →ₐ[k] R :=
    { toRingHom := evalChart (k := k) i v hunit
      commutes' := fun a => RingHom.congr_fun (evalChart_comp_constants (k := k) i v hunit) a }
  apply (AlgHom.range_eq_top F).mp
  rw [← top_le_iff, ← hv, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact ⟨ratio i j, evalChart_ratio (k := k) i j v hi⟩

private def coordinateChart (k : Type u) [Field k] {n : ℕ} (i : Fin (n + 1)) :
    Spec (CommRingCat.of (chartRing k i)) ⟶ projectiveSpace k n :=
  Proj.awayι (grading k n) (X i) (isHomogeneous_X k i) (by decide : 0 < 1)

private instance coordinateChart_open (k : Type u) [Field k] {n : ℕ} (i : Fin (n + 1)) :
    IsOpenImmersion (coordinateChart k i) := by
  exact Proj.instIsOpenImmersionAwayι (grading k n) (X i)
    (show X i ∈ grading k n 1 from isHomogeneous_X k i) (by decide : 0 < 1)

private def chartMap {k : Type u} [Field k] {n : ℕ} {R : Type u}
    [CommRing R] [Algebra k R] (i : Fin (n + 1)) (v : Fin (n + 1) → R) (hi : v i = 1) :
    Spec (CommRingCat.of R) ⟶ projectiveSpace k n :=
  Spec.map (CommRingCat.ofHom (evalChart (k := k) i v (hi ▸ isUnit_one))) ≫ coordinateChart k i

private theorem chartMap_over {k : Type u} [Field k] {n : ℕ} {R : Type u}
    [CommRing R] [Algebra k R] (i : Fin (n + 1)) (v : Fin (n + 1) → R) (hi : v i = 1) :
    chartMap (k := k) i v hi ≫ projectiveStructure k n =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) := by
  change (Spec.map (CommRingCat.ofHom (evalChart (k := k) i v (hi ▸ isUnit_one))) ≫
    coordinateChart k i) ≫ Proj.toSpecZero (grading k n) ≫
      Spec.map (CommRingCat.ofHom (constants k n)) = _
  have hzero : coordinateChart k i ≫ Proj.toSpecZero (grading k n) =
      Spec.map (CommRingCat.ofHom (fromZeroRingHom (grading k n) (Submonoid.powers (X i)))) :=
    Proj.awayι_toSpecZero (grading k n) (X i)
      (show X i ∈ grading k n 1 from isHomogeneous_X k i) (by decide : 0 < 1)
  rw [Category.assoc, ← Category.assoc (coordinateChart k i), hzero,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact evalChart_comp_constants i v (hi ▸ isUnit_one)

private theorem chartMap_preimage {k : Type u} [Field k] {n : ℕ} {R : Type u}
    [CommRing R] [Algebra k R] (i j : Fin (n + 1)) (v : Fin (n + 1) → R) (hi : v i = 1) :
    chartMap (k := k) i v hi ⁻¹ᵁ Proj.basicOpen (grading k n) (X j) =
      PrimeSpectrum.basicOpen (v j) := by
  simp only [chartMap, coordinateChart, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (grading k n)
      (show X i ∈ grading k n 1 from isHomogeneous_X k i) (by decide : 0 < 1)
      (show X j ∈ grading k n 1 from isHomogeneous_X k j) (by decide : 0 < 1)]
  change TopologicalSpace.Opens.comap _ (PrimeSpectrum.basicOpen (ratio (k := k) i j)) = _
  change TopologicalSpace.Opens.comap
    ⟨PrimeSpectrum.comap (evalChart (k := k) i v (hi ▸ isUnit_one)), _⟩
    (PrimeSpectrum.basicOpen (ratio (k := k) i j)) = _
  rw [PrimeSpectrum.comap_basicOpen, evalChart_ratio i j v hi]

private theorem projectiveStructure_proper (k : Type u) [Field k] (n : ℕ) :
    IsProper (projectiveStructure k n) := by
  classical
  haveI : Algebra.FiniteType (grading k n 0) (MvPolynomial (Fin (n + 1)) k) := by
    refine ⟨⟨Finset.univ.image X, ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact variables_generate k n
  have hc : Function.Injective (constants k n) := by
    intro a b h
    apply MvPolynomial.C_injective
    simpa only [constants_apply] using congrArg Subtype.val h
  haveI : IsIso (CommRingCat.ofHom (constants k n)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hc, constants_surj k n⟩
  change IsProper (Proj.toSpecZero (grading k n) ≫ Spec.map (CommRingCat.ofHom (constants k n)))
  haveI : IsProper (Proj.toSpecZero (grading k n)) := by infer_instance
  haveI : IsProper (Spec.map (CommRingCat.ofHom (constants k n))) := inferInstance
  exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance

private theorem reduced_vanishingSubscheme {P : Scheme.{u}} (Z : Closeds P) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  refine @IsReduced.of_openCover _ I.subschemeCover.openCover ?_
  intro U
  change P.affineOpens at U
  change IsReduced (Spec (CommRingCat.of (Γ(P, U.1) ⧸ I.ideal U)))
  have : IsReduced (Γ(P, U.1) ⧸ I.ideal U) := by
    apply (Ideal.isRadical_iff_quotient_reduced _).mp
    change ((Scheme.IdealSheafData.vanishingIdeal Z).ideal U).IsRadical
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  infer_instance

private def reducedClosureIdeal {P : Scheme.{u}} (η : P) : P.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (.closure {η})

private theorem reducedClosureIdeal_support {P : Scheme.{u}} (η : P) :
    ((reducedClosureIdeal η).support : Set P) = closure {η} := by
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal _

private theorem integral_reducedClosure {P : Scheme.{u}} (η : P) :
    IsIntegral (reducedClosureIdeal η).subscheme := by
  let I := reducedClosureIdeal η
  letI : IsReduced I.subscheme := reduced_vanishingSubscheme _
  have h : IsIrreducible (I.support : Set P) := by
    rw [reducedClosureIdeal_support]
    exact isIrreducible_singleton.closure
  letI : IrreducibleSpace I.subscheme := isIrreducible_iff_irreducibleSpace.mp h
  exact isIntegral_of_irreducibleSpace_of_isReduced I.subscheme

private theorem ker_radical_of_reduced {W V : Scheme.{u}} (g : W ⟶ V)
    [IsReduced W] [QuasiCompact g] : g.ker.radical = g.ker := by
  ext U : 2
  change (g.ker.ideal U).radical = _
  rw [Scheme.Hom.ker_apply]
  apply Ideal.IsRadical.radical
  rintro x ⟨n, hx⟩
  change (g.app U.1).hom x = 0
  apply IsNilpotent.eq_zero
  refine ⟨n, ?_⟩
  rw [← map_pow]
  exact hx

private theorem ker_eq_of_range_eq {W W' V : Scheme.{u}} (g : W ⟶ V) (g' : W' ⟶ V)
    [IsReduced W] [IsReduced W'] [QuasiCompact g] [QuasiCompact g']
    (h : Set.range g = Set.range g') : g.ker = g'.ker := by
  rw [← ker_radical_of_reduced g, ← ker_radical_of_reduced g',
    ← Scheme.IdealSheafData.vanishingIdeal_support, ← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 1
  apply SetLike.coe_injective
  rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker, h]

private theorem reducedClosure_chart {P V W : Scheme.{u}} (a : V ⟶ P)
    [IsOpenImmersion a] (g : W ⟶ V) [IsClosedImmersion g] [IsReduced W]
    (w : W) (hw : closure ({w} : Set W) = Set.univ) :
    let I := reducedClosureIdeal (a (g w))
    ∃ (b : W ⟶ I.subscheme) (_ : IsOpenImmersion b), b ≫ I.subschemeι = g ≫ a ∧
      b.opensRange = I.subschemeι ⁻¹ᵁ a.opensRange := by
  intro I
  let q := pullback.fst a I.subschemeι
  let r := pullback.snd a I.subschemeι
  haveI : IsClosedImmersion q := inferInstanceAs (IsClosedImmersion (pullback.fst a I.subschemeι))
  haveI : IsOpenImmersion r := inferInstanceAs (IsOpenImmersion (pullback.snd a I.subschemeι))
  letI : IsReduced I.subscheme := reduced_vanishingSubscheme _
  letI : IsReduced (pullback a I.subschemeι) := isReduced_of_isOpenImmersion r
  have hr : Set.range q = Set.range g := by
    change Set.range (pullback.fst a I.subschemeι) = _
    rw [Scheme.Pullback.range_fst, Scheme.IdealSheafData.range_subschemeι]
    change a ⁻¹' (I.support : Set P) = _
    have hisupp : (I.support : Set P) = closure {a (g w)} := reducedClosureIdeal_support _
    rw [hisupp, ← Set.image_singleton, ← a.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
      ← Set.image_singleton, g.isClosedEmbedding.closure_image_eq, hw, Set.image_univ]
  have hk := ker_eq_of_range_eq q g hr
  let e := IsClosedImmersion.lift q g hk.le
  haveI : IsIso e := IsClosedImmersion.isIso_lift q g hk
  refine ⟨e ≫ r, inferInstance, ?_, ?_⟩
  · rw [Category.assoc]
    change e ≫ pullback.snd a I.subschemeι ≫ I.subschemeι = _
    rw [← pullback.condition, ← Category.assoc, IsClosedImmersion.lift_fac]
  · rw [Scheme.Hom.opensRange_comp_of_isIso]
    ext x
    change x ∈ Set.range (pullback.snd a I.subschemeι) ↔ I.subschemeι x ∈ Set.range a
    rw [Scheme.Pullback.range_snd]
    rfl

private def vertex : Fin 6 → Fin 8 := ![0, 2, 3, 4, 5, 7]

/-! ## The projective surface and its affine charts -/

private def character : Fin 8 → ℤ × ℤ :=
  ![(5,0), (4,1), (4,0), (2,1), (1,2), (0,4), (1,4), (0,5)]

private def basisU : Fin 6 → ℤ × ℤ :=
  ![(-1,0), (1,0), (2,-1), (-1,2), (0,1), (0,-1)]

private def basisV : Fin 6 → ℤ × ℤ :=
  ![(-1,1), (-2,1), (-1,1), (1,-1), (1,-2), (1,-1)]

private def exp : Fin 6 → Fin 8 → ℕ × ℕ :=
  ![ ![(0,0), (0,1), (1,0), (2,1), (2,2), (1,4), (0,4), (0,5)],
     ![(1,0), (2,1), (0,0), (0,1), (1,2), (4,4), (5,4), (6,5)],
     ![(2,1), (2,2), (1,0), (0,0), (0,1), (1,4), (2,5), (2,6)],
     ![(2,6), (2,5), (1,4), (0,1), (0,0), (1,0), (2,2), (2,1)],
     ![(6,5), (5,4), (4,4), (1,2), (0,1), (0,0), (2,1), (1,0)],
     ![(0,5), (0,4), (1,4), (2,2), (2,1), (1,0), (0,1), (0,0)] ]

private theorem exp_decomposition (i : Fin 6) (j : Fin 8) :
    character j - character (vertex i) =
      (exp i j).1 • basisU i + (exp i j).2 • basisV i := by
  revert i j
  decide

private theorem exp_vertex (i : Fin 6) : exp i (vertex i) = (0,0) := by
  revert i
  decide

private theorem exp_generators (i : Fin 6) :
    (∃ j, exp i j = (1,0)) ∧ (∃ j, exp i j = (0,1)) := by
  revert i
  decide

private noncomputable def chartValues (k : Type u) [CommRing k] (i : Fin 6) (j : Fin 8) :
    MvPolynomial (Fin 2) k :=
  X 0 ^ (exp i j).1 * X 1 ^ (exp i j).2

private theorem chartValues_vertex (k : Type u) [CommRing k] (i : Fin 6) :
    chartValues k i (vertex i) = 1 := by
  simp [chartValues, exp_vertex]

private theorem chartValues_generate (k : Type u) [CommRing k] (i : Fin 6) :
    Algebra.adjoin k (Set.range (chartValues k i)) = ⊤ := by
  obtain ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ := exp_generators i
  have hj' : chartValues k i j = X 0 := by simp [chartValues, hj]
  have hl' : chartValues k i l = X 1 := by simp [chartValues, hl]
  rw [← top_le_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨c, rfl⟩
  apply Algebra.subset_adjoin
  fin_cases c
  · exact ⟨j, hj'⟩
  · exact ⟨l, hl'⟩

private theorem homogeneous_aeval_scale {k K : Type u} [Field k] [Field K] [Algebra k K]
    {σ : Type} [Fintype σ] {m : ℕ} {h : MvPolynomial σ k} (hh : h.IsHomogeneous m)
    (c : K) (v : σ → K) :
    aeval (fun j => c * v j) h = c ^ m * aeval v h := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : ∑ j, d j = m := by
    have H := hh (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using H
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ac_rfl

private theorem chartRingHom_ext {k : Type u} [Field k] {n : ℕ} {R : Type u}
    [CommRing R] (i : Fin (n + 1)) (F G : chartRing k i →+* R)
    (hC : ∀ a : k, F (algebraMap (grading k n 0) (chartRing k i) (constants k n a)) =
      G (algebraMap (grading k n 0) (chartRing k i) (constants k n a)))
    (hX : ∀ j, F (ratio i j) = G (ratio i j)) : F = G := by
  let T : Subalgebra (grading k n 0) (chartRing k i) :=
    { toSubsemiring := F.eqLocusS G
      algebraMap_mem' := by
        intro b
        obtain ⟨a, rfl⟩ := constants_surj k n b
        exact hC a }
  have hT : T = ⊤ := by
    rw [← top_le_iff, ← ratios_generate i, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hX j
  ext x
  exact show x ∈ T from hT.symm ▸ (show x ∈ (⊤ : Subalgebra _ _) from trivial)

private theorem ratio_self {k : Type u} [Field k] {n : ℕ} (i : Fin (n + 1)) :
    ratio (k := k) i i = 1 := by
  let x : MvPolynomial (Fin (n + 1)) k := X i
  let d : Submonoid.powers x := ⟨x ^ 1, ⟨1, rfl⟩⟩
  apply val_injective
  rw [val_one]
  change Localization.mk d.val d = (1 : Localization.Away x)
  rw [Localization.mk_eq_mk', IsLocalization.mk'_self'']

private def standardValues (k : Type u) [Field k] {n : ℕ} (i : Fin (n + 1)) :
    Fin (n + 1) → MvPolynomial (Fin n) k := Fin.insertNth i 1 X

private theorem standardValues_self (k : Type u) [Field k] {n : ℕ} (i : Fin (n + 1)) :
    standardValues k i i = 1 := Fin.insertNth_apply_same _ _ _

private theorem standardEval_bijective (k : Type u) [Field k] {n : ℕ} (i : Fin (n + 1)) :
    Function.Bijective (evalChart (k := k) i (standardValues k i)
      (standardValues_self k i ▸ isUnit_one)) := by
  letI : Algebra k (chartRing k i) :=
    ((algebraMap (grading k n 0) (chartRing k i)).comp (constants k n)).toAlgebra
  let e := evalChart (k := k) i (standardValues k i) (standardValues_self k i ▸ isUnit_one)
  let g : MvPolynomial (Fin n) k →+* chartRing k i :=
    (aeval (fun j : Fin n => ratio (k := k) i (i.succAbove j))).toRingHom
  have hC : e.comp ((algebraMap (grading k n 0) (chartRing k i)).comp (constants k n)) =
      algebraMap k (MvPolynomial (Fin n) k) :=
    evalChart_comp_constants i _ _
  have hX (j : Fin (n + 1)) : e (ratio i j) = standardValues k i j :=
    evalChart_ratio i j _ (standardValues_self k i)
  constructor
  · have hleft : g.comp e = RingHom.id (chartRing k i) := by
      apply chartRingHom_ext i
      · intro a
        change g (e (algebraMap k (chartRing k i) a)) = _
        rw [show e (algebraMap k (chartRing k i) a) = algebraMap k _ a from RingHom.congr_fun hC a]
        exact AlgHom.commutes _ _
      · intro j
        by_cases hj : j = i
        · subst j
          rw [RingHom.comp_apply, hX, standardValues_self, map_one, RingHom.id_apply, ratio_self]
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
          rw [RingHom.comp_apply, hX]
          simp [g, standardValues, Fin.insertNth_apply_succAbove]
    have hge : Function.LeftInverse g e := fun a => RingHom.congr_fun hleft a
    exact hge.injective
  · apply evalChart_surj i _ (standardValues_self k i)
    rw [← top_le_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨i.succAbove j, Fin.insertNth_apply_succAbove _ _ _ _⟩

private theorem chartMap_preimage_homogeneous {k : Type u} [Field k] {n : ℕ} {R : Type u}
    [CommRing R] [Algebra k R] (i : Fin (n + 1)) (v : Fin (n + 1) → R) (hi : v i = 1)
    {h : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (hh : h.IsHomogeneous m) (hm : 0 < m) :
    chartMap (k := k) i v hi ⁻¹ᵁ Proj.basicOpen (grading k n) h =
      PrimeSpectrum.basicOpen (aeval v h) := by
  let hxi : X i ∈ grading k n 1 := isHomogeneous_X k i
  let hh' : h ∈ grading k n m := hh
  rw [chartMap, Scheme.Hom.comp_preimage, coordinateChart,
    Proj.awayι_preimage_basicOpen (grading k n) hxi (by decide : 0 < 1) hh' hm]
  change TopologicalSpace.Opens.comap
    ⟨PrimeSpectrum.comap (evalChart (k := k) i v (hi ▸ isUnit_one)), _⟩
    (PrimeSpectrum.basicOpen (Away.isLocalizationElem hxi hh')) = _
  rw [PrimeSpectrum.comap_basicOpen]
  congr 1
  let x : MvPolynomial (Fin (n + 1)) k := X i
  let g : MvPolynomial (Fin (n + 1)) k →+* R := (aeval v).toRingHom
  have H : ∀ y : Submonoid.powers x, IsUnit (g y.val) := by
    rintro ⟨y, l, rfl⟩
    simp [g, x, hi]
  let d : Submonoid.powers x := ⟨x ^ m, ⟨m, rfl⟩⟩
  change IsLocalization.lift (S := Localization.Away x) H (Localization.mk (h ^ 1) d) = _
  rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
  simp [d, g, x, hi]

private theorem chartPoint_mem_homogeneous {k K : Type u} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (i : Fin (n + 1)) (v : Fin (n + 1) → K) (hi : v i = 1)
    {h : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (hh : h.IsHomogeneous m) (hm : 0 < m) :
    h ∈ (chartMap (k := k) i v hi (⟨⊥, Ideal.bot_prime⟩ : Spec (CommRingCat.of K))).asHomogeneousIdeal
      ↔ aeval v h = 0 := by
  let p : Spec (CommRingCat.of K) := ⟨⊥, Ideal.bot_prime⟩
  change _ ∈ (chartMap i v hi p).asHomogeneousIdeal ↔ _
  rw [← not_iff_not, ← Proj.mem_basicOpen]
  change p ∈ chartMap i v hi ⁻¹ᵁ Proj.basicOpen (grading k n) h ↔ _
  rw [chartMap_preimage_homogeneous i v hi hh hm]
  change ¬ aeval v h ∈ (⊥ : Ideal K) ↔ _
  rw [Ideal.mem_bot]

private def evalAway {k K : Type u} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (z : MvPolynomial (Fin (n + 1)) k) (v : Fin (n + 1) → K)
    (hz : IsUnit (aeval v z)) : Away (grading k n) z →+* K :=
  (IsLocalization.Away.lift (S := Localization.Away z) z
    (g := (aeval v).toRingHom) hz).comp (algebraMap _ _)

private theorem evalAway_awayMap {k K : Type u} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {f g : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hg : g ∈ grading k n d)
    {x : MvPolynomial (Fin (n + 1)) k} (hx : x = f * g)
    (v : Fin (n + 1) → K) (hf : IsUnit (aeval v f)) (hfg : IsUnit (aeval v x)) :
    (evalAway x v hfg).comp (awayMap (grading k n) hg hx) = evalAway f v hf := by
  subst x
  let L := IsLocalization.Away.lift (S := Localization.Away (f * g)) (f * g)
    (g := (aeval v).toRingHom) hfg
  let M := IsLocalization.Away.lift (S := Localization.Away f) f
    (g := algebraMap _ (Localization.Away (f * g)))
    (isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right f g))
      (IsLocalization.Away.algebraMap_isUnit (f * g)))
  have h : L.comp M = IsLocalization.Away.lift (S := Localization.Away f) f
      (g := (aeval v).toRingHom) hf := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply, L, M, IsLocalization.Away.lift_eq]
  ext a
  change L (awayMap (grading k n) hg rfl a).val = _
  rw [val_awayMap]
  exact RingHom.congr_fun h a.val

set_option maxHeartbeats 800000 in

private theorem evalAway_mk_mul {k K : Type u} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hf : f ∈ grading k n d)
    (v : Fin (n + 1) → K) (hv : IsUnit (aeval v f)) (l : ℕ)
    (a : MvPolynomial (Fin (n + 1)) k) (ha : a ∈ grading k n (l • d)) :
    evalAway f v hv (Away.mk (grading k n) hf l a ha) * aeval v f ^ l = aeval v a := by
  let den : Submonoid.powers f := ⟨f ^ l, ⟨l, rfl⟩⟩
  let ev : MvPolynomial (Fin (n + 1)) k →+* K := (aeval v).toRingHom
  have H : ∀ y : Submonoid.powers f, IsUnit (ev y.val) := by
    rintro ⟨y, l, rfl⟩
    simpa [ev] using hv.pow l
  let L : Localization.Away f →+* K := IsLocalization.lift H
  have hd : L (algebraMap _ (Localization.Away f) den.val) = aeval v f ^ l :=
    (IsLocalization.lift_eq H den.val).trans (map_pow (aeval v) f l)
  have ha' : L (algebraMap _ (Localization.Away f) a) = aeval v a :=
    IsLocalization.lift_eq H a
  change L (Localization.mk a den) * aeval v f ^ l = aeval v a
  rw [Localization.mk_eq_mk', ← hd, ← map_mul, IsLocalization.mk'_spec, ha']

private theorem evalAway_scale {k K : Type u} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hf : f ∈ grading k n d)
    (v w : Fin (n + 1) → K) (hv : IsUnit (aeval v f)) (hw : IsUnit (aeval w f))
    (c : K) (hc : c ≠ 0) (hs : ∀ j, v j = c * w j) :
    evalAway f v hv = evalAway f w hw := by
  ext a
  obtain ⟨⟨m, a, ⟨b, hb⟩, l, rfl : f ^ l = b⟩, rfl⟩ := mk_surjective a
  have hm : m = l • d := by
    apply DirectSum.degree_eq_of_mem_mem (grading k n) hb (SetLike.pow_mem_graded l hf)
    intro h
    exact (isUnit_iff_ne_zero.mp (hv.pow l)) (by rw [← map_pow, h, map_zero])
  subst m
  change evalAway f v hv (Away.mk (grading k n) hf l a.val a.property) =
    evalAway f w hw (Away.mk (grading k n) hf l a.val a.property)
  have h₁ := evalAway_mk_mul hf v hv l a.val a.property
  have h₂ := evalAway_mk_mul hf w hw l a.val a.property
  have hF : aeval v f = c ^ d * aeval w f := by
    rw [show v = fun j => c * w j from funext hs, homogeneous_aeval_scale hf]
  have hA : aeval v a.val = c ^ (l * d) * aeval w a.val := by
    have ha : a.val.IsHomogeneous (l * d) := a.property
    rw [show v = fun j => c * w j from funext hs, homogeneous_aeval_scale ha]
  rw [hF, mul_pow, ← pow_mul, Nat.mul_comm d l, hA, mul_left_comm] at h₁
  exact mul_right_cancel₀ (pow_ne_zero _ (isUnit_iff_ne_zero.mp hw))
    ((mul_left_cancel₀ (pow_ne_zero _ hc) h₁).trans h₂.symm)

private theorem chartMap_scale {k K : Type u} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (i j : Fin (n + 1)) (v w : Fin (n + 1) → K) (hi : v i = 1) (hj : w j = 1)
    (c : K) (hc : c ≠ 0) (hs : ∀ l, v l = c * w l) :
    chartMap (k := k) i v hi = chartMap (k := k) j w hj := by
  let f : MvPolynomial (Fin (n + 1)) k := X i
  let g : MvPolynomial (Fin (n + 1)) k := X j
  have hf : f ∈ grading k n 1 := isHomogeneous_X k i
  have hg : g ∈ grading k n 1 := isHomogeneous_X k j
  have h₁ : IsUnit (aeval v f) := by simpa [f, hi]
  have h₂ : IsUnit (aeval w g) := by simpa [g, hj]
  have hv : IsUnit (aeval v (f * g)) := by
    simp [f, g, hi, hs j, hj, isUnit_iff_ne_zero, hc]
  have hw : IsUnit (aeval w (g * f)) := by
    have hh : w i ≠ 0 := by intro h; have := hs i; simp [hi, h] at this
    simp [f, g, hj, isUnit_iff_ne_zero, hh]
  have hV := evalAway_awayMap hg rfl v h₁ hv
  have hW : (evalAway (f * g) w (mul_comm g f ▸ hw)).comp
      (awayMap (grading k n) hf (mul_comm f g)) = evalAway g w h₂ :=
    evalAway_awayMap hf (mul_comm f g) w h₂ (mul_comm g f ▸ hw)
  change Spec.map (CommRingCat.ofHom (evalAway f v h₁)) ≫ Proj.awayι (grading k n) f hf
      (by decide : 0 < 1) = Spec.map (CommRingCat.ofHom (evalAway g w h₂)) ≫
        Proj.awayι (grading k n) g hg (by decide : 0 < 1)
  rw [← hV, ← hW, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
    Category.assoc, Category.assoc, Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  rw [evalAway_scale (SetLike.mul_mem_graded hf hg) v w hv (mul_comm g f ▸ hw) c hc hs]

/-! ## The generic point of the surface -/

private abbrev TorusRing (k : Type u) [Field k] := AddMonoidAlgebra k (ℤ × ℤ)

private abbrev TorusField (k : Type u) [Field k] := FractionRing (TorusRing k)

private def mono (k : Type u) [Field k] (e : ℤ × ℤ) : TorusField k :=
  algebraMap (TorusRing k) (TorusField k) (AddMonoidAlgebra.of' k _ e)

private theorem mono_add (k : Type u) [Field k] (m n : ℤ × ℤ) :
    mono k (m + n) = mono k m * mono k n :=
  (map_mul ((algebraMap (TorusRing k) (TorusField k)).toMonoidHom.comp
    (AddMonoidAlgebra.of k (ℤ × ℤ))) (Multiplicative.ofAdd m) (Multiplicative.ofAdd n))

private theorem mono_zero (k : Type u) [Field k] : mono k 0 = 1 :=
  map_one ((algebraMap (TorusRing k) (TorusField k)).toMonoidHom.comp (AddMonoidAlgebra.of k (ℤ × ℤ)))

private theorem mono_nsmul (k : Type u) [Field k] (e : ℤ × ℤ) (n : ℕ) :
    mono k (n • e) = mono k e ^ n := by
  induction n with
  | zero => simp [mono_zero]
  | succ n ih => rw [succ_nsmul, mono_add, ih, pow_succ]

private theorem mono_ne_zero (k : Type u) [Field k] (e : ℤ × ℤ) :
    mono k e ≠ 0 := by
  intro h
  have h' := mono_add k e (-e)
  rw [add_neg_cancel, mono_zero, h, zero_mul] at h'
  exact one_ne_zero h'

private def latticeMap (i : Fin 6) : (Fin 2 →₀ ℕ) →+ (ℤ × ℤ) where
  toFun d := d 0 • basisU i + d 1 • basisV i
  map_zero' := by simp
  map_add' a b := by
    change (a 0 + b 0) • basisU i + (a 1 + b 1) • basisV i = _
    simp only [add_nsmul]
    abel

private theorem latticeMap_injective (i : Fin 6) : Function.Injective (latticeMap i) := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have hpoint : a 0 = b 0 ∧ a 1 = b 1 := by
    fin_cases i <;>
      norm_num [latticeMap, basisU, basisV, nsmul_eq_mul] at h₁ h₂ <;> omega
  ext j
  fin_cases j
  · exact hpoint.1
  · exact hpoint.2

private def torusEval (k : Type u) [Field k] (i : Fin 6) :
    MvPolynomial (Fin 2) k →ₐ[k] TorusField k :=
  (IsScalarTower.toAlgHom k (TorusRing k) (TorusField k)).comp
    (AddMonoidAlgebra.mapDomainAlgHom k k (latticeMap i))

private theorem torusEval_injective (k : Type u) [Field k] (i : Fin 6) :
    Function.Injective (torusEval k i) :=
  (IsFractionRing.injective (TorusRing k) (TorusField k)).comp
    (AddMonoidAlgebra.mapDomain_injective (latticeMap_injective i))

private theorem torusEval_X (k : Type u) [Field k] (i : Fin 6) (j : Fin 2) :
    torusEval k i (X j) = mono k (if j = 0 then basisU i else basisV i) := by
  change algebraMap (TorusRing k) (TorusField k)
    (AddMonoidAlgebra.mapDomain (latticeMap i) (AddMonoidAlgebra.single (Finsupp.single j 1) 1)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  fin_cases j <;> simp [mono, latticeMap, Finsupp.single_apply] <;> decide

private theorem torusEval_chartValues (k : Type u) [Field k] (i : Fin 6) (j : Fin 8) :
    mono k (character j) =
      mono k (character (vertex i)) * torusEval k i (chartValues k i j) := by
  have h := eq_add_of_sub_eq' (exp_decomposition i j)
  conv_lhs => rw [h, mono_add, mono_add, mono_nsmul, mono_nsmul]
  simp [chartValues, torusEval_X]

private def planePivot : Fin 6 → Fin 3 := ![0, 2, 2, 2, 2, 1]

private def planeChar : Fin 3 → ℤ × ℤ := ![(1,0), (0,1), (0,0)]

private def planeExp : Fin 6 → Fin 3 → ℕ × ℕ :=
  ![ ![(0,0), (0,1), (1,0)],
     ![(1,0), (2,1), (0,0)],
     ![(1,1), (1,2), (0,0)],
     ![(1,2), (1,1), (0,0)],
     ![(2,1), (1,0), (0,0)],
     ![(0,1), (0,0), (1,0)] ]

private def planeValues (k : Type u) [Field k] (i : Fin 6) (j : Fin 3) :
    MvPolynomial (Fin 2) k := X 0 ^ (planeExp i j).1 * X 1 ^ (planeExp i j).2

private theorem planeValues_pivot (k : Type u) [Field k] (i : Fin 6) :
    planeValues k i (planePivot i) = 1 := by
  have h : planeExp i (planePivot i) = (0,0) := by revert i; decide
  simp [planeValues, h]

private theorem planeExp_decomposition (i : Fin 6) (j : Fin 3) :
    planeChar j - planeChar (planePivot i) =
      (planeExp i j).1 • basisU i + (planeExp i j).2 • basisV i := by
  revert i j
  decide

private theorem torusEval_planeValues (k : Type u) [Field k] (i : Fin 6) (j : Fin 3) :
    mono k (planeChar j) =
      mono k (planeChar (planePivot i)) * torusEval k i (planeValues k i j) := by
  have h := eq_add_of_sub_eq' (planeExp_decomposition i j)
  conv_lhs => rw [h, mono_add, mono_add, mono_nsmul, mono_nsmul]
  simp [planeValues, torusEval_X]

private theorem chartMap_comp_Spec {k R S : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] {n : ℕ} (F : R →ₐ[k] S)
    (i : Fin (n + 1)) (v : Fin (n + 1) → R) (hi : v i = 1) :
    Spec.map (CommRingCat.ofHom F.toRingHom) ≫ chartMap (k := k) i v hi =
      chartMap (k := k) i (F ∘ v) (by simp [hi]) := by
  simp only [chartMap, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  apply chartRingHom_ext i
  · intro a
    change F ((evalChart i v (hi ▸ isUnit_one)).comp
      ((algebraMap (grading k n 0) (chartRing k i)).comp (constants k n)) a) =
        ((evalChart i (F ∘ v) (by simp [hi])).comp
          ((algebraMap (grading k n 0) (chartRing k i)).comp (constants k n))) a
    rw [evalChart_comp_constants, evalChart_comp_constants, AlgHom.commutes]
  · intro j
    rw [RingHom.comp_apply, evalChart_ratio i j v hi,
      evalChart_ratio i j (F ∘ v) (by simp [hi])]
    rfl

private abbrev affine2 (k : Type u) [Field k] := Spec (CommRingCat.of (A2Ring k))

private abbrev affineTorusField (k : Type u) [Field k] := Spec (CommRingCat.of (TorusField k))

private def genericSpec {R : Type u} [CommRing R] [IsDomain R] : Spec (CommRingCat.of R) :=
  ⟨⊥, Ideal.bot_prime⟩

private theorem closure_genericSpec {R : Type u} [CommRing R] [IsDomain R] :
    closure ({genericSpec} : Set (Spec (CommRingCat.of R))) = Set.univ := by
  rw [← Set.univ_subset_iff]
  intro x _
  exact ((PrimeSpectrum.le_iff_specializes genericSpec x).mp bot_le).mem_closure

private theorem Spec_injective_dominant {R S : Type u} [CommRing R] [CommRing S]
    (F : R →+* S) (hF : Function.Injective F) :
    IsDominant (Spec.map (CommRingCat.ofHom F)) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (f := F)).mpr
    ((RingHom.injective_iff_ker_eq_bot F).mp hF ▸ bot_le)⟩

private theorem genericSpec_map {R S : Type u} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    (F : R →+* S) (hF : Function.Injective F) :
    Spec.map (CommRingCat.ofHom F) genericSpec = genericSpec := by
  apply PrimeSpectrum.ext
  exact (RingHom.injective_iff_ker_eq_bot F).mp hF

private def torusChart (k : Type u) [Field k] (i : Fin 6) :
    affineTorusField k ⟶ affine2 k :=
  Spec.map (CommRingCat.ofHom (torusEval k i).toRingHom)

private instance torusChart_dominant (k : Type u) [Field k] (i : Fin 6) :
    IsDominant (torusChart k i) :=
  Spec_injective_dominant _ (torusEval_injective k i)

private def surfaceAmbientChart (k : Type u) [Field k] (i : Fin 6) :
    affine2 k ⟶ projectiveSpace k 7 :=
  chartMap (vertex i) (chartValues k i) (chartValues_vertex k i)

private def surfacePoint (k : Type u) [Field k] : projectiveSpace k 7 :=
  surfaceAmbientChart k 0 genericSpec

private def surfaceIdeal (k : Type u) [Field k] : (projectiveSpace k 7).IdealSheafData :=
  reducedClosureIdeal (surfacePoint k)

private abbrev surface (k : Type u) [Field k] := (surfaceIdeal k).subscheme

private theorem surfaceGeneric_morphisms (k : Type u) [Field k] (i j : Fin 6)
    (scale : ∀ (l : Fin 8), torusEval k i (chartValues k i l) =
      (mono k (character (vertex j)) / mono k (character (vertex i))) *
      torusEval k j (chartValues k j l)) :
    torusChart k i ≫ surfaceAmbientChart k i = torusChart k j ≫ surfaceAmbientChart k j := by
  simp only [torusChart, surfaceAmbientChart, chartMap_comp_Spec]
  exact chartMap_scale _ _ _ _ _ _ _ (div_ne_zero (mono_ne_zero _ _) (mono_ne_zero _ _)) scale

private theorem surfaceGeneric_points (k : Type u) [Field k] (i : Fin 6) :
    surfaceAmbientChart k i genericSpec = surfacePoint k := by
  have h (i : Fin 6) : torusChart k i genericSpec = genericSpec :=
    genericSpec_map _ (torusEval_injective k i)
  have hh := congrArg (fun f : affineTorusField k ⟶ projectiveSpace k 7 => f genericSpec)
    (surfaceGeneric_morphisms k i 0 (by
      intro l
      have eq := (torusEval_chartValues k i l).symm.trans (torusEval_chartValues k 0 l)
      field_simp [mono_ne_zero]
      linear_combination eq))
  simpa only [Scheme.Hom.comp_apply, h, surfacePoint] using hh

private theorem surfaceAffine (k : Type u) [Field k] (i : Fin 6) :
    ∃ (b : affine2 k ⟶ surface k) (_ : IsOpenImmersion b),
      b ≫ (surfaceIdeal k).subschemeι = surfaceAmbientChart k i ∧
      b.opensRange = (surfaceIdeal k).subschemeι ⁻¹ᵁ (coordinateChart k (vertex i)).opensRange := by
  let g := Spec.map (CommRingCat.ofHom (evalChart (k := k) (vertex i)
    (chartValues k i) (chartValues_vertex k i ▸ isUnit_one)))
  haveI : IsClosedImmersion g := IsClosedImmersion.spec_of_surjective _
    (evalChart_surj (vertex i) (chartValues k i) (chartValues_vertex k i) (chartValues_generate k i))
  have h : coordinateChart k (vertex i) (g genericSpec) = surfacePoint k :=
    surfaceGeneric_points k i
  have hh := reducedClosure_chart (coordinateChart k (vertex i)) g genericSpec closure_genericSpec
  rw [h] at hh
  exact hh

private def surfaceChart (k : Type u) [Field k] (i : Fin 6) : affine2 k ⟶ surface k :=
  (surfaceAffine k i).choose

private instance surfaceChart_open (k : Type u) [Field k] (i : Fin 6) :
    IsOpenImmersion (surfaceChart k i) := (surfaceAffine k i).choose_spec.1

private theorem surfaceChart_fac (k : Type u) [Field k] (i : Fin 6) :
    surfaceChart k i ≫ (surfaceIdeal k).subschemeι = surfaceAmbientChart k i :=
  (surfaceAffine k i).choose_spec.2.1

private theorem surfaceChart_range (k : Type u) [Field k] (i : Fin 6) :
    (surfaceChart k i).opensRange = (surfaceIdeal k).subschemeι ⁻¹ᵁ
      Proj.basicOpen (grading k 7) (X (vertex i)) := by
  unfold surfaceChart
  rw [(surfaceAffine k i).choose_spec.2.2]
  exact congrArg (fun U => (surfaceIdeal k).subschemeι ⁻¹ᵁ U)
    (Proj.opensRange_awayι (grading k 7) (X (vertex i)) (isHomogeneous_X k _) (by decide))

private theorem Proj_coordinates_cover (k : Type u) [Field k] (n : ℕ)
    (x : projectiveSpace k n) : ∃ j : Fin (n + 1), x ∈ Proj.basicOpen (grading k n) (X j) := by
  apply TopologicalSpace.Opens.mem_iSup.mp
  rw [Proj.iSup_basicOpen_eq_top' (grading k n) X
    (fun j => ⟨1, isHomogeneous_X k j⟩) (variables_generate k n)]
  exact Set.mem_univ x

private theorem surfaceGeneric_relation (k : Type u) [Field k] :
    (X 1 ^ 5 - X 0 ^ 4 * X 7 : MvPolynomial (Fin 8) k) ∈
      (surfacePoint k).asHomogeneousIdeal ∧
    (X 6 ^ 5 - X 0 * X 7 ^ 4 : MvPolynomial (Fin 8) k) ∈
      (surfacePoint k).asHomogeneousIdeal := by
  let v := torusEval k 0 ∘ chartValues k 0
  have hs : surfacePoint k = chartMap (vertex 0) v (by simp [v, chartValues_vertex]) genericSpec := by
    rw [← chartMap_comp_Spec (torusEval k 0) _ _ (chartValues_vertex k 0)]
    change surfacePoint k = surfaceAmbientChart k 0 (torusChart k 0 genericSpec)
    rw [show torusChart k 0 genericSpec = genericSpec from genericSpec_map _ (torusEval_injective k 0)]
    rfl
  have h₁ : (X 1 ^ 5 - X 0 ^ 4 * X 7 : MvPolynomial (Fin 8) k).IsHomogeneous 5 :=
    (isHomogeneous_X k 1).pow 5 |>.sub
      (((isHomogeneous_X k 0).pow 4).mul (isHomogeneous_X k 7))
  have h₂ : (X 6 ^ 5 - X 0 * X 7 ^ 4 : MvPolynomial (Fin 8) k).IsHomogeneous 5 :=
    (isHomogeneous_X k 6).pow 5 |>.sub
      ((isHomogeneous_X k 0).mul ((isHomogeneous_X k 7).pow 4))
  rw [hs]
  constructor
  · apply (chartPoint_mem_homogeneous _ _ _ h₁ (by decide)).mpr
    simp [v, chartValues, exp]
  · apply (chartPoint_mem_homogeneous _ _ _ h₂ (by decide)).mpr
    simp [v, chartValues, exp]
    ring

private theorem surfaceChart_cover (k : Type u) [Field k] (x : surface k) :
    ∃ i, x ∈ Set.range (surfaceChart k i) := by
  let p := (surfaceIdeal k).subschemeι x
  have hp : p ∈ closure ({surfacePoint k} : Set (projectiveSpace k 7)) := by
    rw [← reducedClosureIdeal_support]
    exact x.property
  have hzero (h : MvPolynomial (Fin 8) k) (hh : h ∈ (surfacePoint k).asHomogeneousIdeal) :
      h ∈ p.asHomogeneousIdeal := by
    have hh' : surfacePoint k ∈ (Proj.basicOpen (grading k 7) h).compl :=
      fun hn => (Proj.mem_basicOpen _ _ _).mp hn hh
    have hp' := closure_minimal (Set.singleton_subset_iff.mpr hh')
      (Proj.basicOpen (grading k 7) h).compl.isClosed hp
    exact not_not.mp (fun hn => hp' ((Proj.mem_basicOpen _ _ _).mpr hn))
  obtain ⟨j, hj⟩ := Proj_coordinates_cover k 7 p
  have goal (i : Fin 6) (h : p ∈ Proj.basicOpen (grading k 7) (X (vertex i))) :
      ∃ i, x ∈ Set.range (surfaceChart k i) :=
    ⟨i, show x ∈ (surfaceChart k i).opensRange from (surfaceChart_range k i).symm ▸ h⟩
  by_cases hv : ∃ i, vertex i = j
  · obtain ⟨i, rfl⟩ := hv
    exact goal i hj
  have hv' : j = 1 ∨ j = 6 := by
    fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl |
      exact (hv (by decide)).elim
  have h0 (hn : X (0 : Fin 8) ∈ p.asHomogeneousIdeal) : False := by
    rcases hv' with rfl | rfl
    · have hr := hzero _ (surfaceGeneric_relation k).1
      have hprod := p.asHomogeneousIdeal.toIdeal.mul_mem_right (X 7)
        (p.asHomogeneousIdeal.toIdeal.pow_mem_of_mem hn 4 (by decide))
      exact ((Proj.mem_basicOpen _ _ _).mp hj) (p.isPrime.mem_of_pow_mem 5
        (by simpa using p.asHomogeneousIdeal.toIdeal.add_mem hr hprod))
    · have hr := hzero _ (surfaceGeneric_relation k).2
      have hprod := p.asHomogeneousIdeal.toIdeal.mul_mem_right (X 7 ^ 4) hn
      exact ((Proj.mem_basicOpen _ _ _).mp hj) (p.isPrime.mem_of_pow_mem 5
        (by simpa using p.asHomogeneousIdeal.toIdeal.add_mem hr hprod))
  exact goal 0 ((Proj.mem_basicOpen _ _ _).mpr h0)

private def familyCover {ι : Type} {X : Scheme.{u}} (A : ι → Scheme.{u})
    (b : ∀ i, A i ⟶ X) (hb : ∀ i, IsOpenImmersion (b i))
    (hcover : ∀ x : X, ∃ i, x ∈ Set.range (b i)) : Scheme.OpenCover.{0} X where
  I₀ := ι
  X := A
  f := b
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨hcover, hb⟩

private theorem agree_of_common_generic {C A B X Y S : Scheme.{u}}
    (b : A ⟶ X) (b' : B ⟶ X) [IsOpenImmersion b] [IsOpenImmersion b']
    [IsReduced A]
    (g : C ⟶ A) (g' : C ⟶ B) [IsDominant g]
    (hg : g ≫ b = g' ≫ b')
    (f : A ⟶ Y) (f' : B ⟶ Y) (p : Y ⟶ S) [IsSeparated p]
    (q : X ⟶ S) (h : f ≫ p = b ≫ q) (h' : f' ≫ p = b' ≫ q)
    (hF : g ≫ f = g' ≫ f') :
    pullback.fst b b' ≫ f = pullback.snd b b' ≫ f' := by
  let l := pullback.lift g g' hg
  haveI : IsReduced (pullback b b') := isReduced_of_isOpenImmersion (pullback.fst b b')
  haveI : IsDominant l := by
    haveI : IsDominant (l ≫ pullback.fst b b') :=
      (pullback.lift_fst g g' hg).symm ▸ inferInstanceAs (IsDominant g)
    exact IsDominant.of_comp_of_isOpenImmersion l (pullback.fst b b')
  refine ext_of_isDominant_of_isSeparated p ?_ l ?_
  · simp only [Category.assoc, h, h', pullback.condition_assoc]
  · simpa only [l, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using hF

private theorem genericallyFinite_of_open_chart {V X Y : Scheme.{u}}
    [Nonempty V] [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsSeparated f] (a : V ⟶ Y) (b : V ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] (h : b ≫ f = a) :
    IsGenericallyFinite f := by
  haveI : IsDominant a := ⟨a.isOpenEmbedding.isOpen_range.dense
    (Set.range_nonempty a)⟩
  haveI : IsDominant (b ≫ f) := h ▸ inferInstanceAs (IsDominant a)
  refine ⟨IsDominant.of_comp b f, a.opensRange, ⟨⟨a (Nonempty.some inferInstance),
    Set.mem_range_self _⟩⟩, ?_⟩
  let P := pullback f a
  let p : P ⟶ V := pullback.snd f a
  let q : P ⟶ X := pullback.fst f a
  let s : V ⟶ P := pullback.lift b (𝟙 _) (by simpa using h)
  have hs : s ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  have hsq : s ≫ q = b := pullback.lift_fst _ _ _
  haveI : IsSeparated p := inferInstanceAs (IsSeparated (pullback.snd f a))
  haveI : IsOpenImmersion q := inferInstanceAs (IsOpenImmersion (pullback.fst f a))
  haveI : IsOpenImmersion (s ≫ q) := hsq.symm ▸ inferInstanceAs (IsOpenImmersion b)
  haveI : IsOpenImmersion s := IsOpenImmersion.of_comp s q
  haveI : IsProper (s ≫ p) := hs.symm ▸ inferInstanceAs (IsProper (𝟙 V))
  haveI : IsProper s := IsProper.of_comp s p
  haveI : Nonempty P := Nonempty.map s inferInstance
  haveI : IsIntegral P := isIntegral_of_isOpenImmersion q
  have hsrange : s.opensRange = ⊤ := SetLike.coe_injective <|
    (show IsClopen (Set.range s) from
      ⟨s.isClosedMap.isClosed_range, s.isOpenEmbedding.isOpen_range⟩).eq_univ
      (Set.range_nonempty s)
  haveI : IsIso s := isIso_of_isOpenImmersion_of_opensRange_eq_top s hsrange
  haveI : IsIso (s ≫ p) := hs.symm ▸ inferInstanceAs (IsIso (𝟙 V))
  haveI : IsIso p := IsIso.of_isIso_comp_left (f := s) p
  haveI : IsIso (f ∣_ a.opensRange) :=
    (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _) (morphismRestrictOpensRange f a)).mpr
      (inferInstanceAs (IsIso p))
  infer_instance

/-! ## The map to the projective plane -/

private def planeStandard (k : Type u) [Field k] (i : Fin 3) :
    affine2 k ⟶ projectiveSpace k 2 :=
  chartMap i (standardValues k i) (standardValues_self k i)

private instance standardSpec_iso (k : Type u) [Field k] {n : ℕ} (i : Fin (n + 1)) :
    IsIso (Spec.map (CommRingCat.ofHom (evalChart (k := k) i (standardValues k i)
      (standardValues_self k i ▸ isUnit_one)))) := by
  letI : IsIso (CommRingCat.ofHom (evalChart (k := k) i (standardValues k i)
      (standardValues_self k i ▸ isUnit_one))) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (standardEval_bijective k i)
  infer_instance

private instance planeStandard_open (k : Type u) [Field k] (i : Fin 3) :
    IsOpenImmersion (planeStandard k i) := by
  unfold planeStandard chartMap
  infer_instance

private theorem planeStandard_range (k : Type u) [Field k] (i : Fin 3) :
    (planeStandard k i).opensRange = Proj.basicOpen (grading k 2) (X i) := by
  unfold planeStandard chartMap
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  exact Proj.opensRange_awayι (grading k 2) (X i) (isHomogeneous_X k i) (by decide)

private theorem planeStandard_cover (k : Type u) [Field k] (x : projectiveSpace k 2) :
    ∃ i, x ∈ Set.range (planeStandard k i) := by
  obtain ⟨i, hi⟩ := Proj_coordinates_cover k 2 x
  exact ⟨i, show x ∈ (planeStandard k i).opensRange from (planeStandard_range k i).symm ▸ hi⟩

private def planeCover (k : Type u) [Field k] : (projectiveSpace k 2).OpenCover.{0} :=
  familyCover (fun _ => affine2 k) (planeStandard k) (planeStandard_open k) (planeStandard_cover k)

private theorem chartMap_congr_values {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    {n : ℕ} {i j : Fin (n + 1)} {v w : Fin (n + 1) → R}
    (hi : v i = 1) (hj : w j = 1) (hij : i = j) (hvw : v = w) :
    chartMap (k := k) i v hi = chartMap (k := k) j w hj := by
  subst j
  subst w
  rfl

private theorem standardValues_last (k : Type u) [Field k] (j : Fin 2) :
    standardValues k (2 : Fin 3) j.castSucc = X j := by
  have he : (2 : Fin 3).succAbove j = j.castSucc := by fin_cases j <;> rfl
  rw [← he, standardValues, Fin.insertNth_apply_succAbove]

private theorem Spec_polynomial_smooth (k : Type u) [Field k] (n : ℕ) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k)))) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  change (algebraMap k (MvPolynomial (Fin n) k)).Smooth
  exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩

private theorem plane_smooth (k : Type u) [Field k] : Smooth (projectiveStructure k 2) := by
  haveI (i : (planeCover k).I₀) : IsAffine ((planeCover k).X i) :=
    inferInstanceAs (IsAffine (affine2 k))
  apply HasRingHomProperty.of_source_openCover (P := @Smooth) (planeCover k)
  intro i
  change Fin 3 at i
  have h : Smooth (planeStandard k i ≫ projectiveStructure k 2) := by
    rw [planeStandard, chartMap_over]
    exact Spec_polynomial_smooth k 2
  exact HasRingHomProperty.appTop (P := @Smooth) (planeStandard k i ≫ projectiveStructure k 2) h

private theorem plane_integral (k : Type u) [Field k] : IsIntegral (projectiveSpace k 2) := by
  letI : IsReduced (projectiveSpace k 2) :=
    @IsReduced.of_openCover _ (planeCover k) (fun _ => inferInstanceAs (IsReduced (affine2 k)))
  let η := planeStandard k 2 genericSpec
  have hη (j : Fin 3) : η ∈ Proj.basicOpen (grading k 2) (X j) := by
    change genericSpec ∈ planeStandard k 2 ⁻¹ᵁ Proj.basicOpen (grading k 2) (X j)
    rw [planeStandard, chartMap_preimage]
    change standardValues k (2 : Fin 3) j ∉ (⊥ : Ideal (A2Ring k))
    rw [Ideal.mem_bot]
    fin_cases j
    · change standardValues k (2 : Fin 3) ((0 : Fin 2).castSucc) ≠ 0
      rw [standardValues_last]
      exact X_ne_zero _
    · change standardValues k (2 : Fin 3) ((1 : Fin 2).castSucc) ≠ 0
      rw [standardValues_last]
      exact X_ne_zero _
    · change standardValues k (2 : Fin 3) 2 ≠ 0
      rw [standardValues_self]
      exact one_ne_zero
  have hd : closure ({η} : Set (projectiveSpace k 2)) = Set.univ := by
    rw [← Set.univ_subset_iff]
    intro x _
    obtain ⟨i, q, rfl⟩ := planeStandard_cover k x
    let F := closure ({η} : Set (projectiveSpace k 2))
    let U := (planeStandard k i) ⁻¹ᵁ (planeStandard k 2).opensRange
    have hF : (planeStandard k 2).opensRange.carrier ⊆ F := by
      change Set.range (planeStandard k 2) ⊆ F
      rw [← Set.image_univ, ← closure_genericSpec (R := A2Ring k)]
      simpa only [Set.image_singleton, F, η] using
        image_closure_subset_closure_image (planeStandard k 2).continuous
          (s := ({genericSpec} : Set (affine2 k)))
    have hu : (U : Set (affine2 k)).Nonempty := by
      have hi : η ∈ (planeStandard k i).opensRange := (planeStandard_range k i).symm ▸ hη i
      obtain ⟨p, hp⟩ := hi
      exact ⟨p, show planeStandard k i p ∈ (planeStandard k 2).opensRange from
        hp.symm ▸ Set.mem_range_self genericSpec⟩
    have hdU := U.isOpen.dense hu
    have E : closure (U : Set (affine2 k)) ⊆ (planeStandard k i) ⁻¹' F :=
      closure_minimal (fun z hz => hF hz) (isClosed_closure.preimage (planeStandard k i).continuous)
    apply E
    rw [hdU.closure_eq]
    exact Set.mem_univ q
  letI : IrreducibleSpace (projectiveSpace k 2) :=
    (irreducibleSpace_def _).mpr (by
      change IsIrreducible (Set.univ : Set (projectiveSpace k 2))
      rw [← hd]
      exact isIrreducible_singleton.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private def surfaceStructure (k : Type u) [Field k] :
    surface k ⟶ Spec (CommRingCat.of k) :=
  (surfaceIdeal k).subschemeι ≫ projectiveStructure k 7

private theorem surfaceChart_over (k : Type u) [Field k] (i : Fin 6) :
    surfaceChart k i ≫ surfaceStructure k =
      Spec.map (CommRingCat.ofHom (algebraMap k (A2Ring k))) := by
  rw [surfaceStructure, ← Category.assoc, surfaceChart_fac]
  exact chartMap_over _ _ _

private def surfaceCover (k : Type u) [Field k] : (surface k).OpenCover.{0} :=
  familyCover (fun _ => affine2 k) (surfaceChart k) (surfaceChart_open k) (surfaceChart_cover k)

private theorem surface_smooth (k : Type u) [Field k] : Smooth (surfaceStructure k) := by
  haveI (i : (surfaceCover k).I₀) : IsAffine ((surfaceCover k).X i) :=
    inferInstanceAs (IsAffine (affine2 k))
  apply HasRingHomProperty.of_source_openCover (P := @Smooth) (surfaceCover k)
  intro i
  change Fin 6 at i
  have h : Smooth (surfaceChart k i ≫ surfaceStructure k) := by
    rw [surfaceChart_over]
    exact Spec_polynomial_smooth k 2
  exact HasRingHomProperty.appTop (P := @Smooth) (surfaceChart k i ≫ surfaceStructure k) h

private def planeLocal (k : Type u) [Field k] (i : Fin 6) : affine2 k ⟶ projectiveSpace k 2 :=
  chartMap (planePivot i) (planeValues k i) (planeValues_pivot k i)

private theorem planeLocal_over (k : Type u) [Field k] (i : Fin 6) :
    planeLocal k i ≫ projectiveStructure k 2 =
      Spec.map (CommRingCat.ofHom (algebraMap k (A2Ring k))) :=
  chartMap_over _ _ _

private theorem surfaceGeneric_agree (k : Type u) [Field k] (i j : Fin 6) :
    torusChart k i ≫ surfaceChart k i = torusChart k j ≫ surfaceChart k j := by
  rw [← cancel_mono (surfaceIdeal k).subschemeι, Category.assoc, Category.assoc,
    surfaceChart_fac, surfaceChart_fac]
  apply surfaceGeneric_morphisms
  intro l
  have eq := (torusEval_chartValues k i l).symm.trans (torusEval_chartValues k j l)
  field_simp [mono_ne_zero]
  linear_combination eq

private theorem planeGeneric_agree (k : Type u) [Field k] (i j : Fin 6) :
    torusChart k i ≫ planeLocal k i = torusChart k j ≫ planeLocal k j := by
  simp only [torusChart, planeLocal, chartMap_comp_Spec]
  apply chartMap_scale _ _ _ _ _ _ (mono k (planeChar (planePivot j)) / mono k (planeChar (planePivot i)))
    (div_ne_zero (mono_ne_zero _ _) (mono_ne_zero _ _))
  intro l
  have eq := (torusEval_planeValues k i l).symm.trans (torusEval_planeValues k j l)
  change torusEval k i (planeValues k i l) = _ * torusEval k j (planeValues k j l)
  field_simp [mono_ne_zero]
  linear_combination eq

private theorem planeLocal_agree (k : Type u) [Field k] (i j : Fin 6) :
    pullback.fst (surfaceChart k i) (surfaceChart k j) ≫ planeLocal k i =
      pullback.snd (surfaceChart k i) (surfaceChart k j) ≫ planeLocal k j := by
  haveI := projectiveStructure_proper k 2
  exact agree_of_common_generic (surfaceChart k i) (surfaceChart k j)
    (torusChart k i) (torusChart k j) (surfaceGeneric_agree k i j)
    (planeLocal k i) (planeLocal k j) (projectiveStructure k 2) (surfaceStructure k)
    ((planeLocal_over k i).trans (surfaceChart_over k i).symm)
    ((planeLocal_over k j).trans (surfaceChart_over k j).symm)
    (planeGeneric_agree k i j)

private def surfaceToPlane (k : Type u) [Field k] : surface k ⟶ projectiveSpace k 2 :=
  (surfaceCover k).glueMorphisms (planeLocal k) (planeLocal_agree k)

private theorem surfaceToPlane_fac (k : Type u) [Field k] (i : Fin 6) :
    surfaceChart k i ≫ surfaceToPlane k = planeLocal k i :=
  (surfaceCover k).ι_glueMorphisms (planeLocal k) (planeLocal_agree k) i

private theorem surfaceToPlane_over (k : Type u) [Field k] :
    surfaceToPlane k ≫ projectiveStructure k 2 = surfaceStructure k := by
  apply (surfaceCover k).hom_ext
  intro i
  change Fin 6 at i
  change surfaceChart k i ≫ surfaceToPlane k ≫ projectiveStructure k 2 =
    surfaceChart k i ≫ surfaceStructure k
  rw [← Category.assoc, surfaceToPlane_fac, planeLocal_over, surfaceChart_over]

private theorem surface_proper (k : Type u) [Field k] : IsProper (surfaceStructure k) := by
  haveI := projectiveStructure_proper k 7
  unfold surfaceStructure
  infer_instance

private theorem surfaceToPlane_proper (k : Type u) [Field k] : IsProper (surfaceToPlane k) := by
  haveI := projectiveStructure_proper k 2
  haveI : IsProper (surfaceToPlane k ≫ projectiveStructure k 2) :=
    (surfaceToPlane_over k).symm ▸ surface_proper k
  exact IsProper.of_comp _ (projectiveStructure k 2)

private theorem planeLocal_zero_open (k : Type u) [Field k] : IsOpenImmersion (planeLocal k 0) := by
  let ρ := renameEquiv k (Fin.revPerm : Equiv.Perm (Fin 2))
  have h : ρ.toAlgHom ∘ standardValues k (0 : Fin 3) = planeValues k 0 := by
    funext j
    have hv (l : Fin 2) : standardValues k (0 : Fin 3) l.succ = X l := by
      rw [← Fin.succAbove_zero_apply, standardValues, Fin.insertNth_apply_succAbove]
    have he (l : Fin 3) : planeExp 0 l =
        if l = 0 then (0, 0) else if l = 1 then (0, 1) else (1, 0) := by
      revert l
      decide
    change ρ (standardValues k (0 : Fin 3) j) = planeValues k 0 j
    rw [planeValues, he]
    fin_cases j
    · change ρ (standardValues k (0 : Fin 3) 0) = X 0 ^ 0 * X 1 ^ 0
      rw [standardValues_self, map_one, pow_zero, pow_zero, one_mul]
    · change ρ (standardValues k (0 : Fin 3) ((0 : Fin 2).succ)) = X 0 ^ 0 * X 1 ^ 1
      rw [hv, pow_zero, pow_one, one_mul]
      exact rename_X _ _
    · change ρ (standardValues k (0 : Fin 3) ((1 : Fin 2).succ)) = X 0 ^ 1 * X 1 ^ 0
      rw [hv, pow_zero, pow_one, mul_one]
      exact rename_X _ _
  have hh : planeLocal k 0 = Spec.map (CommRingCat.ofHom ρ.toAlgHom.toRingHom) ≫ planeStandard k 0 := by
    rw [planeStandard, chartMap_comp_Spec]
    unfold planeLocal
    exact chartMap_congr_values _ _ rfl h.symm
  letI : IsIso (CommRingCat.ofHom ρ.toAlgHom.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ρ.bijective
  rw [hh]
  infer_instance

private theorem surfaceToPlane_genericallyFinite (k : Type u) [Field k] :
    IsGenericallyFinite (surfaceToPlane k) := by
  letI : IsIntegral (surface k) := integral_reducedClosure _
  letI := plane_integral k
  letI := surfaceToPlane_proper k
  letI := planeLocal_zero_open k
  exact genericallyFinite_of_open_chart (surfaceToPlane k) (planeLocal k 0) (surfaceChart k 0)
    (surfaceToPlane_fac k 0)

private theorem surface_dim (k : Type u) [Field k] : 1 ≤ topologicalKrullDim (surface k) := by
  refine le_trans ?_ (surfaceChart k 0).isOpenEmbedding.isInducing.topologicalKrullDim_le
  change 1 ≤ topologicalKrullDim (PrimeSpectrum (A2Ring k))
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  change 1 ≤ Order.krullDim (PrimeSpectrum (A2Ring k))
  apply Order.one_le_krullDim_iff.mpr
  have hX : X (0 : Fin 2) ∈ (origin k).asIdeal := Ideal.subset_span (Set.mem_range_self (0 : Fin 2))
  exact ⟨genericSpec, origin k, show (⊥ : Ideal (A2Ring k)) < (origin k).asIdeal from
    bot_lt_iff_ne_bot.mpr (fun h => X_ne_zero (R := k) (0 : Fin 2) (Ideal.mem_bot.mp (h ▸ hX)))⟩

/-! ## The two contracted curves -/

private abbrev A1Ring (k : Type u) [Field k] := MvPolynomial (Fin 1) k

private abbrev affine1 (k : Type u) [Field k] := Spec (CommRingCat.of (A1Ring k))

private def exceptionalLeg : Fin 2 → Fin 2 → Fin 6 := ![![1,2], ![4,3]]

private def axisValues (k : Type u) [Field k] (j : Fin 2) (l : Fin 2) : A1Ring k :=
  if l = j then 0 else X 0

private def axisEval (k : Type u) [Field k] (j : Fin 2) : A2Ring k →ₐ[k] A1Ring k :=
  aeval (axisValues k j)

private theorem axisEval_surjective (k : Type u) [Field k] (j : Fin 2) :
    Function.Surjective (axisEval k j) := by
  apply (AlgHom.range_eq_top _).mp
  rw [← top_le_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  have hl : l = 0 := Subsingleton.elim _ _
  refine ⟨X j.rev, ?_⟩
  change axisEval k j (X j.rev) = X l
  rw [axisEval, aeval_X, hl, axisValues, if_neg]
  fin_cases j <;> decide

private def axis (k : Type u) [Field k] (j : Fin 2) : affine1 k ⟶ affine2 k :=
  Spec.map (CommRingCat.ofHom (axisEval k j).toRingHom)

private instance axis_closed (k : Type u) [Field k] (j : Fin 2) : IsClosedImmersion (axis k j) :=
  IsClosedImmersion.spec_of_surjective _ (axisEval_surjective k j)

private theorem axis_zero (k : Type u) [Field k] (j : Fin 2) (q : affine1 k) :
    X j ∈ (axis k j q).asIdeal := by
  change axisEval k j (X j) ∈ q.asIdeal
  rw [axisEval, aeval_X, axisValues, if_pos rfl]
  exact zero_mem _

private def lineValues (k : Type u) [Field k] (i j : Fin 2) (l : Fin 8) : A1Ring k :=
  if l = vertex (exceptionalLeg i j) then 1
    else if l = vertex (exceptionalLeg i j.rev) then X 0 else 0

private theorem axisEval_chartValues (k : Type u) [Field k] (i j : Fin 2) (l : Fin 8) :
    axisEval k j (chartValues k (exceptionalLeg i j) l) = lineValues k i j l := by
  have ho : exp (exceptionalLeg i j) (vertex (exceptionalLeg i j.rev)) =
      if j = 0 then (0, 1) else (1, 0) := by revert i j; decide
  have hz : (if j = 0 then (exp (exceptionalLeg i j) l).1 else
      (exp (exceptionalLeg i j) l).2) = 0 →
      l = vertex (exceptionalLeg i j) ∨ l = vertex (exceptionalLeg i j.rev) := by
    revert i j l
    decide
  by_cases h : l = vertex (exceptionalLeg i j)
  · subst l
    rw [chartValues_vertex, map_one, lineValues, if_pos rfl]
  by_cases h' : l = vertex (exceptionalLeg i j.rev)
  · subst l
    simp only [lineValues, if_neg h, if_pos rfl, axisEval, chartValues, ho, map_mul, map_pow, aeval_X]
    fin_cases j <;> simp [axisValues, Fin.ext_iff]
  have hpos : (if j = 0 then (exp (exceptionalLeg i j) l).1 else
      (exp (exceptionalLeg i j) l).2) ≠ 0 := fun e => (hz e).elim h h'
  simp only [lineValues, if_neg h, if_neg h', axisEval, chartValues, map_mul, map_pow, aeval_X]
  fin_cases j <;> simp_all [axisValues, Fin.ext_iff, zero_pow]

private theorem axis_ambient (k : Type u) [Field k] (i j : Fin 2) :
    (axis k j ≫ surfaceChart k (exceptionalLeg i j)) ≫ (surfaceIdeal k).subschemeι =
      chartMap (vertex (exceptionalLeg i j)) (lineValues k i j) (by simp [lineValues]) := by
  rw [Category.assoc, surfaceChart_fac, axis, surfaceAmbientChart, chartMap_comp_Spec]
  have h : (axisEval k j) ∘ chartValues k (exceptionalLeg i j) = lineValues k i j :=
    funext (axisEval_chartValues k i j)
  congr 1

private def lineTorus (k : Type u) [Field k] (j : Fin 2) : A1Ring k →ₐ[k] TorusField k :=
  (torusEval k (if j = 0 then 1 else 0)).comp (rename fun _ => 0)

private theorem lineTorus_injective (k : Type u) [Field k] (j : Fin 2) :
    Function.Injective (lineTorus k j) :=
  (torusEval_injective k _).comp (rename_injective _ (fun _ _ _ => Subsingleton.elim _ _))

private theorem lineTorus_X (k : Type u) [Field k] (j : Fin 2) :
    lineTorus k j (X 0) = mono k (if j = 0 then (1,0) else (-1,0)) := by
  rw [lineTorus, AlgHom.comp_apply, rename_X, torusEval_X, if_pos rfl]
  fin_cases j <;> rfl

private def lineTorusSpec (k : Type u) [Field k] (j : Fin 2) : affineTorusField k ⟶ affine1 k :=
  Spec.map (CommRingCat.ofHom (lineTorus k j).toRingHom)

private theorem axes_generic_agree (k : Type u) [Field k] (i : Fin 2) :
    (axis k 1 ≫ surfaceChart k (exceptionalLeg i 1)) genericSpec =
      (axis k 0 ≫ surfaceChart k (exceptionalLeg i 0)) genericSpec := by
  have h (j : Fin 2) : lineTorusSpec k j genericSpec = genericSpec :=
    genericSpec_map _ (lineTorus_injective k j)
  have hc : lineTorusSpec k 1 ≫ (axis k 1 ≫ surfaceChart k (exceptionalLeg i 1)) =
      lineTorusSpec k 0 ≫ (axis k 0 ≫ surfaceChart k (exceptionalLeg i 0)) := by
    rw [← cancel_mono (surfaceIdeal k).subschemeι, Category.assoc (lineTorusSpec k 1),
      Category.assoc (lineTorusSpec k 0), axis_ambient, axis_ambient, lineTorusSpec, lineTorusSpec, chartMap_comp_Spec, chartMap_comp_Spec]
    apply chartMap_scale _ _ _ _ _ _ (mono k (-1,0)) (mono_ne_zero _ _)
    intro l
    have e : mono k (-1,0) * mono k (1,0) = 1 := by
      rw [← mono_add, show (-1,0) + (1,0) = (0 : ℤ × ℤ) by decide, mono_zero]
    fin_cases i <;> fin_cases l <;>
      simp [Function.comp_apply, lineValues, vertex, exceptionalLeg, show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl,
        Fin.ext_iff, lineTorus_X, e]
  have he := congrArg (fun f : affineTorusField k ⟶ surface k => f genericSpec) hc
  simpa only [Scheme.Hom.comp_apply, h] using he

private def exceptionalPoint (k : Type u) [Field k] (i : Fin 2) : surface k :=
  (axis k 0 ≫ surfaceChart k (exceptionalLeg i 0)) genericSpec

private def exceptionalIdeal (k : Type u) [Field k] (i : Fin 2) : (surface k).IdealSheafData :=
  reducedClosureIdeal (exceptionalPoint k i)

private abbrev exceptionalCurve (k : Type u) [Field k] (i : Fin 2) :=
  (exceptionalIdeal k i).subscheme

private theorem exceptionalAffine (k : Type u) [Field k] (i j : Fin 2) :
    ∃ (b : affine1 k ⟶ exceptionalCurve k i) (_ : IsOpenImmersion b),
      b ≫ (exceptionalIdeal k i).subschemeι = axis k j ≫ surfaceChart k (exceptionalLeg i j) ∧
      b.opensRange = (exceptionalIdeal k i).subschemeι ⁻¹ᵁ
        (surfaceChart k (exceptionalLeg i j)).opensRange := by
  have h : surfaceChart k (exceptionalLeg i j) (axis k j genericSpec) = exceptionalPoint k i := by
    fin_cases j
    · rfl
    · exact axes_generic_agree k i
  have hh := reducedClosure_chart (surfaceChart k (exceptionalLeg i j)) (axis k j)
    genericSpec closure_genericSpec
  rw [h] at hh
  exact hh

private theorem exceptionalLocal (k : Type u) [Field k] (i : Fin 2)
    (t : exceptionalCurve k i) :
    ∃ (j : Fin 2) (q : affine1 k), surfaceChart k (exceptionalLeg i j) (axis k j q) =
      (exceptionalIdeal k i).subschemeι t := by
  let x := (exceptionalIdeal k i).subschemeι t
  let p := (surfaceIdeal k).subschemeι x
  have ht : x ∈ closure ({exceptionalPoint k i} : Set (surface k)) := by
    rw [← reducedClosureIdeal_support]
    exact t.property
  have hp : p ∈ closure ({(surfaceIdeal k).subschemeι (exceptionalPoint k i)} :
      Set (projectiveSpace k 7)) := by
    rw [← Set.image_singleton]
    exact image_closure_subset_closure_image (surfaceIdeal k).subschemeι.continuous ⟨x, ht, rfl⟩
  obtain ⟨l, hl⟩ := Proj_coordinates_cover k 7 p
  have hv : ∃ j, l = vertex (exceptionalLeg i j) := by
    by_contra! hn
    have hη : (surfaceIdeal k).subschemeι (exceptionalPoint k i) ∈
        (Proj.basicOpen (grading k 7) (X l)).compl := by
      change ¬ (((axis k 0 ≫ surfaceChart k (exceptionalLeg i 0)) ≫
        (surfaceIdeal k).subschemeι) genericSpec ∈ Proj.basicOpen (grading k 7) (X l))
      rw [axis_ambient]
      change ¬ genericSpec ∈ chartMap (vertex (exceptionalLeg i 0)) (lineValues k i 0)
        (by simp [lineValues]) ⁻¹ᵁ Proj.basicOpen (grading k 7) (X l)
      rw [chartMap_preimage]
      have hh : lineValues k i 0 l = 0 := by
        simp only [lineValues, if_neg (hn 0), show (0 : Fin 2).rev = 1 from rfl, if_neg (hn 1)]
      rw [hh, PrimeSpectrum.basicOpen_zero]
      exact fun h => h
    exact closure_minimal (Set.singleton_subset_iff.mpr hη)
      (Proj.basicOpen (grading k 7) (X l)).compl.isClosed hp hl
  obtain ⟨j, rfl⟩ := hv
  obtain ⟨b, hb, hfac, hr⟩ := exceptionalAffine k i j
  have hb' : t ∈ b.opensRange := by
    rw [hr, surfaceChart_range]
    exact hl
  obtain ⟨q, hq⟩ := hb'
  refine ⟨j, q, ?_⟩
  have he := congrArg (fun f : affine1 k ⟶ surface k => f q) hfac
  simpa only [Scheme.Hom.comp_apply, hq] using he.symm

private def legEval (k : Type u) [Field k] (i j : Fin 2) : A2Ring k →ₐ[k] A2Ring k :=
  aeval (fun l : Fin 2 => planeValues k (exceptionalLeg i j) l.castSucc)

private theorem legValues_w (k : Type u) [Field k] (i j : Fin 2) :
    legEval k i j (X i) = if j = 0 then X 0 else X 0 * X 1 := by
  have he : planeExp (exceptionalLeg i j) i.castSucc = if j = 0 then (1, 0) else (1, 1) := by
    revert i j
    decide
  rw [legEval, aeval_X, planeValues, he]
  by_cases h : j = 0 <;> simp [h]

private theorem legValues_wv (k : Type u) [Field k] (i j : Fin 2) :
    legEval k i j (X i.rev) =
      (if j = 0 then X 0 else X 0 * X 1) * (if j = 0 then X 0 * X 1 else X 1) := by
  have he : planeExp (exceptionalLeg i j) i.rev.castSucc = if j = 0 then (2, 1) else (1, 2) := by
    revert i j
    decide
  rw [legEval, aeval_X, planeValues, he]
  by_cases h : j = 0 <;> simp [h] <;> ring

private theorem leg_plane (k : Type u) [Field k] (i j : Fin 2) :
    planeLocal k (exceptionalLeg i j) =
      Spec.map (CommRingCat.ofHom (legEval k i j).toRingHom) ≫ planeStandard k 2 := by
  rw [planeStandard, chartMap_comp_Spec]
  have hp : planePivot (exceptionalLeg i j) = 2 := by revert i j; decide
  have h : (legEval k i j) ∘ standardValues k (2 : Fin 3) = planeValues k (exceptionalLeg i j) := by
    funext l
    fin_cases l
    · change legEval k i j (standardValues k (2 : Fin 3) ((0 : Fin 2).castSucc)) = _
      rw [standardValues_last, legEval, aeval_X]
      rfl
    · change legEval k i j (standardValues k (2 : Fin 3) ((1 : Fin 2).castSucc)) = _
      rw [standardValues_last, legEval, aeval_X]
      rfl
    · change legEval k i j (standardValues k (2 : Fin 3) 2) = planeValues k (exceptionalLeg i j) 2
      rw [standardValues_self, map_one]
      simpa only [hp] using (planeValues_pivot k (exceptionalLeg i j)).symm
  unfold planeLocal
  exact chartMap_congr_values _ _ hp h.symm

private theorem exceptionalParameters_mem (k : Type u) [Field k] (j : Fin 2) (q : affine1 k) :
    (if j = 0 then X 0 else X 0 * X 1) ∈ (axis k j q).asIdeal ∧
      (if j = 0 then X 0 * X 1 else X 1) ∈ (axis k j q).asIdeal := by
  fin_cases j
  · change X 0 ∈ (axis k 0 q).asIdeal ∧ X 0 * X 1 ∈ (axis k 0 q).asIdeal
    exact ⟨axis_zero k 0 q, (axis k 0 q).asIdeal.mul_mem_right _ (axis_zero k 0 q)⟩
  · change X 0 * X 1 ∈ (axis k 1 q).asIdeal ∧ X 1 ∈ (axis k 1 q).asIdeal
    exact ⟨(axis k 1 q).asIdeal.mul_mem_left _ (axis_zero k 1 q), axis_zero k 1 q⟩

private theorem exceptional_maps_origin (k : Type u) [Field k] (i j : Fin 2) (q : affine1 k) :
    Spec.map (CommRingCat.ofHom (legEval k i j).toRingHom) (axis k j q) = origin k := by
  let y := Spec.map (CommRingCat.ofHom (legEval k i j).toRingHom) (axis k j q)
  have h (l : Fin 2) : X l ∈ y.asIdeal := by
    change legEval k i j (X l) ∈ (axis k j q).asIdeal
    obtain ⟨hw, hv⟩ := exceptionalParameters_mem k j q
    by_cases hl : l = i
    · rwa [hl, legValues_w]
    have hr : l = i.rev := by
      fin_cases i <;> fin_cases l <;> first | rfl | exact (hl rfl).elim
    rw [hr, legValues_wv]
    exact (axis k j q).asIdeal.mul_mem_right _ hw
  apply PrimeSpectrum.ext
  exact (Ideal.IsMaximal.eq_of_le (origin_isMaximal k) y.isPrime.ne_top
    (Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact h l))).symm

private theorem affine1_nontrivial (k : Type u) [Field k] : Nontrivial (affine1 k) := by
  let p : affine1 k := PrimeSpectrum.comap (constantCoeff : A1Ring k →+* k) genericSpec
  refine ⟨⟨p, genericSpec, fun he => MvPolynomial.X_ne_zero (R := k) (0 : Fin 1) ?_⟩⟩
  apply Ideal.mem_bot.mp
  change X 0 ∈ (genericSpec : affine1 k).asIdeal
  rw [← he]
  change constantCoeff (X (0 : Fin 1) : A1Ring k) ∈ (⊥ : Ideal k)
  simp

private theorem exceptional_nontrivial (k : Type u) [Field k] (i : Fin 2) :
    Nontrivial (exceptionalCurve k i) := by
  obtain ⟨b, hb, -, -⟩ := exceptionalAffine k i 0
  letI := affine1_nontrivial k
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (affine1 k)
  exact ⟨⟨b x, b y, fun h => hxy (b.isOpenEmbedding.injective h)⟩⟩

private def actual_charts (k : Type u) [Field k] :
    BlowupCharts k (surfaceStructure k) (projectiveStructure k 2) (surfaceToPlane k) := by
  haveI := projectiveStructure_proper k 2
  haveI := surface_proper k
  let a := planeStandard k 2
  haveI : IsOpenImmersion a := planeStandard_open k 2
  have ha : a ≫ projectiveStructure k 2 = Spec.map (CommRingCat.ofHom (algebraMap k (A2Ring k))) :=
    chartMap_over _ _ _
  obtain ⟨hoc, hoh⟩ := origin_in_chart (projectiveStructure k 2) a ha
  refine {
    a := a
    a_open := inferInstance
    a_over := ha
    origin := origin k
    origin_eq := rfl
    origin_maximal := origin_isMaximal k
    origin_closed := hoc
    origin_coheight := hoh
    E := exceptionalCurve k
    e := fun i => (exceptionalIdeal k i).subschemeι
    e_closed := fun _ => inferInstance
    e_integral := fun i => integral_reducedClosure (exceptionalPoint k i)
    e_nontrivial := exceptional_nontrivial k
    e_proper := fun _ => inferInstance
    e_origin := ?_
    chart := ?_ }
  · intro i t
    obtain ⟨j, q, h⟩ := exceptionalLocal k i t
    rw [← h, ← Scheme.Hom.comp_apply, surfaceToPlane_fac, leg_plane, Scheme.Hom.comp_apply,
      exceptional_maps_origin]
  · intro i t
    obtain ⟨j, q, h⟩ := exceptionalLocal k i t
    obtain ⟨hw, hv⟩ := exceptionalParameters_mem k j q
    refine ⟨A2Ring k, inferInstance, inferInstance, surfaceChart k (exceptionalLeg i j), inferInstance,
      axis k j q, legEval k i j, _, _, h, ?_, hw, hv, legValues_w k i j, legValues_wv k i j⟩
    rw [surfaceToPlane_fac, leg_plane]

private theorem blowup_example (k : Type u) [Field k] : Nonempty (BlowupExample k) := by
  refine ⟨{
    X := surface k
    Y := projectiveSpace k 2
    pX := surfaceStructure k
    pY := projectiveStructure k 2
    integral_X := integral_reducedClosure _
    integral_Y := plane_integral k
    smooth_X := surface_smooth k
    smooth_Y := plane_smooth k
    projective_X := ⟨7, (surfaceIdeal k).subschemeι, inferInstance, rfl⟩
    projective_Y := ⟨2, 𝟙 _, inferInstance, Category.id_comp _⟩
    dim_X := surface_dim k
    f := surfaceToPlane k
    f_over := surfaceToPlane_over k
    f_proper := surfaceToPlane_proper k
    f_finite := surfaceToPlane_genericallyFinite k
    charts := actual_charts k }⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_353550.main) := by
  intro h
  obtain ⟨B⟩ := blowup_example (ULift ℚ)
  letI := B.integral_X
  letI := B.integral_Y
  letI := B.smooth_X
  letI := B.smooth_Y
  letI := B.f_proper
  obtain ⟨I, hI, hA, hJ, hS⟩ :=
    h B.pX B.pY B.projective_X B.projective_Y B.dim_X B.f B.f_over B.f_proper B.f_finite
  letI := hS
  exact blowup_obstruction B.charts I hI hA hJ
