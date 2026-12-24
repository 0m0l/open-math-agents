import OMAStatements.S_mo_135436

/-
Crux. For every d, k, n : ℕ, every subset V of the complex projective space
of degree-d coefficient vectors satisfying SmoothSubvariety V k, every
degree-d monomial a, and every minimal prime P of the vanishing ideal of the
affine set of all (f, p₁, …, pₙ) with f in representatives V, f(a) ≠ 0,
and evaluate f pᵢ = 0 for every i, the fraction field of the polynomial
coordinate ring modulo P has transcendence degree over ℂ at most k + 1 + 2n.
This is the incidence dimension bound in Huizenga's MathOverflow answer.
-/

open scoped BigOperators Cardinal LinearAlgebra.Projectivization
open OMA.S_mo_135436 MvPolynomial

namespace OMA.Mo135436

open Set AlgebraicIndependent

private abbrev IncVars (d n : ℕ) := DegreeMonomial d ⊕ (Fin n × Fin 3)

private def incidence {d n : ℕ} (V : Set (ℙ ℂ (Coefficients d)))
    (a : DegreeMonomial d) : Set (IncVars d n → ℂ) :=
  {x | (fun b => x (Sum.inl b)) ∈ representatives V ∧
    x (Sum.inl a) ≠ 0 ∧
    ∀ i, evaluate (fun b => x (Sum.inl b)) (fun j => x (Sum.inr (i, j))) = 0}

private abbrev CoordField {σ : Type} (P : Ideal (MvPolynomial σ ℂ)) :=
  FractionRing (MvPolynomial σ ℂ ⧸ P)

private noncomputable def genericCoord {σ : Type} (P : Ideal (MvPolynomial σ ℂ)) (j : σ) :
    CoordField P :=
  algebraMap _ _ (Ideal.Quotient.mk P (X j))

private theorem aeval_genericCoord {σ : Type} (P : Ideal (MvPolynomial σ ℂ)) :
    aeval (genericCoord P) =
      (IsScalarTower.toAlgHom ℂ (MvPolynomial σ ℂ ⧸ P) (CoordField P)).comp
        (Ideal.Quotient.mkₐ ℂ P) := by
  ext j
  simp [genericCoord]

private theorem genericCoord_eval_eq_zero {σ : Type} {P : Ideal (MvPolynomial σ ℂ)}
    [P.IsPrime] (F : MvPolynomial σ ℂ) :
    aeval (genericCoord P) F = 0 ↔ F ∈ P := by
  rw [aeval_genericCoord, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]

private theorem height_comap_ge {A B : Type} [CommRing A] [CommRing B]
    [IsNoetherianRing B] (g : A →+* B) (hg : Function.Surjective g)
    (q : Ideal B) [q.IsPrime] : q.height ≤ (q.comap g).height := by
  obtain ⟨s, hs, hn⟩ := q.exists_ltSeries_length_eq_height
  let t := s.map (PrimeSpectrum.comap g) (RingHom.strictMono_comap_of_surjective hg)
  rw [← hn, (⟨q.comap g, inferInstance⟩ : PrimeSpectrum A).height_eq_orderHeight]
  have ht : t.last = ⟨q.comap g, inferInstance⟩ := by
    rw [show t.last = PrimeSpectrum.comap g s.last by simp [t], hs]
    rfl
  have h := Order.length_le_height (show t.last ≤ t.last from le_rfl)
  rw [ht] at h
  exact h

private theorem eval_ker_height {n : ℕ} (x : Fin n → ℂ) :
    (RingHom.ker (aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ)).height = n := by
  classical
  let A := MvPolynomial (Fin n) ℂ
  let shift (v : Fin n → ℂ) : A →ₐ[ℂ] A := aeval fun i => X i + C (v i)
  have hs (v w : Fin n → ℂ) : (shift v).comp (shift w) = shift (v + w) := by
    ext1 i
    change shift v (shift w (X i)) = shift (v + w) (X i)
    have hx (u : Fin n → ℂ) : shift u (X i) = X i + C (u i) := aeval_X _ _
    have hc (r : ℂ) : shift v (C r) = C r := (shift v).commutes r
    rw [hx w, map_add, hx v, hc, hx (v + w), Pi.add_apply, map_add, add_assoc]
  have h0 : shift 0 = AlgHom.id ℂ A := by
    ext1 i
    change shift 0 (X i) = X i
    rw [show shift 0 (X i) = X i + C ((0 : Fin n → ℂ) i) from aeval_X _ _]
    simp
  let e (v : Fin n → ℂ) : A ≃ₐ[ℂ] A :=
    AlgEquiv.ofAlgHom (shift v) (shift (-v))
      (by rw [hs, add_neg_cancel, h0]) (by rw [hs, neg_add_cancel, h0])
  have he (v : Fin n → ℂ) :
      (aeval (0 : Fin n → ℂ)).comp (e v).toAlgHom = (aeval v : A →ₐ[ℂ] ℂ) := by
    ext1 i
    change aeval (0 : Fin n → ℂ) (shift v (X i)) = _
    rw [show shift v (X i) = X i + C (v i) from aeval_X _ _]
    simp [MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  have h (v : Fin n → ℂ) :
      (RingHom.ker (aeval v : A →ₐ[ℂ] ℂ)).height =
        (RingHom.ker (aeval (0 : Fin n → ℂ) : A →ₐ[ℂ] ℂ)).height := by
    have eq : RingHom.ker (aeval v : A →ₐ[ℂ] ℂ) =
        (RingHom.ker (aeval (0 : Fin n → ℂ) : A →ₐ[ℂ] ℂ)).comap (e v).toRingEquiv := by
      ext f
      simp only [RingHom.mem_ker, Ideal.mem_comap, AlgHom.toRingHom_eq_coe]
      exact (congrArg (fun y : ℂ => y = 0) (DFunLike.congr_fun (he v).symm f)).to_iff
    rw [eq, RingEquiv.height_comap]
  have hmax (I : Ideal A) (hi : I.IsMaximal) :
      I.height = (RingHom.ker (aeval (0 : Fin n → ℂ) : A →ₐ[ℂ] ℂ)).height := by
    obtain ⟨v, hv⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hi
    have : I = RingHom.ker (aeval v : A →ₐ[ℂ] ℂ) := by
      rw [hv]
      ext f
      exact MvPolynomial.mem_vanishingIdeal_singleton_iff v f
    rw [this, h]
  have hr : ringKrullDim A = (n : WithBot ℕ∞) := by
    simp [A, MvPolynomial.ringKrullDim_of_isNoetherianRing]
  have hz : (RingHom.ker (aeval (0 : Fin n → ℂ) : A →ₐ[ℂ] ℂ)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun z => ⟨C z, by simp⟩)
  have hi : (⨆ (I : Ideal A) (_ : I.IsMaximal), I.height) =
      (RingHom.ker (aeval (0 : Fin n → ℂ) : A →ₐ[ℂ] ℂ)).height :=
    le_antisymm (iSup_le fun I => iSup_le fun hI => (hmax I hI).le)
      (le_iSup_of_le _ (le_iSup_of_le hz le_rfl))
  have hh := Ideal.sup_isMaximal_height_eq_ringKrullDim (R := A)
  rw [hi, hr] at hh
  exact (h x).trans (WithBot.coe_injective hh)

/-- Noether normalization and going down bound transcendence degree by the height at a point. -/
private theorem trdeg_le_point_height {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] (e : A →ₐ[ℂ] ℂ) (n : ℕ)
    (h : (RingHom.ker e).height ≤ n) : Algebra.trdeg ℂ A ≤ n := by
  obtain ⟨m, g, hg, hgi⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let B := MvPolynomial (Fin m) ℂ
  letI : Algebra B A := g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ B A := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  letI : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).2 hg
  letI : Algebra.IsIntegral B A := ⟨hgi⟩
  letI : Algebra.IsAlgebraic B A := ⟨fun y => (Algebra.IsIntegral.isIntegral y).isAlgebraic⟩
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  have ht : Algebra.trdeg ℂ A = m := by
    rw [← trdeg_add_eq (A := A) ℂ B, trdeg_eq_zero (R := B) (A := A), add_zero]
    simp [B, MvPolynomial.trdeg_of_isDomain]
  let q := RingHom.ker e
  let p := RingHom.ker (e.comp g)
  letI : q.IsPrime := RingHom.ker_isPrime _
  letI : p.IsPrime := RingHom.ker_isPrime _
  letI : q.LiesOver p := ⟨rfl⟩
  have hp : p.height = m := by
    let x : Fin m → ℂ := fun i => e (g (X i))
    have hx : e.comp g = aeval x := by ext1 i; simp [x]
    simpa [p, hx] using eval_ker_height x
  have heq := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p q
  have hle : p.height ≤ q.height := by
    rw [heq]
    exact le_add_right le_rfl
  rw [hp] at hle
  have hmn : m ≤ n := by exact_mod_cast hle.trans h
  exact ht.trans_le (by exact_mod_cast hmn)

/-- A minimal component of the closure contains a point of the original set. -/
private theorem minimalPrime_has_point {σ : Type} [Finite σ] (S : Set (σ → ℂ))
    (P : Ideal (MvPolynomial σ ℂ)) [P.IsPrime] (hP : P ∈ (vanishingIdeal ℂ S).minimalPrimes) :
    ∃ x ∈ S, P ≤ RingHom.ker (eval x : MvPolynomial σ ℂ →+* ℂ) := by
  classical
  by_contra! h
  let I := vanishingIdeal ℂ S
  letI : Fintype I.minimalPrimes := I.finite_minimalPrimes_of_isNoetherianRing.fintype
  have hex (Q : I.minimalPrimes) : ∃ F : MvPolynomial σ ℂ, F ∉ P ∧ (Q.val ≠ P → F ∈ Q.val) := by
    by_cases e : Q.val = P
    · exact ⟨1, Ideal.IsPrime.one_notMem inferInstance, fun hn => (hn e).elim⟩
    · have hn : ¬ Q.val ≤ P := fun hle => e (hle.antisymm (hP.2 Q.property.1 hle))
      obtain ⟨F, hFQ, hFP⟩ := Set.not_subset.mp hn
      exact ⟨F, hFP, fun _ => hFQ⟩
  choose F hFn hFm using hex
  have hprod : (∏ Q, F Q) ∉ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun Q _ hn => hFn Q (Ideal.Quotient.eq_zero_iff_mem.mp hn)
  apply hprod
  apply hP.1.2
  intro x hx
  let Q := RingHom.ker (eval x : MvPolynomial σ ℂ →+* ℂ)
  letI : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨R, hR, hRQ⟩ := Ideal.exists_minimalPrimes_le (show I ≤ Q from fun f hf => hf x hx)
  have hne : R ≠ P := fun he => h x hx (he ▸ hRQ)
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨R, hR⟩) (hRQ (hFm ⟨R, hR⟩ hne))

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem coefficient_trdeg {d k n : ℕ} {V : Set (ℙ ℂ (Coefficients d))}
    (hV : SmoothSubvariety V k) (a : DegreeMonomial d)
    (P : Ideal (MvPolynomial (IncVars d n) ℂ)) [P.IsPrime]
    (hP : P ∈ (vanishingIdeal ℂ (incidence V a)).minimalPrimes)
    {x : IncVars d n → ℂ} (hx : x ∈ incidence V a)
    (hxP : P ≤ RingHom.ker (eval x : MvPolynomial (IncVars d n) ℂ →+* ℂ)) :
    Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (Set.range (genericCoord P ∘ Sum.inl))) ≤
      (k + 1 : ℕ) := by
  let f : DegreeMonomial d → CoordField P := genericCoord P ∘ Sum.inl
  let g : MvPolynomial (DegreeMonomial d) ℂ →ₐ[ℂ] CoordField P := aeval f
  let A := g.range
  let I := vanishingIdeal ℂ (representatives V)
  let u : representatives V := ⟨x ∘ Sum.inl, hx.1⟩
  have hI : I ≤ RingHom.ker g := by
    intro F hF
    change aeval f F = 0
    rw [← aeval_rename]
    apply (genericCoord_eval_eq_zero _).2
    apply hP.1.2
    intro y hy
    change eval y (rename Sum.inl F) = 0
    rw [eval_rename]
    exact hF _ hy.1
  have hu : RingHom.ker g ≤ RingHom.ker (aeval u.val) := by
    intro F hF
    change aeval u.val F = 0
    change aeval f F = 0 at hF
    rw [← aeval_rename] at hF
    have hz := hxP ((genericCoord_eval_eq_zero _).1 hF)
    change eval x (rename Sum.inl F) = 0 at hz
    change eval (x ∘ Sum.inl) F = 0
    simpa only [eval_rename] using hz
  let v : (MvPolynomial (DegreeMonomial d) ℂ ⧸ I) →ₐ[ℂ] A :=
    Ideal.Quotient.liftₐ I g.rangeRestrict (fun F hF => Subtype.ext (hI hF))
  let ev : MvPolynomial (DegreeMonomial d) ℂ →ₐ[ℂ] ℂ := aeval u.val
  have hev : RingHom.ker g.rangeRestrict.toRingHom ≤ RingHom.ker ev.toRingHom :=
    fun _ hF => hu (congrArg Subtype.val hF)
  let e : A →ₐ[ℂ] ℂ := g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective ev hev
  have hsurj : Function.Surjective v := by
    intro y
    obtain ⟨F, hF⟩ := g.rangeRestrict_surjective y
    exact ⟨Ideal.Quotient.mk I F, hF⟩
  have hker : (RingHom.ker e).comap v.toRingHom = pointIdeal (representatives V) u := by
    ext y
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
    change e (g.rangeRestrict F) = 0 ↔ eval u.val F = 0
    rw [show e (g.rangeRestrict F) = ev F from
      AlgHom.liftOfSurjective_apply g.rangeRestrict g.rangeRestrict_surjective ev hev F]
    rfl
  letI : Algebra.FiniteType ℂ A := Algebra.FiniteType.of_surjective g.rangeRestrict g.rangeRestrict_surjective
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  letI : (RingHom.ker e).IsPrime := RingHom.ker_isPrime _
  have hheight := height_comap_ge v.toRingHom hsurj (RingHom.ker e)
  have hp := (hV.2.2 u).1
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (pointIdeal (representatives V) u)
    (Localization.AtPrime (pointIdeal (representatives V) u))] at hp
  rw [hker, WithBot.coe_injective hp] at hheight
  have hA := trdeg_le_point_height e (k + 1) hheight
  let B := Algebra.adjoin ℂ (Set.range f)
  let K := IntermediateField.adjoin ℂ (Set.range f)
  have hB : A = B := MvPolynomial.aeval_range f
  rw [hB] at hA
  change Algebra.trdeg ℂ K ≤ _
  letI : FaithfulSMul ℂ B := (faithfulSMul_iff_algebraMap_injective ℂ B).2
    (fun _ _ h => (algebraMap ℂ (CoordField P)).injective (congrArg Subtype.val h))
  have hT := trdeg_add_eq (A := K) ℂ B
  rw [trdeg_eq_zero (R := B) (A := K), add_zero] at hT
  exact hT.symm.le.trans hA

private theorem block_rank {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : Fin 3 → L) (hx : ¬ AlgebraicIndependent K x) :
    (matroid K L).cRk (range x) ≤ 2 := by
  classical
  obtain ⟨B, hB⟩ := (matroid K L).exists_isBasis (range x)
  rw [← hB.cardinalMk_eq_cRk]
  have hi : AlgebraicIndependent K (Subtype.val : B → L) := matroid_indep_iff.mp hB.indep
  have hs (b : B) : ∃ j : Fin 3, x j = b.val := hB.subset b.property
  choose j hj using hs
  have hj' : Function.Injective j := fun b b' h => Subtype.ext ((hj b).symm.trans ((congrArg x h).trans (hj b')))
  letI := Fintype.ofInjective j hj'
  have hcard : Fintype.card B ≤ 3 := by
    simpa using Fintype.card_le_of_injective j hj'
  have hne : Fintype.card B ≠ 3 := by
    intro h
    have hb : Function.Bijective j :=
      (Fintype.bijective_iff_injective_and_card j).2 ⟨hj', by simpa using h⟩
    let e := Equiv.ofBijective j hb
    apply hx
    convert hi.comp e.symm e.symm.injective using 1
    funext i
    change x i = (e.symm i).val
    rw [← hj (e.symm i)]
    exact congrArg x (e.apply_symm_apply i).symm
  rw [Cardinal.mk_fintype]
  exact_mod_cast (show Fintype.card B ≤ 2 by omega)

/-- Adding a block of three dependent coordinates increases rank by at most two. -/
private theorem trdeg_blocks {K L : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (x : Fin n → Fin 3 → L) (hx : ∀ i, ¬ AlgebraicIndependent K (x i))
    (hg : Algebra.IsAlgebraic (Algebra.adjoin K (range fun ij : Fin n × Fin 3 => x ij.1 ij.2)) L) :
    Algebra.trdeg K L ≤ (2 * n : ℕ) := by
  classical
  let M := matroid K L
  have h (t : Finset (Fin n)) : M.cRk (⋃ i ∈ t, range (x i)) ≤ (2 * t.card : ℕ) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.card_empty, mul_zero, Nat.cast_zero]
      obtain ⟨B, hB⟩ := M.exists_isBasis (∅ : Set L)
      have hB' : B = ∅ := Set.subset_empty_iff.mp hB.subset
      subst B
      rw [← hB.cardinalMk_eq_cRk]
      simp
    | @insert i t hi ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi, Nat.mul_succ, Nat.cast_add]
      calc
        _ ≤ M.cRk (range (x i) ∩ (⋃ j ∈ t, range (x j))) +
            M.cRk (range (x i) ∪ (⋃ j ∈ t, range (x j))) := by exact le_add_left le_rfl
        _ ≤ _ := (M.cRk_inter_add_cRk_union_le _ _).trans
          ((add_le_add (block_rank (x i) (hx i)) ih).trans_eq (add_comm _ _))
  have he : (⋃ i ∈ (Finset.univ : Finset (Fin n)), range (x i)) =
      range (fun ij : Fin n × Fin 3 => x ij.1 ij.2) := by
    ext z
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_range, Prod.exists]
  have hs : M.Spanning (range fun ij : Fin n × Fin 3 => x ij.1 ij.2) :=
    matroid_spanning_iff.mpr hg
  have hbound := h Finset.univ
  rw [he, ← M.cRk_closure, hs.closure_eq, M.cRk_ground, matroid_cRank_eq] at hbound
  simpa using hbound

private noncomputable def exponent {d : ℕ} (a : OMA.S_mo_135436.DegreeMonomial d) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a.val

private theorem exponent_inj {d : ℕ} : Function.Injective (@exponent d) := by
  intro a b h
  exact Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h)

private noncomputable def curvePolynomial {R : Type} [CommSemiring R] {d : ℕ}
    (f : OMA.S_mo_135436.DegreeMonomial d → R) : MvPolynomial (Fin 3) R :=
  ∑ a, monomial (exponent a) (f a)

private theorem curvePolynomial_coeff {R : Type} [CommSemiring R] {d : ℕ}
    (f : OMA.S_mo_135436.DegreeMonomial d → R) (a : OMA.S_mo_135436.DegreeMonomial d) :
    (curvePolynomial f).coeff (exponent a) = f a := by
  classical
  rw [curvePolynomial, coeff_sum]
  simp [coeff_monomial, exponent_inj.eq_iff]

private theorem curvePolynomial_aeval {R L : Type} [CommSemiring R] [CommSemiring L]
    [Algebra R L] {d : ℕ} (f : OMA.S_mo_135436.DegreeMonomial d → R) (p : Fin 3 → L) :
    aeval p (curvePolynomial f) = ∑ a, algebraMap R L (f a) * ∏ j, p j ^ a.val j := by
  simp [curvePolynomial, aeval_monomial, Finsupp.prod_fintype, exponent]

private theorem incidence_trdeg {d k n : ℕ} {V : Set (ℙ ℂ (Coefficients d))}
    (hV : SmoothSubvariety V k) (a : DegreeMonomial d)
    (P : Ideal (MvPolynomial (IncVars d n) ℂ)) [P.IsPrime]
    (hP : P ∈ (vanishingIdeal ℂ (incidence V a)).minimalPrimes) :
    Algebra.trdeg ℂ (CoordField P) ≤ (k + 1 + 2 * n : ℕ) := by
  classical
  obtain ⟨x, hx, hxP⟩ := minimalPrime_has_point (incidence V a) P hP
  let L := CoordField P
  let f : DegreeMonomial d → L := genericCoord P ∘ Sum.inl
  let z (i : Fin n) (j : Fin 3) : L := genericCoord P (Sum.inr (i, j))
  let K := IntermediateField.adjoin ℂ (Set.range f)
  have hfK (b : DegreeMonomial d) : f b ∈ K :=
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self b)
  have hf : f a ≠ 0 := by
    intro e
    have he : aeval (genericCoord P) (X (Sum.inl a)) = 0 := (MvPolynomial.aeval_X (R := ℂ) (genericCoord P) (Sum.inl a)).trans e
    have hz := hxP ((genericCoord_eval_eq_zero _).1 he)
    change eval x (X (Sum.inl a)) = 0 at hz
    exact hx.2.1 ((eval_X (f := x) (Sum.inl a)).symm.trans hz)
  have hK : Algebra.trdeg ℂ K ≤ (k + 1 : ℕ) := coefficient_trdeg hV a P hP hx hxP
  have hz (i : Fin n) : ¬ AlgebraicIndependent K (z i) := by
    let H : MvPolynomial (IncVars d n) ℂ :=
      ∑ b : DegreeMonomial d, X (Sum.inl b) * ∏ j : Fin 3, X (Sum.inr (i, j)) ^ b.val j
    have hH : H ∈ P := by
      apply hP.1.2
      intro y hy
      change eval y H = 0
      simpa only [H, map_sum, map_mul, map_prod, map_pow, eval_X, evaluate] using hy.2.2 i
    let fK (b : DegreeMonomial d) : K := ⟨f b, hfK b⟩
    have hF : aeval (z i) (curvePolynomial fK) = 0 := by
      have he := (genericCoord_eval_eq_zero H).2 hH
      simpa only [curvePolynomial_aeval, H, map_sum, map_mul, map_prod, map_pow,
        aeval_X, fK, IntermediateField.algebraMap_apply, f, z, Function.comp_apply] using he
    intro hi
    have hzero := (algebraicIndependent_iff.mp hi) _ hF
    apply hf
    have hc := congrArg (coeff (exponent a)) hzero
    rw [curvePolynomial_coeff, coeff_zero] at hc
    exact congrArg Subtype.val hc
  -- The coefficient field and the point coordinates generate the incidence field.
  let B := Algebra.adjoin K (Set.range fun ij : Fin n × Fin 3 => z ij.1 ij.2)
  have hvars (j : IncVars d n) : genericCoord P j ∈ B := by
    rcases j with b | ⟨i, j⟩
    · exact B.algebraMap_mem (⟨f b, hfK b⟩ : K)
    · exact Algebra.subset_adjoin (Set.mem_range_self (i, j))
  have himage (u : MvPolynomial (IncVars d n) ℂ ⧸ P) : algebraMap _ L u ∈ B := by
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective u
    let v (j : IncVars d n) : B.restrictScalars ℂ := ⟨genericCoord P j, hvars j⟩
    have he : (B.restrictScalars ℂ).val.comp (aeval v) = aeval (genericCoord P) := by
      ext1 j
      simp [MvPolynomial.aeval_X, v]
    have h : aeval (genericCoord P) F ∈ B := by
      rw [← he, AlgHom.comp_apply]
      exact (aeval v F).property
    rwa [aeval_genericCoord] at h
  have hfrac : IsFractionRing B L := IsFractionRing.of_field B L (by
    intro w
    obtain ⟨u, v, _, he⟩ := IsFractionRing.div_surjective (MvPolynomial (IncVars d n) ℂ ⧸ P) w
    exact ⟨⟨_, himage u⟩, ⟨_, himage v⟩, he.symm⟩)
  have hL : Algebra.trdeg K L ≤ (2 * n : ℕ) :=
    trdeg_blocks z hz (IsLocalization.isAlgebraic L (nonZeroDivisors B))
  letI : FaithfulSMul ℂ K := (faithfulSMul_iff_algebraMap_injective ℂ K).2 (algebraMap ℂ K).injective
  letI : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective K L).2 (algebraMap K L).injective
  have hT := trdeg_add_eq (A := L) ℂ K
  change Algebra.trdeg ℂ L ≤ _
  refine hT.symm.le.trans ?_
  rw [Nat.cast_add]
  exact add_le_add hK hL

private def projectionVars {d n : ℕ} (a : DegreeMonomial d) :
    Unit ⊕ (Fin n × Fin 3) → IncVars d n :=
  Sum.elim (fun _ => Sum.inl a) Sum.inr

private theorem projection_relation {d k : ℕ} {V : Set (ℙ ℂ (Coefficients d))}
    (hV : SmoothSubvariety V k) (a : DegreeMonomial d)
    (P : Ideal (MvPolynomial (IncVars d (k + 1)) ℂ))
    (hP : P ∈ (vanishingIdeal ℂ (incidence V a)).minimalPrimes) :
    ∃ F : MvPolynomial (Unit ⊕ (Fin (k + 1) × Fin 3)) ℂ, F ≠ 0 ∧
      rename (projectionVars a) F ∈ P := by
  letI : P.IsPrime := hP.1.1
  let q := genericCoord P ∘ projectionVars a
  have hdep : ¬ AlgebraicIndependent ℂ q := by
    intro h
    have h₁ := h.cardinalMk_le_trdeg
    have h₂ := incidence_trdeg hV a P hP
    have h₃ : ((1 + (k + 1) * 3 : ℕ) : Cardinal) ≤ ↑(k + 1 + 2 * (k + 1) : ℕ) := by
      simpa [q, Cardinal.mk_sum, Cardinal.mk_prod] using h₁.trans h₂
    have h₄ : 1 + (k + 1) * 3 ≤ k + 1 + 2 * (k + 1) := by exact_mod_cast h₃
    omega
  rw [algebraicIndependent_iff] at hdep
  push_neg at hdep
  obtain ⟨F, hF, hne⟩ := hdep
  exact ⟨F, hne, genericCoord_eval_eq_zero _ |>.mp (by simpa [q, aeval_rename] using hF)⟩

private theorem projection_equation {d k : ℕ} {V : Set (ℙ ℂ (Coefficients d))}
    (hV : SmoothSubvariety V k) (a : DegreeMonomial d) :
    ∃ F : MvPolynomial (Unit ⊕ (Fin (k + 1) × Fin 3)) ℂ, F ≠ 0 ∧
      ∀ x ∈ incidence V a, eval (x ∘ projectionVars a) F = 0 := by
  classical
  let I := vanishingIdeal ℂ (incidence (n := k + 1) V a)
  letI : Fintype I.minimalPrimes := I.finite_minimalPrimes_of_isNoetherianRing.fintype
  have hex (P : I.minimalPrimes) := projection_relation hV a P.val P.property
  choose F hFn hFm using hex
  refine ⟨∏ P, F P, Finset.prod_ne_zero_iff.mpr (fun P _ => hFn P), ?_⟩
  intro x hx
  let Q := RingHom.ker (eval x : MvPolynomial (IncVars d (k + 1)) ℂ →+* ℂ)
  letI : Q.IsPrime := RingHom.ker_isPrime _
  have hIQ : I ≤ Q := fun f hf => hf x hx
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hIQ
  have hzero : eval (x ∘ projectionVars a) (F ⟨P, hP⟩) = 0 := by
    rw [← eval_rename]
    exact hPQ (hFm ⟨P, hP⟩)
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨P, hP⟩) hzero

private theorem smul_mem_representatives {d : ℕ} {V : Set (ℙ ℂ (Coefficients d))}
    {f : Coefficients d} (hf : f ∈ representatives V) {c : ℂ} (hc : c ≠ 0) :
    c • f ∈ representatives V := by
  obtain ⟨hfn, hfV⟩ := hf
  have hcn : c • f ≠ 0 := smul_ne_zero hc hfn
  refine ⟨hcn, ?_⟩
  rwa [(Projectivization.mk_eq_mk_iff' ℂ _ _ hcn hfn).2 ⟨c, rfl⟩]

private theorem evaluate_smul {d : ℕ} (f : Coefficients d) (c : ℂ) (p : PlaneVector) :
    evaluate (c • f) p = c * evaluate f p := by
  simp [evaluate, Finset.mul_sum, mul_assoc]

private theorem eliminate_chart {d k : ℕ} {V : Set (ℙ ℂ (Coefficients d))}
    (hV : SmoothSubvariety V k) (a : DegreeMonomial d) :
    ∃ F : MvPolynomial (Fin (k + 1) × Fin 3) ℂ, F ≠ 0 ∧
      ∀ (p : Fin (k + 1) → PlaneVector) (f : Coefficients d),
        f ∈ representatives V → f a ≠ 0 → (∀ i, evaluate f (p i) = 0) →
        eval (fun ij => p ij.1 ij.2) F = 0 := by
  obtain ⟨G, hG, hvan⟩ := projection_equation hV a
  have hex : ∃ x, eval x (X (Sum.inl ()) * G) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero (X_ne_zero _) hG (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  -- Choose a nonzero coefficient value whose specialization is still nonzero.
  obtain ⟨y, hy⟩ := hex
  rw [map_mul, eval_X, mul_ne_zero_iff] at hy
  let c := y (Sum.inl ())
  let T : Unit ⊕ (Fin (k + 1) × Fin 3) → MvPolynomial (Fin (k + 1) × Fin 3) ℂ :=
    Sum.elim (fun _ => C c) X
  have hT (z : Fin (k + 1) × Fin 3 → ℂ) :
      eval z (bind₁ T G) = eval (Sum.elim (fun _ => c) z) G := by
    change aeval z (bind₁ T G) = aeval (Sum.elim (fun _ => c) z) G
    rw [aeval_bind₁]
    have h : (fun j => aeval z (T j)) = Sum.elim (fun _ => c) z := by
      funext j
      cases j <;> simp [T, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rw [h]
  refine ⟨bind₁ T G, ?_, ?_⟩
  · intro e
    have he : Sum.elim (fun _ => c) (y ∘ Sum.inr) = y := by
      funext j
      rcases j with ⟨⟨⟩⟩ | j <;> rfl
    apply hy.2
    rw [← he, ← hT, e, map_zero]
  · intro p f hf hfa hp
    -- Rescale the representative to the chosen coefficient value.
    let g := (c / f a) • f
    have hga : g a = c := by
      change c / f a * f a = c
      exact div_mul_cancel₀ c hfa
    let x : IncVars d (k + 1) → ℂ := Sum.elim g fun ij => p ij.1 ij.2
    have hx : x ∈ incidence V a := by
      refine ⟨smul_mem_representatives hf (div_ne_zero hy.1 hfa), ?_, ?_⟩
      · simpa [x, hga, c] using hy.1
      · intro i
        change evaluate g (p i) = 0
        simp [g, evaluate_smul, hp i]
    have he : x ∘ projectionVars a = Sum.elim (fun _ => c) (fun ij => p ij.1 ij.2) := by
      funext j
      cases j <;> simp [x, projectionVars, hga]
    rw [hT, ← he]
    exact hvan x hx

end OMA.Mo135436

open OMA.Mo135436 in
theorem OMA.solution : type_of% @OMA.S_mo_135436.main := by
  classical
  intro d k V hV _
  choose F hFn hF using fun a => eliminate_chart hV a
  refine ⟨∏ a, F a, Finset.prod_ne_zero_iff.mpr (fun a _ => hFn a), ?_⟩
  rintro p _ hp ⟨f, hf, h⟩
  obtain ⟨a, ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra! hn
    obtain ⟨hf₀, _⟩ := hf
    exact hf₀ (funext hn)
  apply hp
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (hF a p f hf ha h)
