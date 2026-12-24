import OMAStatements.S_mo_368875
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic.FinCases

open OMA.S_mo_368875 MvPolynomial

namespace OMA.P_mo_368875

theorem projectionOpen {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Z} {g : Y → Z} (hf : Continuous f) (hg : IsOpenMap g) :
    IsOpenMap (fun p : {p : X × Y | f p.1 = g p.2} => p.1.1) := by
  intro A hA
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hA
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨⟨⟨x', y⟩, he⟩, hw, rfl⟩
  obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := isOpen_prod_iff.mp hW x' y hw
  refine Filter.mem_of_superset ((hU.inter ((hg V hV).preimage hf)).mem_nhds
    ⟨hx, ⟨y, hy, he.symm⟩⟩) ?_
  rintro z ⟨hz, v, hv, hvz⟩
  exact ⟨⟨(z,v), hvz.symm⟩, hUV ⟨hz,hv⟩, rfl⟩

noncomputable def exponent1 : (Fin 1 →₀ ℕ) →+ ℤ where
  toFun n := n 0
  map_zero' := rfl
  map_add' _ _ := by simp

noncomputable def exponent2 : (Fin 2 →₀ ℕ) →+ ℤ × ℕ where
  toFun n := (n 0, n 1)
  map_zero' := rfl
  map_add' _ _ := by simp

theorem quotientZero {K A : Type*} [CommRing K] [CommRing A] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (f : MvPolynomial (Fin n) K →+* A) (s : A →+* MvPolynomial (Fin n) K)
    (hC : ∀ a, s (f (C a)) = C a)
    (hX : ∀ i, X i - s (f (X i)) ∈ I)
    {P : MvPolynomial (Fin n) K} (hP : f P = 0) : P ∈ I := by
  let q := Ideal.Quotient.mk I
  have h : q = q.comp (s.comp f) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change q (C a) = q (s (f (C a)))
      rw [hC]
    · intro i
      change q (X i) = q (s (f (X i)))
      exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hX i))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q P = 0
  rw [h]
  simp [hP]

theorem doubled (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ Function.Surjective (doubledOriginMap K) ∧
    (∀ P, doubledOriginMap K P = 0 ↔ ∃ Q : MvPolynomial (Fin 2) K, P = (X 1 - X 0) * Q) := by
  let f : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 1) K := eval₂Hom C (fun _ => X 0)
  let s : MvPolynomial (Fin 1) K →+* MvPolynomial (Fin 2) K := eval₂Hom C (fun _ => X 0)
  let e : MvPolynomial (Fin 1) K →+* AddMonoidAlgebra K ℤ :=
    AddMonoidAlgebra.mapDomainRingHom K exponent1
  have he : Function.Injective e := AddMonoidAlgebra.mapDomain_injective (by
    intro a b h
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact Int.ofNat_inj.mp h)
  have hh : doubledOriginMap K = e.comp f := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [doubledOriginMap, eval₂Hom_C, RingHom.comp_apply, f]
      change AddMonoidAlgebra.single 0 a = AddMonoidAlgebra.mapDomain exponent1 (AddMonoidAlgebra.single 0 a)
      simp
    · intro i
      simp only [doubledOriginMap, eval₂Hom_X', RingHom.comp_apply, f]
      change AddMonoidAlgebra.single 1 1 = AddMonoidAlgebra.mapDomain exponent1
        (AddMonoidAlgebra.single (Finsupp.single 0 1) (1 : K))
      simp [exponent1]
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨P, hP⟩ := h (AddMonoidAlgebra.single (-1) 1)
    rw [hh] at hP
    have hc := congrArg (fun x : AddMonoidAlgebra K ℤ => x.coeff (-1)) hP
    change (Finsupp.mapDomain exponent1 (AddMonoidAlgebra.coeff (f P))) (-1) =
      (Finsupp.single (-1) (1 : K)) (-1) at hc
    rw [Finsupp.mapDomain_of_notMem_range, Finsupp.single_eq_same] at hc
    · exact zero_ne_one hc
    · rintro ⟨a, ha⟩
      change (a 0 : ℤ) = -1 at ha
      omega
  · intro P
    constructor
    · intro h
      have hP : f P = 0 := he (by simpa [hh] using h)
      apply Ideal.mem_span_singleton.mp
      apply quotientZero (Ideal.span {X 1 - X 0}) f s (by intro a; simp [f,s]) ?_ hP
      intro i
      fin_cases i
      · simpa [f,s] using (Ideal.span {X (1 : Fin 2) - X 0} : Ideal (MvPolynomial (Fin 2) K)).zero_mem
      · simpa [f,s] using Ideal.mem_span_singleton_self (X (1 : Fin 2) - (X 0 : MvPolynomial (Fin 2) K))
    · rintro ⟨Q,rfl⟩
      rw [map_mul, map_sub]
      simp only [doubledOriginMap, eval₂Hom_X', sub_self, zero_mul]

theorem closure (K : Type*) [CommRing K] :
    ∀ P, blowupDiagMap K P = 0 ↔ closureQuotMap K P = 0 := by
  let e : MvPolynomial (Fin 2) K →+* AddMonoidAlgebra K (ℤ × ℕ) :=
    AddMonoidAlgebra.mapDomainRingHom K exponent2
  have he : Function.Injective e := AddMonoidAlgebra.mapDomain_injective (by
    intro a b h
    have h0 : a 0 = b 0 := Int.ofNat_inj.mp (congrArg Prod.fst h)
    have h1 : a 1 = b 1 := congrArg Prod.snd h
    ext i
    fin_cases i <;> assumption)
  have hh : blowupDiagMap K = e.comp (closureQuotMap K) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [blowupDiagMap, closureQuotMap, eval₂Hom_C, RingHom.comp_apply]
      change AddMonoidAlgebra.single 0 a = AddMonoidAlgebra.mapDomain exponent2 (AddMonoidAlgebra.single 0 a)
      simp
    · intro i
      have e0 : e (X 0) = AddMonoidAlgebra.single (1, 0) 1 := by
        change AddMonoidAlgebra.mapDomain exponent2 (AddMonoidAlgebra.single (Finsupp.single 0 1) (1 : K)) = _
        simp [exponent2, Finsupp.single_apply]
      have e1 : e (X 1) = AddMonoidAlgebra.single (0, 1) 1 := by
        change AddMonoidAlgebra.mapDomain exponent2 (AddMonoidAlgebra.single (Finsupp.single 1 1) (1 : K)) = _
        simp [exponent2, Finsupp.single_apply]
      fin_cases i <;> simp [blowupDiagMap, closureQuotMap, eval₂Hom_X', e0, e1]
  intro P
  rw [hh, RingHom.comp_apply, ← e.map_zero]
  exact he.eq_iff

end OMA.P_mo_368875

open OMA.P_mo_368875

theorem OMA.solution : type_of% @OMA.S_mo_368875.main := by
  classical
  refine ⟨?_, doubled, ?_⟩
  · intro S ι _ U hU hc
    let f : (Σ i, U i) → S := fun a => a.2.1
    have hfs : Function.Surjective f := by
      intro x
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, U i by rw [hc]; trivial)
      exact ⟨⟨i,⟨x,hi⟩⟩,rfl⟩
    have hfo : IsOpenMap f := isOpenMap_sigma.mpr fun i => (hU i).isOpenMap_subtype_val
    have hfc : Continuous f := continuous_sigma fun _ => continuous_subtype_val
    have hp : IsOpenMap (fun p : coverRel U => p.1.1) := projectionOpen hfc hfo
    refine ⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h k => h.trans k, hp, ?_, ?_, ?_⟩
    · let swap : coverRel U → coverRel U := fun p => ⟨p.1.swap, p.2.symm⟩
      have hs : IsOpenMap swap := by
        intro A hA
        have hh : swap '' A = swap ⁻¹' A := by
          ext p
          exact ⟨fun ⟨q,hq,he⟩ => by subst p; exact hq, fun h => ⟨swap p,h,rfl⟩⟩
        rw [hh]
        exact hA.preimage ((continuous_snd.prodMk continuous_fst).comp continuous_subtype_val |>.subtype_mk _)
      exact hp.comp hs
    · refine ⟨Quot.lift f (fun _ _ h => h), ?_, ?_⟩
      · intro a b
        induction a using Quot.inductionOn with
        | _ a =>
          induction b using Quot.inductionOn with
          | _ b => exact fun h => Quot.sound h
      · intro x
        obtain ⟨a,rfl⟩ := hfs x
        exact ⟨Quot.mk _ a,rfl⟩
    · change IsClosed ((Prod.map f f) ⁻¹' Set.diagonal S) ↔ _
      exact (hfo.prodMap hfo).isQuotientMap (hfc.prodMap hfc) (hfs.prodMap hfs) |>.isCoinducing.isClosed_preimage
  · intro K _ _
    let f := closureQuotMap K
    let s : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 4) K :=
      eval₂Hom C (fun i => if i = 0 then X 0 else X 3)
    have hs : f.comp s = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [s,f,closureQuotMap]
      · intro i
        fin_cases i <;> simp [s,f,closureQuotMap,eval₂Hom_X']
    have hp : (closureQuotMap K).comp (firstChartIncl K) = blowupProjMap K := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [closureQuotMap,firstChartIncl,blowupProjMap]
      · intro i
        fin_cases i <;> simp [closureQuotMap,firstChartIncl,blowupProjMap,eval₂Hom_X']
    refine ⟨?_, closure K, fun P => ⟨s P, DFunLike.congr_fun hs P⟩, hp, ?_, ?_, ?_⟩
    · intro P
      rw [closure K]
      let A : MvPolynomial (Fin 4) K := X 2 - X 0
      let B : MvPolynomial (Fin 4) K := X 1 - X 0 * X 3
      let I := Ideal.span {A,B}
      have ha : A ∈ I := Ideal.subset_span (by simp)
      have hb : B ∈ I := Ideal.subset_span (by simp)
      constructor
      · intro h
        have hm := quotientZero I f s (by intro a; simp [f,s,closureQuotMap]) (by
          intro i
          fin_cases i <;> simp [s,f,closureQuotMap,eval₂Hom_X'] <;> first | exact ha | exact hb) h
        obtain ⟨a,b,hab⟩ := Ideal.mem_span_pair.mp hm
        exact ⟨a,b,by simpa only [mul_comm] using hab.symm⟩
      · rintro ⟨a,b,rfl⟩
        have hA : closureQuotMap K A = 0 := by
          simp only [A, map_sub, closureQuotMap, eval₂Hom_X', sub_self]
        have hB : closureQuotMap K B = 0 := by
          simp only [B, map_sub, map_mul, closureQuotMap, eval₂Hom_X', sub_self]
        change closureQuotMap K (A * a + B * b) = 0
        simp [hA,hB]
    · let D := TrivSqZeroExt K K
      let q : D →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom
      let c : K →+* D := TrivSqZeroExt.inlHom K K
      let a (z : D) : MvPolynomial (Fin 2) K →+* D :=
        eval₂Hom c (fun i => if i = 0 then 0 else z)
      let ε : D := TrivSqZeroExt.inr 1
      refine ⟨D, inferInstance, q, fun x => ⟨c x,rfl⟩, ?_, a 0, a ε, ?_, ?_, ?_⟩
      · intro x y hx hy
        change x.fst = 0 at hx
        change y.fst = 0 at hy
        change (x * y : TrivSqZeroExt K K) = 0
        apply TrivSqZeroExt.ext
        · change x.fst * y.fst = 0
          simp [hx]
        · change x.fst * y.snd + x.snd * y.fst = 0
          simp [hx, hy]
      · apply MvPolynomial.ringHom_ext
        · intro r
          simp [a,blowupProjMap]
        · intro i
          fin_cases i <;> simp [a,blowupProjMap,eval₂Hom_X']
      · apply MvPolynomial.ringHom_ext
        · intro r
          simp [a]
        · intro i
          fin_cases i <;> simp [a,eval₂Hom_X']
          rfl
      · intro h
        have hh := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun h (X 1))
        exact zero_ne_one (by simpa [a, ε,eval₂Hom_X'] using hh : (0 : K) = 1)
    · let e (a : K) : MvPolynomial (Fin 2) K →+* K :=
        eval₂Hom (RingHom.id K) (fun i => if i = 0 then 0 else a)
      refine ⟨e, ?_, ?_⟩
      · intro a b h
        simpa [e,eval₂Hom_X'] using DFunLike.congr_fun h (X 1)
      · intro a
        simp [e,blowupProjMap,eval₂Hom_X']
    · rintro ⟨φ,h₀,h₁⟩
      simp only [blowupProjMap,eval₂Hom_X'] at h₀ h₁
      rw [map_mul, h₀, zero_mul] at h₁
      exact zero_ne_one h₁
