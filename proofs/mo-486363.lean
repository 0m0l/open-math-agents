import OMAStatements.S_mo_486363
import Mathlib

-- Problem: mo-486363
-- Upstream: https://mathoverflow.net/questions/486363
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_486363
open OMA.S_mo_486363 Ideal
variable {R B A : Type} [CommRing R] [CommRing B] [CommRing A]
variable {s n : ℕ}

lemma mapped (u : R →+* B) {I : Ideal R} (h : IsSetTheoreticGen I s) :
    IsSetTheoreticGen (I.map u) s := by
  obtain ⟨f,hf⟩ := h
  refine ⟨u ∘ f, ?_⟩
  rw [Set.range_comp, ← Ideal.map_span]
  apply le_antisymm
  · apply radical_le_radical_iff.mpr
    exact (Ideal.map_mono (show span (Set.range f) ≤ radical I from
      hf ▸ le_radical)).trans (map_radical_le u)
  · apply radical_le_radical_iff.mpr
    apply le_trans _ (map_radical_le u)
    apply Ideal.map_mono
    rw [hf]
    exact le_radical

lemma joined {I J : Ideal R} (h : IsSetTheoreticGen I s) (g : IsSetTheoreticGen J n) :
    IsSetTheoreticGen (I ⊔ J) (s+n) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨p,hp⟩ := g
  refine ⟨Fin.append f p, ?_⟩
  have e : Set.range (Fin.append f p) = Set.range f ∪ Set.range p := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.addCases with
      | left i => exact Or.inl ⟨i,(Fin.append_left f p i).symm⟩
      | right i => exact Or.inr ⟨i,(Fin.append_right f p i).symm⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨_,Fin.append_left f p i⟩
      · exact ⟨_,Fin.append_right f p i⟩
  rw [e, Ideal.span_union, radical_sup, hf, hp, ← radical_sup]

lemma graph (a : R →+* A) (b : B →+* A) (u : R →+* B) (v : B →+* R)
    (hu : b.comp u = a) (hv : a.comp v = b) (J : Ideal B)
    (hj : J ≤ RingHom.ker b)
    (he : (Ideal.Quotient.mk J).comp (u.comp v) = Ideal.Quotient.mk J) :
    RingHom.ker b = (RingHom.ker a).map u ⊔ J := by
  apply le_antisymm
  · intro x hx
    have h : v x ∈ RingHom.ker a := by
      change a.comp v x = 0
      rw [hv]
      exact hx
    have d : x - u (v x) ∈ J := Ideal.Quotient.eq.mp
      (DFunLike.congr_fun he x).symm
    have t : u (v x) ∈ (RingHom.ker a).map u := Ideal.mem_map_of_mem u h
    rw [← sub_add_cancel x (u (v x))]
    apply Ideal.add_mem
    · exact (show J ≤ (RingHom.ker a).map u ⊔ J from le_sup_right) d
    · exact (show (RingHom.ker a).map u ≤ (RingHom.ker a).map u ⊔ J from le_sup_left) t
  · refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) hj
    intro x hx
    change b.comp u x = 0
    rw [hu]
    exact hx

lemma descend (a : R →+* A) (b : B →+* A) (u : R →+* B) (v : B →+* R)
    (hv : a.comp v = b) (hvu : ∀ x, v (u x) = x)
    (h : IsSetTheoreticGen (RingHom.ker b) s) :
    IsSetTheoreticGen (RingHom.ker a) s := by
  subst b
  change IsSetTheoreticGen ((RingHom.ker a).comap v) s at h
  have t := mapped v h
  rwa [Ideal.map_comap_of_surjective v (fun x => ⟨u x,hvu x⟩)] at t

open MvPolynomial

lemma viaVars {k : Type} [CommRing k] {m : ℕ}
    (a : R →+* A) (b : MvPolynomial (Fin m) k →+* A)
    (u : R →+* MvPolynomial (Fin m) k) (v : MvPolynomial (Fin m) k →+* R)
    (hu : b.comp u = a) (hv : a.comp v = b)
    (hc : ∀ c, u (v (C c)) = C c)
    (f : Fin n → MvPolynomial (Fin m) k)
    (hf : ∀ j, b (f j) = 0)
    (hx : ∀ i, X i - u (v (X i)) ∈ span (Set.range f))
    (h : IsSetTheoreticGen (RingHom.ker a) s) :
    IsSetTheoreticGen (RingHom.ker b) (s+n) := by
  rw [graph a b u v hu hv (span (Set.range f))]
  · exact joined (mapped u h) ⟨f,rfl⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact RingHom.mem_ker.mpr (hf j)
  · apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,hc]
    · intro i
      exact (Ideal.Quotient.eq.mpr (hx i)).symm

lemma allVars {k : Type} [CommRing k] {m : ℕ}
    (a : R →+* A) (b : MvPolynomial (Fin m) k →+* A)
    (u : R →+* MvPolynomial (Fin m) k) (v : MvPolynomial (Fin m) k →+* R)
    (hu : b.comp u = a) (hv : a.comp v = b)
    (hc : ∀ c, u (v (C c)) = C c)
    (h : IsSetTheoreticGen (RingHom.ker a) s) :
    IsSetTheoreticGen (RingHom.ker b) (s+m) := by
  refine viaVars a b u v hu hv hc (fun i => X i - u (v (X i))) ?_
    (fun i => Ideal.subset_span ⟨i,rfl⟩) h
  intro i
  rw [map_sub, sub_eq_zero]
  change b (X i) = b.comp u (v (X i))
  rw [hu]
  exact (DFunLike.congr_fun hv (X i)).symm

lemma curve {k : Type} [CommRing k] (b : MvPolynomial (Fin (n+1)) k →+* Polynomial k)
    (hc : ∀ c, b (C c) = Polynomial.C c) (hx : b (X 0) = Polynomial.X) :
    IsSetTheoreticGen (RingHom.ker b) n := by
  let u : Polynomial k →+* MvPolynomial (Fin (n+1)) k :=
    Polynomial.eval₂RingHom C (X 0)
  have hu : b.comp u = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro c
      simpa [u] using hc c
    · simpa [u] using hx
  suffices IsSetTheoreticGen (RingHom.ker b) (0+n) by simpa using this
  refine viaVars (RingHom.id _) b u b hu rfl (fun c => by simp [hc,u])
    (fun i : Fin n => X i.succ - u (b (X i.succ))) ?_ ?_ ?_
  · intro j
    rw [map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hu (b (X j.succ))).symm
  · intro i
    cases i using Fin.cases with
    | zero => simp [hx,u]
    | succ i => exact Ideal.subset_span ⟨i,rfl⟩
  · have e : RingHom.ker (RingHom.id (Polynomial k)) = ⊥ := by
      ext x
      simp [RingHom.mem_ker]
    exact ⟨Fin.elim0, by simp [e]⟩

lemma liftVars {k : Type} [CommRing k] [Algebra k A] [Algebra k B]
    (a : MvPolynomial (Fin n) k →ₐ[k] A) (b : B →ₐ[k] A)
    (hb : Function.Surjective b) :
    ∃ u : MvPolynomial (Fin n) k →ₐ[k] B, b.comp u = a := by
  choose p hp using fun i => hb (a (X i))
  refine ⟨MvPolynomial.aeval p, MvPolynomial.algHom_ext fun i => ?_⟩
  simp [hp]

end OMA.Aux_mo_486363

open OMA.Aux_mo_486363 OMA.S_mo_486363

theorem OMA.solution : type_of% @OMA.S_mo_486363.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro R A _ _ a r
    let b := polyExtHom a r
    let v := Polynomial.evalRingHom r
    have hu : b.comp Polynomial.C = a := by
      ext x
      simp [b,polyExtHom]
    have hv : a.comp v = b := by
      apply Polynomial.ringHom_ext <;> simp [v,b,polyExtHom]
    let J : Ideal (Polynomial R) := Ideal.span {Polynomial.X - Polynomial.C r}
    have e : RingHom.ker b = (RingHom.ker a).map Polynomial.C ⊔ J := by
      apply graph a b Polynomial.C v hu hv
      · simp [J,Ideal.span_le,RingHom.mem_ker,b,polyExtHom]
      · apply Polynomial.ringHom_ext
        · intro c
          simp [v]
        · simp only [RingHom.comp_apply]
          symm
          apply Ideal.Quotient.eq.mpr
          simp [v,J]
    refine ⟨e,?_,fun _ h => descend a b Polynomial.C v hv (by simp [v]) h⟩
    intro s h
    change IsSetTheoreticGen (RingHom.ker b) _
    rw [e]
    exact joined (mapped Polynomial.C h)
      ⟨fun _ => Polynomial.X - Polynomial.C r, by simp [J]⟩
  · intro R A _ _ r a p
    let b := mvPolyExtHom a p
    let v := MvPolynomial.eval p
    have hu : b.comp MvPolynomial.C = a := by
      ext x
      simp [b,mvPolyExtHom]
    have hv : a.comp v = b := by
      apply MvPolynomial.ringHom_ext <;> simp [v,b,mvPolyExtHom]
    exact ⟨fun _ h => allVars a b MvPolynomial.C v hu hv (by simp [v]) h,
      fun _ h => descend a b MvPolynomial.C v hv (by simp [v]) h⟩
  · intro k A _ _ _ N m a b ha hb
    constructor
    · intro s h
      obtain ⟨u,hu⟩ := liftVars a b hb
      obtain ⟨v,hv⟩ := liftVars b a ha
      refine allVars a.toRingHom b.toRingHom u.toRingHom v.toRingHom
        (congrArg AlgHom.toRingHom hu) (congrArg AlgHom.toRingHom hv) ?_ h
      intro c
      change u (v (algebraMap k _ c)) = algebraMap k _ c
      rw [v.commutes,u.commutes]
    · intro v r hv he g s h
      obtain ⟨u,hu⟩ := liftVars (AlgHom.id k _) v hv
      subst b
      have e : (a.comp v).comp u = a := by
        rw [AlgHom.comp_assoc,hu,AlgHom.comp_id]
      rw [graph a.toRingHom (a.comp v).toRingHom u.toRingHom v.toRingHom
        (congrArg AlgHom.toRingHom e) rfl (RingHom.ker v.toRingHom)]
      · exact joined (mapped u.toRingHom h) g
      · intro x hx
        change v x = 0 at hx
        change a (v x) = 0
        rw [hx,map_zero]
      · apply RingHom.ext
        intro x
        apply Ideal.Quotient.eq.mpr
        change v (u (v x) - x) = 0
        rw [map_sub,sub_eq_zero]
        exact DFunLike.congr_fun hu (v x)
  · intro R _ S I s h
    exact mapped _ h
  · intro k _
    constructor
    · apply curve (n := 1) <;> simp
    · apply curve (n := 2) <;> simp
