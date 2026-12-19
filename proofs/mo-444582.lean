import OMAStatements.S_mo_444582

open MvPolynomial

namespace OMA_Helpers

open OMA.S_mo_444582

lemma mkDeriv_vanishes_on_insepIdeal (k : Type) [Field k] (p : ℕ) [CharP k p] (s t : k)
    (v : Fin 2 → (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t))
    {f : MvPolynomial (Fin 2) k} (hf : f ∈ insepIdeal k p s t) :
    MvPolynomial.mkDerivation k v f = 0 := by
  let I := insepIdeal k p s t
  let L := MvPolynomial (Fin 2) k ⧸ I
  let D : Derivation k (MvPolynomial (Fin 2) k) L := MvPolynomial.mkDerivation k v
  change D f = 0
  have hnsmul : ∀ x : L, p • x = 0 := fun x => by
    rw [← Nat.cast_smul_eq_nsmul k p x, CharP.cast_eq_zero k p, zero_smul]
  have hgen : ∀ g ∈ ({X (0 : Fin 2) ^ p - C s, X (1 : Fin 2) ^ p - C t} :
      Set (MvPolynomial (Fin 2) k)), D g = 0 := by
    intro g hg
    rcases hg with rfl | rfl
    · rw [map_sub, D.leibniz_pow (X (0 : Fin 2)) p, ← MvPolynomial.algebraMap_eq,
        D.map_algebraMap, sub_zero]
      exact hnsmul _
    · rw [map_sub, D.leibniz_pow (X (1 : Fin 2)) p, ← MvPolynomial.algebraMap_eq,
        D.map_algebraMap, sub_zero]
      exact hnsmul _
  refine (Submodule.span_induction (p := fun x _ => x ∈ I ∧ D x = 0) ?_ ?_ ?_ ?_ hf).2
  · intro x hx
    exact ⟨Ideal.subset_span hx, hgen x hx⟩
  · exact ⟨I.zero_mem, map_zero D⟩
  · rintro x y _ _ ⟨hxI, hxD⟩ ⟨hyI, hyD⟩
    exact ⟨I.add_mem hxI hyI, by rw [map_add, hxD, hyD, add_zero]⟩
  · rintro a x _ ⟨hxI, hxD⟩
    refine ⟨I.mul_mem_left a hxI, ?_⟩
    rw [smul_eq_mul, D.leibniz, hxD, smul_zero, zero_add]
    have hx0 : Ideal.Quotient.mk I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxI
    change Ideal.Quotient.mk I x * D a = 0
    rw [hx0, zero_mul]

noncomputable def liftDeriv (k : Type) [Field k] (p : ℕ) [CharP k p] (s t : k)
    (v : Fin 2 → (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t)) :
    Derivation k
      (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t)
      (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t) :=
  let I := insepIdeal k p s t
  let L := MvPolynomial (Fin 2) k ⧸ I
  let D : Derivation k (MvPolynomial (Fin 2) k) L := MvPolynomial.mkDerivation k v
  { toFun := Quotient.lift D fun a b hab => by
      have hmem : a - b ∈ I := Ideal.Quotient.eq.mp (Quotient.sound hab)
      have h0 : D (a - b) = 0 := mkDeriv_vanishes_on_insepIdeal k p s t v hmem
      rw [map_sub] at h0
      exact sub_eq_zero.mp h0
    map_add' := fun x y => by
      refine Quotient.inductionOn₂' x y fun a b => ?_
      change D (a + b) = D a + D b
      exact map_add D a b
    map_smul' := fun r x => by
      refine Quotient.inductionOn' x fun a => ?_
      change D (r • a) = r • D a
      exact D.map_smul r a
    map_one_eq_zero' := by
      change D 1 = 0
      exact D.map_one_eq_zero
    leibniz' := fun x y => by
      refine Quotient.inductionOn₂' x y fun a b => ?_
      change D (a * b) = Ideal.Quotient.mk I a • D b + Ideal.Quotient.mk I b • D a
      exact D.leibniz a b }

noncomputable def derivEquiv (k : Type) [Field k] (p : ℕ) [CharP k p] (s t : k) :
    Derivation k
      (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t)
      (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t) ≃ₗ[
        MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t]
      (Fin 2 → (MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t)) where
  toFun D i := D (Ideal.Quotient.mk (insepIdeal k p s t) (X i))
  invFun v := liftDeriv k p s t v
  map_add' D₁ D₂ := by ext i; rfl
  map_smul' c D := by ext i; rfl
  left_inv D := by
    ext x
    refine Quotient.inductionOn' x fun f => ?_
    let I := insepIdeal k p s t
    let L := MvPolynomial (Fin 2) k ⧸ I
    let D₁ : Derivation k (MvPolynomial (Fin 2) k) L :=
      MvPolynomial.mkDerivation k (fun i => D (Ideal.Quotient.mk I (X i)))
    let D₂ : Derivation k (MvPolynomial (Fin 2) k) L :=
      { toFun := fun g => D (Ideal.Quotient.mk I g)
        map_add' := fun a b => by rw [map_add, map_add]
        map_smul' := fun r a => by
          change D (Ideal.Quotient.mkₐ k I (r • a)) = r • D (Ideal.Quotient.mkₐ k I a)
          rw [map_smul]
          exact D.map_smul r _
        map_one_eq_zero' := by
          change D (Ideal.Quotient.mk I 1) = 0
          rw [map_one, D.map_one_eq_zero]
        leibniz' := fun a b => by
          change D (Ideal.Quotient.mk I (a * b)) = _
          rw [map_mul, D.leibniz]
          rfl }
    have hEq : D₁ = D₂ := MvPolynomial.derivation_ext fun i => by
      change MvPolynomial.mkDerivation k (fun j => D (Ideal.Quotient.mk I (X j))) (X i) =
        D (Ideal.Quotient.mk I (X i))
      exact MvPolynomial.mkDerivation_X k _ i
    exact congrArg (fun d : Derivation k (MvPolynomial (Fin 2) k) L => d f) hEq
  right_inv v := by
    ext i
    change MvPolynomial.mkDerivation k v (X i) = v i
    exact MvPolynomial.mkDerivation_X k v i

def pullbackDeriv (k : Type) [Field k]
    (A : Type) [CommRing A] [Algebra k A]
    (L : Type) [CommRing L] [Algebra k L] [Algebra A L] [IsScalarTower k A L] :
    Derivation k L L →ₗ[L] Derivation k A L where
  toFun D :=
    { toFun := fun a => D (algebraMap A L a)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun r a => by
        change D (algebraMap A L (r • a)) = r • D (algebraMap A L a)
        rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply k A L,
          ← Algebra.smul_def]
        exact D.map_smul r _
      map_one_eq_zero' := by
        change D (algebraMap A L 1) = 0
        rw [map_one, D.map_one_eq_zero]
      leibniz' := fun a b => by
        change D (algebraMap A L (a * b)) = _
        rw [map_mul, D.leibniz]
        simp [Algebra.smul_def] }
  map_add' D₁ D₂ := by ext a; rfl
  map_smul' c D := by ext a; rfl

lemma pullbackDeriv_injective (k : Type) [Field k]
    (A : Type) [CommRing A] [Algebra k A]
    (L : Type) [CommRing L] [Algebra k L] [Algebra A L] [IsScalarTower k A L]
    (hSurj : Function.Surjective (algebraMap A L)) :
    Function.Injective (pullbackDeriv k A L) := by
  intro D₁ D₂ hEq
  ext x
  obtain ⟨a, rfl⟩ := hSurj x
  exact congrArg (fun d : Derivation k A L => d a) hEq

lemma no_inj_fin2_to_ring (L : Type) [CommRing L] [Nontrivial L] (h : (Fin 2 → L) →ₗ[L] L) :
    ¬ Function.Injective h := by
  intro hinj
  let e0 : Fin 2 → L := fun i => if i = 0 then 1 else 0
  let e1 : Fin 2 → L := fun i => if i = 1 then 1 else 0
  let a : L := h e0
  let b : L := h e1
  let w : Fin 2 → L := b • e0 + (-a) • e1
  have hw0 : h w = 0 := by
    simp only [w, map_add, map_smul, smul_eq_mul, a, b]
    ring
  have hw_eq : w = 0 := hinj (hw0.trans (map_zero h).symm)
  have hb0 : b = 0 := by
    have := congrFun hw_eq 0
    simpa [w, e0, e1] using this
  have ha0 : a = 0 := by
    have := congrFun hw_eq 1
    simpa [w, e0, e1] using this
  have he0_zero : e0 = 0 := hinj (ha0.trans (map_zero h).symm)
  have h10 : (1 : L) = 0 := by
    have := congrFun he0_zero 0
    simp [e0] at this
  exact one_ne_zero h10

end OMA_Helpers

open OMA_Helpers OMA.S_mo_444582 in
theorem OMA.solution : type_of% @OMA.S_mo_444582.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ p _ s t
    exact ⟨derivEquiv k p s t⟩
  · intro k _ A _ _ L _ _ _ _ hSurj
    exact ⟨pullbackDeriv k A L, pullbackDeriv_injective k A L hSurj, fun _ _ => rfl⟩
  · intro k _ p _ s t _ A _ _ _ _ hSurj
    rintro ⟨g, hg⟩
    let L := MvPolynomial (Fin 2) k ⧸ insepIdeal k p s t
    let f : (Fin 2 → L) →ₗ[L] L :=
      g.comp ((pullbackDeriv k A L).comp (derivEquiv k p s t).symm.toLinearMap)
    have hf : Function.Injective f :=
      hg.comp ((pullbackDeriv_injective k A L hSurj).comp (derivEquiv k p s t).symm.injective)
    exact no_inj_fin2_to_ring L f hf
