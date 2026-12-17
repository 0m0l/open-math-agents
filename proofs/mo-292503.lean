import OMAStatements.S_mo_292503

open OMA.S_mo_292503 AlgebraicGeometry CategoryTheory
open scoped TensorProduct

theorem mo292503_fu (F : Type) [Field F] [Finite F] (ι : Type) :
    Algebra.FormallyUnramified F (ι → F) := by
  have := Fintype.ofFinite F
  refine ⟨?_⟩
  have key : ∀ a : ι → F, KaehlerDifferential.D F (ι → F) a = 0 := by
    intro a
    have h : a ^ Fintype.card F = a := by
      ext i
      simpa using FiniteField.pow_card (a i)
    have hq : ((Fintype.card F : ℕ) : ι → F) = 0 := by
      ext i
      simp
    have h2 := (KaehlerDifferential.D F (ι → F)).leibniz_pow a (Fintype.card F)
    rw [h] at h2
    rw [h2, ← Nat.cast_smul_eq_nsmul (ι → F), hq, zero_smul]
  have hr : Set.range (KaehlerDifferential.D F (ι → F)) = {0} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl⟩
      exact key a
    · rintro rfl
      exact ⟨0, map_zero _⟩
  have hs := KaehlerDifferential.span_range_derivation F (ι → F)
  rw [hr] at hs
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : x ∈ Submodule.span (ι → F) ({0} : Set (KaehlerDifferential F (ι → F))) := by
    rw [hs]; trivial
  simpa using hx

/-- evaluation of a tensor as a function on pairs -/
def mo292503_pull (F : Type) [Field F] {α β : Type} (g : β → α) : (α → F) →ₐ[F] (β → F) where
  toFun x p := x (g p)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

noncomputable def mo292503_Phi (F : Type) [Field F] (ι : Type) :
    ((ι → F) ⊗[F] (ι → F)) →ₐ[F] (ι × ι → F) :=
  Algebra.TensorProduct.productMap (mo292503_pull F (Prod.fst : ι × ι → ι))
    (mo292503_pull F (Prod.snd : ι × ι → ι))

theorem mo292503_Phi_tmul (F : Type) [Field F] (ι : Type) (x y : ι → F) (m n : ι) :
    mo292503_Phi F ι (x ⊗ₜ y) (m, n) = x m * y n := by
  rw [mo292503_Phi, Algebra.TensorProduct.productMap_apply_tmul]
  rfl

theorem mo292503_Phi_diag (F : Type) [Field F] (ι : Type) (z : (ι → F) ⊗[F] (ι → F)) (m : ι) :
    mo292503_Phi F ι z (m, m) = Algebra.TensorProduct.lmul' F (S := ι → F) z m := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mo292503_Phi_tmul]
  | add a b ha hb => simp [ha, hb]

theorem mo292503_not_open (F : Type) [Field F] [Finite F] (ι : Type) [Infinite ι] :
    ¬ IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' F (S := ι → F)).toRingHom)) := by
  intro H
  have hsurj : Function.Surjective
      (CommRingCat.ofHom (Algebra.TensorProduct.lmul' F (S := ι → F)).toRingHom).hom :=
    fun x => ⟨1 ⊗ₜ x, by simp⟩
  obtain ⟨e, -, he⟩ := (isOpenImmersion_SpecMap_iff_of_surjective _ hsurj).mp H
  classical
  -- e is in the kernel
  have he0 : Algebra.TensorProduct.lmul' F (S := ι → F) e = 0 := by
    have : e ∈ RingHom.ker (CommRingCat.ofHom (Algebra.TensorProduct.lmul' F (S := ι → F)).toRingHom).hom := by
      rw [he]; exact Ideal.mem_span_singleton_self e
    simpa [RingHom.mem_ker] using this
  -- the key nonvanishing
  have hne : ∀ i j : ι, i ≠ j → mo292503_Phi F ι e (i, j) ≠ 0 := by
    intro i j hij
    have hmem : (Pi.single i (1 : F) ⊗ₜ[F] (1 : ι → F) - (1 : ι → F) ⊗ₜ[F] Pi.single i (1 : F) :
        (ι → F) ⊗[F] (ι → F)) ∈
        RingHom.ker (CommRingCat.ofHom (Algebra.TensorProduct.lmul' F (S := ι → F)).toRingHom).hom := by
      simp [RingHom.mem_ker]
    rw [he, Ideal.mem_span_singleton'] at hmem
    obtain ⟨h, hh⟩ := hmem
    have := congrArg (fun z => mo292503_Phi F ι z (i, j)) hh
    simp only [map_mul, map_sub, Pi.mul_apply, Pi.sub_apply, mo292503_Phi_tmul] at this
    intro h0
    rw [h0, mul_zero] at this
    simp [hij.symm] at this
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset e
  have : Finite (s → F) := inferInstance
  obtain ⟨m, m', hmm, hf⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun m : ι => fun p : s => (p.1.1 m))
  have hrow : ∀ n, mo292503_Phi F ι e (m, n) = mo292503_Phi F ι e (m', n) := by
    intro n
    rw [hs]
    simp only [map_sum, Finset.sum_apply, mo292503_Phi_tmul]
    rw [← Finset.sum_coe_sort s, ← Finset.sum_coe_sort s (fun p => p.1 m' * p.2 n)]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := congrFun hf p
    rw [this]
  have h1 : mo292503_Phi F ι e (m, m) = 0 := by
    rw [mo292503_Phi_diag, he0]; rfl
  have h2 := hne m' m (Ne.symm hmm)
  apply h2
  rw [← hrow m]
  exact h1

theorem OMA.solution : type_of% @OMA.S_mo_292503.main := by
  intro F _ _ ι _
  exact ⟨mo292503_fu F ι, mo292503_not_open F ι⟩
