import OMAStatements.S_mo_292503

open OMA.S_mo_292503
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace OMA.P_mo_292503

variable (F : Type) [Field F] (ι : Type)

abbrev ev (i j : ι) : ((ι → F) ⊗[F] (ι → F)) →ₐ[F] F :=
  Algebra.TensorProduct.lift (Pi.evalAlgHom F (fun _ : ι => F) i)
    (Pi.evalAlgHom F (fun _ : ι => F) j) (fun _ _ => Commute.all _ _)

@[simp] theorem ev_tmul (i j : ι) (x y : ι → F) :
    ev F ι i j (x ⊗ₜ[F] y) = x i * y j := rfl

theorem ev_diag (i : ι) (e : (ι → F) ⊗[F] (ι → F)) :
    ev F ι i i e = Algebra.TensorProduct.lmul' F e i := by
  induction e using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp [map_add, hx, hy, Pi.add_apply]

theorem finite_rows (e : (ι → F) ⊗[F] (ι → F)) :
    ∃ s : Finset (ι → F), ∀ i j : ι, (∀ f ∈ s, f i = f j) →
      ∀ k : ι, ev F ι i k e = ev F ι j k e := by
  classical
  induction e using TensorProduct.induction_on with
  | zero => exact ⟨∅, by simp⟩
  | tmul x y =>
    refine ⟨{x}, fun i j h k => ?_⟩
    simp only [ev_tmul, h x (Finset.mem_singleton_self x)]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun i j h k => ?_⟩
    rw [map_add, map_add, hs i j (fun f hf => h f (Finset.mem_union_left t hf)) k,
      ht i j (fun f hf => h f (Finset.mem_union_right s hf)) k]

end OMA.P_mo_292503

open OMA.P_mo_292503

theorem OMA.solution : type_of% @OMA.S_mo_292503.main := by
  classical
  intro F _ _ ι _
  letI := Fintype.ofFinite F
  constructor
  · constructor
    suffices (⊤ : Submodule (ι → F) (KaehlerDifferential F (ι → F))) ≤ ⊥ from
      (subsingleton_iff_forall_eq 0).mpr fun y => this trivial
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    change KaehlerDifferential.D F (ι → F) x = 0
    have hx : x ^ Fintype.card F = x := by
      funext i
      exact FiniteField.pow_card (x i)
    calc
      KaehlerDifferential.D F (ι → F) x =
          KaehlerDifferential.D F (ι → F) (x ^ Fintype.card F) := by rw [hx]
      _ = 0 := by
        rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F,
          FiniteField.cast_card_eq_zero, zero_smul]
  · intro H
    let m := Algebra.TensorProduct.lmul' F (S := ι → F)
    have hm : Function.Surjective m.toRingHom := by
      intro x
      exact ⟨x ⊗ₜ[F] (1 : ι → F), by simp [m]⟩
    obtain ⟨e, he, hk⟩ :=
      (isOpenImmersion_SpecMap_iff_of_surjective (CommRingCat.ofHom m.toRingHom) hm).mp H
    change RingHom.ker m.toRingHom = Ideal.span {e} at hk
    have he0 : m e = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.mem_span_singleton_self e)
    obtain ⟨s, hs⟩ := finite_rows F ι e
    let c : ι → (s → F) := fun i f => f.val i
    obtain ⟨i, j, hij, hc⟩ := Finite.exists_ne_map_eq_of_infinite c
    have hrow := hs i j (fun f hf => congrFun hc ⟨f, hf⟩) j
    have hz : ev F ι i j e = 0 := by rw [hrow, ev_diag, show Algebra.TensorProduct.lmul' F e = 0 from he0]; rfl
    let f : ι → F := fun k => if k = i then 1 else 0
    let t := f ⊗ₜ[F] (1 : ι → F) - (1 : ι → F) ⊗ₜ[F] f
    have ht : t ∈ RingHom.ker m.toRingHom := by
      change m t = 0
      simp [m, t]
    rw [hk] at ht
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp ht
    have hzero : ev F ι i j t = 0 := by rw [← ha, map_mul, hz, mul_zero]
    have hone : ev F ι i j t = 1 := by simp [t, f, Ne.symm hij]
    exact one_ne_zero (hone.symm.trans hzero)
