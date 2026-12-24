import OMAStatements.S_mo_467697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_467697.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K C0 C1 C2 _ _ _ _ _ _ _ _ _ _ d0 d1 hcomp h0 h1 h2
    have hle : LinearMap.range d0 ≤ LinearMap.ker d1 := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      exact congrArg (fun f : C0 →ₗ[K] C2 ↦ f x) hcomp
    have hcomap_dim :
        Module.finrank K ((LinearMap.range d0).comap (LinearMap.ker d1).subtype) =
          Module.finrank K (LinearMap.range d0) := by
      let e : ((LinearMap.range d0).comap (LinearMap.ker d1).subtype) ≃ₗ[K] LinearMap.range d0 :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact e.finrank_eq
    have hrn0 : Module.finrank K (LinearMap.range d0) + h0 = Module.finrank K C0 :=
      LinearMap.finrank_range_add_finrank_ker d0
    have hrn1 : Module.finrank K (LinearMap.range d1) + Module.finrank K (LinearMap.ker d1) =
        Module.finrank K C1 :=
      LinearMap.finrank_range_add_finrank_ker d1
    have hq1 : h1 + Module.finrank K ((LinearMap.range d0).comap (LinearMap.ker d1).subtype) =
        Module.finrank K (LinearMap.ker d1) :=
      Submodule.finrank_quotient_add_finrank _
    have hq2 : h2 + Module.finrank K (LinearMap.range d1) = Module.finrank K C2 :=
      Submodule.finrank_quotient_add_finrank _
    rw [hcomap_dim] at hq1
    exact ⟨by omega, by omega⟩
  · intro K _ n hn sl
    refine ⟨?_, ?_, ?_⟩
    · intro X _ Y _
      rw [LinearMap.mem_ker]
      change (X * Y - Y * X).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]
    · have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin n) K K) := fun c ↦ by
        refine ⟨Matrix.single (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) c, ?_⟩
        change (Matrix.single (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) c).trace = c
        simp [Matrix.trace, Matrix.diag, Matrix.single]
      have hr : Module.finrank K (LinearMap.range (Matrix.traceLinearMap (Fin n) K K)) = 1 := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
      have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) K K)
      have hm : Module.finrank K (Matrix (Fin n) (Fin n) K) = n ^ 2 := by
        rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]; ring
      rw [hr, hm] at hrn
      dsimp only [sl]
      omega
    · have hsurj : Function.Surjective (Matrix.traceLinearMap (Fin n) K K) := fun c ↦ by
        refine ⟨Matrix.single (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) c, ?_⟩
        change (Matrix.single (⟨0, by omega⟩ : Fin n) (⟨0, by omega⟩ : Fin n) c).trace = c
        simp [Matrix.trace, Matrix.diag, Matrix.single]
      have hr : Module.finrank K (LinearMap.range (Matrix.traceLinearMap (Fin n) K K)) = 1 := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
      have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) K K)
      have hm : Module.finrank K (Matrix (Fin n) (Fin n) K) = n ^ 2 := by
        rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]; ring
      rw [hr, hm] at hrn
      dsimp only [sl]
      omega
  · intro K _ n g X hX
    rw [Matrix.trace_mul_cycle, show (↑g⁻¹ : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) = 1 from by
      simpa using congrArg Units.val (inv_mul_cancel g), Matrix.one_mul, hX]
