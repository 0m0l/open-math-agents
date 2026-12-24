import OMAStatements.S_mo_483253
import Mathlib.LinearAlgebra.Dual.Lemmas

open OMA.S_mo_483253

namespace DualProjection

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma transfer (b : X →ₗ[ℝ] Module.Dual ℝ Y)
    (sep : ∀ x z, (∀ y, b x y = b z y) → x = z)
    (S : Submodule ℝ X) (T : Submodule ℝ Y)
    (hS : ¬ FiniteDimensional ℝ S)
    (h : ∀ y : Y, ∃ t : T, ∀ x : S, b x t = b x y) :
    ¬ FiniteDimensional ℝ T := by
  intro hT
  let f : S →ₗ[ℝ] Module.Dual ℝ T :=
    { toFun := fun x => (b x).comp T.subtype
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  apply hS
  apply FiniteDimensional.of_injective f
  intro x z hx
  apply Subtype.ext
  apply sep
  intro y
  obtain ⟨t, ht⟩ := h y
  rw [← ht x, ← ht z]
  exact DFunLike.congr_fun hx t

lemma project (P : X →L[ℝ] X) (Q : Y →L[ℝ] Y)
    (b : X →ₗ[ℝ] Module.Dual ℝ Y)
    (sep : ∀ x z, (∀ y, b x y = b z y) → x = z)
    (adj : ∀ x y, b x (Q y) = b (P x) y)
    (hp : P.comp P = P) (hq : Q.comp Q = Q)
    (hr : ¬ FiniteDimensional ℝ (LinearMap.range P.toLinearMap))
    (hk : ¬ FiniteDimensional ℝ (LinearMap.ker P.toLinearMap)) :
    Decomposable Y := by
  have p (x : X) : P (P x) = P x := DFunLike.congr_fun hp x
  have q (y : Y) : Q (Q y) = Q y := DFunLike.congr_fun hq y
  refine ⟨Q, hq, transfer b sep _ _ hr ?_, transfer b sep _ _ hk ?_⟩
  · intro y
    refine ⟨⟨Q y, y, rfl⟩, ?_⟩
    rintro ⟨_, x, rfl⟩
    change b (P x) (Q y) = b (P x) y
    rw [adj, p]
  · intro y
    refine ⟨⟨y - Q y, ?_⟩, ?_⟩
    · change Q (y - Q y) = 0
      rw [map_sub, q, sub_self]
    · intro x
      have hx : P x = 0 := x.property
      change b x (y - Q y) = b x y
      rw [map_sub, adj, hx, map_zero, LinearMap.zero_apply, sub_zero]

noncomputable def transpose (P : X →L[ℝ] X) :
    StrongDual ℝ X →L[ℝ] StrongDual ℝ X :=
  (ContinuousLinearMap.compL ℝ X X ℝ).flip P

end DualProjection

open DualProjection

theorem OMA.solution : type_of% @OMA.S_mo_483253.main := by
  intro X _ _ hs
  let e := LinearIsometryEquiv.ofSurjective
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) hs
  constructor
  · rintro ⟨P, hp, hr, hk⟩
    let b : X →ₗ[ℝ] Module.Dual ℝ (StrongDual ℝ X) :=
      { toFun := fun x => (e x).toLinearMap
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
    refine project P (transpose P) b ?_ (fun _ _ => rfl) hp ?_ hr hk
    · intro x z h
      apply e.injective
      exact ContinuousLinearMap.ext h
    · apply ContinuousLinearMap.ext
      intro f
      apply ContinuousLinearMap.ext
      intro x
      change f (P (P x)) = f (P x)
      exact congrArg f (DFunLike.congr_fun hp x)
  · rintro ⟨P, hp, hr, hk⟩
    let b : StrongDual ℝ X →ₗ[ℝ] Module.Dual ℝ X :=
      { toFun := fun f => f.toLinearMap
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    let Q := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((transpose P).comp e.toContinuousLinearEquiv.toContinuousLinearMap)
    have hQ (x : X) : e (Q x) = transpose P (e x) :=
      e.apply_symm_apply _
    have adj (f : StrongDual ℝ X) (x : X) : f (Q x) = P f x :=
      DFunLike.congr_fun (hQ x) f
    refine project P Q b (fun _ _ h => ContinuousLinearMap.ext h) adj hp ?_ hr hk
    apply ContinuousLinearMap.ext
    intro x
    apply e.injective
    apply ContinuousLinearMap.ext
    intro f
    change f (Q (Q x)) = f (Q x)
    rw [adj, adj, adj]
    exact DFunLike.congr_fun (DFunLike.congr_fun hp f) x
