import OMAStatements.S_mo_208235
import Mathlib
-- Credit: @pankajarm

open scoped unitInterval

theorem OMA.gottlieb_aux {X : Type*} [TopologicalSpace X] (x₀ : X)
    (H : C(I × X, X)) (h0 : ∀ x : X, H (0, x) = x) (h1 : ∀ x : X, H (1, x) = x) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (OMA.S_mo_208235.evalLoop x₀ H h0 h1)) ∈
      Subgroup.center (FundamentalGroup X x₀) := by
  let F : ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.id X) :=
    { toContinuousMap := H, map_zero_left := h0, map_one_left := h1 }
  have hF : F.evalAt x₀ = OMA.S_mo_208235.evalLoop x₀ H h0 h1 := by
    ext t; rfl
  rw [Subgroup.mem_center_iff]
  intro g
  induction g using Path.Homotopic.Quotient.ind with
  | mk p =>
    have key := Path.Homotopic.map_trans_evalAt F p
    have hp : p.map (map_continuous (ContinuousMap.id X)) = p := by ext t; rfl
    rw [hp, hF] at key
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
    exact (Quotient.sound key).symm

theorem OMA.solution : type_of% @OMA.S_mo_208235.main := by
  refine ⟨fun x₀ H h0 h1 => OMA.gottlieb_aux x₀ H h0 h1, ?_⟩
  intro X _ x₀ hc H h0 h1
  have := OMA.gottlieb_aux x₀ H h0 h1
  rw [hc] at this
  exact this
