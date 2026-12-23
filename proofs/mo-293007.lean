import OMAStatements.S_mo_293007
import Mathlib

-- Problem: mo-293007
-- Upstream: https://mathoverflow.net/questions/293007
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_293007

namespace OMA.Aux_mo_293007

variable {A : Type} [AddCommGroup A] (S : SteenrodDGA A)

lemma zl (i : ℕ) (x : A) : S.cupI i 0 x = 0 := by
  simpa only [zero_add, S.char2] using S.cupI_add_left i 0 0 x

lemma zr (i : ℕ) (x : A) : S.cupI i x 0 = 0 := by
  simpa only [zero_add, S.char2] using S.cupI_add_right i x 0 0

lemma diag (i : ℕ) (x : A) :
    S.d (S.cupI i x x) = S.cupI i (S.d x) x + S.cupI i x (S.d x) := by
  cases i with
  | zero => simp only [S.cupI_zero, S.leibniz]
  | succ i => rw [S.steenrod, add_assoc, S.char2, add_zero]

lemma closed (i : ℕ) (x : A) (hx : S.d x = 0) :
    S.d (S.cupI i x x) = 0 := by
  rw [diag, hx, zl, zr, add_zero]

def exampleDGA : SteenrodDGA (ZMod 2) where
  char2 := by decide
  d := fun _ => 0
  d_add := by simp
  d_sq := fun _ => rfl
  cup := (· * ·)
  cup_add_left := add_mul
  cup_add_right := mul_add
  cup_assoc := mul_assoc
  leibniz := by simp
  cupI := fun _ => (· * ·)
  cupI_zero := fun _ _ => rfl
  cupI_add_left := fun _ => add_mul
  cupI_add_right := fun _ => mul_add
  steenrod := by intro i; decide

end OMA.Aux_mo_293007

open OMA.Aux_mo_293007

theorem OMA.solution : type_of% @OMA.S_mo_293007.main := by
  have obstruction {A B : Type} [AddCommGroup A] [AddCommGroup B]
      (S : SteenrodDGA A) (D : Char2DGA B) (h : IsStrictComm D) (i : ℕ) (x : A)
      (hx : IsCocycle S.toChar2DGA x)
      (hn : ¬ IsCoboundary S.toChar2DGA (S.cupI (i+1) x x)) :
      (∀ f : SteenrodDGAMor S (strictCommSteenrodDGA D h), ¬ IsCohomInj f.toDGAMor) ∧
      (∀ g : DGAMor S.toChar2DGA D, IsCohomInj g → g.toFun (S.cupI (i+1) x x) ≠ 0) := by
    have kill (g : DGAMor S.toChar2DGA D) (hg : IsCohomInj g)
        (e : g.toFun (S.cupI (i+1) x x) = 0) : False :=
      hn (hg _ (closed S _ x hx) ⟨D.d 0, (D.d_sq 0).trans e.symm⟩)
    exact ⟨fun f hf => kill f.toDGAMor hf (f.map_cupI (i+1) x x), kill⟩
  refine ⟨?_, fun _ _ _ _ _ _ f i x => f.map_cupI (i+1) x x,
    fun _ _ _ _ => obstruction, ?_⟩
  · intro A inst S i
    refine ⟨closed S (i+1), ?_, ?_⟩
    · intro x y hx hy he
      obtain ⟨u, hu⟩ := he
      unfold IsCocycle at hx hy
      refine ⟨S.cupI (i+1) u x + S.cupI (i+1) y u + S.cupI i u u, ?_⟩
      rw [S.d_add, S.d_add, S.steenrod, S.steenrod, diag, hx, hy, hu, zr, zl]
      simp only [S.cupI_add_left, S.cupI_add_right]
      generalize S.cupI (i+1) x x = a
      generalize S.cupI (i+1) y y = b
      generalize S.cupI (i+1) y x = c
      generalize S.cupI i u x = p
      generalize S.cupI i x u = q
      generalize S.cupI i y u = r
      generalize S.cupI i u y = s
      calc
        _ = a + b + (c+c) + (p+p) + (q+q) + (r+r) + (s+s) := by abel
        _ = _ := by simp only [S.char2, add_zero]
    · intro x y hx hy
      unfold IsCocycle at hx hy
      refine ⟨S.cupI (i+1+1) x y, ?_⟩
      rw [S.steenrod, hx, hy, zl, zr, S.cupI_add_left, S.cupI_add_right,
        S.cupI_add_right]
      symm
      calc
        _ = S.cupI (i+1) x y + S.cupI (i+1) y x +
            ((S.cupI (i+1) x x + S.cupI (i+1) y y) +
             (S.cupI (i+1) x x + S.cupI (i+1) y y)) := by abel
        _ = _ := by simp only [S.char2, add_zero, zero_add]
  · have h : IsStrictComm exampleDGA.toChar2DGA := fun x y => mul_comm x y
    refine ⟨ZMod 2, inferInstance, exampleDGA, ZMod 2, inferInstance,
      exampleDGA.toChar2DGA, h, ?_, (obstruction exampleDGA _ h 0 1 rfl ?_).1⟩
    · refine ⟨⟨id, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩,
        fun _ _ hb => hb, fun y hy => ⟨y, hy, 0, (exampleDGA.char2 y).symm⟩⟩
    · rintro ⟨u, hu⟩
      change (0 : ZMod 2) = 1 * 1 at hu
      simp at hu
