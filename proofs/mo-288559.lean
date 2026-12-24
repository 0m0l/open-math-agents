import OMAStatements.S_mo_288559
import Mathlib

namespace OMA.P_mo_288559
open OMA.S_mo_288559

instance zz (A : AbGroup) : Zero A.carrier := ⟨A.zero⟩
instance aa (A : AbGroup) : Add A.carrier := ⟨A.add⟩
instance nn (A : AbGroup) : Neg A.carrier := ⟨A.neg⟩

instance acg (A : AbGroup) : AddCommGroup A.carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel := A.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem add_eq (A : AbGroup) (x y : A.carrier) : A.add x y = x + y := rfl
theorem zero_eq (A : AbGroup) : A.zero = (0 : A.carrier) := rfl

theorem nsmul_eq (A : AbGroup) (n : ℕ) (x : A.carrier) : nsmul A n x = n • x := by
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih =>
    rw [succ_nsmul, ← ih]
    show A.add x (nsmul A n x) = A.add (nsmul A n x) x
    exact A.add_comm _ _

def hom {A B : AbGroup} (f : AbHom A B) : A.carrier →+ B.carrier where
  toFun := f.toFun
  map_zero' := f.map_zero
  map_add' := f.map_add

theorem f_nsmul {A B : AbGroup} (f : AbHom A B) (n : ℕ) (x : A.carrier) :
    f.toFun (n • x) = n • f.toFun x := map_nsmul (hom f) n x

theorem part1 (C : CoarseModuliPic) (N : Nat) (hN : HasUniformStabBound C N)
    (L : C.PicStack.carrier) :
    ∃ L_M : C.PicM.carrier, C.pullback.toFun L_M = nsmul C.PicStack N L ∧
      ∀ L_M' : C.PicM.carrier, C.pullback.toFun L_M' = nsmul C.PicStack N L → L_M' = L_M := by
  obtain ⟨LM, hLM⟩ := (C.descent_iff (nsmul C.PicStack N L)).2 (fun x => by
    rw [nsmul_eq, f_nsmul, ← nsmul_eq]; exact hN.2 x _)
  exact ⟨LM, hLM, fun L' hL' => C.pullback_injective _ _ (hL'.trans hLM.symm)⟩

end OMA.P_mo_288559

open OMA.S_mo_288559 OMA.P_mo_288559 in
/-- Uniform stabilizer exponent N kills all characters of N·L so it descends (uniquely, by injectivity); everything else is group arithmetic and a finite Z/12 computation. -/
theorem OMA.solution : type_of% @OMA.S_mo_288559.main := by
  refine ⟨part1, fun C N hN => ⟨⟨fun a ha => ⟨1, one_pos, ?_⟩, fun b => ?_⟩, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [nsmul_eq, one_smul]
    exact C.pullback_injective _ _ (ha.trans C.pullback.map_zero.symm)
  · obtain ⟨LM, hLM, _⟩ := part1 C N hN b
    exact ⟨N, hN.1, LM, hLM⟩
  · intro L₁ L₂ M₁ M₂ h1 h2
    rw [C.pullback.map_add, h1, h2, nsmul_eq, nsmul_eq, nsmul_eq, add_eq, add_eq, smul_add]
  · intro k hk1 hk2
    rintro ⟨_, h⟩
    have h' := congrArg Fin.val h
    interval_cases k <;> simp_all [m11Pic, hodgeClassM11, nsmul, cyclicAbGroup]
  · exact ⟨PUnit.unit, rfl⟩
  · refine ⟨fun a _ => ⟨1, one_pos, rfl⟩, fun b => ⟨12, by norm_num, PUnit.unit, ?_⟩⟩
    have key : ∀ v : Fin 12, (m11Pic.pullback.toFun PUnit.unit).val =
        (nsmul m11Pic.PicStack 12 v).val := by decide +kernel
    exact Fin.ext (key b)
  · intro C S N L_M L h k
    have e : C.pullback.toFun (nsmul C.PicM k L_M) = nsmul C.PicStack (k * N) L := by
      rw [nsmul_eq, f_nsmul, ← nsmul_eq, h, nsmul_eq, nsmul_eq, nsmul_eq, mul_smul]
    exact ⟨e, ⟨e ▸ S.secPullback (nsmul C.PicM k L_M)⟩⟩
