import OMAStatements.S_mo_196016
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w2D
open OMA.S_mo_196016

theorem f2_add_zero {V : Type} (D : F2VecData V) (x : V) : D.add x D.zero = x := by
  rw [D.add_comm, D.zero_add]

theorem f2_cancel {V : Type} (D : F2VecData V) (P Q R : V) :
    D.add (D.add P Q) (D.add Q R) = D.add P R := by
  rw [D.add_assoc, ← D.add_assoc Q Q R, D.add_self, D.zero_add]

theorem f2_zero_of {V : Type} (D : F2VecData V) (x : V) (h : x = D.add x x) : x = D.zero := by
  rw [h, D.add_self]

section
variable {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M)

theorem act_zero_right (a : A) : mod.act a mod.zero = mod.zero := by
  apply f2_zero_of mod.toF2VecData
  conv_lhs => rw [← mod.zero_add mod.zero]
  exact mod.act_add_right a _ _

theorem act_zero_left (m : M) : mod.act H.zero m = mod.zero := by
  apply f2_zero_of mod.toF2VecData
  conv_lhs => rw [← H.zero_add H.zero]
  exact mod.act_add_left _ _ m

theorem cup1_zero_left (b : A) : H.cup1 H.zero b = H.zero := by
  apply f2_zero_of H.toF2VecData
  conv_lhs => rw [← H.zero_add H.zero]
  exact H.cup1_add_left _ _ b

theorem cup1_zero_right (b : A) : H.cup1 b H.zero = H.zero := by
  apply f2_zero_of H.toF2VecData
  conv_lhs => rw [← H.zero_add H.zero]
  exact H.cup1_add_right b _ _

theorem htpy_cycles (a b : A) (ha : H.d a = H.zero) (hb : H.d b = H.zero) :
    H.d (H.cup1 a b) = H.add (H.mul a b) (H.mul b a) := by
  have := H.cup1_comm_htpy a b
  rw [ha, hb, cup1_zero_left, cup1_zero_right, H.zero_add, f2_add_zero H.toF2VecData] at this
  exact this

theorem p1b (m : M) (a b : A) :
        mod.add (mod.dM (rightAssocHtpy (H := H) mod m a b))
          (mod.add (rightAssocHtpy (H := H) mod (mod.dM m) a b)
            (mod.add (rightAssocHtpy (H := H) mod m (H.d a) b)
              (rightAssocHtpy (H := H) mod m a (H.d b)))) =
        mod.add (rightAct mod m (H.mul a b)) (rightAct mod (rightAct mod m a) b) := by
  simp only [rightAssocHtpy, rightAct]
  rw [mod.dM_act, f2_cancel mod.toF2VecData, ← mod.act_add_left, ← mod.act_add_left,
    H.cup1_comm_htpy, mod.act_add_left, mod.act_mul b a m]

theorem part1 :
      (∀ m, rightAct mod m H.one = m) ∧
      (∀ m a b,
        mod.add (mod.dM (rightAssocHtpy (H := H) mod m a b))
          (mod.add (rightAssocHtpy (H := H) mod (mod.dM m) a b)
            (mod.add (rightAssocHtpy (H := H) mod m (H.d a) b)
              (rightAssocHtpy (H := H) mod m a (H.d b)))) =
        mod.add (rightAct mod m (H.mul a b)) (rightAct mod (rightAct mod m a) b)) :=
  ⟨fun m => mod.act_one m, p1b H mod⟩

theorem part2 :
      (∀ a b, H.d a = H.zero → H.d b = H.zero →
        HomEq H.toF2VecData H.d (H.mul a b) (H.mul b a)) ∧
      (∀ m a b, mod.dM m = mod.zero → H.d a = H.zero → H.d b = H.zero →
        HomEq mod.toF2VecData mod.dM
          (rightAct mod (rightAct mod m a) b) (rightAct mod m (H.mul a b))) ∧
      (∀ m₁ m₂ a₁ a₂, mod.dM m₁ = mod.zero → H.d a₂ = H.zero →
        HomEq mod.toF2VecData mod.dM m₁ m₂ → HomEq H.toF2VecData H.d a₁ a₂ →
        HomEq mod.toF2VecData mod.dM (rightAct mod m₁ a₁) (rightAct mod m₂ a₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    exact ⟨H.cup1 a b, (htpy_cycles H a b ha hb).symm⟩
  · intro m a b hm ha hb
    refine ⟨rightAssocHtpy (H := H) mod m a b, ?_⟩
    have := p1b H mod m a b
    simp only [rightAssocHtpy, rightAct] at this ⊢
    rw [hm, ha, hb, act_zero_right, cup1_zero_left, cup1_zero_right, act_zero_left,
      mod.zero_add, mod.zero_add, f2_add_zero mod.toF2VecData] at this
    rw [this, mod.add_comm]
  · rintro m₁ m₂ a₁ a₂ hm ha ⟨z1, hz1⟩ ⟨z2, hz2⟩
    refine ⟨mod.add (mod.act z2 m₁) (mod.act a₂ z1), ?_⟩
    simp only [rightAct]
    rw [mod.dM_add, mod.dM_act, mod.dM_act, hm, ha, act_zero_right, act_zero_left,
      f2_add_zero mod.toF2VecData, mod.zero_add, ← hz1, ← hz2, mod.act_add_left,
      mod.act_add_right, mod.add_assoc, ← mod.add_assoc (mod.act a₂ m₁) (mod.act a₂ m₁),
      mod.add_self, mod.zero_add]

theorem part3 :
      (∀ m a b c,
        rightAssocHtpy (H := H) mod m (H.mul a b) c =
          mod.add (mod.act a (rightAssocHtpy (H := H) mod m b c))
            (rightAssocHtpy (H := H) mod (mod.act b m) a c)) ∧
      (∀ m a c, mod.dM m = mod.zero → H.d a = H.zero → H.d c = H.zero →
        HomEq mod.toF2VecData mod.dM
          (rightAct mod (mod.act a m) c) (mod.act a (rightAct mod m c))) := by
  refine ⟨?_, ?_⟩
  · intro m a b c
    simp only [rightAssocHtpy]
    rw [H.hirsch, mod.act_add_left, mod.act_mul, mod.act_mul]
  · intro m a c hm ha hc
    refine ⟨mod.act (H.cup1 c a) m, ?_⟩
    simp only [rightAct]
    rw [mod.dM_act, hm, act_zero_right, f2_add_zero mod.toF2VecData, htpy_cycles H c a hc ha,
      mod.act_add_left, mod.act_mul, mod.act_mul]

end

theorem part4 :
    (let reg := regularLeftMod witnessHGA.toDGAlgF2
     witnessHGA.mul witnessX witnessY ≠ witnessHGA.mul witnessY witnessX ∧
     rightAct reg (rightAct reg witnessHGA.one witnessX) witnessY ≠
       rightAct reg witnessHGA.one (witnessHGA.mul witnessX witnessY) ∧
     rightAssocHtpy (H := witnessHGA) reg witnessHGA.one witnessX witnessY = witnessW ∧
     HomEq reg.toF2VecData reg.dM
       (rightAct reg (rightAct reg witnessHGA.one witnessX) witnessY)
       (rightAct reg witnessHGA.one (witnessHGA.mul witnessX witnessY))) := by
  intro reg
  refine ⟨?_, ?_, rfl, ⟨witnessW, rfl⟩⟩
  · intro h
    have h2 := congrArg Vec5.z h
    change true = false at h2
    cases h2
  · intro h
    have h2 := congrArg Vec5.z h
    change false = true at h2
    cases h2

end OMA.X210w2D

theorem OMA.solution : type_of% @OMA.S_mo_196016.main :=
  ⟨fun H mod => OMA.X210w2D.part1 H mod, fun H mod => OMA.X210w2D.part2 H mod,
    fun H mod => OMA.X210w2D.part3 H mod, OMA.X210w2D.part4⟩
