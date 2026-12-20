import OMAStatements.S_mo_363844
import Mathlib

-- Problem: mo-363844
-- Upstream: https://mathoverflow.net/questions/363844
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_363844

namespace OMA.Aux_mo_363844

lemma rotate (A : E1Algebra) {n : Nat} (x : CycBar A n) (k : Nat)
    (i j : Fin (n + 1)) (h : j.val + k = i.val ∨ j.val + k = i.val + n + 1) :
    cyclicPow A k x i = x j := by
  induction k generalizing i with
  | zero =>
    have e : i = j := Fin.ext (by omega)
    subst i
    rfl
  | succ k ih =>
    rw [cyclicPow]
    unfold cyclicOp
    split <;> apply ih <;> simp only <;> omega

def project (A B : E1Algebra) : HH0 (tensorAlg A B) → HH0 A × HH0 B :=
  Quot.lift (fun p : (tensorAlg A B).Carrier =>
    (Quot.mk (HH0Rel A) p.1, Quot.mk (HH0Rel B) p.2)) (by
      rintro _ _ ⟨u, v, rfl, rfl⟩
      exact Prod.ext (Quot.sound ⟨u.1, v.1, rfl, rfl⟩)
        (Quot.sound ⟨u.2, v.2, rfl, rfl⟩))

def pairClass (A B : E1Algebra) (a : A.Carrier) : HH0 B → HH0 (tensorAlg A B) :=
  Quot.lift (fun b => Quot.mk (HH0Rel (tensorAlg A B)) (a, b)) (by
    rintro _ _ ⟨u, v, rfl, rfl⟩
    exact Quot.sound ⟨(a, u), (A.one, v), Prod.ext (A.mul_one a).symm rfl,
      Prod.ext (A.one_mul a).symm rfl⟩)

def combine (A B : E1Algebra) : HH0 A → HH0 B → HH0 (tensorAlg A B) :=
  Quot.lift (pairClass A B) (by
    rintro _ _ ⟨u, v, rfl, rfl⟩
    funext q
    refine Quot.inductionOn q ?_
    intro b
    exact Quot.sound (r := HH0Rel (tensorAlg A B))
      ⟨(u, b), (v, B.one), Prod.ext rfl (B.mul_one b).symm,
        Prod.ext rfl (B.one_mul b).symm⟩)

end OMA.Aux_mo_363844

open OMA.Aux_mo_363844

theorem OMA.solution : type_of% @OMA.S_mo_363844.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B n
    refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro i x
      apply Prod.ext <;> funext j <;> simp only [cycPhi, face] <;> split_ifs <;> rfl
    · intro i x
      apply Prod.ext <;> funext j <;> simp only [cycPhi, degen] <;> split_ifs <;> rfl
    · intro x
      apply Prod.ext <;> funext j <;> simp only [cycPhi, cyclicOp] <;> split_ifs <;> rfl
    · intro x
      funext i
      exact rotate A x (n + 1) i i (Or.inr (by omega))
  · intro A B
    refine ⟨project A B, ⟨fun p => combine A B p.1 p.2, ?_, ?_⟩, fun _ _ => rfl⟩
    · intro q
      exact Quot.inductionOn q (fun _ => rfl)
    · rintro ⟨a, b⟩
      refine Quot.inductionOn a ?_
      intro u
      exact Quot.inductionOn b (fun _ => rfl)
  · refine ⟨⟨Bool → Bool, id, Function.comp, fun _ _ _ => rfl,
      fun _ => rfl, fun _ => rfl⟩, fun _ => true, fun _ => false, ?_⟩
    intro h
    have e : true = false := congrFun h true
    cases e
