import OMAStatements.S_mo_227339
import Mathlib

-- Problem: mo-227339
-- Upstream: https://mathoverflow.net/questions/227339
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_227339
open OMA.S_mo_227339

variable {G : GaloisGroup}

theorem productModule (c d : QuadChar G) (M : GaloisAbModule G) :
    twistAbModule d (twistAbModule c M) = twistAbModule (QuadChar.mul c d) M := by
  unfold twistAbModule
  congr 1
  funext g x
  cases hc : c.val g <;> cases hd : d.val g <;>
    simp [QuadChar.mul, hc, hd, M.neg_neg]

theorem motiveEq {M N : OneMotive G} (hx : M.X = N.X) (ha : M.A = N.A)
    (hu : HEq M.u.toFun N.u.toFun) : M = N := by
  obtain ⟨X, A, ⟨f, _⟩⟩ := M
  obtain ⟨Y, B, ⟨g, _⟩⟩ := N
  change X = Y at hx
  change A = B at ha
  subst Y B
  have h : f = g := eq_of_heq hu
  subst g
  rfl

theorem productMotive (c d : QuadChar G) (M : OneMotive G) :
    twistOneMotive d (twistOneMotive c M) = twistOneMotive (QuadChar.mul c d) M :=
  motiveEq (productModule c d M.X) (productModule c d M.A) HEq.rfl

theorem torsion (c : QuadChar G) (M : GaloisAbModule G) (g : G.Carrier)
    (x : M.Carrier) (h : M.add x x = M.zero) :
    (twistAbModule c M).act g x = M.act g x := by
  have hx : M.neg x = x := calc
    M.neg x = M.add M.zero (M.neg x) := (M.zero_add _).symm
    _ = M.add (M.add x x) (M.neg x) := by rw [h]
    _ = x := by rw [M.add_assoc, M.add_neg, M.add_comm, M.zero_add]
  cases hc : c.val g <;> simp [twistAbModule, hc, ← M.act_neg, hx]

end OMA.Aux_mo_227339

open OMA.S_mo_227339 OMA.Aux_mo_227339

theorem OMA.solution : type_of% @OMA.S_mo_227339.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · exact fun _ => productMotive
  · intro G c M
    have hc : QuadChar.mul c c = QuadChar.triv G := by
      unfold QuadChar.mul QuadChar.triv
      congr 1
      funext g
      cases c.val g <;> rfl
    rw [productMotive, hc]
    rfl
  · intro G c M g h
    simp [twistOneMotive, twistAbModule, h]
  · intro G c M g
    exact ⟨torsion c M.A g, torsion c M.X g⟩
