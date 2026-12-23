import OMAStatements.S_mo_393719
import Mathlib

-- Problem: mo-393719
-- Upstream: https://mathoverflow.net/questions/393719
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_393719
open OMA.S_mo_393719

lemma ext {x y : Eisenstein} (h : x.re = y.re) (g : x.im = y.im) : x = y := by
  cases x
  cases y
  simp_all

lemma central (c : Eisenstein) (M : Mat3) :
    Mat3.mul (Mat3.scalar c) M = Mat3.mul M (Mat3.scalar c) := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply ext <;>
    simp [Mat3.mul, Mat3.scalar, Eis.add, Eis.mul, Eis.zero] <;> ring


lemma ke (a b : Eisenstein) :
    Mat3.mul Kmat (Emat a b) = Mat3.smul Eis.omega2 (Mat3.mul (Emat a b) Kmat) := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply ext <;>
    simp [Mat3.mul, Mat3.smul, Kmat, Emat, Eis.add, Eis.mul, Eis.zero, Eis.one, Eis.omega, Eis.omega2] <;> ring


lemma kf (b : Eisenstein) :
    Mat3.mul Kmat (Fmat b) = Mat3.smul Eis.omega (Mat3.mul (Fmat b) Kmat) := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply ext <;>
    simp [Mat3.mul, Mat3.smul, Kmat, Fmat, Eis.add, Eis.mul, Eis.zero, Eis.one, Eis.omega, Eis.omega2]


lemma ef (a b : Eisenstein) :
    Mat3.smul (Eis.sub Eis.omega Eis.omega2)
        (Mat3.sub (Mat3.mul (Emat a b) (Fmat b)) (Mat3.mul (Fmat b) (Emat a b))) =
        Mat3.sub Kmat KinvMat := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply ext <;>
    simp [Mat3.mul, Mat3.smul, Mat3.sub, Kmat, KinvMat, Emat, Fmat, Eis.add, Eis.mul, Eis.sub, Eis.zero, Eis.one, Eis.omega, Eis.omega2] <;> ring


lemma ec (a b : Eisenstein) :
    Mat3.cube (Emat a b) =
        Mat3.scalar (Eis.mul (Eis.mul (Eis.mul a a) b) (Eis.add (Eis.mul a b) Eis.one)) := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply ext <;>
    simp [Mat3.cube, Mat3.mul, Mat3.scalar, Emat, Eis.add, Eis.mul, Eis.zero, Eis.one] <;> ring


lemma fc (b : Eisenstein) :
    Mat3.cube (Fmat b) = Mat3.scalar b := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply ext <;>
    simp [Mat3.cube, Mat3.mul, Mat3.scalar, Fmat, Eis.add, Eis.mul, Eis.zero, Eis.one]



end OMA.Aux_mo_393719

open OMA.S_mo_393719 OMA.Aux_mo_393719

theorem OMA.solution : type_of% @OMA.S_mo_393719.main := by
  refine ⟨⟨rfl, ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · intro h
    cases h
  · intro h
    cases h
  · intro a b
    refine ⟨?_, ?_, ke a b, kf b, ef a b⟩ <;>
      funext i j <;> fin_cases i <;> fin_cases j <;> rfl
  · intro a b
    have hk : Mat3.cube Kmat = Mat3.id := by
      funext i j
      fin_cases i <;> fin_cases j <;> rfl
    refine ⟨ec a b, fc b, hk, ?_⟩
    intro M
    rw [ec, fc, hk]
    exact ⟨central _ M, central _ M, central Eis.one M⟩
  · intro b h
    have e := congrArg (fun M : Mat3 => (M 1 0).re) h
    change (0 : Int) = 1 at e
    contradiction
