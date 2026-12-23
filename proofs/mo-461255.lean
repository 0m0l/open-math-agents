import OMAStatements.S_mo_461255
import Mathlib

-- Problem: mo-461255
-- Upstream: https://mathoverflow.net/questions/461255
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_461255
open OMA.S_mo_461255

lemma mapMul {A B : AbGroup} (f : AbHom A B) (k : Nat) (x : A.G) :
    f.toFun (nsmul A k x) = nsmul B k (f.toFun x) := by
  induction k with
  | zero => exact f.map_zero
  | succ k ih => rw [nsmul, f.map_add, ih]; rfl

lemma reflectZero {A B : AbGroup} (e : AbIso A B) (x : A.G)
    (h : e.toHom.toFun x = B.zero) : x = A.zero := by
  rw [← e.left_inv x, h, e.invHom.map_zero]

lemma double (A : AbGroup) (x : A.G) (k : Nat) :
    nsmul A (k + k) x = A.add (nsmul A k x) (nsmul A k x) := by
  suffices ∀ b, nsmul A (k + b) x = A.add (nsmul A k x) (nsmul A b x) from this k
  intro b
  induction b with
  | zero => exact (A.add_zero _).symm
  | succ b ih => rw [Nat.add_succ, nsmul, ih, A.add_assoc]; rfl

lemma cell (m j : Nat) (D : KSp2Data m) (d : Nat)
    (hd : d = 4 * m + 4 * (j + 1) - 1) (x : (D.KSpSphere d).G) :
    (D.KSpSphere d).add x x = (D.KSpSphere d).zero := by
  apply reflectZero (D.sphere_bott d)
  rw [AbHom.map_add]
  suffices ∀ y : (piKO (d + 6)).G, (piKO (d + 6)).add y y = (piKO (d + 6)).zero from this _
  have h : (d + 6) % 8 = 1 ∨ (d + 6) % 8 = 5 := by omega
  unfold piKO
  rcases h with h | h
  · rw [h]
    exact fun y => abZ2.add_neg_cancel y
  · rw [h]
    exact fun _ => rfl

lemma torsion {m : Nat} (D : KSp2Data m) (k : Nat) (x : (D.KSpQ k).G) :
    nsmul (D.KSpQ k) (2 ^ k) x = (D.KSpQ k).zero := by
  induction k with
  | zero => apply D.base_zero
  | succ j ih =>
    have h := ih ((D.iMap j).toFun x)
    rw [← mapMul] at h
    obtain ⟨y, hy⟩ := (D.cofib_exact j).2 _ h
    rw [pow_succ, mul_two, double, ← hy, ← AbHom.map_add, cell m j D _ rfl, AbHom.map_zero]

lemma intMul (k : Nat) (x : Int) : nsmul abInt k x = (k : Int) * x := by
  induction k with
  | zero => change (0 : Int) = _; simp
  | succ k ih =>
    change Int.add (nsmul abInt k x) x = _
    rw [Nat.cast_succ, add_mul, one_mul, ih]
    rfl

end OMA.Aux_mo_461255

open OMA.S_mo_461255 OMA.Aux_mo_461255 in
theorem OMA.solution : type_of% @OMA.S_mo_461255.main := by
  intro m n _ _ D f
  have e := D.sphere_bott (4 * n + 2)
  have he : piKO (4 * n + 2 + 6) = abInt := by
    have h : (4 * n + 2 + 6) % 8 = 0 ∨ (4 * n + 2 + 6) % 8 = 4 := by omega
    unfold piKO
    rcases h with h | h <;> rw [h] <;> rfl
  rw [he] at e
  refine ⟨torsion D _, ⟨e⟩, ?_⟩
  intro x
  apply reflectZero e
  have h := congrArg e.toHom.toFun (congrArg f.toFun (torsion D (n - m) x))
  rw [mapMul, mapMul, f.map_zero, e.toHom.map_zero] at h
  let z : Int := e.toHom.toFun (f.toFun x)
  have hz : (↑(2 ^ (n - m) : Nat) : Int) * z = 0 := (intMul _ z).symm.trans h
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)
