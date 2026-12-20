import OMAStatements.S_mo_85469
import Mathlib

-- Problem: mo-85469
-- Upstream: https://mathoverflow.net/questions/85469
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_85469
open OMA.S_mo_85469
variable {d : Nat}

lemma da (u w v : Fin d → Int) : dot (addVec u w) v = dot u v + dot w v := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    simp only [dot, addVec]
    unfold addVec at ih
    rw [ih]
    ring

lemma ds (k : Int) (u v : Fin d → Int) : dot (smulVec k u) v = k * dot u v := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    simp only [dot, smulVec]
    unfold smulVec at ih
    rw [ih]
    ring

lemma dn (u v : Fin d → Int) : dot u (negVec v) = -dot u v := by
  induction d with
  | zero => simp [dot]
  | succ d ih =>
    simp only [dot, negVec]
    unfold negVec at ih
    rw [ih]
    ring

lemma bound (V : List (Fin d → Int)) (u : Fin d → Int) (n : Nat) :
    thurstonNorm V u ≤ n ↔ ∀ v ∈ V, (dot u v).natAbs ≤ n := by
  have aux (a : Nat) :
      V.foldl (fun acc v => max acc (dot u v).natAbs) a ≤ n ↔
      a ≤ n ∧ ∀ v ∈ V, (dot u v).natAbs ≤ n := by
    induction V generalizing a with
    | nil => simp
    | cons v V ih => simp [ih, and_assoc]
  simp [thurstonNorm, aux]

lemma member (V : List (Fin d → Int)) (u v : Fin d → Int) (h : v ∈ V) :
    (dot u v).natAbs ≤ thurstonNorm V u :=
  (bound V u _).mp le_rfl v h

lemma scale (V : List (Fin d → Int)) (u : Fin d → Int) (k : Int) :
    thurstonNorm V (smulVec k u) = k.natAbs * thurstonNorm V u := by
  apply le_antisymm
  · apply (bound _ _ _).mpr
    intro v hv
    rw [ds, Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (member V u v hv)
  · by_cases hk : k.natAbs = 0
    · simp [hk]
    rw [Nat.mul_comm]
    apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).mp
    apply (bound _ _ _).mpr
    intro v hv
    apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).mpr
    rw [Nat.mul_comm, ← Int.natAbs_mul, ← ds]
    exact member _ _ _ hv

end OMA.Aux_mo_85469

open OMA.S_mo_85469 OMA.Aux_mo_85469

theorem OMA.solution : type_of% @OMA.S_mo_85469.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g b
    unfold chiMinus
    omega
  · intro d V u w k
    refine ⟨?_, scale V u k, ?_⟩
    · have e : negVec u = smulVec (-1) u := by
        funext i
        simp [smulVec, negVec]
      rw [e, scale]
      simp
    · apply (bound _ _ _).mpr
      intro v hv
      rw [da]
      have := member V u v hv
      have := member V w v hv
      omega
  · intro d V v symm hv
    have face (u : Fin d → Int) (hu : FaceCone V v u) :
        0 ≤ dot u v ∧ (thurstonNorm V u : Int) = dot u v := by
      have upper : thurstonNorm V u ≤ (dot u v).natAbs := by
        apply (bound _ _ _).mpr
        intro x hx
        have h := hu x hx
        have h' := hu _ (symm x hx)
        rw [dn] at h'
        omega
      have h := hu _ (symm v hv)
      rw [dn] at h
      have := member V u v hv
      omega
    refine ⟨face, ?_, ?_⟩
    · intro a b ha hb
      have hc : FaceCone V v (addVec a b) := by
        intro x hx
        rw [da, da]
        exact add_le_add (ha x hx) (hb x hx)
      refine ⟨hc, ?_⟩
      have h := (face _ hc).2
      rw [da, ← (face _ ha).2, ← (face _ hb).2] at h
      omega
    · intro k u hk hu x hx
      rw [ds, ds]
      exact mul_le_mul_of_nonneg_left (hu x hx) hk
  · intro d V v u w hu
    refine ⟨thurstonNorm V w + (dot w v).natAbs + 1, ?_⟩
    intro m hm x hx ne
    rw [da, da, ds, ds]
    have gap : dot u x + 1 ≤ dot u v := hu x hx ne
    have h := mul_le_mul_of_nonneg_left gap (Int.natCast_nonneg m)
    rw [mul_add, mul_one] at h
    have hx' := member V w x hx
    omega
  · intro u
    constructor
    · simp only [thurstonNorm, whiteheadVerts, List.foldl_cons, List.foldl_nil, dot, vec2]
      omega
    · have h (a b : Int) (h : a ≠ 1 ∨ b ≠ 1) : vec2 a b ≠ vec2 1 1 := by
        intro e
        have e0 : a = 1 := congrFun e ⟨0, by decide⟩
        have e1 : b = 1 := congrFun e ⟨1, by decide⟩
        omega
      simp [OpenFaceCone, whiteheadVerts, h 1 (-1) (by decide), h (-1) 1 (by decide),
        h (-1) (-1) (by decide), dot, vec2]
      omega
