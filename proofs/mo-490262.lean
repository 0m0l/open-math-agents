import OMAStatements.S_mo_490262
import Mathlib.Tactic

open OMA.S_mo_490262

namespace OMA.P_mo_490262

def mkMor {B : Type} [CommRing B] {f : B} {D : TargetCDGA}
    (P : PushoutPair B f D) : KoszulCDGAMor B f D := by
  letI := D.inst
  refine ⟨fun x => P.phi x.deg0 + P.phi x.degNeg1 * P.eps, ?_, ?_, ?_, ?_, ?_⟩
  · change P.phi 1 + P.phi 0 * P.eps = 1
    simp
  · intro x y
    change P.phi (x.deg0 + y.deg0) + P.phi (x.degNeg1 + y.degNeg1) * P.eps =
      (P.phi x.deg0 + P.phi x.degNeg1 * P.eps) +
      (P.phi y.deg0 + P.phi y.degNeg1 * P.eps)
    simp only [map_add]
    ring
  · intro x y
    change P.phi (x.deg0 * y.deg0) +
      P.phi (x.deg0 * y.degNeg1 + x.degNeg1 * y.deg0) * P.eps =
      (P.phi x.deg0 + P.phi x.degNeg1 * P.eps) *
      (P.phi y.deg0 + P.phi y.degNeg1 * P.eps)
    simp only [map_add, map_mul]
    have he : P.eps * P.eps = 0 := P.eps_sq
    linear_combination -(P.phi x.degNeg1 * P.phi y.degNeg1) * he
  · intro x
    change P.phi x.deg0 + P.phi (-x.degNeg1) * P.eps = D.sign
      (D.inst.add (P.phi x.deg0) (D.inst.mul (P.phi x.degNeg1) P.eps))
    rw [D.sign_add, D.sign_mul, P.phi_even, P.phi_even, P.eps_odd]
    change _ = P.phi x.deg0 + P.phi x.degNeg1 * -P.eps
    rw [map_neg, neg_mul, mul_neg]
  · intro x
    change P.phi (f * x.degNeg1) + P.phi 0 * P.eps = D.diff
      (D.inst.add (P.phi x.deg0) (D.inst.mul (P.phi x.degNeg1) P.eps))
    rw [D.diff_add, D.leibniz, P.phi_closed, P.phi_closed, P.phi_even, P.eps_diff]
    change _ = 0 + (0 * P.eps + P.phi x.degNeg1 * P.phi f)
    simp [mul_comm]

def mkPair {B : Type} [CommRing B] {f : B} {D : TargetCDGA}
    (F : KoszulCDGAMor B f D) : PushoutPair B f D := by
  letI := D.inst
  have hz : F.toFun ⟨0, 0⟩ = 0 := by
    have h : F.toFun ⟨0, 0⟩ = F.toFun ⟨0, 0⟩ + F.toFun ⟨0, 0⟩ := by
      change _ = D.inst.add _ _
      simpa [koszulAdd] using F.map_add ⟨0, 0⟩ ⟨0, 0⟩
    linear_combination -h
  let phi : B →+* D.carrier := by
    refine {
      toFun := fun b => F.toFun ⟨b, 0⟩
      map_one' := F.map_one
      map_zero' := hz
      map_mul' := ?_
      map_add' := ?_ }
    · intro a b
      change _ = D.inst.mul _ _
      simpa [koszulMul] using F.map_mul ⟨a, 0⟩ ⟨b, 0⟩
    · intro a b
      change _ = D.inst.add _ _
      simpa [koszulAdd] using F.map_add ⟨a, 0⟩ ⟨b, 0⟩
  refine ⟨phi, ?_, ?_, F.toFun ⟨0, 1⟩, ?_, ?_, ?_⟩
  · intro b
    change D.sign (F.toFun ⟨b, 0⟩) = F.toFun ⟨b, 0⟩
    simpa [koszulSign] using (F.map_sign ⟨b, 0⟩).symm
  · intro b
    change D.diff (F.toFun ⟨b, 0⟩) = (0 : D.carrier)
    simpa [koszulDiff, hz] using (F.map_diff ⟨b, 0⟩).symm
  · have h : F.toFun ⟨0, -1⟩ + F.toFun ⟨0, 1⟩ = 0 := by
      change D.inst.add _ _ = _
      simpa [koszulAdd, hz] using (F.map_add ⟨0, -1⟩ ⟨0, 1⟩).symm
    have hs : F.toFun ⟨0, -1⟩ = D.sign (F.toFun ⟨0, 1⟩) := by
      simpa [koszulSign] using F.map_sign ⟨0, 1⟩
    change D.sign _ = -F.toFun ⟨0, 1⟩
    rw [← hs]
    exact eq_neg_of_add_eq_zero_left h
  · change D.inst.mul (F.toFun ⟨0, 1⟩) (F.toFun ⟨0, 1⟩) = (0 : D.carrier)
    simpa [koszulMul, hz] using (F.map_mul ⟨0, 1⟩ ⟨0, 1⟩).symm
  · change D.diff (F.toFun ⟨0, 1⟩) = F.toFun ⟨f, 0⟩
    simpa [koszulDiff] using (F.map_diff ⟨0, 1⟩).symm

def mkAct {B : Type} [CommRing B] {f : B} (M : BDGMod B)
    (H : NullHomotopy B f M) : KoszulDGAction B f M := by
  refine ⟨M.smul, fun n b x => M.smul (n - 1) b (H.h n x),
    fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intros
    rw [H.h_add, M.smul_add]
  · intros
    rw [M.mul_smul]
  · intro n a b x
    rw [H.h_smul, ← M.mul_smul, ← M.mul_smul, mul_comm a b]
  · intros
    rw [H.h_smul, H.h_sq, M.smul_zero, M.smul_zero]
  · intro n b x
    letI := M.inst (n - 1 + 1)
    have carry (i j : Int) (e : i = j) (y : M.obj i) :
        cast (congrArg M.obj e) (M.smul i b y) =
          M.smul j b (cast (congrArg M.obj e) y) := by
      cases e
      rfl
    have h := H.homotopy n x
    change M.d (n - 1) (H.h n x) + _ = _ at h
    have he := eq_sub_of_add_eq h
    simp only [sub_eq_add_neg] at he
    rw [M.d_smul, he]
    have ha (y z : M.obj (n - 1 + 1)) :
        M.smul (n - 1 + 1) b (y + z) =
          M.smul (n - 1 + 1) b y + M.smul (n - 1 + 1) b z :=
      M.smul_add (n - 1 + 1) b y z
    rw [ha]
    have neg (y : M.obj (n - 1 + 1)) :
        M.smul (n - 1 + 1) b (-y) = -M.smul (n - 1 + 1) b y := by
      exact map_neg (⟨⟨M.smul _ b, M.smul_zero _ b⟩, M.smul_add _ b⟩ :
        M.obj (n - 1 + 1) →+ M.obj (n - 1 + 1)) y
    rw [neg, ← carry n _ (Int.sub_add_cancel n 1).symm,
      ← carry (n + 1 - 1) _ (by omega), ← M.mul_smul, mul_comm b f]
    rfl

def mkHom {B : Type} [CommRing B] {f : B} (M : BDGMod B)
    (K : KoszulDGAction B f M) : NullHomotopy B f M := by
  refine ⟨fun n => K.act1 n 1, fun n => K.act1_add n 1,
    fun n b => K.act1_comm n 1 b, fun n => K.act1_sq n 1 1, ?_⟩
  intro n x
  letI := M.inst (n - 1 + 1)
  have h := K.leibniz n 1 x
  rw [mul_one] at h
  change M.d (n - 1) (K.act1 n 1 x) =
    cast (congrArg M.obj (Int.sub_add_cancel n 1).symm) (M.smul n f x) +
      -cast (congrArg M.obj (by omega : n + 1 - 1 = n - 1 + 1))
        (K.act1 (n + 1) 1 (M.d n x)) at h
  exact (eq_sub_iff_add_eq).mp (by simpa only [sub_eq_add_neg] using h)

end OMA.P_mo_490262

open OMA.P_mo_490262

theorem OMA.solution : type_of% @OMA.S_mo_490262.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B _ f x y z
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      cases x <;> cases y <;> cases z <;>
      simp [koszulDiff, koszulMul, koszulAdd, koszulSign] <;>
      (try constructor) <;> (first | trivial | ring)
  · intro A _
    refine ⟨fun p h n => h (n + 1), ?_, ?_⟩
    · intro a
      refine ⟨⟨fun n => if n = 0 then a else 0,
        ⟨1, fun n hn => if_neg (by omega)⟩⟩, ?_⟩
      simp [ev0]
    · intro p
      constructor
      · intro h
        refine ⟨⟨fun n => p.coeff (n + 1), ?_⟩, ?_⟩
        · obtain ⟨N, hN⟩ := p.bound
          exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩
        · intro n
          cases n with
          | zero => exact h.symm
          | succ n => rfl
      · rintro ⟨q, h⟩
        exact (h 0).symm
  · intro B _ f D
    letI := D.inst
    refine ⟨mkMor, mkPair, fun _ _ => rfl, ?_, ?_⟩
    · intro F x
      change D.inst.add (F.toFun ⟨x.deg0, 0⟩)
        (D.inst.mul (F.toFun ⟨x.degNeg1, 0⟩) (F.toFun ⟨0, 1⟩)) = _
      rw [← F.map_mul, ← F.map_add]
      cases x
      simp [koszulMul, koszulAdd]
    · intro P
      constructor
      · intro b
        change P.phi b + P.phi 0 * P.eps = P.phi b
        simp
      · change P.phi 0 + P.phi 1 * P.eps = P.eps
        simp
  · intro B _ f
    refine ⟨mkAct, mkHom, fun _ _ _ _ _ => rfl, ?_, ?_, ?_⟩
    · intro M H n x
      exact M.one_smul _ _
    · intro M K n b x
      change M.smul (n - 1) b (K.act1 n 1 x) = K.act1 n b x
      rw [← K.act1_smul, mul_one]
    · intro M N H J φ hs
      constructor
      · intro h n x
        simpa only [mkAct, M.one_smul, N.one_smul] using h n 1 x
      · intro h n b x
        change φ (n - 1) (M.smul (n - 1) b (H.h n x)) =
          N.smul (n - 1) b (J.h n (φ n x))
        rw [hs, h]
