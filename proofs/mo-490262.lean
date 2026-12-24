import OMAStatements.S_mo_490262
import Mathlib

-- Problem: mo-490262
-- Upstream: https://mathoverflow.net/questions/490262
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_490262

namespace OMA.Aux_mo_490262

variable {B : Type} [CommRing B] {f : B} {D : TargetCDGA}

def extend (P : PushoutPair B f D) : KoszulCDGAMor B f D := by
  letI := D.inst
  have sq : P.eps * P.eps = 0 := P.eps_sq
  have closed : ∀ b, D.diff (P.phi b) = 0 := P.phi_closed
  have odd : D.sign P.eps = -P.eps := P.eps_odd
  refine ⟨fun x => P.phi x.deg0 + P.phi x.degNeg1 * P.eps, ?_, ?_, ?_, ?_, ?_⟩
  · change P.phi 1 + P.phi 0 * P.eps = 1
    simp
  · intro x y
    change P.phi (x.deg0 + y.deg0) + P.phi (x.degNeg1 + y.degNeg1) * P.eps =
      (P.phi x.deg0 + P.phi x.degNeg1 * P.eps) + (P.phi y.deg0 + P.phi y.degNeg1 * P.eps)
    simp only [map_add]
    ring
  · intro x y
    change P.phi (x.deg0 * y.deg0) + P.phi (x.deg0 * y.degNeg1 + x.degNeg1 * y.deg0) * P.eps =
      (P.phi x.deg0 + P.phi x.degNeg1 * P.eps) * (P.phi y.deg0 + P.phi y.degNeg1 * P.eps)
    simp only [map_mul, map_add]
    linear_combination -(P.phi x.degNeg1 * P.phi y.degNeg1) * sq
  · intro x
    have sa (a b) : D.sign (a + b) = D.sign a + D.sign b := D.sign_add a b
    have sm (a b) : D.sign (a * b) = D.sign a * D.sign b := D.sign_mul a b
    rw [sa, sm, P.phi_even, P.phi_even, odd]
    change P.phi x.deg0 + P.phi (-x.degNeg1) * P.eps =
      P.phi x.deg0 + P.phi x.degNeg1 * -P.eps
    simp
  · intro x
    have da (a b) : D.diff (a + b) = D.diff a + D.diff b := D.diff_add a b
    have dm (a b) : D.diff (a * b) = D.diff a * b + D.sign a * D.diff b := D.leibniz a b
    rw [da, dm, closed, closed, P.phi_even, P.eps_diff]
    change P.phi (f * x.degNeg1) + P.phi 0 * P.eps =
      0 + (0 * P.eps + P.phi x.degNeg1 * P.phi f)
    simp [mul_comm]

def restrict (F : KoszulCDGAMor B f D) : PushoutPair B f D := by
  letI := D.inst
  have add (x y) : F.toFun (koszulAdd x y) = F.toFun x + F.toFun y := F.map_add x y
  have mul (x y) : F.toFun (koszulMul x y) = F.toFun x * F.toFun y := F.map_mul x y
  have zero : F.toFun ⟨0, 0⟩ = 0 := by
    have e := add ⟨0, 0⟩ ⟨0, 0⟩
    simp [koszulAdd] at e
    exact e
  let g : B →+* D.carrier :=
    { toFun := fun b => F.toFun ⟨b, 0⟩
      map_one' := F.map_one
      map_zero' := zero
      map_add' := fun a b => by simpa [koszulAdd] using add ⟨a, 0⟩ ⟨b, 0⟩
      map_mul' := fun a b => by simpa [koszulMul] using mul ⟨a, 0⟩ ⟨b, 0⟩ }
  refine ⟨g, ?_, ?_, F.toFun ⟨0, 1⟩, ?_, ?_, ?_⟩
  · intro b
    change D.sign (F.toFun ⟨b, 0⟩) = F.toFun ⟨b, 0⟩
    rw [← F.map_sign]
    simp [koszulSign]
  · intro b
    change D.diff (F.toFun ⟨b, 0⟩) = 0
    rw [← F.map_diff]
    simp [koszulDiff, zero]
  · change D.sign (F.toFun ⟨0, 1⟩) = -F.toFun ⟨0, 1⟩
    rw [← F.map_sign, eq_neg_iff_add_eq_zero, ← add]
    simp [koszulSign, koszulAdd, zero]
  · change F.toFun ⟨0, 1⟩ * F.toFun ⟨0, 1⟩ = 0
    rw [← mul]
    simp [koszulMul, zero]
  · change D.diff (F.toFun ⟨0, 1⟩) = F.toFun ⟨f, 0⟩
    rw [← F.map_diff]
    simp [koszulDiff]

variable (M : BDGMod B)

lemma transport {i j : Int} (e : i = j) (b : B) (x : M.obj i) :
    cast (congrArg M.obj e) (M.smul i b x) =
    M.smul j b (cast (congrArg M.obj e) x) := by
  cases e
  rfl

def action (H : NullHomotopy B f M) : KoszulDGAction B f M where
  act0 := M.smul
  act1 n b x := M.smul (n - 1) b (H.h n x)
  act0_eq _ _ _ := rfl
  act1_add n b x y := by rw [H.h_add, M.smul_add]
  act1_smul n a b x := M.mul_smul _ a b _
  act1_comm n a b x := by rw [H.h_smul, ← M.mul_smul, mul_comm, M.mul_smul]
  act1_sq n a b x := by rw [H.h_smul, H.h_sq, M.smul_zero, M.smul_zero]
  leibniz n b x := by
    let _ := M.inst (n - 1 + 1)
    have subrule (u v w : M.obj (n - 1 + 1)) :
        u + v = w → u = w + -v := by
      rw [← sub_eq_add_neg, eq_sub_iff_add_eq]
      exact id
    apply subrule
    rw [M.d_smul, transport M (by omega : n + 1 - 1 = n - 1 + 1),
      mul_comm f b, M.mul_smul, transport M (Int.sub_add_cancel n 1).symm]
    exact (M.smul_add _ b _ _).symm.trans (congrArg (M.smul _ b) (H.homotopy n x))

def hom (K : KoszulDGAction B f M) : NullHomotopy B f M where
  h n := K.act1 n 1
  h_add n := K.act1_add n 1
  h_smul n := K.act1_comm n 1
  h_sq n := K.act1_sq n 1 1
  homotopy n x := by
    let _ := M.inst (n - 1 + 1)
    have subrule (u v w : M.obj (n - 1 + 1)) :
        u = w + -v → u + v = w := by
      rw [← sub_eq_add_neg, eq_sub_iff_add_eq]
      exact id
    apply subrule
    have e := K.leibniz n 1 x
    rw [mul_one] at e
    exact e

end OMA.Aux_mo_490262

open OMA.Aux_mo_490262

theorem OMA.solution : type_of% @OMA.S_mo_490262.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B _ f x y z
    simp only [koszulDiff, koszulMul, koszulAdd, koszulSign, KoszulElem.mk.injEq]
    exact ⟨⟨mul_zero _, trivial⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
  · intro A _
    refine ⟨fun p h n => h (n + 1), ?_, ?_⟩
    · intro a
      exact ⟨⟨fun n => if n = 0 then a else 0, 1, fun n hn => if_neg (by omega)⟩, rfl⟩
    · intro p
      constructor
      · intro hp
        obtain ⟨N, hN⟩ := p.bound
        refine ⟨⟨fun n => p.coeff (n + 1), N, fun n hn => hN _ (by omega)⟩, ?_⟩
        rintro (_ | n)
        · exact hp.symm
        · rfl
      · rintro ⟨q, h⟩
        exact (h 0).symm
  · intro B _ f D
    let _ := D.inst
    refine ⟨extend, restrict, fun _ _ => rfl, ?_, ?_⟩
    · intro F x
      change F.toFun ⟨x.deg0, 0⟩ + F.toFun ⟨x.degNeg1, 0⟩ * F.toFun ⟨0, 1⟩ = F.toFun x
      have add (a b) : F.toFun (koszulAdd a b) = F.toFun a + F.toFun b := F.map_add a b
      have mul (a b) : F.toFun (koszulMul a b) = F.toFun a * F.toFun b := F.map_mul a b
      rw [← mul, ← add]
      simp [koszulAdd, koszulMul]
    · intro P
      constructor
      · intro b
        change P.phi b + P.phi 0 * P.eps = P.phi b
        simp
      · change P.phi 0 + P.phi 1 * P.eps = P.eps
        simp
  · intro B _ f
    refine ⟨action, hom, fun _ _ _ _ _ => rfl, ?_, ?_, ?_⟩
    · intro M H n x
      exact M.one_smul _ _
    · intro M K n b x
      have e := K.act1_smul n b 1 x
      rw [mul_one] at e
      exact e.symm
    · intro M N H G φ hφ
      constructor
      · intro h n x
        simpa only [action, M.one_smul, N.one_smul] using h n 1 x
      · intro h n b x
        exact (hφ _ b _).trans (congrArg (N.smul _ b) (h n x))
