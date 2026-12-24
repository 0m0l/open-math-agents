import OMAStatements.S_mo_409826
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Ring.Basic

open OMA.S_mo_409826

namespace Nearby

lemma cancel (G : GroupData) (x y z : G.Carrier)
    (h : G.mul x y = G.mul x z) : y = z := by
  have e := congrArg (G.mul (G.inv x)) h
  simpa only [← G.mul_assoc, G.mul_left_inv, G.one_mul] using e

lemma mapOne {G H : GroupData} (f : GroupHom G H) : f.toFun G.one = H.one := by
  have h := f.map_mul G.one G.one
  rw [G.one_mul] at h
  have r (x : H.Carrier) : H.mul x H.one = x := by
    apply cancel H (H.inv x)
    rw [← H.mul_assoc, H.mul_left_inv, H.one_mul]
  apply cancel H (f.toFun G.one)
  rw [r, ← h]

lemma criterion (S : ExactSeqWithSec) (H : GroupData) (ρ : GroupHom S.G H) :
    FactorsThrough S.π ρ ↔ ∀ k, ρ.toFun (S.ι.toFun k) = H.one := by
  constructor
  · rintro ⟨f, hf⟩ k
    rw [← hf, S.π_ι, mapOne]
  intro hk
  have same (x y : S.G.Carrier) (e : S.π.toFun x = S.π.toFun y) :
      ρ.toFun x = ρ.toFun y := by
    have h : S.π.toFun (S.G.mul (S.G.inv x) y) = S.Q.one := by
      rw [S.π.map_mul, ← e, ← S.π.map_mul, S.G.mul_left_inv, mapOne]
    obtain ⟨k, r⟩ := S.exact _ h
    apply cancel H (ρ.toFun (S.G.inv x))
    rw [← ρ.map_mul, ← ρ.map_mul, S.G.mul_left_inv, mapOne, ← r, hk]
  refine ⟨⟨fun q => ρ.toFun (S.sec q), ?_⟩, fun g => same _ _ (S.π_sec _)⟩
  intro x y
  rw [← ρ.map_mul]
  apply same
  rw [S.π_sec, S.π.map_mul, S.π_sec, S.π_sec]

lemma nz (E : CharZeroFieldData) (n : Nat) (hn : 0 < n) : natCastF E n ≠ E.zero := by
  have eq : natCastF E n = Nat.rec E.zero (fun _ x => E.add x E.one) n := by
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun x => E.add x E.one) ih
  rw [eq]
  exact E.char_zero n hn

local instance algRing {E : CharZeroFieldData} (A : UnitalEAlg E) : Ring A.Carrier :=
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Mul A.Carrier := ⟨A.mul⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : One A.Carrier := ⟨A.one⟩
  Ring.ofMinimalAxioms A.add_assoc A.zero_add A.add_left_neg A.mul_assoc
    A.one_mul A.mul_one A.left_distrib A.right_distrib

lemma vanish (E : CharZeroFieldData) (A : UnitalEAlg E) (T : A.Carrier) (m N : Nat)
    (hm : 0 < m) (ht : algPow A T m = A.one)
    (hn : algPow A (A.add T (A.neg A.one)) N = A.zero) : T = A.one := by
  let D := T - 1
  have pow (x : A.Carrier) (n : Nat) : algPow A x n = x ^ n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [algPow, ih, pow_succ']
      rfl
  rw [pow] at ht hn
  change T ^ m = 1 at ht
  change D ^ N = 0 at hn
  have sz (r : E.Carrier) : A.smul r 0 = 0 := by
    have e : A.smul r (0 + 0) = A.smul r 0 + A.smul r 0 := A.smul_add _ _ _
    rw [add_zero] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  have step (x : A.Carrier) (h : D * (D * x) = 0) : D * x = 0 := by
    let y := D * x
    have hy : T * y = y := by
      change (T - 1) * y = 0 at h
      rwa [sub_mul, one_mul, sub_eq_zero] at h
    have hx : T * x = x + y := by
      dsimp [y, D]
      rw [sub_mul, one_mul, add_comm, sub_add_cancel]
    have iter (n : Nat) : T ^ n * x = x + A.smul (natCastF E n) y := by
      induction n with
      | zero =>
        have e : A.smul (E.add E.zero E.zero) y = A.smul E.zero y + A.smul E.zero y :=
          A.add_smul _ _ _
        rw [E.zero_add] at e
        have ez : A.smul E.zero y = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
        rw [pow_zero, one_mul, natCastF, ez, add_zero]
      | succ n ih =>
        have e (r : E.Carrier) : T * A.smul r y = A.smul r (T * y) :=
          A.smul_mul_right _ _ _
        rw [pow_succ', mul_assoc, ih, mul_add, e, hy, hx, natCastF, A.add_smul,
          A.one_smul, add_assoc, add_comm y]
        rfl
    have e := iter m
    rw [ht, one_mul] at e
    have ey : A.smul (natCastF E m) y = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
    have ei := E.mul_inv_cancel _ (nz E m hm)
    rw [E.mul_comm] at ei
    change y = 0
    exact (A.one_smul y).symm.trans (by rw [← ei, A.mul_smul, ey, sz])
  have hd : D = 0 := by
    induction N with
    | zero =>
      rw [pow_zero] at hn
      exact (mul_one D).symm.trans (by rw [hn, mul_zero])
    | succ n ih =>
      cases n with
      | zero => simpa using hn
      | succ k =>
        apply ih
        rw [pow_succ']
        apply step
        rwa [pow_succ', pow_succ'] at hn
  exact sub_eq_zero.mp hd

local instance fieldRing (E : CharZeroFieldData) : Ring E.Carrier :=
  letI : Add E.Carrier := ⟨E.add⟩
  letI : Mul E.Carrier := ⟨E.mul⟩
  letI : Neg E.Carrier := ⟨E.neg⟩
  letI : Zero E.Carrier := ⟨E.zero⟩
  letI : One E.Carrier := ⟨E.one⟩
  Ring.ofMinimalAxioms E.add_assoc E.zero_add E.add_left_neg E.mul_assoc
    E.one_mul (fun a => (E.mul_comm _ _).trans (E.one_mul a)) E.left_distrib
    (by intro a b c; change E.mul (E.add a b) c = E.add (E.mul a c) (E.mul b c)
        rw [E.mul_comm, E.left_distrib, E.mul_comm c a, E.mul_comm c b])

lemma tauPow (E : CharZeroFieldData) (n : Nat) :
    mat2Pow (tateTau E) n = ⟨E.one, natCastF E n, E.zero, E.one⟩ := by
  have az (x) : E.add x E.zero = x := add_zero (x : E.Carrier)
  have zm (x) : E.mul E.zero x = E.zero := zero_mul (x : E.Carrier)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mat2Pow, ih]
    simp only [mat2Mul, tateTau, natCastF, E.one_mul, zm, az, E.zero_add]

end Nearby

open Nearby

theorem OMA.solution : type_of% @OMA.S_mo_409826.main := by
  refine ⟨?_, vanish, ?_, ?_, ?_⟩
  · intro S H ρ
    refine ⟨criterion S H ρ, ?_⟩
    intro sp
    rw [criterion]
    constructor
    · exact fun h => ⟨fun p => h _, fun t => h _⟩
    rintro ⟨hp, ht⟩ k
    obtain ⟨p, t, e⟩ := sp.gen k
    rw [e, S.ι.map_mul, ρ.map_mul, hp, ht, H.one_mul]
  · intro E q hq
    letI := fieldRing E
    have az (x) : E.add x E.zero = x := add_zero (x : E.Carrier)
    have zm (x) : E.mul E.zero x = E.zero := zero_mul (x : E.Carrier)
    have mz (x) : E.mul x E.zero = E.zero := mul_zero (x : E.Carrier)
    have mo (x) : E.mul x E.one = x := mul_one (x : E.Carrier)
    have an (x) : E.add x (E.neg x) = E.zero := add_neg_cancel (x : E.Carrier)
    have n0 : E.neg E.zero = E.zero := neg_zero (G := E.Carrier)
    have hi := E.mul_inv_cancel _ (nz E q hq)
    have hj := (E.mul_comm _ _).trans hi
    rw [tauPow]
    refine ⟨?_, ?_, ?_, ?_, fun h => E.zero_ne_one (congrArg Mat2.b h).symm⟩ <;>
      simp only [tatePhi, tatePhiInv, tateTau, mat2Pow, mat2Mul, mat2Add, mat2Neg,
        mat2One, mat2Zero, hi, hj, zm, mz, mo, E.one_mul, n0, an, E.zero_add, az]
  · rintro ⟨f, hf⟩
    have e : false = true := (hf (false, 0)).symm.trans (hf (true, 0))
    cases e
  · intro E
    letI := fieldRing E
    have az (x) : E.add x E.zero = x := add_zero (x : E.Carrier)
    have zm (x) : E.mul E.zero x = E.zero := zero_mul (x : E.Carrier)
    have mz (x) : E.mul x E.zero = E.zero := mul_zero (x : E.Carrier)
    have mo (x) : E.mul x E.one = x := mul_one (x : E.Carrier)
    have nn : E.mul (E.neg E.one) (E.neg E.one) = E.one :=
      (neg_mul_neg (1 : E.Carrier) 1).trans (one_mul _)
    refine ⟨?_, fun h => E.zero_ne_one (congrArg Mat2.a h)⟩
    simp only [wildMat3, mat2Pow, mat2One, mat2Mul, nn, E.add_left_neg,
      E.one_mul, mo, zm, mz, az, E.zero_add]
