import OMAStatements.S_mo_334371
import Mathlib

-- Problem: mo-334371
-- Upstream: https://mathoverflow.net/questions/334371
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_334371
open OMA.S_mo_334371

instance (A : DGA) (n : Nat) : Zero (A.Carrier n) := ⟨A.zero n⟩
instance (A : DGA) (n : Nat) : Add (A.Carrier n) := ⟨A.add n⟩
instance (A : DGA) (n : Nat) : Neg (A.Carrier n) := ⟨A.neg n⟩

instance (A : DGA) (n : Nat) : AddCommGroup (A.Carrier n) where
  add := A.add n
  neg := A.neg n
  zero := A.zero n
  add_assoc := A.add_assoc n
  add_comm := A.add_comm n
  zero_add := A.zero_add n
  add_zero x := (A.add_comm n x _).trans (A.zero_add n x)
  neg_add_cancel := A.add_left_neg n
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {A B : DGA}

lemma central (A : DGA) (p : Nat) {n : Nat} (x : A.Carrier n) :
    A.mul n 0 x (dgaNatUnit A p) = dgaNatMul A n p x := by
  unfold dgaNatUnit
  induction p with
  | zero => exact A.mul_zero_right _ _ _
  | succ p ih => rw [dgaNatMul, A.mul_add_left, ih, A.mul_one, dgaNatMul]; rfl

lemma leftOne (A : DGA) (p : Nat) (x : A.Carrier 1) :
    A.mul 0 1 (dgaNatUnit A p) x = dgaNatMul A 1 p x := by
  unfold dgaNatUnit
  have h : A.mul 0 1 A.one x = x := A.one_mul 1 x
  induction p with
  | zero => exact A.mul_zero_left _ _ _
  | succ p ih => rw [dgaNatMul, A.mul_add_right, ih, h, dgaNatMul]

lemma leftTwo (A : DGA) (p : Nat) (x : A.Carrier 2) :
    A.mul 0 2 (dgaNatUnit A p) x = dgaNatMul A 2 p x := by
  unfold dgaNatUnit
  have h : A.mul 0 2 A.one x = x := A.one_mul 2 x
  induction p with
  | zero => exact A.mul_zero_left _ _ _
  | succ p ih => rw [dgaNatMul, A.mul_add_right, ih, h, dgaNatMul]

lemma squareCycle {p : Nat} {x : A.Carrier 1} (hx : A.diff 0 x = dgaNatUnit A p) :
    IsCycle A 2 (A.mul 1 1 x x) := by
  have h := A.diff_mul_succ 0 0 x x
  change A.diff 1 (A.mul 1 1 x x) =
    A.add 1 (A.mul 0 1 (A.diff 0 x) x) (A.neg 1 (A.mul 1 0 x (A.diff 0 x))) at h
  rw [hx, leftOne, central, A.add_comm, A.add_left_neg] at h
  exact h

lemma transfer {p : Nat} (hv : HasVanishingH1 A) {x y : A.Carrier 1}
    (hx : A.diff 0 x = dgaNatUnit A p) (hy : A.diff 0 y = dgaNatUnit A p)
    (hb : IsBoundary A 2 (A.mul 1 1 y y)) : IsBoundary A 2 (A.mul 1 1 x x) := by
  obtain ⟨t, ht⟩ := hv (dgaSub A 1 x y) (by
    change A.diff 0 (A.add 1 x (A.neg 1 y)) = _
    rw [A.diff_add, A.diff_neg, hx, hy, A.add_comm, A.add_left_neg])
  have he : A.add 1 (A.diff 1 t) y = x := by
    rw [ht, dgaSub, A.add_assoc, A.add_left_neg, A.add_comm, A.zero_add]
  have h₁ := A.diff_mul_succ 1 0 t y
  change A.diff 2 (A.mul 2 1 t y) =
    A.add 2 (A.mul 1 1 (A.diff 1 t) y) (A.mul 2 0 t (A.diff 0 y)) at h₁
  have h₂ := A.diff_mul_succ 0 1 x t
  change A.diff 2 (A.mul 1 2 x t) =
    A.add 2 (A.mul 0 2 (A.diff 0 x) t) (A.neg 2 (A.mul 1 1 x (A.diff 1 t))) at h₂
  rw [hy, central] at h₁
  rw [hx, leftTwo] at h₂
  obtain ⟨z, hz⟩ := hb
  refine ⟨A.add 3 (A.add 3 z (A.mul 2 1 t y)) (A.neg 3 (A.mul 1 2 x t)), ?_⟩
  rw [A.diff_add, A.diff_add, A.diff_neg, hz, h₁, h₂]
  conv => rhs; arg 5; rw [← he]
  rw [A.mul_add_left]
  conv => rhs; arg 4; arg 4; rw [← he]
  rw [A.mul_add_right]
  change A.mul 1 1 y y + (A.mul 1 1 (A.diff 1 t) y + dgaNatMul A 2 p t) +
    -(dgaNatMul A 2 p t + -A.mul 1 1 x (A.diff 1 t)) =
      A.mul 1 1 x (A.diff 1 t) + (A.mul 1 1 (A.diff 1 t) y + A.mul 1 1 y y)
  abel

lemma mapUnit (f : DGAHom A B) (p : Nat) :
    f.toFun 0 (dgaNatUnit A p) = dgaNatUnit B p := by
  unfold dgaNatUnit
  induction p with
  | zero => exact f.map_zero 0
  | succ p ih => rw [dgaNatMul, f.map_add, ih, f.map_one, dgaNatMul]

lemma invariant (p : Nat) (f : DGAHom A B) (hq : IsQuasiIso f) (hv : HasVanishingH1 B) :
    HasNonzeroModPSquare A p ↔ HasNonzeroModPSquare B p := by
  have mapped (x : A.Carrier 1) (hx : A.diff 0 x = dgaNatUnit A p) :
      B.diff 0 (f.toFun 1 x) = dgaNatUnit B p := by
    rw [← f.map_diff, hx, mapUnit]
  constructor
  · rintro ⟨x, hx, hn⟩
    refine ⟨_, mapped x hx, fun hb => hn (hq.2 2 _ (squareCycle hx) ?_)⟩
    rw [f.map_mul 1 1 x x]
    exact hb
  · rintro ⟨y, hy, hn⟩
    obtain ⟨x, hx⟩ := hq.2 0 (dgaNatUnit A p) trivial ⟨y, hy.trans (mapUnit f p).symm⟩
    refine ⟨x, hx, ?_⟩
    rintro ⟨z, hz⟩
    apply hn
    apply transfer hv hy (mapped x hx)
    exact ⟨f.toFun 3 z, by rw [← f.map_diff, hz, f.map_mul 1 1 x x]⟩

lemma zig (p : Nat) (A B : DGA) (h : DGAZigZagEquiv A B) :
    HasNonzeroModPSquare A p ↔ HasNonzeroModPSquare B p := by
  induction h with
  | refl => exact Iff.rfl
  | fwd f hq _ hv _ ih => exact (invariant p f hq hv).trans ih
  | bwd f hq hv _ _ ih => exact (invariant p f hq hv).symm.trans ih

variable (p : Nat) (hp : 2 ≤ p)

lemma killUnit (k : Nat) : dgaNatUnit (dgaKillP p) k = (k : Int) := by
  unfold dgaNatUnit
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dgaNatMul, ih]
    exact (Int.natCast_succ k).symm

lemma fpUnit : dgaNatUnit (dgaFp p hp) p = (dgaFp p hp).zero 0 := by
  have h (k : Nat) : (show FpElem p 0 from dgaNatUnit (dgaFp p hp) k).val.val = k % p := by
    induction k with
    | zero => exact (Nat.zero_mod p).symm
    | succ k ih =>
      change ((show FpElem p 0 from dgaNatUnit (dgaFp p hp) k).val.val + 1) % p = _
      rw [ih, Nat.mod_add_mod]
  have ext (x y : FpElem p 0) (e : x.val.val = y.val.val) : x = y := by
    cases x; cases y; congr; exact Fin.ext e
  exact ext _ _ ((h p).trans (Nat.mod_self p))

lemma oddKill (k : Nat) (a : Int) (h : IsCycle (dgaKillP p) (2*k+1) a)
    (hp' : 2 ≤ p) : a = 0 := by
  change killPDiff p (2*k) a = 0 at h
  rw [killPDiff, if_pos (by omega)] at h
  exact (mul_eq_zero.mp h).resolve_left (by omega)

lemma formalOne (x : FormalElem p 1) : (dgaFormal p hp).zero 1 = x := by
  have h := x.odd_zero rfl
  cases x
  simp only [dgaFormal, formalZero, FormalElem.mk.injEq]
  exact Fin.ext h.symm

lemma padCast (k n : Nat) :
    ((show OMA.S_mo_334371.PadicInt p from ringNatCast (padicRing p hp) k).coeff n).val =
      k % p^(n+1) := by
  induction k with
  | zero => exact (Nat.zero_mod _).symm
  | succ k ih =>
    rw [ringNatCast]
    change (((show OMA.S_mo_334371.PadicInt p from ringNatCast (padicRing p hp) k).coeff n).val +
      1 % p^(n+1)) % p^(n+1) = _
    rw [ih, Nat.mod_add_mod, Nat.add_mod_mod]

lemma padNonzero (k : Nat) :
    ringNatCast (padicRing p hp) (p^k) ≠ (padicRing p hp).zero := by
  intro h
  have e := padCast p hp (p^k) k
  rw [h, Nat.mod_eq_of_lt (show p^k < p^(k+1) from pow_lt_pow_right₀ hp (by omega))] at e
  exact (Nat.pow_pos (by omega : 0 < p) : 0 < p^k).ne e

lemma fpCast : ringNatCast (fpRing p hp) p = (fpRing p hp).zero := by
  have h (k : Nat) : (show Fin p from ringNatCast (fpRing p hp) k).val = k % p := by
    induction k with
    | zero => exact (Nat.zero_mod _).symm
    | succ k ih =>
      rw [ringNatCast]
      change ((show Fin p from ringNatCast (fpRing p hp) k).val + 1) % p = _
      rw [ih, Nat.mod_add_mod]
  exact Fin.ext ((h p).trans (Nat.mod_self p))

def projection : OMA.S_mo_334371.RingHom (padicRing p hp) (fpRing p hp) where
  toFun x := ⟨(x.coeff 0).val, by simpa using (x.coeff 0).isLt⟩
  map_zero := rfl
  map_one := by
    apply Fin.ext
    change 1 % p^(0+1) = 1
    rw [pow_one, Nat.mod_eq_of_lt hp]
  map_add := by
    intro x y
    apply Fin.ext
    change (_ + _) % p^(0+1) = (_ + _) % p
    conv => lhs; rhs; rw [pow_one]
  map_mul := by
    intro x y
    apply Fin.ext
    change (_ * _) % p^(0+1) = (_ * _) % p
    conv => lhs; rhs; rw [pow_one]

lemma primeOf (h : Nat.Prime p) : IsPrime p :=
  ⟨h.two_le, fun _ _ => h.dvd_mul.mp⟩

end OMA.Aux_mo_334371

open OMA.S_mo_334371 OMA.Aux_mo_334371

theorem OMA.solution : type_of% @OMA.S_mo_334371.main := by
  refine ⟨⟨primeOf 2 (by decide), primeOf 3 (by decide), primeOf 5 (by decide)⟩, ?_⟩
  intro p hp
  have hp2 := hp.1
  have hk : HasNonzeroModPSquare (dgaKillP p) p := by
    refine ⟨(1 : Int), ?_, ?_⟩
    · rw [killUnit]
      exact Int.mul_one _
    · rintro ⟨z, hz⟩
      change Int at z
      change (p : Int) * z = 1 * 1 at hz
      rw [mul_one] at hz
      have hd : (p : Int) ∣ 1 := ⟨z, hz.symm⟩
      have hn : p ∣ 1 := by exact_mod_cast hd
      exact absurd (Nat.le_of_dvd Nat.one_pos hn) (by omega)
  have hf : ¬ HasNonzeroModPSquare (dgaFormal p hp2) p := by
    rintro ⟨x, _, hn⟩
    apply hn
    refine ⟨(dgaFormal p hp2).zero 3, ?_⟩
    rw [← formalOne p hp2 x, DGA.mul_zero_left, DGA.diff_zero]
  refine ⟨?_, ?_, ?_, fun k a h => oddKill p k a h hp2, zig p, hk, hf,
    fun h => hf ((zig p _ _ h).mpr hk), ?_, ?_, padNonzero p hp2, ?_, ?_⟩
  · intro x _
    exact ⟨(dgaFormal p hp2).zero 2, formalOne p hp2 x⟩
  · intro x hx
    exact ⟨(0 : Int), (oddKill p 0 x hx hp2).symm⟩
  · intro k a
    constructor
    · generalize he : 2*k = n
      cases n with
      | zero => trivial
      | succ n =>
        change killPDiff p n a = 0
        rw [killPDiff, if_neg (by omega)]
    · change (∃ z : Int, killPDiff p (2*k) z = a) ↔ _
      simp only [killPDiff, if_pos (show (2*k+1)%2 = 1 by omega)]
      exact ⟨fun ⟨z,h⟩ => ⟨z,h.symm⟩, fun ⟨z,h⟩ => ⟨z,h.symm⟩⟩
  · intro f
    have e := mapUnit f p
    rw [fpUnit, f.map_zero, killUnit] at e
    change (0 : Int) = p at e
    omega
  · refine ⟨(p : Int)^(p-1), ?_, ?_⟩
    · rw [killUnit]
      change (p : Int) * (p : Int)^(p-1) = ↑(p^p)
      rw [Nat.cast_pow, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
    · have hd : (p : Int) ∣ (p : Int)^(p-1) := dvd_pow_self _ (by omega)
      obtain ⟨z,hz⟩ := dvd_mul_of_dvd_left hd ((p : Int)^(p-1))
      exact ⟨z,hz.symm⟩
  · refine ⟨projection p hp2, fun y => ⟨ringNatCast (padicRing p hp2) y.val, ?_⟩⟩
    apply Fin.ext
    exact (padCast p hp2 y.val 0).trans (by rw [pow_one, Nat.mod_eq_of_lt y.isLt])
  · intro f
    have h (k : Nat) : f.toFun (ringNatCast (fpRing p hp2) k) =
        ringNatCast (padicRing p hp2) k := by
      induction k with
      | zero => exact f.map_zero
      | succ k ih => rw [ringNatCast, f.map_add, ih, f.map_one, ringNatCast]
    apply padNonzero p hp2 1
    rw [pow_one, ← h, fpCast, f.map_zero]
