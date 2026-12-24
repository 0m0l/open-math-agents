import OMAStatements.S_mo_127351
import Mathlib.Algebra.Ring.Divisibility.Basic

open OMA.S_mo_127351

namespace Comparison

variable {W : WittRing} {p : Nat} (D : DieudonneMod W p)

lemma az (x : D.M) : D.add x D.zero = x := by
  rw [D.add_comm, D.zero_add]

lemma diff (x y z : D.M) : D.add x (D.neg y) = z ↔ x = D.add y z := by
  constructor
  · intro h
    rw [← h, D.add_comm x, ← D.add_assoc, D.add_neg, D.zero_add]
  · intro h
    rw [h, D.add_comm y, D.add_assoc, D.add_neg, az]

lemma sz (a : W.R) : D.smul a D.zero = D.zero := by
  have h := D.smul_add a D.zero D.zero
  rw [D.zero_add] at h
  exact ((diff D _ _ _).mpr h).symm.trans (D.add_neg _)

lemma cancel (t : IsPTorsionFree D) {x y : D.M}
    (h : D.smul (W.ofNat p) x = D.smul (W.ofNat p) y) : x = y := by
  have e := t (D.add x (D.neg y)) (by
    rw [D.smul_add, h, ← D.smul_add, D.add_neg, sz])
  exact ((diff D _ _ _).mp e).trans (az D y)

lemma injF (t : IsPTorsionFree D) {x y : D.M} (h : D.F x = D.F y) : x = y :=
  cancel D t (by rw [← D.VF, ← D.VF y, h])

lemma injV (t : IsPTorsionFree D) {x y : D.M} (h : D.V x = D.V y) : x = y :=
  cancel D t (by rw [← D.FV, ← D.FV y, h])

lemma powers (f g : D.M → D.M)
    (fg : ∀ x, f (g x) = D.smul (W.ofNat p) x)
    (gf : ∀ x, g (f x) = D.smul (W.ofNat p) x) (n : Nat) (x : D.M) :
    iterEnd f n (iterEnd g n x) = D.smul (W.pow (W.ofNat p) n) x := by
  have commute (k : Nat) (z : D.M) :
      f (D.smul (W.pow (W.ofNat p) k) z) = D.smul (W.pow (W.ofNat p) k) (f z) := by
    induction k generalizing z with
    | zero => simp only [WittRing.pow, D.one_smul]
    | succ k ih =>
      rw [WittRing.pow, D.mul_smul, D.mul_smul, ih, ← gf z, fg]
  have step (k : Nat) (x : D.M) : iterEnd g (k+1) x = iterEnd g k (g x) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg g ih
  induction n generalizing x with
  | zero => exact (D.one_smul x).symm
  | succ n ih =>
    rw [step, iterEnd, ih, commute, fg, WittRing.pow, D.mul_smul]

lemma one (x : D.M) : DivByPow D 1 x ↔ ∃ z, x = D.smul (W.ofNat p) z := by
  simp only [DivByPow, WittRing.pow, W.one_mul]

lemma nextPow (n : Nat) (x : D.M) :
    D.smul (W.pow (W.ofNat p) (n+1)) x =
      D.smul (W.ofNat p) (D.smul (W.pow (W.ofNat p) n) x) := by
  rw [WittRing.pow, W.mul_comm, D.mul_smul]

variable {A B : DieudonneMod W p} (L : WLinearMap A B)

lemma mapZero : L.toFun A.zero = B.zero := by
  have h := L.map_add A.zero A.zero
  rw [A.zero_add] at h
  exact ((diff B _ _ _).mpr h).symm.trans (B.add_neg _)

lemma reflectPow (t : IsPTorsionFree B)
    (h : ∀ x, DivByPow B 1 (L.toFun x) → DivByPow A 1 x)
    (n : Nat) (x : A.M) (e : DivByPow B n (L.toFun x)) : DivByPow A n x := by
  induction n generalizing x with
  | zero => exact ⟨x, (A.one_smul x).symm⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := e
    rw [nextPow] at hz
    obtain ⟨u, rfl⟩ := (one A x).mp (h x ((one B _).mpr ⟨_, hz⟩))
    rw [L.map_smul] at hz
    obtain ⟨v, hv⟩ := ih u ⟨z, cancel B t hz⟩
    exact ⟨v, by rw [nextPow, hv]⟩

lemma liftSeries (comp : IsPAdicComplete A) (sep : IsPAdicSeparated B)
    (h : ∀ y, ∃ x, DivByPow B 1 (B.add y (B.neg (L.toFun x)))) (y : B.M) :
    ∃ x, L.toFun x = y := by
  have split (b : B.M) : ∃ a r, b = B.add (L.toFun a) (B.smul (W.ofNat p) r) := by
    obtain ⟨a, ha⟩ := h b
    obtain ⟨r, hr⟩ := (one B _).mp ha
    exact ⟨a, r, (diff B _ _ _).mp hr⟩
  let digit := fun b => (split b).choose
  let rem := fun b => (split b).choose_spec.choose
  have eqn (b : B.M) : b = B.add (L.toFun (digit b)) (B.smul (W.ofNat p) (rem b)) :=
    (split b).choose_spec.choose_spec
  let r := fun n => iterEnd rem n y
  let c := fun n => digit (r n)
  have approx (n : Nat) :
      y = B.add (L.toFun (pPartialSum A c n)) (B.smul (W.pow (W.ofNat p) n) (r n)) := by
    induction n with
    | zero => rw [pPartialSum, mapZero, B.zero_add, WittRing.pow, B.one_smul]; rfl
    | succ n ih =>
      rw [pPartialSum, L.map_add, L.map_smul, B.add_assoc, WittRing.pow,
        B.mul_smul, ← B.smul_add]
      exact ih.trans (congrArg (fun b => B.add (L.toFun (pPartialSum A c n))
        (B.smul (W.pow (W.ofNat p) n) b)) (eqn (r n)))
  obtain ⟨s, hs⟩ := comp c
  refine ⟨s, Eq.symm ?_⟩
  have e : B.add y (B.neg (L.toFun s)) = B.zero := by
    apply sep
    intro n
    obtain ⟨z, hz⟩ := hs n
    refine ⟨B.add (r n) (B.neg (L.toFun z)), (diff B _ _ _).mpr ?_⟩
    rw [(diff A _ _ _).mp hz, L.map_add, L.map_smul, B.add_assoc, ← B.smul_add,
      ← (diff B _ _ _).mp (rfl : B.add (r n) (B.neg (L.toFun z)) = _)]
    exact approx n
  exact ((diff B _ _ _).mp e).trans (az B _)

end Comparison

open Comparison

theorem OMA.solution : type_of% @OMA.S_mo_127351.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W p D t
    refine ⟨fun _ _ => injF D t, fun _ _ => injV D t,
      fun n x => ⟨powers D D.F D.V D.FV D.VF n x, powers D D.V D.F D.VF D.FV n x⟩, ?_⟩
    intro x
    rw [one, one]
    exact ⟨⟨fun ⟨y, h⟩ => ⟨y, injF D t (h.trans (D.FV y).symm)⟩,
      fun ⟨y, h⟩ => ⟨y, by rw [h, D.FV]⟩⟩,
      ⟨fun ⟨y, h⟩ => ⟨y, injV D t (h.trans (D.VF y).symm)⟩,
      fun ⟨y, h⟩ => ⟨y, by rw [h, D.VF]⟩⟩⟩
  · intro W p A B L t
    refine ⟨⟨?_, ?_⟩, ?_, liftSeries L⟩
    · intro h x
      apply injF B t
      rw [← h, A.FV, L.map_smul, B.FV]
    · intro h x
      apply injV B t
      rw [← h, A.VF, L.map_smul, B.VF]
    · intro sep h
      refine ⟨reflectPow L t h, ?_⟩
      intro x y he
      have e : A.add x (A.neg y) = A.zero := by
        apply sep
        intro n
        apply reflectPow L t h
        exact ⟨B.zero, by rw [L.map_add, he, ← L.map_add, A.add_neg, mapZero, sz]⟩
      exact ((diff A _ _ _).mp e).trans (az A _)
  · intro W p D φ
    have inj : Function.Injective W.frob := Function.LeftInverse.injective W.frob_inv_left
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [dualF, D.V_add, φ.map_add, W.frob_add]
    · intro a x
      simp only [dualF, D.V_smul, φ.map_smul, W.frob_mul, W.frob_inv_right]
    · intro x y
      apply inj
      simp only [dualV, W.frob_add, W.frob_inv_right, D.F_add, φ.map_add]
    · intro a x
      apply inj
      simp only [dualV, W.frob_mul, W.frob_inv_right, D.F_smul, φ.map_smul]
    · intro x
      simp only [W.frob_inv_right, W.frob_inv_left, D.FV, D.VF, φ.map_smul, and_self]
  · intro p _ v
    refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩
    · simp only [ordF, dvd_mul_right, dvd_sub_left (dvd_mul_right p _), and_true]
      constructor
      · rintro ⟨h, w, _, k⟩
        exact ⟨h, k⟩
      · rintro ⟨h, k⟩
        exact ⟨h, (v.1, 0), by simp, k⟩
    · simp only [ssF, dvd_mul_right, dvd_sub_left (dvd_mul_right p _), true_and]
      constructor
      · intro h
        exact ⟨(v.2, 0), h, by simp⟩
      · rintro ⟨w, h, _⟩
        exact h
