import OMAStatements.S_mo_354012
import Mathlib

namespace OMAHelper
open OMA.S_mo_354012

theorem p1 {F : Type} [Field F] (hF : ∀ a b : F, a * a + b * b = 0 → a = 0 ∧ b = 0)
    (d : Nat) (J : (Fin d → F) → (Fin d → F))
    (hadd : ∀ u v, J (fun i => u i + v i) = fun i => J u i + J v i)
    (hsmul : ∀ c v, J (fun i => c * v i) = fun i => c * J v i)
    (hJJ : ∀ v, J (J v) = fun i => -v i) : d % 2 = 0 := by
  let L : (Fin d → F) →ₗ[F] (Fin d → F) :=
    { toFun := J, map_add' := fun u v => hadd u v, map_smul' := fun c v => hsmul c v }
  have hL : L ∘ₗ L = (-1 : F) • LinearMap.id := by
    apply LinearMap.ext
    intro v
    show J (J v) = _
    rw [hJJ]
    funext i
    simp
  have h := congrArg LinearMap.det hL
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun] at h
  by_contra hd
  have h2 : (-1 : F) ^ d = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
  rw [h2] at h
  have := hF (LinearMap.det L) 1 (by rw [h]; ring)
  exact one_ne_zero this.2

theorem p2a : ∀ n : Nat, 1 ≤ n → (dimSL n % 2 = 0 ↔ n % 2 = 1) := by
  intro n hn
  have h1 := Nat.mul_mod n n 2
  have h2 : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold dimSL
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] at h1 <;> omega

theorem p2b : ∀ n : Nat, (dimSO n % 2 = 0 ↔ n % 4 = 0 ∨ n % 4 = 1) := by
  intro n
  unfold dimSO
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    have h := Nat.mul_mod (m+1) m 4
    have h2 : (m+1) % 4 = (m%4+1)%4 := by omega
    rw [h2] at h
    have : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases hm : m % 4 <;> simp at h <;> omega

theorem p2c : ∀ n : Nat, (dimSp n % 2 = 0 ↔ n % 2 = 0) := by
  intro n
  unfold dimSp
  have h1 := Nat.mul_mod n (2*n+1) 2
  have h2 : (2*n+1)%2 = 1 := by omega
  rw [h2] at h1
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] at h1 <;> omega

theorem p3 {V : Type} [AddCommGroup V] (br : V → V → V) (J : V → V)
    (hJa : ∀ x y, J (x + y) = J x + J y) (hJJ : ∀ x, J (J x) = -x)
    (hbn1 : ∀ x y, br (-x) y = -br x y) (hbn2 : ∀ x y, br x (-y) = -br x y) (x y : V) :
    nijenhuis (· + ·) (· - ·) br J x y = 0 ↔
      ∃ z : V, cplxBracket (· + ·) (· - ·) br (x, -(J x)) (y, -(J y)) = (z, -(J z)) := by
  let Jh : V →+ V := AddMonoidHom.mk' J hJa
  have hJn : ∀ a, J (-a) = -J a := fun a => map_neg Jh a
  simp only [nijenhuis, cplxBracket, hbn1, hbn2, neg_neg, Prod.mk.injEq, exists_eq_left']
  have key : br (J x) (J y) - br x y - J (br (J x) y + br x (J y)) = 0 ↔
      J (br x y - br (J x) (J y)) = br (J x) y + br x (J y) := by
    constructor
    · intro h
      have hA : br x y - br (J x) (J y) = -(J (br (J x) y + br x (J y))) := by
        rw [← sub_eq_zero.mp h]; abel
      rw [hA, hJn, hJJ, neg_neg]
    · intro h
      rw [← h, hJJ]; abel
  rw [key]
  constructor
  · intro h; rw [h]; abel
  · intro h
    rw [← neg_neg (J _), ← h]; abel

theorem p4 {V : Type} [AddCommGroup V] (br : V → V → V)
    (hbn1 : ∀ x y, br (-x) y = -br x y) (hbn2 : ∀ x y, br x (-y) = -br x y) (z w : V × V) :
    nijenhuis (fun a b => (a.1 + b.1, a.2 + b.2)) (fun a b => (a.1 - b.1, a.2 - b.2))
      (cplxBracket (· + ·) (· - ·) br) (cplxI Neg.neg) z w = (0, 0) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp only [nijenhuis, cplxBracket, cplxI, hbn1, hbn2, neg_neg, Prod.mk.injEq]
  constructor <;> abel

theorem fs8 {R : Type} [CommRing R] (f : Fin 8 → R) :
    finSumR 0 f = 0 + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := rfl

theorem jJ {R : Type} [CommRing R] (x : Fin 8 → R) (k : Fin 8) :
    pairComplexJ (pairComplexJ x) k = -x k := by
  fin_cases k <;> simp [pairComplexJ]

def su3T : Fin 8 → Fin 8 → Fin 8 → Int :=
![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, -2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, -2, 0]],
  ![![0, 0, 0, -2, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]],
  ![![0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![-2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![2, 2, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![-2, -2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, -2], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, -2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]]

theorem su3T_eq : ∀ i j k, su3Const i j k = su3T i j k := by decide

def su3B {R : Type} [CommRing R] (x y : Fin 8 → R) : Fin 8 → R :=
  ![2 * (x 2 * y 3 - x 3 * y 2) + 2 * (x 4 * y 5 - x 5 * y 4),
    2 * (x 4 * y 5 - x 5 * y 4) + 2 * (x 6 * y 7 - x 7 * y 6),
    -2 * (x 0 * y 3 - x 3 * y 0) + 1 * (x 1 * y 3 - x 3 * y 1) + -1 * (x 4 * y 6 - x 6 * y 4) + -1 * (x 5 * y 7 - x 7 * y 5),
    2 * (x 0 * y 2 - x 2 * y 0) + -1 * (x 1 * y 2 - x 2 * y 1) + 1 * (x 4 * y 7 - x 7 * y 4) + -1 * (x 5 * y 6 - x 6 * y 5),
    -1 * (x 0 * y 5 - x 5 * y 0) + -1 * (x 1 * y 5 - x 5 * y 1) + 1 * (x 2 * y 6 - x 6 * y 2) + -1 * (x 3 * y 7 - x 7 * y 3),
    1 * (x 0 * y 4 - x 4 * y 0) + 1 * (x 1 * y 4 - x 4 * y 1) + 1 * (x 2 * y 7 - x 7 * y 2) + 1 * (x 3 * y 6 - x 6 * y 3),
    1 * (x 0 * y 7 - x 7 * y 0) + -2 * (x 1 * y 7 - x 7 * y 1) + -1 * (x 2 * y 4 - x 4 * y 2) + -1 * (x 3 * y 5 - x 5 * y 3),
    -1 * (x 0 * y 6 - x 6 * y 0) + 2 * (x 1 * y 6 - x 6 * y 1) + -1 * (x 2 * y 5 - x 5 * y 2) + 1 * (x 3 * y 4 - x 4 * y 3)]

theorem su3B_eq {R : Type} [CommRing R] :
    (structBracket su3Const : (Fin 8 → R) → (Fin 8 → R) → Fin 8 → R) = su3B := by
  funext x y k
  simp only [structBracket, fs8, su3T_eq]
  fin_cases k <;> simp [su3T, su3B] <;> ring

theorem su3anti {R : Type} [CommRing R] (x y : Fin 8 → R) (k : Fin 8) :
    su3B x y k + su3B y x k = 0 := by
  fin_cases k <;> simp [su3B] <;> ring

set_option maxHeartbeats 1000000 in
theorem su3jac {R : Type} [CommRing R] (x y z : Fin 8 → R) (k : Fin 8) :
    su3B (su3B x y) z k + su3B (su3B y z) x k + su3B (su3B z x) y k = 0 := by
  fin_cases k <;> simp [su3B] <;> ring

set_option maxHeartbeats 1000000 in
theorem su3nij {R : Type} [CommRing R] (x y : Fin 8 → R) (k : Fin 8) :
    nijenhuis (fun u v i => u i + v i) (fun u v i => u i - v i)
        su3B pairComplexJ x y k = 0 := by
  fin_cases k <;> simp [su3B, nijenhuis, pairComplexJ] <;> ring

def sl3T : Fin 8 → Fin 8 → Fin 8 → Int :=
![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, -2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0], ![0, 0, 0, 0, 0, 3, 0, 0], ![0, 0, 0, 0, 0, 0, -3, 0], ![0, 0, 0, 0, 0, 0, 0, -3]],
  ![![0, 0, 0, -2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![-2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]],
  ![![0, 0, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, -1, 0]],
  ![![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, -3, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 0, 0, 0, 0, 0], ![-1, 0, 0, 1, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -3, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0, 0, 0], ![0, 1, -1, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 3, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, -1, -1, 0, 0, 0, 0, 0], ![-1, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]],
  ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 3], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, -1, 0, 0, 0, 0], ![0, -1, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]]

theorem sl3T_eq : ∀ i j k, sl3RConst i j k = sl3T i j k := by decide

def sl3B {R : Type} [CommRing R] (x y : Fin 8 → R) : Fin 8 → R :=
  ![-2 * (x 2 * y 3 - x 3 * y 2) + -1 * (x 4 * y 7 - x 7 * y 4) + 1 * (x 5 * y 6 - x 6 * y 5),
    1 * (x 4 * y 6 - x 6 * y 4) + 1 * (x 5 * y 7 - x 7 * y 5),
    -2 * (x 0 * y 3 - x 3 * y 0) + 1 * (x 4 * y 6 - x 6 * y 4) + -1 * (x 5 * y 7 - x 7 * y 5),
    2 * (x 0 * y 2 - x 2 * y 0) + 1 * (x 4 * y 7 - x 7 * y 4) + 1 * (x 5 * y 6 - x 6 * y 5),
    -1 * (x 0 * y 5 - x 5 * y 0) + 3 * (x 1 * y 4 - x 4 * y 1) + 1 * (x 2 * y 4 - x 4 * y 2) + 1 * (x 3 * y 5 - x 5 * y 3),
    1 * (x 0 * y 4 - x 4 * y 0) + 3 * (x 1 * y 5 - x 5 * y 1) + -1 * (x 2 * y 5 - x 5 * y 2) + 1 * (x 3 * y 4 - x 4 * y 3),
    -1 * (x 0 * y 7 - x 7 * y 0) + -3 * (x 1 * y 6 - x 6 * y 1) + -1 * (x 2 * y 6 - x 6 * y 2) + -1 * (x 3 * y 7 - x 7 * y 3),
    1 * (x 0 * y 6 - x 6 * y 0) + -3 * (x 1 * y 7 - x 7 * y 1) + 1 * (x 2 * y 7 - x 7 * y 2) + -1 * (x 3 * y 6 - x 6 * y 3)]

theorem sl3B_eq {R : Type} [CommRing R] :
    (structBracket sl3RConst : (Fin 8 → R) → (Fin 8 → R) → Fin 8 → R) = sl3B := by
  funext x y k
  simp only [structBracket, fs8, sl3T_eq]
  fin_cases k <;> simp [sl3T, sl3B] <;> ring

theorem sl3anti {R : Type} [CommRing R] (x y : Fin 8 → R) (k : Fin 8) :
    sl3B x y k + sl3B y x k = 0 := by
  fin_cases k <;> simp [sl3B] <;> ring

set_option maxHeartbeats 1000000 in
theorem sl3jac {R : Type} [CommRing R] (x y z : Fin 8 → R) (k : Fin 8) :
    sl3B (sl3B x y) z k + sl3B (sl3B y z) x k + sl3B (sl3B z x) y k = 0 := by
  fin_cases k <;> simp [sl3B] <;> ring

set_option maxHeartbeats 1000000 in
theorem sl3nij {R : Type} [CommRing R] (x y : Fin 8 → R) (k : Fin 8) :
    nijenhuis (fun u v i => u i + v i) (fun u v i => u i - v i)
        sl3B pairComplexJ x y k = 0 := by
  fin_cases k <;> simp [sl3B, nijenhuis, pairComplexJ] <;> ring

end OMAHelper

open OMA.S_mo_354012 in
theorem OMA.solution : type_of% @OMA.S_mo_354012.main := by
  refine ⟨fun hF => OMAHelper.p1 hF, OMAHelper.p2a, OMAHelper.p2b, OMAHelper.p2c, ?_, ?_, ?_, ?_⟩
  · intro V zero add sub neg br J h1 h2 h3 h4 h5 h6 h7 h8 hJ1 hJ2 hJ3 hb1 hb2 hb3 hb4
    let i0 : Zero V := ⟨zero⟩
    let i1 : Add V := ⟨add⟩
    let i2 : Neg V := ⟨neg⟩
    let i3 : Sub V := ⟨sub⟩
    let inst : AddCommGroup V :=
      { add_assoc := h4, zero_add := h2,
        add_zero := h1, add_comm := h3, neg_add_cancel := fun a => (h3 _ _).trans (h5 a),
        sub_eq_add_neg := h6, nsmul := nsmulRec, zsmul := zsmulRec }
    exact OMAHelper.p3 (V := V) br J hJ1 hJ3 hb3 hb4
  · intro V zero add sub neg br h1 h2 h3 h4 h5 h6 h7 h8 hb1 hb2 hb3 hb4
    let i0 : Zero V := ⟨zero⟩
    let i1 : Add V := ⟨add⟩
    let i2 : Neg V := ⟨neg⟩
    let i3 : Sub V := ⟨sub⟩
    let inst : AddCommGroup V :=
      { add_assoc := h4, zero_add := h2,
        add_zero := h1, add_comm := h3, neg_add_cancel := fun a => (h3 _ _).trans (h5 a),
        sub_eq_add_neg := h6, nsmul := nsmulRec, zsmul := zsmulRec }
    exact OMAHelper.p4 (V := V) br hb3 hb4
  · intro R _ x y z
    rw [OMAHelper.su3B_eq]
    exact ⟨OMAHelper.su3anti x y, OMAHelper.su3jac x y z, OMAHelper.jJ x,
      OMAHelper.su3nij x y⟩
  · intro R _ x y z
    rw [OMAHelper.sl3B_eq]
    exact ⟨OMAHelper.sl3anti x y, OMAHelper.sl3jac x y z, OMAHelper.jJ x,
      OMAHelper.sl3nij x y⟩
