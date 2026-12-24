import OMAStatements.S_mo_75948
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
-- Proof (proverW67): `CRing` is turned into a Mathlib `CommRing`, so every part is a `ring` /
-- `linear_combination` identity after unfolding; the Hecke relation `T_l f = a_l f` is used
-- pointwise (`f (l n) + c_l (V_l f) n = a_l f n`), and the Euler factor identity peels the last
-- three terms off the Cauchy product.

namespace OMA.MO75948W67
open OMA.S_mo_75948

theorem zero_mul' (C : CRing) (a : C.R) : C.mul C.zero a = C.zero := by
  have h1 : C.mul C.zero a = C.add (C.mul C.zero a) (C.mul C.zero a) :=
    calc C.mul C.zero a = C.mul a C.zero := C.mul_comm _ _
      _ = C.mul a (C.add C.zero C.zero) := by rw [C.zero_add]
      _ = C.add (C.mul a C.zero) (C.mul a C.zero) := C.left_distrib _ _ _
      _ = C.add (C.mul C.zero a) (C.mul C.zero a) := by rw [C.mul_comm a C.zero]
  calc C.mul C.zero a = C.add C.zero (C.mul C.zero a) := (C.zero_add _).symm
    _ = C.add (C.add (C.neg (C.mul C.zero a)) (C.mul C.zero a)) (C.mul C.zero a) := by
        rw [C.add_left_neg]
    _ = C.add (C.neg (C.mul C.zero a)) (C.add (C.mul C.zero a) (C.mul C.zero a)) :=
        C.add_assoc _ _ _
    _ = C.add (C.neg (C.mul C.zero a)) (C.mul C.zero a) := by rw [← h1]
    _ = C.zero := C.add_left_neg _

instance instZ (C : CRing) : Zero C.R := ⟨C.zero⟩
instance instO (C : CRing) : One C.R := ⟨C.one⟩
instance instA (C : CRing) : Add C.R := ⟨C.add⟩
instance instN (C : CRing) : Neg C.R := ⟨C.neg⟩
instance instM (C : CRing) : Mul C.R := ⟨C.mul⟩

instance instCR (C : CRing) : CommRing C.R where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := C.add_assoc
  zero_add := C.zero_add
  add_zero a := (C.add_comm a C.zero).trans (C.zero_add a)
  add_comm := C.add_comm
  neg_add_cancel := C.add_left_neg
  mul_assoc := C.mul_assoc
  one_mul := C.one_mul
  mul_one a := (C.mul_comm a C.one).trans (C.one_mul a)
  left_distrib := C.left_distrib
  right_distrib a b c := by
    show C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c)
    rw [C.mul_comm, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
  zero_mul := zero_mul' C
  mul_zero a := (C.mul_comm a C.zero).trans (zero_mul' C a)
  mul_comm := C.mul_comm

section
variable {C : CRing}

theorem add_def (a b : C.R) : C.add a b = a + b := rfl
theorem mul_def (a b : C.R) : C.mul a b = a * b := rfl
theorem neg_def (a : C.R) : C.neg a = -a := rfl
theorem zero_def : C.zero = (0 : C.R) := rfl
theorem one_def : C.one = (1 : C.R) := rfl
theorem sub_def (a b : C.R) : crSub C a b = a - b := rfl

theorem opV_mul {l : ℕ} (hl : 0 < l) (g : QExp C) (n : ℕ) : opV C l g (l * n) = g n := by
  show (if l ∣ l * n then g (l * n / l) else C.zero) = g n
  rw [if_pos (Dvd.intro n rfl), Nat.mul_div_cancel_left n hl]

theorem opV_one {l : ℕ} (hl : 2 ≤ l) (g : QExp C) : opV C l g 1 = 0 := by
  show (if l ∣ 1 then g (1 / l) else C.zero) = 0
  rw [if_neg]
  · rfl
  · intro h
    have := Nat.le_of_dvd Nat.one_pos h
    omega

theorem hT_pt {l : ℕ} {cl al : C.R} {f : QExp C} (hT : opT C l cl f = qSmul C al f) (n : ℕ) :
    f (l * n) + cl * opV C l f n = al * f n :=
  congrFun hT n

theorem opV_smul (l : ℕ) (c : C.R) (g : QExp C) : opV C l (qSmul C c g) = qSmul C c (opV C l g) := by
  funext n
  show (if l ∣ n then c * g (n / l) else 0) = c * (if l ∣ n then g (n / l) else 0)
  split_ifs <;> ring

theorem opV_add (l : ℕ) (g h : QExp C) : opV C l (qAdd C g h) = qAdd C (opV C l g) (opV C l h) := by
  funext n
  show (if l ∣ n then g (n / l) + h (n / l) else 0) =
    (if l ∣ n then g (n / l) else 0) + (if l ∣ n then h (n / l) else 0)
  split_ifs <;> ring

theorem opT_add (p : ℕ) (cp : C.R) (g h : QExp C) :
    opT C p cp (qAdd C g h) = qAdd C (opT C p cp g) (opT C p cp h) := by
  funext n
  have := congrFun (opV_add p g h) n
  show g (p * n) + h (p * n) + cp * opV C p (qAdd C g h) n =
    (g (p * n) + cp * opV C p g n) + (h (p * n) + cp * opV C p h n)
  rw [this]
  show g (p * n) + h (p * n) + cp * (opV C p g n + opV C p h n) =
    (g (p * n) + cp * opV C p g n) + (h (p * n) + cp * opV C p h n)
  ring

theorem opT_smul (p : ℕ) (cp c : C.R) (g : QExp C) :
    opT C p cp (qSmul C c g) = qSmul C c (opT C p cp g) := by
  funext n
  have := congrFun (opV_smul p c g) n
  show c * g (p * n) + cp * opV C p (qSmul C c g) n = c * (g (p * n) + cp * opV C p g n)
  rw [this]
  show c * g (p * n) + cp * (c * opV C p g n) = c * (g (p * n) + cp * opV C p g n)
  ring

/-! ## part 1 -/

theorem UV (l : ℕ) (f : QExp C) (hl : 1 ≤ l) : opU C l (opV C l f) = f := by
  funext n
  exact opV_mul (by omega) f n

theorem TV (p l : ℕ) (cp : C.R) (f : QExp C) (hp : 1 ≤ p) (hl : 1 ≤ l)
    (hpl : Nat.gcd p l = 1) : opT C p cp (opV C l f) = opV C l (opT C p cp f) := by
  funext n
  have cop : Nat.Coprime p l := hpl
  show (if l ∣ p * n then f (p * n / l) else 0) +
      cp * (if p ∣ n then (if l ∣ n / p then f (n / p / l) else 0) else 0) =
    (if l ∣ n then (f (p * (n / l)) + cp * (if p ∣ n / l then f (n / l / p) else 0)) else 0)
  by_cases hln : l ∣ n
  · obtain ⟨m, rfl⟩ := hln
    have e1 : p * (l * m) / l = p * m := by
      rw [show p * (l * m) = l * (p * m) by ring, Nat.mul_div_cancel_left _ (by omega)]
    rw [if_pos (Dvd.intro (p * m) (by ring) : l ∣ p * (l * m)), if_pos (Dvd.intro m rfl : l ∣ l * m),
      e1, Nat.mul_div_cancel_left _ (by omega : 0 < l)]
    by_cases hpm : p ∣ m
    · obtain ⟨k, rfl⟩ := hpm
      have e2 : l * (p * k) / p = l * k := by
        rw [show l * (p * k) = p * (l * k) by ring, Nat.mul_div_cancel_left _ (by omega)]
      rw [if_pos (Dvd.intro (l * k) (by ring) : p ∣ l * (p * k)), e2,
        if_pos (Dvd.intro k rfl : l ∣ l * k), Nat.mul_div_cancel_left _ (by omega : 0 < l),
        if_pos (Dvd.intro k rfl : p ∣ p * k), Nat.mul_div_cancel_left _ (by omega : 0 < p)]
    · have : ¬ p ∣ l * m := fun h => hpm (Nat.Coprime.dvd_of_dvd_mul_left cop h)
      rw [if_neg this, if_neg hpm]
  · have h1 : ¬ l ∣ p * n := fun h => hln (Nat.Coprime.dvd_of_dvd_mul_left cop.symm h)
    rw [if_neg h1, if_neg hln]
    by_cases hpn : p ∣ n
    · obtain ⟨k, rfl⟩ := hpn
      rw [if_pos (Dvd.intro k rfl : p ∣ p * k), Nat.mul_div_cancel_left _ (by omega : 0 < p)]
      have : ¬ l ∣ k := fun h => hln (Dvd.dvd.mul_left h p)
      rw [if_neg this]
      ring
    · rw [if_neg hpn]
      ring

/-! ## part 2 -/

theorem indep (l : ℕ) (al cl : C.R) (f : QExp C) (hl : 2 ≤ l) (h1 : f 1 = C.one)
    (hT : opT C l cl f = qSmul C al f) (c1 c2 : C.R)
    (hc : oldformComb C l f c1 c2 = qZero C) : c1 = C.zero ∧ c2 = C.zero := by
  have e1 : c1 * f 1 + c2 * opV C l f 1 = 0 := congrFun hc 1
  rw [opV_one hl, h1, one_def] at e1
  have hc1 : c1 = 0 := by linear_combination e1
  have e2 : c1 * f (l * 1) + c2 * opV C l f (l * 1) = 0 := congrFun hc (l * 1)
  rw [opV_mul (by omega), h1, one_def, hc1] at e2
  exact ⟨hc1, show c2 = 0 by linear_combination e2⟩

theorem Tp_old (l : ℕ) (f : QExp C) (hl : 1 ≤ l) (p : ℕ) (ap cp : C.R) (hp : 1 ≤ p)
    (hpl : Nat.gcd p l = 1) (hTp : opT C p cp f = qSmul C ap f) (c1 c2 : C.R) :
    opT C p cp (oldformComb C l f c1 c2) = qSmul C ap (oldformComb C l f c1 c2) := by
  unfold oldformComb
  rw [opT_add, opT_smul, opT_smul, TV p l cp f hp hl hpl, hTp, opV_smul]
  funext n
  show c1 * (ap * f n) + c2 * (ap * opV C l f n) = ap * (c1 * f n + c2 * opV C l f n)
  ring

theorem U_old (l : ℕ) (al cl : C.R) (f : QExp C) (hl : 1 ≤ l)
    (hT : opT C l cl f = qSmul C al f) (c1 c2 : C.R) :
    opU C l (oldformComb C l f c1 c2) =
      oldformComb C l f (C.add (C.mul al c1) (C.mul C.one c2))
        (C.add (C.mul (C.neg cl) c1) (C.mul C.zero c2)) := by
  funext n
  have h := hT_pt hT n
  show c1 * f (l * n) + c2 * opV C l f (l * n) =
    (al * c1 + 1 * c2) * f n + (-cl * c1 + 0 * c2) * opV C l f n
  rw [opV_mul (by omega)]
  linear_combination c1 * h

theorem UU_old (l : ℕ) (al cl : C.R) (f : QExp C) (hl : 1 ≤ l)
    (hT : opT C l cl f = qSmul C al f) (c1 c2 : C.R) :
    qAdd C (qAdd C (opU C l (opU C l (oldformComb C l f c1 c2)))
      (qSmul C (C.neg al) (opU C l (oldformComb C l f c1 c2))))
      (qSmul C cl (oldformComb C l f c1 c2)) = qZero C := by
  funext n
  have h0 := hT_pt hT n
  have h1 := hT_pt hT (l * n)
  rw [opV_mul (by omega)] at h1
  show c1 * f (l * (l * n)) + c2 * opV C l f (l * (l * n)) +
      -al * (c1 * f (l * n) + c2 * opV C l f (l * n)) +
      cl * (c1 * f n + c2 * opV C l f n) = 0
  rw [opV_mul (by omega), opV_mul (by omega)]
  linear_combination c1 * h1 + c2 * h0

/-! ## part 3 -/

theorem stab (l : ℕ) (al cl alpha beta : C.R) (f : QExp C) (hl : 1 ≤ l)
    (hT : opT C l cl f = qSmul C al f) (hs : C.add alpha beta = al) (hp : C.mul alpha beta = cl) :
    opU C l (oldformComb C l f C.one (C.neg beta)) =
        qSmul C alpha (oldformComb C l f C.one (C.neg beta)) ∧
      opU C l (oldformComb C l f C.one (C.neg alpha)) =
        qSmul C beta (oldformComb C l f C.one (C.neg alpha)) := by
  have hs' : alpha + beta = al := hs
  have hp' : alpha * beta = cl := hp
  constructor
  · funext n
    have h := hT_pt hT n
    show 1 * f (l * n) + -beta * opV C l f (l * n) =
      alpha * (1 * f n + -beta * opV C l f n)
    rw [opV_mul (by omega)]
    linear_combination h - f n * hs' + opV C l f n * hp'
  · funext n
    have h := hT_pt hT n
    show 1 * f (l * n) + -alpha * opV C l f (l * n) =
      beta * (1 * f n + -alpha * opV C l f n)
    rw [opV_mul (by omega)]
    linear_combination h - f n * hs' + opV C l f n * hp'

/-! ## part 4 -/

theorem go_eq (F G : QExp C) (n : ℕ) :
    ∀ k, fpsMul.go C F G n k = ∑ i ∈ Finset.range (k + 1), F i * G (n - i)
  | 0 => by
    rw [Finset.sum_range_one, Nat.sub_zero]
    rfl
  | k + 1 => by
    rw [Finset.sum_range_succ, ← go_eq F G n k]
    rfl

theorem euler_zero (al cl : C.R) (k : ℕ) : eulerFactor C al cl (k + 3) = 0 := rfl

theorem part4 (l : ℕ) (al cl : C.R) (f : QExp C) (hl : 2 ≤ l) (h1 : f 1 = C.one)
    (hT : opT C l cl f = qSmul C al f) :
    f (l ^ 0) = C.one ∧
      f (l ^ 1) = al ∧
      (∀ m : Nat, f (l ^ (m + 2)) = crSub C (C.mul al (f (l ^ (m + 1)))) (C.mul cl (f (l ^ m)))) ∧
      fpsMul C (localLSeries C l f) (eulerFactor C al cl) = fpsOne C := by
  have hf1 : f (l ^ 1) = al := by
    have h := hT_pt hT 1
    rw [opV_one hl, h1, one_def, Nat.mul_one] at h
    rw [pow_one]
    linear_combination h
  have hrec : ∀ m : Nat, f (l ^ (m + 2)) = al * f (l ^ (m + 1)) - cl * f (l ^ m) := by
    intro m
    have h := hT_pt hT (l ^ (m + 1))
    have e : l ^ (m + 1) = l * l ^ m := by ring
    have e2 : l * l ^ (m + 1) = l ^ (m + 2) := by ring
    rw [e2] at h
    rw [e, opV_mul (by omega)] at h
    rw [e]
    linear_combination h
  refine ⟨by rw [pow_zero]; exact h1, hf1, hrec, ?_⟩
  funext n
  show fpsMul.go C (localLSeries C l f) (eulerFactor C al cl) n n = fpsOne C n
  rw [go_eq]
  match n with
  | 0 =>
    rw [Finset.sum_range_one]
    show f (l ^ 0) * C.one = (if (0:ℕ) = 0 then C.one else C.zero)
    rw [if_pos rfl, pow_zero, h1, one_def, mul_one]
  | 1 =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    show f (l ^ 0) * C.neg al + f (l ^ 1) * C.one = (if (1:ℕ) = 0 then C.one else C.zero)
    rw [if_neg (show (1:ℕ) ≠ 0 by omega), pow_zero, h1, hf1, one_def, neg_def, zero_def]
    ring
  | m + 2 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hz : ∑ i ∈ Finset.range m,
        localLSeries C l f i * eulerFactor C al cl (m + 2 - i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show m + 2 - i = (m - 1 - i) + 3 by omega, euler_zero, mul_zero]
    rw [hz, show m + 2 - m = 2 by omega, show m + 2 - (m + 1) = 1 by omega, Nat.sub_self]
    show 0 + f (l ^ m) * cl + f (l ^ (m + 1)) * C.neg al + f (l ^ (m + 2)) * C.one =
      (if m + 2 = 0 then C.one else C.zero)
    rw [if_neg (show m + 2 ≠ 0 by omega), hrec m, neg_def, one_def, zero_def]
    ring

/-! ## part 5 -/

theorem part5 (al cl : C.R) :
    let M := heckeMat C al cl
    matTr C M = al ∧
    matDet C M = cl ∧
    (∀ X : C.R, charPoly C M X = C.add (crSub C (C.mul X X) (C.mul al X)) cl) ∧
    (∀ T : C.R, recipCharPoly C M T = C.add (crSub C C.one (C.mul al T)) (C.mul cl (C.mul T T))) ∧
    (∀ Phi Psi : Mat2 C,
      matAdd C Phi Psi = matSmul C al (matOne C) →
      matMul C Phi Psi = matSmul C cl (matOne C) →
      matAdd C (matAdd C (matMul C Phi Phi) (matSmul C (C.neg al) Phi))
               (matSmul C cl (matOne C)) = matZero C) ∧
    (∀ Phi : Mat2 C,
      matTr C Phi = al → matDet C Phi = cl →
      (∀ X : C.R, charPoly C Phi X = charPoly C M X) ∧
      (∀ T : C.R, recipCharPoly C Phi T = recipCharPoly C M T) ∧
      (∀ v : C.R × C.R,
        let P := cyclicMat C Phi v
        matMul C Phi P = matMul C P M ∧
        ∀ invDet : C.R, C.mul invDet (matDet C P) = C.one →
          matMul C (matMul C (matSmul C invDet (matAdj C P)) Phi) P = M)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [matTr, heckeMat, add_def, zero_def]
    ring
  · simp only [matDet, heckeMat, crSub, add_def, mul_def, neg_def, zero_def, one_def]
    ring
  · intro X
    simp only [charPoly, matDet, matAdd, matSmul, matOne, heckeMat, crSub, add_def, mul_def,
      neg_def, zero_def, one_def]
    ring
  · intro T
    simp only [recipCharPoly, matDet, matAdd, matSmul, matOne, heckeMat, crSub, add_def, mul_def,
      neg_def, zero_def, one_def]
    ring
  · rintro ⟨a, b, c, d⟩ ⟨e, f, g, h⟩ h1 h2
    simp only [matAdd, matSmul, matOne, matMul, Mat2.mk.injEq, add_def, mul_def,
      zero_def, one_def] at h1 h2
    obtain ⟨h11, h12, h21, h22⟩ := h1
    obtain ⟨k11, k12, k21, k22⟩ := h2
    simp only [matAdd, matSmul, matOne, matMul, matZero, Mat2.mk.injEq, add_def, mul_def, neg_def,
      zero_def, one_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -k11 + a * h11 + b * h21
    · linear_combination -k12 + a * h12 + b * h22
    · linear_combination -k21 + c * h11 + d * h21
    · linear_combination -k22 + c * h12 + d * h22
  · rintro ⟨a, b, c, d⟩ htr hdet
    have htr' : a + d = al := htr
    have hdet' : a * d - b * c = cl := hdet
    refine ⟨?_, ?_, ?_⟩
    · intro X
      simp only [charPoly, matDet, matAdd, matSmul, matOne, heckeMat, crSub, add_def, mul_def,
        neg_def, zero_def, one_def]
      linear_combination (-X) * htr' + hdet'
    · intro T
      simp only [recipCharPoly, matDet, matAdd, matSmul, matOne, heckeMat, crSub, add_def,
        mul_def, neg_def, zero_def, one_def]
      linear_combination (-T) * htr' + T * T * hdet'
    · rintro ⟨v1, v2⟩
      refine ⟨?_, ?_⟩
      · simp only [cyclicMat, matVec, matMul, heckeMat, Mat2.mk.injEq, add_def, mul_def, neg_def,
          zero_def, one_def]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linear_combination (a * v1 + b * v2) * htr' - v1 * hdet'
        · ring
        · linear_combination (c * v1 + d * v2) * htr' - v2 * hdet'
        · ring
      · intro s hinv
        simp only [cyclicMat, matVec, matDet, crSub, add_def, mul_def, neg_def, one_def] at hinv
        simp only [cyclicMat, matVec, matMul, matSmul, matAdj, heckeMat, Mat2.mk.injEq, add_def,
          mul_def, neg_def, zero_def, one_def]
        refine ⟨?_, ?_, ?_, ?_⟩
        · linear_combination s * (v2 * ((a * v1 + b * v2) * htr' - v1 * hdet') +
            (-v1) * ((c * v1 + d * v2) * htr' - v2 * hdet')) + al * hinv
        · linear_combination hinv
        · linear_combination s * ((-(c * v1 + d * v2)) * ((a * v1 + b * v2) * htr' - v1 * hdet') +
            (a * v1 + b * v2) * ((c * v1 + d * v2) * htr' - v2 * hdet')) + (-cl) * hinv
        · ring

end

end OMA.MO75948W67

open OMA.S_mo_75948 OMA.MO75948W67 in
theorem OMA.solution : type_of% @OMA.S_mo_75948.main := by
  intro C
  refine ⟨fun l f hl => UV l f hl, fun p l cp f hp hl hpl => TV p l cp f hp hl hpl, ?_, ?_, ?_,
    fun al cl => part5 al cl⟩
  · intro l al cl f hl h1 hT
    exact ⟨fun c1 c2 hc => indep l al cl f hl h1 hT c1 c2 hc,
      fun p ap cp hp hpl hTp c1 c2 => Tp_old l f (by omega) p ap cp hp hpl hTp c1 c2,
      fun c1 c2 => U_old l al cl f (by omega) hT c1 c2,
      fun c1 c2 => UU_old l al cl f (by omega) hT c1 c2⟩
  · intro l al cl alpha beta f hl hT hs hp
    exact stab l al cl alpha beta f hl hT hs hp
  · intro l al cl f hl h1 hT
    exact part4 l al cl f hl h1 hT
