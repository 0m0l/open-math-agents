import OMAReductions.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LucasPrimality

/-!
# An elliptic-curve certificate for a large prime factor

All operations are checked in the candidate modulus and specialize to its
prime factors. The point count uses at most two y-coordinates for each x.
-/

namespace MO239499


open WeierstrassCurve

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private abbrev RawPoint (N : ℕ) := Option (ZMod N × ZMod N)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def shortCurve {N : ℕ} (a b : ZMod N) : WeierstrassCurve.Affine (ZMod N) :=
  ⟨0, 0, 0, a, b⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def coordinates {p : ℕ} {W : WeierstrassCurve.Affine (ZMod p)} :
    W.Point → RawPoint p
  | .zero => none
  | .some x y _ => some (x, y)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def reducePoint {N p : ℕ} (f : ZMod N →+* ZMod p) (P : RawPoint N) : RawPoint p :=
  P.map fun v => (f v.1, f v.2)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def affineResult {N : ℕ} (x u y t : ZMod N) : RawPoint N :=
  let z := t ^ 2 - x - u
  some (z, -(t * (z - x) + y))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedStep {N : ℕ} (x u y num den : ZMod N) : Option (RawPoint N) :=
  if den.val.Coprime N then some (affineResult x u y (num * den⁻¹)) else none

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedAdd {N : ℕ} (a : ZMod N) :
    RawPoint N → RawPoint N → Option (RawPoint N)
  | none, Q => some Q
  | P, none => some P
  | some (x, y), some (u, v) =>
    if x = u then
      if y = -v then some none
      else if y = v then checkedStep x u y (3 * x ^ 2 + a) (2 * y)
      else none
    else checkedStep x u y (y - v) (x - u)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem inverse_reduces {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {z : ZMod N} (hc : z.val.Coprime N) :
    f z ≠ 0 ∧ f z⁻¹ = (f z)⁻¹ := by
  have hmul : z * z⁻¹ = 1 := by
    rw [← ZMod.natCast_zmod_val z]
    exact ZMod.coe_mul_inv_eq_one z.val hc
  have hm : f z * f z⁻¹ = 1 := by
    simpa only [map_mul, map_one] using congrArg f hmul
  have hn : f z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm
    exact zero_ne_one hm
  exact ⟨hn, mul_left_cancel₀ hn (hm.trans (mul_inv_cancel₀ hn).symm)⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem affineResult_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b x u y v num den : ZMod N}
    (hP : (shortCurve (f a) (f b)).Nonsingular (f x) (f y))
    (hQ : (shortCurve (f a) (f b)).Nonsingular (f u) (f v))
    (hc : den.val.Coprime N)
    (hxy : ¬ (f x = f u ∧ f y = (shortCurve (f a) (f b)).negY (f u) (f v)))
    (hs : (shortCurve (f a) (f b)).slope (f x) (f u) (f y) (f v) =
      f num / f den) :
    coordinates (Affine.Point.some _ _ hP + Affine.Point.some _ _ hQ) =
      reducePoint f (affineResult x u y (num * den⁻¹)) := by
  rw [Affine.Point.add_some hxy]
  simp only [coordinates, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
  rw [hs]
  simp [reducePoint, affineResult, shortCurve, div_eq_mul_inv, (inverse_reduces f hc).2]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedAdd_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b : ZMod N}
    {U V R : RawPoint N} (P Q : (shortCurve (f a) (f b)).Point)
    (hP : coordinates P = reducePoint f U) (hQ : coordinates Q = reducePoint f V)
    (hc : checkedAdd a U V = some R) :
    coordinates (P + Q) = reducePoint f R := by
  rcases U with _ | ⟨x, y⟩
  · have : P = 0 := by cases P <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
    subst P
    simp only [checkedAdd, Option.some.injEq] at hc
    simpa [hc] using hQ
  rcases V with _ | ⟨u, v⟩
  · have : Q = 0 := by cases Q <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
    subst Q
    simp only [checkedAdd, Option.some.injEq] at hc
    simpa [hc] using hP
  cases P with
  | zero => simp [coordinates, reducePoint] at hP
  | some x' y' hx' =>
    cases Q with
    | zero => simp [coordinates, reducePoint] at hQ
    | some u' v' hu' =>
      simp only [coordinates, reducePoint, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hP hQ
      rcases hP with ⟨rfl, rfl⟩
      rcases hQ with ⟨rfl, rfl⟩
      by_cases hx : x = u
      · subst u
        by_cases hy : y = -v
        · subst y
          simp [checkedAdd] at hc
          subst R
          rw [Affine.Point.add_of_Y_eq rfl (by simp [Affine.negY, shortCurve])]
          rfl
        · by_cases hev : y = v
          · subst v
            by_cases hden : (2 * y).val.Coprime N
            · simp only [checkedAdd, if_true, if_neg hy, checkedStep, if_pos hden,
                Option.some.injEq] at hc
              subst R
              have hd := (inverse_reduces f hden).1
              have hyy : f y ≠ (shortCurve (f a) (f b)).negY (f x) (f y) := by
                intro he
                apply hd
                simp [shortCurve, Affine.negY] at he
                rw [map_mul, map_ofNat]
                linear_combination he
              apply affineResult_correct f hx' hu' hden (fun hh => hyy hh.2)
              rw [Affine.slope_of_Y_ne rfl hyy]
              simp [shortCurve, Affine.negY, sub_eq_add_neg, two_mul, map_ofNat]
            · simp [checkedAdd, hy, checkedStep, hden] at hc
          · simp [checkedAdd, hy, hev] at hc
      · by_cases hden : (x - u).val.Coprime N
        · simp only [checkedAdd, if_neg hx, checkedStep, if_pos hden, Option.some.injEq] at hc
          subst R
          have hd := (inverse_reduces f hden).1
          have hxx : f x ≠ f u := by
            intro he
            apply hd
            rw [map_sub, he, sub_self]
          exact affineResult_correct f hx' hu' hden (fun hh => hxx hh.1)
            (by rw [Affine.slope_of_X_ne hxx, map_sub, map_sub])
        · simp [checkedAdd, hx, checkedStep, hden] at hc

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedMul {N : ℕ} (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    Option (RawPoint N) :=
  Nat.binaryRec (some none) (fun bit _ R => do
    let Q ← R
    let T ← checkedAdd a Q Q
    if bit then checkedAdd a T P else some T) n

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedMul_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b : ZMod N} {P : RawPoint N}
    (P' : (shortCurve (f a) (f b)).Point)
    (hP : coordinates P' = reducePoint f P) (n : ℕ) :
    ∀ {R}, checkedMul a P n = some R → coordinates (n • P') = reducePoint f R := by
  induction n using Nat.binaryRec with
  | zero =>
    intro R h
    simp only [checkedMul, Nat.binaryRec_zero, Option.some.injEq] at h
    subst R
    rw [zero_nsmul]
    rfl
  | bit bit n ih =>
    intro R h
    rw [checkedMul, Nat.binaryRec_eq bit n (Or.inl rfl)] at h
    change (do
      let Q ← checkedMul a P n
      let T ← checkedAdd a Q Q
      if bit then checkedAdd a T P else some T) = some R at h
    cases hQ : checkedMul a P n with
    | none => simp [hQ] at h
    | some Q =>
      have hQ' := ih hQ
      cases hT : checkedAdd a Q Q with
      | none => simp [hQ, hT] at h
      | some T =>
        have hT' := checkedAdd_correct f (n • P') (n • P') hQ' hQ' hT
        cases bit
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          subst R
          simpa only [Nat.bit_false, two_mul, add_nsmul] using hT'
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          have hR := checkedAdd_correct f (n • P' + n • P') P' hT' hP h
          simpa only [Nat.bit_true, two_mul, add_nsmul, one_nsmul] using hR

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def pointTag {p : ℕ} (a b : ZMod p) :
    (shortCurve a b).Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem pointTag_injective {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Function.Injective (pointTag a b) := by
  intro P Q h
  rcases P with _ | ⟨x, y, hy⟩ <;> rcases Q with _ | ⟨u, v, hv⟩
  · rfl
  · simp [pointTag] at h
  · simp [pointTag] at h
  simp only [pointTag, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, hb⟩ := h
  rcases Affine.Y_eq_of_X_eq hy.1 hv.1 rfl with e | e
  · subst v
    rfl
  · have hn : y = -v := by simpa [shortCurve, Affine.negY] using e
    rw [hn, neg_neg] at hb
    have hi : (-v).val ≤ v.val ↔ v.val ≤ (-v).val := by
      simpa only [decide_eq_decide] using hb
    have hvv : -v = v := ZMod.val_injective p (by omega)
    simp only [Affine.Point.some.injEq]
    exact ⟨trivial, hn.trans hvv⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A prime-order point modulo every prime divisor gives a certificate for N
when the order exceeds the elementary point-count bound at sqrt N. -/
theorem prime_of_curve_certificate {N q : ℕ}
    (hN : 1 < N) (hq : q.Prime) (hsize : N < (q / 2) ^ 2)
    (a b x y : ZMod N) (heq : y ^ 2 = x ^ 3 + a * x + b)
    (hy : (2 * y).val.Coprime N) (hcheck : checkedMul a (some (x, y)) q = some none) :
    N.Prime := by
  by_contra hnot
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := ZMod.castHom (Nat.minFac_dvd N) (ZMod p)
  have on : (shortCurve (f a) (f b)).Nonsingular (f x) (f y) := by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    constructor
    · simpa [shortCurve] using congrArg f heq
    · apply Or.inr
      simpa [shortCurve, map_ofNat] using (inverse_reduces f hy).1
  let P := Affine.Point.some _ _ on
  have hzero : q • P = 0 := by
    have hcoords := checkedMul_correct f P (P := some (x, y)) rfl q hcheck
    generalize HE : q • P = Q at hcoords ⊢
    cases Q <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
  have horder : addOrderOf P = q := by
    rcases (Nat.dvd_prime hq).mp (addOrderOf_dvd_of_nsmul_eq_zero hzero) with he | he
    · exact (Affine.Point.some_ne_zero on (AddMonoid.addOrderOf_eq_one_iff.mp he)).elim
    · exact he
  let : Fintype (shortCurve (f a) (f b)).Point :=
    Fintype.ofInjective (pointTag (f a) (f b)) (pointTag_injective _ _)
  have hcard : Fintype.card (shortCurve (f a) (f b)).Point ≤ 2 * p + 1 := by
    simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, mul_comm, add_comm] using
      Fintype.card_le_of_injective (pointTag (f a) (f b)) (pointTag_injective _ _)
  have hdvd : q ∣ Fintype.card (shortCurve (f a) (f b)).Point := by
    rw [← horder]
    exact addOrderOf_dvd_card
  have hc : q ≤ 2 * p + 1 := (Nat.le_of_dvd Fintype.card_pos hdvd).trans hcard
  have hpbound : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have hhalf : q / 2 ≤ p := by omega
  exact (not_le_of_gt hsize) ((Nat.pow_le_pow_left hhalf 2).trans hpbound)

/- The certificate can supply inverses for the finite arithmetic check.
The soundness proof identifies each checked inverse with the canonical one. -/
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedStepWithInverse {N : ℕ} (x u y num den inv : ZMod N) :
    Option (RawPoint N) :=
  if den * inv = 1 then some (affineResult x u y (num * inv)) else none

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedStepWithInverse_sound {N : ℕ} [NeZero N]
    {x u y num den inv : ZMod N} {R : RawPoint N}
    (h : checkedStepWithInverse x u y num den inv = some R) :
    checkedStep x u y num den = some R := by
  by_cases hv : den * inv = 1
  · have hu : IsUnit den := ⟨⟨den, inv, hv, by simpa only [mul_comm] using hv⟩, rfl⟩
    have hc : den.val.Coprime N := (ZMod.isUnit_iff_coprime den.val N).1
      (by simpa only [ZMod.natCast_zmod_val] using hu)
    have hi : den⁻¹ = inv := ZMod.inv_eq_of_mul_eq_one N den inv hv
    unfold checkedStep
    rw [if_pos hc, hi]
    simpa only [checkedStepWithInverse, hv, if_true] using h
  · simp [checkedStepWithInverse, hv] at h

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedAddWithInverse {N : ℕ} (a inv : ZMod N) :
    RawPoint N → RawPoint N → Option (RawPoint N)
  | none, Q => some Q
  | P, none => some P
  | some (x, y), some (u, v) =>
    if x = u then
      if y = -v then some none
      else if y = v then checkedStepWithInverse x u y (3 * x ^ 2 + a) (2 * y) inv
      else none
    else checkedStepWithInverse x u y (y - v) (x - u) inv

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedAddWithInverse_sound {N : ℕ} [NeZero N]
    {a inv : ZMod N} {P Q R : RawPoint N}
    (h : checkedAddWithInverse a inv P Q = some R) :
    checkedAdd a P Q = some R := by
  rcases P with _ | ⟨x, y⟩
  · exact h
  rcases Q with _ | ⟨u, v⟩
  · exact h
  by_cases hx : x = u
  · by_cases hy : y = -v
    · simpa only [checkedAddWithInverse, checkedAdd, hx, hy, if_true] using h
    · by_cases hv : y = v
      · have hy' : v ≠ -v := by simpa only [hv] using hy
        have hstep : checkedStepWithInverse x u y (3 * x ^ 2 + a) (2 * y) inv = some R := by
          simpa only [checkedAddWithInverse, hx, hy, hy', hv, if_true, if_false] using h
        simpa only [checkedAdd, hx, hy, hy', hv, if_true, if_false] using
          checkedStepWithInverse_sound hstep
      · simp [checkedAddWithInverse, hx, hy, hv] at h
  · have hstep : checkedStepWithInverse x u y (y - v) (x - u) inv = some R := by
      simpa only [checkedAddWithInverse, hx, if_false] using h
    simpa only [checkedAdd, hx, if_false] using checkedStepWithInverse_sound hstep

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedMulWithInverses {N : ℕ} (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    List (ℕ × ℕ) → Option (RawPoint N) :=
  Nat.binaryRec (fun _ => some none)
    (fun bit n R inverses =>
      if n = 0 ∧ bit = false then some none
      else match inverses with
        | [] => none
        | w :: ws => do
          let Q ← R ws
          let T ← checkedAddWithInverse a (w.1 : ZMod N) Q Q
          if bit then checkedAddWithInverse a (w.2 : ZMod N) T P else some T) n

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedMulWithInverses_sound {N : ℕ} [NeZero N]
    (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    ∀ (ws : List (ℕ × ℕ)) {R : RawPoint N},
      checkedMulWithInverses a P n ws = some R → checkedMul a P n = some R := by
  induction n using Nat.binaryRec with
  | zero =>
    intro ws R h
    simpa only [checkedMulWithInverses, checkedMul, Nat.binaryRec_zero] using h
  | bit bit n ih =>
    intro ws R h
    by_cases hzero : n = 0 ∧ bit = false
    · obtain ⟨rfl, rfl⟩ := hzero
      change checkedMulWithInverses a P 0 ws = some R at h
      change checkedMul a P 0 = some R
      simpa only [checkedMulWithInverses, checkedMul, Nat.binaryRec_zero] using h
    rw [checkedMulWithInverses, Nat.binaryRec_eq bit n (Or.inl rfl)] at h
    simp only [hzero, if_false] at h
    rw [checkedMul, Nat.binaryRec_eq bit n (Or.inl rfl)]
    change (do
      let Q ← checkedMul a P n
      let T ← checkedAdd a Q Q
      if bit then checkedAdd a T P else some T) = some R
    cases ws with
    | nil => simp at h
    | cons w ws =>
      change (do
        let Q ← checkedMulWithInverses a P n ws
        let T ← checkedAddWithInverse a (w.1 : ZMod N) Q Q
        if bit then checkedAddWithInverse a (w.2 : ZMod N) T P else some T) = some R at h
      cases hQ : checkedMulWithInverses a P n ws with
      | none => simp [hQ, Bind.bind, Option.bind] at h
      | some Q =>
        have hQ' := ih ws hQ
        cases hT : checkedAddWithInverse a (w.1 : ZMod N) Q Q with
        | none => simp [hQ, hT, Bind.bind, Option.bind] at h
        | some T =>
          have hT' := checkedAddWithInverse_sound hT
          cases bit
          · simp [hQ, hT, Bind.bind, Option.bind] at h
            subst R
            simp [hQ', hT', Bind.bind, Option.bind]
          · simp [hQ, hT, Bind.bind, Option.bind] at h
            simpa [hQ', hT', Bind.bind, Option.bind] using checkedAddWithInverse_sound h

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A curve certificate whose scalar multiplication supplies the inverses used
in its affine additions. Lean checks every inverse by multiplication. -/
theorem prime_of_curve_certificate_with_inverses {N q : ℕ}
    (hN : 1 < N) (hq : q.Prime) (hsize : N < (q / 2) ^ 2)
    (a b x y : ZMod N) (inverses : List (ℕ × ℕ))
    (heq : y ^ 2 = x ^ 3 + a * x + b) (hy : (2 * y).val.Coprime N)
    (hcheck : checkedMulWithInverses a (some (x, y)) q inverses = some none) :
    N.Prime := by
  let : NeZero N := ⟨by omega⟩
  exact prime_of_curve_certificate hN hq hsize a b x y heq hy
    (checkedMulWithInverses_sound a (some (x, y)) q inverses hcheck)


/- Compute an inverse candidate by tracking the alternating signs of Euclid coefficients.
The inverse-witness checker then validates the candidate. -/
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def inverseCandidateLoop (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ
  | 0, _, _, _, _, _ => 0
  | fuel + 1, r, s, u, v, neg =>
    if s = 0 then (if neg then N - u % N else u % N)
    else inverseCandidateLoop N fuel s (r % s) v (u + (r / s) * v) (!neg)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedAddCompact {N : ℕ} (a : ZMod N) (P Q : RawPoint N) :
    Option (RawPoint N) :=
  let den := match P, Q with
    | some (x, y), some (u, _) => if x = u then 2 * y else x - u
    | _, _ => 1
  let w := inverseCandidateLoop N (2 * N.log2 + 2) N den.val 0 1 true
  checkedAddWithInverse a (w : ZMod N) P Q

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedAddCompact_sound {N : ℕ} [NeZero N]
    {a : ZMod N} {P Q R : RawPoint N} (h : checkedAddCompact a P Q = some R) :
    checkedAdd a P Q = some R := by
  unfold checkedAddCompact at h
  exact checkedAddWithInverse_sound h

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedMulCompact {N : ℕ} (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    Option (RawPoint N) :=
  Nat.binaryRec (some none) (fun bit _ R => do
    let Q ← R
    let T ← checkedAddCompact a Q Q
    if bit then checkedAddCompact a T P else some T) n

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedMulCompact_sound {N : ℕ} [NeZero N]
    (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    ∀ {R}, checkedMulCompact a P n = some R → checkedMul a P n = some R := by
  induction n using Nat.binaryRec with
  | zero =>
    intro R h
    simpa only [checkedMulCompact, checkedMul, Nat.binaryRec_zero] using h
  | bit bit n ih =>
    intro R h
    rw [checkedMulCompact, Nat.binaryRec_eq bit n (Or.inl rfl)] at h
    rw [checkedMul, Nat.binaryRec_eq bit n (Or.inl rfl)]
    change (do
      let Q ← checkedMul a P n
      let T ← checkedAdd a Q Q
      if bit then checkedAdd a T P else some T) = some R
    change (do
      let Q ← checkedMulCompact a P n
      let T ← checkedAddCompact a Q Q
      if bit then checkedAddCompact a T P else some T) = some R at h
    cases hQ : checkedMulCompact a P n with
    | none => simp [hQ, Bind.bind, Option.bind] at h
    | some Q =>
      have hQ' := ih hQ
      cases hT : checkedAddCompact a Q Q with
      | none => simp [hQ, hT, Bind.bind, Option.bind] at h
      | some T =>
        have hT' := checkedAddCompact_sound hT
        cases bit
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          subst R
          simp [hQ', hT', Bind.bind, Option.bind]
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          simpa [hQ', hT', Bind.bind, Option.bind] using checkedAddCompact_sound h

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- Check curve multiplication with computed inverse candidates. -/
theorem prime_of_curve_certificate_compact {N q : ℕ}
    (hN : 1 < N) (hq : q.Prime) (hsize : N < (q / 2) ^ 2)
    (a b x y : ZMod N) (heq : y ^ 2 = x ^ 3 + a * x + b)
    (hy : (2 * y).val.Coprime N) (hcheck : checkedMulCompact a (some (x, y)) q = some none) :
    N.Prime := by
  let : NeZero N := ⟨by omega⟩
  exact prime_of_curve_certificate hN hq hsize a b x y heq hy
    (checkedMulCompact_sound a (some (x, y)) q hcheck)

end MO239499

/-!
# The least common exponent in the MO 239499 divisor search

For a pair of moduli, the simultaneous minus-one powers of 2 are precisely
the odd multiples of half the order of (2, 2) in the product ring.
-/

namespace MO239499

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem powerOfInvolution {M : Type*} [Monoid M] {x s : M} {k : ℕ}
    (hpow : x ^ k = s) (hsq : s ^ 2 = 1) (hne : s ≠ 1) :
    0 < orderOf x / 2 ∧
      ∀ e : ℕ, x ^ e = s ↔ ∃ a : ℕ, e = (orderOf x / 2) * (2 * a + 1) := by
  let m := orderOf x
  have hDouble (e : ℕ) (h : x ^ e = s) : m ∣ 2 * e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm 2 e, pow_mul, h, hsq]
  have hNot (e : ℕ) (h : x ^ e = s) : ¬ m ∣ e := by
    intro hd
    exact hne (h.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd))
  have hk : 0 < k := by
    by_contra h
    have h0 : k = 0 := by omega
    exact hne (by simpa [h0] using hpow.symm)
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos (hDouble k hpow) (by omega)
  have heven : 2 ∣ m := by
    by_contra h
    have hc : Nat.Coprime m 2 := (Nat.prime_two.coprime_iff_not_dvd.2 h).symm
    exact hNot k hpow (hc.dvd_of_dvd_mul_left (hDouble k hpow))
  obtain ⟨d, hm⟩ := heven
  have hhalf : orderOf x / 2 = d := by
    change m / 2 = d
    omega
  have hOddMultiple (e : ℕ) (h : x ^ e = s) : ∃ a : ℕ, e = d * (2 * a + 1) := by
    obtain ⟨t, ht⟩ := hDouble e h
    have he : e = d * t := by
      rw [hm, Nat.mul_assoc] at ht
      omega
    have htodd : t % 2 = 1 := by
      by_contra hNotOdd
      obtain ⟨a, ha⟩ : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
      apply hNot e h
      exact ⟨a, by rw [he, ha, hm]; ac_rfl⟩
    exact ⟨t / 2, by rw [he, show 2 * (t / 2) + 1 = t by omega]⟩
  have hdSq : (x ^ d) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm d 2, ← hm]
    exact pow_orderOf_eq_one x
  have hPowOdd (a : ℕ) : x ^ (d * (2 * a + 1)) = x ^ d := by
    rw [pow_mul, pow_succ, pow_mul, hdSq, one_pow, one_mul]
  obtain ⟨a, ha⟩ := hOddMultiple k hpow
  have hdPow : x ^ d = s := by
    rw [ha, hPowOdd] at hpow
    exact hpow
  rw [hhalf]
  refine ⟨by omega, ?_⟩
  intro e
  refine ⟨hOddMultiple e, ?_⟩
  rintro ⟨t, rfl⟩
  exact (hPowOdd t).trans hdPow

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- Half the multiplicative order of 2 in the product of the two modular rings. -/
noncomputable def leastCommonExponent (p q : ℕ) : ℕ :=
  orderOf ((2 : ZMod p), (2 : ZMod q)) / 2

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem leastCommonExponent_eq_lcm (p q : ℕ) :
    leastCommonExponent p q = Nat.lcm (orderOf (2 : ZMod p)) (orderOf (2 : ZMod q)) / 2 := by
  unfold leastCommonExponent
  congr 1
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    exact Prod.ext
      (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _))
      (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _))
  · have h := pow_orderOf_eq_one ((2 : ZMod p), (2 : ZMod q))
    exact Nat.lcm_dvd (orderOf_dvd_of_pow_eq_one (congrArg Prod.fst h))
      (orderOf_dvd_of_pow_eq_one (congrArg Prod.snd h))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem twoPow_eq_negOne_iff (p e : ℕ) :
    (2 : ZMod p) ^ e = -1 ↔ p ∣ 2 ^ e + 1 := by
  rw [← ZMod.natCast_eq_zero_iff (2 ^ e + 1) p]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_eq_zero_iff_eq_neg]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem pairPow_eq_negOne_iff (p q e : ℕ) :
    ((2 : ZMod p), (2 : ZMod q)) ^ e = (-1, -1) ↔ p ∣ 2 ^ e + 1 ∧ q ∣ 2 ^ e + 1 := by
  constructor
  · intro h
    exact ⟨(twoPow_eq_negOne_iff p e).mp (congrArg Prod.fst h),
      (twoPow_eq_negOne_iff q e).mp (congrArg Prod.snd h)⟩
  · rintro ⟨hp, hq⟩
    exact Prod.ext ((twoPow_eq_negOne_iff p e).mpr hp) ((twoPow_eq_negOne_iff q e).mpr hq)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- Given one simultaneous minus-one exponent, every such exponent is an odd multiple
of the least one. -/
theorem leastCommonExponent_spec {p q k : ℕ} (hp : 2 < p)
    (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1) :
    0 < leastCommonExponent p q ∧
      ∀ e : ℕ, (p ∣ 2 ^ e + 1 ∧ q ∣ 2 ^ e + 1) ↔
        ∃ a : ℕ, e = leastCommonExponent p q * (2 * a + 1) := by
  have hne : ((-1 : ZMod p), (-1 : ZMod q)) ≠ 1 := by
    intro h
    have hn : (-1 : ZMod p) = 1 := congrArg Prod.fst h
    have htwo : (2 : ZMod p) = 0 := calc
      _ = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := congrArg (fun x : ZMod p => x + 1) hn.symm
      _ = 0 := neg_add_cancel 1
    exact (not_le_of_gt hp)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo))
  have hsq : ((-1 : ZMod p), (-1 : ZMod q)) ^ 2 = 1 :=
    Prod.ext (neg_one_sq) (neg_one_sq)
  obtain ⟨hpos, hs⟩ := powerOfInvolution
    ((pairPow_eq_negOne_iff p q k).mpr ⟨hpk, hqk⟩) hsq hne
  exact ⟨hpos, fun e => (pairPow_eq_negOne_iff p q e).symm.trans (hs e)⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- The least simultaneous exponent divides the starting exponent and works
for both divisors. -/
theorem leastCommonExponent_reduction {p q k : ℕ} (hp : 2 < p)
    (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1) :
    let d := leastCommonExponent p q
    0 < d ∧ d ∣ k ∧ p ∣ 2 ^ d + 1 ∧ q ∣ 2 ^ d + 1 := by
  obtain ⟨hpos, h⟩ := leastCommonExponent_spec hp hpk hqk
  have hd := (h (leastCommonExponent p q)).mpr ⟨0, by simp⟩
  obtain ⟨a, ha⟩ := (h k).mp ⟨hpk, hqk⟩
  exact ⟨hpos, ⟨2 * a + 1, ha⟩, hd⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- The resulting exponent is the minimum of the simultaneous exponents. -/
theorem leastCommonExponent_isLeast {p q k : ℕ} (hp : 2 < p)
    (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1) :
    IsLeast {e : ℕ | p ∣ 2 ^ e + 1 ∧ q ∣ 2 ^ e + 1} (leastCommonExponent p q) := by
  obtain ⟨_, h⟩ := leastCommonExponent_spec hp hpk hqk
  refine ⟨(h (leastCommonExponent p q)).mpr ⟨0, by simp⟩, ?_⟩
  intro e he
  obtain ⟨a, ha⟩ := (h e).mp he
  calc
    leastCommonExponent p q = leastCommonExponent p q * 1 := (Nat.mul_one _).symm
    _ ≤ leastCommonExponent p q * (2 * a + 1) := Nat.mul_le_mul_left _ (by omega)
    _ = e := ha.symm

end MO239499

/-!
# Prime divisors of the least common exponent in MO 239499

The condition that 2d divides n² + 3 gives restrictions on d independently of
the size of the exponent.
-/

namespace MO239499

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem squareAddThree_eq_zero {m n : ℕ} (h : m ∣ n ^ 2 + 3) :
    (n : ZMod m) ^ 2 + 3 = 0 := by
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using
    (ZMod.natCast_eq_zero_iff (n ^ 2 + 3) m).mpr h

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime_mod_three_of_dvd_square_add_three {ℓ n : ℕ}
    (hℓ : ℓ.Prime) (hlt : 3 < ℓ) (hdvd : ℓ ∣ n ^ 2 + 3) : ℓ % 3 = 1 := by
  let : Fact ℓ.Prime := ⟨hℓ⟩
  have cast_ne_zero (a : ℕ) (ha : 0 < a) (haℓ : a < ℓ) : (a : ZMod ℓ) ≠ 0 :=
    fun h => (Nat.not_dvd_of_pos_of_lt ha haℓ) ((ZMod.natCast_eq_zero_iff a ℓ).mp h)
  have htwo : (2 : ZMod ℓ) ≠ 0 := cast_ne_zero 2 (by decide) (by omega)
  have hthree : (3 : ZMod ℓ) ≠ 0 := cast_ne_zero 3 (by decide) hlt
  let x : ZMod ℓ := ((n : ZMod ℓ) - 1) / 2
  have hx : x * 2 = (n : ZMod ℓ) - 1 := div_mul_cancel₀ _ htwo
  have hsq := squareAddThree_eq_zero hdvd
  -- The expression 4 * (x ^ 2 + x + 1) equals (2 * x + 1) ^ 2 + 3.
  have hpoly : x ^ 2 + x + 1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 htwo)
    linear_combination hsq + (x * 2 + (n : ZMod ℓ) + 1) * hx
  have hcube : x ^ 3 = 1 := by
    linear_combination (x - 1) * hpoly
  have hx_ne_one : x ≠ 1 := by
    intro h
    apply hthree
    norm_num [h] at hpoly ⊢
    exact hpoly
  have hx_ne_zero : x ≠ 0 := by
    intro h
    simp [h] at hcube
  have horder : orderOf x = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      (orderOf_dvd_of_pow_eq_one hcube) with h | h
    · exact (hx_ne_one (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hdiv : 3 ∣ ℓ - 1 := by
    simpa only [horder] using ZMod.orderOf_dvd_card_sub_one hx_ne_zero
  have hmod := Nat.mod_eq_zero_of_dvd hdiv
  omega

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- In the MO 239499 search, the congruence on the least common exponent excludes
a factor of 9 and restricts every prime divisor above 3 to 1 modulo 3. -/
theorem exponent_divisibility_constraints {d n : ℕ} (h : 2 * d ∣ n ^ 2 + 3) :
    (¬ 9 ∣ d) ∧ ∀ ℓ : ℕ, ℓ.Prime → 3 < ℓ → ℓ ∣ d → ℓ % 3 = 1 := by
  have hd : d ∣ n ^ 2 + 3 := (dvd_mul_left d 2).trans h
  constructor
  · intro h9
    have noRoot : ∀ x : ZMod 9, x ^ 2 + 3 ≠ 0 := by decide +kernel
    exact noRoot (n : ZMod 9) (squareAddThree_eq_zero (h9.trans hd))
  · intro ℓ hℓ hlt hℓd
    exact prime_mod_three_of_dvd_square_add_three hℓ hlt (hℓd.trans hd)

end MO239499

/-!
# Prime congruences for the remaining MO 239499 case

The product congruence transports the order of 2 at either prime to the
other prime. When 3 divides the least exponent, the odd square gives a
stronger product residue.
-/

namespace MO239499

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem orderOfTwo_dvd_twice {p d : ℕ} (h : p ∣ 2 ^ d + 1) :
    orderOf (2 : ZMod p) ∣ 2 * d := by
  have hzero : (2 : ZMod p) ^ d + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (2 ^ d + 1) p).mpr h
  have hpow := eq_neg_of_add_eq_zero_left hzero
  apply orderOf_dvd_of_pow_eq_one
  rw [Nat.mul_comm 2 d, pow_mul, hpow, neg_one_sq]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem two_ne_zero_of_lt {p : ℕ} (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) ((ZMod.natCast_eq_zero_iff 2 p).mp h)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem dvd_other_sub_one {a p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : a ∣ p - 1) (hprod : a ∣ p * q - 1) : a ∣ q - 1 := by
  have hm : 1 ≡ p [MOD a] := (Nat.modEq_iff_dvd' hp).2 h
  have hm' : 1 ≡ p * q [MOD a] :=
    (Nat.modEq_iff_dvd' (Nat.mul_pos hp hq)).2 hprod
  have hqmod : q ≡ p * q [MOD a] := by
    simpa only [one_mul] using hm.mul_right q
  exact (Nat.modEq_iff_dvd' hq).1 (hm'.trans hqmod.symm)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- Both prime factors are 1 modulo twice the least common exponent. -/
theorem leastCommonExponent_dvd_prime_sub_one {p q d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p) (hq2 : 2 < q)
    (hpd : p ∣ 2 ^ d + 1) (hqd : q ∣ 2 ^ d + 1)
    (hd : d = leastCommonExponent p q) (hprod : 2 * d ∣ p * q - 1) :
    2 * d ∣ p - 1 ∧ 2 * d ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have op := orderOfTwo_dvd_twice hpd
  have oq := orderOfTwo_dvd_twice hqd
  have hpOrder := ZMod.orderOf_dvd_card_sub_one (two_ne_zero_of_lt hp2)
  have hqOrder := ZMod.orderOf_dvd_card_sub_one (two_ne_zero_of_lt hq2)
  have hpOther := dvd_other_sub_one hp.pos hq.pos hpOrder (op.trans hprod)
  have hqOther := dvd_other_sub_one hq.pos hp.pos hqOrder
    (oq.trans (by simpa only [Nat.mul_comm q p] using hprod))
  have hpos : 0 < d := hd.symm ▸ (leastCommonExponent_reduction hp2 hpd hqd).1
  have hle := Nat.le_of_dvd (by omega : 0 < 2 * d) (Nat.lcm_dvd op oq)
  have hhalf := hd.trans (leastCommonExponent_eq_lcm p q)
  have hfull : 2 * d = Nat.lcm (orderOf (2 : ZMod p)) (orderOf (2 : ZMod q)) := by
    omega
  rw [hfull]
  exact ⟨Nat.lcm_dvd hpOrder hqOther, Nat.lcm_dvd hpOther hqOrder⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A factor of 3 in the exponent forces the product into one class modulo 72. -/
theorem product_mod_seventyTwo_of_three_dvd {d p q n : ℕ}
    (hd : 3 ∣ d) (hdiv : 2 * d ∣ n ^ 2 + 3) (hn : n % 2 = 1)
    (he : p * q = 4 + n ^ 2) : p * q % 72 = 13 := by
  have h3 := (hd.trans (dvd_mul_left d 2)).trans hdiv
  have hsq : 3 ∣ n ^ 2 := by
    simpa only [Nat.add_sub_cancel] using Nat.dvd_sub h3 (dvd_refl 3)
  obtain ⟨m, rfl⟩ := (by decide : Nat.Prime 3).dvd_of_dvd_pow hsq
  have hm : m % 2 = 1 := by omega
  have hs : m ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have hb := Nat.mod_lt m (by decide : 0 < 8)
    have ho : m % 8 % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
      exact hm
    interval_cases hrem : m % 8 <;> simp_all
  rw [he, mul_pow]
  norm_num
  omega

end MO239499

/-!
# MO 239499 least common exponents between 1202 and 1262

The residue sieve leaves 1214, 1226, and 1238. For each factor list the same
three Euler tests cover all eligible prime pairs.
-/

namespace MO239499.At1214

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- The residue conditions leave three exponents in the next finite range. -/
theorem admissible_exponents_between_1202_and_1262 {d n : ℕ}
    (lo : 1202 < d) (hi : d < 1262) (hfour : d % 4 = 2)
    (hdiv : 2 * d ∣ n ^ 2 + 3) :
    d = 1214 ∨ d = 1226 ∨ d = 1238 := by
  obtain ⟨hnine, hprime⟩ := exponent_divisibility_constraints hdiv
  have bad {m r : ℕ} (hr : r.Prime) (hlt : 3 < r) (hbad : r % 3 ≠ 1)
      (hfactor : r ∣ m) : d ≠ m := by
    intro hd
    exact hbad (hprime r hr hlt (by simpa only [hd] using hfactor))
  have multipleOfNine {m : ℕ} (hm : 9 ∣ m) : d ≠ m := by
    intro hd
    exact hnine (by simpa only [hd] using hm)
  have h1206 := multipleOfNine (m := 1206) (by decide)
  have h1210 := bad (m := 1210) (r := 5) (by norm_num) (by decide) (by decide) (by decide)
  have h1218 := bad (m := 1218) (r := 29) (by norm_num) (by decide) (by decide) (by decide)
  have h1222 := bad (m := 1222) (r := 47) (by norm_num) (by decide) (by decide) (by decide)
  have h1230 := bad (m := 1230) (r := 5) (by norm_num) (by decide) (by decide) (by decide)
  have h1234 := bad (m := 1234) (r := 617) (by norm_num) (by decide) (by decide) (by decide)
  have h1242 := multipleOfNine (m := 1242) (by decide)
  have h1246 := bad (m := 1246) (r := 89) (by norm_num) (by decide) (by decide) (by decide)
  have h1250 := bad (m := 1250) (r := 5) (by norm_num) (by decide) (by decide) (by decide)
  have h1254 := bad (m := 1254) (r := 11) (by norm_num) (by decide) (by decide) (by decide)
  have h1258 := bad (m := 1258) (r := 17) (by norm_num) (by decide) (by decide) (by decide)
  omega

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- 1262 is the first exponent above 1238 satisfying the residue conditions. -/
theorem first_admissible_exponent_above_1238 :
    IsLeast {d : ℕ | 1238 < d ∧ d % 4 = 2 ∧
      ∃ n : ℕ, n % 2 = 1 ∧ 2 * d ∣ n ^ 2 + 3} 1262 := by
  refine ⟨⟨by decide, by decide, 87, by decide, by decide⟩, ?_⟩
  rintro d ⟨hd, hfour, n, _, hdiv⟩
  by_contra h
  have hcases := admissible_exponents_between_1202_and_1262
    (by omega : 1202 < d) (by omega : d < 1262) hfour hdiv
  omega


set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem oddSquareAddFour (n : ℕ) (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hn
  interval_cases hrem : n % 8 <;> simp_all

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private abbrev PrimeFactor := {p : ℕ // p.Prime}

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def factorValues (factors : List PrimeFactor) : List ℕ :=
  factors.map Subtype.val

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime_mem_factors {p : ℕ} (hp : p.Prime) (factors : List PrimeFactor)
    (hd : p ∣ (factorValues factors).prod) : p ∈ factorValues factors := by
  induction factors with
  | nil => simp [factorValues, hp.ne_one] at hd
  | cons head tail ih =>
    change p ∣ head.val * (factorValues tail).prod at hd
    change p ∈ head.val :: factorValues tail
    rcases hp.dvd_mul.mp hd with first | rest
    · exact List.mem_cons.mpr (Or.inl ((Nat.dvd_prime_two_le head.property hp.two_le).1 first))
    · exact List.mem_cons.mpr (Or.inr (ih rest))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem primeOfLucas (m base : ℕ) (factors : List PrimeFactor)
    (complete : (factorValues factors).prod = m - 1)
    (fermat : npowBinRec (m - 1) (base : ZMod m) = 1)
    (order : ∀ p ∈ factorValues factors,
      npowBinRec ((m - 1) / p) (base : ZMod m) ≠ 1) : m.Prime := by
  refine lucas_primality m (base : ZMod m) (by simpa only [binaryPower_eq] using fermat) ?_
  intro p hp hd
  rw [← complete] at hd
  simpa only [binaryPower_eq] using order p (prime_mem_factors hp factors hd)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def eulerRejects (r s : ℕ) : Prop :=
  let residue := npowBinRec ((r - 1) / 2) (s : ZMod r)
  residue ≠ 0 ∧ residue ≠ 1

private instance (r s : ℕ) : Decidable (eulerRejects r s) := by
  unfold eulerRejects
  infer_instance

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem nonSquareFromEuler {r s n : ℕ} (hr : r.Prime) (odd : r % 2 = 1)
    (reject : eulerRejects r s) (hyp : n ^ 2 ≡ s [MOD r]) : False := by
  let : Fact r.Prime := ⟨hr⟩
  have hv : (n : ZMod r) ^ 2 = (s : ZMod r) := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).2 hyp
  have hpow : (s : ZMod r) ^ ((r - 1) / 2) = (n : ZMod r) ^ (r - 1) := by
    rw [← hv, ← pow_mul]
    congr 1
    omega
  unfold eulerRejects at reject
  simp only [binaryPower_eq, hpow, ZMod.pow_card_sub_one] at reject
  split at reject <;> simp_all

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5 : Nat.Prime 5 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime11 : Nat.Prime 11 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime13 : Nat.Prime 13 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime17 : Nat.Prime 17 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime19 : Nat.Prime 19 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime23 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime29 : Nat.Prime 29 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime31 : Nat.Prime 31 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime37 : Nat.Prime 37 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime41 : Nat.Prime 41 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime43 : Nat.Prime 43 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime59 : Nat.Prime 59 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime61 : Nat.Prime 61 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime71 : Nat.Prime 71 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime89 : Nat.Prime 89 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime101 : Nat.Prime 101 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime113 : Nat.Prime 113 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime127 : Nat.Prime 127 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime131 : Nat.Prime 131 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime137 : Nat.Prime 137 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime157 : Nat.Prime 157 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime191 : Nat.Prime 191 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime197 : Nat.Prime 197 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime223 : Nat.Prime 223 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime241 : Nat.Prime 241 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime269 : Nat.Prime 269 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime271 : Nat.Prime 271 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime293 : Nat.Prime 293 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime337 : Nat.Prime 337 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime367 : Nat.Prime 367 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime509 : Nat.Prime 509 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime547 : Nat.Prime 547 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime593 : Nat.Prime 593 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime599 : Nat.Prime 599 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime607 : Nat.Prime 607 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime661 : Nat.Prime 661 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime677 : Nat.Prime 677 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime683 : Nat.Prime 683 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime727 : Nat.Prime 727 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime809 : Nat.Prime 809 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime907 : Nat.Prime 907 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime983 : Nat.Prime 983 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1069 : Nat.Prime 1069 :=
  primeOfLucas 1069 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1097 : Nat.Prime 1097 :=
  primeOfLucas 1097 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1187 : Nat.Prime 1187 :=
  primeOfLucas 1187 2
    [⟨2, prime2⟩,
    ⟨593, prime593⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1619 : Nat.Prime 1619 :=
  primeOfLucas 1619 2
    [⟨2, prime2⟩,
    ⟨809, prime809⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2549 : Nat.Prime 2549 :=
  primeOfLucas 2549 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨7, prime7⟩,
    ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3221 : Nat.Prime 3221 :=
  primeOfLucas 3221 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3767 : Nat.Prime 3767 :=
  primeOfLucas 3767 5
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨269, prime269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5099 : Nat.Prime 5099 :=
  primeOfLucas 5099 2
    [⟨2, prime2⟩,
    ⟨2549, prime2549⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5237 : Nat.Prime 5237 :=
  primeOfLucas 5237 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨11, prime11⟩,
    ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6151 : Nat.Prime 6151 :=
  primeOfLucas 6151 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime10651 : Nat.Prime 10651 :=
  primeOfLucas 10651 7
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime20963 : Nat.Prime 20963 :=
  primeOfLucas 20963 2
    [⟨2, prime2⟩,
    ⟨47, prime47⟩,
    ⟨223, prime223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime23741 : Nat.Prime 23741 :=
  primeOfLucas 23741 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨1187, prime1187⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime29327 : Nat.Prime 29327 :=
  primeOfLucas 29327 5
    [⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨31, prime31⟩,
    ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime29789 : Nat.Prime 29789 :=
  primeOfLucas 29789 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨677, prime677⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime31729 : Nat.Prime 31729 :=
  primeOfLucas 31729 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨661, prime661⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime34897 : Nat.Prime 34897 :=
  primeOfLucas 34897 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨727, prime727⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime41927 : Nat.Prime 41927 :=
  primeOfLucas 41927 5
    [⟨2, prime2⟩,
    ⟨20963, prime20963⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime54121 : Nat.Prime 54121 :=
  primeOfLucas 54121 13
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime67057 : Nat.Prime 67057 :=
  primeOfLucas 67057 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime67939 : Nat.Prime 67939 :=
  primeOfLucas 67939 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨13, prime13⟩,
    ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime72817 : Nat.Prime 72817 :=
  primeOfLucas 72817 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨37, prime37⟩,
    ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime162059 : Nat.Prime 162059 :=
  primeOfLucas 162059 2
    [⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨23, prime23⟩,
    ⟨271, prime271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime189929 : Nat.Prime 189929 :=
  primeOfLucas 189929 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨23741, prime23741⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime324119 : Nat.Prime 324119 :=
  primeOfLucas 324119 11
    [⟨2, prime2⟩,
    ⟨162059, prime162059⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime362657 : Nat.Prime 362657 :=
  primeOfLucas 362657 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨1619, prime1619⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime489263 : Nat.Prime 489263 :=
  primeOfLucas 489263 5
    [⟨2, prime2⟩,
    ⟨223, prime223⟩,
    ⟨1097, prime1097⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime541531 : Nat.Prime 541531 :=
  primeOfLucas 541531 7
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨547, prime547⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime586979 : Nat.Prime 586979 :=
  primeOfLucas 586979 2
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨41927, prime41927⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime648239 : Nat.Prime 648239 :=
  primeOfLucas 648239 7
    [⟨2, prime2⟩,
    ⟨324119, prime324119⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime698039 : Nat.Prime 698039 :=
  primeOfLucas 698039 11
    [⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨31729, prime31729⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1173959 : Nat.Prime 1173959 :=
  primeOfLucas 1173959 13
    [⟨2, prime2⟩,
    ⟨586979, prime586979⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1381027 : Nat.Prime 1381027 :=
  primeOfLucas 1381027 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨337, prime337⟩,
    ⟨683, prime683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3571987 : Nat.Prime 3571987 :=
  primeOfLucas 3571987 5
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨54121, prime54121⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4117847 : Nat.Prime 4117847 :=
  primeOfLucas 4117847 5
    [⟨2, prime2⟩,
    ⟨59, prime59⟩,
    ⟨34897, prime34897⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime24463151 : Nat.Prime 24463151 :=
  primeOfLucas 24463151 11
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨489263, prime489263⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime34806439 : Nat.Prime 34806439 :=
  primeOfLucas 34806439 6
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨29, prime29⟩,
    ⟨131, prime131⟩,
    ⟨509, prime509⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime51859121 : Nat.Prime 51859121 :=
  primeOfLucas 51859121 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨648239, prime648239⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime125496589 : Nat.Prime 125496589 :=
  primeOfLucas 125496589 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨293, prime293⟩,
    ⟨5099, prime5099⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime326682253 : Nat.Prime 326682253 :=
  primeOfLucas 326682253 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨698039, prime698039⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime671179097 : Nat.Prime 671179097 :=
  primeOfLucas 671179097 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨61, prime61⟩,
    ⟨61, prime61⟩,
    ⟨3221, prime3221⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1285348577 : Nat.Prime 1285348577 :=
  primeOfLucas 1285348577 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨599, prime599⟩,
    ⟨67057, prime67057⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime7889023609 : Nat.Prime 7889023609 :=
  primeOfLucas 7889023609 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨607, prime607⟩,
    ⟨541531, prime541531⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime23861854897 : Nat.Prime 23861854897 :=
  primeOfLucas 23861854897 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨23, prime23⟩,
    ⟨67, prime67⟩,
    ⟨29327, prime29327⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime25705804027 : Nat.Prime 25705804027 :=
  primeOfLucas 25705804027 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨19, prime19⟩,
    ⟨5237, prime5237⟩,
    ⟨6151, prime6151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime49228511809 : Nat.Prime 49228511809 :=
  primeOfLucas 49228511809 17
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨101, prime101⟩,
    ⟨362657, prime362657⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime86231325881 : Nat.Prime 86231325881 :=
  primeOfLucas 86231325881 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨223, prime223⟩,
    ⟨1381027, prime1381027⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime695864724733 : Nat.Prime 695864724733 :=
  primeOfLucas 695864724733 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨607, prime607⟩,
    ⟨1069, prime1069⟩,
    ⟨29789, prime29789⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime886113212563 : Nat.Prime 886113212563 :=
  primeOfLucas 886113212563 5
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨49228511809, prime49228511809⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5691131894911 : Nat.Prime 5691131894911 :=
  primeOfLucas 5691131894911 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨11, prime11⟩,
    ⟨23, prime23⟩,
    ⟨89, prime89⟩,
    ⟨113, prime113⟩,
    ⟨10651, prime10651⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6391568743817 : Nat.Prime 6391568743817 :=
  primeOfLucas 6391568743817 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨59, prime59⟩,
    ⟨89, prime89⟩,
    ⟨367, prime367⟩,
    ⟨607, prime607⟩,
    ⟨683, prime683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2366069394177173 : Nat.Prime 2366069394177173 :=
  primeOfLucas 2366069394177173 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨19, prime19⟩,
    ⟨157, prime157⟩,
    ⟨607, prime607⟩,
    ⟨326682253, prime326682253⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime262234114802088814559 : Nat.Prime 262234114802088814559 :=
  primeOfLucas 262234114802088814559 11
    [⟨2, prime2⟩,
    ⟨3767, prime3767⟩,
    ⟨51859121, prime51859121⟩,
    ⟨671179097, prime671179097⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6675929464546119744217249857347659 : Nat.Prime 6675929464546119744217249857347659 :=
  primeOfLucas 6675929464546119744217249857347659 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨983, prime983⟩,
    ⟨4117847, prime4117847⟩,
    ⟨23861854897, prime23861854897⟩,
    ⟨886113212563, prime886113212563⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2280045643161707961300003580011036179865373 : Nat.Prime 2280045643161707961300003580011036179865373 :=
  primeOfLucas 2280045643161707961300003580011036179865373 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨607, prime607⟩,
    ⟨3571987, prime3571987⟩,
    ⟨25705804027, prime25705804027⟩,
    ⟨262234114802088814559, prime262234114802088814559⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime280183430474204448831833887101961441429234946437 : Nat.Prime 280183430474204448831833887101961441429234946437 :=
  primeOfLucas 280183430474204448831833887101961441429234946437 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨907, prime907⟩,
    ⟨1285348577, prime1285348577⟩,
    ⟨6675929464546119744217249857347659, prime6675929464546119744217249857347659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4119452451401359084876976415660396418956972637422317 : Nat.Prime 4119452451401359084876976415660396418956972637422317 :=
  primeOfLucas 4119452451401359084876976415660396418956972637422317 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨191, prime191⟩,
    ⟨67939, prime67939⟩,
    ⟨189929, prime189929⟩,
    ⟨24463151, prime24463151⟩,
    ⟨34806439, prime34806439⟩,
    ⟨86231325881, prime86231325881⟩,
    ⟨5691131894911, prime5691131894911⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime320285804694546857388685440587010171538787886905702437 : Nat.Prime 320285804694546857388685440587010171538787886905702437 :=
  prime_of_curve_certificate_compact (q := 280183430474204448831833887101961441429234946437)
    (by decide +kernel) prime280183430474204448831833887101961441429234946437 (by decide +kernel)
    0 217951863021388960516539981609721834501812722119240140
    118609478374090141320522521170260751595640641852910848 39672254432315965274252997351191246753053275347069875
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1545471182234888593623220992446576657118888602348949274077547 : Nat.Prime 1545471182234888593623220992446576657118888602348949274077547 :=
  prime_of_curve_certificate_compact (q := 4119452451401359084876976415660396418956972637422317)
    (by decide +kernel) prime4119452451401359084876976415660396418956972637422317 (by decide +kernel)
    1545471182234888593623220992446576657118888602348949222409672 175774110750
    84602760904703179418015163498927148852529724550257190328147 254111126432177065859114425553816689340817749130880507374475
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime390164201130362618901459632338837755822125231466383328420017143 : Nat.Prime 390164201130362618901459632338837755822125231466383328420017143 :=
  prime_of_curve_certificate_compact (q := 320285804694546857388685440587010171538787886905702437)
    (by decide +kernel) prime320285804694546857388685440587010171538787886905702437 (by decide +kernel)
    390164201130362618901459632338837755822125231466383328368349268 390164201130362618901459632338837755822125231466383152645906393
    21375015230663580576776467016486269662116638827003223502511065 157975331170197891060630270321411055715419786782112277824739539
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime907893227888614243878335664896711243531119585004299646853951295338001 : Nat.Prime 907893227888614243878335664896711243531119585004299646853951295338001 :=
  primeOfLucas 907893227888614243878335664896711243531119585004299646853951295338001 11
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨71, prime71⟩,
    ⟨197, prime197⟩,
    ⟨1545471182234888593623220992446576657118888602348949274077547, prime1545471182234888593623220992446576657118888602348949274077547⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime380168324222081705015956330744374302225993852668530735124598608377268147 : Nat.Prime 380168324222081705015956330744374302225993852668530735124598608377268147 :=
  prime_of_curve_certificate_with_inverses (q := 390164201130362618901459632338837755822125231466383328420017143)
    (by decide +kernel) prime390164201130362618901459632338837755822125231466383328420017143 (by decide +kernel)
    0 71176324603810895741533244466878225427008756314514050475590396945193346
    313187851703326822149583598037089877688547779181916879534381202211302977 181941429795026711101411548068633062817281325487507402166374176520566455
    [
      (216427763815590632153192490390721187390309848601796995862546297994437012, 0),
      (14068769773687108290399569720789924524624530875991887085720718751402261, 22909290261499881219475943122604371233471457902517313289965718410514551),
      (330956013883819401253703990606308748216811849294044100340234239263070648, 83951932315463614684190453568232327478869097577476527001561130912452234),
      (328630216300759733008539699085427264418179640209052174943921872608569576, 0),
      (137429454170006790671785428473222126019764801581333553950282460131485467, 87427066023911990891563113322940358810084498166578994533126081280581872),
      (279215116024008407548547548508273649339088607281403932410899317420623923, 309015210063157732875729354861557726697223399544842864023714482728650540),
      (338011160306079542731862154486662383511993516653829113410008894665205777, 239122496248999598090020147074696872497995583942124079907390602147300167),
      (342318350203733507618129195498818419469219004099029729856052512620356205, 165137808191578398858851482622615919524736025757224293553044425785595456),
      (367850676160703536295968597064615859747895300347032073911340532141299360, 244535994449100090697443925053236719001038280963665075085961546964362330),
      (281931197353645150275420563485242006598456292386777920907509109229977118, 237369581251040473783942380683567799252891552859010209068779119058044481),
      (244071185535924811313030234046452251888499275355639333875456795901119558, 0),
      (151597880787119332739444002408807852924280334367728468644689320233565047, 0),
      (64890790742009873864019684278332927472868985660232388048974405377913890, 268519431526469685733166162019352266102251813661381685888968410302156671),
      (341460123096913633256568144907337794389925219969437736651973972582269455, 302550317297726132579602318705884775552709278738969665378678320298428881),
      (267021587764563868353383542230724785017955650126785568346731200044840459, 0),
      (60114266489865692475308598588370812097748027014744219417844446815480588, 315913221808833393568770252423733209475117121612067152737407624629428154),
      (34335416791424614876389963837139670595840932593224901660089259999191245, 61130276289303144727210446988056976937822791281370501177899474135324568),
      (208313728125598622696306388254419382982970456490633268702972830413034876, 244169858785092761869998085605542324960198744873688115878957914999844586),
      (197200409251676975284081889081991680868416308719300106473524196840284234, 301608569642205669959745199111787512372428254743441385029894536345512646),
      (321395529378727338664239495017651826482618598067649173823407798694921795, 128288027906367564322259906034954020878576481613304777865457187951501324),
      (46476896440160832232655989656491477925073509449566177004732673630172999, 340825120990664455935639428377594364488315499771564357524375801260395977),
      (323468766348619579144715047727377023987214628124143633508004499426413607, 72725506127199411917993153368933952372589782205459788263633064905829124),
      (52118914130548917523164550464104264572640248806866166991201116558575136, 143952264541594995431277015998133851068265321071689752908104551917231502),
      (110487160165825349070773564819194152046535910401485102116659433966411028, 26878154936373672938118178585459276588548042886867516750966280058483266),
      (53840556674209882166672506488394078826270362205302879759852902092297340, 0),
      (353728918112862785236643667379232549939685287492506249233553066796989091, 0),
      (86053265271086346060506031782185867873681322827026239293146291263698042, 0),
      (68038011151870361990655720654559875809163756944858775601495830123291830, 284869935092775413403175071707320014005481914944108172364081772545455834),
      (193724000511230620725102941244600469605575501414168574788055153394284843, 14181498419720252029035179958574833670764500348078738311161513968080752),
      (27119468033528910683276752271310029855204200696007393576338870259691446, 310493686765353315261001772864345774971758170164020310064687949790213001),
      (380002889087798803002094917895682101470697030194772781238443491719857799, 0),
      (11930488525460072767837639428853963043458384426628788839488591676719279, 107231479124781121956098359494019119964435359039761143417058373767064593),
      (322531749280869419771856991112069704931717866253652531688548135120863630, 0),
      (143665876791417712728669568782452392864734230700134354315914707053454086, 162906715401810454385744506412408363037122714686485474129700574298422131),
      (155420045662958578476332365820247797527843118538478849520698818569987984, 107383364394896806053327130889840677070565616088779113699641487556201071),
      (299269589275225350857008341551117087731732175348171323606553832650231677, 39281792311730400483035119285874961336329941331112675579364316400537123),
      (1932703172547847267198674709696165438419618999515027608624141312534764, 276371949616063810793608962066512219043410991025552421817908958217711817),
      (296195411329038243890133319315201384027845449100092957854088013254331485, 0),
      (365754371258973703744984720750230012572582675365880438596451184175118275, 0),
      (191051775160992353539062886319411994410133246207285482253809928295783756, 47011333687533987641150280146234148879712773645218754397251099371856984),
      (70916851969525827842611704471325125117376715515562285795179196237590647, 0),
      (292985489291188865895491468817263651767974536551815409847895080257593620, 111376475648112077286822425174685432036468338817842642541008442958342151),
      (116738949120571740119281431244370409625898736711603557216175435420502168, 349365946850410342922290247731216508784237302603478614465464644097233627),
      (215531925717224148608486656310248800317216072239763905631190675900385932, 0),
      (370795796982999237087955202367789959653843156875763379868649041116427543, 0),
      (299641215609339066689672736243703144889340690330029737296734666687108742, 33789433050401272911912966085845032349832455043402384668030160295595195),
      (374764388814503019944971985986076051198598071719180612326747900243487217, 279151273140687903794248414062837230618803321119226374475137286241182477),
      (147151830773687634824336942515804584142450893967663050336053338595637848, 0),
      (262845350029484516796757817235181401327968782117433547596168797815339194, 0),
      (373207759858108241894652840360048264449190969768992647588261452344403253, 6141066911284602576912898698934481406118620557676438737729308929273397),
      (55451890479829375809565687755924863645040524866360739671616313415185532, 0),
      (329520159688520686435855340970412545218489392477807204926100543612017591, 0),
      (269760849635029855127844691596484534905975084270649690646170638004711760, 321447022787263480908614009946174459325640845906391313054140344795505596),
      (64104795516904680878510449981772380155560687747643176762130067339208818, 0),
      (15457571942608797096755816986283862423658051816204757848779960416561123, 0),
      (156518567522925313499677224244910441284515897410987359335604199374967776, 0),
      (35584378901564121815782224880848765007002744700743188554740767393411396, 0),
      (305628285956005935570719659488584361612793153557613394407272923783219394, 0),
      (115590392200082752080056792992620941358439263060797308907145212041480427, 128353708086786414825222330557385291123804354698974568958073114807390778),
      (368517667790707014853519516502297317209380127489041768792869315568429154, 0),
      (34338924254001784574694443452129698870236846040529792549251561224744876, 0),
      (237462323607428687833036708961277718100528614338743635344746686468946461, 256639020828784332778609362677148826786918242671726912911596794550608069),
      (359125861942477980253203859596191570660977813585372445722322175638080201, 0),
      (373259318424341504654469344076612785489161568544634878066907814590223280, 187114968512643895818364175995689754545997123739763849765164610980542358),
      (184781024407400217421227034532134337410375969851593866780165820210266281, 0),
      (24904964584969913354043811131261919291032866427340821764885748906892427, 207550993625317720629676507477851456658185651966207899473620995894439970),
      (359018923055260100334954974326483555559697161681042926060920552132507840, 366433255530356281630616426046536989664097857554735060560258388959261033),
      (269808859597451243248116230739023452219902931956900007367325549272122855, 0),
      (37081736839606011432757539509290487454078606001816894670588932395228242, 120269379564815818320002282443850743267326146137975970481801462416369338),
      (60883484519696059597364843966990567167622340451389646298957582143919252, 0),
      (238966229777567908531787281221560636274197238521920931233778510263403978, 147205517980098863376563599365413592120553501143665119570423380438854090),
      (356151244661796204164838950493999755152623156096365146452686108361541805, 278799323603676734673951218115585812088355080300255305221643315032502245),
      (104708623186106418243560478428925573475971608632291104996428995781790188, 0),
      (232908876567605358135181171585258968212651967403409723742983594822021199, 0),
      (210881256389590121459209939645644495504532337619602855694088392691265991, 0),
      (114122756592526417816895095561654777554231866240748288238685358458179136, 0),
      (149310512977334337049423222860645065611349815698146508932951803885968639, 161359410799737784741472309625100079730782062137280914558464242720126876),
      (319259201013395548268834257680355231357393533611995762587991218747344581, 0),
      (181336020752576782895788663663501759368680155519042429046182914255717183, 297652246928597988654340720125804620322122189038433939656062174316372439),
      (36709660867508383275199967248622328356430995780887852810410438244962330, 371101344607219519893103968787147504009352153535382246727123330498722127),
      (353338807361863743376417551209135730776814461691926518108402962918146901, 58427128660142793328578107563143966175661635908539804136730487311400199),
      (293023251641457113670002420572666874031705387805317317837602338349082789, 255986787513016877483153659309828329433513544260168882481318256184860300),
      (85954580261603525677280800643434169325322417916370850434116263989109536, 45268607989629201436672857351951147811912827076747273615171860541988648),
      (263240902028219354520570278084265773713386803468914903917257497545553440, 231285319464515479457513831066539687673317337306917490900742053870573812),
      (311411741795153570594556301399613619678010581065413392067223970968905707, 0),
      (61513359706829136411408759223691586212647274935657411264338345735986710, 0),
      (17641208565363606351017814931026330193663553297933898411821041148497652, 341287600270115821650617336801637414658664580714584564249927674863452116),
      (38903119969560324841620678622895391440435761667736310529021036105277466, 103860466459536899117987035979451869773703414819231349331086952155579675),
      (307614301496466687541892676848207191902283607159192167484140124198842266, 0),
      (3404916170785382509410838907999151625559141197025777605607761368308499, 117079836550656779248164960572016265188179927910261434946234279571299414),
      (46510227467137534591560890919622026193873161547267690246851086726029730, 211348987851087395277793913697007072069917763838527568452441202808410690),
      (309624544054228340119118620644119953543140709614477760840736778059479200, 250458980669360731299471934522553463583709016311426981173848529445002583),
      (226887292694787377183910237486563875407155686192357889732299636989294038, 220669205802448802685270851351846026820002403562799565666720146877242601),
      (304585594217461242293616194596163518927701763357741545848929161175928040, 362368518008577921038974545834856021460391023270234018262266377260260122),
      (272953919398480457804992560073360240698373165991264067455803792089993252, 0),
      (113575477523856508561670826992982479748860018437923073458928807671262388, 77212748720169761233950739300225760078302199950971958673758622588166258),
      (266469035467374839474807294415173304654110355890521434698478536684549524, 0),
      (84751778978752606638452717667475623281494189900967727292267200727170365, 162213235278821579071970709629037350986452594541740927930984046492254879),
      (12112800520230313491613852168335849009432168384547755967483193322423523, 0),
      (265506115294777309571321757200269876182294177558969279695719425557626523, 0),
      (145962436597022749975964782212595138447252664413038296205468644268272463, 0),
      (273704604581174785806177544574481796494934718327574402158364723636922956, 96521630079885556811460914080822163660036013969893564989311326654927828),
      (232797234090379295678861685979286570319637693821719392633260721707352267, 99706534789095912844430063870145464859872720135975230815570403985464006),
      (17537273344578000483050058099954942591529460897448032954707039950323026, 0),
      (172365433996268968097335897942566046691351051677496425607709723957415077, 131867223505749963423650791990466091432664239215126882952012122780265357),
      (84485134769517192156363979224886381421129169666319077334626297337361324, 88942934367832014737175674388985961813851400809804996458013862591643361),
      (110802743463180103140671936781065424889518531707325825705504986470005809, 133797186369403669665109304625100168736150526283138704889081259480714929),
      (164376109006546113891844076238738963332969829369385463437197022712053045, 0),
      (343149278006955468497193014386007545136333465729920350583624560256241076, 0),
      (346993080816904174479666664167175516151712767568197856678510736632123788, 0),
      (153075066078320987399031239042836125398225198893916341710807865496959196, 205596993146326779977726750650509639084246222196379617989726411893700212),
      (357939487495134459662544726467351325989072339871791028377878502566947487, 83538751119984053098693163282511089409580344404165534235853260649332511),
      (84331544980357572269888513207862819332769797094052090352271286753195526, 0),
      (139483248834391607339130258710072266560033244040958181278596363312227095, 0),
      (363107169529794647186116777250151646428781765307017624175577282732611340, 316098244756477416848420802721067335752859329139463098859608354121393923),
      (113307452571576070323064873077531607182827402999995968546184809243942802, 208568339046332099019676914709712157795002506040569010262312991269202273),
      (257275584229158411149560793742431967923024681677678029131576699809393497, 246894116008343111671764352981601777975644541137664632012477946484995096),
      (209427134014809628192233791227692259013747834419207360249568246506655235, 192078942331597702653683515276369130958717926348307903241221918351380983),
      (292181707040202357045145926740668500226913659324558221154997253986822618, 0),
      (346200129044041075736574292508865015905923818861211969452997208092964128, 0),
      (218684228174251662621854238114890069537710959529768290853817679682068223, 0),
      (268358893242205444730576760354896011942555486441912154239229801733564197, 0),
      (371375058130392675572144782882097022411536183153201107192031136290415197, 314605849423551067800005628195383590351022688647796228694409917146077629),
      (330594608901126306378215347351608311413449229415916728002023462145442801, 0),
      (260429735611513943988484901055314584070225783750378837562794774023564481, 137257676232376660879140385886034424800634259206073822607145952300373895),
      (236978509613232038779690620393583322556333435980868750221161970988324067, 294729545675989649435127705562861327288221150404212473523410178694355475),
      (253423075211466464370645161117174408009892290255949249529985655544980708, 338935116766268868456825465299956840854115118351073325506475452249938389),
      (77337975058853312240752123963231957656500132446736631663214435948528752, 0),
      (37592735030101370116641868885564792721102419968759627054164151960979232, 361018701501475886590503155645737598519693621323794596185412075575535879),
      (170956912266311539158280197592815978902411658308833786724183725963350226, 5266965165985648297955323847137279924851324453253037810102603591589870),
      (243031198125223178945604726781817142981537096935473092025020778408664569, 99216795669963173842641832799136335716895581038989051204358594811411343),
      (329526740061657003656434617287929004176422545345039912083269507506968813, 349643858140798600530559164062428093434472995111110373515517837223231270),
      (343871976288511972391111911995748953357505225179754351514013010221714702, 0),
      (16185213080536704372066540289023379936074828095493015763391759611833248, 0),
      (358019042294535786442394237873056997552913198631706975272579748698752658, 349248191436831371190165007634028359634412804994254586305253683294853159),
      (38447793140315060027507436198879511089334167625489868024635751388203341, 305728455243551154107193638408960708794515599640758804871455852215418274),
      (280554874141740358982881363654273892984603622485062388981360874705349789, 87926208761175876646371008962780459673977331010601331112679177918074889),
      (23742983036749363609753409128364774221508970673808955095604394114993876, 6741841422968580373872328901274097119736680715336785134053891769888070),
      (150914472436166374954929935470793323311688215561947063933293414150810212, 302751073433807837608793242742110638204628433092279435040398097937179061),
      (75312886483600680296564945556682020317489627284898366712186603360961729, 0),
      (274491391626177842317799404591597750070512421320303541381434359924512962, 220132732348982010443663761287710117355545635891252833040665349862453106),
      (25526669940122075497429676025825745719491101679485388103169561977033389, 0),
      (116156527928004639382445821854681708628887732664997999606782350987816553, 87023435665858049596000284946355673876236468434014949487718566344796950),
      (175462285039865429895881161830465571183818475574612612160450774311630730, 203840804617323017556976097958212036118440250038567718549386112682095583),
      (21639338000658814342645162753756972100350081270272241904410563732179915, 327310916117867224466692122522556841405255825793552133011217320619108610),
      (36163821352940093059136228176808390908914717049759842429318114716168015, 50451891469477001507732984957115345502909024967725671038403295612041674),
      (170643856793928144243824314320465154962633134490286843960508414786119983, 0),
      (202279317911181778806332595960737644310377350858539356737797926666557487, 0),
      (190781697697972038030982117396783406615511762974111788732166684545348566, 208070429802108306636039469587873220102365887627720278420094939169384889),
      (115539890688999730959441264783563895902017976327937629937492029754914123, 0),
      (117863997423861848779349642642064785200342617768678257326608138994781771, 227537514100905835580567432598508385560044601320253339579010219693350001),
      (348229994990801741050811164537442220069101378225512287467183499986296450, 0),
      (357516205612041756962530643456370491087201195418343801219682766515592152, 0),
      (263107280864011594961410813448726085087177707796263229619674273545207689, 0),
      (176659282113786812357734491946488454096511302294933867459490496840138832, 0),
      (319990021679651907637241375990184998243747417276821256738100145125021267, 2552359003667428046585866250466889862275368094738302566810847682823108),
      (82210152833683489626305994926601101937128464302838893648735582372710205, 364779781246521713716173547589282365514567692921982308615038776047671626),
      (134146311747447144153399696587762416198363672773508737594071040097585394, 76799610147512902544155044122485321115790340765984383836776400332354927),
      (77837661697221023173914764620803946782707996877257622336845325593650533, 20440702253459635833313199048773008801497574672483270572123699261366625),
      (8159725567285478309190161561313403316736433587884224627514407781160122, 273990600557468398372699310449117746325448518413880450214725346516317019),
      (7033439471542971940117961835459353086981380632178307681917741711138783, 23511528671558283308399068499746927001335314523855528327132363329144991),
      (61103895204266108963287851877497126024109072835660543844373403058222794, 369472693617613965437319636509070300410077415505924751952701117441991619),
      (365727570212590794185246111880699511493915833296007149222354517246309913, 0),
      (19419115673708162012354858000292863093176001407774217069421461619166848, 68002177396756941193776867743811268786508817961796095155569797853821360),
      (336353605810966163267998679241006630886252414841128600201624142381544541, 0),
      (275123121721298781219234731176470894383272076053829482582006707432406264, 0),
      (146109004769621483749998993155825257608699490813824294744293549206328322, 0),
      (37712958255692267025997926026524297280502827373278799782122395000604874, 53194313512432039315024394930839866218632917160658957877252435846671757),
      (257532230503918096743240327269677968882785046594031584634271066382232063, 0),
      (240789497929523030039432593936487841238131916297830482919234992478682384, 2255672455431655182124004863011493920590111983823609325802958891230626),
      (47811251834621059987155929578779334908963371077499513562161364018593180, 0),
      (293566324215566113811613418728828591168319963719936947908556767295854008, 0),
      (176870954205576218485000643313521363312041293039317894946268814196503051, 354929638396984050448026410756958761841136815867791906039798123864505957),
      (226757022771018042223813642781474421304361865047893862237311389016306652, 0),
      (7897432258831973863935704487136792896409075366843891298083286047710309, 49855187670829600698519954412900552331764967041337483715253600919174948),
      (197650570537526302582227457068897946451121636786563943243632603079212927, 374672604455099351359792455136197530222456089075637596101193318655662610),
      (140230709111589674317323778749450014958976838139902886685739648578472553, 99964598433025624712523496984874287870051026795684120514167778952331891),
      (208671511599424036088852347618878250737961256712189842028172537045872239, 48467282165466654971312439206775001317685830442055484851475473706099344),
      (164881427558034873564572740367261845280266593245673114330401669268384350, 55684573817266135154934501696501898867640618993357775160257960075535809),
      (56676544946045023982828336778822893514367307880175515463065255669356452, 0),
      (356557972204930627352714902368886626618765712084125377092615877531594795, 0),
      (350083894438523137856856172148504145517392106666317895910261222977239243, 0),
      (128889505952572696136571523126772340146359613678945637307471547872360890, 132152866712079496172560776673274933527264879046868988856794595958455047),
      (170450202104618053048646756329135802242432825826269178290129869898239714, 0),
      (228785706841079074852782432530689760542236887515455153679892303154692476, 0),
      (374307136034342702850333737967602472736618493964359341132092679950550485, 50863790310723742300181786192773416785663007873394991354264441500499811),
      (125355097463958951965114523117825477065831741373659199506346697290118860, 320026824157292089592907148115713176962766701466767017942729444615815531),
      (195236350008564686762360863905472162157129699953258120267911982599297071, 141938855176380834008424788061057341751078026169571104216953336828725768),
      (179256142675711342520642072597607595581810988374096893645142224505332483, 340124538086090064418335763584080670170671899220053235335956201890471043),
      (204696373499900599081042232161143778047746637738144286875506866520010234, 305604934285813879158726040036785734641521704159453920434857026285781003),
      (195468976372744454636815202685436072547455633774294883593747614671665362, 0),
      (6974061004553565355024310407109707372459204536919266567057544128685897, 3246487865215982396111211981817590117096838932855652807789170968397876),
      (102772145815614349848993995417117411383036734733834625841156825282840568, 0),
      (30687582765327765987367667496058683699477640698771363885416328606471434, 0),
      (193221421286459574372132959992608101049568948288476110002888811237880651, 22518888246826230355647462141757293828637895991297273053092569334052275),
      (329716413962330286612903425711102692005370619643204043295193217861601494, 209729780524338241462945495963069340892409127383977848629766375123685258),
      (54539771426063167519746913211441680616798621193917348425016700867338364, 0),
      (113462248422384686935623953253942050731886856932467744413966156741320419, 0),
      (157221287768260815965814985248003289472379765820245539249625206948967187, 321348983056157287545365189242279906456487492477505445403351661067762123),
      (345333544525964564434179354843188418083281669349400181059534267937495481, 97581912254690729347313583292232568045898154456422693858576363870168776),
      (313753725123010803513496353547541993124618008324694138507081641234922873, 0),
      (106730117855985031613582707532533120025100219478262637999364502297087218, 178779204649990650877502606681366558420267446466688773694792065833564081),
      (137436685324136892488927189184756459995197933303214323951598909071039227, 0),
      (23199589276911238040594669975474289479860806320846266974772513478439731, 0),
      (189246089514161132156937706500063565554239339050162828303771056569936216, 130176401938161533746338409763445003691910027347821221117327087268706155),
      (336043280563499525268368229783070893824144759922580351987814569749994125, 223973971707918333749934672291193668758045147147729351726855043595176472),
      (252291218361413550266539013109797075147220207494210014948965381410897731, 353432851629763685166496844423705364993581966264494137113660248365172305),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1993155614271311293018576233778543456693693994623036982848888574366942495527129 : Nat.Prime 1993155614271311293018576233778543456693693994623036982848888574366942495527129 :=
  primeOfLucas 1993155614271311293018576233778543456693693994623036982848888574366942495527129 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨72817, prime72817⟩,
    ⟨380168324222081705015956330744374302225993852668530735124598608377268147, prime380168324222081705015956330744374302225993852668530735124598608377268147⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime255374049568256702368313473998868749585207618860762420180955556932606007909974473377 : Nat.Prime 255374049568256702368313473998868749585207618860762420180955556932606007909974473377 :=
  prime_of_curve_certificate_compact (q := 907893227888614243878335664896711243531119585004299646853951295338001)
    (by decide +kernel) prime907893227888614243878335664896711243531119585004299646853951295338001 (by decide +kernel)
    1 0
    75604503708339561269291323778678105559896718712020477756565073747787423449349424953 27712361970189500313481511033728307455426436565786956624426005626754756915447907787
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime298608594663285043986164035616000045051479103803676458294278206345348445276635723779 : Nat.Prime 298608594663285043986164035616000045051479103803676458294278206345348445276635723779 :=
  prime_of_curve_certificate_compact (q := 1993155614271311293018576233778543456693693994623036982848888574366942495527129)
    (by decide +kernel) prime1993155614271311293018576233778543456693693994623036982848888574366942495527129 (by decide +kernel)
    0 139602710791884018992473947965639518158891240959383499038782879806379647458961011311
    101508029608326837141445759405594680349643447675616233138498614801678518399599692081 159885691525614611390943758503160486455639012604699779716438321599778204163031277549
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 : Nat.Prime 2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 :=
  prime_of_curve_certificate_compact (q := 255374049568256702368313473998868749585207618860762420180955556932606007909974473377)
    (by decide +kernel) prime255374049568256702368313473998868749585207618860762420180955556932606007909974473377 (by decide +kernel)
    0 2031759050935031562556994645339860122633813707084732684361280628983571336086636585533
    1584278748867392613738374290027779127350537535719110763593367249445210155919735578451 756068233476599025765926838006701564217086910107995992089492480202037339031684317890
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime14333212543837682111335873709568002162471004546686872371342459219573010932811763751109 : Nat.Prime 14333212543837682111335873709568002162471004546686872371342459219573010932811763751109 :=
  prime_of_curve_certificate_compact (q := 298608594663285043986164035616000045051479103803676458294278206345348445276635723779)
    (by decide +kernel) prime298608594663285043986164035616000045051479103803676458294278206345348445276635723779 (by decide +kernel)
    0 1
    2497992214777421211645488562790803431597108364226362135074183078723552397928200996228 776336336117435762309606793404912113155698234956204288848649733360947790172708515835
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 : Nat.Prime 35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 :=
  prime_of_curve_certificate_compact (q := 2298366446114310321314821265989818746266865580532378209074075487123066950167876438447)
    (by decide +kernel) prime2298366446114310321314821265989818746266865580532378209074075487123066950167876438447 (by decide +kernel)
    0 14379583565176981309850367813411945348614300085719592405585619472466100238184715332694450
    25877141435541281966167401197909398592547431515984183507256627424938354452405592384601853 23839202312659919460545899370116325546386824385261014929705713902764094050717872365737719
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime347344071311996870817768549381607494270435346203492274390107716606780694485765259872820730168873121 : Nat.Prime 347344071311996870817768549381607494270435346203492274390107716606780694485765259872820730168873121 :=
  prime_of_curve_certificate_compact (q := 14333212543837682111335873709568002162471004546686872371342459219573010932811763751109)
    (by decide +kernel) prime14333212543837682111335873709568002162471004546686872371342459219573010932811763751109 (by decide +kernel)
    300872152055485835635619668338650844280019384276717071365938046540817596929868508951836642850857227 0
    207682224290368082850122989988145896559033393681105313387311272891755053641469925522059625481238333 342105784543828762934406845097549863456460559184106101327678400168710977409230225580241612239897599
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 : Nat.Prime 17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 :=
  prime_of_curve_certificate_compact (q := 35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109)
    (by decide +kernel) prime35626978281217924290701044444108180385882683735549658149658745977294131063069240820883109 (by decide +kernel)
    0 12124756978957691207767237340124832754600147970127037164476059177671590862435949121661766159268785033747
    1576050629112062041242256926168712768006426750852086185071558744671400097935561229404217608304034895423 13330129395249426462193106484746371899234768562137408811304280041686327465447446558076353901277681952640
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 : Nat.Prime 1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 :=
  prime_of_curve_certificate_compact (q := 17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829)
    (by decide +kernel) prime17789039586061840596266739805180116790166035529157440049427581641956217902571516661189035737007027127829 (by decide +kernel)
    0 1604389805598080358738850941815916309957868438972472713829144165246198654500078360945152529003455909550640
    443509321438130213882586286458345124746809210011444880831024831946471492482675824293206330474210179949524 1578354981531318386723752371744245139341835327345880681462633917259464495047889612156404612775136108217189
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime485877676958818294642270959993848457351121236520893502229100526125430868179819323507388195625042611881603907847 : Nat.Prime 485877676958818294642270959993848457351121236520893502229100526125430868179819323507388195625042611881603907847 :=
  prime_of_curve_certificate_compact (q := 347344071311996870817768549381607494270435346203492274390107716606780694485765259872820730168873121)
    (by decide +kernel) prime347344071311996870817768549381607494270435346203492274390107716606780694485765259872820730168873121 (by decide +kernel)
    485877676958818294642270959993848457351121236520893502229100526125430868179819323507388195625042609528744067335 485877676958818294642270959993848457351121236520893502229100526125430868179819323507388195623652128184497488135
    182680064038373404840320526672880985720809342942421711712075936982114441492607680603472673646914086758629476948 430523329809596837191303916797019562098767380209690755430059705250089722357721415545526660671405660883355161350
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 : Nat.Prime 592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 :=
  prime_of_curve_certificate_compact (q := 1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729)
    (by decide +kernel) prime1654380681503751175452806801881750861485441304211641994831700803635587297406890578917880817670381625806729 (by decide +kernel)
    0 137848714739261332652852272087964690710462581371262162715095048906198418062432143962420999350265144758961043291
    437612667757193700520671392381895916240470004491505136105113177063295720880124746237164241832544052121642663034 527408339538442696009416892480866112575692457066020619550378869174668826878244087061332022881599222696311500360
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441 : Nat.Prime 15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441 :=
  prime_of_curve_certificate_compact (q := 592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957)
    (by decide +kernel) prime592455228995352844694931002242279446259135841775143749719389392301919795158206180781562025467873316644359017957 (by decide +kernel)
    2314275136724662963715625881214609405986593075965930537529958737931039451588180993912853766932184711634865317704 0
    33844809746076340299157528835591891730647277813498329689006938909584218571140754287228332157954350192956704152 12537720464704501011861126296321937077068417501386801906270231869691866988119392478612868490746103208972926689171
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1709398809113174883206714496508677845653622147327002330056801063438674142210755511373035809447850994118241255495307189 : Nat.Prime 1709398809113174883206714496508677845653622147327002330056801063438674142210755511373035809447850994118241255495307189 :=
  prime_of_curve_certificate_with_inverses (q := 485877676958818294642270959993848457351121236520893502229100526125430868179819323507388195625042611881603907847)
    (by decide +kernel) prime485877676958818294642270959993848457351121236520893502229100526125430868179819323507388195625042611881603907847 (by decide +kernel)
    65001711982057095168000 1121504161334635602239883453007608536245541643973541103491294038300873323556565707738559828194702085857743172822036530
    474757616654219332947623431791806715498106902601356728770944700329166126898577380919539002118093411760952016895619562 344748750891396593952220706070546367556919048825464381500085126987243664711303337633641913212103335927597952685044866
    [
      (835640943103399767729948986605803064524226471965536658302711168310040379546564727517667802662736659878320428667899412, 0),
      (236156296431183206452848980149151419139675315450176379642971197089376033824735424886031221889175898261024408901699242, 953831340304287815087179332138355575378910981170827686041357992144991445514892049008305113961376965030564061084263335),
      (1030793803402157504017308798823474639370268437698242540472510272009969313825161384954841991031038092644868246268333209, 473322500998143930267894768847318915000939041598994021578546793379341962088967519329019562050082906493253866845246452),
      (1223609903221306380205513303209632437201218154837819073166992832254275023485621484835819856734824237865392949710059735, 0),
      (561784377963058245154943736931001064176559895883081155780284540943415181979417890704317456233060344356368002541666842, 0),
      (1687100932857940474083635939894215939699526498319260054690493496462901916066311430488910305678912843951454756875785988, 0),
      (1218311282625738720082515564265184867209227876044309390908610832601252294721779282266351831322431480780131445856585908, 0),
      (1180985804011291569396111259022959937674975056154069104071106041638246008255770071282657768493000191779269239394629453, 0),
      (472593030019900724998628418375445550952372945186790004515408588304285439103773917557132511961412444398349565808689502, 1156541995529946053729879168976819140187544869264495763013188832263311992563167308889968807915453549195632442653446543),
      (76999465765078977803804573180012160626491358685045005652174036083865916193429517564194954811208314182717833271321045, 0),
      (1580519985546868161906169511568309776619085183929755856494140746989070235312356706593677789926717700372064930576370924, 0),
      (962381692952329877385391304884525324600655512150551855892808763190252422723559788387157505812822795725626945547055134, 0),
      (566231974651262171759070246867713090007327942659313236594299691117562976794432171478044087350483738262366648001309953, 0),
      (1346216987920428021099771830425176922867905638444688911980371215271788474383744878513462025234464150426081502882522751, 0),
      (1286836029236729054650004242766241047735824431768057176493425160910421997726342820930394785823122602788809275181157483, 572330665212988011824810071955938461833402904641245821967703832379364399721755471524386762115112353529404012412376098),
      (1486128144632016439668249370156521037853505175105113756568447017624710900362709619413339228010023316807262426450219248, 0),
      (184497247410048923034163164331429417711800865660868682716268818505514785665135930388007440101707756329078590840963180, 0),
      (282987389032278543298990825049714156135579269789206165890228267777594324581984397081576851420562159100513849924394361, 239354362141872052825807328258279627649377183101448500405340371555760663318759962039817887374622440944478465374935643),
      (1595818287142265507329992890090050668948041859423429627852004017300896823967730881591912804356937609780134389769675166, 0),
      (1542340471123767496223144707714724183120204997709458264077543349537268827789576988718892365188599106885055533339318, 1177915554132394668273186973803813842574332536674056627407136583831217708455998131986558649827745918407442796684577000),
      (1437768211704815164528547186587551172188396024386019469969299203878510169391443998032510915928452957553934855574927870, 1213358333583576426030298505088487440227503479236300868919427857438828891301456304545089306570611306841177649724567616),
      (956472888140920457735181211064648382316745461971031854248774630564031019754487764796044649522985639612087795583057763, 1179913318487746787018554716893102652837070115419585682860914720763577227629009965233107803592299851972837811552918819),
      (647959758079747405519804630414020524305597481187118156124716650462125114566909489911389768771581673084514377438574554, 0),
      (1011612666630529567460295844198477949573074790694336070317924152775225196432308364622524807431158045894486447464518945, 0),
      (643755803866734434310772031828759737976135538536395883716164947629878701112261102553810741341663550679165270168492888, 1202350368886378065630839552801725453544444020360013121883726018480003915492998900381317377609106555075391878801392417),
      (927309809288409772364850897282688543517928888200727743381884905991115561047104287983880359263515915569925140448891304, 0),
      (78781464391923901735770077618940924223988870619371270406595523626725345853397743757624897182908699296130114503117366, 1355393763887098414598577848844429004669916804532218640195265370834981653118474048371863718558801870810341191745920291),
      (74656872917004861383255761869399772536743489630961091375125131194497234638465249915424850969158636338812713721203447, 214147085221855399999214402082958273372301293042333413915181170358104899725832065626365051150306401997365313221852436),
      (1358341666740885530863145878215427300338376938044453492581204431068488967425858936082048086946364640480035472416612049, 0),
      (1272731282732391748467558584299762929265076822084498917076081960331708467663756661695741873984169931600168948179315939, 0),
      (1143631561844277184391110395175894022726867997404847112553935706418379397625889427647906746723778264509047453646123306, 507809205173132884486941384622863422535981766865462832219009105307832357017253344489051676571799127824039785117650818),
      (225710042947867505227168346884501218178183338368046356190607678804467392732072903037776881437013292650179741012017670, 0),
      (750734618527512247872612132633603965932078857361805719334926410676950441783922340536929788494842372403227651206411730, 0),
      (545924387702447966906648753546755058268825991707371638295159974882216128187183440566807639946190905198458449190453015, 0),
      (762820723950278145565992888074906903232880760753423553551372035312155595210400882206707774661565358788113634888542565, 0),
      (770261182868270295000909686360459547899560567618228859599136125715923226826963738272392984138883465603697314818597909, 0),
      (837622137040627386370356055568725166366044417162078857381090638753786849364377643279153905499662222549290101890115084, 0),
      (661175793834199968934064070521267806800155029287120174393078781728428028921246134692647931162039569328874020429073006, 55090576665738473864027188512091810897481506029383183471596679601649342499502142318156003484417861908037303362740892),
      (1165505827007448880138291932332769740234361225303479616478254879838136028155285419857038102189258699521454856401514797, 0),
      (444593788960442143113547998145609991149183556109953609585323308544434669405847045739836958115973149874434080763222574, 0),
      (240210253114897074737213399255972745389925167417812313347045898780498087272050242703676061849333218149236788380453263, 0),
      (1623798317078236241392296361247340551469828570854395510500487021895787818739030203809185359957215890517416583695648875, 0),
      (163714819018118307014750863733195812330111482082284623838972657165757059038626221791871759053892653695698103790486875, 0),
      (1437799657061139183237645144226614083456987219947349689829836860047531710661514646331400563859815585355605848296082934, 1011807491653224117679233374484994592968244261059602140841060688129145689662828013792729860169842106327315380002918115),
      (1418824434953144232956488062694572645200472651974692379118064520297779848920282011423611570596140992711663706463273064, 0),
      (1651502438394538578425947483517215945730861873539447496231151174534755031761206767654397585545915167452480966901436425, 631947742060521806774578127420540895894354684719747909827955697900799696983750525792538143513447214216033177494519778),
      (1190875818395293426413425533506393228934430652703035738162937094795519495921742688421252937698566479418148668194014904, 1629353421389863925319127051895517325525704004675131653062679047233106706329035547798318943369366748673208490826292144),
      (34207836465282101840025402310635263928593626990085091175513872199269277836877565359969661228915734407683557127165220, 0),
      (1178933633021081072823719111878644390737002397952092899604471804297246675233839966462789494358419329804207237711584300, 0),
      (919042264543082313532505395712277141354219861258601646641996425178425859139791502822047075843183078406134971589058712, 0),
      (1188389907437846126757822715773587110516859778679897601640372504307703047982002612946565062058450407762407405036554514, 1319160322262587759998273921074868257793719175475200699144379772421847487403986276245845504782082943244088680600366545),
      (710830745024189573474258732955199328090571184234157483543084843802587078852392617860930646055755819391836938237456935, 1492940396133642517538208828581841292427383226286427175712822712833699884290595623747974136424470828326672309586699389),
      (1530869242810990726182324310714244792221377435447957563956607433591698859346933951442593333177106233464845151510579179, 670977558707153121757833862778320478387510426552728419446238026720655852135236293610499801848296315245303860059668210),
      (1016588941234105557632447177661930517275467038505512570540681960907728100917610156431483110695620622634234026846574854, 0),
      (1119340501416986634151328866903909151445020596863761219144884319322295090855031899935785352198906419190527589406943639, 0),
      (440213732332493567247922485603538248694851380953743953213894001606286535799416650446896687214690644067271437930061179, 0),
      (1565511485691662940072872305223251901576532192886816299221248738115897903974037726545623427489962579199775350124356956, 1372424827731984756721654551968090137935414646838507291199276974570906112170727840736720751583043419377411215989105670),
      (1098586675151304583657718492628603524247071479255808211741590014016867245797050646464667054260293797288594179384755814, 0),
      (918787100478678817444826765771260895299194549874512063374352783987175165729180348284281959936454490748383025774930228, 0),
      (679446553451185986968386750467151923690742671381858238840932029034541746600460867570691534285827079416525052031673975, 584611001773800879984643058686804824092689264794224726658386426769187849844804392886815140388052570616864942009524300),
      (823533595942024355178212510023139456521537018263417783342387150658401649287419453575652108800542772373976737042627749, 1335255084712891796640766607915703722418424619730763045938587760796023046062319435295510061103469982515051987579255066),
      (127643458901792534637177695122698027854718594448011672335968750260386057806502064588922893178097296477254341425997221, 1375111583014375054584417200698990487086988088175277838264347088921745560721895099760708274183124209091309456293217267),
      (382836975583010941977368000343675278775807330344801323530781951622074803756857307626265043845375118273414449223829000, 0),
      (1621600450870792781066932698662237735501419395694133365871233804988458294765155329843367118477770367895861722009571629, 0),
      (858062399707034506532039983780347332235640125972420547197614722431036445698033021166940006034441494831131984383649161, 165789134265113927013636171359208396804157812015309483788375994217414712359470764404633090981606156655270390865016871),
      (596497447856121978728259067233287197998494097597672506628965823655402421025448419816849615021391502441983223148735938, 614323236073143420283483439890184189668798436024961951973032364174257011965131987563258750987424410145972619576625461),
      (1368078508608440110872567293192675071121229188472232841611523374916632455059276085203261008273517821217593743035189944, 0),
      (122079635662814545256701393363320254558439399022884970018226346199987059234061775133160648360289855503146784075127640, 568442267829160584455925172393155307935256347488685220079695032236014656128979833274757438535302491253580512960883822),
      (594718129441234579320196428453092249064829275490587322111518693134730894491195748883441661799180093449951796460810809, 0),
      (528513981411984034239934395221305913124139136543865826729571517701969446865486130762880809520365397610254180764364827, 971598331680538833215290849901205943887533604618654993218299890991144446187414053731488107287180408084225660883689330),
      (326908688938083203015072192142847250035717077550779599705387660105751810098502266230196378159402722221377273093275138, 0),
      (1420511501963032833108782376825175329233450767037994125066128461603827468180568824964346138221940499340005588990107042, 1488266080228723554880049843232127065079716807684608724964866198147220219397931803256939573767572211076758460419450216),
      (601465131393932040953536359346585002201517829068041801072174242565636516541822156542140089588107633694791797881499784, 1015356206264428026346651497646101398141599071491715886385869458120324203724115435448576934776415997239789936525014870),
      (72236382501355444167635713960047837962866926507636785165859863874371799538669010830310357969074210528677015467431933, 404278995323853203471699544447668070119654262724468316792765726544444880729317745589334100790357449691864021723753057),
      (168555647409028671860829803188069122095597396339572892853833941289752704991395163528024593187085252065527818391889399, 478969327849458248961528719652598754822592306621291766362148329222111672899262999540900684958692576593754987734234446),
      (1259934110029480898198841724831247439011004563789533665767605157029564576069472633788552127359973722584141345249776290, 0),
      (187983835677409232931589401855949409741637379133161819064911705212362528358239104072531123151040561032699685283297938, 0),
      (954983833233748385716485356464342600175039746133836775502879644612376985501063594759084480964013397390120736273690691, 1284634990029888496539321369770589792428428892277877107283527710722947341057566472165227998147982032352114233540360543),
      (1128017421291112237431541082771860154365095904401609993251739723945808876646125651806395333998658988051693490054297466, 98758737538276524450260753913895435709014778132331040922690000835613046942863161333275668258699097139273176522420712),
      (1375327292290889608100485957313369286164497178662721744526444952734701230977389150785324926276847736051508776616562941, 0),
      (1560898434749402932021319471794988756592144533726448476305355882541428778477135933040727131874718116454461333298817465, 0),
      (288737595504467119428973262336544469487988255942591204279204335749725826578437132119992616254475523020330997313138842, 0),
      (1085888256116329020218080979771935831466989749357014431258419947218714557311303898156385544683025868524602962755190040, 0),
      (860772076816917273654747709820305686769943729500605599771024044746490841735056444153602983602714365560264142269624120, 0),
      (758497574579028444264988722334467188015492172982937626787579628349999057446646413058406345853628720956582809396983924, 0),
      (110832258942131137797193266404319749188572226887575644095060336177291075994751149711133300540555510486092024797619349, 286565597368684298452134425996425859507919262234782021340126825728352794441285285340239165885204830792041963336402377),
      (921073614928340294058378648228761351208993444393042808974648384431772339788553619087211054849763524835368982331700819, 0),
      (233684088415859156257729933542240654248026338948062012738291331003975182798438546706712602877224657325308241096037458, 864748858700065448072592739059266492919892635285802796327627540227023369067516895505227056414659621462155393121868048),
      (1426787447203008012486706545006531124007911377745054235740911505114322346448292014840509787570426085333942333522664297, 790112202483188834723328689744889751673340642786516252491801944517949080666645427009534042206389032030617365555917965),
      (1548967190481883616865892772030485672074957364302518974177406205796922590467874719541026313520257965416773464992914584, 649261007144297533797567717661165009247630277386763945490108191881598459348713457232822796144157945429459016322412261),
      (90069435478823593155513905484126732975831165684959567461246979398455759349904567831534819079006746933258897311426306, 0),
      (879647734510296644549002607458223917973754440633742603222190704665501617367101012472180527450014819218532509573402657, 0),
      (40207944489449745764256556681895759571791128142381838992105705958373648573357241481758534221724494101510692741480979, 457253040278912932370213395924252276210749532378810269927409905357021159479992053334990451166514567136761501552631199),
      (1532917756559698556401841146310676615256997168271019909007596258891976853797675196033386574878600459996050275436456452, 309493884479612143239085437033596857592022192067004664475848882403335541667502751962667720033450701633336339866104646),
      (1468655923658784433414575772624923078393623465973934281814945157633431240873667956394910317974964113899791160373573739, 1309510118147596424366108313378844882201038188991421428782157948469293286664962228756616454495733297448654784886705239),
      (133853488975211123508268015723889938943105296359079012580485825622553951200407663128635446580675957916222011030376999, 0),
      (567775135931572325835321475640941143514181476352611217569446757239574614392921098964512862492668291611957447155507561, 0),
      (615334209874124919229873632375289940128203168463607638972372080353217779507194042415049690934897777784881068464648297, 0),
      (85450735378010672784571842324523324444402834297550242754567575109053316745747430210905317643388554084770049184254216, 806840886555624415485003526267336721446717687371781359987670356753867695820724762901248330960987309486247441054996367),
      (268444981460461138062080103598355885661779764707022088807748922288921121668820357676615632654004963743300645560173352, 187328214765602923247206015629136553974795700540952688637720544276695417201818599027553669084375376157779897578241446),
      (806618172184168109999805254374017786208406822484729777152831108509790280242866684189494441607633526658100912606366185, 1392452320146206459900009653674501403241209653421724631574140776598831245268749422407919971372455938040260899709630117),
      (259253306304656714915301721222513689276355779256936974746950135650502637926386748581900701168611161848781176911147233, 0),
      (469204515857186507649028996933034325421720508742635002253570501471961362085889185552339613696730663365739562373225641, 306917522648603817356950046522659141717105313547909119173561977158180288976955249651530407794126222579456400580098625),
      (1625314721479639927808434297839338948014111005214134013848098174879581745342010406287568364507602515267262015554579558, 1301255780625199973688052275159977150407824851887065428522763038463913376856236588299166117438381981382856853855442180),
      (338790525077996708153982774297333256107372051245727110676631539404195286232855690186348753126676174400252702577662624, 528137166927224195030448477702317837580742608234612883343677583135259652541862833125938911623360648379762325760191065),
      (301975810735135028426531980830679884852713562509519549023803314352013924611953231859295558927907532791968198393978245, 126844918648691042610043270886399066368383530216065255967629573220212874357913768691438588615074294089453177385493319),
      (255321404096422018358578483503061797801706079986226149851451877085658116515310995599168720004114181630481987831733004, 984248422350737213848606197268680431933738150899146759814031681237874965745792627868198870874670338232860778288967529),
      (390650651698228179168606396860428027470441421873865505420330224018893457061465773152572531661587811429261964382214707, 264782697548520634351182426703628904109577462930065914878886371923258027704727638837123316191010154659531143102293372),
      (145308714188527380522420964280739564580808694106543373248997066600937353151106175461895870710339223448973962605706902, 1649272433399092941432302864894959970296593921704350837494072787924764008463497760594678509324571610535163651039184215),
      (1681985117237915767991449854332568279275061379078625309014640010954078808965469013486617867656823133872516124660772144, 1300201963019341619477300806066608449741922621882864893039819224370143585661072946971552616364117376482815201831836130),
      (1656848170468677184767725312809137981895402662460252902837336256653930561809071261017650712084453195058684650774748633, 0),
      (1624095956261394270134214185389362862534467981129836397556839798636829977085608084069514424716533834809106435658071343, 0),
      (842265748660066267008039429625835796482097553615971908198876480966669163245935341651514969010529578639183849875616184, 0),
      (1671802502958648476370654534064480843820677601564631806577678877371720135182411288518240757209245615122908169309857403, 443720994085174103734814400614764243733335818475259608915278337318058308038269419084857601317341548954056319122115712),
      (15657863450476755043406757114362719371632408814016169047540721810557760267711829558386943980552065672424997620662379, 1615351795660144622604542463061337381124493104473236907462282341599085257830381556056204871273017844113007997766558225),
      (949892889038071205442246110793995658339879372190950828332449332705119619398138441495914349838079888545778322361838731, 1601754646539583640390014157559882392107486643040301884212954832237506001675394782634917557847684637746436896299608174),
      (762001112347677677290230425283506418487279462952896381333718969144867410890142974806638933481846064731270067142345485, 1079220377656300783193512447893300558583887038437876573723803053145531688136664114055394487283093793644844759281497881),
      (455382188209136848816215930774573940271692174261868094100485434047236248808131615847195996227447421144434359385313444, 453180407067765391287932722130106185210458058278666341109503518017326260122529734132928652112458718959991801095279055),
      (611599344275322309459894778808517111871690474847594570234628648658163982977385257906003505000378425115248758228424447, 1179672231130225821563257624277141957840304646299333414975215161373725046713000220534562278293060794055233674426989223),
      (1328979243031912051166142784529947780101776976370500977530987747047103982364207048417559750182841104353074255450632878, 0),
      (1338664098195196157677255563616295339627623781598338256101577767587123319932347175002535772200454752154492460318912488, 898761816660086972814294961305734673464721795185892854946550928052428253238138102816918978714301480652970165923668613),
      (1191096963464653861844343743043148582435860719707280258530244289006755503365616862194388301522800660260561967892540768, 0),
      (131433579090346257614966486187953475272432741944852329976386706612732988669216289697544293731275929847662803200042662, 0),
      (307383302656289969021879466454144179916181499206846690022849395169520012592997190766854559432963558600851570217708432, 0),
      (1319159070713416251917343079953093350824771180072589096466259783308827621548663783206604633297845923443815640179889474, 864685632044886575780467302441904287021476613485498440952505341011041667377492092625466442729119269127607056688438839),
      (533030042370709198719350148854774834718699408930352613395496935902820269734515502817359550838639223220038948727193334, 693275675796994237183833490188422742655983791904481888575383424403758584051916555140784990294649319505569339214151238),
      (1240363658442353843737863733573889500184596215001548731668160129289300124429830567936862438333187426624971816621139836, 1283895235935883762807794524567279090670289447354586306716520941510780563796534112923958700175665672768367826962683715),
      (526084771182572909498973805104403818064062487805941292481382352022561330948507291388029355126284607801050368425998001, 445026914804673115676562626386924252032448262572772144278897168831789903162443788881707139378387687818030886820745466),
      (727274196178383136454592298747122858985497697902127115663562687877155338349634199143411761943709386589633738029411922, 601928993676116554495540122759244427395059128847528979977974900908063395224445264119015645750486184952016274259377603),
      (1659868851562348958103990346468826291659970415898901529421551327370849682005829561444915705329551040785134922174397163, 1171547865880934063208111851995617462047686142381516493942884709929185593239769773224969551971737394888166101811368686),
      (1015704797035071619814531580042871970300338082173594636658326954886651458880497490137136430692957105118050107004250635, 143491417862482957446776764867754862663162987736111352050606614102217998898435578546855654841888105650908240431354454),
      (27255844109548369508082683783726589731585603524919736091487291156521247513729547194577565529194516680862110453305487, 0),
      (1377222030263922844720996840590356637488434635117115412967503412544691840842223019150134588360150365490069712285726758, 1203397545665628959574024005465036848381505396460651178937620534746888257281076632406713178590933483460033839982744124),
      (198156949301717558919935536885347441677480497631166242513291670260406662164635975730999951123055010446137930692928957, 893658021088643060655512384747501301270328311348973209335403524227873600125878134366233991719407233405749674652502906),
      (1528694531781758863166620232042452434384126936276206467143161224890279846527003154008427847022463548043180801320666823, 0),
      (818509906059762253786423057743106198085770868720605461482150264810795126117537711365417923877137656283341921437584902, 0),
      (1202557246465841200265523751356441924493500367574933924975026036424447004039453780236373586520609499986841160359518941, 852702550849056807671073140568424852323056304526971460704518786258332018280241684329769270242673304674908733784792568),
      (1298082393358598810489404922872923186015099728041615124444810197567099954896008917372600171335565879700413629353377726, 149900230050506490629965146630836202526943796137976037513771825775871583514329242597373662919038510191539893713297752),
      (75686638682290480649807832071126302409077577234337563354683238958482816203527250882160682379732892950127911485956738, 45082211793966517963957898397419888407646354835157134596636640351818496517943699807175830456901029866276444938370335),
      (208923475893109288613843435783278052069589762797574775497179906136126360458801093367636852477517432190240911850956546, 1137570093637092968904350298673824984674497399032827931331110144502595033880469384508682010002978197477619520053278348),
      (1367504706302752883046806155286117145854300399316440299525702136944145872550768345164679010353192782691652786397525511, 0),
      (377224375376825527380536260865261326681136037045286946546547185583186021853240848583044243224574983996649109753605022, 0),
      (996849297727808226775070839753806016531565555519566432670533826825102095915945995055807374250968428791475511992317613, 459349659123269398819104308660544590118546786362053887125711868612765907388835398943725128566256939081490652017071906),
      (1668820739729567316978240879447266073066353074844987731288606681325246821134635238783443099406987355888404280598477176, 0),
      (1398723809888646710039023274622746162897435167743865597856614119005348294732536185140032254964188097273985232558816410, 99570241229945055398377338892210525695733230991818933591751122863767325070605640945967018270051909547765373388787752),
      (1259659009747441048622997680253865845578361487417443668861538091841284303062715826803561617388840243293300031644756187, 1413750794354644077614096356116977695754954830901309144047017555910277294040063856866777741292803113334040338477758115),
      (1415408013129502101266324389303359316793969764888475052033187651936700024208566983712861074547363994916554724785064423, 0),
      (1359188375268197153159869224569273858010188413011984478673536170537126507882446936350044856831625291487654002051004735, 1657640907380049660171904383824599685957460037077880586068787746047847948155854908162904385513418706215659569116886372),
      (1031089412428339301887655340090856096580358403921102076854020108348385696888609145287456366257040160978678585520518750, 0),
      (1001120708113603919639329785659736778001900273453151474057564022866236124303425734224343818864130804194216996509582801, 92081577923712356452322795086791704272195479237775826317954303447889851074006362272079087495135176506735360508202884),
      (537263274941889748939506027049804327682155321098649558005177737366273403687835467039475703318932012841445988304029593, 1292120917320340668596485853321811213059176606108201183163607039756578383519950385762744167520576302535905986271553814),
      (410402070237709895129181353838421024426129181070576402192554470238037516377286953110553575575448879801618289285319160, 0),
      (1275260119995943523790223409464209809657055969545291031619732510621375746334647172281381046113376035365276219863007001, 0),
      (754482714047537301141339509685595078617958131319070604201027934510647793276544639527453758856102765334042412379702459, 1674544801317007874384250738333857758134179402453794730749347150877790261498846768811089303144438990807057989115457666),
      (526785653116340470330487620600920209621947218647061566057554655762622856546087651157962343231540865201509993765811297, 0),
      (265443271460046962031161172251002622135939969389734187379809797105086813040746512606091845563158158375214787185886918, 0),
      (439404969174744822519665791561343369504695030518810648894152269384786372697342127568872500073465915067503239047197234, 0),
      (531223844784436267742270377123655873194190831676924508779515707006076547360672853079868244184082032515373714083648542, 0),
      (585611791838045127899975913464374244218067503746035775264962492865252457261225271206947376336910187885653025524924290, 1160108879191817240046156503973060569364840085522015841566691499189457056692388601378042545099881923227013246800133776),
      (72263474206694436078928112479969880049262543042167689880392894240263528555621591625999964819492350761308902326869067, 0),
      (77014251653316208347358889226542225464285540996747870432175020438597254262204978437183321568103161479292683331788008, 0),
      (379851316329614689823365144518842304662520569706214323674066428328754899924730069223122851775935472324573827103507532, 366018477808569306416294987090611189540893227321034155445340744539733969622142516999382971579433847976099662478972019),
      (1381862752836629169712570664311455499799690641949773742036166579293304323038354043859395806578843049978623964064227098, 0),
      (45677412804051982660387406520839352954823023326984401829638245410584461453457593222888448691985985926499503322216107, 0),
      (145574416449551390042844847533996862269474213377313107896498317455942522726053618585373901547525170225852712586149474, 1442928765731393756913417247627307685562603873441052300651797464180246323111438612365292878749210798823606262251679043),
      (30669284623461206134470047351134549148275664578061497741903891015670079317819577340238748480213981643801975674267345, 0),
      (745873222248045843806449132790773694720745152356313040049338706783292342835649537472920359482314757082488311602483640, 32642202858060080261848925174412286313583686900311599184832996745778817041436673667011534262870135508135064990085547),
      (300248536289267358614046570873118473692580023164491724716212794418311978745570162466538226824271855610307674876129726, 0),
      (1148532037624797418142048905570374205418441633534743085008827840545052627858001825803770474958105233728834790809537859, 326457793224448406661655233170366641191633497174302538440552078260917405835183320340324032487807295045359940836504007),
      (1063047457425567453031042560616662973550363760785173913254494901088312404512832731787409834426674009031212628490304268, 0),
      (70536470312992931636224561654570091781140994724662108653770713503622693815565928096807923639862312662786043883739904, 1548389311448005818923094652416450691360018795908328642074068013963631928594809752474195176913071440673077676407177285),
      (1651097170968712321506291775770147028291683716094433179026192261830877514652576516893441516794633023657727673699624370, 877370398485150692671797487726733813383057088617426239515169342293016788782297093577900779099971997417885004910908270),
      (461841635161057381182724029681452526237854173872782625432506309827327010676983257201542136181155765354306262287086809, 1573221987024332165045119809155778569986581995516092572172993656977644539643574231134322918170498307641430726557884756),
      (556381747851385277110042205086064806074085996471219662614968005228285894137482534908781180580731591776499126779489398, 836352099015666379948227835659525841802031044928094854978157981314571260353698142364503079231780580437838322498378842),
      (952367084347434175649428952714637497584454736802496557337423581033716428690271509322955387291433028179133733395586491, 648826264340622828052800130262272645038248711892154722173746387236896909115269637515159098095137281383432257883825667),
      (431880579664150502784865020911527394828552987190169740170576143079893582616161524338354926169932242013728678137012167, 0),
      (1040186074423239003982559106512411966021497740837254349405789541696075143357640920601780991323679877904442346296943782, 0),
      (761365861118123448252802195855188127572517109319064620670194861502985346899391029806211268508887344923463745996491757, 1296839101758829156737044738894639265590523867751224907698658431337045987005711740104900805516688354926806800168037424),
      (976395159920539604671964338475641862043147040644279165071487003921897490486114898844768197025962884577114460137959858, 493465160731209380045471353669749147088128747971003026501995363024370359179895514424487119564768207572781918719915459),
      (1325123309600294609690539545091154975036890863540820573830062205152034976524855178509428784020626582872190801395993443, 0),
      (441412965407492504963313029058355097729851662164011072102812271618535927966216134660570335108462023593104616091852533, 343732728269568582738180866522092817394338519415967877655892989932333861204584248631021857514289680053998401033467281),
      (1038091633888159855517249206137358930627502726213705203809547497916376123951655897391675533745844259176039800197889074, 0),
      (1420699969648601262594361962794971377260500539756439493657586402626790907156292255409092728853695633667944369295748718, 1111968764253356756255272484281165731960377502629516182599330711528731888476137241104367236219681923118035516757893793),
      (1096459962171200938109399923850917960977888738283470392238966524246615280140860878903076549167175810177666822131900264, 0),
      (568744905479747428927327050278536551735342948042340842293264949780396869652344358117707339078966311242743512018642021, 0),
      (1345226449176235422054048633179712375815777757678207242232495262275991882298852788448709539917277024063047655947967351, 746657596535473757223202188907599958509576663501834377387515311549373663735496615641739624349022250056122318091018335),
      (917276973348678365344613272729900123689868311160066609544026817622549109411718679570461207809529942393073232465532501, 587608340186238312099977394846959853468778504639472369545217286594998440641239823603974411691582913531870872452769435),
      (485311173492786529845820078378634358249407449411846461811277093728804879100870098687512650377943899720573134095755988, 0),
      (1429985922738388069735459663145418368578776593238997791546406070562840675883134801616983728081366109879146236781516579, 1327448198616679055307084697996828514145892352295613635783495530349147240859452078396405390255010481003831364998499917),
      (903283043432527667657619826941621356012110552656184407384911820006529989289857895260592015564032044931784745053794625, 0),
      (587809059108179619329185735171456343902687116600392313993231560028153617593844482006011910829871540761784287114073131, 0),
      (1341131841972584599525773025657369043994387122973896605743287020629781230354828638287843874601622177277077952341474281, 374713896028704042872448709627557135051741653518494076014475609030807790527900702224846139777844094650499157863336826),
      (1157409024041176443173479545047425890975092198250644939969166830036227052985800983402231745511890646117589168687260903, 1293576278797164971955376440307599297593279159387150068796161445095748492154576275738820862730276795116066673880357972),
      (122617802733337270479884814577997413727368875669729414722543427082359849465864198575143991273766289706845645698415611, 1341555161887072934770132227193600527163986054231732171052291122502562825402885092945178819877559233470012953712050910),
      (1592938700437772228233401064901582339016093840113589782075390587498867351246884318065338181541509077489793158342828479, 1698431740979551031741753060075945575979264873996799417457307873430911082567393170823058659586266965947591677826705402),
      (463856438786921117925668123035277904546992973652418277969919181969987838475036763623638087781279327552282811517028543, 168390019869407581779624682423846666697983690038963290157369048898202560313152240189671304081430840996247487009344182),
      (1539244979145907142570161561710632495194597087505324098916767896742378869080420322204427073551717283086163809636331672, 0),
      (537403245064773958639679162390980160305413507268488837842750279552449175622461843118145072567746032702876067893892278, 255009419418632282164789263184856189493458140580398637707255720404656446407920638140043129317467871571297391559346084),
      (82472955587422065259305131030206426218856361083795101182207326318127746574146530955465740659509096534708876351026693, 876482646921185014226658469847959908133102638715417064827499202752441464931468543493015353412620897444299134891471205),
      (948627769830496074556977691812360634877898963151061901046487623103641352714386870787609922043384367707717900880447355, 1638100944896224251410570811826939526643134094643813369348262728275424345987694212929635621257299125975780398310114491),
      (147879659105556580672307945708486905180642773655307063440872617026859243248758307359383415138918633114917054194536512, 0),
      (1282048258584011602037215058243802606701364760408037513153839916228970553959265489239737178844662010657553599817032800, 950523965916014940519892362948014354960977931319164588418589340948882396017048818171691528717789300786850206039747561),
      (1213034390522869242512728269235890163814710739687364376354460416603526869218165852663401180544656770873353531138488092, 0),
      (1560394370597817906847871781262763554934269256156628608400758560509189707630617318539110917277674779952021873670465768, 217677472143604343034908622094683581573016655544570446314983026319018301276756837343316964492702112848469812302607908),
      (1568554042729243967151657024123625001333948815297199902839805027572047028495549319050574062289647625396609501493938422, 0),
      (180128336040315160220260458704832943960658854552706893198035903507693219660199031870519154321679515339435175218525699, 0),
      (33874823181855178319285998041552385920146869916026180890407118063771698598088751486885137128911922086934486822990774, 281066855388344146640145071074728814569799590625627287719067247403206045815165223921294423887827509393599935991553022),
      (1321918656071709883930362664332763263279036507993187643037121290695203279017701328876322965650557278557130321713102070, 0),
      (1429783375458916923854042737538642325633701783086492674974967083064421805851333302409685173792016403357367873085736756, 0),
      (904242765283229300777282801890378303618283138105545070049720964473244231090207073506571662848765208478138490921602514, 309064933147336767185783604738001585125996822378065437407785902523481902725774229562491407918951612210818884281339227),
      (1630910044995269004298305600556486625539666449440151351948857386447759695673701382181119978204939001384724613013452443, 0),
      (948877048357957190268461190722047747319094516415134976891325089385227020240410994400656176334003595948703176565067035, 172297172120269172051959022735633181182532297321853526656488792513212254019750144236387728331392050678905064907664481),
      (937840711940509715394386827082086017320089117326107565578784417382191222363474436763783134985399068004368645788407055, 295761645809443839733779773168296123977341317622243654238248161651433941412730231169306517827349979298973357713889478),
      (953450302279942673291847759585195449324582215979727231066885274225462128413180304881148194361626223568243741351020436, 0),
      (1559630806026427695553079149394959342636646587327926478621212755366526239166933459885293475796454101698774733235902763, 0),
      (990383331872644776742572734839751772696477600909397146626035019459522106896279692421163300834619435697537265318046807, 0),
      (24215449201581058507695792511723448055866269481971189759278845865413717525057899908603606918679621931237127812363509, 991647666654812935323175745571650203972814382188607062445712418665458246682307228254167158853290339874944262632286170),
      (82236501481016513017736872333139996215754149394884593394820386896047984253473097214287086310487621007398788612413892, 0),
      (194548849598349110070719522580390576463650380126455252442261522695898709127542446665651871680467292121858271563851147, 721080303066570971925506870399833164516908070613812636756874970876969528974921067620005910355922436036723390622095977),
      (454443820149903356388331480796114908099797774448754225839023894778832760948979251203510077535964385600694395941011488, 0),
      (59975459457566551506970437105513925594625182396032552834561706288537281057522432624243083890933792842376400955590701, 782473433731567516964826513957166479983653813361219491966092859212973150633545516090090625600031913755768834485202636),
      (873070837356057098359409269732446783658660607993313417315711888681982045373988120009262548146343298179281757316374645, 0),
      (19850323057841288855553700140990193761019557383634612030053494648472753494683439569741534121252507181573953628953683, 133459612490242505793612996066711788845584589656680206637063324094603788110014118728335415356018034397110668397922224),
      (1347055273539684965943573585267788550499082885880928686033510375308371747787883708107025773743071174717087613589730223, 0),
      (1431952410282989136227044876078124627869850297407491589603396934557760594149811180046010678781699839544260062800406079, 0),
      (1690407063786672092029998893736587803438236645017246045675456594913855164056837839459477065761023832314464042122438502, 0),
      (932995706299528046482066681587949888091471896718229546219663288113473966847968008118768207266476905596704565405058490, 0),
      (1343906093949913884092709911953239998287489081920560039955613537519526457962927846713821996424947359332253646758982379, 0),
      (1342337883204493544555161813081077417177957225180400854991926014147217281699140254730409683374972623055231361816774723, 0),
      (258291497544089766277085523591564574382018551068548872062206780020068064647142831937418938154603559155644836192423253, 1626908507344108543035886174611557635159370178451062838398150685726904429104468086632875265199399965667317291999374932),
      (142569694162254104455125954343025293784747596599133596183510672793018326672495456302550567895020238165002041371514585, 0),
      (1652044595180020224102197631739345975371704253663414130132515158048794903007085208720567058504720849697909763129328697, 0),
      (281215116780947391717113147389280264498462669282308303790351689332726035262448770089122735364418382288659457565028162, 639214379959911493696429325033671320301680282009604328075811857370230899232495107316126150100122953520564275171389546),
      (255258099368837995518964422857130407129497606204171351798206384467248862775146242145683543790266232904223864130426664, 747185384485123659602900732666616849468068664449036619710032907793130622935395912200283355033754121468116595832282515),
      (729711552318516718218865434734415952917658200563279305123720627439478341628505409369141078228059798417450343534546821, 1596278629259395745716671350085727028775561329125970079857211200104933196305962069008616221643543253409132352790931850),
      (738189398920031548197971996254240510316466626933170174698416589917625531715962219273290476931324516517557664401070817, 0),
      (60456420365318960341369786592234420938481367831063196706529168950724332308793105612716582175238853407689612234907585, 1665323826344325113684577098452734813968605330710986081944622614887969903504665421575806997923661119661445158485709182),
      (713784262656521170823217521980472740961086764677562713708911568476919040322307593112506570386828214655326551806219750, 0),
      (246033953874694483502280192372488645188256648593955920925278281644446229224311118177680206354581183574638031075403957, 1497620465963560644211087410067016744383720388574388587367363960811879196354174388445727359255064829583704132740906894),
      (1701178890940024480422317620972223649131864210620249019291119464455009069627499916268993864732656535187082058610454632, 591378053376355868342026041418076425803631290725506085335583640288501020427626031131792917880796537331589413757103318),
      (1262794154555300763354395535898138903470316856800895331260578268171841203759417552730905524052814185802675109352008294, 1020054661372704774659453401770730911694441553739254120393811524043188613153819717028352020809566379681157161590785511),
      (1229398528244247998892816723665231154156104354042000744511449161387903998591657504249430724420043266991761974321589359, 196351970708910009164061933279927877040541319248625286826298621888827112589216146691831127907610605626555966925754891),
      (1592789805068747210765093910498985882322956824227639596343587220747688373636194566470560410550643284712309817071647003, 0),
      (1450146058291097525168132835723716350043394839268061023492490400754862373412151158317878237474403351159272335724653209, 45651322126519637860541815323845994738156012380717598124925056502032639320665914397102439253902934727502911566501067),
      (1532003688086069658449577952787121106763113674415087661177067035433092906725863369675665605140867735288033531592119438, 1581126125314369129156877426898001552709798421499330853934145432513824360937010504702044038593821954148319872200822416),
      (15055845941194499932930398377707354675133871557339250537911168791587950958870208398760511567708172185276486227606273, 340474642478810479478213525665779534329044541709752087458842233409168571075870253258118567275611268937525721994105495),
      (589414509077644842228452786871886193722165336528504789096137093981031261476562477210569471959591011055486946167345081, 651772652792779568290371524383849155209996416586557122706990568863531732933805938591134479442141855317399278946448366),
      (914300041273756655828039259570599819206427860045662319904718914962874030721572158425482221294969522065125609552120488, 0),
      (1480012044875541665893553829264770938685022197369879719115217556980307136585015679701073719975997666988792688230540924, 944977791167183682529159069934776609264047207316544401586116659853335496648011560820959898639649479515555433459523933),
      (236421829048075734334084528289736231032763909909160091495194685155980096565613944484255980235113233688637298848502554, 1523574655805415885921181082519279147472720033845928686980206354439710367562448539951374832566723376062545596462903511),
      (995630522153305544332087576367340080111363125779476673993568297082597732776332146436295719673159455940243786503927866, 270143892350051434638548053762426148393971459484803764598757587584863721881149146710424434438558773933253529195095194),
      (485225256515304792254274216981454015539256145021207348733440120512740386657759329478454672650266148244811466796146330, 1435997260576589814462769400424073312372712653642418188096134818950603685500904274748582950174990875556943092722791137),
      (1420335235167515392756757738133209656968744963345632048260137949134312378977552382597611052564889193747588786273341293, 0),
      (667373470463175470973778363857587661106804636992100685134027138050895949646551640485705965573700901115345112124263040, 0),
      (269700267331977429611476150625778939590110267338856175613680272924171605803336344385063816802147100877797727413051355, 0),
      (1431115840068614050233084089904218367923397154736690915987416731573047311553096013434512261466675734374689990688379180, 0),
      (1701363012847651693647180574353645876841520785706043551236860845345674729743784483328620308319556001563062033280919933, 0),
      (160386751483218581005929948979441505198179113742543106420738090929370372843101150163094452250339575173716954377552748, 0),
      (1630446683098783469123204789349666598617090541237214833066120410543057997917442997394415051660717152283152202273195467, 0),
      (1699386241733157300193175936014909714504241200782761975015231900327318758658717065615528567010601771363896588106058076, 329985636905062227113698024026181439356533090137775028867852017162104396898900303289596116944278633583422297805293566),
      (90892040508036291118173815937382838841454077523512980369585218744598016076555731247443985144841223166535690253527834, 0),
      (510004551591415330570590750536491455472384058742377177240659400055702276539133499894946489427821958895810722418256845, 0),
      (416298249653354352091210893563734081323315465261956827718678661523191317395208958083237685592604351586400999681634374, 0),
      (57705574741959096765045216112964960270843299444489223945179399271914150123817956837026964155987330059916276507240800, 1531785444738962882264548776308114307004392052794693201162305243533120586621445088321298029629220168869640591124619224),
      (87555596057524483179641891911504941574004354656922528526642300713408785276006798417601411896482936891103891213850519, 1300021987912631464291175640701536063205552392229298605965573684794798238432374080363728729865460112686608334969201162),
      (819838283439058890643329233404506596155006511627685436436847511515527228781023206167649432107306156660950822096660886, 820028209252956606411554047622962017304318629907370704917969561832106236616255726117298997895158913885319937097068276),
      (1449861250806543081034286185518374092077195192742453851439630576214357768611414779519539486640692309782979675777367322, 0),
      (1122655058939652759923483483389617475762894738574928901817686332762429764648066316793246237593427840333615655321731579, 0),
      (1457164428179130298480081414492645788548234480377288872000898503390196270396076856937182893263182160773808287283104551, 1409189584011427465661843936719708895512296025095188147873010865077547433141343478516043099159221520088452021320071912),
      (1191251964076586246520744152430739390303335597250581013261552132757651048660422057742234954304531314418287367982519039, 0),
      (861928497308628733328793510087760716572606204599966996450570053566412779635048174356297477891254578942234485762340472, 0),
      (1341330300632192954801141519433370294188538704597345488728139627806121582202294826254831564444463997489089662458558867, 0),
      (1469947299088332259874147021956538181144445607267299835649311491785531405823065805522692162111817573663753712814515093, 0),
      (1531944099271901159850340291271509178181539729714321467469558232753615170643924611061687564281534562425480927066201859, 0),
      (715413336859156180969914052032052391672407049250757936480955744854377739819387613099744370109882845414689987615353897, 0),
      (1248421232380466475088680909174250943799981292229217379112831853507717192721393643630769078022803175337195651064243570, 238044321097348902513427504860406367580069630818980551465171998656272545261845514491620869697999834594459036924516799),
      (456891282595493426382992675930868069409261662769305457088079768167606136541686733595120431225974582254639669572635570, 0),
      (744372633459002808370440756429429485318736845385284805632251396382994784183865805261031736436877145632452864431776972, 1428310471290257622227252266463261543896413875729935882554199571572495180686778738756956000154167495133783094011804710),
      (1106631841338229810854931506305996164114065024688444807032235388617595439685974639742458527120338367693054602749889407, 0),
      (559240113036114056492033948296180796526984028029491216760711474793553781097071241438552445806940619972517606083821508, 1088712722250044577648676912316162485374218045088156158356818223446892620890300806257537723421513815009875083995777217),
      (1046232346988551352750413637754040282950587858066407717881488466966800359267648262132459051353309857339844874172474689, 170579113636190036020427304868550591769472554270923828911618602838204316856415632893286668253812581404196447382868624),
      (153991904441082117691115397891676793142198507174226228112867970324870290794952606381313284766122089457655676370925240, 0),
      (307572400291066548520695911011935748934749879097001891678176089890227145801130730067122493473504105319961435009749203, 687178775646543871095936144601909403578722961045532480233900414186985563037876346358917154667906223519499587873932826),
      (1278103390040054586619826798808973655455883978810977678917284805118985896649429987677631943293458900179088070813946768, 0),
      (903057349668434689827430629971151376547111679950058393741868476832378939377481101333185413199462585478975608846983044, 0),
      (630798451461736675565367571271041619225959875442374870424026334490154487985942920548124912921040974423046488974621765, 0),
      (1412745971075982814735324054510212439800897037428264945988274533659038561619065776390080373389287803030564901471623322, 0),
      (1512328917975427058345128734497010716314218025284088997708397595322496296369012122582388317699180325552282158875494268, 0),
      (1313432367857369743829547293003808706423734873144102807175136870101219970302229194940923855085808461273293380492135565, 243452950029993354482780167256358907425051016577710811407603134874910835775647122246839015428407821362173422067661141),
      (1312600890990308354713735235269924967209618710114080270168879718525036566014989286804933027992965933100126847017009483, 460064121715433107634656912826417041540331933333404337375069243587110946162750783532024977525639934718586374999749265),
      (5596808186762645947953764343465616273075855808112159926261063647057503140000208385202022133594564894008815255428108, 702091594225080557368503914960005827431293837451614644713821628353010004321712382207766309616960960008050281900914220),
      (816097035105980282723583339323213472250623367510212769165860666399760109319436923183706495021367234990868829379598573, 0),
      (446970189446974162143101296302541159278732455722838791156993995947033928271296838832034819664501173985159799272388125, 1459133883526694519879149830433115618838793231425469167521881340390880569966476675675563864064133265773682981263151832),
      (1097378412565735436191041545621486519469226712927535894323055261153017557384854811163127889051739626589367921135207567, 1375728324376393657498404645788330141643778182630148498295746156663492775977384264438723756639791827810044208184673284),
      (609895992960988574896481268313037867670359497483694063068046932591624168651466677797119123159592832228658591707241539, 0),
      (838186323963192744368968025378698695091386413644368672146651793146544186766663559102325168991354683199077501169466885, 552552956128792831549292837504398997717771961588391585965103550172575621549799926631694654850595801950054850253642868),
      (1139265282376958423680838878012633831922713345076123987160078286438183891509208027261917846777908630411368753446393207, 0),
      (1229883939998580889452823592494380112545881594363678573545947427094215277180427599663131533925593565330761673781307024, 0),
      (222686226307889770646727948676933512505356653915950469330440957049662865811983796170415177638862390005082573865564641, 1388433645740676935406104336655488061561436463195739919840134413022154937298534519285003282830669418569426887923271527),
      (1445834808328020392379468592733505576484158553510766553142734986185566401349153963029982476772456451890123855536366933, 1293411873558875707910135152689546037021536708063971372211475604013133149034505814990769206114406475092165005365279108),
      (150677610910722187400700145634639621373400867578344958658365833504383058216876917558304723279419667927159107807411751, 386824399816260120172486385737475889247532625755815241362166206086516130003141835578037440277790485177067236266763207),
      (819269818677735669246570666142911237930918172090839922767399648046404531868941257310539967143906230484845591085350660, 0),
      (413612148120175684616006136952582052553226925579950449110057433487504293280158342627568499962656713531603223619453335, 0),
      (1138913444559753355749688702089912758010056465362331443085030099901171375272049525743164543788359762414623845566623658, 832653833497601614031804831457453251739565087369508208784452339868377693678689509817704720780114725873645424335850934),
      (843152004925340358077849995635575221154874024780296975902648107237142217729951087933298512463846563895216696956997146, 0),
      (1435391934161391838638941421031813410633153522940218433863734219686201657627785026677893619551406682961629508888793658, 0),
      (1314316563227411073099692094869986281582642483786486492045020107568452679952822462593042496656550719432478222707845657, 152213697655776897176076556205985638600569856321669387156182207469759533049232663547961910044396434384536906068580948),
      (1132986134786704318640342426821511041354202120618547795856701988454525269234504931961595338824888817651018974239742742, 1678790664077899497673364416338490077147847653750855528888747916356735365648486039932488882614720218940227000862064408),
      (641768480330561426705051267464442277139365363234524972699014173925596179935730315177407585048740530189204669583578744, 0),
      (930386404119699454355536915235199085265813785808984586122912291772352633366825254104279624835211082966237010333202842, 0),
      (1265187163472407721150277861534753577797465461498644032289181149943959541881221592471346064618673222700269310963612867, 1547664780697325586832734779336083655697484509371298874429865381846876523313230892806717960022869321656183245923113235),
      (1331371542860728081426452108968885197363326840020891005908186630296897941377427217135036185102760920327071005772618607, 0),
      (1090063296996142997889437417913204345143177071792289541282210100508960529674611545057999019205379655759939145063181224, 1620889745381720529999095364732497453754942311176755199765146873740519352861009883419368741406316321324467809508933002),
      (1479331558740631964465274480155738127775990611909689197353641864265809077580147039246689542922624235316191455529800155, 0),
      (304012140403755367965217277108534401788326469597674599072572088013397435778403161061873963999548993631529287658739782, 1385609307788281490037089421903520509557727601731228628422386672666217749184625877421427830679652415596696307374817871),
      (482199017189064559662829831023218162325139654329050482229906519344629784478358203586121456085886851647089997769299688, 0),
      (1022403262069130149912214823626169004927050556585338469198158343285881663098911939890038834496053104036658967078083821, 0),
      (969044129935205138747885748918030176753314788692035052359721150218132895935337405425755498850958826860600695638273042, 1044667791611329106648774855990291302549096659378413318912887894161134436813466915941503287126276113168745124279435727),
      (627571208846359651172453725280590045119534607377603117987371189828421479553009867959909955525618296045499379030515483, 780968570298885426985139258965157860424619451896573520802447058037586161317484107694476425582777829231930649094953450),
      (839009270236267306499421520773905343246404518501465980500285055758742798404944976693562617111287198710948274249627625, 0),
      (1076665393378224189217674507431825233451300142120938668482067581729344634827519003330764874141999191017684020390805988, 1146299871756204826029435493635326776208777539705585495186585955798274795498300458720899628964262167480713832207268803),
      (1153043785633535368133478145552281842799434748042413867348711716915203475658988883984563054814104934909991045498809207, 404753729651838986307682314065045452774065390085718170290816327146335511804791861337116308363130343299392772529640592),
      (640611969976250960660505745106417922602926977878117648844006484230362890948002446934411296368112529332475064441762041, 1129903513784657257999896242350260960754450191491973795177844657238306456137060139717385045142665274358200667082193127),
      (1413135399554364374617931314217254559811754519564345274743268115043052056492557527490125235406381854225333227937281498, 1509907685879180283754471192462980249933500369712612235085729356111472785828723147337547892548039784261436722936278700),
      (200636680039915862142642875595901501547757566609880292510632290269205452695031634797891081220832009047095104962958558, 610293445604598195880549692496033759645221501350827800960141044949596303003021177239073170332801963497444742067054478),
      (234653008023967639006471053453707680334626197915504076629819050594981409420069820012841055492034581339483158969452506, 0),
      (1295738834114009761513307151434674290049303559875773256542324986426268614708734544205912770241508230582985414092272770, 0),
      (982267515883501544915405577208417216140604423447571185134355646465749384194425460303574927689516474849705404177889190, 0),
      (787212932475250262084603086073887733422997736423651251844492823167059496857209412667317007269271006206805240800256507, 302282451752253977639640040008376230785307215074524297940472304931577612684177948222496379548634396131404951659660507),
      (289968787253676388821745666110770481591854717147522000941764773587048283737945453970169326678971548522045027965811181, 1679504179814860864309719605178545142394694949790672935715502504309466606394395107226871938936143464845814596369253638),
      (1026632261835386391322439288897296834725874173305990009841686414997681764370231880176082094125061321238139070281114643, 121125102738423448630870154144933785345673050475825486760561230564049366581037187918756636942256647819047921703460367),
      (543599603466195734696064358225866517400080959613464802019352931189607792452364381363863552790969737362208476025675921, 375129456403069472743182885096578288962052456101633706226650317506617862253806622517610446259605891884609385424952599),
      (1232715891794062414767437476803665557846667708385597291281640182122456843086575815944347066982178603098121893642567472, 0),
      (997037339970762963233488970217854108759403632617963487251016783293773664266539125672904846048305428769124681915594335, 1153797751713278398712066972716149981709203181550586434284670372183223510120407559630570566631560883828527035440775885),
      (1391818732633234354151941824312137500108676565902628137619191046405013931098364169827244027181273340816869689623144907, 1347689542573740688203185745839450085216080681481480313141302384453444035270007528489306215057121629480660071866379158),
      (1539527066471333124945233172169978843576963306206603604737727333783911482692737066167401230058442850780681555080055466, 0),
      (211129298425408286696815775933590932795377817243666041262903329998256674497716444586208826719658660496209905165951435, 1145493587986164871948181325776719483505227379673555596121363689713517772487509407667853230091656245547125677718948686),
      (675945875117065289614941910175735734413694190579061399869695780716905267235920303954680708400602838988835045310750406, 0),
      (1246957899237134102444023141196139546268312209455610355289754604479931193715112128187808342525298697890218670097237897, 602304320170044004358306488711293614845260371112572791613175372915324486303149431715384977505758367569870504999355741),
      (1141443168087904391511230123546127703211604905888305411864948526887415323848339030888172737876628577942828708263467511, 1027593799588944928481628199014212687040932414436072749902000960295452293462541069538015107680151161998790791736131070),
      (1221868494906320747750122729498096207109078804625507634672196025466545288740475431000209450713751812905793364109389123, 208960164547453312542238808356317298662302696122414434034114577641692581505814926917839212088466751344505743369928344),
      (38459581428211836287680159548970497407272739002115597638550028026703016655916325367198465151168924082104555963420550, 0),
      (621768362150464520078199353105563007054424067876029056450005202505651981227152317316592311197069432030383121130305613, 822813047942482349448271634897768772548833054320627424278919921894261274076989453711088093485203828756577904510436297),
      (1150852423582167910117847072988636916312322025562622285591321462383258695885692168768918528932545483358677876975574990, 124957196395689792636538005819223391997473727879873626723490751787094174824688499280074652940384867909569401941783859),
      (1191729019647271158157128803509167813304176726766294048866289933698267684380439604150690057810007086637314892304111000, 103577080801278247785580241530417006776189456880102987700284274616185260209586603509154009649314938104762709400655742),
      (182030396485891825011605591375481181223098343045359351356025046072790589568933012139711655453402422946227690067156622, 1593762440410889578336230424893543884797009785402177886215491573510291653790650158013173410516716714798837011341185207),
      (1268004118073700151366134830383898843058237018544516823983126290315505818675026747177994708865694162531784517429425607, 1282678347647848393221954208842333503183118583617339666170542534257997888467874428089106224249428500415038161623333798),
      (529555292937377036099360701981684523418064105208791081005672146642890293707256433793768501222474594885905153411416446, 1704634118365385436455519086485043647237416986418499741115517178957166534893203404601036834396438764216439003176956709),
      (252570368246790275691062883215231334777966581377201152176784205369763479965329261269544373664106131161213243544910825, 644854635126282870771511453567904548852083298667832255683518393583338206835687321381963500630313788568807974861874582),
      (1264977085962424021454956288602238689061076701653258078754125383057091398389129443385350973935234980491175233559953968, 1485703131313211118046289357401227568585278262202642097458058381235366933310240578458503831763288898161930611144557157),
      (1595294760028814140704110161659907561067553857256561320816627026900139117281907121038025160271578190645533691289387547, 1136002775125770589309686975234356557899797001037339095447929860008042692633274265563824107302197355591714385476543596),
      (1284318720355194436905586180565382876670620111578632535374426089028277470645775089969118277371430597583036268956204948, 0),
      (1057738986560303041564328266148372775455551587178135665216440226294007351037526418001121687725664248012887970076748626, 0),
      (388829792217407102791699859127089769968550174654610187964308099069035597456831091467128789120726661480407751408651740, 1632629722139807413691388932122643872084528638646010592487586028031960369977416274318692310217792562412452826914533035),
      (393606842444329188988937151759782414402308448186047241420274768910946260649238816861088030325668800503590241632967807, 0),
      (616496621376349345168538575144742296125000737752895912824291576517769812044241339834619612236056291405439892583341447, 0),
      (566965062577604146485257828769330857687902541079246349783117282627035981920725198108924325138174883765606670331421396, 0),
      (188271733247320903316101652689958381183120395487378198614625951232579655370898164314339469919187782161935047192551848, 1658736653817844008647126791298886918795508378254018805624485236823130658606181617684500821688098181852215424561542246),
      (1677273066155093152240366816429304760824101223985576053029255203570792468564714543057501353656510558357238322507275519, 564525973582192451922982125523559436643577089278304232370216017491502599134861821798580630839205635461131074315794631),
      (1385613614231376116774029388828558556191983572259865765553030130522830226626264440904721506685699139323951733316735428, 1235984194117031314493133965655240673071937261578970508128851828900147210811959490097776380656090722830682897577788360),
      (405582301677607000820462302355415155918032427806620193508254326465434471073770128956915055662956816334241051406356424, 0),
      (1236872287633419144083528350934079192572477529356594662858660333383759835936813061015772017251386603259003944564205078, 147236805930643224304678252984389674978876806730331571693656685197352066403660462394018504619440697109793863091740321),
      (907142078875212673141654434114973348424724276244289636126622471251969624696087732328705156578424228635371802207664910, 17327398975596477573822376260404528475286474790742560262459858195668326003878586959465959825338144188042155302508614),
      (308317022265933165561692686167270311061820450402725913952939708402973295682763228154060053954713005722898645986875441, 861071762724135166229099184251129484860037170360839593324360371161639572462528812598387245532647736748719103636799348),
      (1162976875372554574040731510464887362225536826800122651429511414469617257057179614377870668673835237122138420202488069, 0),
      (121236750670256124558713350226367866017850653837245871161289216158769026856504222220555453081020999382055536632995379, 0),
      (1492145154067387595025066655406373108421360884835256582899602632029818990262432269049395636258767227235278881771978786, 1567878344116910253609495285540740866127282591211972113810721124677236822707034693857440148745894208519965365677277106),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2014736412434672093940388196487233915543148889851396008764075590352895510858603486700845645126156029908997003313592587922028440342713 : Nat.Prime 2014736412434672093940388196487233915543148889851396008764075590352895510858603486700845645126156029908997003313592587922028440342713 :=
  primeOfLucas 2014736412434672093940388196487233915543148889851396008764075590352895510858603486700845645126156029908997003313592587922028440342713 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨1173959, prime1173959⟩,
    ⟨125496589, prime125496589⟩,
    ⟨1709398809113174883206714496508677845653622147327002330056801063438674142210755511373035809447850994118241255495307189, prime1709398809113174883206714496508677845653622147327002330056801063438674142210755511373035809447850994118241255495307189⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime399869418023331868662295162818989951549468482446826580503730450129011183534600637947462042143961666699844092322286186546519460129952935431323 : Nat.Prime 399869418023331868662295162818989951549468482446826580503730450129011183534600637947462042143961666699844092322286186546519460129952935431323 :=
  prime_of_curve_certificate_with_inverses (q := 2014736412434672093940388196487233915543148889851396008764075590352895510858603486700845645126156029908997003313592587922028440342713)
    (by decide +kernel) prime2014736412434672093940388196487233915543148889851396008764075590352895510858603486700845645126156029908997003313592587922028440342713 (by decide +kernel)
    162891947881995648419940821169084032971081057829280167743108144361608078236383426225289423702484331609578998227400585810883366595505030040464 222420859787416181249848102140045675101936466820584305601764755041517045782293375377260939541686857083561686608972400315442120604150767282531
    82887297042658992693554273032571279000968879200537672592028064337291911848939591268088488599285795169445735763894614419358360303145199402519 223302305679318939257078415065158184572527344046002907848253788960666377763357108210725264332464047095171705340397664876728953715743522534021
    [
      (96372901943277533875898637903083725838521036751539019673940835213955617364204959606050068838919357255502279492242337619942189961087650816368, 0),
      (337734616429808747352925266613334195670498146908287037394730735925933907203267802604970296490272713285581116556759562741494977149460750881756, 0),
      (125018318710767094477701465044697861350993266343511409310835697878321793151789306220881742063746081020506068580575330637537339189088032753956, 0),
      (123235273457092463703217621100328477781569092914851813414706382976534285544900616496748258242310951915598895691372047940447346148611585139083, 315300664743542542659371768369107151110642230211580763392948017493121630235154108442788744638753162865903550410848066403689331017219050221306),
      (265494459046165527683096821558917206182993207065907423331819153238561721623689896525692067486351577008392098823021315972868094179248550508662, 59193652023819610697841260349838509032855968927983753449638905267283195579011805363476325229865693852910612072635110045548186289951902435201),
      (262833172693980501480687614269653538442727278048479741850096127062218754110969596554528619906918038858494663557682509005656877607877309912261, 101544889712793724376550631250647992502394089481698476580000451662327948042428530216018019534808628548708398014937238199619773006471365030070),
      (157215954997472575172716121101281898795877120550375267967211940202326382332528990243704828324645937252230605686269015188944120200899784699989, 0),
      (173815150783593231273323646920874381789038823329302806713728181250912607222190665362325949986143577285016602744972596027389938197931657608260, 316591097241901050438773718891941010563666085896634963069208977518406127193167761993192162541461542276513160242896801785292897867690063183588),
      (380331243895829356925796922718657097003995310227524529794886411978991085265888676063047277629813961854359046288232338407125802899435826866528, 0),
      (340545370858647132511672052179952993232106753843391556611893606265040006732142801474380632072646983965689235100948809331590421169579128178118, 0),
      (136774337849006973347403171171967894357820880803153404241047933587474618236126319064529775912317922445527875902965032530106474823500937744965, 0),
      (190289558820756621633423405632040509590645608819186105766853704868028576712950572995524768394820057077874624161482557246355837569749957049236, 0),
      (136330514238900966138766358011166342717754262773342503331035218090736450669853170695005405339874642039497801340465001560061217764472451478959, 160328554334923864516590924119017330442332164128996036698785578309413959270110411626568967842763361763095594554219700356241676602494043205703),
      (319112174011599293119523534755177016469464676819134787857727536898801435215446663697902038395737160888316469023362912049646883521876134408829, 0),
      (177779072282823777426686176265661070603183344369945639941537355542042869787432138354192825889356092335676121856428051331545745114040625033671, 103927825434232243381778247744645916653720787224470061188534924755258836904886571887190991812332328291190226267391845490900272612972977528046),
      (189818090160742451927982688725025339025449122290615689814641695209718752070970911371136234165325248768042094501263963475555207345268457126333, 0),
      (79275675731525628041852944177024971531995506653571800865472020220510459357233715483669431507223239076930754875705631714471288167893719096336, 0),
      (191640575020418626572946218024279644782079703780866427328130348035030798779423738123356962624805227708549665827998479816574850508140440048858, 0),
      (393324590823724081115890912573011805051201249029004694552561036140202840460662943446918313650758320700786241292582769314052424780426706157933, 0),
      (250341040770959104126585975795766717920352671459770277511021330539795802055668277522309558484456461220511091445836203420115375397694378090560, 0),
      (270548112216377774553617201352582856204585228850284558686221511650187756239137776372693954602701140955257586197714888247047529761880614021689, 258690714799636927921957263678078338318455899844807272293804637485600789526201083926814527736983008239270064274591072837438376832029655251192),
      (273426134047369090710242070590364477927538953638471539769745517042143657594574742159050227838035699475748105414748833386411992810400381273312, 84833391160923355608199224639057309466503773212256254115323322742381173114700966265944935482880278826719142068887862197752459667694768764266),
      (4390042225089482671993693415369828158691637898481987512486824262429669559527763767492335351176340241351238321355986581922867380095111786444, 0),
      (103683452989075629335386903415751612210846897714794779483426508046162122670864262796316567297375697251263781104680163541117191518997347195250, 117436004626030484237467882535355393745805729296113370700453972085964190830859912511293194548003505718810234612780134693897474609262097236555),
      (290708772067174409396735089155731433382601924934927066466521485457723424347710944103130764145063705456618119168064565492230473005242132826283, 0),
      (162323860652722240965881614897932598182643150766884499082945817061414779092817805813671305161545280824012427985596019272883437215060085615649, 0),
      (119829378850885177647299329018388922933446468796951348427538572792940532032184915645775543026022592052983031378753043792062065559541808638045, 0),
      (239729106309567872852434784111356566231784379088708121655790480674888329301795345063096007724829517627523317298203185966254746014562593883138, 0),
      (155212377805954788706362966296004980284180435680485550510399313213826730638970798453455837597991017754631987263874117612180070019199861368884, 0),
      (226966823652436082242236650949348731303883459423528678107696578815604094236508897548305452997200378164304690814079977862710559970020835286184, 0),
      (317152511046298485472829575240936033270333506690912067020889811002473826629693824155540009039088937269279394884243508903474350725780039617201, 0),
      (90682523971027423045895514770019672338227206950381833605112798594305674717833564442397226406454207416499652349080104792821816201141667504372, 0),
      (738632331774344899926251575019266080277835307599581462336740290187484578182745142274305955118508667301672995906999600083906669590660620084, 0),
      (303807887440496175126868290904215951063955472220743141911382754076523208709110563477230866638886459777037480545975451676762687698142298732592, 276757986848681080495589744300018005923654463968422616206583023133562799058493742370586083314454261912284805468841044788190474930763933704188),
      (119420784618389207433778103617745632370384128434331231752217593987391991956954659224671839806452110687611531598407016587752670896143068381516, 0),
      (222696316857251006494151333337465611761611192925496535053664964170753788373765279456823381782566321749122513833099766027341773302076310581735, 0),
      (289349827127754150828221604629396870997298409198427691376048856458732676393425988733239204786485936846795550714305113069485771633316211226117, 363528963963001855398559873043786231024129262658721617162481569990038040236185128400731569337670633144120140478987104751489977933389601157191),
      (389134532733290875690329522108880455380929446844725998027560063601601587923654668711833204509475391465411958105011512619164628806576038368444, 0),
      (397078172062377093360155028515511887430826779759943293832749273370926807919289163909606749241069925723578507490352137351280978698043929838043, 0),
      (284483633345180383031674339539779801857227128605082218460101252073039696331658803970821713928699214240298887237573952494293464702862897382324, 0),
      (290721875585842208300194109936347645523231709693806294001420817272782419853175805713290418335718849609007000244171050539874497932398292546083, 0),
      (139677784336816805128654588368853829579251782114659679983521278715796457401775537386363899151945607999696276974210938573755923137151330722312, 213602574351697806402054888971912454369413710700507347979669969312836534825549274979424676208815521516179752568318520999261706192057243024187),
      (334571281875996597859561381603868137718969597038844967396288141269769728630125471989823375842144126448509832667081543453874642086807040287783, 0),
      (295202156056584369499918050313577280339936534649072710696343119268401412796380326771432134675705149210887397193729011988382270934424815266194, 0),
      (50373752314341271595036648893767947550257612892904479764736332251156179004321972244886288750690786979885322934562582404257677532721392637981, 0),
      (267709326117286185785678850068186775779078746928199522866976496430838721181374315769207960273815032909133938720637462020754540795485335550608, 0),
      (322804866006092279280063338203974450851021814471286470905591100940400588239600223359834512447060754968085942824194383338042730952741505380433, 271605869093439015202304821007742672135871337583548955301812786264401509725671113034946918244202961243562692231589150536351059923930670257995),
      (244858838006048334599509723605484894757101467326130204281932171269410799129023044912259883129490927954222972529994346536154929646181774544683, 209101987183712924386056897970955266189140009403502842495086985663783694545537424967797231786296530393879791066155629577846267771133321002815),
      (280907501950492314889948748087053500723501443430833735729706560428331584668954785668411725471337015590001435281799243818882894699927932739036, 0),
      (262662694502145579768630952188224757418158853466240903363386245426419482954313670809686989789609303584095500617314997265002582700622129683458, 26017497916300897768681516194763096309286441298930912655540489370773943618168476023515614731094989449640793657691877440110363916391611471584),
      (367599679698295729068562237881034985886017482368289345008067614630913018139687512718018805577558738182927927363725342101308468991265645507731, 77079244677383051473955800468647202066890919535912940196719854032344271910554333370656774815854331732122899003095471821185482869019423991998),
      (264015307911176091876720512982248928477457835621820089003071681936730033135674035080047595136373002862644930703634438249295954494030838604980, 295779008685766387225608573534768588431001128104244949937304859188252415016964525649009790211731638004163064780517452733509888183664940336234),
      (150597697445932125130701036399069769071598837243421019956111749110236406502784952797126434199872296443708372850614626254934071192140496266433, 215068701615266103844174529624070870230907008007328322130032780331357590688771150056180851519568144472894995751506981515313373357303306885571),
      (46645799403984064581982838607580523060500383284919124652268504646217861495335545537052096139358356406830287256473342343858219929985992605703, 0),
      (43857792572466670026453315487614146855460864886681039477655450616560545827214425851403753648073912840631624116545573256390837117040629468373, 0),
      (268932962667610067816732673783340309074974465478242426545063291450698623243533313464410587953335594525856554012585011828018810203732752516918, 333143526420378386454123906211827153068547828905576467536139673284222744863687219251205806157032807478122313030502965578414281888422410159794),
      (212437370974128865041250260383111090583729480866023920091351797332190733430096805997433277467210682357247441048668155338559430629749583433623, 0),
      (245075723927124271843233977728774538650644824500682482559247156702836422702643453152225969037662006052123393138371476172670583341675425110328, 310630074745772210807537463906461689843465295189940478117470006648444103121327792108557493121581824271138669692186483609120945048566389614912),
      (93413115970310344568130767119219422465161010304198326815345186682376951701388867390817611652683853999671639109505127424076092974515134938192, 0),
      (151813025102334285099813170760449981141765861666235185246541328975087074753935973423052479044845649754833385400634422862342953862523859489473, 120303180858373705750199221226092572368337894718833354185774527640602278566928170754332599535122102280723145270990612781580459731692640698578),
      (68086346853557497082435664914764963500643639709117416244963799326494535376343511796644227719501065695119389176391517580012215104678615349825, 0),
      (187832252815754304110980066495549198265384829699035546166216380046502570033744572595370202922208583393264269850039619188816485597284354603024, 31011769590151783041731622160564803639215679476299075124277565599623857146221426617059171682303278791985977684308092702384791313712619693399),
      (378422047844005285412321059290156077020991711742310971334516370655863877940322631851519171198663487292551345479454278316972849734540493344844, 0),
      (348248652482127717142401853860522271162750982361699537729837501457294994114175528074264402852368737566505677289140363787258693765518891293464, 0),
      (291233259572002246971381660896927349606680736616159846336259613198542990624803831662024495147859534175219389914526353055073826747723583741470, 0),
      (316363020473064746765471244383683782486348242865855057952989008989920189477438469456764769873009967355534522100083879739255801047015094187494, 365408103513108853167542770691185180449848381242952472993396760031826737545907895110063946528739292233227936437591540266187575723465283112806),
      (139712608942584467846747180812651518638618203601753671480608180547804668944934042285911567983475189536327057404241997276382952113129523977929, 0),
      (292880146184275332244385063266614407315515795455633042795955365123585423621272780968359135677002398738485602335589078876259350622732095499131, 276541790317983700164491303138759255547144408640338026967024176783260378703945389148174887550857951207410473764444465966247054021047408138307),
      (206566948414264198685267005313042477827957849384583009634932369557519478307176078869998148732597192763655140097962605348389428437689213471952, 328106375109045794847474620207985610259207414129110454475710311923110641029081161811399621853127930015669486141768200556519803392548349442589),
      (45492189458628687320830877385560585534708857438808961483723718015287081762443531854104501237067890294901573543724119704382707102356876321431, 0),
      (149983967435026567664812192572292037323047140335077047867626441084709823303117240660527780501144510977038337955558497270473815973532222597237, 0),
      (315173815084996901870046488804239473402318960008240890580869322230163477029889989244907443980011010033053645833493078360468404897785141336523, 0),
      (344556396691348726178458800083656451460519054315786062355034688510815441229478993033620929987270662893472309354821260773515919415491453126395, 314855323278798608367992535775194376192174605360957223501728970832799926894722148869443968182584265386196333706081461601764156150791672021621),
      (225862770443654450243199818294151187967182620493820899456361320532680704524187694553946289430017931016029758378280085656424155508904465981408, 302492874496794151351976506913297361134707290005333868955150236088071019334351359875614171889041429717674043343577661484313969412237293206797),
      (230661848301551117867225922940220504113760026411158358539566731094863401139996550556802280494225740501905093197249577019103586257432352946717, 319009087976634938780510948818937445801062059026933655053911507753613064937065339364015553512638127623564616983427373829190920463574958699133),
      (300869064200939401277284648773743594945511615323252555079424202152927181760953193245327751090122666748917145187564953600952135978938243453694, 0),
      (292472485297072501692584834471022394972288476730307805639075518434533453399496824237341944564282473290015217918033539642835734307994251714110, 389084485642204017177465105087753148574853730006765849681946110993540673283827892036368638717755301033679579457512179988173606612075221307883),
      (89550331521954856572556597597841536371415899115339231781875708801497744454802484485962597251562184076131380270276876961548122643121676731101, 13804865837081360048869387589671214952911875888073111600772102850112573405391089501967766583484052256720333992642454747756843681220208891503),
      (206500761097180068363159536431739971426114603810425226049052139249508694408706247473205885994218341357550517994273124817606896755086991133450, 67112915996126469588679212855075759104066273426093354759840378474763797706534549379573948515029079584976835822415754476562100668236519164023),
      (391867087835492258913922723553579230334198869004470198277313860831929908086945648635710365756948596265358121913657834011542040750818098932409, 0),
      (110404472288448074920131870160024331169575970511026346880376856573960145548501518485884443277580034442732333054061582701195203229654621767486, 123142147762325421989231963588955906596563704735456560325112966778915138083371088558266288055733610471302035864406751056194779480883833044064),
      (68926260653096503435904020530527452074530333506744144397555166110848470487910064904032479998689625862501838388000501423602646894635456092753, 81327016630993885852151685004932889652170607540869376249042394457133935995594647376979323869767472734764990609160320377123870910820302163005),
      (3829786779045429869820334549653206628550789967920854687645916683589950636311909434731481430955477132242801041646602522012201272376455873503, 0),
      (133867212206909132813568637700937264896330189301300417672189671063495853046590902147628283305218538548772744258598628154790070480252271748483, 0),
      (212080265274022173930825176321837995388730192811305173789124433082932543670776942822840292113664321045529524749214621747665886590206302001487, 294735552643822539512757199478707733451742654633027202477624742594164476232745613071289649805821048065708100379115299823006836271757953052111),
      (355380517751690820353660171689277942085052745368217391293497788050621281921799970157779616291846825665516866552369636339552513535076124401921, 0),
      (130049721303891936210126745683895472745494882420756982069723518554057313799634925252315520416890738024925175959321998389385051324888461833763, 195825138290051795770441074184468201712687517789726438948303881598060227719449596003497842872737497184609630787420161977682542540082746334386),
      (183371663665808279371962180984401398896497492438450183734050554767319834624566025386135445224626404051884443504694293063413113843754196318712, 40091832311938923363262058388396732465009564207004971355793302826432552016566881499311860240958967434371990572334074515924058181008853945064),
      (153529479838393453250582746188299687970813118697787669794881295483494900583265324982237155838366986597276256438230500188988428901038006651509, 0),
      (361796301793349753818336304407418249751392827563074912883171636844191342594231966618963670433355505684549351556692207776785694701702317638501, 389016919940115934349150863900962414231319459614647102608534110634257627492128065684017266445729344052620277942965366665074096811649799854182),
      (370886015917058615064009684543781607626273980663437628169726874768268291404777399312983505338854480748941868968565596941550779884747470911036, 274070576551206167667527164084881755242961816979245789192101798546246511876510724005462421730672555603809339620499412958268758731659937448965),
      (235855267284483875776460895151528529435470605769793995589260015276509092893611475781615495913060101515147387430512408004060612554237691172985, 0),
      (34993468915747146042626761591614679965114820497720964463047002104543331984663375967346128767084238570571340278086624116448632518852361261963, 20978222234146575282113780802252277595264962848076972282988463297703610777569813255333588035622366732687506903902280184943024355096954177065),
      (205914951787742444869350392206806818095767434664389686095504721547443551053773946688897272571131049279872277476698426739124809244383223724850, 0),
      (111861627749599739083494735196621907481678490810565820468536951121141771065397017735211939588934976196084672034188489822014717966648126105160, 212212078892289248748536039163253369558470771788249790289014149320344902814028664640763426815798846718904941792591207944232895821949337416976),
      (66133033610612894446831700815735138403183482956539206089731326437559152046304292002318255071867520907296910665168917763878190711767916047919, 385870082542176276078747598065342921766530159230599329377343803009685176751188650447564398705087699342564061004600211504556691867925598332441),
      (208402038723166582319557673623357174151783195725479159674009159773856683408720164014848880962789402202813723071463333197929914233087934818175, 34979624757275567209217382048256399099989346912528254958657510794848221636475491654478578545585257088866128244851179918541250828863965296847),
      (336626154533196471058862753863101538618493417514430815040036741439323413779040797483791023289871901707039865888860272250544720037128305723154, 0),
      (247964310048573374781430848385502686802076510094489606777704386828695244988280809490727162577908536053433510487168594656004510358728173914798, 178257435579976043251346470377849921931734637480204421047210027008645962701662946164520540456072479014665256558293167941102732575108248222776),
      (352046685813277875364547494640171977563744496279863368854777174011013945321346815286404633657171947234420706312633945701240891737196566121089, 117370836234749801988798613911907816047141307976908292484884824750465505011304729902672725385195632042979822224163986934237888502515077206589),
      (249058067199453381224401069243459054317271683525212903805240820480229780684167597533461023905747765945470189202340891342424251637592750405687, 331266645099030934429662208268514872797968413150379665096692286386970490162781751425758282245434878917234025827983303610661899406147434861806),
      (84353437551104434655082593135042076601926747687992240857151123852891310180992063926850350934557511344423048297328156081305280865982315080351, 0),
      (205836489597856035222138167566324028682053359693458562364335491725623792853709302943145980300986871217667604516886200328441571318660617220423, 181134576326638357461929754418693649403736170775701769159428360688585067842405683669103106648895364292723302021576690023833862114282310291829),
      (195126439829546011560403208454613564580253780439635259146329246765006603605794894706324560306547326057968426856818486771363481104840008711994, 0),
      (284719696646862884956628208817510577723139437514194569141030131278510889708969932288792150885390316350159784021049344245767116407819784688042, 177827257090913399375401207484164630954713019461163499940886047493221470224098366536033877667534097076154305328564092327083310000740682485461),
      (77362943271125177375059445829294748708167454533701963320335764329928987500025580949206222166010899046834059554408785389608317175524741703553, 0),
      (106575504536809633591231358108090591711949259217918448189705841807950190348842879202403967119350742331667350224270778694916605375137088284571, 0),
      (221252578198507722405844156187840711278654193535765769698922047167393605300130514364570928681179101461134348191768665101369686885745966297719, 0),
      (122580994565337491072864845439311981927405604936364951174159353229272737742741428767673947244936624192843958693296449376236190697509193895192, 0),
      (256819640794781856149770994274663636641314755640618808242524908894999425955990743856391843972122704822340291488594581596000965260843315513902, 232779441035983013243124692910575805628494599310483050311214645560106946633527465796381054166983853543963606884917616021461561855197174010678),
      (147249106793561428607109300436793033362985919387969389515912811667442810730426125685329290352554649616934688748688561583815549985302028336614, 257575702594789303174553021155326272613681227461709326055466079300099887162486031196524621965513278148062806416744341479784984079256587873465),
      (44342125377601812768936418417214888112658318508631558701677068592293949560373181196513579480979164130994138418591611265875503913258343128817, 0),
      (106961877773428103719278614722832761713210004328875191939666497103745705953611648854032029275155622568811844384096465230111637062945097724180, 0),
      (381281722872730392096815069358938623396244188720031722793057651121765108385120782122110350205540607332634602943037797006626712169884184965679, 0),
      (338073745802598501436100710716321797108392708794614951177534958462434765306353320572562691778345359390986635243644933443618642900796691384775, 9642994445374795135820470593791249530890192078636581623705332750602345667702102329855208384318530724190179458459026193648859686492579697398),
      (226574465190596555030818011600963501124792268533878442734996655995577811683043980428994282891860476722074505479236770302461103263466186663631, 0),
      (252709200015883194791677427536242426404343849846540942614024485198547789586136725002600787383076927121803200998445287740119524724249920231338, 1808884933925079722525207186815613346790968305288191913041007525854634817333703955508624331900502785608688078441817650471414425497828493635),
      (312642267207979175609714328268588218621317423958032172543980562954116262759846345304628297988438615052587462084968059490596723872246735773727, 219022901868644873275501726856816856337716186367634591710564954086990286559445639860174138417864152673375589296732111471233211653571634317805),
      (313473353682284507171904979433423863383346238223073468957500160526443001204194022024575164370851814343923561220768802297467230798488393919887, 218333498473594568897540628061634767851164531222561849957698209925132559123329587636592318965858655336773048386244261648170623101729556505777),
      (3149082719315784440239233797526848272281835339169347932394850520289649064529098701767426615007594643574428409619573637898495185448161384697, 0),
      (248359782746732221506337874408417372504849996042582808670857415462996227692879282583913131797640365756116430213860438740652882358660767726404, 0),
      (382017067803536729297994488635513886834034745676705460825257112368660959282309686877228465455323528936840633474394024971363319866889618080224, 327657637022636676207270228191171143798480587705379275100041784951850320805780840121086994366451637406981008596890310370390737850064788721580),
      (255138396113638043630202328063879807422896656640826511883470510741966895035838097088564942785412573022558166299829109438319239684464865246828, 385110468690451548087004518466127099587828801777212521467861830517688118212198876909349914993415719098258094603149957256127512142238187038955),
      (176889752200878349582337450565175737541899490464956478909239890140866571220145055576333339080478482069336537796028410190009605011442246878922, 171618243493898687174596014016458898409583452825058834766930675884524018190343135184140279048179159768330074965313891891704510299767882983125),
      (399277725313878786261359492734207672665864831670770689052977490638651713629677870932384499962308597131132503104106377079660212416382880771062, 313271004457754373994874640894340139006114923010161873716246716154281205889509784452376884775600907491562683844734516070860980879559637835582),
      (168433233988965544617021611283628274372133568885462277479679239159113834619768860889507473045946616319794533433285083871639996275548877142230, 360216448376499240588966562724010426228309723401972920052713043053979044761104192661625632258418937752225980662036341177232480461640952457100),
      (42034546605248743742741726164076827803251479503348703619149835753747347284323446549000493150789907020540122002402831238119406102164023339998, 356311531095133324995954355281262191527141709152750627597094042207894068164737020268514171415836297295531920899608059373595342919695215878554),
      (81409186238391774854362529216312468032869600833856541886212430821784944656577872832549936875799710752474841924435632902699816689136934989725, 389771038397196882578584208571931646847430162782325908714211691524185488330865120522991038583353907731784617549418148943417104676155271836217),
      (53978303069791315288275912394286981254940393567267023128705880024141976362217081148570539659775713987671698147540210214528806575551566539233, 258735316131243593563792477376452018658175058945161741388270857884545396902959147644893766464845744546060528385093359516581315258176973716585),
      (276667756652722871885490379316801986665477591371701100967505128382591890129015770628426739719520189819858269304270987521980173124075555393016, 246148343990620293339554617434743908656513664395842128086358158161505339901087248404006479373413221865534103949798709767015158996778557658063),
      (74694686021626897581407975166725305398119347122744381519500390755204473254977703816027165013853996755674248177153636456748218002798404909025, 138277218010413953004807288531136112189849512628490786169635157230247998358428327998509749236245907842746987662048881612305648855379293429252),
      (266826154782572646490306585333123900790460762188143156125792953576009126663023394729381336862112139747715925623517684784691175327763050426568, 299624515056823174898622312467564319173497638328117228363206885628331061515296166911255857764539070087049437253733362947219782989298297036179),
      (45815808166956533723758526935576587701414588605440096200233980133227885584395131896472828930824042832579567864306676932355313912420230591285, 331557896317907320650927865182383776242634030010561019492347990251822121310957072744411524928614639535818574571821411355677949986085761047019),
      (44133371900158663816091492566413106593983920549586273129980056352079690441595239300807241033946248420899567607665696073864084633735306939038, 0),
      (105811216062786786020632863895473339018424907141605455609964720244378539806436940358133164747548556057946757246252364442104086107662731924388, 0),
      (252154431920413559343478403711037185965530728370819683323281401773716179675052765185093745095151979953560158682861524333464913614692209624130, 0),
      (340667194248771011866670580068159396369697427991556067377064441649037156336715450371128982006083771816303855368196254063785038553534638490715, 261837430389936130636915032774421925130187850105639973352641219791859766604435494135168100359600850294727624563401169103439337322212365034608),
      (142021453351279761655435327306170502356083029142889413552882580409013246523329505792120351423867752234844887134012912680624343399768123108661, 0),
      (336479922701357779460327108376063396059729638850983943439311402879301108845071134726901904751269442164479276002544150606969432566539433265015, 173296621035490262265871581430764756488207783333465039653618262061528232608967210608327282237740414611164133562913328660358945021814144667360),
      (374803562989926127552390582495395266871274544122729997292063028200432155060937493179677615409544916226030961944573848202031610336034150803957, 192928930809649260658306394752104993502907301684623783088498875454021404096756684835446718338162910402938239348275199371627555680856350786630),
      (366840794797927431410691620798073040691223291049680618080613591939316324363514202983078667004331270249266113125524027104719519058122455491025, 362367785281368970353543077129247874532933241548395071189573760219962142552232029565544871280932269587246425249874524097504829753458838308688),
      (380725813066914441321885664733524535519792918006053638518424627234206264747431409546422000582699033828438394082539808492552062785799092971526, 388672573681141478340632605675332613647189832748001848070523904070352861089781664383782343650227158393359316609222901241941679046565842085409),
      (75490903678094338193682679599418862894117676536397422946082870179662555033260717451234499714127611406035539789325661006826696906247732949306, 130619556367827248443031108159094420292260515482419718178339727499508086846877076183150963038349109865364914805299597169055793823429618376264),
      (59329616533677598864971155614179945442822070276342402907449759846924871203388749078112542653464220721613460210056117456572948922489772439854, 36280256425552062856561204619546306827278936634277450762598947558036139336492566579178765561407308850593135083092405822098278685172841604523),
      (318878307749970384397446458116789982782512325914331977986640309341402756415980471282806097239966352917668110022569305574126732175689508472694, 0),
      (281747867209335602880080365165754166879967935172592688081147774764337054153547963507000735820987767678562040319841496005293967334400144658120, 0),
      (350743345332467013910779955333851389506196545715272873959314443851220774620741367801923216419785957832566391530199553677613955404458585394296, 0),
      (368061432708071290489755895720656524611875889810285052169701406154862772968926444561206899195902332836694546429695774090639339298197545692362, 9778126943180222651583552155394243747393826352414363743354324841440756477132989033124842774366143388785016323341951597813630739817797788494),
      (328517712754384340434705974780597315504464219770516875316680742993750275663587262006225847702027955491760302857518016380492929561866712656767, 52583030338852240649703509288652361249544563849234133148469605734681380240583737012282441550778462044333008458631341724691217035540929847178),
      (17712014002860728948563875285515117243267814728266849621301364242504147643503439471165492066091335796937308223307334130561780370141019407693, 320125723478524665753417219110207366111629643385775435346000224407768899209129674205825841167292439914818569574227469306913025943250050788689),
      (102425043335952724139660686365911154012640825655322118723708510962235236381658601968784200805888130558272978221738149965972055077277037571480, 0),
      (233671760036744733923190066191263795807664636861557272038655792532361593653526309150071138745375590703724846717621450273252939936338457665191, 147996513293602978353346421963472985026929775800816791577649145835622592571619394842474901303080947995245389768224917581474597053175490893808),
      (22312630623689430304560255772770210010815046665771233532938452606290392849267950983562440600204888529906952855108455884670900513376357668599, 0),
      (14517195852168342504733067243540638938721342742343374711152188126074623822254194290312584901143953461060390038006957239662458459620300145186, 0),
      (389484151192474598001969889748170117621262426370870534183879728319502886513808304666953165585543676015724134020959438548711542303891086575680, 163060295203049504467952247832881038477502307345579648446436264934396020011666990395855012840207056364741188780523710214567131846041506227884),
      (91262925723602692230052688966360589165094434282538987139126400080876559108118394466152348117717148632599282256325094666790395969173087812791, 277367562792158566131692181845177901122149938258521417199558975361600645644074726317954658743824557440410512977214241843334098105218268923055),
      (149221560646062695138078341931239294507111594843908718984340430558881543339891867749670126173529813948177146806811839227437987655688187204392, 243366251632893922264924824367224891845101872471474371831113207876804656881025340835208901387924552327577095029193956653296726162853471661685),
      (370534943892741799849109873101132867959940951251501892363438154748268081701785951502692576992076951189449886402506306076213899860322542593258, 34535489291690378280182023287016502617017741983543402075958851252639887090512263469062279215904156587196961560431109759577092175541796233172),
      (249920387254545151248392060780991979065344124805370215172667029903213606379330416088559012956400733281299707513831706081880919462372441968367, 0),
      (38347367822222024024391734844131838115766649569144187823356077790478500358090412548178098979057100683380542187890942946169724665446283959886, 303230648545337669774039523407925722837859500329365575929786719608279142448391995175375887768513299107827075088312653596955378815023243568606),
      (363314259897109630664107758439943689648596529083014754000615996235008360228954667776297907594383050389265768356481296343802567277867018986281, 0),
      (71232237854859839852913135599231933070461000795079178214501052131604564284227264492995583833860750367632182478561328636085960483736553251514, 251177698723470921690158538796545791487469603934928890599284455275966790077186179805773941044506914876817990933309134660550528077155754407212),
      (314054722092619983712982088345587082931530045324379009832295959477809886644799866710920292270884429989687199464138600769692037838154333689087, 338489186034828269472148975800841779040143002295626977376247294659154548876104923684308679212604190534759718153749732790129827921777281681263),
      (38561540798602103759749288912504844384331734622268834418501064749534780730767340491174058073224801093876830320359882314917937033509831937093, 0),
      (190712352915214270530957011392067244393984461273525325582192110516975155664000964450754617885178685781377581184130701611961162258786348682560, 0),
      (91669778374153548701148068233970929415053793560732320245605702413196002455382148940302448771547451508254604103566583818279083446057281192965, 0),
      (91341481634637860457472790432726579670127105569828108637508446544630800914898446112108260318381396817923300263506848646869425143719912919909, 73623162895907159067767355087918493673827895809470850639961830424468854957262239760747040890057807195963800215884584926579793201400907362858),
      (325170790289340436507478868278049254489662983130327692353171359219708769470344536391798754226836727401873369275542480562041550255346351757916, 376505495632420442447792389258239838427770606582251410151049717151940337238488101361702798226095674101434856560044020668055809341869376772826),
      (37703546477712404961251202756491963116462608203336616689426863997660178127097182447065175464602205221238418299940627694523304466915662229417, 0),
      (257557495027898121463272066376597934829649071935953671680397934666972938368775795007380580466322298943285011370224702472240471102479225242093, 393708786722060427677476114061271786484702125870131546057899946455896803666703295494624016243493767975980336351425131525150478146115458471810),
      (174954967698956405223227034779555741460893132376004011602518789830029714957730336066487617343110564046535606739883478896928451441054839002321, 388953282943352304545147444804248814641585560961319138565265195075982403917609565550874523544246621287225885788567123948834158161119672318540),
      (183588142903714648218671742316420426608965833595817016880890478309354981235654545481663105334799054665091536829253525865982596781773555130965, 76542482324035256643870327372182530343434627295968188195681854937537034574481672128521241353085486071298997687983860526718154929385019352824),
      (399661092199518820479666586600971919314074397242845930468884786258170476129287464020409719795898068113531650404288004764905736681602256262877, 239162200475419226370738225707412198843967951746012520091565209096002386917807216232892236422214056724845117672374937042420095845501367046616),
      (118500391142778171904785718926770698431367452269177025603878532389856073007696422773892670564395754069474190857892231685581113536318530764162, 0),
      (328572642901247668742106966744098718204977565113314663760621176914346359598181446656267756757579035614585325350557182440896611919596637317930, 0),
      (249549493407766807929087793723167217361975001380263877037940787931247678788127600951440529550980065720738710768221737745262641147036328890694, 275244325416336114082377784044025228990253375307859943912912684383577067942959915630751384140365285772468997604163671341139508256805574687148),
      (14059813155881158399330607755425113782268184727065059088409861769600979099323828183861066599580108927392875735512705216973085893410896163087, 0),
      (58706112029036584396132801955361404759540123479106558148757701118041490111091623524070246524628572889635241778234203404804256461376164065551, 0),
      (254929294586483545023759863640653671491077097010181542278065175182613918806437730634899116010901433480358234913473336169641968800923370360256, 138551244904678121153035174045044704531017226652209243135187324916861966491737327055158981727454156482117010698879842414124683458796288430391),
      (109052761121379857745874995292568345648187555847475312277239027231132948773311445339131198811342833472735291048929363729061863079391241772938, 396977671343845034898825315086107643095994846252009644125953835077742876219295871227110649231355734864478173923342829445678949845371207773820),
      (233278022298013558006014095225656389494705969590590971713164812136797648219227130509276533258958291766040697429104737907629151607057653374419, 0),
      (240789669031049754232710019253500129425081596381795336358327855181429639438329759640727278555310827178008192429560060194653558556321576873911, 0),
      (146050204240323910489922457669570145858403061064217062225568192297460348804749577711904764617945841976170299237382501148856008997942582264491, 0),
      (352347601148741131254336936820392337005551801014742774033115845557345529898933945149357067088633704175934728972439184316363032521603421008573, 82168864729184228105314400689860309855490028101949734786747129746215205309107248065848573918191164035818591167386760081270000018896433994179),
      (120187677030651220108267684711713970582045006725347768020663959686564450909706886810935117498571475555447785177402988191380397593046095834999, 0),
      (298205012764807713132559797379016317163750923661895319206276340570874375652274328211672562648743456292855276085956094070336518186514516153826, 0),
      (283455630956698988198268179851193823316613329612387939731482288433062253683218041032046426278327978259862794674720062202826167274860089214130, 193433874345537637949562938223838327897725930118508150012425147016720103117924368195997590665677281265712350312070227400040956190918916854574),
      (80972224354697583458628779996752403759848808469907511316568236268699481856078973693634503824815321439735579925192413436241318339294378793820, 0),
      (301344815557225385405110217709912511369871627053767415456484071871401741302474910135824913643304722084812535527365662633899148649441675569253, 392201709841154552910931806618403514813261009714539116481288837863618817861482338547250065421560845781192295277507194686368636942573813650728),
      (188541222171172957028224894153581973332134886659308485931813542588445358539284705863328675504204353703133685121650111881695754086748678960125, 0),
      (384270136494387045885856053817260159830630282788515186047482316798277533338862164925950592855839397609796277502866099675165063850397030935060, 164808167885472863337059139519165574732535139140427925396488598913116094806660475868638436295965401671757802929570265287568752345543075210215),
      (13087388760245313162769461655437439227829044461943168770303555199307990160969022955470193506839857272984006562376748474959894435796688692307, 146844262471985945817989137770488849842807638080463088016636549678705798219093251902673552115331812621454246874677981106056245376614398721045),
      (182721416404018946376105828328582439967576879826605319814589384574845726991139733862107358497043415471146482692650165663580649568814124350938, 18782495108197605112901918399031795381714834593645533501304376780423880427755382784325019832358446921913823986448758709847513723232918120411),
      (148228145108520018908855216918037901469825484276393537609040589551926348333322025655360595307887867708533985180759267884677960566821155980746, 11916919174637156388456664544812753350484986000745909309647390503079387677853057816691777037066996587554934699899595434122585592799986490335),
      (301307289435403578612190561450786840508390641338433914257432901021585314838687271776549055797973184157735738742465340891735750746997301542274, 0),
      (50015203525275088228808558599288170689063158809777100098446124391337523395229231751813641436126937486770222052726306305996879843177399615027, 293984154755609425216171482201487154966931131115622788988005812621287238401776499635500235520216892280716205256657779100769157229985243824915),
      (325538795173123695616037925195755955962810057900540795250350912990197797292155181865153497556763090895972727109492570056697469085333789948492, 0),
      (155943987361643717916014872291806807584705924352994048212514238344923952596151284117407864573991516085013253022479739005342787164989610479304, 155273345896159939861959896311459674200478199140899694726780375337828064546021009756183542222090152052846241029811263891593866823862103430063),
      (86254243391638593123156602794820900705087656093203093010718685244489552489284277599142764176372700268497770725502971399685982457786313835691, 0),
      (225523024561595244950265160251360386506672397666467724595398642727478133057213955531014882425154654876736884277150554061162891822637281961766, 208399053914792779696937162227504551821084623993369506588663634704414586818410482189434330037527978700000964222272583086914926662570625511369),
      (151798567899660049763533043121129773732843733131108784484797539650238870869068060125707497066301900806127015625309369504176095321742046745362, 37802344439158445607058747795761992800335814584512474669571781575518850261777360210829181247585441313969151059174446268715011435920619797265),
      (338121673873488671216608836636422145580813635390344214468302217043102977146972606618179276284305207594999638234497278683023447589498819973381, 0),
      (236487417368229006374525624802343082159255655296042865428801707843072075923355057781664265464960871925235623250747243530913517598723670757994, 0),
      (217177882689251656986265170529237011829774263683658024392331497681997781819877476598375413409825834100413481008344880873995574882230063839585, 261989355243743221418279563168089214991429721818152376450569532246609346345745241268563165617477115552424878917872158307741868264640344246312),
      (307526123614047737916386200692317832631993048184736486998537459434846116176995722941697048629695026998280554462438791826996431985338657119962, 181527024898665477237844747611767217713543813436441394936748261374127089631621107960482575835689096164601888181564325639830985202572955846851),
      (366494939517225891817377028064709463903370783688834170969809880780959056955535420993203143996523319098070471437753129646117800525352071799059, 249823419284382344971345315387459603273001040174981451801964912446583002015504180704811439518696580588348295433793990593321515843016003665697),
      (209896673451874179170840220116734826443145756997835465000263202810856431419877870106797120159148105303112041643878740101390154491498212035218, 0),
      (228644150562596136980586909791377024107479009433144924747447870044096911377602995743398133258569795830719043306464226393822523971168362287598, 138091904995294102866673840883507242035029443807478533832515006314527568945166703683899532176767527282226392696617731302758851181773546646835),
      (90808305360509197824646841779983737361560717216895940849428008876181159834531865274980375890143474210701428845651946036677010801783468855038, 137168348334167732378709192265638394696132987454485162539845358503486062732512650145238530695119147880897865594180255396976021258207880972023),
      (132139991751231515428158430178935854379223181852220101580048257313792677828445661197644763384282841778103787285975310969130512421037685463980, 60992404950229247088579046119401733318746746795668442465140989140362171594656196258269544506620545618253482110266911443015316958277804440132),
      (28296613242603519120349952653479583191730128103080333250674914286900819395199821808613640326249425952218434362100132057196005578202831169081, 0),
      (175050973386165995771059678839957705611938565347290337354884879810619550016008211373685668832681319877607895781770219763755723420473730717938, 0),
      (244626972810876752508158857677105266679489444005180241256809336121755036583099949300019330106051323583340661815741719707162402444748391913014, 75097376984401801548337201260249772152894094375928175208910956949812827585552224198009636743302742379530439746354771660861082263827906997931),
      (246231198766544889335994180209849327753003826428169887184886580221308406562186955297712942427620563488927448802413072523322558831721881970601, 0),
      (63278070672763400702744184224324141919385457353505703667959096013032199661610831842177804495705728805791239032001494703552179757987348019669, 0),
      (64642900862306065542601927373244155004388543146421882386487294471353829758682018955378170093069521995675239865593979962626428915325392663683, 369980898141515643655077917561412879213186496518139250710370169830350837897075435591258469358022727258331212302607549490114860293175456954546),
      (12299819494468922668909504481287844409708473846292229885803287466396127644167192717727385898928660410851924633563747384649286802787236860269, 0),
      (150456886770761361517029970811144894474397721630770529228500537625418323686636483644686748485496974134240300007404509600535462408745521958073, 43305553948834078540573065903469792665333601197153742311012995662255538494678342384681301896991986943532614157641009387284479049121219959984),
      (328000146327134638307268368278766750242250068465608955782736225350099623867933168334561870182399160873712199305815561652208814894475316442883, 0),
      (129613818693796737833234539900465512369762056649731514182556295282336778011827484528060113810592804267274936298778800785603503855378403568681, 59039122328159595306559636603217879198248203074398448234474169588041126612157849062892329002559783296728700664876065486054921812538840170656),
      (304841371517502757760699370945765522330164938074053545421474814299527699091526797694966872590450306156767903511571327947222484943953667765297, 84842587449697690842666200466788378618752526388781038345525081009411236941218948053485901608393274775971792363628550976710431553416817455696),
      (340875290300093842252629446197093049236636485575802928323376879674592352049387567131958452781835523885949483017074103404678847561901097833875, 171750958167359754940557430152226549235842022030413589909991708666664403644814436492478396279562864999299917365845683949753737935263178155775),
      (176438159163147086645088069427064418262727397719447612036496571380419449009449142226267245606421503212658658590508844270617057820950388223294, 0),
      (105718230274076898377311627772707042670504051490345076024907018375688246842625261314661406291899336816185059777313617071570391780047919344690, 80984900502795931599258539728548281135274552396714420865516586702315852636834057178965948895771130789471459944865256627315882167891241486137),
      (157061027044384987266259545587116500964347137851231257331116358126978362447055263102626354445355096942508278629153754992315555493645241824813, 285052721848119917515046780787987746964446079351461452928272146588407785887358495931944309549694988425260416198637035522493664586221501343861),
      (27721842027144311658558704104731675485535405409743953491220643943572248567088409816265188117674082305647420297276337217596345219418048887484, 0),
      (266707928173647411089561428316849901548256058157927090075409858080416058611288337605243746289559603329728872497717365559846652410826694642765, 303900208747951991312447761076116196425928692674735877370669391871919454932916876626503905068627172584203451996094055579205217029447402481854),
      (199759256613867002799481763113024006039484498477398417969640248515153172625103220049837937050374958742057821260739646692040763375231202651543, 0),
      (215073175290868187875955863191416161749817741353620604786967532396901608861623968176203449910588898793625707659732905584870924533238391805720, 0),
      (308998099516251517467538984977207023023816767311023934915996385318704454571194465077765683957419012002787908382235138538883312249370712573485, 0),
      (175219726157612674719255115419431427946714406314691588494183723243003493380918904186877799264802148099484662843841375737462458715210693932444, 22054976892179188683821740826255567362179981977547713867642335377736612966275235893917560714449038925783163098875915776700848613201278480131),
      (73127667847300352996083502320941543984711079328735738074203063013334890572467298193183503825563263107160757281875322444093665036386194446910, 0),
      (152308421430426327903356814773313638610324817970552329621634446721597500461249636549620339408172083201927278419073541797197081876552823884489, 0),
      (293094200563658200234026869810861138226036433982052582991852615725021163912847693564912713233784479596098489628303266807611586232003634479412, 109915070110906440771926624992177230322132416235775305386789841448523143507823634852030573223790250534948475739852945264636341233075145596802),
      (279694269396833194505329902057919712700384345157671770587498149610277632911668324313255354120710042887326334352774452953840069238595821542649, 12180251041844367198462438616205106571231215320303827325636420431501028734761878550301912252577897425308103952456253730017550449258400066227),
      (393186675663437661084709929094803643163408551121011633922568570788003260169794310901980100221594617577112050926257601863854040748877360546543, 0),
      (169611057988244842873343895464323583906916913463820051388470946791232101197464857663508610272382994836836656427916661516285635027129666958425, 115985522851609409259437730514246349954117527701021881532090110562579616934350217999086772033603048296677585246475228426384146401873005632781),
      (25136659799393808389979857960655407490680781439234318520740553913204923918960501276907958539783011489621628308125971448948683777521066454161, 77285268475155721820333633452619665887556906006013135712411211873154663060498740778732901061703597925628864690734474280654281188987805203038),
      (178279657703152758045452578949432816664518834559912217342668268590051363733903364111485504993498460509414400065591401453192215493626878075371, 12090977265372613184748504830770578078752626844246535783425407771721088550570377845128853933936262832492252111759964020624376126569862836562),
      (61121878532147038166175862129974804374551551231812826984613924931504120087920214622938591060929994411335003991426338613351094757109515699225, 181201437579807695823797348255313494309905222884861547482132952948704702061402309572238879554964189605249177917563443893931914013353336530284),
      (320779331130528405532975561508206422179608778061282724225684344381385307090174398847580770944488801143676541170223473535705722658693481457077, 0),
      (81698322731796122373270939643539632527638723851390132110601709219797784619842220563105103706873583293352033635646038206542473037193938352630, 0),
      (54550874150505048739012595911768604354767520561840662002766782543661372392327588713418400537165220323846038754273318377405121078464688638920, 329463881307842889431851037858647774825874717237048585355062144565410604129481297486950896417895929916181229895384318846898732623657293778203),
      (26268043097212767282392995817065339944998240193120303720700064116427725421734287929085932571203584227306940660377838489855017902543863772792, 365674051584537110330916203882713591733307728447482905797806533848195622397138253864757588219222214456403004360292368247544147055991428822579),
      (171813368139685925390167974478536323166295046209637939845898595489835998069822739789100706427799355716655786170596663333853446792940571798513, 0),
      (372133600450929097619106726542702930349094102705419094058392640415926811738331248641685173507488829883460557813397861129165263405656701375718, 0),
      (123809078412985816454715011860669274172897882796263568960632429843976568522595289692848245568805021816944201414453369168545592438815444608062, 0),
      (338981294831792654410060911523194666178474050922220511208617031590175350588547902323480816615291331280357559345163109337320633000321866854919, 366587639411324201195178862275109076701349885797037711949760376049254406944594436827690733386956046297079214301889700764407310783300014404307),
      (123041570286955775975014668630130085307694330289398914652754264730184209143929029326961115097239547995331694783839895294052990549713259556187, 0),
      (312822004067841402218985286977506595338784431343432893361550335278461510986019122570555600770774787865967056327084660904456980023733884893634, 0),
      (201420586499571639965655887592151138736205231556134411584498143695924950489188749953592261069244507868750325501034430276918845676419033809109, 0),
      (364503050359554844578681557074170890699072162349878475691963661516219392577173133667929869847163666610932001259930063635040461690078307504777, 136863767368444931765023242599504043425448047306309972152678841523697616976000751308168051515900338554565949082739665062320696110831766505167),
      (216935701017767380046032217946579697851446112673711026560082293591194520448860971664459684740497126044740559844568225623936731765532110764170, 188387874655987271259405299053508977145351361010911920847841811894562483678274111773026602804860960983042675049882008588401418720812872413411),
      (269541832951393610378786329056926749363948625645485985324967781231980139712560851160577614660460641643842749406234293290856158776613373049181, 0),
      (212250345224430300563073937685593360027497833027899000473196675733598366718974468535541084366817571989657483004316670247582026293475745754072, 0),
      (155366900880609980484615304247029021846830903945858656937131024772782201887036476394573456715748515290041855561360595766147763262002526902350, 0),
      (20339154135208132759860916682910808066462877902205434959595800345868583282287197938196091756067106422969156709875917731441159915608473747404, 0),
      (138529419632541877188421417325140928633514348350013316093052517372592633185392417719116275008618201126079789098839304831258076216505222036202, 88413880905968789933352519424957378274017314970728799374072397583110819953542195955308918265741209454528478888044121240190143726852189186681),
      (398810062116288972037290665229669811045987685341065714927849332018025814006387350322480625470319979226173552761578574434384836285273783423381, 0),
      (197106153323713566571484041675592371853771953451685421745549510426937451143634703386025028320992834868531462488804349385652652816660857897581, 27234650813267001069847481182442475956897246263935251250833185478708867203766545553910757595796407884249409698995319377614856280522796225883),
      (27033370928277067220432711982971898106233007677090240374328969713141508544245202615531551880313021174019215590675132369257114259552589433614, 0),
      (384447716950449470683653718757197181722943205714580203618121526975144798744954577204163188679753548057362489646985060865286419647421955058929, 140347179812917957217527971151728217575590553001982904009179864591812050944078095258360835422296640263316791679122668838459124938620755374867),
      (201115048546646103174353031153916009443180600035467253150023973811034808370031882029368542443685492669885733191746936221655839965852622126740, 0),
      (170399756272691969622989315466358280698135104608635584388622615321283442323261030510686978605751925731132719786611341596323383901779598787105, 93494251773997973039498645737870715886915508907267949580485894268047325356565642240881737933531283043388451301010317544665232964399705876376),
      (40065093824354750591409540408308185015302276017030270076494733985123887474126430286396173690890860945264974025914341107036997658549066932189, 115165721299684151057636991813124119136146685176488758639636083696718047696246067828379999619195960607380687264248770169681604020075046630436),
      (12540874605910731132650241765028981577713574067718734902183333418102649178955508904605954892698977967700918952680969841748441220221758240097, 0),
      (245032381572392736864662276487459972989060754354356902314599332350319873170349764421947855242280975083084689809522153020058706176461889205084, 84870008147453239328895554592191421188190612929986486560802160638518843472718674041769251385965638514948241177032456393840577417651704448450),
      (207161076071189771288724346497112905168648254029025167128956550783222143097115621759096202390450244513057583479425307751073632584595675007195, 0),
      (292187215902413471723882976200974932049455293460013998154673865782793866031500492310832609593216385491086165650607452918345101986614655246579, 0),
      (98479490845725259059902213704450304414450461097400283969848159025434290878381576725494501395613262513908264432193141895255750401097661250346, 246714352704813629692480331536246411673979221342786550085419456424981430237770360884474184886455059312189104157965350512652927036183381870531),
      (110225514522656540333811892057429197834857939661656856948690489296408685712321523042760500220758763951327117246630033499119701175987061531674, 0),
      (369701251820515143353589619910953932302598548835073026128689261300402766977036753371745380449790821786477915413843879622434100313831448649943, 0),
      (218928988309915909598182658591311854772893993092288661961530608379765164694143656610352907012180748867597268752932201376262300903431525778170, 0),
      (74392293507920924165034896575252675141876958658310690017625023221983534491059029938421362250392576464005504479204993539723065338647094162372, 0),
      (373127852393730972967435384574425485948624521783391393795866774248625602806877915378860866765182464066053467776544568412272805221722547403155, 59983320567520012086885534428172873055798453327731359584292717778324660446336320620274236984176863067839282335641998074396214226593848004867),
      (345052857595382604701413377051639186166219494321332202503612002781402467304499019095796479959200468087961086408845242948579885604841107383314, 0),
      (15322231241808987247071261555414027223293059106968517968881730700958399218038188165734500273445566190679593803988012690557605374007056834103, 325645800241200320050396311058934363349436609196359219548047621026835097809893500430532059187371792537207787728552168709117151617250859958254),
      (130138128808987457769553547180255082242689559690103073879850994834120479025342684552337997121795964989681693202299365362284178363562015767917, 0),
      (72300194942122171516693118213056624319108953084158470421570653764074898836413019663983424177790331682338431628614502111226889252736275084181, 0),
      (351132412821637221281321865548132354758131499508519309875703989323600480378683331261836127585789700052642937395363311352942071078821132722929, 44117568889158831634523449140096466493592867823916886354575142955427926383386761006004214413774662628755570126923565957236116627250092875523),
      (12016978778220429141014402390437817635899067710185856848962860743513158127260864507578912096177114152959734368461594411043986688876560828943, 0),
      (137956365361064841631009316164605886923914979519835048054737533750378271321341982603631955922614246001795526735374760688489201791036013863694, 0),
      (3803324922298548651853193297284742301829783361848678176234444375750649068490014258035223221783157193874912056470979503372032228877082614879, 342481500012504952553235781260559958473031806560378086984471814404130549792096848022298168110529632058440897693820755637055136360506612688767),
      (205229343478838729218106283011408987139662977906255456989117395504847152039077498568543489448183403161938864867794126411236688213439693903010, 265296324085803631533093798780033806511237223634048207886526226574273951563363036386536562276284791796517026827179928544705596219810471006080),
      (124163832602035709326208664040385390040252502394619621151880964177131307988851588003380780825977471941528849157644894982837761663815423022057, 0),
      (192512209896490931504799159870329129149578798393056299742031822445408680982744219160205227999039071161273563854337689786264069319400311537600, 0),
      (257254683986501802572582412665018203806608908613533926441775971816249921096836610560346732051525960280579811099580540363155476097299334085054, 0),
      (58585838296286446058234284712814834154225522580970281699853624729171501728096970327003925263959310461007604500737924074655457560088674893439, 14714393048345556552103858899801539041733294537788222457357528547239806968054561760483452498605592135131734537283262381269556064963033253181),
      (140383913909599713102821876355115994212689932078346790089479993814294968912616944151583311992193042125338190684628941555152456028606229017850, 0),
      (135917077797221462883265232484650878907099090344987643933362290149989915738999440898620019937985280736413576361906941622803008340760620622073, 0),
      (31016948966931577212597771272945977186125610243969921654478354440369155669791966284405029018908943688431179481452490610321024113180767848343, 97837865505819243616538480390566071759583803829094335104364721236559384610183874216636664554779423459283031385667716802107536320037159228983),
      (379996818256236803149369720545278743301957952616507687492436115154217013937803027656918939799234742199420826918818224427606340123568374553902, 0),
      (20356675233774489061705647656452874509490348648200435634196637247090239047639604625950777266625782472552465226862768241049434092418091965392, 0),
      (132597129749393439028170116233915331875468740761915729715729767104621757085333533998448221134990012313274039032247328618366390224394188788431, 227176614967418604057808511826257058615001040440311243772760848599693743053547802496668939032656722388135364299114099651827162673082022110902),
      (193904858468051853270939111347184307878755552654312158659316609340221040303975677879440739954609616675735037087139281122655926459082620427359, 100529327658298573718373556581429145222219891366250602401423764457033713038659805375269281196588602674754223436572375123602256153785564235085),
      (260755966013011606605034089519886774589792044845958757431587556412717745298815254291338233784904860060158719563019792974551280585577047596058, 0),
      (30510510823331156899828015733310298910587275602964353739064179828370882664938733513720179498792549443649913919303463831047341835619453657709, 0),
      (359235785110809844734986906467797558806129491642144101481213671764907949412429652606903687387171564904971546696547882206055426152428937632652, 0),
      (293618112348909231190957476164573773726374987974823841832003859568531614967534043545567952832286156187136610820845620343135111833203008608706, 211427591220302426590521434304903806443502083004460937415731350013916385842747848916532573998280962206951794428390132371231548753988870315053),
      (95029331202649648646498493536274562987193368366382157562643690890643970580532168185223621498427848680295129343233136511742537102770473194624, 0),
      (291567720357471933203684954060975637000385037770662666893557272739022293347618583702401184685677474103193617578821763163864804554643057750939, 194284633837942412251348959544960433185404495355481254123561788028016343933004787184662169717829742239537502430938585095902325671422613438295),
      (32260766213309873876169095692086281533754720329664529631873811115414540192758648543800275248769709883602326303880680758612369369655014600432, 293549452247885501261987039488700629270405629812297247774503869408112887350482105955771522090787799407248494984765426798106035371708976599584),
      (257783438656054174787543268273010257882905255698662924553369515936232943935043499430584363465828728313293910671196185285243460759133898974651, 92654739092356730714394878121159266571460684440989716785568573791019982316615506546088949570866280386063947451306334882292080786285088686425),
      (52254573623229922607240557598063082688039867442755569056360895253533022354473524687119368285702134151396659736142988362066409150175911061301, 0),
      (170141866753140094093636411576856336434918485084345915990887300666113711647220719374370266636418445028586756289617329366921447687599546671479, 0),
      (299554127253777480082779685407654873761774881310246656504212630306214225706071757218701774313844073089951929135032301436997762479441839517025, 32815476832607885878143004698806594112336733885537923389186033116004351211951578879193880035569700650888940972462272845280749916168906629380),
      (378744865224529933067081186939909847247626119048793378177030272601816437822537353448327910818061149485738634834488842996382015721945668724675, 397504258979657588339910829061573553847460560495145217937010482310494957636452481313801340137654434128292199816541368276341519369209649500083),
      (243228508653569854037700232424417336921423772550523668110061702342409850825679222183970879852497408346277649502262960097751297244568936369254, 0),
      (340480067687114048497044809928978741089286504237706811903434264136837387171973820145847217518258671908125023158558396649957530624354986022164, 294952433095750380219420057833022694388436177787836675974211184124256983717263294840246854444786556502150836013640534661724237071273910747977),
      (112418848366629521851512578030938935141840305884966689037330399429749872692378694084928510293793026568645577666908931558045740394328679890114, 0),
      (32571285903551977265933619502315268753289950101954612460873063071524224277722168042965570691889282349904798822157407731347525826358764630521, 269888725390925449092339079084521924385655893154676325145716234491827138908994435959214592211259118035950351651263415634625062107247456840778),
      (82496111665620215604823333604179236677364268451269651502120987453364539014077676919899811047527903655060677503666723163162699756572361812445, 297160047734461271080940749580966577169934572694464063296055025494234967184001239538036655220912044009143876066036230990758491170032079059772),
      (84651783526030207821551522218951208102208962610633318493151490463358586928079284501659033753877039691587720694174614169674619966453244539660, 0),
      (55697101719255167299878104931839770111178259015087457590788119570292159913591422236392944149447189466738107823632586423695644575810348077237, 193581370134242340773733301465098379353807900361453407711604180248531341632786855196859982183353519452592709736780794945673679942356104360467),
      (108367593442983474575232530355994316899273684541375379702296005836146817874627626065272063766148398325340821288656102175828024363272274059721, 39215675072857297173686463112186966313501321920467341816513199798910686283468778306573965566520035360960654800388322818974149417833861142505),
      (111249268181530492019268014410673745960484473088290411433058304726744065177804809638520434798920207508867241899724303717279469934263948549365, 389240512135326371833415166461286844375000131436292853018346055284289429211665139301644921881065891036943931507267439195427220886605692333774),
      (139968535188496706526527053056412685919517565069691478930226971982449236078954884858535065688383731082036292861631921872889238229481338816667, 147637509182195756888639000887537130801381822075919339005999108654536663008943189159822289415535866928485956162708633279941521296396506520850),
      (315701027614817384648681772113956707176709677489066250233048157619647220071471156197455521429817397571539950200006299559824462120566811364436, 0),
      (266440701470652185284580571389334712972452507768278423008911057907024839805081303542222044304331486986339076249042149876357903453813221533243, 0),
      (334237024188143971388599221833575220848322919842022309164520892185248950048485451399040766583138692142314165535929838322903001801821650041035, 0),
      (277010042865510865546224040024940156119994391038955695439367048614505800507965719041698068596341539930816449382882665218068274819475043539383, 238065516880851496268341849905433751883098544056782300297306583397410106104295665642572176811646197269799900463908575017361996421245788185198),
      (80541063401096932975212022002541112452482189558744153837487856349481867533505146590232607376382946552552498499775390831624053596936301112425, 0),
      (79450823094135485267122885120740609588950564821395696156925596869022928613121938452454077877689344248660256671659288973438733997153351129691, 387911005632722706960334698659179185161232167125405921831730521115847989611178596169193513003398756477598992664468483021219090052467464673028),
      (134896188997364505955727945302218652150602038873550129924585036275974350349243689369598598850789682800810361387132755446337321615454692608623, 147511609084875690224766182800237795819947682789763642193425848465601755123984031936298124303901862097452367575889089495750286921396102121578),
      (351370661331541475889279728051648861164041096485454072335104829904200836938114188972559672617464329865447607130574702194727471311678322577494, 0),
      (301024411235881825585083714171555328521298262585050721004080579134500178686607861693255793002337715474962606738970754652703615990356960856852, 0),
      (62837186364562954371174465152794162627164909288612463095313101929495398655720609396129909092852945552544531161197444494173029116489840061611, 0),
      (261168124312448602481306286363835296753745538983988714542694964070563565352406260579656377250794988707181620973472187773106631660289046975635, 0),
      (295076750343613067133404803108682915410806504762692774044880079498935324521519078731550723415840631044218639273398169580123308051985791431245, 128670887586282375837658024783595826969622275432451958296293858797703408315613563433404634099228058990226108079636477276913667488273842512279),
      (75358963895120661988632338026327764389180144809024928628819005120747844432933392853395805035546725266057006522511150116296123198093099718794, 0),
      (334850925799732508822982259168265195709503425881281008594958468953816239535908288660993801545741673891201132616705398352648911171119186250015, 0),
      (130627466436577701145667577456968456545264901130925021817131156257799143443505128307821605961179704661321599957582707586732888786493126291989, 0),
      (353503142641393565955604781533044701842806254193682617134658349891114558523962177979730745042532598780815167036824400521304527205409381999884, 13531598919461511027894071333884369581652750174070615241441263807284234293746948984718111207808943637127493691995897748311173582591441427986),
      (371270246397124376792835413946442767927911903510344270529974461107436838722154769213462947842385899119841854923142861902833294254065271568422, 124335210653698976795940989107073978710388068247037530019701948630278745723924548262824876206734666209887787539165635901344236584745301595276),
      (151335681038414619512047323477548380357761003929709377015240360583205344307107179290144606206863974353599608577628084013388176029726058876575, 0),
      (390488104737714160311726729196265897781730673231843248326610608009696959323461595704347206263934170242663324617957701018785026500772389853504, 317640840431178911265317043122298990175260054870134342510739968088777198545005577359142911113652512683782320004591877201401503108447061673960),
      (365270760833211772213288200848938096089283380717338784906107893860886759201189161748483035301439853472690953962315226113694167920844234352902, 225837902644300848331433374581496622683520791842883820577519262882759306491409232197437936029659463266971885214952232733904167255232999793340),
      (160922286372556588943934920962801975136045423826704268367589070314159832856006560793175922732809902330187093110530254697308108852066792154678, 0),
      (125789833530667348101493262551606170327867142765897477674357502943200404191435981108763676657570519505455659796997978191244055035994764976014, 0),
      (2030058161954480045753908510393730721711753802133440225262464729587292069249649967475141893910826204142561577672315422238569232163243001545, 205419777020216885585215029374741790857730803182339266756576907396187720284349738085166257448637094670892241282451718640350799053540058046316),
      (132017919822645408784193437694695693420695323869332874618965717148223089026130772967029774716001642818919417078746196745980118420921710047424, 0),
      (36071525752974633283069082741077023093114415272630326942257776567541654048918592428359333014499152555671532438751660433158184372777267715705, 118899312800964375902689375536694393408764977135034068644370023012162862380280418353164673424668867596691696002778377299667440340402829540162),
      (118129566317545761587149922334235233402981413870188762880068483528705909747485634635483812626013697430922129884187377574997626100877750042664, 160193054201178988124043408065578549491058425693133815328620588225318420861426564700359069816014300760329934904018761734325113702901739563644),
      (240681257960704380632042977343079531299502703918708272927688991472102372870838078240989622179228462813109280556161473271714848544742035550996, 108468849003068120180924474486719021849628059090211135798685603127390795081508773020664037619142222620006038136868929301969292808954763173610),
      (148619032380405376404220611742194263269176888696041640133307143858876041790166852606220390793156413674186827680235581794045920083338431893853, 200329264734086474866760412706030561343177633380594262307435869538648771930671928726077817680662506417961949328892074458070105607584558319189),
      (326244970287279199288151154109480779219270918543227533334601329507201042357790878254053709261865655313013412318724034455809401949524603805406, 0),
      (135560134396655369877577533877043391945976457788497176781441666305332613229522533177767280134663257540753670512459447871575586179044453067213, 288392586932647752533366845737950963131296453144745434382384650806418541670289971026579310973287910856911851458623062002742916257748839515051),
      (252367811917841687622470346381660243466739172599307293474464342645444622964853465413838785204850717087915465252915378565885671606015243627712, 272379755361838900498672827991000801833595685442717485519346947843556982597749977946102996829590583449384866152253739005922424052189619852262),
      (16860356043628196036740496680857109637634584245503536126169190045179362809816841896872111234971247589724091904366268866849938387602374419762, 144887195062673353233049847833738997111618576564089314895930137513025849438501873492194957602696009562599724027559651581879659303094427208943),
      (306655361627213063714174292411113775168662843883664695216432834587545528008642133810655782546328500784491284703871446354286669243606764290435, 0),
      (244812925785694642680388704003220486705788577851146638698845390790667435001237397096465721517960962492036291662677935608972051532204374374646, 148821860461205765748765635639680636818221552727130522793895005916886543205821311641034661093922800271900042496602637963867153086416001538877),
      (335882191155660350891601228803848332104978996281255870635575778413463762966719847916725820005230819198430786936981666722989839487406048374602, 0),
      (12079391703174971781618310152074752722631970085734104359854947506985269983651475331445477789793018381030569858811458853688470542361692280634, 229619230415372564653440580492866431393051485994981163357706401239925399203474343380612649821406346393367009136937602400310034543970643813801),
      (345364545483706344046293080977109664059212581265356476560149767764992162185094142272420375831384184031528377929957600636717940503954500155703, 0),
      (210931782736694320012498987075095205295248055491777707629229660163393398154250123172783726403927974656895299776160799810978532292835015422674, 272239074696448721135177348185043437504689331480342043477319989015266237826082748339782602115967389572572607047005583762455364046241417440995),
      (72502784510232527078107981603687503874624178809652141646756392427983983051008611699771015407265050612155565421693779447530706941996825733668, 331789597579175184444015939487209611622242497892674666324864429276714840270071477061799036269679956259158359939555848727487343030936471900441),
      (276446896529593691834486806364723816927918425765225668065539553622224578998810681087229345445641679219552348754318661767172578708003733221253, 0),
      (241103829386459931631863817202521675251248662186091237523076629889075731927444317090041274448679351345244122683157802764307509865420719930136, 80123081956536953107733319279533364172322626230743935470526709200585483823401239248000937529015502688444250662906390320522393623975058502911),
      (344107324751749136707132774982835999102329039672268516074420024215270034057631259133192125119315561788447999602663407191887994848066754095374, 0),
      (242252633292679647338466757040330964074801623488333582093573933782318515649808028879439715360705734950617859384435724150471992490698814423843, 0),
      (283639925077777537347019364188074100397535871166897245618262858508823787575621797731236073634817478443098958427489863877753369166721486229496, 0),
      (238644210503749563990024930740394560159654423495533194394648234280047130317549242100178345946246876257372728035224268884436722568089677734418, 40642894631725387932766687966678614408643298784690574419061121425074214527147563737970961363578792647066041093268536627892367896688125497980),
      (39087119067963007158011747329515697749689502849695273782964241583894865131383607961505729347413207450890982162285726914985477818305806502594, 0),
      (27052533775545761239525360011208741621607000542042356744237494199472880892797893647550584455894061161660600791920393718604026259505494358132, 161388821450063546618494405729262308622672112512972644270456859350283164687125544050122039481257994693323024061803927089197241226575139038439),
      (257924851066184591280985370492366149609201470502611266625870440727115308982291077156980585272282240222077987738696709057942424359429978326010, 0),
      (395459530526291346612136045222739940293718372858773386718758818669914469364940393387591724938910120775666385617141002853627080374140707761889, 48498803356363567305631058458803573702721302699453157608929554405568545159328411495743081896111625708117833348779560259889036978130122538373),
      (104826128974269001242839814116550012040662230961261976538162719585583742964704373305472143777810960195156535134536705599951877459408445546317, 0),
      (205883002948920414867659992721394862205462429740539196671687099974211252292786379209059077311944172587523278884478261414875740776452921807971, 0),
      (230067031516183967752088598070245302072784958618878758546087496078472285950917464797547801193233382059519819065670432373584978122292609597134, 136414487036627319334750221107435628926172054299492839998807730438436552355082870864132788556713643501567546522068923756699323490037672259398),
      (62761516051734716160473529415752566540810411549830628900290843852398661651254081994969767709706528087389551061229955625448442575654168564441, 73453619948107718001682693773621716980148854109737731210907637228115487213491332188381839220945729949167472256445582424010453894105740434407),
      (97417875404028756868965192959529497138578421887893450444833922021869029664577103787556946036384239108994177396671139327395450770003899212277, 260706732485277647089171769368086804993148791883953306195416328938543657930110726031386366808624073119853807910742496970972917386954532828108),
      (305077060678803985222635728417363465593985917864729230089662942451772167357580815224642575412639550670504423451652815066766383047933086788092, 0),
      (199053501402985723197102251104498118994480422011815238462297276786163468095312453642514370266939422381329082415997458714156816620174469630353, 0),
      (94363049914255448787419902064801176038410517725883730639646054604687847499798214157482735589405774456842473634960018201420661073043079017495, 31253501733648981649211249186588274892012741008627385637642739841691060941452248764197804252849455838444886135215455529476494361295274136770),
      (348105826000038944752260868060044230078008065577956426037425344805814887932100227038551259698413247374005291438236347178753929848766406581893, 380683660511515777242229247940470699628413025697693858586668050146180922613776908967580629205131168006271562059224153011382085325458161554671),
      (187883135524682621794920164737820345235977716777980724904748085900260424253494656752331402381738361206453439367096218685821929909113962728756, 297210840221423153181696976827335465027896988053550199990567632241866604049488043146009908636131362663194009885881320443996727821940794441460),
      (126507014953754509778189533275965201933534635620364419251119571215822725719929466008639125013189221272778344952243137466601346308680583818296, 61346700890214420877036225974539787668629462651477556819764218253478912075073544733843282497259713725841874891514048433677008934648244411894),
      (318787623472477634855914988426559671568692695946769947703390974444567891162887513553934331550304326313940632378339267843598417838949603616590, 263767864112743700178319993256215453256484645616865278396070512614150885943842031131135839522990838936035390338517627507216772053220247139087),
      (315005583455633225420701503565256207541931897823309632841679142904668220880754783867163860050410597493257804048297881063472584149941491090998, 0),
      (129193422749535633833004139361909326680217283844677061820672605119920143710683160983485856143245956094686679004962386884360443420499254717221, 0),
      (227972596925419639463094329270357809258100124251925462632665472765408157837726709580583412385681751324402889638972409808227007907861176893845, 790029734879504185531333136801058607081126625276493021647465208950012517633851621484185446027981973015277764679585739567585896535543173564),
      (94569400999753151927295891075813123074347070600721049279037192457983410446287636092565272424065302299643761422447376711980626135971236378783, 304476421981890748608905278834259872446714299724882497983430464081014392320914836496330614777798556347232359162482327041417890620508357519699),
      (76084803742967824254661643017721053844443692819393804649515279219929616294597459029378545845665490266989642147625006058611104927906420171457, 0),
      (362296629079771757678109614283334966029250684836217353885417361510572793921723684250065268095893989322716023812583807658735524607009513433067, 0),
      (114240612822582007143854382395173294940579697924865088921325238247519047492344478636376455708340402908227106031773945573002620250309533429741, 309125472443413808244627080918447504131926225478094135238090068027318293509205181878600776190081411917332530226991666234414590410522004100970),
      (384228255629640727798421429991714803487135583898279516645152542513494169128517048620809844539805081820522001277105533413022737682090288728887, 0),
      (397919351741009424210717523644825273424019279506552379052830603226211865064858209467725409175025088695654089651525695738981284716932362522683, 0),
      (85684081033121305169820791617178849946685514393972997943703657303437291973397067239931548237371363968813968354443127376774371863015681574089, 75667740433028318381580069809991658131474426511204281282819964610706482220460985302154292563051994880764873491846539662387862465073527997875),
      (50860263959384775195686132494908329183579554213595026811261430422975527895335998795179640840693691579290487508075693042454772664141425630275, 0),
      (144311561748351562535862962972685355401186879982738439909769842535973495674018084278256122560782096930294359065668799049668551853427144902119, 0),
      (339169677057444230617099966664465203690854450614145030621292238569706720536292310083845034793542334925820823842704602207928123936791799354160, 0),
      (152717282142557424643545059298375075396504171778266262807408210309982925849256583567155869580092474555784719083808909078165831400703679566965, 0),
      (95275799900963776828492799019705233261215308407711816243614821126580270403246713742305894319892020161793110894282900695670887254763136821161, 0),
      (153502164366568244153877684962731654069855959186186897341336303241740743545499592117325951267164541365941961071609132256380559542263713296896, 0),
      (6081509942913049651331652928386960732865921444040217911672752070439392846742692764933601209368899215760661449719304095699029024699884624749, 375501521338412774143624214321973860535021390157803233761299438920969798080275405777360606067841583348265416583320353600375407714223964597763),
      (197599185646721848343627606941156771087632759079267305803886738415447603366862375892239178909065205676750054288871866837394421898787429783789, 0),
      (356330014229980359515028158109514784106820752297311906884337739758082094041333096678976377430300183788049149525052708021098112322686130305334, 275806433260348068007931705505000044255203236984557583979694431971472897333103201704936400389111902271050441286480368704633682276528996138490),
      (172261592819623926521171681062514850129020491446632492365097997253543178695022878403083484483143483678387456450700252807085234193188057570816, 311291061354927874257403214969106203868137462143963486997458838633726867516867430736156964216321297017031708589133774281199802834075850620013),
      (287248138050339850771061608303293674595951672475353199020280227792399939207051215851232480024497267999745553113057684300128155419019595420379, 0),
      (21956386219180335722839370790353165464583929970295379221548507505976130396456023182825124742035527392380260749133008029122231591198927336156, 105699371908660205785304713547907188474015358833565857399983121956767481950281939066519389260184970787432495654575565442501280389418639828180),
      (31660890638735975404584671645584909061418778092723849353815468092299252253801986448160228036083143465934830254085477206228780184220886317323, 0),
      (320957990513677082669330504251126951584555381968328257477145690544168891890046612547067725025508703829533626049514959181414651457756445580060, 99678421546687112063275803119682714928097644988509380498364083522909179996701928841771507833580446213803753292089065953233881775325009084191),
      (184913936011895184723623219638630701032053360832015751248802635736607305815295092800274733611829846791681173483711392122530972363611516453923, 355844787852931418862315689446126036020244742594684283645718488623660943614193870183212421931091635714715620765449677222779010202069370396108),
      (341310625475121925508597928728014850671460388699976424277481078651931207835191460191939349801829776759334642443472971861217206543389310880484, 0),
      (162429395940731627761749811762690687647862196562142462393230127394157581675956203575955973410761973312828783479402674213612515316923082392567, 249283145233340213778037608465357247728138128964910640985188249251978272978624838940369218171889873487706515967940582399613055053381431239597),
      (25537840550667991744221123677609732520615621471997939363305569423588860760779112105989013369206331954515176584705449239932063789457646121893, 0),
      (130039511092243341766090945650615973750957321183882073459076720504719375023769943769763519951677911910152900747959649510279546383624359080761, 0),
      (64929993428584059976358844602071398923209909468140712887610679996470876423002361356671277871922322794500871722683536346348672471591774067410, 386893771636028089968283248650332262549980453614609265259995701358012890189679227431186683390871007778118462223836183633852277929620397889083),
      (35742545193908412306906122538673024784778213705663065641443429804338762229969700545371193090970073036814205878940723330186493344589527970532, 0),
      (294702627137782594870519411355602072196099977439940982214399259199995217485999740187958253751268032616429432682122186272605479048886110334273, 0),
      (154948131594823788665907412410811455733163960209256880567476548230181626597310258827394851817997827964301918617303459028714487566504363174671, 0),
      (373875837470475385171755819821329204924607389753502054959793367810523698248899744844776072354145003553818546958838749694406685365082183030171, 34681414610863717530472598530649196742468548772981104310734712100043319069927627363999370965668722017952360354431624827739907575933266905529),
      (64869905292248581838582824349186480569058846228013802973545790456627339942308821677824509327805366484621400391547602761450889945914150080163, 0),
      (279237647835068081720643543444289829043854814837097715061167230291324647741309970622185398675373840920745974651246450238239191386256327912819, 69951289015099870666144347037070012773366809323437291322134204861169173064096744937473036030407963322036301625425634826452350734599542391916),
      (72773705935412771610356542901900892898371938154019541783201993305177829672778931749443426654093045827243456348339514269834026491467815741009, 0),
      (216546658179195098298057579535822193764081939183346075606678489369887206256597956446636465813817852731729318016118541371408539353581757473284, 376345119351487060299990742448757734991777670037369739332974306488374744573695804085095440903573987014296532039434330091019546357502301387457),
      (88907682163196718617165718650422183731663739846571234662874561782445781495060922373624989685514241360039863366399737440883318767161454595213, 34728341974994936892591310118963792293943790778412379752686749783223142683083119141137132268927656710196098147013450433295437325513419255558),
      (362211604955450900408079811143291864900375288983316790521430710355442254782564544569293004636577669268669172568291351648642528137982795395592, 87680834047455054098263269603490463577550136373729436707201851247755952157374558832860310929403809010595652079189612747757354066317247860367),
      (208643394821410975602633960390364847746755680127879750328135112316526768355121075109182183211354412367144030313611021336176602310711442528607, 0),
      (313247352198648817577475522554686889244847572661017564885295808456596986909918535403159285556422824941587915820548504312838319844566668449718, 210637732938285127329529203636266149804132845440918455179475837284327607445948491298714108361533174550782055149481000364745406565568646465881),
      (305514583653900330430829703991803871517193160707736342718698194350111558633501913614189105188342923635772779423439013870086047576587488628404, 0),
      (282425682826581502147617679034373158223135404053847536942505617153582795964510196326592739457620345785675784661065972455230687092730489053402, 0),
      (285925299086986011903729729754315689841362237342240089793159059834735290357603793135166741937376250684589730998801396273262798381683165040451, 0),
      (306404848974719574280663938183543779883472669726648114189953612286322603284244165923897744598380965655943738761422938901084659354407723922492, 0),
      (19104777632594763499997678550168876814266623335773607808953145010849040105504836484668355262323870381557653858939422292602643492805282278055, 347427635109973577014101319438707268416577442340768667188393597968652925011082145706718488047294227948502663673706006335297416565831505597228),
      (154764680784762808150991051165587056289423241192450623840074976159674697955972587436648671111155567529217288558645456014540191091857297196713, 0),
      (176282120549106667151396935096977088569857583461270681421197989833949310143719088755534721838485461211851587682672076855679167661341201044518, 0),
      (206515600928336513634036187539116687552870800342243066878898194210131828662932397530996950487172382555650390335754733180149864495203564231730, 124826276109893064272272707057042387644933680405086400302766512612010989777789535920554494086220013491596868247962558021531160048153862651086),
      (239928828207003678871217821676272008138295356749705203692488634769665082106208183362440493947426626796686658579634359022791517959716551340162, 0),
      (302690738291095343179880975518808280921287338462504183406646407453595676253840919666595206466808191255417741513493116005005815648067861919085, 279675510841404420176365171110587396826487059128085438115034188969522655956567106024081048417584691448639575393401493055125611999617594644562),
      (207941251411509184174987760937075211973810127564707123698670195497790565213428563421957781330169693381881138075670484012224372947785849250513, 0),
      (121574418026286829445015920568535088034672314254853341617594159301118190574022176959112541147888123563225224241291597506444665060331356654250, 148748481247908372870573031559904002476005802778982381079509608916664773155995132874249325792561031751436896585361470926169880988701538628756),
      (397330518127671728328946452042663853745031975522601813458810648157553198141693338584424521399450885218979087321481914179442261000480720423363, 295248721590199522502895884891441436922545620113964441513337259760370486256324507957744306329394394710254386347166294677344744768591869607222),
      (93136809108638433421998738573550305559563864354242833905117050046918680341742288748220619477660052520443134970012737125408514833260792151315, 0),
      (74393344945451335472998948199654444453977610426509444459435053431544886439127241554907858491841042463471947413408911245582864493706295583781, 242341597377353760006049826082197160519618998290163483904171365961696518780641136360834921788181290967661904700861666899253000083903282753079),
      (76967691313700659446292485339823314955079476795701839360190741413724700456616312074566532295356503932608416176690686052110784226573847302670, 0),
      (99556036500471138170667323055225661524579409511122065977914945802725179658321009119699457178957840144749185776860791121890377422977839716005, 9409695142812879234892950446281417562240994367448800789531604266673615628800075588993499808404114606463626501119831304197432972424860868419),
      (140140015184197221758042696926287236343258745058488298497927081305352478412064798507826019005988348447336246238359895093010391932425236807065, 86115095021463277436235111595481174131910896825792171029863376962043264309689590676189550931667117337428499057720294441249375460544828906355),
      (184968008955746820017406779482904097133326038011038200440583609772263674026221295711846784963924258309217153684125799259987978746803885920619, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 : Nat.Prime 104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 :=
  prime_of_curve_certificate_with_inverses (q := 399869418023331868662295162818989951549468482446826580503730450129011183534600637947462042143961666699844092322286186546519460129952935431323)
    (by decide +kernel) prime399869418023331868662295162818989951549468482446826580503730450129011183534600637947462042143961666699844092322286186546519460129952935431323 (by decide +kernel)
    95993588757744608313022964653779458359014541205497685948738619021297192023754449913488265011145052021384533987110326900712335747658949098832751767272 57658052926602559300057482675295975687355899519516215777006954765356485888263092886612227241438455567888182025012570817185134246360035140245808669075
    49643613329847329694740509606634478236235889450838610906866892578998290407165017197333585236389993013009421742024653575354872124124788131154974301376 50327280352536553923940962411525060694810255854256026858839702512151064878216967828489039326804298922028048184961973777503917103029707682686534097532
    [
      (102933362826712685608755997504343819175558385033886383161332830314196323382510961440922073512356682356891043265401239076341323082238716466338479534589, 0),
      (46864606686714087488235633129216948944611060402054071515573669496172471976903923340607790567363479376935754892823505875240860147710746356424838507139, 82583753397541005637172001475746109737030804796375822096292344206519732484051945629262881894763467293966736121206516593795216499962218399600018504822),
      (1567212218647540806161657980788892915002221036796836793596987857518832125365739872894391289736682204678940400677639768436698549251183436060120000579, 0),
      (67668329132167744466101052879075222650705427200290421608740396598213232567953519353654453917063614243140958893088741780065405250854529518168096488588, 33988880265583879275903104451396980476493846673606679144788500934562025070593329269911147761065758697672496430322644088130831828484194713978053614820),
      (55446236126769336976202460347640063958592660322302714384040728904355652851222341942696110130493000994397221345425086172466267353684731991874436513092, 103829585260737834449090301840506683429561730371137210041713505356746216326136278509654044110826210276252528010602136935717518997619752636682403791927),
      (11501983959774052670922718596031812938739724140344487432719159259330645686303894020115131487916714141218760642084468001890420352396455470504067040025, 0),
      (28186754882257585992024307145548616832257111098546674197556686764689400035089498270931493250608280867099129315186574838793996810394701411479949417230, 0),
      (75965909376347887883630710856840397005781465807922944751566211722224855517016682685808218315721546357818956359970204560127662890043940612819303543563, 103158016205183512403543899348188226373620783890813144528295698529796860321108614403684149971954937387780235527253570702723467065499487770432320858170),
      (66385581668963293918386211746351956127829376659503106883297934521702012275464565680618570166400683827682984114043131109438424781674995359501123330881, 0),
      (62842661729207961061132849329325730675481858150307547589242871109594631466964151258593372447422198981308425762346688659652751390293220440650278581767, 0),
      (9490842933761795368015754531106394632309234385424108373792685812533809266841838231917229925177257455877177854695046734423592110279754180367907822898, 101530102441411384588356889753384984384059629579181634654581668042277058029605224119327346870727012386144744397610016684666252818092383457689708631145),
      (50155820179057646206212987691121371481509532930855781524312022808705193227112497446922411384685986329056684645262609775787300914970136613234489403573, 39225726444455662732388446817941581032197273238683639765017086477781204046024888516197750014446143151517702324483782486407227972940424310987554594020),
      (40567371488164285266349948015900317578176876084861498913643208714038743203815457922081909519542643590851402098333680281938891103549752226591881615877, 0),
      (70565366328532421128960109232479591056704377427524751853602691179399988227392498190863096101123482738607595517246471182557783982477682228629914902779, 0),
      (25473733220804300338719723165453336881950521081848705493875483249668801497012606986740075048957228972824587402568878293657980958044817906818670034613, 94899023973242055391783972972149285563839195681919704616111263717976511812719497503937184089769444665819516794329180887687224165449717032058602456889),
      (5179591932455275212494101066463046170987725300517065318021707791035339567709483310608395863568567902326409388633087036776304517125765960996544910239, 52074285321501375756642618144993131008382373554297745338300823330178801862810339493821120178253625937330617563660632572307829973335163487179941586757),
      (12477015131245758931827213322497376349794050803997101972859481255154802332294082772224565379383767118651067508182361550807361075700608718650941235708, 91383037203563873804351621743572340128251274554946826366426269459612686534602862526190836235592934397469120533537504914954256725508219115441211703963),
      (52350946512376426867845902076873305152582594573700462844622344803618685704867440114117677760819088293934447131808225865240010677379883881053203017151, 20304219011158685996189375188818325407962085184952268420675272779383839304508656707880723634898493010697537746303838030333660202068738584442783707738),
      (52051668013088113884875366347323664160019111253168102027211736431694403967835220262825599789270505760922701326743074133971672893526609507770137041875, 219035027212329423828667386824147184959368076543300003549708925895145350836624548521468362843014561217558890589541731125524208989427595314979293156),
      (5504350683663375923557697050498516243543742645543650848953336483752965835585279074957622963384020015053757974951239956608236327626158731362082066076, 0),
      (70677033483428920425141599189540969350209330346025583337554838692234862886697168360442659429394360578894253668815496487517258138707562068160347071364, 16993394679161849313541564320922790586215892099233015246484150865728705795272494173581275832262870910502486161969833311524172625097566852066459322364),
      (61204383461570187269532154493600821078298359966604704639601256328777619986802797742338879642164222793607142469227192874817318918154197166259578961994, 49665007705753834096974689178463174932735880039836839018135394182720765342375782534740719296180851131340592084560289823584617694826386703934942819122),
      (63312399277827296463016947372784301355030021134567270251727655765373495884554067618396241611624024080710546600232133838148611924796942543054783816234, 0),
      (25514427071544219981126182903094258709204591100221124161044359174850075103706326100237082028174515393288567070368289115922563696170857671938792299912, 0),
      (94627373457132143355445469842871371323460558736171342984287995036999269788194565864755393059255522466660232503135622505605949964344383150791650359431, 0),
      (20239732905174186922203487884850125622377081298403765638478546056028813492234951624973104816642169468134012282263367073066508984629669737293869639914, 15273911262057336702628788857386961786095642918960999222958363075866630312230595141607651738195644368762904061133475741958174446028748003527582275250),
      (49205958388071136499766960384343975767878198261596939247747222126440669382012406462415821780886612017460146307612078561657654439388310498187130192615, 0),
      (39967281647531170151788603594479354401073071314884550146581176775816819550903983536297040792735411988101978482572012476100015510828786155220987958763, 0),
      (62147827769840649434016619111729860138266914406514989788687005403692668312155405871487563813778170501493601737720791227907055429991806820669532185344, 29236038327873205295891339117209195136500465503941596318340230833517536291320852399477834800979904606126295771414141465331681211608541771914283209330),
      (2172300654323461673158914881163836717907208298309348225314382354182715021207500147122183504465558939267825514550674294057570606222069472308759141323, 56171189111250988719220786446287161572554845972144430254348611629120658753835724559236829168104281214011320565498713493140580781703205573599154632759),
      (98788624967300883360041268064937134048810826525276541749779904086795535661687810053133398730302060758810177158299010857495759837099602460771936505239, 45516073197007114963566963868277783880801799592590144190229831163880844143963163117494551703009455510205304063897312585467458775515045599290887367627),
      (104382935133952741499205663229898106268926199787933194385265884410636893965850912634533450569709145990992300754650381482645504935605654447217141186431, 57549598742779621887421304870324081955684378040559866668817992814886539302649504901702530736416427837727535061970742108504871961198893283294623314291),
      (67103068475002686307493953040627275860672217074506046978053263003808388917790270404557258707840864589303314967846595564358152533289930197055678143517, 0),
      (67073770781369156024928284714833997792286674986803981467478840181178435617465870378289322425047433274863602175011511641124867539990845383468347658974, 0),
      (86000635420360623328015134790557879592999755987494021306579948362949240827451749312250954749966200029685488716099519788143487945373271286553135058396, 7656980424522699898470624346269365979911916791310475436630269574490781818710968492224999955425825480765703393071642272676448962089010919515909202021),
      (33430470866098907036885463989775927234596814259103812123828333528206511279610399095905129672999020814899658002349155106670587540608803314664133939251, 26650441035840962400590982062301007541626971659559167893202947448191466573062226882107257129293520137293989466779309102875372006032367896886711317533),
      (83279664766510430126013833198976300056709907817607821929979711687325097521095860391006843863275605055329670915664366092364723210305966848739164713186, 0),
      (64205729984744724152479150356077251832909199858419988627758153259764869138995906057341763165828833895661311994405870700067736833285004142652923328718, 98448616411524135379719062327324390561269604923312139993740979054207945692563873680566606854041450059966148896338640713804544656875257820703012120141),
      (2499683768649555213086250056340979762450478638024285453483945270104764259620721616732453580991536889006304004648944780124888223238570514702461053407, 0),
      (64658423788436384699990849416064116038225822418972211220137776769615814312064538140646350988029996988923016514143157935992432974318988821802784254240, 0),
      (39325029782790942490145091200477085923223193126231087639790859716739198687755229124815016909255709478594551061784885609830991224355070444092087971241, 65992694251039433579938474364294723185486019696285985097363588643340072999129891030299660326504544265640379447352567837759693960082363349498706428096),
      (47173291048418248458420919927987931638332644801454790542574079750415310145426183932738921675564414544072606264819956113439107480683266492887189165857, 0),
      (5051653350577399823758283518102064012959729502410252755909079218182828918023083915306769334970956799639477122032030379786734226195072703210797793131, 58608111725388229819790706784099193329031330256251479015023896495953749943411566110784804454357498762445830449928177084016508601520678314841086959114),
      (65352777006805367280639895481146708610505708731249294207772804943316138662475413995272984677743047707002746073822822719320049441731752506882592968568, 51446654053551411969599888048956520019031010315122590793917765676511599979455131996502714992070560645726369872963938308170865339245160666835920548949),
      (67355518004359059231532406084671022590554362773054362227313641844299439820873455604561770988673116033257884550955906888934031571674638955182177490410, 35744623761061757455194256629549701695594844589286838281623121987993765080155981397227127250842751994325896494337205700170450326262422279968069304048),
      (25855615914391140526646131592131532271893592163675970739060145701813203719443448877076425694093234442888278061517648296710194451312814643406808783506, 78798157582761649465180830554992435377424086753493064087556484089395661611195924088521774031296659541780699975381356650521040173985566590839866702150),
      (79007067067161613209190731233911536759677648326996885341118122239146135320348473068635318664226033122571434187114419328322868749184546090830323160304, 0),
      (29487788842122758299285036014917193167319857981743494207328107178217333793567326212601870582325285028847552506192734784287216946247467130271863975631, 0),
      (21805004587241672533736784008010881218255559588347331842016093699225766965130475243542763474284097394371451456639428513642326623542488783073649473753, 0),
      (2462665174657573677013443301798970601999503702441411471535412135357425139854900176205524504289620826408324425440947318244137893073264892344955673311, 87240879506937312510814933578578003637523106983355412158769269780617719502925733863426501482443322985503656044035222357217948189959279099844593384322),
      (402330230970407114320359146736181750916662906214221000382258065433082171291992729585892731121103059546643597935515639981229840923547049900019579029, 0),
      (64959125241178258897261322371753448060238097692604429812487352222140412846301838627243484545874766244737631586859990711512539034005320532799828949379, 0),
      (70997829995976188622081540370888681742872154031534847262211605520441683333707897357746337145376638623584830688528300709979761794082874626251448773267, 83336364754903025374126446501951497810766872085556089422565417589488609355143337961848111369015434730492232417589925172376024936150799409412737205290),
      (61719190855430154200544731450146167079930217883612139206634374291750255750682473095879586518605296903282851231361066070960053231088354335411664648748, 0),
      (37610357117728325589386970250137270605426105566232996254783001050905735434276929907892499450323906225687123797713607034012359478592447096373727030639, 0),
      (16001504470329888807322746981046068836552113494073565825869361712456800249783711815836516273648309245809980278562644754308563083574526259670386454318, 70081008082837962084348229856381794425310268700005589084166199818066875428099562834135401447067870322678215845065375016530363595018713910443399638352),
      (65389629499640425224338113888635810475142785661325918464433723901414413458417122621763150120192056921946562373778203561261619329980209769388671714046, 0),
      (98343941804312090475633609095316838030134319504289331235007941864086578914396616052541125857721838097361777039901331853403608225357472949469193039694, 0),
      (63054921799885965303007565624402579802221862877950091246869596313753407259455239159995242235367554407392178967753976640795061520956795782609942638580, 0),
      (74433080129053333846882165556807728811022338230406739039637314137796645831673919091398010472553672702720741040707593027851683812492111412457874730345, 40162852246981924184657559844612673206663166559977954640808050675787948693853201881440872168603936956912302187256789224349964323315654341130445480934),
      (34718186161965646289034658953500413927082472718188485068082021999908327447974025599130466212202139430632773809274209195738508623338471445882054071550, 30921354826404717778079657298390010582937940900935684051725006786453404091308293684913753606385017452920997509875991852038964180086769228082518105561),
      (73273670039920101637066447419975122515953877563472046353571215442507155324720179070691355301054024907122364076736741810273116651860640602951623061541, 67988807100200937228946966592473350256197314183802655403154608676280591093885242180299319004207896295472473364245749674987554117578984440671263029857),
      (19438579397869405524178524581543381109301176188333132190376597727128686689650010510727317428094209438364748132619576451037813286098257670836858680542, 10187886559559297110220618886781672395643738315650867989198042580264281118618907084015066424102969206919021703611245140925614824088509247290952106540),
      (88345654362475093194580582608754894077569215974214175176274586563517732518194768282695350348796889039595601561121102203816360225361537468050970073130, 0),
      (101252521807708551379128343615548937737648089657502348079933930459957921291773321301726380937756473181660311688389453759398789683343671091741162028011, 31861077597476226703685091139256526533380388072871757649277131811695820461254861994725142757117270336912644598985961399843666900238703361800469731533),
      (20016653675672440996811193863109928789893088050007153438915269016979471301891744093344956792833709660342590422771076528173250574360737214724509773881, 0),
      (7355832454372885368575823657503150724501580107155360441040924711174790208758248579531972309786580260726812464039838483427022262202135542457049062129, 0),
      (91560161089816645756909601048068345361012152083619168091927279071671755369836776039258677976912407124685995042571142766109895213116111470711766284802, 50389214285039703945843202851897718341137802130948655226731265245251987798239990068203252855441760974150525966392432120943053640072126391965119687318),
      (24856046965373843147634865461209872061303992320803293958291560624856748817894149910144805623673992371677898768240994717731458817794774699402736330234, 26498747803428104523955300555104710102531030403047165862509594500831203389078135979005535857574928775071445322672050732590701384386830372297587066147),
      (3484299380379402762096832582963899388136570490931424182378595966914614836299201058657480357692282260515614565133322169689699655103845018399629548296, 92193055458152574473052445274760615077985496660704340854310762988579709030543412043186365403638302260027206733461793485162555664152456709324986580322),
      (9088361152779308201367612181786889366988777565385547346544607930398431209994241583451770222227430655387304293932057116893085908201836211468851867908, 0),
      (69952431093801467879066533399888638611191492253815939074870714626638324937934126566142663644763375053376923566854711828183886090435073920884129860429, 16882150783847723171340878683798109220650920052210805246205168105321114793899716403916644772594439478562029484097419120109220327493609413383353618107),
      (103823403200613573606154057728619635521950680277185188891877414684737159870273250113626725677988920468284325003521173826375217138839797291943404997061, 59088984807406661242497875162457998382040938453648036689822759974356065029361289679287285719516294838095560070443747079947353005860294432341748719858),
      (57191373657341442535401879227224680004298086665850435639034831715484326838946366753326620643358445678415402992591070181125262627313531911744082738366, 23852995082567177499348364627028769045463161473697188333801162387017602554069307657261356510135241331949964170602983503914282035046435889304548344268),
      (87281891271953033155906754291305253887654734442520380450425217492571796117276488644067700839201080565895834970720777108978166712440036695407449055141, 0),
      (68744404155572934855921432469116964901676484756503826300675697240267666260488533176755688997698227347103125204240265736387534816561370369067794150162, 0),
      (36538483416765925499436899661250911281968532395826034624548162779958023093039317387331137781893133198730212577137167283101566368197834892802039340977, 34807137019383148821302923990499563785133656641622569634172937598748642403752312301076283600293727131101679291268725639482201823234193364597490589432),
      (15489479098770988304335976280323095121317007521859876200681697005539584415732344937134588501525633668591913638477778301504689246842518190812977992603, 42642363581628384309180456234664583918021692321162478874280590397262686492570693522212687054000526684825149639982453613061170501988753288229609004390),
      (39700129284878393040747475190132388937888456985124731309399692489404575053077927527769603385149153271198169213136056624843065044341810344844044131280, 0),
      (9753901254083785015284683721402596456812741110065906998588056775667981365339297383106430755394502895587308303820243647601688181462116740551701242152, 0),
      (58005699205363247627285998654367239258895463128948452809695758579442546614362028437936933854565945830187088281468294025395053100965754327947552830630, 80316329711339532471382567169918619215585017466689399182154707981926858080876352970165501792600884624054154666396017941284889268735022182185486752512),
      (369045191313780057487757785053772177498930883723758053516511439610811905580489306320011201656983227629680304169709325104904115764959866860830470562, 32486638170784248302841372013558438450735570910547415731616663581028833616590736180099910351823739703623730453027681754261360969402404379701223844577),
      (48417854145732610724563566540068529002413773516701211297678429162735130151191491141755014205299762621682595478362995435473981301836868458662119687127, 27552394797428348274275563828674965302305671382407054247326193823592574536470248369519202112587679844920723321886076780599581246672402299044888085943),
      (17741558580021557687299893101538047251472449359989728085690628307568193903524522409785775508679599147990991507462453987814620886277437919711508884664, 0),
      (68413032546826122022166103539385389732476088691614329723451515002990723207182288891810367340679919345857541622249772760533898286154537466917677703355, 0),
      (92733926127576425523248197043031390199612531406397868915319850099887149911548107037440863047633725640632811923960081178613205270714209564320937030564, 31361865524855636704674925520300399482260359479049836075538572977587435711461288118913099660587525791327983326053142240164826658172648846942103508122),
      (82793537102795859422121441501922039798127851939166189459895334027235910858424383864295987709147273931632645771002807673281926372884619603307875810152, 0),
      (8698061319416404677482186040716786646321750153562098215174641971459829146817800292852249387486804228086580537224655964355822666617380650141098266146, 0),
      (51078679455647862732873339889622789108397328807956540238798876079411520687286712897827268710650335333387790901637774049819645727129477975719363037075, 63082221159157131149653816135657932331592159389962510991342866666195134865866376668288562685554954950766324027109760233589745369716826916476730122160),
      (14271824582024431952094417076923529828647421100271791856984560664843900132854300442961220139033583376781594683571670508667025393766861227693762830569, 0),
      (46371623998850426919299122642421587161980519760182367194443672036660264631449491439589255654083020357071968826335766957078131025011073846398820593544, 16899917816154035245862421594711627404487630803000439609095433064042882185935199694427409459046693738961227969273209673523808949911431795718490142243),
      (35198047064594059972639145323559611006649208024336322612867459854867727177933471520360626030399995225786643240463347035284058058814039987805612643680, 6660788802504231884699877651675141596602958668589750388097951909886227352443216439658201658434202904210764929377167613531792752358224766633453839038),
      (93267565876112456561233980826871021860835407996851435643214345161062983938232014786265848425574770639413434007528554342177725620295334070519625340653, 24696810611875234680603892073775911727690122086623247259873086347217902712800229587306835498140700278807818020366427017340150823593311238844190961227),
      (58253930830374149448856957526491257642533990907097158457729263334021854483603188353734097903896086194869758502125739752785438526250076933896267857606, 97878091934175836573127412322245092437499117587027167562716586186485880800185993533001059171883560538880006188782533786602891394292068924142038698388),
      (68534122686183310494610688037116764485941172955244602492684550515002739404067178139876343544408322100790511056887177311445006342878097741345329239158, 0),
      (47892729893606677650309854679344223019255604220523634341997959883306260920067393195140638774954603143558633852640058463326938208231017825717317833644, 0),
      (19996593283148178042634938318123398022926059616004906717485498166272472513999691637862168046511184870800466927990623843496393977711621084765320819075, 15825340762175514399831955707614856773552584150043362886055258549961930989224112363489359981872229713332224952248862395309550586249522241083180035632),
      (52307920453349920782163435867220490130680621613764876371051509246666727963221559172815188228153249806303552206879148883915831254837277922917111078077, 0),
      (8883812777632395961277014458959861844467267987010820837597759139674898349479696869804984944480440343613341159137775911764494933221974928424992222414, 0),
      (102941072340710773557186833790431703613567322919449495968589085910234353658222498478482000699065450917753538585302523073959089824418454829850807379508, 0),
      (98782148666335444373340671969260258812574519233304884954430507914726517962521115561804431716269202466801586406223683826622995692020752683416959272555, 72159297419532354988073310590261602297863563944377284181366394864308218876673151859447527273070253436231434972583816959437809814167242573008861162557),
      (35543928152093044006847757096074840820524506002395495756608702617845007216453132469443886040810628242555106016508868378686683231283717811774707366732, 78043716396051233233882350863118120210176208788290228195481821239235981944928996483585902439907309369055025413030904180944488870297423548305008418044),
      (88686164497500532884620215166917901510769951747447796877860704522075899942965040874585699285282505920823182139664798476021973830246077036177937312242, 0),
      (85869788479614837481831442242460041070509311524988632558035469061268309980173927466608941404629567462312417316665571360511270957033811583439232518508, 0),
      (68454990867260962628184399996793972834515105635799324074180316433825991298575935013691769459171976478202099857016339622184252297772507755834067752963, 35827227548055373757321437136849292819314983215298748844869875973670347166112746236594354320062116315271082612804880650723583446917807851492530347455),
      (96913893927357260341721602720808863522473277979227907114147431165321628307351170130750535166870277410055480960313144475739054982759851334445961762254, 0),
      (78400674567104038734329438311489248752738040530312738453380706276474099175501648850462190130644273965316187216969507028714463764929248182682481919303, 0),
      (50070840292909663564077492172353443196222757326628893945970656417476794196617296172767277723095888842869083137474685870890713026015018460164693332335, 49342501329532150568050165091511655341075931391015438405009419681806884751041611888352200130600637592423775027669076767388008798400564785448672625475),
      (27087614427337465343741040546708731383451805638332161854981174887014255265779685928800361547327339976010100136665992389200891428599597659884467165040, 0),
      (47245240972319626764721596040104265899210425101749183915053289293464323855732917733276860105546910791243319534791028097598125111577957172132569296467, 5122711109976538063799757169116809178649433054159547510066685920221856943252590397799829010118239629102709523190223346284360187071677908672848264800),
      (19361930179751449891260585418599549193127549148948502965751450955968786431482980929376585227250202361428892576474596785693935312145465827583804560393, 22186613339352148262630537098146294748844745318354163338319107540067288441129363522627341883828913719680771839754137923061818011522518339327601760334),
      (98587090899647683825053404255439126916582054896855471671845551663052455050609632556127127709008616683799900971363873188429828348716305431765231377413, 0),
      (24017108473337532669887674113174233584379946515579031178229278971327812739282707855540849357809525576245563375620409938673633050010338469789954700323, 0),
      (51098588194266617894597820098539182863547452248004429003057456331432677683785885481396547594120216893655782453442935313295007494725943412548344227774, 45088690705888817024218968305191575505320543961848142307864901464949627519438623524805917836957686258989474063098306049570486725687362205848270144147),
      (99698443818137651176991418518544605746200960976118583531647202066796951039404499599492065666842558644002433195768438414963204559425964039493739911454, 0),
      (70556951079476948251332907380967944479843725470340742120650566787460027733579480841445490026835402672306511640998267533349191708925761143999491675022, 0),
      (97183606779050252109491479947441030227734996413316840101213201178871072397043955870017452330098663749964748412495569349824582000343575584218057974039, 23069057716887313514974024325421351516138192625253619723300906053193252622639843930880585621048784606486365432154053086666230929073196320611263385501),
      (32008057825511495517907495859188661639697919760337053674475955415922651043951928153936772121921834720330509301188440346800291039576813998359824590861, 0),
      (39724189948751577144317542983063844678133246321271011134449363460560305955268862011258735337296324655229497532613169989761969077541920710566107767105, 0),
      (57259966114657623067207965377710057761470570563198032763921812643150157629040062770265860637467122292158410049885214592231636691819833426131532964469, 10768811421657940653690212328932682474709257143350063998451368380721729991722985225057916964987403340174852364684612501992765032861965314511391525659),
      (79406902075022293730432550368334574539565050173962440627788465480564901667823057435702000079954297477966924186882722113252745010008990878501046578089, 0),
      (51605966691113037294564917085086103364745488838830775191468242155203302412282085614663897065900447426675087749607265566341568058706273385418942086513, 0),
      (94005791071027363440592718530850412874819868770029675462610031431898694224001502944101532830797124276558550602248545142421689853532714177509559297156, 98444637154364898265188495942685215819053297775186266376967795846154735516151227370695298696642060455913213848740857422705295307300591935133173486420),
      (62688198785823460295563411266429858426998916534785092078177790806730377212484912893804197846845099294864664930895029472582888210363294855390119879926, 39970809478173293841826215484040027423611847200066751190325089797264949381335262685423168213221184565655470361194345601535877127660240332641046713798),
      (68723816933332909815681450284255803335331446271602241623096407455652567978226574442020971109408428590099351164802191053550923033966607406864014974696, 68187731763184104109399385827373768716269966819659530707793947814672643064134551602603969074195039556652241270457801729201932317176323035614252008738),
      (53815145694773454582864701279357159700718053054412733393376243035396774274215045794365117808721988319575737640059436327028136141142042352727698260976, 19295284031747316104659781546289139259740075750216322996863873539096416305163855060424385222027233794446958010995935535353983683325228658186669922539),
      (55886223050959732765949124697061549762740837994164051177583276525711363917878145241649484912852186461710119125309015127123797327577902198922579451625, 0),
      (84546421319447171695579556666365035061877745271883070629775861669446807216624726972160246770148548071847105724358745422676824301769715494315763560897, 0),
      (27629543225925081293322914417311760574182810564887333466317610428212374826366244314876167485352865581066786437047839574775153833717182857943383184766, 0),
      (16305448941186128926056161052414833400752466497056874089344070706213787907786592219808457727435519393631647068234242163588720361951926575513075415250, 0),
      (1948547465087511769275361951777772065861741926395276197116692245216558125859307488963904952181763943034534131035853290192171805696286313028869235405, 75180130480880610994644876724830411043159822744530491292001127635568460749761932863026599903615092087945066319575989965506780668682968930309265690514),
      (69235080872757430202023684946635893414008122111294739270560410189920707328766039050607226326800085337914376254328945729838017742933564469252244702243, 97720517490346583014928831584048530586025670097924818133316937256328081980073859418110155842531232783852868532090721228110051562430587988226718018161),
      (39562349274376888549882159792827226602059405615470147227670484358343009014297542261815856467654522720800049648824917228302271376859467005466597558357, 31090218971242342257076679614354726878361251932192241396771130539960151625229116028398488141959453071977411869644953038740051200152549973943393966371),
      (43189462816685306260761433672093292865371840297367790216603530644637258111338166704260339798607644644503218039947251350702088409302029752354235809538, 101795131703353802950422845415228641979794015190350749806249485197796418993599898047143963673629757678935574411995853888356217352529193895715081480553),
      (54694845485182185458662930927251896670704888181911149290199763876243828565245931024438595364608323031595259352036117895633920619557873512946317023275, 43185066075916845313464575385238579814217031624818360486909580509930927454253550457868933863854682470763481985455629811983947604664012750055798402833),
      (57376626067899499344022159279304573036254174716695945643447724667997696087459376621733247282241449215996561224370071375541620013716684096435656635750, 0),
      (47789257919158425390246912379205616769562403176305839260316923980653157617771889094848812729995624641514468187619322203946396716958544589391745160447, 24223738720831523417868750527043960885155342640491492411506207567277882855467467580863552132785876233327024332032145453751293202553342892829782250608),
      (26563342741261737102350705064939979523446004724682443439408679848960422385874284345256185579303849011126438090304812306198370369993169419501705125381, 40156899926839409647071467009301763885706459257650085099449350350739357235639435648949153274814049860196099979386436376195823801839309672170979960234),
      (91617134274001111472050091890045930416272909709784610561494656065979951910314260591680008785334500938597466821511322904688119781304966539769402233861, 37093462151389104332718337723756813215216168609602261384864417899929986845926242209119396218339429823985383154070486179563681975474317459357088009794),
      (103492188198026380600658925385619724054539466428701273046279997801481637415572382599705051048519672521704890388983394258231609134687875170163909283972, 0),
      (98979292247502176129069957258915575704441657886576251748290576600084409184022266962423685672329411241276999853342216796778648713069367066518945146388, 0),
      (38519150727882200895148033195716099250748594772610550234168713327906828747833710582476789648388597304863297836049828920586662226082801790257449218403, 76000596792886757579575391431426908081954834467479260147682918886909549057391455168594742390711035231864843486673355846315250408552900632834031013762),
      (62698205182222662471071779815107429205215806244554838373419013248949343220660468022038988965248873590722912501542817716062047808414653984277347487293, 73292969525613214716223833805799223014502042315790069110513378800130490683519376718446836986949829505533460042976880021813430730327673024885025572992),
      (46483091917621615842340404821425317663965701496357499556180582153220026198899441790991001123978783436562850254926716304484921653688967607488516830413, 7153237805714201724489669703424624597987174300765807462216766025024069462282264338454496819990434325017355717193130909947250994762104156272871045269),
      (57065260910430201916476759096063702582716549108230382795522495145877707364375020677426684624070954519967397253638963561545334393297828193205821077425, 48656491489966311765786596235468313147553793647137436078578028466442041849765635092859893853441101497010853436026588744964292715614935945343606545180),
      (26420117820109151426358102416370721521545072881633416511888472163397902716421787755989361621696477367616952616036889630620485857569900553775363402683, 0),
      (8569545254244930293310124081120986619671410868347393184984741096498566753616942088816222608992679985083265123709498015012972898491183044020448876968, 0),
      (100273682852279458071196770970824682755350800347256135152549199805525787675864113232000686663917226680239686679674251426958022756241082715796063429509, 0),
      (52250514941437049711922701455094056705828686626942244762227853451575787499796039849576825214619807675350842417708830518730838071957755906829331052342, 9347330136608852182107172883788243347496070634608821715237181566920695276455742996785796529859095822845051996262195110065455897440210752921903846410),
      (26876548189390298318533771182131752070455532340430414556663429901294307263626828026243568572178157854368438730830168501050040971604397282321497690544, 0),
      (98320135830443366258817338647248783975753440134385961717635702013091096810291983512024693235921609507407985440076775233749316428873117664258325423710, 0),
      (1550333141249864200337215663243530313800591505772371210724737773235984768473657641164485827069536413235973029955394339085453312071974545031832264084, 0),
      (25714421397595715547543348599539469268306048174610570822580993849692586266547807710261170314717170135320019599360179442649885294899190100594958630785, 2148312504173898571990304937397231693118551840989925972550046287137935790093830591138835014827924931451620644512093952697117239431831304934928283609),
      (46969497578308477183393533904275214140725482167634255267422920258077877522775622601308712429503254713279319717637584828005732523427475566323807334374, 0),
      (80645055352373958101754550171110757177935428782503154970933239362420335281747721785356728755062142207282842942460433389126306389122722578332853213575, 55149110333468161275045374785141002915404431954532468936777276972734342152871301426765376787592507936261565148854003276539017257989179285433878251603),
      (51969633030124642309803220472955035503261264061934680580768662758060765671564375255776909898240564148759740952189661302512754611893221411640971545026, 75582828950114031814752555798973366473531661314828763380273676969864825836719801660354118354153864404703698399016219999490274333624684370519311631264),
      (51360752971996898945597359268496268900488092830763636416690546550196916467979993195702678324596620046663337328964726451427657381070011269913059926417, 0),
      (42735872072914045488660664184775315695359414021939628998990549652703560088439371778755067117869621108522928687549657480848105772592796532254338222054, 3639310105473126427622349243101247197710703236661472426007345577473525849831393466311479155129631771512120110723861807119958077457765062344233604868),
      (104301784939094291512959478981323945130430580474919510291091419387299635428130337244447389328887628551008757321001280837284512294272885805755263884808, 0),
      (28380860546567399910141319068843370669659482770094756139691490547724380947930608495342105119346695937061887912790316680407090631615169787502981498320, 0),
      (90647283994871213722844546793365066086028739215724839401077772699937443992866441516428379833451915443285279563814138355496658658546709483364577700178, 0),
      (42860172520058404380309484912980999435268214814407422159535641471693860394449715734934390126364285532671934199630363906659835538812242689864897336941, 35782817108764250194631914562630513512624112628727586376864808780460172727429565545008019079239825724740929201237110633696825644217245146427417162090),
      (87746716016626435003762509864581071316667707287683205703425322914303552192183793761866188599435525161956322030406410100316869110006756913429589032624, 69149127057229652226293468095427662416837048146789030835154061692500256815427264016308722873699998627334628084427548093263328478032617192718219500916),
      (16933382726802272449461587206247277657190676450170506315308537203891255841322543759023631116785071144752844611318417140359701815303901799481997607316, 4089683195614872129684079231592814537513017574080850062888036512425078971132639295251596379895326915509103096722311081712096859397515498757845493573),
      (33059414290590874591005966166196609628250219944457426828284918788503357049595330748275902999385785515111295031218388686879474102137929541497836249307, 35556881736008149105738818620481660429994623630915163559362620289934746175953110076588341808795675582010842001385782534259845640439122416430138417827),
      (61571445317900317548431049200933552608550310214261295806760427569908520900656355810950591387287608467289724849860823868871696161381934666049232390850, 0),
      (19130399374259521135812481734903928418001011800709589323071673851056208209739261942721756758392127401595239630920807622466789949173194626319626351598, 0),
      (83326162779289451701430287988315322243940910910550908560413641280802134237752816204852821107122565151851989474711365891156210801542739454680122353542, 0),
      (11951516009100534489222717807083113238104152661433267389010438907598909108068951963232298850598144516901677755414796461624761931815103284977183280467, 26694819075448135015785555117648031543399575997505342818955881292393577313369580744906414664228412403093827171434068092316673869610650250054200116026),
      (78107951894876368557679561393534908171357051580256339009010144453887889015430457451716197690259521192948924036253021152238557823771680239563422286741, 0),
      (43517352463567581691798606387652047247809434712683985592422829657989852022077856793840553704018388489756451046888568470291157521174360839857111691671, 0),
      (59136404332207039705787297698372909812494076355756890845257683647484255997522088462380307397989034302067036054219736584516148846911886785902039796376, 23399891092764909331853301454696998131475083315163484675937172720373211623624165534069273178978088863889583700909328827777830007937797295598202282502),
      (8363559304740276115652203152953444823504028708609567561966171623402402317213082796685167295274289724556359657285160367342618405501119360464699054809, 44430275380652059650469902700799326974025505390812420161208546949097646423505230623835928814890407894401324549838062304017435575143077589933880156699),
      (90863426398009513056025379699971815792993758108485985037568657436852091568517743890578309089012665597506093161586161859189678790401934144154079852575, 0),
      (77006135038472945357977733200812969277582742596008811695974727315963396284054289048736565276870140645005441516329131249039064502516024097748207076579, 0),
      (52543185193052747245694719024525573352309577694805424387215309095747725930700671956450098028031764874173684897476180824706994110803204948912742188695, 17483590777339124304852296726850694173697423712617807652590980111274368960058332530136168316953112064755872591852945135473302958124958018989042266775),
      (32332190612133070877770837908712258955192114856509774756560918774710630202713134835005956711747940977832699846084760183723217766698567667281420267470, 0),
      (102007518096191931309717031114406065662513956688216690040084689774773397915082234574807705934535087609079172872968203186482970653961521113829992915302, 19527542271656469037251147849296400169718521995383270880409041449280122746517647384069383757826185153281775637651290712038684845096987279116082031929),
      (45432839063965702388109519881865978843437804622998278221431747346121205730860218449124682944078761593080140859966282248277248896544065635790579063705, 2996450426421915865150590623748254816093376495784968851206448781515322315683151220626945148840803954638537482710113394563466054259243771735487156881),
      (79452977710205119405482422328714759237500933107662774847047386424561269619816365551767051599290760640911633010805182742653685083106901105528859767126, 0),
      (30775318901399313552384382097115525128169697395627116281258871142817589740908765486317154151871022247271833008458986897438244950289523505929300545707, 0),
      (9477558232659449571959876797919180649741138447995606416615094326543311910250807903491175705387576449731063756198218402151948772309418798307129228059, 84755339057598712159643823498581909777439784412316787185083473189749434672036166604365044690859900300507961963447960622738843306605853187910604037542),
      (43614236801075651940409378381330925163251687967130590206602484139507043666050051997341489487511311739458205523652321483853911675582029818795495026787, 5716043718846158079755031601301066584254804251501915313101055632848218789524245262370827111621899042836765313568694560081188463835208397459542747874),
      (218656033946545672700526427179438256243602986035298434438661398416344472041591919785094708138212646000954786347115618640286327728307493439552207089, 25767733518568362581782954267028583508988401859190052387061810581150571994605555066904302246513288319810998184941732789578879955675005287937002200276),
      (61493776690630859777124924204350229543690233744226682094834289050859461334687521447677579967571473007033163499481023739340975890615994940744171227920, 93832680954380827974340533020309325427004342077523062650629201115708746546911536625578780259154598387778463062879013964591111277741050760979115665921),
      (71896194277189943281590454726347059332226053965301694919026309281959964521090210957896447349663552937353015685387039329885169579342886232679365738509, 0),
      (38720092433981528610421606650961766496600162149433545832492134591877522264651307392932830459733313527220634757383749393306430145543605624898417199645, 0),
      (97118864552874940270061524769509970429842461621376930745508820859874092409216478711720568011304187729895462593109477009574439061087912299477904505586, 68864144927731576452204469882028049077877376953112952763691618224298437163678845207766942460841440788642315917387708524434178319420521640732774156529),
      (33220142979251540661435867310834679909097046967983194462320170067946471009116993932747613206162833877617973486611289689489309579239016605098381572507, 78586482600654663897938347160436546423575070472785938773556142981128810533693309691526637336174904549061486675655384124887800098904960557901950675145),
      (3539346975602803648857170560008711293816807194047772719881869075489883528633292000681351916417308576161979816745770783931868870436553867677537113521, 36853199758496480869880810247132838005870725546233326117730831294824796434863018258359708082760807126057308982565185948707162838268884867210438293890),
      (53218373824361865573332246153300410885002127517196130016789063138111574755543934429476030797402232136188134961450776340780003984768772828987330443957, 58568912830957181159425992155507395069165016781925309803449777208964557072367196080432515748906973560412386049793947777250257957777512732536517615703),
      (58181082873215921983123903919757592240079773549927378178299944218360505485064258604981373216950781695719129903468146582570471374673074803873307890648, 0),
      (60289518453073104880924533920719233768457459325836778552385829784614112041988535077173034888221540715249316652367138969124863083717372746243138684306, 0),
      (89470474815117138629269422804332548868423786755968737689625515479973243200128672662271805133953757193202455253383684379806060486872238239408331394020, 103580404507869850645145583111350959596371258865126392925362249512179632018995987498533956379637381601625135863821817869693728341205808240515690563596),
      (51157850588737307298026472459912405861120336746581161115574385945141073957995783060093169070259997068760944858498385072779581831017050536419495104256, 26410167762391760977049995725096302116800077636836631291535785562558401900463727557786747783531300207620480111090415770222235501929897915743475660336),
      (78496784914899701851619739050938763301613971041161243278589366388621751348207966872281904945879435787360718332046214431974283422946285480314344876058, 81465348207911972081955069206647738081413737637886567521715361392556394351585722732276040118742980511112355626945442762176502950951497171252036394619),
      (22182462789562423589773646877664419084470829062517191573030233467172599742124146274711318529657739389141715567532492682699632618624836400516479845426, 0),
      (29490893103891385142773107917200427154232560892105000538110514920380360565914590488719574726968051324292015118707518765258477865962654909741984929691, 6725012799460619413057589687300432261428178042672605178310498872924252410533523284576235853040530362943923318588868726974910983296822418785088243523),
      (80696072249871039867017579829136673803074863759432565895362700317145126719820411035054486254229840411935919019495541399909475507320939611749391073602, 0),
      (390861346259579082926924769584353814686400152853190803374500444430672842251212797746058491513796012479045998506508504944377659507604424477646657956, 0),
      (4326824763014285380965572210963813666095148404641926505803761679201311130374999900311001415521024357585074706879541052041937124663536001415172917324, 12923657618693191011234818966097168964478612335603585112581348878219949725138064661693374993539432770466505012993254789844388773799616473696303733652),
      (19380188397806172796325252606733549800896612454765291336343999713917670873869105763790715422992999659565290855454247508375999242403257705658459977889, 7674406304015691208212556579567817208695760254171424927409115940176228530595731077395336133596056199404601420361033903491568589799398193103948010067),
      (31123422968922938261838541272023949680458956726755204742245639918614325136039242139521565686616448840738629371999480289569755430634108550134698317308, 100184392183371753271652550116505575696546135920847926243304194356729958375530671646179860876063405456987904796818587986453148498175578708438269651677),
      (89282508816871294721266467475170996936094307859866891094162724167186653668315443593589108540309135024906402775203141288396210048474035470923508541897, 0),
      (1190299422293246624700564461134951730517435806943115256541968704911855321071160576676402154231778273690489722716504909743716269308482409795210906734, 0),
      (94002825837209131006407500037780369727637424516525679194757406882818891619295602060521143614616372773109027799219280594224029629855904644676662051683, 101035510653520002266923917858965467833366375001693762346869021856077370208027936652609632822853743520008590210739322498145257680826568532023830215071),
      (98098784507744337538208844502182283743625198135946991791027225850958004921652503004817200000792217766826330693333503738030633256671685987526822750031, 0),
      (12466806237686522513329473732580118387311081260599172264412413071487147688981672785574032194723286572596322247929728562561122384251663866436472651514, 0),
      (102998947780318055272654121723421301631842438879500615954322540873262197727387411032169155927452300215801680530516213603989905964055078706858577325237, 45588695526490429497925151563891409350488295747283859308961102846687879976671776271234631875198680686533035140634668976370367964514703059113264391376),
      (72056553400129797374492856358075937824602744496377108533571715784587825580634525036207534439574748764890046984713076896677221010928242868476486732507, 0),
      (88256672485840647698870288064726542273441285135696927333660871211994264562512250211638716290663801132375293718597112880297931091276164185816610708446, 69448178246655342751950400965845773498098567961660508350051063698497309225052744445126852986056831329135200859537503069812988121924385309263089601318),
      (28949671088637604269374479141879800855191764335384342056923445196259068753248468613465056419053249588999683180538077061925501219559672436998495417713, 98030608205943802437252865808506624906521378520329724639603305717424946673178439483163553798435608748640872590616847784853622907085684644853875786638),
      (99475954402282240323878552846035730237074824622368136909580998905629051708766454892379135185202680559935019884797583394443357933254942619465561891719, 48387102496076469348648727742303777853751313244632191468154470758437956681322409217201200510970160819555537134517521455630039792531251035894778628573),
      (29577644954755918842259935516660001572737138884751785792593193166241279483300466624555958225987433787563620033116204483742077178796072391224160280143, 0),
      (95058344268707211059644647337679413820667102527434382674289995917589711276385065687071988370934965664790705796259912515588217674152270979988199703438, 87445979309072619628846471170758860815440814790600272837733309572979897736790859954093681704455627841141775836152427890347060650135130926477608359584),
      (24293976091303713907348912732569033450656740131080551367812458590866912847019542462267620037010445771049645904648473086652306396010981942995396280851, 31277536000410914351684420581589893205668388886216959038450408364352574213671005294471672563276082206967255885216296572762264695161149383824025374550),
      (36849682922701482222348910133226530323830243862322299663609916294205231144812724975611779107988492589524658175409367638121208997285491819095213791329, 0),
      (71562614226174455561983272227210217184287058010996356733201364805108945854166632970493958736286936810654812689801498685086735542486292307143391326977, 0),
      (87431997833323318484377909065573350852053814917801379422050924335607972681849365397336437312062121767971406871263558696557066903875486138660788593740, 0),
      (61898522830848573906652084178378775747978782049299647867949212063978825986204243750489159625070317283169441721925663767159440771404286784897886179016, 99719184594482185832601830073514775260712456972095755333241968660161719098792819671806928230226941457084918560423627900424644423834129569889561184084),
      (59923099914053846930125785953740404883861596062962140128261527030356416728705039603165900433682245971576525218553511259232202793314463343255924514470, 0),
      (90234450403846552909434561111550256038340521770072725772587710135673757633393948087360497688623081583862742119450143955954954621630216536093529669855, 0),
      (100398206436854797160202163638234564226690903056175605484083079443860256256211009706885639609095650713877944138662592707874365062584670063148455569189, 0),
      (74686218104804207854959800093215434946085277081999159242010896135064333180222398222446963951604866641425894882505714199937020791134313935386554670605, 262781388338836025390109343631182945834635195778508245746950241463362679330125361295191144649436007076295480329816612031584610662302564274367519046),
      (67490584758727776738585046944546896075315368399586847145436043969899738429242731317612445005101773878976700550505489411631314915201194895934667625998, 25988213424119013071778866050620821731950016038501462142582903494839961946732337870117049428100653543350134699953257131776211443960672350768812661920),
      (53187497524145660298708412267587646649944452482120306920714117397711826127135537359431261090774838988057173388112295185947710032236477394591337513090, 0),
      (42741163497073256016743346254301974877341433347457965987598192959086692284750806261634318459753351530621622734321485738557041567197357064846831953340, 58257168404732876677734267893791659663706141573970839208216775548952177915174212689028700437691760076698507271863272664394041371011521668683872864571),
      (4473975881592217538711460857734551967966295764262048192516703907589282773084560714380136942380713101511847842087971086979079924637474564832263556820, 0),
      (79855445276754955576117876984709414293690853056718430270091586539063247810267316733522839538812508086615870321279436153150058600342613832094435858016, 0),
      (3196482347371229466097920863055926327939162101479563662789281314517979491056058659133495493495037941389151790336187670980817135750597381292969355875, 64962804376893374011105659505669673345062446864017945136395958467924293264002998885286317743265258244470000474556114731532756233258231945510308559512),
      (28176057343053422285015053491376563160631740468387194962306486779343832462505446014118044300309731582745002116281879768153668314000826867564985401717, 101679959346696329406822881028842916902009758925620947396264034962116674241614214356762709350004518301834366524311384441526296751248039843736527432020),
      (54944759735572624817564338909796647129233629960256690070562567137350052582915265798928487776176172047250695583202043744215674407006368510287591145990, 98560093136674218395210144270953724967439070431621634504201089580109950883890575952721610217837701025332888927443909072629178076899032031976522181534),
      (48387802419532530304156625479555199386595476696565848771175575995413643354516767116954850940913828801337739821085756973534251739571568440909888208001, 0),
      (18654997604784572223474663261441485125145005051188244165958164214332217659508338682562969584988444696618268055691229970315466814534152292841331637544, 0),
      (10097923978307048618179907831001011137652672016546187592409062487312470857987400855667943212203922888203339015196098572228696556719659556403677657537, 0),
      (64740964969347715263928095569928040665738277768386331145089528825045805687403712998131383378872231025346847252616141412838780234281394429730089246830, 32130458957550043887098987324931754201814330361241440345498817025833424309896340597297495171555063393906803652998318880691874760019701443710100854711),
      (43185094918872101391700352223127019373352860429826053921737422405770525837282830137528188815959811707191452127058789662028527791890867160976465010917, 0),
      (3418106749760387376568382373430154601567779648476531250980738716597232722881682876976168533276743115090797099408426265731689354125818275835838512475, 63934031085178270709551243332570768352543301656694686659821342352783276663857041071334770142105078390015697444601635660188488775201556393798882893807),
      (36895956216728921886564495896493336952449435691842124919560748664081608848572508386996809789746157032674340356771562032950794106329051926316610461433, 45303641922894884287455171245333952422512569764783652253966105403398723774592952708179138005383677794627230436199444267688963290963803946734212424393),
      (3122796497349122219744418929316369147272019472710735153241495250519006944450542392333651335171439279996809734056324343192604699863973734155719655706, 89236310002247791466895444935401362959123435709128149296222142994850110545331407279724936223816822012299506660574208325361897492843350793459517056505),
      (87980450304503441282096568967783431886575323147231936469701882593457095291468797610672470298830920669947467063899991646854247654566880492791362514561, 0),
      (36172279801604134920893603330646343228374500549993710886969388192943902179195093500698445863430302111720662677879649508493150504483995000431720046245, 0),
      (25956441556642555435895922065709599360644692798388998123552650288803404937702848778959330020461306360002037805182912935600383370677913713980508118323, 77086559893935964141381627476868391641323785320878458490729929488803960602908618775906723710304677051223639198101520910710795795409931526951714667389),
      (81972088271026599814060763704905146707092507689448576694224136125516967091231892514502694031454324275247580262432413845736452383809407881622527639623, 64088038248949181758485358887305135778741885814226480928488462961147680609626009363497698252921601477810531005994776163330094012821071867364005199067),
      (20655368233265849563520882890771505058692939744160975777334697071054297365125447197781111782676485671675340390002800837028151391050099081235035041542, 34706266554460528008583292321540354812304150093111768804898805880422830262182965383311595261364395503982082071089583116775661240681573215586448970335),
      (38096256040097591778887602567003437195068015520763219401997624868980179467878142517918420211281118066511842127791410966988063414479327407885706181428, 0),
      (16158899161529822042312736441930194288676236154758858999824700718709790861234914109706529572152746825112547874516812164661760244248607222003176941007, 0),
      (58215401996026957370180944158802468961263277090842108161374122797283711324101098762265150896567798012118844726941650501998930055893950275650703408100, 0),
      (41175130735971569026627355027116025429837577421235091275342739425080427425803559989953123116903403332555828582481560466720426663250802759281506887683, 77420843668101897520754817450278501368352477635105887117503599368936687770800172832167438490691081871614955182129575226658312269787649226042112611252),
      (91364853351422719869952845101396475287566417045533488392592466259702491411195307942367819878869258002350861173584071729982650152028761450958300122029, 24236985270850780777328791883163488623569243889582430303677577056345577129469325119290144779787164895556337946347315501549009766304403065653497189728),
      (100099954156579995641088185549657363371694178592441095882146374750326482236214811180842027540786849337067768273805811067660776943254874652080200641531, 19300569761660195899094121622549973041012100996526258018376257460524832100517163684293364102164154357678271070751587505900472606941723128479736946851),
      (10881584034899965691626121645096691344887367110077674053810690147258833199179218265173372672381580384175474753714043993965367012238912108960684332505, 73294567739985981237662098102628211721092281127692800706205403697016109236145764416310219704701262708274330795343142698136744634825289744420564422241),
      (74255147583549568274011829357194025590371033228719621906508588011232560643444707862261458223103583570926768045130442295267136993952866091694549212765, 14594943461672351493656831488311237803697044302656962570831372188107241929016585834314615431589833579289533387899046769421370248165867236140231043635),
      (35783371473899794757580495319250604652473161471312560553443591324117137769350580155252180580170692404509301201832061247294941997505462679533088298447, 0),
      (28634231718937679499413543037648185872026641552029674390748135153698088413878689741107001383491116505809985640681797702472074441580961308950959527604, 5346229666582028001834220040707191992951127247809526833586678396548170548257122378221860826029660197530581541238143547591736417392277598029120131936),
      (101989493548597273802886705001715342190642405477756066033510612664950969579857859603118363308289851318894101994271100537851827681412329213134629025078, 0),
      (3685461989290564171473393435418885014308677694509670538774111086109098520924527247112279937333724309750666743352903930090651595671839989719451755142, 0),
      (82179768311479650405740673146806384312290952877817643454845051354111703273179558322965430242633848973303582356340835035518499582460856600857296882888, 0),
      (59786302472099718080884695146292889585347356781531841077690581487293290575799023976121543744460814169877087858538719443284685062916617951099638773549, 72270157424124673901653614386829207388351305367289661825052771403667553633299134448164265749641929150278733236690204637362375930969743774697015266020),
      (14202823956503317827766209674270940982872710069162043825741976500139397997375171884536977881660623195803597248021339236220787043021700259957255958937, 0),
      (7117454636511858810240392829784730238366795096444249234064947312079777251448305224028192648012652824451605392771677458134351104366896531747423112936, 102453561505752274737482247154168325703820253973092575786446913269784615764782545658624110743201349757538733560556290180347394328978148012411540287640),
      (26670415878804458690694571483366986630997342577416466519660993333112969128803226384049742183083665515570449127048948233413289288261234061620453391384, 65912523845185013246066934706210782268687194071886958878819482336637987231102620679510384876604047441465983268064144721791517753922863625007134273585),
      (21797287745897894942278757166013967113011520469375138901707923167388670969182258797446740448774807604118357267621982017187617415484349683437480355886, 30692924366776406680231460584426532048953432587865141832750760868170723699258264616379282118467237108439557485665922502554925037733505234959885508135),
      (21957135989398961267330808851706571297433352061394033171598693700973773273337536580011498918287887268227627475435376996084365430108661113232764866630, 97369562733879702238521354180907603798924882512716842118420396901507377486016355622667070935653410080613706802149669652766557745778141785302680831709),
      (5663902504342967282025907346209497418786016448754727992210192912445175282244069140231691854380607093119686206386751864775701161177582211703056529604, 23239854879109529735548356654927266425967594923386272798302947757997062039101826595039068675144789892812928490975619781123698881534933292856814641728),
      (55457814450436382109655851901851965865659098498680146557097202833905465603653063390811421947667199908711868988425915673699994233288277571408237509269, 0),
      (88088376947086991986157621149865323212561624839984870314270953465106534553380210208489268274459596874264901991545368115962396105848532783949591492416, 96032329170436804027858694684840296706965863675948908400399436323292203773400293638063309708718689454696635770514701403705316193113739337234997790621),
      (1524754366409488333721633552688281516547880758988821182176121516989489139522602785278682982668050583000060527060120219393612395185479090914482450963, 59030349657978737259011755473787675722684749218137932294955855030772986410972541745327136242224451286633823325921637991062034282044230463355551306894),
      (43861994462012168054013062860874038157200307316242140915261237770557543367263089828578999146632660783751142053523851959296606331912280747539797347410, 0),
      (60936360505323697952694272799048806559768679920981347074522162392211444503511815620222807907805622377475944007881104746008125167996792507532722061814, 0),
      (62244326539595695675650125526862738045122329349384148437401946187151854127386634277280872248601014842724919595528667720974827309769349816830583141103, 0),
      (18165710381953774451461793394438296444500861443128484970471652626643930594411365847583045424932678961243361279851573667460325471745847153059177173208, 40313807555180017464425378526336227675449323604191885242346980644509866181042149681921430618271216100563460285065611200680455943272045936939562906934),
      (95126591986903678520973289097144981851246598852084047662370545578747003737494389623666292935924555658912867336572726840059455747708688555744968516088, 102324422848132073672787509306151398056957949672888648280520267268908278100329497059865868452011237429411715653856247934076308827890856627510897745458),
      (81829083754941622869233541300683151824333611571714955329736169261875951170069856191835239144918464542729954778771048562179585499181159022212315996239, 44654387903861073091842902862539620929309739997611848801435626698805176611333948433119110239014090559604315015432423375077655477401052753961019934075),
      (68270357995216213968502803533851782027493057242891003642722646097584884004813581355914786369391977364098761454652626684387971924726147596056066003197, 0),
      (96554742763698610408741463830068382348258740958956089820918468865752108340211797803616951518842130371405114330040180624285653248697913655130465062305, 0),
      (67491971353647537520959255307547689987242210920951545454786463095360328950993076423923561073746305796556595716140551056017089876221621711824880196630, 31461880859120246492852234974574865836453479196337511398484756886645290677202199633699092786927075923166128675080787024034469475077924621670460740734),
      (38218758205879658236631899916898276632172780301985561583089860905217384466092788276872237565849969582357903205888205716680680711764326536378353507706, 0),
      (75069564354460265682439789651901545573858148938200928080230430703195420324732014055812681216636415003415484820255563511516318325698706801919084261978, 0),
      (15412026584591670400875182642837171968738946854143727355176251124338475549406313656974280150847376108178990323568006775725940649780491858229487315245, 0),
      (42515241617723675056727506649100409504893434959114237557052127524500401432398704011347062610674055222453537160721449419391484599703874041219347713491, 11614669161113342286492491936441163628986981045533557238636888349204345199811579572083544280434443212495158783112301725887739706749394479632477566484),
      (28986497094578568063398318573434564982971153113437017011444845372116955387872278067453891872062359586941484017863607100667982317347894169783924029591, 0),
      (8149044937350237546341294911640926720924798107297812670779334885917441960125434300977042580816482901874995532501205421454821840814394829482634986903, 61757066666893230215463701863690167454388075576197176474449753540653728006944825014638768706649598871914779133783963898534437928757467799520553727774),
      (57857351614265965824469276403780187584227234656143953037882366828472897350661918494369405237510444630573038388083759311795634993669390217859975663389, 0),
      (99122832637316207514978551587033337549984335810768247768162133399194106414823444318733611476878755583788878839056964407697015089708091278769990120629, 32706649932301607536423137393245893029054938769192462569836547434870987923000176920741770551845069424395361862487456514278642542148521251286823525613),
      (6486487582774101801220019171212336834989880142596041465932054000059594514439906521349879692801517154937992266583831041370763684510718485523341136087, 29151008706937949963594256070205044931929358068278360428214280148391607283823523094523201467197226461346750144370988479200545860522441613380763587620),
      (92484710463326434901666224035277766044584180159338777837272633687271701516488160591509155118744361699912679645526541954712571146254066995797391755812, 82565828607587827968376762806314894689968011412307185792690749221953659438026316235921084188159721810415359886343652440105684388210758906042959238921),
      (39014045071073288264567820656091471393988199938347349015446464690264196071059430519024424456979640241739426898055954601313148627606061727745936766227, 98727409452710678373083245361687948150606728256858705230494503037447654379743901957636634876685605578265936430719521382410385696739731651125954910531),
      (39537274185730177000197154076406370230415758144375088282351485215586302525584611491168693368246926491622437250689655184636356059241557644410417145446, 61153826386651241623521110501400080392880272994853561414873180146805050419632030183990703538253134157013522107225899994291535243863180471719081913195),
      (83637735163967761402483149628715847056122607484651722788404852160110762389364188959397597322594084948530400723319005279436450551634883204075166744076, 49537740489908253918996790368251257679573068143416931961994103193355676088747955312630163392876902275178548534958269587874630734136019239728075133250),
      (55259142784397921082813485806429017702798850064372415818456291151425737003680109036372543771865427539983659774762520235860749771631277558876849666238, 33667600741319414785191291190690238519015218092692249263063714357434659012425983266112548097096024775683967212050877128601330925162152822664340318888),
      (3678090976156493154034860905159818834604223011504377798921089336441801369366281193102368305030333620074240732726152842903753956139945798210500076971, 76388807046792383049046662997135527703826988797410222343407904806493994833376747289550111920138898977305826256002766016743707804525518366000140714977),
      (75306258067592947067990189459305454441498366844306521367349444335300426815352387491315937319255934528135007187269124140201115894351494709866987338054, 45358028816096853839731364336108436140607007093772994413078911320040466708486991680503541489119337611945932538472617838747153343398668210317594043196),
      (5556918895686773854839218820850991473732694161447188804828684612922511438774206281962860690466200943068143400190936378324077126330954039430712718769, 32407261702394977348919888963070753941938253310781907134310005757632121107866601404522625506448155382743792549674372013681101116869739867826493999414),
      (59136471586442820183004988873476408449524639717983601655909974724040412554035039865451353414085058536878098189289796449445030805525806887350292151088, 0),
      (85723075944454174380115557450893920650203263024457494046077992414242014548229848062315319817156749645095661091565937987611644043934532995235101437285, 60256837648647879211589075288600681148653286786220166213863517384794742409363036385314090796475214375733093701028170533073356934570734504526813143394),
      (71000745341216935345514708984626161271989384254361192396743548618220556499543399818582376599270288366751808761531795375179102316425883725801360743922, 0),
      (45922592476947508069602917856456070356916689022486151263196153907271800187100424745277203920542304195433138241904267837036778105660829940803976965960, 31750687563760080743620405334020281653629569677220877710782555216475180817826970065068746252088297737680213927382009948459766943041341887172801814746),
      (17065336439658183105613850658844789039839199533924798008302708096366519082221827649293066280943584159741816311339842236913524056714552471488616927141, 0),
      (30268384154007984600498802139808139019582790319937605028348872230513730827848188378625455481949807696723160761123258963674654530593233486085280838244, 0),
      (34981790840213109640222723054038955808050226091876265516194185899898016464584341198576126230644913893714045350057665960409276443717965147807688069666, 22856596085545898373063207747151988738049423726531014596895429892267336289087859809907891753939984769210220420703073586086828757917495325069007880664),
      (73191989514546233674629744429235947666925614083374695660834972759878760797107818888717399996218639401778982438475764805766962942402453202224949055662, 0),
      (60248662850366125869521310154323880278209198490692783163775278945433633227357117165715725620418459990357284316187210955347510066544419074464132024150, 0),
      (71052202333431044590266233109462566449379987084501292128644888344067283426665931162787470849542563063281194738920902744339080586175580454811148459127, 5450287071451675825785297036640887277525753632583237015985573474788341200369947106818704857255152664008732474119242958199747456526048190005188720989),
      (54738334852021970162615180469581966422974563633209389378843099238548462596547013911231534220875659896562511515364892304202837906979313098713557314722, 39220521643687397165714937778764466252625691939872606691936263821391775489407973857850783192114837749201618371404599874153175735934944428751524589908),
      (71455916280773076337592846634368451279789170830820388526604740097463850674273294268576019988524118774846836315692043589936410989737885554589115015982, 28475439559242880270126281629453406645331248016471307553514761819781923523838343769829019039947208403299709384188568391833007779285461036952167786612),
      (96929453389126010229901318216908395866550499458223160870466292684720360047468401176095124964388881350646882090987732680534961762933913155795605902555, 97192129787075863483929818079197817009625971075509064452354940847871273783028599567672008305872964185507716564511247871785503410121890514945326470944),
      (28133824505495965778975387759508150101509842371710495243754358984506121020155740097071792788065441312912264500221084814812938625372266442502295024979, 0),
      (12123902913254051371190814093696293445305950537259657454150628873098205146766325575381311297406622679225803258907417406086081068875893937267478095698, 75225542819734927691727560731185089768238681252049805859586276730083013644824275506413915297457497672928349478714502212931876008015336528223247120234),
      (87382654136187371708278694077484895265867945843576004747580358574825674528706435644297763155361209693861471538749007927949445457369137979176085525534, 14093586085647475787305574447381473025188026007011841315910663470222930073575665515223437495296171502609443745175249591198775743726355570353201261317),
      (34001499561087632007810600491498093310491840567756186512146523928167863351850905901895860007716100943845523679386434913879979423649356113489930256984, 0),
      (43692578432048020928930350558333569558151498091268492658054368154153112087645235708285906884824424201708510216054934646674071027131088677408166163282, 102684829441371158566651207692388291731705388959528066338200781766172846512836549999494575919009268264413976882672037603512578947622438675319673378627),
      (37740453439711158396763124506001929083096370065532691425803667275326155331193522744120884648502074287126181577247609433210100830361736029427783750333, 80553399896616226564382713031320670581896208187013657932113460738716499377150046322427224278460205278574465284259949060758708117917758229949829477745),
      (77223770590618352420685635212379901707745592542552123815297351808006887990135561119307441462599713057727250834981314930102627535964034162212738660293, 82767597529828268503195686868120185966923425548553044831625039308601130811235512955256328897050771074042530037309619315312400670757949944630361038391),
      (3822952979824513896788849224308535290551231325873028329413051256823820332253513643412620090304180989883617694641532560913882467566688029228922850718, 0),
      (54827937806055901415946670427409919685868117258753923391676866219967999387239730952631852482243655385390376762491289613770613648351686817004120983074, 22291642024483713385416253658214286348390089905767992655136177026333803207057433053521131404656249374004051056038541722587289530488799407894443487216),
      (54256239891066110018669916763244333847965264551064017208685299110106078082550916790637519356484170561192629210090059124870547351798481981336941083690, 55593851919328445626127697307607391380339212873555417567478263388042461066408750617436884680469049848092100457641720236346587333497645790750784204301),
      (39625072404702432492735126032906634638990835980329881428915898117170987599362117022244468306517920751330629786153669107014345123333793946327456259413, 0),
      (53337904034701955552458106633706711591371351254406686230107647030289598532479866786741258630573068356443732738424961955048862950215181930372417003816, 0),
      (18021932400527820761410966456955250844137651185067932434931323662528521979509128310614448006677609881031978863312889657266992873568006052518571736842, 0),
      (3308184056508107120098887914576129626256213032504440620193598676516243568969984011420599501163525727338102664665020225378062648993879154857796774245, 0),
      (33843106128802325099477215329759353496226089383340381930525037688096386642829557916112743799163673454592742168489695784819572748833754327712752790437, 0),
      (42727727904040544366862805473842537075062220395718720334371380802269559546422294783547540130775853174328676997470259781668054516478229322275060707427, 0),
      (47775161718063902118073932072769140640658336855673615287962796029312605048584704872787463951891552486309906731222625981237229633957371408984098314955, 36385426590666250371039429058659932822513620801869212266535164036044867020362666753822360756889965727742942801744273773406449177156894352397876185945),
      (45307286226461547432874740531370582773294194774510745758003553652734947894650178528158359723481461438803119618884594913549677453803480526467233983470, 9014266747770837776349877268980707118720523718830737652716307851649655030558441227595303873558795788619526654569114591684688764838702638534637200620),
      (91671379601583415785461015549361386023012533072374240851222882241251604021723354967670022003877858809011025074417193309816451320360554191881316438644, 0),
      (12682149355740526679209150050356930479493474395797195091994493718629147939289848261835681412664845215905083361596378173480954039454661133785587427345, 0),
      (27007423960358175600230745235298121397009917646422626339043153546292089006440067423928961647171858081301664246114515449097426640218168054533556367061, 0),
      (69389098505428661087327677686805370252329036963425076203961730315889550655017090561921320368374300952751803812780915964854901179827429910392262228017, 89411465475001584118224258352536677966265693227395787789762614590616451245315549179701873596650597521280976152133078783484866908024758066346234039506),
      (84981537160508195406952088054622310534724686432670202243920937534254718009291175139579862386073406928413106880146375480307710990478710989962096433694, 87123938285245772812622882645763652628134309255040658462633921575464043402594825483178985075694924008268070130531316502043318145213111060056563222509),
      (58997020022355010936406403837905719918608285431694621376083841049505650484397509657068046831063881092167853200374765656142198520757993933083207403289, 0),
      (5269207660844029916111329827057230488010144300765341999288777593476497377070826469722609809776812955776676967137169682633873518264843789799800085234, 0),
      (18518006309847409886368165488152251051701086220520614771254316073284019333325101909638859397560878077578234289515867654847401321657082630301957413422, 0),
      (35313021619291041828303530229978914062058616462003972620367850096158172052855237760519360642916821076383854735298362542342422495101420631828968862854, 21444189700627869122896985111197550765661679986359655762455429637579935352947225475111379984912965720960298118918398103835874036550626508361308101072),
      (69932432041628706588154067412605664003909173963559003229034217924689313076779690820270516887306627276095768773754648899157050558734956250028892971180, 1153539378161284698099518980593182099011374627215065593822342489232372751802662186727771599353602128759909817000835405812207997627577874209011654376),
      (51549407845316130127108686268368721359247660099437226620330372097051654758271519459499259158809293396136715922162513574951937039778898564427280417258, 77742060900282700597513207449804608982329814792427062377330148900307624378428100887146396906881167628943751050681357495858666756781322658721438783254),
      (26069144028080806318101275611832786803631968601353697731304368366489230274818343431656633461077416351969438682649646833428762086920519277285555525592, 30252635094915473117910353690203217142795078197196800132218084692013069189032934733861564415579372952787422251124626631874104602721495015150022513033),
      (36373260549672082373585309425874921966908339713913545724976131328975028505445391224104830665047768437824978643311706742740690022181678010000829598854, 100959153296276154397345451749763917325001633305643405789826351722563741718924004476499325384221077373447410030263609956366132147758582767883502257352),
      (85175987323442183641920904188427168066497330344085770352704962491944897267947061560317841388036968850074791150324340562536780120756119353817662596006, 64300677104095487259645929451048989926815367574332160330892780533146674226992738745605749356521085564580201318868547742953563535045113859201483693166),
      (131335323829311358917728974523233277169490759584869238213883438973370481230743024173581320996226878462467052629872111781513883552698723692697499543, 0),
      (8597811621286724252425166603105950908883346490834509494900230866419766973629639828481367576987057594966916064275243026858816900296872077472132824521, 0),
      (44951780013976075767245659826167201973571560660477105977448881995671110652486112797157094615946988235608510459705065449307171304363458646900821471332, 0),
      (15098815446119840842194829303513558802625238466419958330498396353490096513272006850457160730002192176684149989028786565739203266157338846613554827450, 0),
      (91148654511767384908212102613936497177508632947010111044288515603611101076580550820152719885953228847164834803153369760008616184568097082461440568025, 54504174002914853248408030392521611794170659974704849629137345538259573129075088009474402501239746194346079875884720395775798320904985886247899008504),
      (74273673527020947610733664501145545964208227947439418140763801498264455691696855904635462411088414211058526191452061097599740128465467017594736651843, 0),
      (31910388613565997023261419204473817875350477923548955000814776326338164039983985332257093691957485632768934409484578586027529384477493668651151429668, 0),
      (88940455191207355462477690493062644300252822926634484091717924849220297966801359593952448334746725553805315689494494078245237984063536660674443832184, 80090383053266295520746025099423591501850214034665368594674686144741508714339435161743338825851618353680563799082717689600329559207120324751896637963),
      (54356183849734062464029354080631157284587058552476842485339447721257542669177902070751348093632520810906046815307917589287287878257333413551999584403, 40574276515227003943916415714141903024611285735564389877238733237571906295779733527629973171646331891087641475839182815181579190956341634157327742958),
      (98750292216466049882105627917239762516236193662751708749026344347260653196957931307462857964877723883211075732952845305783325909220376920317520762682, 0),
      (21379054415205243979279651999292083983306984153481030055888185070284063883862288286436282831231129222580314605307238590639906618890305252722049401556, 45260214526862067006239146980425601280370300321759244386195708061039814037944512315418226175728772604126184319395763828564725785763386716450671878814),
      (91180332178652074623562693623792957870017815224128316232582638861727056303119052711318943097373899401143304609807576485273129036791835100719083453043, 0),
      (49620178171647164285913347777254901900114198251687684458634381866978835451543511515500942194019903384115662978055448002093818158930828547440103883361, 98599947656618879495322537063801824479712654805739395365504457506160552650225015342922638982088326317627695951817101538590141360346261754737446383354),
      (19491816046880667665210365369438322041298580352679092613643901178297094718219584272576093931478781734023981501556198074791953001625481706057956267671, 0),
      (64154064058966462611448985115122806125868704958279151355911166774513993684784305164713985722573935861596225899340427815412050708025817126408339571534, 0),
      (18824903101796076203472607347980483030187942372894704062817927109455953695342876636323042761244089599217995070756986453975282851028404060004265430890, 0),
      (90371283553132069008672740413895614858386048539382611980603501779738773728447846915566981968435057048640460964591815295169147872735458679519728850294, 95012883000147097160589139451443700743938193110861792985516260184194191351560902973071430158779281923134519469053259633170411646584576719232860722569),
      (98001131947836454420236851128859063602467740597668799035841796257944334252531443819700353560482302527142096316477604077943527090169548550061289931550, 81598092387984906682139425816290072785032822782825841803622802455905827168255976559804821231473974531868569358816008326718044346201695512102112225793),
      (41252257947177813545765420968017462896478350746568979479941443799640022021823943350883567280179853956912702203281652764196672008588559053198634713410, 0),
      (43496692404608138891716005711440891035471697071644702541708368796783675927981864839736730310650051198601307385093546892728811460107182722835773596346, 18412896740393251966164944974505460834564305237437270490855810738101170567946094447739995084805850283217958673363215937650812447734848706880688776924),
      (62613305107442325984467365548869837118946057733873942334121336224010257606454001232229112968664050660101874670692742294811400449157695970328598990907, 0),
      (100597259745583296366829854543327334155902364849902290500223200274327475630244782822935622803744939855712323333758190692947237337449709712753160570537, 47820527014427463285097924436517571204284069156630317307817584334530205441859981616168533670313927058887098443445023856842829794676556109818673964668),
      (56125168748083624789889053815702307183897054794971358976023323027937017171510255226914014847878233271874129079658625829176376958554611940145885536191, 24226698469569739994413440472135461688418928401587015734228783317371194319588501389182027948345487415278384280322810396060349612622127673567905127981),
      (35195842822857591282121233436698685289266921563953394903776959924079026425217964081787748624592582430066662615173276277335240825157890677039278171972, 0),
      (78818238291374129738163619373256603748220929041072246159374678697625118540353994864958811548165065547293052429325457941481754304048182420777095705204, 0),
      (57430265240949504661590963160591620785500415597823762232257553044490784030853576820974570134105357149555740432481452376433861354907526211925877844051, 0),
      (25593931208662370599362635885028544063446285704947769680345281366535880511235019076002749651481060614710316785078680412093653044066807061412438218024, 0),
      (93141544383407658820700801718633797408098498589282388620618737289569316106193691298665508940023879638583429649791935380368950175395605248062811222819, 82630120080799606836395115228907444102336741306808874761071968687255673551673663808493999609720567785089896595944394453339320508733594386157883825440),
      (93254918444737862948157196268933669686113088471395591339196502512503364634151147049548874257909520921452789824768870764694037066351141944366510900173, 24254385756649160466350232618844939155988714887227507923203586688470878097030835425463903037267253177177522444384776910105586961692566328674434174009),
      (20316654724372539737116682827646581944204929115566241718372684503373731078546592878139493854817611882976827541672142250211230194684784432687295680960, 0),
      (11618423289664719866322792954552675515561173589626939588942770646794660408198922244691829262705981817062211865045637978430901251110556465314572450147, 0),
      (84093850118226955475027788371260119246331951140135721573517601402522975519999012517490256500186502707792100273141100535601426520063089667565041209616, 386187054488032593632505358955529598628261668886477792263385682601605389583010536967513462333852183033650417244477943935063511441895357693360051797),
      (7299862171029229743875084640208810074107697066858984066368484017506322058196150720819684328659893857096218787397550076609285581861303032419211535769, 0),
      (56445282639123196871258297626749088022523785631362537340902012517428205851891934888499757519702017305242064553606308712267089344881858315234610633498, 103660731175362060553680718924283084874223492914836747726085112937798210162931742479939795029065483732289312042599250439985493341985736865460048034052),
      (873777029258631507222502165527352538420805954524348587467216454876804388309527605843981927838132706593233279149933444452034349608850134490827279650, 0),
      (54721632967526959076874389870340984397522555072623369993180586506018823346423237652456887206225884505084504553839857523004278813801214926805573216766, 0),
      (93320894666452428933707180530801771907985961915973901970399871280682226808222311306087657671592528361495482091514009738874659630223020741621893864104, 88060451927559129632465360605702824108337276081517543325785619965302953286879385499855930698286061962376609463749109215768912260067673548703971892607),
      (18613502963471431872534953288330467314196435264746696144893220428225976105320379354487342848012912105599725500196383288136062403477337993256085382843, 0),
      (55725803882502687087384580529018432360373627822267642669550988394486462818180738196944442781574953203556342201268226539956061515266650060661065262225, 0),
      (74868934096770237878043173237290205501752295829766630201918927389791424378459530989735710807638267590219069464531588000819361021639703722579306741882, 17386032972830359114998783854212518081034808268006179883484102220965033952299966940792432564672364457143616722431075405735972227491682543574044712048),
      (17929703526275506887166212795327345551732051583394154295795142113520728310738432827662445959555086838746682568211271650135454769726103210610558459671, 0),
      (71554392250052760587630030562541497932160868773259486464283104252181850079666578969425529717113342922622293820072464154701239302369577772935046176433, 80015990293591703692365303687402553717165930087813008600543054254185398299487667453747717933851515727781713414122060590309818430291842658541744413044),
      (99583766666831926005761624395492943925200289656821298395972937404959111370617953606609134060165690297199570697187957201364568205481447428524346482513, 0),
      (4751599532719416446454419378679028123529466806226634334357068881397976506404721462678569695080643914795360174163192546092969124501582349270440125274, 0),
      (102197067013413024391783302396091911737581366349458246602408764264139470624338014825525715700748113175326269490103009183384091225346725518332877721801, 37177607308766897721408350149217574453132812227904973102827499790132656347273864913234444216565287867860572076887573146526250976590684848915785567016),
      (37783092278950440586659821688970973663103317462090035316491365437085709729433466875191419029746725202303298576998809315743949852045809049299227236384, 0),
      (82512093247991777024878046396528024167426761326482329724398657494758397051826383909577134084899719578946555415237668546105711974573258237229650339684, 79613885289491073660512011125132208068918293204865981025540692849822559597943245465252015140928738215788918242441576237970688772844421664519313926670),
      (30865996412223969963045509511723527872180443072841514180611527177371540273287253793434595896731732592125713282401120150502425705493866323988623743127, 0),
      (64420602724720820644107757859145205959131634851705413146683002995555005454696388738207864502717198870386706891760439871812245006068215257266933470299, 11341763057846248972689431144842259195369466477485259417054293208150822402527233779271087679770120927033335758962179984623248446388685151917648409121),
      (67910619279537787596438540581869906353556047971417850099209961694757404291036741584918712118485194842261902822194385074478883371566902417719252423456, 73084909507574472564515383850168951090621127627346425512813138863317100815453538760337654808881939933357082851954058368354616022424485006711494621510),
      (95191629792998237050315114191982806897555058248572118188695720654748809610036013044305111293162851330801763555533294293843301073993166730898808509081, 0),
      (59956805514965552889149676984912812408118685373578685227553828838250072919458357478228159755306761102373024660457016335065282329075391147345357890966, 0),
      (26733303136486719878827481472974187775734394550574490015576213722432317493031990901311559320608305628248759007344372814445533836197319561547899567289, 0),
      (10953002776182684308143613122875246692747275806239603443739467285897367543270182593530685957016028659177771966422247634464753769507344176576992255635, 0),
      (65040493422281611987389704210536109035052548547970476857298892681332063489599786719082302301782879388138866892928307785742608638737885019470810040227, 0),
      (7492285336132270178032963677372700671498006432624725914862747061281130078667435132207489954262781046697463647880588364091234337138193039452587817895, 0),
      (44932391066586729116157191576875559100546700668758017397688305002957150203685486205799604125080593341173427828592769095437530855178691508509308934961, 27724612737284091360808461299531374240124398203969181232720216434357267438380871232112639152961865500980787866140518432899941207201550008961825309388),
      (86814744209416182116779515051025737561795537941204745245402838866314748551951773304496288355686523662403622121931015508050039728613730231413683117900, 52088210430645799796180475568324580630620758131018680889587122079835012038859139183328845440346264704351736708685265204083117178842660706791059023409),
      (37375575874695266057402693993844781384044735168011442592205156977769520550436792083521375621201667514660691483858996279811408256513874097737263391154, 0),
      (70859688225137650098553591814912328589531236180992264798989083934761984824154805477116597147710461035470001184909560412368324042040627797348403158793, 2137738505957146377868310096745750727631120107924247250776264973287508712411488780638136456523270121196414809934161314121859901346216490805774700071),
      (64583635245327795330719435281626403345826027617283841712276838157028870318626360978694483228020912825081112073258797182442833419732345758544721195388, 71668175888702130584847477666342145033341965184111807522059329141122790834752876391122106422813290021862490975225400966248289257075329276486642543416),
      (82404661518319179630719074537875182306635365999996235679065753107958205445190526969983813019776886898244307437162735449907904278767130586401789911256, 0),
      (53363969756329769019616595311176102866447412028286936734149444652176384206857827282634832508108176205402731532893609970437504611831479323478158117862, 27762495846251652207431992716482199246028334109473254196113850977830698145926261760033861722009099785428438428786098215767198429963355065560967737560),
      (66338431271474587384345441422148018641120556968132251699708709075037905129098238980158104349695303079476950969788392120472481478830465379291145763389, 0),
      (5451813538644168169002562033995320770975366239697335118200088706546668647459005481463470910112745177879518593122483497674797953909586363629442013263, 103981115998802961147293063161629905367744090088895171625079881730291080910420495299375961786811045542096547811371290891825421574155318477716642426860),
      (98003012414688482811714564630296570335801765722850185326044431314558904790586417382744257405914165189506336880925700235809618414084751415778488791960, 34928817880629390121764932460597934365173301652261075622868382102323204912939481585035566089774951833607277383033187324355915231738808141930617335405),
      (59104520260104424053911934174411120293310108447049842183918490210927759868225698302432339907775119367204493361712176144243021894433355079656658930261, 35546769350546448524414804939596541782666164969142675819774810844097001518386358326421559520420526014077619768577502712955230655871354362149175775619),
      (46311745580647609885432259846695794161954407409923131076301655864730005977409572470461513422588619020882604218366586184448606614048774949436841101305, 0),
      (73436209993328815197925979383819282260504470399419664685517023118696991617109702539599383631090473456366175620226325846635474742593154716004178904694, 3015833970750435821305664529315494919339286847787675233050199008668975364028610824756339796417254414323272536969911549406295395138824106722359138923),
      (1714102410674255728368563735544169259723781192940520527511792560681625521356217201324653649564664880081623155036867523904748101874631628157278536807, 0),
      (6982977195952123469759247605195834814297156065480316355993822959651459427354976958193711282287671791981467701218557715644668793786237806400259135177, 34899682041572935827831354213917730754302929737963249009642232744904523450835634685296604303465878984870179263311263139970440316890471256165372191565),
      (36779690698938594561448901087031273322042414095317372464451625967649317578981877088160895575343857424030237137158837679147070990326048825366719818683, 6191823120739609599248840387368835044936365134686807916367350657959163038255225743267820965624764015809935271834532744993120645369194454059698109804),
      (103934968716563285285194378729740853394688355158843718970905046308142461803839232730851348097025703148160070012764060932927141383973706634503887990044, 0),
      (61055306372803187862749337706819048730494292487335809846368028311851208146102324960093528215743680335251168308090697313789791594516813143345589830362, 0),
      (23295016981201651812152482622242530197696520056727950922732880259183713031485745226026622211614188539676959918022646639223057157195987085432169085694, 0),
      (31277207301275975693631169213199589386102408439239540155101329767916266516874019160950912046242092029258910266471469414466359932677275226541757171663, 0),
      (32190927875650143300844993985763547157672453007985863175113246269853340915917511009572975072663518342876943838422352282847566872061316908968699764343, 57191783129222624831280070168712750209999032595442986762052723836182977904003540568545350289340146716507449851506874130042965591421984402349247735890),
      (79311851425724015680108453191904836771662818905848085266078092465705389042916842941523132737296141199554315264022806805822461271545215794176067753059, 83199021648232139602098098762970010553761382497965734919017770998501051607310428713250508794106037890538905458365326338490430926401645407033834551523),
      (82664445597591923249823729271956580630253656452060397716086868291764463448799369240147766930009360822187177161043949953232687520362962271504909749702, 403868561709064110992491892150242932038928516409862493584081131398557186438812279328864169570709973837947453152136882839576142006198864461169611742),
      (32771385385767191965866772730066199827387635213853071738732958243996874801857701404624912781845040748232356985815156456455786288451615398690047469431, 91674244671410289173814025134902645820581363398358273790657274470824287001391770062460961410282372768579136765038263871485195386885387770589379239771),
      (45066301269921607601414378017108823397960561018919208548504214211141913249974480127753831897944264852653192047504779055942642366674767564418095671273, 80325724931160535702274921366750889952624565643750792877997361645062417223147934977006525918788867754379855141391615628986329510790673767011821518337),
      (13534648276625525295217260703781019167431602936215298803626651411786008430962421005572347361498303636606357041312443634698310864036982957360886007240, 16458420328769615660125142512257761012986416399547309762089071309390269157418869636693873663017608066993745506432878801803076681926159176624183967043),
      (8017979801594709149989338114964448413065003278799051344637045717314272173402266823476233877230228346065443954601221979612211859070878921118342524641, 0),
      (99754083795211550546441210086926128205006364647172056542358419960470688562173426350060646206428695697750639735459764134621399837683537798729620187279, 0),
      (33693623771053263969226530918121028061244765120732169265446467973696990041824508816806127331367288626295341111428908456279861534594225764325015192326, 72064867256227424316374687144767174544420682743180239868508679041092272422664671000722791214209232920754869670075835598906690727940290085990340326795),
      (35521660454424496529188375488135205007595294394106019730755988267327799562350825310644634828356664179354567310170896999288392878764417045012118842714, 2622742632952895183513633611721219133894835510077433367050245512549917467823916771902259122580748393617521587879953020435648939609951582721701729758),
      (87941279581158409285261274472275351126491057415519865580757548328907526699127258126648895522504325343004440730397080300962762703386082606907056966024, 0),
      (18428139979963448606455865945303038643365017290517171258569631551370042251152214445695719710062845642383766285104211680562479177941609805001906996835, 0),
      (41609632038343729952300887578871431683137393952550843154998207921943823992051387065960316661890390786349685314480386868687485982062580447193935352260, 0),
      (46869195434982097480373974391231050626367716004282878609888079143325087290215325695613987405358613037340191093428986377369137829618887949798269144227, 103187209699037628280480815841884517588665478397282947495222825959887441143639752451467438800266884688763158800846830697903244740536696882092223897932),
      (23693947758946696310460884850158272408668826157022785645570149716467944228280491524691658623990455906534632713094645856198282418017096356451207662371, 27870243539708708669008946600495956129863040048792915009264100789691067855921826812774820780470143936012927973444351839905680565561248018801818932599),
      (69865516415771226848820987464697196686673420990840289471656768668405945886099531445150504410162088362889724375430928604574298297321996981300547283676, 79403061160409347437481455866390247772008972746872636529612435566843777470373764228711686894313765305437472308757682791517095093344853004664493053338),
      (84943455215819417702703145297385911224383885938917643784008450233320221967323815744464259481286909220949740921256108462998899568992430437869485307772, 0),
      (32030527925732303551714174855761459534756844407204078130587267534049198918220975516848342172202682309823936768405687583525712184725221075751179510917, 0),
      (82053960838112310260904940190168976725349853298651745970483839063402401530548007015925980302347744582431724051297364916918821717649009720901219926807, 0),
      (76386174286085270292245044801874249172461701533709354316763349195992788273926245489430600160810278539584007767104400794354188419887215361923777318244, 0),
      (13318099094138777143964433498899562189009001951914791960739837309407255848027459491343657147728247121288762073906189332894620602461909268584088409363, 27622610757523482630360592188908927525928998203722898013727018487969635163825478500493136485239618063932382957673021319045201395206947156309561007513),
      (22191030904230335216227551413979372307794872142328916335919309333244859678225578899150528051360327278202226877945915356417764804549131660203135877322, 7667637237230744694614910012763169511469581178171779985592525169955016116237789419863130523740788680647659625167397866051900186824942854319964108660),
      (33385250885972925597042995669799748974391555165934190120135289419002589951266507150076750666971035059810578799008796207673324808348377591567967908991, 0),
      (26020524081203286085878081029704403245666468633162517869040021056882548348839232179197275899401747585360976257855814509175136552966036276390461796290, 90122920449417643430291470114051690737546398345609008418574051263579000410638573237574349432208570644394981665780251151257602511644404355356423142096),
      (36848722428199884773649942088188218391840407069381906938795323204956784395127855734386015794904372337835992190316617322788682301136469808425176753687, 82298630003895059441277391508350276271223257955691742346704219677009407822246819440656068117381926260635887053282238266451119375867072297467644470364),
      (13977922649150182584399177759622677974431590774995617578111352925499732841327381613018936916047918324191525104578402390321233603985507823499587176394, 0),
      (2120631054456362735329455275203406145911954319168098539092152607447362712380858259520669905794127455156456549975462616175674482901533058358422511664, 0),
      (60919084986871663113125905639198931078482070403920188123835854681492800925017909999221639278129999153071533941887716652721862692203483198271094348588, 0),
      (43432820739868066401517133548127688319491582178980510716712287287536529598895652541007754579993553612673154016445765734102646872587607636172253619017, 0),
      (64601377587234610385140216303790562095963361773519059834082612096835981282215718189031198949960590305893301249798070417184577445908361743969238405174, 0),
      (24939264511903056236933638308832098913401095067550246510234677184466240006225261010824423918719709353287426892154634212105204216334971685282525050554, 0),
      (88458629234386578730127113027360720326183062378407896050769332866699991894914338928388411049207678932649238198915427232045235963921016893440321386875, 70723238779388826602106567974256716649200730041867317231932434568003609512415505032670602008219485472517552580699243042141660557573968378996763156132),
      (61260855230543422195048020644997049664050182440973822401738874045091231042754804339289424624024076417632142375407901685838617692726380616914186417215, 87108376364200308563789873658767518326597285264010007568496365957205195827329500868077762660492146224037636265099779657938013377106461934128028507441),
      (95709098482781756393215793378907244056860673429161655777547851464103802755062771509693870405360475034832662703666529981347188395431113476577733376132, 0),
      (56575343285133005647231723714084737364785333189250681464544295974501387473713883768228988178006892757288461022508243412470299612383314003151613104513, 0),
      (100635408095963093296035389021388478356206800993121244865926316343175849375841357902147176110596582204782940204484397136137764929217610506784393158449, 21270426694377301431252984549505489932601447924636381347509555262002528087504629364932153469657035308119096477199747939184055313896050131059563347951),
      (91845904415996515325672530694397202465185271504030213774113120790520022519331092023416183402108710179723097106672741105391106477786354364969196195017, 0),
      (60233100355127405515063489504996042703741660609733410663540218811063126051973293392399224048242989211633918894303460102175710614344846034583270468019, 0),
      (69429552238943872020118749527256847287277549602654478349492749431846182256049063471835853980799875659303033465571566273516819313599737720823790183207, 0),
      (15054658876990806878786229462347359369185284988443147165831465857991505891280387992412769576670203353343895171896257998510423838560435419484699983337, 0),
      (22150384367694624803841675744969401531818797662830142453017225426212524291749745559543650657394850073420797389401175626631142321248028375604848977539, 0),
      (36570959388209228371153125224559526640003729515872771617951999007074653812907502806954222349673546785763369700026743869754606724914799935460134822182, 46772184385523949068137048284279928951063615061526818095028677944265883221919608010432490183089597765553072831103494587158182387017629248401286088764),
      (94943684591510474205792496303386980641393172119347852577536846377665787088914730961767434428262659190680771664538311778706767517444713644333635158565, 0),
      (1513402932747049708607368107077790312090908435486220980475189093805264633195546936484302518011431173282406886727474837327523495938669286333689752863, 84667547762707430744209768492914176738262131387502165219263007703274951629491455696832789886238718286463423597396087451244842440226600629681356091257),
      (92718477902842404650509198068048576603064919960413219082877914319184446943617304214806658516921153878005796122696319955205688327130701724327279012663, 0),
      (68155531775788426152097678005689643282657341160837077202242687928903762464132599193063226466439665789346864008587864299266549878690429062219721477134, 0),
      (59288300448503663649388619134718238512039747939684434331451182829346075427664959663198771901300118378827952972916593490568904074664708210634783379493, 8243912826853430666890714601516674477399064692341553658031272158860538962265174254259467468253715956334013670089174423802976658483957215404251832826),
      (16739968710100708450569027816714264107330369630900057031143839517931991306838082652562781403723380433090546558996754898821653037403288876385778611914, 77231593057686368464358324192228325179630733302562958286503624926668323689274901917505318079989421733581310263964404759312913440621845767251378373712),
      (95024326077305229566424479959307354988568932030418128669583669399734109935283618106675059759596610966084071977686229206831493094689843812863671742934, 0),
      (86136835479748979868635070278742777669620490811397468368558832056346774150397442073501232350290995347757966906016834473089247260365593452680344884879, 0),
      (98778905511181472987312986866690130191508120037437826362109347273162055962033208029580948897830134241772574754398680105751315881937717167673094172559, 0),
      (58204028016322885871585080442893061663260783469862685538539207040649626278796420951629427019336592660229988283620982772280642578117753689097015758540, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857 : Nat.Prime 19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857 :=
  prime_of_curve_certificate_with_inverses (q := 104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951)
    (by decide +kernel) prime104504499648685709776585723143449066244949918562177886858999083834581779920921206722752752813832101886762605490961313993346762651875216516918456609951 (by decide +kernel)
    6739417143145792836545166784920062996059949157788023606753602482292475628416619106258457262562768223913873104618386100322304000 9856805156293851480743152596793585794463015214131656050366893863621348497367827719090428706126083923746345468128015220180372582244353365737922626436683936075359
    79178242003727641733106413403240781912824199731696777880461877080055048975575481465901017582067490618626687436099099503303686302220314777860204243274533533441 2488949800427083002271776125715055703903290207381801868720918804318732197805194256388199523524249742265462590260318737291027853593745334513870660101869969651291
    [
      (7189684549083699412361524678358193911380375099173865250595642276463794243854087811826077455415679193119540482015023211975969679531367088937773095570558275033483, 0),
      (5635383256229131478829516934030718821909686603026047546005503344912364402365888560122986955725183554018492452024086601723357744797810733404621120650074075257711, 16676385721759529927390013183923613635027915607150475957348935773409249373952083571097398920385535192004127502721982025402859273115039240869120762998185059224431),
      (12399325135243383605911593756579225243967556830554835177455579577081077094074061985341098029554944833027820016038835750982729747184913570819244694345619354897315, 16148675721837210842602169912786809424893698657999842384115792237102059359663617573410311237560618359038409744706215981707030040617838068815260331063788894223243),
      (10026417015986437348553392831456591559258333969452421365312390248270346436248753462344542126657506074145056163614215727284913467187383738288248949893946653640065, 2420130211559702690522834472987831943733098549502089019983123248984164033534510446410549773825398885866549212851202533346334348962966407174376314871226446424888),
      (12714080506994430922314996216700248928141005114033895105479218101823329760786921350938883334078952323574953934012599032054743358675036657392027521346451624099964, 13548642889407848768654071969994920863823640644478855047715215122834653852324311445764387697384926755189400613916234883906193165147091252690313834047753970615671),
      (8987820038549095965712292080140748353947316158846730383976564915957264121179327870434067456598772249098282614171104753813156903509485684080239226137946424429797, 0),
      (6650559775132965586902251711047490776497002458285860556074661017933412506098024454667238037233904210592778818131067165355217431028124194394559268008817532307618, 0),
      (13694847042600287123835208551579487870302991822879116621357564140199370134165038965932230101815195994407762864110845229619970682792573574313483910790887918844750, 550895057969351974965748413758340445044780003116849471252559967072255845975272288011959411724280992881026986591093805774985081007136681924673745063688417353704),
      (18082451521218357404955989179036550815975601340030066161068408570732289636574517563093698616405239344280804691798347668101934574382295034187433408855430056753101, 0),
      (9194053850891017312815216548906456064700119902964029666614445376531383421437093887235507423309296140410729128618231727755759970883602247350426596872048076071301, 0),
      (7070032108596703687467975769488974141596631234993486156139008983843605775013378918264446816556750603738364181570462073875606550459825377710290948461309711846444, 5289886986161628268789884818699684560238926407989957914744487555422009838540443740495206628238236116086472073143807140122993493972267407511221335928448427167567),
      (6489984012661540806501404082344611372062683452796441282751557401028078678011545385791501728804217771497291401103594052788517981878100664927549798464077709595257, 83036588612207195184561593570342114070227220971299905199010240344357735050686550499946394152829666469884776470241183209081573055397721064379457711030303307200),
      (15943689141828490956496864556989622936624733713225687097871064660171579869782395951395546067857821934033252284218216533945426360705674263220412251120723866710014, 0),
      (12007110363235530113550541296272150354770362602904270845356732931234234731957133426679729837462110276263604611207092056776151729186196292054153289708868660630, 7540286172435968969967670318338159128507903108663754994287640283563494001662218541641556014303405107820228217803872638936468910737102963932245882492949982924617),
      (15366697938026074071498154402264913318942667173510892258976234886485527499114304051445146820117339130532933947283230063336473100800883932459446562921991162096050, 11035253625662434084689112575716852711655538337952345379669057179098570763212487673258705678922409286432545353446731292926053738171993469760898838759566266134996),
      (9596838123464994047421279240916992456950954822546897095849183240880910749870389848596348155494410137756010887386686379925919093308308915405426641972072900692879, 3613406451506883732724986023863696707886333820586062600207159783406781226206353095345779415971655512480318057250221505875552162436097206723845203482558441644166),
      (14374517865305193638095976274625707160416213363054960426783546625634463675017471500977898591966815511911692089880538743923501801672633402014414527676729102396796, 16748678480707306177467360589460148486917763424343675329046166686403031960824830915250386146355806002884951602052107384821892242624521894349655635012095407343605),
      (2341140752519014765183536273026058867917965656747282612056302464111172399986032728573136587202720550699891919559351582671934255260450254644636450440656814233300, 12043309289889145306800297187219934108068678039754403815849625202735223543338193280831037094038910947968882086392034877111363774932489792328300630068337819065900),
      (18871578581659409789130159695929917742100852521170769565677252838127824126409634378891263304945359085879438374132756333328815614641825403261498601692136453292301, 0),
      (18463114029109961877877817282134850460095815557661642095641805877228231846828098663345409272688748795360399302578842973223796671859494671250375713456239861523311, 0),
      (9925339123702047801178083051248907064532656737477029837425360258706626077687392480524777494394956740916054654449157315556488775573503406901630553813081658288503, 0),
      (3477501646910299081478583720129803942087183519116371081770071867530600183500546077332333684036636906236862969181655806940394125025687236917272924183011303299973, 8860617834893553913702391150267666868397207592570052828661496689583648918022750629846760128836884785762523640820680237646598847265803252763425261350205961403791),
      (14090733378871970416353965644355706367186212075939180021505866206963250210620207788848604003135831248196140469250389811719642357215612824430728949130326344262262, 0),
      (9282826770047195072481045649960362984400449467149290320769510397787218719609714254388989733819608672278117004676997510207712637977892761142404877304464677506069, 0),
      (6003750662266426663736073532130531961575679822266284535142049287687570184295408739666073705298544985523709688500854260589146131256518290960215306502202429254686, 0),
      (895264748484581957744266164566207582596573658842635250306476319580698725063891875210760752093670985474367401882636344270644113883943299238849431065863323114936, 16572131792115268561588952115440059802292144249516940019485449925634696451989132209737207333518525731433943008170601343101867576093733798650895327987190306683082),
      (10010061703797618125277660363955416803869583274800152976473927522015643265240036782156764442721144447423146709603367451963297913084056171383349771332810950557223, 0),
      (725252452899355059539796135615252145714972370177164238299119773053897296346848760333681643517401369125384525778096303509745195393688791123712295864754405016029, 14855324049431137937222667284355899494003258103033456497827761139651300124060852358481309092940993028195735634807167454173249360183750565826281475275182484367647),
      (11910474976749829585222135395507228349699866234328566022297047289771279066891738011169205360020021530217107172985289383976192700959452489772526964387934787891327, 0),
      (5402530919954752227571524636667957723165772079991775604618637702730388925278613545590954969987023988950399611409037320790216474076510014965783684329528064274097, 0),
      (1342754825174223317314034415989705087540947479128213909270345422346969452056639207842537874453402919492848871765244653563520412893492421868654677471429303830319, 6350954870555989194246842786631065076445650552382069817711239733275490057565086677898852923553315180550358719235378514065148809721980508703044505509181889838672),
      (16706317354490993313939279323872022577412120555681019313008936156604802967190440490428196691456980568830892434528154978930446844293069859424588936440551013214249, 5234021259234728893968133944348634486138948161498590842855329294680770888500946455300588087186214511136638162993070199337330667703866980221654543141119312551668),
      (15216496473103988711122851807870912658050885856316653076098169486871735879422621127978270534169640132395063613107668046053713240778904699609628046928390706828755, 0),
      (11968921948392088581324247113258837995012519216525418471739947043713304892869428680694524571465874490237955660676815919626511457810657099999702159772353424111264, 12561728316461622359315014479224050064467067402438288796237184006735399603263441265685455882088691950506050075942695031992773853744031071652714218277834649271065),
      (3210429024771591630930949185963549130689882578889501854517548420380234325260657392438304423760273225813376424536405743600550516505090655485032683061174703906474, 6870089836703285223842862322502617028230500903676146171748249764104734260399125884824595146259813106979434738089216298356784617080736010792928425312636604395891),
      (14218956410382826537943482593508216858854331913745065999941005272800767198238910943670403057329919591304332830606890036648056875662131742706496380452794292998198, 0),
      (12849062542332173314977002748102945107669085765467639850821448944436156235295118654346451197993558490583463962002834906615290351864863706605546715433444630984455, 0),
      (4314051069373346984959919132356337050244754655860319472113776438636859694251346261841866926154072395628822938226971800703809975142072366474489725702178679447890, 0),
      (10951888800891693146541423960492552243937558613609009108844217184879581195976373179055370894837509026536601722752942021259504947536572667408335452759804607589198, 6750062382799719294442859624199254046519091468221091633225582231394155469058555093739037725303789364091670374806949601001442722190820871746288881627090318885662),
      (3135934720794924080017466840319168057769224194892987039564479434775882106241964266648972628879543320776915365133741645118213939627871269131382187047836504596416, 15921924034924106258994788786229662650239334985303041525770203037593612711403499481075403470607437015004243759096470383442337481907545828321919065525112918738140),
      (7257259782989672621059048409900234058871487030071614766078656802029017331154488597247422215643856466528216960426698650449841648440523576098663742690441587356913, 325586971780466947248210247721863672630583807239145491228874860811583229411902799219670192485727328666388310895911778778935598895730277012813221457744338075063),
      (15443748327413842527274996463008041657104736933469207077685386930632456819398885482723746142917066962734884901827376861086517826321017431974825798047465471033202, 0),
      (1312882948929012229089113636350359292603022022932130899388460438276861733776640449414344722984995737867648812884045584272525514688157651472195433044090366278891, 8585277568769407436038291080707374246066479796390048454302702899888514901292130295058017857490482178679376135100675344702104793281404512912178830718336971787212),
      (19105556743949027686311817293307642210369927238281745755373996592534867036627788719799823158044720803633223264559011121088034134493191425280017559058947690931873, 6092704137759729879475722085857931803349763084994041280623943160992164687854200915935450628409064452670315187220969970358864081657190941165993401126683724979051),
      (7371723915465642419695258743538000436816947689964735379110495281606268461144892903828744996429280652248271952482813549331056186690087698691975869465264444160678, 0),
      (7899339338424855455384472195956351873274590030826873184472387998626337495887424119364412087188627230087868088269538411978712645633804231766122053634899188771204, 0),
      (2988453809737563142972309679226576425215657896426161952734120625747047636792674710688253504855216769886465438755198211228460588934280118450347450507714299197576, 11958175123453966196885181516695531625835489810486565449999781260648578433226961384554259885648215791821937334706546494952491996275164598380670551871690883315719),
      (6551478129327554132190273586039759953323379340953841917540010534327276921688182266033642281757449351983822785777006028199487586913103867331827115829073183840720, 5050994507150480784815183518755591985793322752668339633571673762838554429201780993072580051972681891891148023504893296783574898576305380622508838353781329563115),
      (6041791513496165263887191146822246809448228326929592580673393896508822967514696410991931025504701141887064847162014897179970242635462447209166713091822970715729, 0),
      (3627597439050261438513847185743996217482887306882363466168502428016922277917460631845023187408541060550969412864545427346067896094984207430623582075070760306293, 2023415562027141258222635968261595617237544096263981848502313651195610430995737105306020977683574395541463449827775738860197933620627945139071563903959200366614),
      (13068969599274054840973253026554034299898137503907114114986095430747441667129497502786116846446582688071706582806420613849708888341559254422434713452702031245184, 2960254530538107612394044472237572546651966741053585432833417825083488927011830193819575157688462256283333239843905613169205056642745411650514608040739907167419),
      (12456206645063995223617369808209401513275764270827176987420608575920667438791723087736871155071773299814397082514660267681273299065808013035981095824142581491305, 0),
      (6213056063444870492837683617085533963715758695806719176903827449254763368577770395534009336281140629967384578186239262781232045570887904770679229198880186713527, 8801099735185141104088022802543038534699203137415121098129112564171032532927670869884926955858995171843399899798300274257136587062991916452473125973360236015518),
      (5802375445170957899794358420245576184967959455883825952566728836778665243988191153287984437458722588709553274383771287183912192854319851172147837289924255883716, 0),
      (10150360608438260292719809854731226769062718078122933600077050311504094089160721002652122433648462225282056691163487098348092493033669350688776367994480514011551, 0),
      (8310723500737556111153827438281963725913172772089323257462264893676268826882528692545209264663952019967471560784786063959765468233397074583423604550996065064994, 15897696510366738445206531695015141077413460489013560866673045783141081339699408249955231090125343710065459035645170895428644053515093707001452678751101626931123),
      (10665733123288759441564035209865673249395796241139624248241939128012223353743180711217824143600816271522125180479739490982969147482362145540757942965378032648976, 0),
      (10884403372446170773098744189929260755830302751542402061518585265452204452460839541679104898408497771144758590227403977188205570593333033001669094791124728634300, 3124270213760560520893430454943380635962927660476743877403218607715407320937577286590611175427310637124009966594069682461955753926794049978110398228488902537109),
      (12771629599893383914654848309953502732972710127425796166285995415398796307993129236294146555483771338003465345560392375064501751359094243645028724537029554686045, 14246428754333778265813121384637887653263694210150521511622787576090357110884619903638907522788737051079624273317382967102382024332433384664633275507225089107079),
      (5778153556983660978426640878863337127208203758443439342222502938677744130217361178865028113604587511428482015439491595417071182482333590922158794111773081154687, 0),
      (2958259077103311280934091572633322904318366143143050523987948705355585559880046370920788284308665674280945711256259748726738224344297309132862552469848221975416, 18855360147360190104400112207703191024407156721942893757392399458093390934095715166562282838083571415566847896427253767167718827854879196480388725674691420817371),
      (18403483088454781960068758408164515815055327791698806317768053198186010324202112411789685562702012627777265754992340232968255693251560946119550623252149033015387, 0),
      (6903192540489507315835998641072811996297181815319810666507874890101019703155734339481631315251647692442334582978533555728743187582823559685888114355014130581989, 0),
      (8427204309449507997899064863838515300305829809086976679112195427275230017626901557901952650164991440414318913228482256842026586903231028754856608186023066769353, 0),
      (4865224482617403633741730372929100160479714125509084751397777352189946974039115736282281284587667475195460544446747543651776797006152922653486384961651463456937, 0),
      (18897584690861646805726921476251670474088997154268617037734277670142100299553170974026656931672233752594547773540458111992468873899088987136816316213630296697183, 0),
      (15333533423618351108055227968801171174756188349332548550798074087203965483159943584667901943006218726315782053002200223532218283680737366485241268014366833700028, 15884236957170474315329791893412174538178888837661993848993788668390942881985247201642939706623114861161407332234388479772355165238716824464953474713413601300492),
      (11802465839361681946005757268761070624317210633943641727543350353671422673812474032196287007003109065156266401908393126055289652633361949171938315547444794104343, 16033880916416766628363098539649867323639684063947663428829596679907696307076807636189557486615220791701565793584706350026620455830713232935450882919028667633813),
      (15000550406886679447249291406051913576880053210552142836507554138626280862630873877987000362224218942808462799259858319821122260410076214067090540662390412537632, 0),
      (6269813746165509567725971783933549035495245160642404444867328628088583018969093487270941248336727787428765180352660503145826107222882118191961443572866525698557, 8414197256648295254177747222036817280148019257965924792177127751573137067710440621305310578936053535338904363253357700680750864429456259497821393806202167749791),
      (4493742676055755139945793582597278627255755104631060834905025896616074810058537827071382947381970413294702581808865510635508801588725011624662098161323082499480, 0),
      (2007638289842309026657610976039683469727253228595034974206792083166585790562558921214683085121238358223875254389162375367235833023865377434872512753972602165796, 0),
      (17034865235179747236872847040606235954084030060520708034691869251999381572886188892113319422724628591756232217519630708476306551886779878214031013972380823564253, 0),
      (8629141060849409621554493963857920391853528868966889639983490691175313980132539418173020666094011839417608332767446368953046260615053547047974492828032478914276, 0),
      (12222950069942329235267165184674628058532171132941447559943238094094025421943437604536889507075171906287779084113752586202674869813059298467921532797950291468193, 0),
      (10890003048858317189478011380776516647479358673188985902678877390027592648917742314838602820117974429268427008107195426631481911797502645776812169830861412410471, 15012294258249308701440205869729587940236798937506874693848328217983203883344449691923518040895269536239621012511788644992454495016134129698645656932754128319229),
      (5099812001918963437783440369518714524937670853414463904488350020013254857191721360276471534697658825234834404636723070653658175210644438060743171466740307256235, 8463370690430381498586028579880243440623740552844970237853256681075054958309044068495892114282667533477399702071319947253579547134753683091302591911045586382367),
      (10464812320702472491758775878984984340675029589017805189118166986319210978192357107225165544315439764201093896286286026438835995218754104202234702702165195243763, 9543269248578605755451212874544846812686105016566921221781528770996411197622131201735573108687986025315537439210019360816199346926953316953643809261110104134520),
      (13000452706830476236945363750509200727724227896620098660607189848108121842125245409345229566694879090678882359628048932548044746505369234050294331830305039397608, 0),
      (3866875815524600639986520417686109092580744292986052226687075054237593497891613971697933286728100146761503133537770105884517550933045891163039939671237032675447, 16830177914157963224830261409377937514279885576023163773221849260078942284444132454625336413624003937318293153504186592823989482423065199234789034169246318032017),
      (13347469385578743492595775694937817636531461942351030192132558919768726604144746567929055362855360498197906747560937942021076171182113587160231319299504399103160, 0),
      (15115256085771212642740535310530355408022884977300904674182903321065500746326901902745690276696123480571150333943412026165653474278903783745549292113384657808724, 0),
      (2446842835981451465855994597568750121951679475223325509248330560146719687895476350859066010303035468277493577139652599804309591837023682241872050134835704641957, 0),
      (12367213031555186086284160962065164709647010651905801812104760024794902184357069912310387523362385563246219014150605945482856851279422575764170405513867129239400, 17282851370227271442371811034539732812695555792254900968985200231384630594195613510083482940585434374271419880820385309701567512185068121779769722788723015563925),
      (17372548082155482567675326489679830068784959055312398985694896096368014009107654191236817025784314148024132188438525347052304225818004013545427115943783680729326, 4978444662918101756425697892765362831521702635705372452096439628332901798341705752550310226877742992628257672627644079745882306472673932720621090798534092707729),
      (13993246042718592038730461083162859670246541710715229824685124109876973700203084276215964508317069468207272115997405147980991392696235394662419027655958527694036, 0),
      (6200886158524377150997013100146808379259383534500516962568327062372351882998055356658090188654706494928264252038872718328968185426669074285781160385848307313702, 0),
      (17271443769955226913925574671391121098114802949981398579754765796924420766826591626266131471428083369166601632163586939266489909750677950598106734488800554620663, 11171385025191594706917609057802146605162480836633411677328653463413068413605338180525295474337235378967771858908582824499511165661639969159637999462101911403934),
      (17771319935205768748095555079766811003568874689656198295870315089228810773885135220732196454063463414680111095149245914496762289369109749304423997324327647701260, 16409751051726873997894344254333301893276874597784361580985665628677166012605747709268120348357040962372885466536380496146823063769963150978353581060309170717292),
      (1772951438947854645753620659895277644503985971038896503553499391321722880258401462045542334527068682358160124710511554601890304549045377191904139435980969260426, 0),
      (9615753971675818194810809148553012170386130219718397658895963738264233850123250287130353388034013894822231584994506947198384826504992890747983457314843384107079, 8565241056643420461474931916082049149710881376279211224935344382220804075686016707568419408152256154721462645588880875096624521139819578679843166914323249974817),
      (13160372283662512624223725308105247007084998552740380043345904488500692621993125486057224203965615953105666368590390269759177140835085014185681343529042923066484, 0),
      (10972068080793124890266189991557496745593293080481846518477638226749266097288989657110532275275468933413523222538236497067307017454030476660849284933864505481102, 2897251740023789041341494954374634776949149076272776620606768128227535044668601177534096802529374323191368835329131180671349902118374345255566713051037945717068),
      (11454702150410701453575843302986207245078830302259427561921527376628793374281830588695102077583519123772407200925550834348557357201887073307700842000654430051724, 0),
      (13031292186995944826244533018514562360885432520775099540016727069793377372185419032500403173228992802419345443089555836979431554145262598028841902837858655758461, 13299078983450633108536567887735978377066772173650378799380191494812187801057308264312431979263864288612820909622642372402622722413297133761897992060095871095236),
      (12264793606130528633109512495124144706770908708286455460968292337699136993948141128516016825915126826182056059430620299877925674781154183759526986725455877535425, 0),
      (13056428889484482105027918996709136529557301694174795362236241432837035349930524393045974781954975761553904007259750402089879266034333961551283877974759594467068, 9410137159990945969642989292972974474259986597267858566298001618907058980721674187498715730183956356191998923023355036675515396497083311020364947194461859297450),
      (2810136398798550595988631793827005532281231626841316288635256600423152272478299743451429925871288544650515141264930508015356077981404972547046312841385334649665, 17806177434030015876281263840711567537418089320057145748246025057170787110333541298209767366529227800114138087862870617412862235958821352451058432469456816283441),
      (9341118068678745786254055295490904639096889815335085657947438013499994866721262467078105146378316076113723086287623613850391762992899515112327909338010646403353, 7585263679224234049708425969527623704772959447841026295406197667142451991803082817618047275715063267860394171909109254668776624764114740945668012931271416767789),
      (12768462667745247961918354272370246348097737481995706396790984704811840487167326539512993417134437767706523217450616444225439035602657841131602918876654841120563, 10284787193677065447398777990982949025155776518264180142211859613360816559972517040950225740107837873455242237929514576340153062834531067416275826323817206532107),
      (9564978078303591747160374344016326589805084176744974116010687369435190267898790484033757675013434958816983056313115816315535018946813082415579559640634499262401, 0),
      (5941489062637500160358578351059487812067601440977504066784176132351632445673788588628375705819940669252225038360638530118668210023965234713502190105325177093859, 14468617558592862318347787366406748783601763480426836576559507781485400323327425517276481280881355328029677874819696375478377397811002892813166108498974887268017),
      (18999982367644625114183592504269344849409881332086211273584195538027304355343189900692364675052200011955717345929712597852935139781922208767288734227565787537124, 0),
      (13850973498170883503620342825741868359528297292893404024591831228477507220221274338273549570034583864406675850994736464394764077690228605673906783101353904692781, 7856519253994539562988046717259532458081180825143442452003932461581709259444817939589748035798593996573664015767118200517617697638759372183349211451002332940630),
      (1364445403756466238515543603795271394670326687656621106083129228598640371196245123798766164177246550005800615032896576075961221039959384053657969609815839505759, 8820581027615803646161917975843163977156203881330030705165988667904249563863077894494996397607679971998760515657596680435227468997280650500019894513359810285585),
      (12578694298853861659975311001549637689022987469769974215991022893877605796347661497082732975863073573288217178070613345201078061339537763195277117051045979460994, 0),
      (5318468049442514451806267657070412334837053498015244474434482798023673675531705097243416261725451048778499943416823702002578858811664316514656378187377171807251, 0),
      (4723337667972026696543070270574532710637491139271209782078806294296619751338988701778848246185121516321150184894854027085239237780811958744759613637111061514251, 17524080595649793313343781199026851243176432642508776952925047718313234126929190263491970346166240401605444032559480152806562292321905108640198381160210315263967),
      (16589204281465836374669336103071229820272071956201462690565745960583685687275224513340298796591254310894759768864224969225093491202057134267277187582068680308791, 0),
      (11518789276615228732927818802894438516806985795649852786294484668555360817299184673031870745899081012776998678059007170789785421636115814746737772366755920172951, 5589237249930951338958819515408263750491221748242021100777519807066737692608042755492500626295147311496662549529165831608874785894918715929236187348569087463710),
      (1128862116151135375331483646101868029030016286158302299968609404535560249612430178162772267317128290617219057134325318160885732826629281636205529122664968729363, 0),
      (8793339850929249435755249287804502411925911170150059076349317665443180620149182079101201034693730226662977235505598611522102242843753220967198220597004060658071, 0),
      (17855126462565801947420648415309287783811527788636993029040213941544434239033710952022669189835564506102354362805844849363141579458425827495819375534969026123945, 0),
      (13770301950093743421572708115448386179196167347935664337903979296343213675992936815928962955570854123527790734496897922652227328217116440853456066817235995905307, 15421796723052154887858582549870697918772510025907093267438330414198897569134031672357031745551372142641288319077712050177272937889596022533000912579973432935984),
      (18636660950033109640207266954916679435171501522078112257778616687665146504330915512489360882846417705481220965525263736657939622657482332215876393004627478126621, 17685711309061174558865376681785635424590633940167291416577606107856768722320052929796618705820331355132051442230988380680669778953084336358183647724616785296468),
      (10038706471307357285689906349166746019074347708841309156673526355579425862958063708160353712087926129392135044397024065501847648984948251413110494148543416903084, 10705359937753467356217874702695022167371651552604178909592898644361495254180438559538919924062924985090086113272397246109471898591958942143079399422362216074217),
      (7749626001145018276058428656441268050198724306238050304678171235613281355693689989261067822272287970057192796828834811800023668581369246066930841028096577972981, 0),
      (11974356549311459362220359027110947037923273214011013106304259613915635899120532240814884813149701262116546156864134815877401761765629614554580639261180077760470, 0),
      (19248241121085799756472723823178637890091588011867897578475054808242463228522918215593031240709161073228725944305452218467242204127901003827275884144374980382041, 0),
      (15059536620726715683022562937525533982663271621988918925431955824234163011216860588258407912318258185025522700441967973931911644761259035439602646200209602117272, 0),
      (168772674346953506358324977776837352081337923756009536841277245106189103906982103182850345828395697416571366827470653704126661817643901804635271218146539726043, 14892123009068395090907471631344714641291928030792030462442186135002552132330717007337479978316714883367077083981448415947195310483384477447011753740618022318802),
      (11845227159033042458775874861808257491768497992326997423671887764032791338393494743378633269844099786788149993109575618637907085790307986156086467821481180180340, 12320821940127619968097755083940239914976245874637391360872522166925559260772397857367489763872229154924702398398503647217699250628596220108935823686379199646142),
      (13730937744820429706870993017418638537296505312965235799216969412793504395662504823691617868354115738753139291984954306172322186202145245697496263558866137172764, 18070024004577172543062441791806002008003972105156848729791112839276144099426009253845676812929825558744220604950488656757980082827824942803252257542606382789995),
      (16897143629500772971728273276394190282997239693197813193951592034862215496303352328882154450520825581957281196437401716405799515432374221470560299941182633293601, 14183542491479639792700218749532055557146561981972541581930400845302468063316854810517106727292901719369690268996964428279190276485954487061724291551328549724713),
      (4659037889176629472883140562588344348804802325616720426797790924156729592754355139967207137666618039984326823899071679069731458200266580598040427620373119315458, 0),
      (19049789213159177782401058858162731102923228312621551459372516016779071524506327664038507950830968088515629141751547603973806568818703680713301435076474263882392, 0),
      (2005916894381530041442380051778866896769570012197298363560480591902548945583975172521340932127404796103607734095885735228483966591825912323218269067302332000312, 0),
      (9870909149237456659521820765967831062509743859455575364619702225174952291023845484573467286920216952474600712274982879907060831634092947218713141133872826360523, 0),
      (12068675642949802731430237123815345853161036307387725294123272162321735209658194424827099344660180748444139066983702131170019176784007068341303972811273930661940, 0),
      (19242875489167639767973516404813088444663839810408692005843997783758261687659499624475475437448978143483424739624934494352388254661053899946882280093015336663702, 14337116331944445706901194983932663237492976563298696997935157025326063295809435957098070353377805523211249380262946354217520653409970142566788428673957066204221),
      (4062198636137628012833419727961112796786664563356317674562599623615625803540293127420907571747525456148416455854945334516274515427496669098883175365969796187845, 0),
      (15866853500885471895493247557819798399563781482149759697391593670343132236828924868173909289360678330974172629084856065757307941003722839847178498939637908802570, 0),
      (15341730778865403487904194577851853216848152433858900805786271278028408299553861791486625056331239916152788263490707530790083986788243077675479656701525359833870, 0),
      (18015829349221589551287143532345263291237005759182856093199937244620726562389404975352327499386513912240704243525609016453119170051844241655142917089110212511045, 10802434408023235769571753322278760016534731073701816441493191799864407506183169586105904311580091160418080037415899527966166957924356520624951407908276293740776),
      (6009986824507271435316579020297208595059779196973332411616476075453820520130168020708325648219210526594725209972357314603202057925626322528181130668494594817250, 0),
      (14825217843926435848406533395424515459229537591361932680747227380285906876569249094106846976780428141497201146955563909986856255662667320173404236757118243052024, 15973107788135510462396060213861339281926213398674367975572069922471105083069143392664958958066135070695909212648588532899230297627886761730458575326365100483312),
      (5877021126120716357907950926063961498956018331590708313076661558865608139810884631262115621160713205058999990802047579013470020754034059754003222467597730116362, 0),
      (16072925989663351854312262659276826915897264738550143757907087501509688117723003217080678052876518338774800952137549724290356437061534016700687572676923217037348, 0),
      (6673674387738973235574458183766695630519323874844313358755431867585500953490889250074794662248383144913282363358683386651219130124518275953742596917447619611731, 0),
      (4755233193807837250196277651449009837067376622906263616500614922753782347730812668511550360738465595043691851343655937851806179383773990294092945858550158467327, 6988621493862084358997772769614061414659070468822027470605376300862407748680213930909482776553741136933605242329453154639716355294927972413961716075267608993473),
      (296385992851851306222401993973130480219298043011677114429691088230621370149508845182656631818292302936865299163602898798392407201073740438374877165369775911405, 2033609182171768256898224365315907739400544696283169425543585201163788719755627890475659008851382074491050801126474024903620025449933353417583422233212459088358),
      (3444858056486317803660695920638551622267459689496741128056681383806909673659669522145573445624956803971430450561830257615397641984113863173550179529730197540534, 13204827024476767663416401381441897201206794755901215928839462684288361493907834199583677163040233226095336137141306453501225194933511917015504096368866418022171),
      (18754036510033611859971133204725134074589402142206981514223649195343040835751074927720006192992826202041042174629559027012544705080314602338500806540400588582276, 0),
      (15130084951245120202814617144366585670026924796238964561160320663658602216480006054275400590065303800207660289322924754225263594872397628267467685182831304446286, 0),
      (3284972959846677080854249342849740466942723079025045364837692501182416253144659559040671310880858715427186566350219140043909190309429582136901967645707727591244, 0),
      (10104431434738387036135456489647828142097376430958563962939768309597083665120075783640848580095435190897407423127939681330750690678669661821266839351450837458894, 3426457772824416220426034671686454950651361152665146179006528285135887266426635179593827116011922607875509294330448439228168718622920543192072670831213421312601),
      (10369710634727455505924318762163393463343712169220477702067220892457688623501759206375928917923536593660769888185446522060102264190272578247028997799680688730970, 10598698895418134786486524656979646733553220654284209794430795526158724427173622897412210533045729081790161497165423497948669846580528845253588894595428342033856),
      (2569529407186486074582796764313836015733214975110737061388288386689819244599732573725981900574311287169632365831312754418244146897704710233075802360295970026431, 0),
      (5366866603900907180999189180156231594666842652520794421120037529907274343703085785994272351615285308151543956259673254164040084119344459558875518302439096350122, 0),
      (8537569318047861816224317074128299644964152465809711431296356648792297519863750464974420354511622255436427977219389663775654295536775091065133437721670777814825, 0),
      (7202621609718245773669661902977488886190246195623723829147679437257818273982763780818780818850056347016672734602176891493599561860441386908349399222567985720743, 0),
      (13302186141395135884159202198850653139708403326303546537332615697767150737241719490179437600032363725609082913526894266862157702869194536260213801207057977022401, 8870290134271124237190826430658794307848641322124673453187096460697062899219331701965033885187495865973109629981768226436480195544939985211126925527336555697721),
      (12042090068517702672959482105360321845787803781937149762110837744890034796686937085510241115385252960745901853635196064743119712917978146798356173775627404575327, 7109128098455302171639669314677584043145971520368301658810259626425235610410909452139165759411826226813253569749639898016474677395544153714853242139935724034650),
      (2696469790140415348437150375016548305419214262444454958734287167974615846282308550051442725151362805479783666575159788329018987280046552590909050432813161884214, 0),
      (5330193432256231307723304288388726977804058715943735353351767759433617729138201179719069669734110523848546187375498012565197428987598023394865150513360805552673, 10634885322963816702591545775907496828888713335083484454541077402431687581553021008911591209148682752202762352518671003228794529236842530105557603634854900609628),
      (18428691152595824893903954029132826328444681391304774753336947203705893173377714869400333577812151299183238301777180520629654281994412329837557297826392116781765, 0),
      (13032883708504767885566286338756976261853179299493931950135864891488749872367426637956072634542482869182471252376180455449578330784493778484839262588609372159894, 0),
      (3183388687505315113712052886952606115155078160487313380747692144662236866924709650827530190148593318527560708976222884628581586340011461068636987961861914281507, 0),
      (9174848163043489146766192615335938772079978165372005968019122160511893010860538295224086802998250146783961749193537961475057081721907709213917777727184837093257, 15491641215203158263295147915498421802870791006413775130386696881966176519182819966523302838203137819232845337370970044009511651839541530346546915778984343089451),
      (16129854940499498281580916809705348490245570855890230202129427413003869900890898918875431674031847258004144047337355941228087138263932267201137847723511415278330, 0),
      (16580596799498395831304844293872609340175886261632889788889803825740243349240951182294012175756289217128902557097498604672800919254901250818657685726305150146471, 0),
      (16742116090664296612418083816986325348940094892792689019189623851494747487291418662448042103023246201409655832932245099264759816290964133835718386635795278547999, 0),
      (19172662595237665135680600529073803491688639222809904846486438585226345893474975340893541519439024387080953480141912205759342177322857289624598336636903465635527, 10634657572937681449649697225951124280404877244127522572353859240639286002883485518525927338666991066624134204731864953879460814536071159977755270677080372270969),
      (945734225217073591573939190167034951736607922772546766556702099146702421863866796393106960231896700307998283672969045532310978489618140293870674797460921716526, 0),
      (3715879688839987909054729152400087558502184627215601183630608691507532658747729297392814471302665415270098314471248100977612793910198110547231823458898152498154, 0),
      (7737762658962060530119305886714926522606759759892708125194608981704840852578057425464255206363199246371827170415727664088528843041667654322941834479442891194668, 14861745783378066563249432122764307955660183727826993663417306943466124196206350832317431167610057233350545034234353611508020959356121990261245440592556586771743),
      (18246653297632018861268396236086780608793911363113623986534065570687666306985575389785935509071540490226030689660044800907488651493239291876042564342651712815987, 0),
      (3277943329562540214007169722251385405077997952583963757397753245720055394426809148716114585786576735493501311327462388734281396361413342504629004254949762563085, 14406850750017806241137139980128346906702960588235770388470202662078240310133991156858589643144283762661172806235280240456404913906267498495048721090078803707105),
      (5799253085979500464806400239015267081366380461528681851314373155005788289450619350139438003589222597401262925655642341195566576103632458673790354376606816335268, 6066914845750290461613344694800206161036140837261945961717247038784245381144958931270055201129508821082730139891023347635965281249750925396279264088585870587246),
      (5847701433010456372769149449290838346935429131815219055320119569818420936170881646241076172647308087745314644064305695384192805853932299255374170933918915611419, 8016179665863840934215664525523635889014063405395531934358699439414076057550209353939545368948770213184531899124927889914075737665290701121529433630008675956335),
      (6991200345192944349769627837018508166577158371456293404580807771554254204273099829959311207851671289987878840109800887173478932131535447917713151105488801751889, 0),
      (16856971277499803530818252649556573476455015445479589294068562798023716775167299287255020933274180864709917323974301541111247056296321293174324481310828419012043, 9723109167435216060452552418819891977895068825544077869348802238644364522868840064123216778558799062964356132161934185376236827625842612966572680674867700285328),
      (11660912492471542648631401854437814137526648943375040222623668799748777079850779490674064323224466121007257423272333929064889227479720767096591662805175125223801, 4355475010730062068697961292200631206478850226295446682095355914444402617288404557268363442844856241082604742423384645887937462918989042770159182445100624114580),
      (9887584353236013340237256205131075635465052901466328437449276168784589637196545895756220146363205254704141639035768097996045254440575224409204825857090866433572, 0),
      (9426883650793615248641366952120445192046227563221033070651106924933576260429128434217336671928572818888242236293532356632319651918067654848748328424445974846001, 6140341664706354132968815115589302589473569047020466110832511619047613805735499952268157998401081146346137452774392627082214226612899492494372892628736819912374),
      (11192458763350995130929786996233373975742211550242271063688004291950690502726847037118646335394110340469301889672948836051277876828370211552433811177081974188584, 19322958198546238317793622825790125433761816840441044735893993068554331248608049665201647793402841183715995971939235687736030624401337878007618082276737116940661),
      (15778867006994641963985958856044198433114711731190389881897751958724803843106270717804129184703212081674606773419630906741867180760776218379217064408747668882223, 0),
      (345336995058798036495125342320390240150699216745492369536259150725152826334469152515052153188117785474642214369123633856168941906609384692743580580113429155158, 0),
      (9528645581211252106154223969747113976302643023240786020454934532192904911549916146931736011931756013501342147729232043299847801637875995222135958065301552164447, 13839942040042420328264257994627202597163684030447518389250737010771857550150636158466218510240047116268105915544463995439605178737966194319176369549747090912511),
      (14424023273155705692487471238660441396993960731534443564175091892759131850491450545505501259188455147654205532463129384449143285011231495584619650781849876923583, 9455699234540594473321538348931797371152410621075647439724714263223818255946704958901413374009348089615614917378862699559513934954369275030475896873514244201723),
      (14545297789302469313942605971775793605545798347832400203934492716631374512495047347204705348348699786787918555164923415842727231788631989163766502109224764011177, 12636963084926976882251479741329368979369345230491961001157489068808579979995266512021297535788095211283168168137865252654797779564276238508901832836349395062488),
      (14813253351957774646198883380016464655765973357622287194373594160551646819827239165500630127564845879695103275833632928110531804070517218786010822532960213133460, 0),
      (5181842578757241611780806648592812188993465136661879976311341902338330468799892974134963950334695802197798311823483177327383276530393647595712689945936424774414, 13864993132401624982841433160019780807496882269512998004605592435669759726343802408742274724422642111286296163720849766633781104963657127088347528577977149090606),
      (11890633298725090803677790576268517037131346210596395006167463213033327236871617110527800084744657118897324107158471274653375657665160303089472041089436914027159, 113699485820602671139836068350384487187891494922231819017854365216441964185548053598525886082428159909469627966273431074884032123331026831948730318979806710830),
      (15454745799989704077863690218823645199891372241192743775469888453847121751037367553392089742099430297885777960454703822026845175247437563063145614173105694623829, 0),
      (3331887026561060507393034575512970845738440880777082567940958744999572703905341802570903029936830889979997384649473048502482642712435921227992466200075829963080, 0),
      (13084214510745147067962454159193303840837258193958263077804179150462176833122838869692729438617802794705458796807003244405326542042929170991466267922219827878599, 7170432089347200237852663376415711612787209324964305189895154900041529269616272240787686528961551976884051158405378683395857512279623552660374016840021697433896),
      (4584742892014329953703633795745101684989506492244638487523622395036836397465999224145754475898555850102383945674201668249919046012350257549085657323380946426451, 16450272868316311949190464846735993441146794131768777060459507035492225539435532595012949145373537420530778220359785822895902707678881793362719916286795587226686),
      (6727053570519635482736886579219262254445788318174667841285400280294369685506157148445523155822821973895362340563556415305082305791699934166180886373347064636651, 16570025670133935957573923450165210526942422503471526872945986187909735429778821329917667442785908309146858333907248796179512643937154252271303149495952845068625),
      (9971767673382241131442116112632966184221739313856268384427994096595413588603876882533457887835775401922174991587340595355758040077450434625868845541835818397061, 0),
      (337780310876544382909115755160538279107352298704958502912631921544262553471379814240818502050665038592633145164979282813801903269766898310915040703492326608838, 0),
      (8014921209206570984022400235073305069389407818598695146806083271943085726599499946897840401397144131834948200569083462269025197824634691940586127566624187978000, 6514377879674730379633923839882955663434927861741094651366724953000450795578248402915421321270826087586866242903363790689690494302169758691528684295237308173918),
      (2689719745399505854758987896770131728791655524179886731093213560076132587863191449320991686301103878519701504421220220235106249781274533599248494821844253927572, 4792108032132653175907246353779938331212001055669363561115010231303157281354655619227842071993278039883791337864996693471755887997102425185175339404026259550198),
      (6376565400300322930997582628381001143997440484553572204208200309118872952040865990882400512734916079185680239495149887465830322185764226452920100416326869284445, 0),
      (2627069488630019956986634458101281055462740745071119739608246820801062658953915306404116033848891423724007540528598710181779928629127957037373749183569639944735, 0),
      (17062780764597273046731323570034689512725727146277725145514429652338317335728461848849015371982113477624329435352783640573611656291407553805643960606492857290707, 5131808892548686168641735964700304138750934135406805075001507583078701385485523429264491366120414316852528934565829016357205566357781251216716110916038277458296),
      (7563356420209630597235220582494272650513066646280030672895736822880954467301743427374243874573556257851734734602433064532327786891171496693289127947682665973513, 0),
      (17206688208436351502713915894335637047083866785471795871298373527239281913536325227944433595098112685112289863036944896420326091098803966754580449013909932454629, 15726138871872704310115715078486283863196942238815678506889115053108660591546308870670090198857555158742554262506229908335990647861127688501417595750807151745037),
      (5837489638668567313427502501744892766304909873655079881940475863864949976673095867121639838237821705736964460726631645903390322083693888693079746895903942415573, 0),
      (15727246694390722225911179432732736820923067837313716980210424403488011096917618099492740037446904937370179168544210703722269897489275731229866601173045436527311, 0),
      (19143934956648828614225058797927738519700423875886399254397390219143576280292852179280924330572617316239529642099020248777737436488926939029479151548027914493652, 10714669432954265883651619241867482601307662442436673539681032401234989458922907156025578049537179034417797054597492537771321889893870876741925792759346879999344),
      (17590924468457966498519220989875635176529346763859332672594798787946563843424310968284735132156038070974223139623987554344037577277208031127488849379718589561247, 0),
      (16526977332569196346639249460535682306898895925654268537909823816830164079364807567720692073273221870885554539663680057575772984743683219301532039276469202968972, 6811727377623463380945527728955295342549731955739607443949635629893205423340376699883451499816219065792292681516940925621556666474040497857203838575002846384682),
      (11518864304934938218962392553286271876307575717640106188876696021954760021555488984505525357306105104741864235124393678685424467563820499737807694238227291310483, 0),
      (9002622104578477909312683191021513777994000119922637526477588820765037686676569887499898354255308858669700170630891196512305508840473949861264556580728951893066, 2255630778245014185654693746263474980803501304536002719847889104300879290316095266240540021975031710508651375181798519693756371644050503901301511554735870414356),
      (3295728179100964792229058242715595965267676077224235940046568297339015805873977695670173201346019964713564902419429374929468253726246479233888414948879180161982, 0),
      (5229192571381789958923846781701540463634402219135660220233338355893685988589748852933236763814283005445623753374415509019642853715694327739021016617368904627680, 0),
      (12764506787176326027127819975662861913122058967750385012197303987253604703608912442933471453856857314654734146101797868040193054796623627605001996099838976318447, 0),
      (5247834813911982010676235015111982363634395931393632244351046434946825240285742992532690562098148008643277479995355881233659012762658235420248806054775119727508, 552184577967417502900484112224851309510468705167155658154734381170535872381918910952896658160775269831068679985433288987402221997376639554477625988385314310766),
      (15780545277952029633206820433164776829740920314376781974703097831661235186240063624415700541536822048293480576962124718374664542339504810833057040873483364269253, 10379314672775922993318415337916367206923905909231978975951668014493333085594443239734138250568981090247685581229160755931928692609583780039085618012003049237106),
      (8125078416961141279815839076292965658001511874471889645060412456731965463292192255656627339002399941185805327889454161741569654434160673837807732984129688096059, 19277047847366281006522954897225119881096059800654929382028842238862088132156008355599144850463810578768879032884684543188167168010422483844675154216953861554394),
      (17526671478076808465412032225509796130766181506996781995746490863835258614245357020936636353637335109066238065797944414793000259516879006351461515379095611773332, 9226217076423761402922155830113656665754265043341928990105445517063751934839422082737067221220328586167921779695433085951427465297178324436740414620923680334778),
      (1063339324902312320575603294447650011628997401478733667604148801734824821174497519534145233092469813065863354795441748515990896047347705585612179602297089150088, 0),
      (11957932184557802179158544130825928960268743100440786906366058291247230596041433244258074027867791565468878602702704461800163930138616067280995831203963104251715, 12818180043322374408644133222021912112830343067784960577805634106163929600230756217003419943625695820352698172338207481094547808738583651877868854778157077038708),
      (11616801666351638259690187620757800339607985724761838197134799847614370211485216971020419714227495476389104633726150230724385923719804243336803710800150970202277, 0),
      (16290429724950589570221620439536095966881570435551345277048991998264211383369445375875023079961402693087215313429915698134911556059601493404700312607009678068240, 0),
      (6588404801254024154442230517566229606438492058605392577363559661446049734998617262784445949022876242684327668243929048526901693931284253405825540664097923022062, 0),
      (7034215605231122960232276033486620413874458124432151515000388730032284338180153048597773501844975245778417279406388746356303212409402357942009182744492515432499, 0),
      (27759285609504182636925395237961307629063355718725687076110483760055982841453677795623519018027390370427679114831692006998350046594606479735917509717442304310, 0),
      (10978250404956843774103442824111544564179761634207971995974224891806856651578211537950143054103217853459493839508579751429637163676289274045553933164893088030516, 130165528325088590784208795887293009415890503759133741898109564294916260407317769904837015046692413642526394685063634565034378839556645388421493558473162520852),
      (17459234134239199119446262962447176406699289510402238339710235924446233685227670208490487284465475058546320739037628429944335150080840977495900045511661870815187, 5330966878549655315376737706447326560133035082145686180540992455686703934919063810590921586329548118584058751751216146977524377452305758886047512244534206834523),
      (2061926240809460649250301234853875847918345799493096506449332682125374757896507829322069530871996376701232454527227442049201115104345536609288366064434010198922, 0),
      (17070966828890270004453265907799212888518453302064286441208990469600675457771159961181787055167358299979347187643431324289332661330019290019535681450198919553553, 0),
      (16973269194711599477967677335448868956840109311326411380441189890773468931373548616717226620741942706816612160102357136414601992255761213714516392066136155507905, 3413255371253561474263518285170938536215237901889642575743593572029067538925177998918691860522778410026289277294916448571574217030563029863255856266744286771254),
      (9502772133968396736521008755549327472341915513619538590330625254023413121612096702686812692806403873687786883051808712850238431485668586730149636294198318691783, 4626098380940289896451084273376066912664194639501050269357942653199352334600304081794542271334943655200136586737128814423056870588117539658113382763578956449647),
      (13612689535890303963722057956229993196152418403953975960965606436770383646431465248365293947990252327832330421030399786596042271873140316210894785727132340026395, 1027946087672678867966982678078174451275523896429013429523117625987960563291770941053001593146834397966753783329576602595753662314953332514811925765534357820660),
      (5312642656169121132969499669356752566073079793497066916269034671692734652934827567010313793508842385767831214945756390700207702011734435734775305850009591320891, 4678498592873109080316904886720920241816388082069587164661590909043427896677098969001156693710136428222561184404715540191354836111125831481308558302120414532799),
      (4311227072545244276932825993933510094433334584820175828364168304604933966760394530525001985715199415472554548454031716679649777861825151171270321398201930928621, 14396545936479894158035988716046259314238098965194936892589569832201320643667556904356025926560129978012965495469264003299424131092728130650676814278585455301925),
      (13421905577566687493695925631778902963868406460480487159835109324196746330743298397990368314653450272021652162102501269523939590313127994513308487639098313622242, 0),
      (15353291077545180556156167847110882193486171302010840245222938042844125254782654561434527042755606249986559620196411742126354737170909623691853358321428086660862, 0),
      (3737276656289849614927407666995043990645613067767130373202358580408197493864412469723772563240490164311263868921845421830048749222795517829071170272813718984962, 0),
      (6826857547754808456109567012091952248960735812976361368760818321316052890303256905725748731344776541172783553459159145349547900148389912676842316876276940981442, 16409849883458337543588844148633968319562668275297908624292899707232119951978891059081140465254214961724304463977132916292654661220635270256661501547817929850896),
      (3746843283868173918548120174430075605439984550571631923346922559772027010981916839165782618904108772618642088842449215956571467772095908451413063695542846258412, 10762296096818197781017318062001417164004919376419087317175512376444756391207519589812226640017682438766283014576118186032317887983811486341336847437786558009860),
      (18310829784901869361405157184562808162414045184858212520979531204989546367416621886812053038159689159304903934467571772328447600698546386188485695675347902351933, 1701949404832140486413197428282289460015744638924594510236146903252679514070546657524975777983322512813450002615052963655963793317938545970335364849547160026227),
      (1576346161795142968369258098410919281952212410121782336849963371814409444815052645292305694326902195001779861313419892731977561603674988635023533527217750662419, 0),
      (16167307538027871800375139261435017514987288755877274287567722434386369709324866537157128278730911835194062245858204962074861560535620050850537095994604262242379, 14115867268095181156132148207534541651989128289864514907265795968975342213105138221011720272560015560620454457124582871218386519448900752952768339161846446151862),
      (15411295595947999268237558571458847816576346080453042075916319739914472086678200337510876616749053920980732008262193912030199329203955102452203905819336274958995, 0),
      (18540751337169771549788600452089593416395258471564488559948565749684256499745654131231939944540984785776555960913118486429458092036259970459950169043035376900187, 16192374218409734761282793374690005756927222826615236206299250882325812061411368937461232717519020188841768568572967555257426710083802115778200728669558679862708),
      (4098380194141534059574184836106592301729503582619667219586575802569581962592223492968439832991002539477138091222387313009138458101000506866709345585231617752603, 0),
      (11867615817992610163624968452207975937264513137455230635447598326279245048893157821634812603965456733553110568604186051015300514451022921995959259589158004112889, 0),
      (12297679990934972101683269662977878607431962111190418448728930608898720217177119031011693383259216212053742725308858785100539450084973127893151065898236868360234, 17495297849655315765459607743039845433044985266026771491658069798844232696745045227496149555555845135037628944204776733940873259203866713820226623336953563722404),
      (8985186685457586416789962687633685928415399623991917032006213561095648633104596335517991918940843246180080350706578641799400655350915326631697691599848826865861, 3145873345010455983281494946546221473023925624960404914660730798360968380701737112253295532280444308425991769255883704345909747461619731849311325957975688634534),
      (5755552732486441817086238808149502280508558679931961325436634320310133750123460363580642461977758174659709951160596390647840758952173745482088361863009625266229, 0),
      (12415115483128472987730231645517459596083431023954537608586291156525710494322475459785500642721612225720320858707771677871266624288711237560029332885492754133517, 0),
      (14538997928312858920557011539602292184546610996586670502329272842999281621585906008648474242070015840182837792486605369702528487266552723017529268701800772034357, 0),
      (18306894843843081351168091021523385541701155364440996664422288796144362316617109462904634659732490820319552973745072468652518471473962863486688976737595279846244, 4475522433272178333120446508803757854351918998115308610237625521766506093354700252252533016019828701533010441463551473226537944497042250190102567215148966449828),
      (13666508770019480662314713165861169908983515555377753967885591505747624614516420406175063896721707156698925089477473227479083101061257595080249976168028485422050, 1616355653139103867535089414202383171881172860956746740902685734845518162641987141728168211566024262201569699186185412920169315781845985920443711324170919378276),
      (19073260074280054887952836210441964696410057689393787681923571641379015780849697157696953228352774758575142021076192843632261658980759668471071866408950373463453, 0),
      (5467894267026011488839065169423802278520873875373804317350347939656774695922903944977096513005964213431634059372192833421559626563383014626805549456627228703114, 16511960801803783681646601704625048121438003990790432332568222946077408804400455501246610081589269627265092622415065262342120703172003126588939234647694237886407),
      (6127222751837669164331936256033853820525270665827741983804454157642199105600567566079557828075190103819573202900215850734762929180179678140655502401986236534469, 0),
      (8559116332819207139862700201885303308091721474281322279473380320582820588089335077116689500366764003516484211430719364005343970898376798034478228874994099616478, 9012812109146230271212543766110828354794352280662115018267700966468836702511338029634917435964431322843000226800848967420768551597833189230198219012546318040029),
      (1483977126595462145681041239717158411850886909478459442370619467598309158229635798062066830716053307470604791562054832574011001053014369788319729246829807042720, 0),
      (5239681644917935069627586617624683993287378728478877698716016008810509259382794825629236946887392436224783974355954377674255249472116798282254402779651808039083, 1090778717470298923583065872499232075021498579720024770698435678036993472127672672990070444635153642307796248961245453029126066488085859023363324228439818734914),
      (9441228204740580954334120304421756654696406587098571403087528816622251740318007772733197437043517826307792010617860648855506041056076174308584470601182873652909, 0),
      (746768239037387519220895644287238978916225659209551099801675243001813103782751641484935006580011656646169698225621158416919577627665878221256275771070215884134, 16457560019256165866193087835769730981604315620458205004601463180481626209416234004004307630022136781302749447654154814442599104986984198995233164355486056127230),
      (15270797816269592004288766689266746091382928766022941588298502705669914921570987855754915848509528988368838294765330671766280112198023234054891417919786030474140, 14908160970825640054690632274820807023648140971150097567639025371396844115440020921150534088950070878412575152796297960540778209925197481842505964960982095031867),
      (11745750323922930018899135917107397144563115743650298919116396232282694517380805635163636708526685479641218824934024475757460511004180277239608600272565761122824, 0),
      (19063730609161688806908509044248292448479548789772144075772563021387812592124620704562877386342445997179286823499676211096885365950989757500115157462638578586770, 0),
      (4562505443592318478051655847477119144470846768094495211789561491378875926000346874412709711440562538120124024344602844206675036947996903388569852569895401898372, 0),
      (5813253185953966073675717582639977939023559997103920231316934789144784247523741818944482490390300857558502958850630129894003985728077806568865866890362735162798, 0),
      (8409504764464802468444597630354198982081303933101822681412840426393474082049001406327076437517267950558918249225691177978585183077566431296571740155744997997744, 10282481574381114100561836134884201901207849854036403219314429610388334606425109227935765009494883022769255345921525565406301592794433632100275930266675359931861),
      (7925771450553063814520026631316763176727451494997812730004710083568533011658889051269941613897197864623338985463641095406185772457714098920685525944790482752240, 0),
      (14215192603819493928882752451879287667846067227726026676571251778212290182561199218750759248822071296827093909418127846057775301349358256530326030727820229238661, 0),
      (3283384195048311143037197846198907637861725032932666944166841099163226390072744172764949533516897875828003174779059938835444870052473138718108077955576967360432, 0),
      (4005042380247344370381214525027947873405686707995333099277875358919158718710332894064980245167493310884140370715335499494169684267266313667975665326770574670742, 0),
      (17659439510512739716560656206796493139046941393128589315184149370066581887599008238438867106744103886666736042591787436873158603295562715447261011053969065172495, 0),
      (18796869709226784247264934486815698230831757029782365995305874754103423304988169397144630925360012551379137486195231276019694497002697659958350997623589222335374, 254672231769038947134691072922784362786742448738211389623588745120042385424195563041041012371323188987029359211114388480033015550175226173502052309372184002420),
      (17244249720634668250074391894966825787225564297357813379545369083666083481613271419939810983271175349651309356675816148764514216720229439078178193953015175000503, 0),
      (11584072877534323396816726468908803343384272572267902014302301825654416303449762801713490604321175943397947359639299461626275051973510095893506244212211206470610, 0),
      (3285423012068503753564106897865926252731543017979092084927370454414360370155588360567036921672535909196426022944096068926889520314997341336544038345422697087512, 0),
      (9159478922176448855250239418222765215053973407824689623000405174386984345577788695367745682597692129422720857528218651119619240174087056640786277163615427028084, 0),
      (15797173194990337099217960061972890841353090193423925880560097343378487811846987379845809681872388757022436679356377705332151844889880994205892518760938679174033, 7599153452710918296008413921018797046899847962333057701603382075506268474753131567978438566220991545739943875574768010937639336624534163206756258299141871593998),
      (8084588701620728301469830478608927637713531836985292098803313155779746144835063652735285915474427355528792856587019639235485745784408304121646764881150646008152, 0),
      (718998756014633197309639564385110853089499685765535473570858607485241211585366537329392240159951920271665068990009439558243795509579406039275405224871622090158, 1791829921736460932222641528352634602177932895916784328215403272213448873515143990711766113116729330887575266826551985328044562285171247232456089039247951902802),
      (15646167184413563178936486335961563812286815851737151504546825790580964554270898694037704416891911209806687977036843892529532879228851612439036131083179481543513, 0),
      (9709953052380507606997336918416500429773148116683095645045617566623033847100394267565613021228138581092697097747370836562390109365872941878995202242962882355740, 7950316345257051268175208977392515338611061513693323736922626956524336302429939447076522651277903959841693484799845547974660939732731488354272349783917527708020),
      (13022205501197974829485247683158229768229407724793518159326728380979274838211429270407225430556116410927145599779749082805897589024335604062445079330192046089587, 0),
      (1664910757929959319943008531268876352833231694881022697209254251607070619558363201902743614615076946310101338973093290293893163105837248362511003479769510195536, 0),
      (7916288142180830381043982767787979728401151945494481512769577227900183910996206248288054007360809188677503321702281688810210221006263406463649925087723774765223, 0),
      (18439541217632582482189826362289843627988509388881435200710383553513547647811507340823557864890553796457794953142010973938184796960347391703080881191585878707380, 15748761002886945029626125774133211196361967288242513266299241944972911662442538899797079634568969592585503134432877333285004410192196665823558502017953393850168),
      (14920462947982228698211536625663145455006877977381277811116565175953260847484518280280676737916357039815478252791898488063414261837544025699579832289760406496718, 1290189376947989287905540704222449737969392330648176767311754176125145103507565288085004923651858934932396443394409180098678233625954036949086719952239544073340),
      (18239614120125012303075267987730898825319816721408572467079096716143424279564562569963692479378904860688354713717132707507066303422037387800997289797119447828480, 0),
      (14486914507142644661967171804429558699865773196165987047948691046347454691639166824488947545335220653907875424795792358499766949835098946761349356921803276035482, 5042223699535377762976995744736994809765742044061794091178066601054348878853878441930829664945221743184255264883889162147843982295103359774942679420541460162742),
      (280754408183752861094371792601806112226731571822626210400205740351391090082740348762719790416082577221341839718272363170310299653970358027985777342975749468774, 10170401689887120179455093066108375213263032156564613678746910925526839668357768308915264346974417359201711370636296223450329290558473400346335157330222264069865),
      (6218306471365351767495102977703299421719962596351952213163390484674761689747727506383387857353638589543760106742104553618555930052043487085942637483838629794783, 0),
      (10840632363693282908479417139570692034641367105393680608104732989890542111073380474422803617650244449051700308010418048728317638267137024497243006898704737100566, 0),
      (9102810861337485237333367775528023006559048089911695413202499612951941752783155295687840153300008392137487117386457284844544972401513640576019904243487277112346, 4667527477418790620919290959470547868183985506111166823317833269884767764181585230443966791713280346364265519791201126712667143131348365301331774097626537048485),
      (14436286384869404636873757594855098113680019246842640666685219259991681382026075380650271935064450169525728298680858515494657248229529658804687880752604086307666, 336405354799664126762559944184624091090217423398940492057396501271726158647847133552783785827391450970702017110494408803501343967591689247669445517211727768205),
      (3971706999555967995340724267479436520675941561813474764364593421928869452864599513183590566680443556017638142066867797874852689847987879593504613696587869705159, 0),
      (5286148710874332910114815931610153719723416888324785833792718296970623260087576571875160638315091683571618149529770453421354064696521720034902562061663168876170, 0),
      (2963715318636142115087110807042779091501956392377040668598049215870250012294778006603474431499397722515075650668179324332989666407344430711848194080876017489929, 5286006477730165449712121901116060531674133499137454816171179088486521337821506651361505647045634473886285186125441211095156939274727510769656517880646235644814),
      (17824318764526621020240360462499819232738685774391349298325314055081214390578877328307733250780956164297544271059398590835785325826730501186435416416454184513049, 0),
      (2115131923225477303753290575712576738487193908235085029222821043607809421007022117799847267575998498363684338334560615942974144482143836516389789581756657817160, 9308576796644407010946475896731466775375096372938654656865446862527536124529114241907172545147546904594305567529303596672807072738859903107478783494572198903553),
      (7015093977020396819070483075242137477634054480773979960227144626491725639960209776317550601201318254605849671306118470036006250126993291537475781429033969072091, 11401267831618857902042965064365874991959586079786254677023144186679179844402719828597465632191566886117018582561036763564726776479807821136093173457670201827368),
      (7452405127279855555359178028592544505642141143308158865327191281175344891927395173096294701779376351327746911185478529470507061064141975700204779234607340027685, 0),
      (9415663581244128421718944242872942430745764099594318832401524821412904811920918615376649670655401784844191863415303937045288845909504902021481885101127963573420, 5037898360557292462522115649983485534473920378860002800440941235477884968421112763575583774114771012113327692880213813573997752303573366109966834644077917528466),
      (16972365310670985434193278928501762269479113828648388959134068022218674815665703297129215051729772587457682027308293240142648345402689619887611652538534060882537, 3824051807882630859135532799625586871841836357656235167196595330071881302504468809135357224373797291461630454059946277962765776462899274314880336601816069841530),
      (13249986050517188344496853060307752611714257106444300926152485465246533581797557471864385625573586179963535314331100033190541416828096138949989732173359283016341, 0),
      (12294586406560654687012606075055157940325057786716770942827455224830527761914710792968495113368201247456530982195134991408516474346827442323708559276939679293227, 0),
      (13632362480083503983886827986442837644463695983472618167507541737997927201827121268917269717761853161891346372313359339752901215355619170286462748711796094132034, 15679639693902320401940813472129872808968236332123799267499839135315106982216598785554384145767564582049698091867699034056956454404622226306425065640378961744216),
      (16272456111597515895227819390511397122802574296589938167166149488254796077135539059022747935476578940616353856313517114041964605174548933409761252580203594193033, 16102110895679818852534192544750752914904202064960534440671371598552293283217499828403501111671421113843236179895330818614910904141337911265121349829007152684947),
      (9603037136321296235845726986551202202497331954232718080972124314432451449858618100139428934423814279755080604655018305121943018781189289292633588246042925627862, 0),
      (3529651106509730370867644155725690381678275040750881987349648317169978753142462566517239309530065628783595793880472309628567463084304508329946266833707596890093, 0),
      (19271865748594268248011140542238939529249791165266765478797508633686325951948647481187161804490575776467376392091226282725320190294097041770493063274818809504842, 9631724310680769182294075988437857988384007901509673332246039877560429418889099374298101219399787748121128676821812342618494561349912958022164933368529779917157),
      (5528980102220885034579758888539145292845719221197619865448550206557144038967714612004350333238071414537304259798253581289476656313345088715835322394967890738104, 0),
      (15136240638900131740110057678702371561291799196791919236873724879702119505412642748889361694061857941525181391774056872536272553203156787539038060707550389618141, 0),
      (12835644040453554622482999531749637839873494522771879596010506195504953836893382123779341814330091519072421605648873921568027049617873024336987407398081877576231, 17926831209645506577367319727398854985045058987965740336985286423701807549639190771261471191071804440296803375903223398892540689606016396278187159205593617088323),
      (139041436989816521580125531284039590400813686970464867783262111946970586613006011460992846772341724246870334415244625489110703981093013178253165017496395085630, 0),
      (10346691491355788513493940992731520728547079276709543024183367687533199451537378022453890177211341524328003251726342792039659367240414890241324956742327802875690, 14220262252539204362767908820082366483822681838928125761563439638171654307793809023274756951493312172923029619966060937190771565788193930697360945984170830913628),
      (13301323637258408185549293753985475071926094570377016462076352103385267017759014644351558455967272310121133726973765104523959548399038669904618920585915680352112, 6806198579931487055434280228001302859904315822910326323712112007049864069016257856248499785091689599137003103772282609343588664156861101713507464490386557256316),
      (6215583914529673390773991269823918697083427803215393762250461773306123253966485380474136060406020075098772971583468217624281592410584258392787769070244963247845, 0),
      (15085972207008425369615781898361075867966717911420404726804133489638196385685397849362263012402531424077895054263229930629312083710906682914796592636987201780963, 317069419069734005105335632843211481584999014813083218993442932399102249665222214269255554290635937523464125098355167060706814975252292811084385151328800368080),
      (14011346478816895759640878315978884887967076011285844636311002819087390173292364042630606875166155867068594713287558404526673463779840952430296606017183443960765, 0),
      (14895013452060290708102300196408044291326539602175191637228829256886589272590685396567137142199979755352999398733066039958914811293751312975414157562668384051155, 9193810106932752195145164911211037894566634896833026249914697950842337968045489332391227405523693099282728056958050199143881006184959868690299802827741192723790),
      (18771161549757255452839548267903452778665425604836006397518569640686175261175514802475093052952671266107758959275673499873631124824108934025413151718665496359511, 0),
      (2347201490488599790341475417714102727575518823944096280296144531576383025868843288217437884734612795461264093446756476800277417318826556032262787054501591327114, 0),
      (5237696475761045744317180965641187829571480495263196622411004769738091140876133717038269988985885989462531964545626759260219864436014305626179368756723778545390, 0),
      (16125838571440076260794735257097480925884415570299656638207364230215075480471064268768850841268447446378196930905156601599751888583893702840484747808279146872685, 0),
      (10278992135206188509451606183024169091012034771267393651445292949146121074156783171407590347421756638714384664705409255194135061471601047740325794640294059525498, 0),
      (3162228632576324908562565359853312196777704313325289098738244424641234917158676041194847906409315662187168620562938292414865151974511068842682727627783238409501, 0),
      (7852034961729763273108325662361134383849905895314365126704976138287448211705309856358120585677955046799067149402534782298538371054600373551654287360489310454668, 2675959650361991663559835575786654321959621128324790470606382166775948995796514976862572579217173651987611910054900075114016719927796575127987615242745769384297),
      (13802940596408985953984797365220833276475287596138525028144130109086547100671008764434464698120777986127295643011918502201600609395800159374844236227463999926654, 16605839189191628885449945082006583506189722886348845000173926253527120550612863755167600177554928943989559610749200983619885692227158231911554623468525169841768),
      (9708585418113630632053334569837207956493908199251230522960411511990781696222621126221511574575648293087000916961380145573497753082000972806731917729030710578255, 0),
      (12474962085727708094304012773247298179570279637752007359734674617993657735164537888388383205621089734816874019691627059716607343936039423145472575302319742654691, 16337006636532448027020809202233047320696364772974680799920523106354710410899406861451858334589101365301126575682902198211774610460663430330918329586604712999364),
      (11126551321506595360767803458486863400730500618869358947919411346981509353178344557746579397819038811420760480414339823313474442625790771456577328758578407749859, 9372428665889551712328860399395229249526720746519232797369992480924646701365674669118519776964215505831386947640964979235854097178824675715879783839353498596973),
      (7285508016408140623435735632795412465487227065243620424238331417889640321811516320836813699513704593267490998819529995071503213698686674688993838564300076671405, 10949329765559772532283672459859899577242931534543661247751874036360117015693909547168608697413927697368491092903038574771056961677032510427354248093819697624748),
      (17466989903783539747298169328800269014255196485934781308960984183963123534527116716020624465065789240331026801747620594660428653952079968090800074734759049250974, 0),
      (1025143322593546995844369108223529107957667083690457604136699577286199114428956811963854093582754348121690055382820807924404054323069594290942412940286526920488, 9227840175519280723929702080568297557052916960834343288194728368673563965285603001099579818929314414318061023984702646384977925452283162624552263169896945427173),
      (10588439679960051240957272969706124121291138191349693198012886932378467435055039412040358944051435910808093548209606256056152978169601516371413095957967516329573, 0),
      (10161949270966397937379840007245729758489364565451266322828234340256618660657897024902715529306773694751912334327067021590865196788382532178156523956719703484972, 0),
      (10943174039862675709745664059828682817083531578912619947303183692793610643671755429825910062503194008262832285946094827011433462803627209039035103041866265642408, 0),
      (16606891497664582072937557920164236918468112058044547274100681914955671179924344060616827885080433938957096340047830495523370896461165831960332475710961988081286, 0),
      (3486691116039929303905128307224698931213540804876848218211925765437517013223013644234735498005572995961246574846303676768870636225930935015885056050748101392046, 5518854157649760483385059998537965820055285806385536740203889651637259750938626807813811048245226819583034005686255398083760853923306769049323812075573331555024),
      (12293057158411993759448856763387335796754596315242298865273729968743277107464480368126380053909175065466125105289385685437964175225830040082816809193279654827940, 16188432337645042166889730049846202027101554245782382132145428673420435716456880277686778612910124808105338786388511596541288984197277676853221357647665498534741),
      (14502221651914533444232631101577367497717206099107271546370825308598318918783476104195973391919686778902369056403777336786075301810430866501885297986083869575417, 1054329757272199216594361292880458615479009826755199434331179407000845587004425560000626316269667736503331358994545207192656202957900848772531173787350733074495),
      (10955752902694067816220291586186034813455683382136206118685611780661140426381273363283512614580492398984856428642312820510345141112128692899666998053649557710704, 15033958727744275248272763583600072026389500324881107720315592888163885417030220971373803039685518482898420999457823175475027766396145609305640989712878948749511),
      (17539408232416583558337383911724077135295008233468445447375106402328807505669528790961460199963575512475592086626120145705794095701144548015822097998117058682685, 4850931901329595460674986308410365319958752722441671796733110591025979792128143884543109362598066438947967149505131596574402422977318344549684840305791435952880),
      (11414379722303391360205004574896854515131576104131804410174667944702766066963005695444501176306231551674482225666705770902694212487283827686832498939629010545470, 0),
      (11818538746463040812004733060504947844278072050151898452577912637485506188939419463676579934083124798769317500519638726651256098779746360112231861538751195674969, 0),
      (14166999794304131927202110394602123214116571060235522830195176516800804436761209464294709079227487886744579161580729712490855899611065447624979991295414880489021, 0),
      (1558298371204143011679897426273344158357019720927853430282508304778515861817909239003152343105471756524318806120690784553413931935906967077170698563769371523330, 0),
      (19147604410704610434292185474184024533503779285103043697190509199499204667798206649946074601485551375327831713407605628164152442627390914636726392779805428974158, 223915709787598126681190065227165194651188696830081186446084236947978693248148392718652529533836968283818808868915608404873492702633446396541452971640627611631),
      (18788134467004876354850348613457875518178053889889690656184529112480771714486750504673441704178391710887378340377806305100509559177494620192806003301021453439498, 0),
      (10311075492619229872197741567227075602812580492428533314512814043293997271488169335935872813885839121985169566990367731637839611728416744906984457521473415818123, 0),
      (12339087789920183853959934907689995978735817607283757170293755556742677841100328363025065911733639704925789072314396909563158234575852125584730636126465740556184, 0),
      (9005681723579465557074212816021641062269390456881187868325524592976241478845617069714241810696757895870722926051823557066286627413098884780467964398063941792351, 0),
      (17753308480412449212254442664241520090070536235057800215197883419999722278358678343553786951186651669535386563686840312144828947310846585033284054619057965864993, 0),
      (11747668094462085809794440291894985680667382349792193609516761815636232376386239740284841268557306221335856283806813433205128961058735668472283098796526606234067, 8965493328365309437403526266345788722651715536006766016300306868480012194813395942356249497478005886651659498329283950676220796383080493995300007632255171965094),
      (13930802127161540489290597840024254665111573887594139481886405931213795576626244144709111973948926213749705125159021140247978327542007608981021368911705915536798, 19311945359908335192311872313414082182709897401322100372163932455984893760154761665708943732447761057914971402811315066527868907140938656664359364964136235406681),
      (3497126495843493484576400679261727254752232134202697656250454143532066651430216832677975110076193811330987529436717830975783081672304810811108713687769615895296, 0),
      (429143106974124539469333741496466137401548973832140232328446198861352490881535395898209323084884988504971887010469609799776299830883254895916983320459300148036, 0),
      (5542701085474631588662008036396702413735315072412857337260343564370548755092803687651228779942885242180458184176243655802866025757251496575805109287046909021383, 4676518324136677998945959650727467164340435647130901574348125021110528590838095903576375164928840357816311588124861852732745711062375929167678708313004506169668),
      (4590681341068994992295500750834394130574102393841165250873847849947254784364409911866092848976349575372188903589911339865090312200446358189011072272767886006522, 1933577987326156008633275454723775297688560968006586896208038347143418447249440199866679561818729992232316500646650643591407765608088333269720554390026391952086),
      (4834067455308941003513668011581781031203086897102518893723666573302880177409448849941636623046194715482804676492228129261687658646070984620113303439470896565969, 6508071034895221697741064212118764647728351743360055318294234353121881695283312760777674352223147367441316813857146542286039251993814761029768750048062568828947),
      (2237913136760434059789759077364180276635268841885060577200552536786124504069098263318800861749525229551247426723831757110045700652481755284799933142850064942443, 18751557725380820863732907010873779903468286780644483787280148460789277862544615226771670139492924862877399518836228295289213215738520701876568860414001983406600),
      (7666852543467595683569409491761020239823076357373382653107139324385369829686525822999321604689368225830653872666503157981253344721119015098918452432441028055141, 19044866552634202956947459937938675739082740828000310508136572911699721870502192201153175937605694117891509278635504837111602093573945909235057382985242928758562),
      (8362158752134790149263937111780020246958097233397827815051960034853140388116764821881567601377217979016738980207063755377687180990786094991917201742581175584473, 0),
      (18173203260756288692589523367087799671942136857534019047423191389167814085673116890156683916294180117670999314793504611424983256690887591870563469071263004408091, 0),
      (8072590927674313153861884866163316912934431375136280375853204774011701052836280984972030176885931433312741351263121161695010511010637857926445207247802731513190, 3991932513290189943026033596024853188481736582944569213365314859051130458940245568461714649342571950403454715946524274908793897771161193175365474787915565876511),
      (3754562704345926309135897596147380018484832410825065710212263693415182173008631572575813781886557545788695372605782265809229175044646809031360608299411221751315, 0),
      (18606089746849864358717835144065660819641792594571249954450432160495165987490948092783015750286986356462551713052550029069581738767260673583529514908221265964316, 10633639735227510943447635498206143375267503619523899058871124295189637864155792186988483362741229273912202063410751994282836093576620134528928296736710260057655),
      (7637553390106110492450413732419047840783805833218114364666973941049673781016144324487168801749163517378064657490577311970027874607377554291482648240262850548181, 3270304595053012202545822600342418748371817749772161462591916142299354866973253669437108088889414166928702514261450838822058966241114626942645886818823416131722),
      (5355857974821415704449104361015301858343096508392821322061901250842668978749682408390113941162834776546272378082215717373904894196120574507903444429196698815477, 18683043500615250460417718810247905356422151677587374824774471377345856920163550249363012571571413220344473755818137997730619863536007408671997952646099411904933),
      (7752347332498029465460097249159219702672532855000196386762220857080808521742011630370092005202012154971352523609023562943225495738170740570652357892134725127998, 0),
      (14159396180784705321813915391581130145251879739714551225178001026558913237174214846187291313736469734973245611072727037514816676049828987219014908879290563697345, 0),
      (11471623345941959643639404034858595958903076499929464157139999321486474172713353739864474873285655153125862810480742519950946571434462296915533608462002118138269, 18749680610655764152065776221307604964037056936519459034395373461141874734740961488501802393005605676013872051012612595472440990098885775143354336166911585710331),
      (18450022638425554696555602393592306699773339328619253000912374268951005515864324636909756018775844309889863160824194836186053990576164588848712175423712382213576, 0),
      (10309170836052259931059471297223226065315187037413723873007791666185527203080884047397598138163099229799782362248646194415304079481786066414471016596013135642470, 0),
      (14977781409242298480292745269965781632702443437271422167507108893716078203340636647309528228375593066736424248602791704345781638792244508171167390961010652871323, 6214599369663828169103190177217344398173317937804784331265866188090772072226850125013071075989086897671822025886269089344048512064960810047586691187274641581443),
      (4551762105085932110850344292618246181835451302939618020506475936284757366788583082358476197344541267481525097972788743665769693830791807298680448056637489979659, 0),
      (7787431606637018621318892790481503346066014941560786313954422183888999665103639900959261443021882474897741409016482279604873567772703127951704664958150260130491, 0),
      (7535984147011049575324625266504065096668613218202780592343744982539941797285957755062510711621421383160563859318996784158679746603651657817954723410231417359839, 0),
      (9593260125781939523050958986934402432480989082243944033715295477396768826923971074887986927846641333238296345141670341787130017630608358405764920448626815927855, 0),
      (11220915790089636003876193218342521465575644637284874800149974208148383082693713977211447213191885704110442960138971894379352543851082091832965028578955447812479, 6650860442182150435641954681715267654635985518420041826016155947335508947237318290631125039288926680904054952347650533533691139309482835840384422706245686579785),
      (7522264530179827847907555951363466910740203612799602160126198710577428696683162790332804485688636471798395923517324194381117680022171892511723158184509455826468, 0),
      (11684364290953176872073155002911453203456583512691219171147702864929944609953754895394987340431793670040085159707039206807926753828716446435512413670559231481464, 470099077043873399729413684219121369517802789693508369789076955372922869522392021994702644660369315135489759707559993902780945226503542784854940811788959598273),
      (16872781565995677782651835963501656313607350599470862521467413775820851993128761116932997395644213993633490940402429570910641628300618216864018997142786974101322, 0),
      (4474983197510708782391999176957897216960407407556652493080669237133652820285470757634156682756211496910819048154788769461366444551198201236676499218713890612515, 0),
      (6664356648377470505243143465122651557579590431766409761560643917206527006140768513014612860370728389167865689977899219084334964356540599802071136304391982785283, 6309204742753573473345797719532391048463212871468041494475214896225384439135336636401410688558089218078110720860221470010363110073282890167211716722908164042446),
      (5960286350030610630363668251777277862060416517431249153297641005021049304054312589164833655223027710546730166895253170963692134201294656823898210126441246078769, 0),
      (7451056662552125862271124143915218656245176629599180725695498291158474394527354298269613050634750812300618504611446795258247979417960107579709453552158202565233, 9717094668356208348852230042137317656952234901810034834217489889756938206886741933737126358308449729250077583830098831386037069172589490593240557383763385587281),
      (2919725559327418369912636144579758147067350624196284957406971671203681120830491308190614001927183164862358761616567071633258731090175958061683930675856187817827, 4742646470191508685128201190150917408694183136090239349710407873162898032695388947588443326467110704991904190898306218532930366012668560459578488775303405059860),
      (1491705987811217947073005660459252082879551642134608223316003730728356976170731452071975203621090897779823629498610662431136830485507955426234963037092686151401, 0),
      (6345777878223824462702890890952442070164508034214570726580754187222879712834449760788630195582414683814698064541240218345569962924533067967485588043800411378790, 0),
      (19137088032014228714883707157714965520906388459094121661908971062425820739566333190342482736898965341710666740647329741548777058625282454929167365320734130130804, 0),
      (3404997809348479834265698610290341120728401323454815129672446939660742788369459046371265470163398136108088954920162779017874119043096831161020994687904529825820, 0),
      (16182464157850811555182214294856039831839724468475037621744622162204241132048615607587132490279068741028889456848387997735943796341635833063467457378818974223505, 0),
      (20587439859385635203331605029735646848046010707137921795072017305975998983500486593272032596544722507553855046594939005236423259764052151190030267034858256118, 18668518484136547220000109630954077334209694802830010205968945460844291723726054999226119280595956986418171470280777896590338254812373362643367872844496216450599),
      (16343873624351188569441742987186366571345407160807491180215269293748586090233276441010775365408932894242211770420215712173171723601371724396230218464334081039539, 17027298958158706210322572115273417461877887359138376798865600505542236187856386398152454008054002359640212907266242656834747524174136568362381837573056413890062),
      (6359149262086952601157882123139000676585016643262344428173422512329858074019350854775346183367412241879578093787412926369977611330509922194510671932391591649976, 6122755986892387037240653915263645296057463662158904889726084610309422303475186248048245338551946867143135037309108759435467489822456713211934068366661508648211),
      (16324556569304915766175665809742620928774987620852342556743464553720601900105656047802782632851743764681215627475631541291209516243463966676472811968362601272266, 0),
      (4007924780075776440011383927497054040731680662796462207397391050660022937517894347014113275106200784416507058368493945710245098330998957064225083404393048384110, 0),
      (15355107363460747570548506373906817362361939264791536144424326299861518903308961036364116057273550248076486950337199725405367027914974317688325311005197256187825, 18468126759940202875866277350292618882863653805421398549300370589744281591236958831089430620711359782279543545775915715240871574178255782810768260818571126387147),
      (11111088445552841601568571294787886494953850225012340137445106784705092785418779314137048726042689760706735439651753405121255260289091389269736026129691165395718, 5730505075193316425765515521604004759706778803666748586431333654257280262508262992146813204414080703965217296526353823403127611120871306849119692463684272484003),
      (3629935415955691926582468078434116710407079889385870779991115109058749804692893895168141417973760628111084057424153297391377311116746132023906460608923659882438, 83418215766161749772201171531731952868637310645434056565389513237220282425327868362263200911837147934257745430629995858292269387577825044282537125273523374028),
      (5021689772770723160611216342352333037901891155223179299370993934941659956413643653951557758052098119908877669495262742900595664263718470800276693162233874757071, 323290665931783843741310331771180434401223015814864609445936584844613605797206740015582257867867991016422234029667961330229418965651964536775033219639306041334),
      (1571008052453731001002418910159392194297702674695121879937367858984342722512475151275732099182318950661401690258470770571800726748277261433075204235265514111199, 0),
      (3369774481644862883842097269685998852792486187193353314212960828678941442747315538116947139628680596783322400613754634252414437901635925843218409192265507323336, 0),
      (6103363481626782881359901271759645785259703571218019703915323918866761079972440383856907400976190012136053264274787629077571441353613446278730116747246237370576, 0),
      (18904290222262709078504772251721866672813620786852857446676600298902647013094346582242308301561057393973061550956611511377141830395902561396209896255598711066779, 0),
      (14173244102615124537291740482814023579035087974516063643428594071286667446944593939436137624359505566365449511381671645345581366523909692148602623285556253728564, 0),
      (10437541800793883625256079416712364524833432186471242854898214435396535865406432086889888219638554408316639166893072648564751425951191770361879335547522544621216, 8949195359225841925057539187635861889016019333797861878466839096709865250289304217575708657140710119058253808836048328340622367315235718974623156549974383625346),
      (12520645974234078391881264081385307620109565205239775029206450727247220324453159464431737929203748518023616987780467646924579920952233530442298466112446277616862, 0),
      (13467401285225015756458714782454584049232914493360188689382482346720977814224743004562774630737490826750620839453358495395699028478134062805287718444406675621632, 0),
      (5344677735953700198544028337739659534246846266142794995999548708391519792134509369291101364772021391917569337461325559134249569716428640719435005642751129378811, 0),
      (3917204337824999302579974750639639570005135959379706537561786112193453222572103476673866948658488531123560703313664744483901450535922844087341973204774522394680, 14786893653739658212063913617265830115008258785545278562813409324176628733747210670302527309140561554418112896552843074214407253748086936530202845709943419157248),
      (1080971545104093311202547335025779320406211283410121633707972941371976638563703599603117626807593301190572663137760041437211788358340130967030507086271443671421, 16895630399832781688815822316791830586788122692097202133086751217726745682256526003330270626203459025721665963296415481335853184539902064255256443271144644333098),
      (18376173694805917331981742930985894225294664968317080830418725317871510829990036872145054798371732268742680955606331713072573128092412379435452383956856656632884, 7868622701607358536710876182917235601473345771149588813284866781468279405601587662876312706763103323819972047765855568564914012042828251830306993977978927131120),
      (4847327637404401658860015179708917796750491946897622985201657595383469741263749671385230577940088143641012881866424790031136207886214791857546331636488314548449, 0),
      (5387001134032021009506520670334101707349187659146937781666164524237040145812570977908524880215047859533228313421276444388598546486285369493868583856499254661331, 9647368532433915575852672783466048982106007084708791052437728067763841969870399473015708759163922995456561813961817683343892902442681784751586822129321689846103),
      (2428566839707464322461437496222523038801490917548101327295891799035987999705355098272454197694399759006552321603961019927953961074528674743935854399037003307528, 0),
      (3588663244701265734893759446369946573432717967175335273665525416324810160130039780402459350734763833880408558621508507061204471548376927838992261103202739199778, 135953492990427693211558533786635234386844463897498856058683833621662488221661821325288472601629427177590114933048336224653045633326407135663275736241678598824),
      (17162120409317788773138715665286915345947915589393357956649247012875122532861511902719721211570140363218668780930362978858866729324341803728440080739861913807190, 0),
      (16045147317170682977350642799934573463017669175828756608983090960002644148066731501046367823364437826854366062486364339829224292882666125511450801044855100003380, 0),
      (14027677319058653644637234398135321531960280909215160331641320167897497398441778271760661442026802756807700988917822852423591027200419506981082100803810862344875, 1693521179956493479936377648366700820804587959448967192889681590230076393468597188407103049226487177306249304018806632349184168219108340537764998006695282669311),
      (10193608031197464056641428857989770909971477324594280559940937274550398461990055006734611907266601313687665252268194903089636774833210219553143061832082708974308, 14698084478886472629416466273125036597293503495908599003313291158382596449241858689386034086625377636394195837183886119306025778138540325333001303359594205667094),
      (16141674644378148716630968875999073378622546899944094570933349407827789438441483916816506675953287591497645002846661793337820260570990994365290596177725890243472, 5766936482031530325878989826992962870027629906851321400696965218549126866537366592183926883804037544248991092603652465016234615443065134497090975353530456234767),
      (3726974111398965888640746192252577297221099128695446152169231588048197459762596455018529292241636274095804621060612349559989016935857667387590261821253434327631, 0),
      (16237088112794714917969899978285037303289475054568577886470458645570979179518843360226703857330189716429752461861836466223759653294968877867281052962372703567603, 0),
      (1996598985504692835851607070483292228950405336501098127213590194235342545198120745637252482818386339540528183990935038839177704589466597180752229650462045718780, 14776338163425793735666563704790055830284832004761471246775672637243203723640621157846654478637096934493383979407887232465567679619554301881529299145511425362192),
      (13592605377696483203496957367403887815030817206975224750325836061534372978750570310088229796218576253051824297233706192641443255740145629688458003785510212335516, 0),
      (14363453069356772541984602163807153837516612893383934146876891915315714585612913803661901907319249703345002275933556851830347233035590212243030335245012641159134, 15647801606131941627571472437682355982260923067169334999729561694517541417287310389259642828504055314685254577693089634249969435456932118047165713109097997208762),
      (17914659039851709403324723927497395638149003105961359500472725049491493124040937959473645946809261890678132865280425134345563682791348306494217607337183503694690, 7548071142554759688198518406515434474659428524529822664456202538342388102064224772141450169553248378644639888345804517036809812470006387744509326408232372089334),
      (13853044418350858771317451152454704724054413840356371899853620145229538131554090332567283042674005927320130038827634618928029951430397390603772343815888495273067, 0),
      (5235376302422729071121216831097562160070151345479573388763968918129052297334829584854524705770979805817553882110647708122754505057333303249345026440850067742215, 0),
      (3380523130508308654754976690219428067515739032921406482767757280563173709755832208203818177979992993640610504113207064397186078426757654388275795028446426736071, 8960663938847604058965244227249044465035355044960061509409915374197610324063640073179182029224643462409214921732094885815635440862719674735856278615482299731717),
      (15662933524828304811632707538082371977944175201581916955638548046228608607724028262831710098136360157355898032906426055327589003844517285482096742739664537203799, 1658328724614864800336710317289729069606453376836708749961480092130764853613983453283366024854344141923381657167946364216866658515439769918709842935200809785597),
      (16950337219770924207179788024928126114395111848175657642875251361249275704046071945956142395999068330359399921900485223597462526237981766670673598707882902329364, 0),
      (5075283238121380355680410433070824826761336650363550869902514310349728382760856071890351979498097594041310782115420361331508227371668673729087058148832480472811, 0),
      (5191927223010758533468466663310752366321699253497807347514011726476782038954309245065160040147315560834635385343589921516013925918764330408334352685923159404649, 6109578930159360620892752273637890895255865315876403486660111126053621078032544383577945744528724911435250133704748090804681076599181659524302116905695052795001),
      (18201904348117836148311073575847890763557305306852771450667472176438280226130512170071793729611460260355074294361114023873166186326053023240633789761123888258918, 0),
      (8861314619236181359617365753857941930266339944397941519026888457886323619901802780541138067200862313287214463436433975151313156876919540386269743391686012715150, 0),
      (18812228761552939765344974230099565961150554583116864601735993570727644750570477076665981445043260360321899782065151197527374638188683540484865534792872557791336, 0),
      (8250444150807969148627836452314794866439661647700015264132826029359613946413080332488789324915810122571667815306026051119165478899590037505455720064003023807064, 0),
      (3523614437079845395492953402166559289126056797509978028377377780530907253173310230743856113388382707512504503356249013084776366600637164545581523207963123200645, 10841786630868693242241974323828353597996192630239170495001944451620429826759262506608602725781923920073126309493430895396426110358641029042766696647671284912713),
      (12792031423617181834858040200398173555381379087922088856424827058353389999409168760964724033205865653237715607709524175593198236579374711360571793722920784387918, 0),
      (2580946376239206242268530816466913306484139261796323530549440003449444149805667809440699819130203727203570876700513087675507827900721890273376868151147637781370, 17458129402499436199780827145640510893465683133742071338586479861544406976173528646685919555668634596390190025091025751328943422261944271782197540076927419946459),
      (820725576127205337944145681166904073678198306632329587073776221413489520449630261874935780124152423545035287378235266085939268348327758534954987490944394371196, 7209530550377338795520718252368909710135801803424988363684847082564360981139687599726348308631326134931164816037345749291989376431735782220834470660938416594966),
      (11405719739687005405546804651141577050714860561917854294710108671785443588984138237919461840489106726849759296880475343419568780355258457796488705625426391949566, 4835422891449131714067357610025702887342271056682994014822842954353203431749453023494810523656535693549857173128110876769677457888787522219018172650099801643170),
      (13245632707011556936720067693840900915653292385566148170869918429669214420683630515358773740336407775647608947135898582309713090683004888377858947222033049555285, 4309514826967101850921943253882482203822458942484541036058202604130854413463212069231870905750478991701384183226733216573336469760840452605357048314021016962896),
      (10336142022492099998912104572110659032855436516689030342135538917872799353782521855580179574946106892468413047204758721276292705886819962803228335860063940688097, 9898449976971617226211839276666058795015677458687222318466920193969656829663491855174921669337819741589940707246469577090623515923798793415960377801528562356844),
      (16380538390011206843911361870155626789308183507239726085319572050918036057570285426960195157973232924041422218063060677413202877483915544402080609693275962971196, 11908944766889847916261599985325760720393786563633731219637296923038264103107186414250607444838210118861132505378749910006429655869202356766570916755771668484475),
      (6295864972904337349702346348405417702799800275011624236061147752367930443214142686136572874465011740639200041052459317236930910248399857667108521363280896592036, 0),
      (9886621882814412106483037718953486585437755753954960571944600752367811976679441038539871503052105694328050679158765157213499534117297470038798877804844604184808, 0),
      (4159731376331323889314778709084834446693834346139847729747102954467022587486761661763339782984027400664957621375070129730752163895581934809179943847928576913022, 11177873581334193751579524594756624478842346375069140432462483098286875811488947282882220814062618188309949863957624004733418903240190909742065022007869074303818),
      (18457420647967937315111404067486402178800974707978866474157513987895295648985529164988578869120470726964954949987775742404881940722956589411141343670120384413435, 9614291571020292205382723736072472858437138218688440742615810171625680053738348752334632775342390530559804625404409122425369129251032975307340317539589189736611),
      (2292810805324771781415364122570956570319705957064263617342604779292312461732669576869184238561463633761709705323124795813986683592097824845655199651930771092544, 10855436814653718544695506658048954559190812674408243750807876541843689332625823442588754114088067698614611625231021182404218849243910026359000718346811442700679),
      (18388816018026067645785961480187532516179616529731139981496264243768777569617633588291991646368226700434783979694582920856547548205760497121385053797952623445942, 8526466286365762545734160516617237132338061933086012044075753520612533588328456702694845866661463518769272188638656827086898064165675320777567054546725241391249),
      (1033480318968572480978193646013001955938533033939407354799826312193235529861895295464284239353474583571321386952783980207225996135279105521562108133123005979975, 0),
      (5174487885719979004214445473109920755448691188965061813091083744264822619931631334709880833639813082347273170295561347191845747439861214597792894712054430514428, 9644899343900606835795993082564742035792517234517208339511498781338988839149186855083510147764543221818516715892073106362952478104188926930829377488206946535330),
      (8954043866996651809627077976614207187326303568763518755042930858304184479223496417068537767602677583716759176455619591727618728463341097298202058354351632616823, 5445356750591741814706507860806551774218710896016304885228281145404577182270998803669674498399028058653320096747062010978320031417092294752925299065020456934651),
      (18859816543393663007230316645981238981327926870091530072815991208060478007028479832552466323856776395332296734347089616407253259557485285160249182510868116619804, 0),
      (2945409666530777015378715107993947043608081879060643358341330963375576096372269747972156868161774010586309102161171587928971718625765874268368033719143630717525, 0),
      (3344523236957823255757537636531858948840948786526693831029530059728268713242070000800889679507298888182865211962405504960735358332422363043554455031079707933248, 0),
      (5511141813343913428477561519300766540447084982361553202619034967953719987068079311664575689128054989326044883183712895009956409365763830365379639618827804923526, 0),
      (620017001172021675061790804959598775057318451510752944020122266500493396171067883426313132563195288087002811186407620867036659119572434477705351565514427452110, 9615938694877525884426718854346686427203291033630579818466680585133918332269612570405226986084151320564577084895319357543133750906629876071701356630035569861441),
      (12393785777449686881271880797804834500270390570439678343861470026648131376538929783854918805648361343147886294305960990860969379995027542245123417661035319767344, 0),
      (3674080429429402317823060841027639522641295140421763499895704731828145766233124147626761309491355294417125143004270726067150867822142252059583209032469303832311, 4155159910435182187245940457288868500623418619655142070714725573083492022629237841316020244764925360948866483158501378627264544093635776794351365820503189842247),
      (14983649614939960331737138686674347354462429039266767166144020656261430151008950591972771441474875418779896620304329383225025543497834785877541138760697304120271, 0),
      (15861912623331527796456614393299649259754668436552018559662014888212246477328940438695703237562427818687359899123162843383022048615888293565664700838437560487714, 0),
      (3243634946254580299014577541981808572155853468071570978052450003540726940869270879274869305425777996099288282934119443024173347499946346866416117979787243282421, 0),
      (10998576066809808963449231254195255285351457099825615100929809773828722331524739956012847816427190713053163501040115825711604319433869449924607643316317211490302, 19217212425823707661778896565262890412072390174168974184283216229413196188162762456514150863953459336413537432285578337804374892262474339110360856439221220825275),
      (11027004370996728014447828854282805689524779944784088464655208916329909789073346429423193896474756044702166914307239283639928260003053302482272682022052812890917, 0),
      (15195179057591276436809586702850239869671297790983687302266734215167036625232136798352524301782449652524026008055891880482962197744232776265949875326366827524954, 0),
      (3098334364923914908417734566991765940276889255127908562199755847733645305814404076627323593820285671358441199145833207722858992768166718294975024602819971121450, 4011182835764894385876583068640021679606570678424494401933011735333329632487682508453364460010048279160656259584571057069146421193069163438502633870093623008120),
      (17152155333227755796498769411660137691015462701137454408732104997577254667761269601304564211927946531171256141451696411544206259098886479073637014044250901116132, 10988051764845088373699785222658555569525004224931355562088750751045378891350534484187741793035608133522283516614369284774326383301152782692134025992728279078292),
      (10787764103767696633609316527976552087638787248625667642533070448036444518020117930573509702585066248770446504363036366946660641259170784007924227930438664470414, 11216319953025687050069313531687458082143778949150054889134604983098412929982871336829021854187909220411924654621218559479910499042200532689110227149178310222616),
      (717324527117673354715767974368378060531324359422600936425918205051951086157112802284822932811648712210236153423124316331000310137657570959116422861030456465457, 2474603746853301838575191432876155893170426428752509677272894573863613734541005771359810524404219528483609625478014251582559471173704937019723821549416772810919),
      (7958169976756540234260301192492402147377157006630503779167400590851040856290971243399221785681992427455252617011360870077294268264662818088468307245035502438250, 0),
      (12039513519419083759250642477231350730880904748579443964715698068355067993188940835500237927206260519062185378376619103242772330036042655090140271305891994699427, 0),
      (16597914169274064551411950701523193104714966097146888602607121778608537852134718545953300885600636356045066252875565982428809435237169883580445513732283964783814, 12581255225315309560675216675059216708067195866986243151181750763027406044970982272282210391313096662582419679718130413654822925452250969467240008377004263866135),
      (12261315835125789551131451855154732681545785437801632657640024591098750953690991660730181683238697983593890541797503517742924557987991702593096207588374908877658, 0),
      (17751675284041675183962691776569546906727076847517123132190728871034217717857268690753608979491817520699324460640603939688933033027833223385713340896521437803498, 17762054127712683084390167619230529067645504184740998510778582532553684760077900838613146431311147356160179532586808701314831386492053580739900659512609737194502),
      (18528218377571441842282328585538770796297824588993654740428804184591075827016626115756689818979432267745853011497205687442467482299328597801561334305963838902165, 0),
      (18920251517622697246268643799871934939921683565520802697601676452193994659925774559308263706179574788449687331871620117013713829156418124817608447028956044645476, 12323198688459490482412461159074755840868589973219559064013558915128801844654381755512425284879884550548572182058158225892823477703036348666252992236266435956272),
      (17627252503278996165392923965710224042729735072743470125475454477100687593523891187776681328375014872298521295119960634997716300746353503941107183190874156028900, 0),
      (5007646764629594310794982660438992605219132889918548054879984866041870414691667621974411019725828419920588000985974617494725417886856322964214121363242846509576, 0),
      (351836052831292900795363684491664767386989041763170646288815291431840293728827928191083774274677446056033812937231657858392434784169649113349519790833447742812, 0),
      (10619748707567225882494516354592016541251247554544895647451294679965659290042136316484882316761379211477026382455482942122176545927884748910429380652847980298540, 3450242981566897216086480716880747286148979165884499736593399231074553807428325497806240633745375257335289284882895091304002643016665315203175961519242535547685),
      (18406418085690055140965551728096083938078819517266000971221530168967477689531235444681935737466832652895504096955924914506647480450545706915742387161532915693755, 0),
      (15166469772808142776906813206194402750715220853436352157335181269330673209636015349307409851631438618473465668838637117917794158534652693537037101605077801050341, 0),
      (18398307575366570532470691523563211924024758825537961009375958896699680696284082130624824471348703313040026061102943115697714267911807799946058998377710336162734, 0),
      (17089257235782083505390038261405067407136983127938717029663472011244856065024358144118012194021501274312010304334575194471297161591016890048715868351146861540434, 7768899358206181247742745383945325649133001638165058646790202024515683800506431286617345926691919591503451899704428836353068299718981076196106842336500213246817),
      (12055250896642611211504213120514646888997553237065942336752080914721829997833597964712723416147390223447775813618533608988397501702520757143538884141934337530048, 0),
      (216092686590004004530698276956214618896771226705520157407757870627773965501255748000501754287907970098308232218837956968658138279612427014486358206828206222977, 0),
      (16970468225643726273918928459337844356980510698989640364017388229591391872083839275983522247152193639751575031966306631027579033815465721966657410332256132639617, 0),
      (14804684113610121546163088878783915279190262173330090230225736073503345145226621007708706123460315359754022615492479655678005254176770281207418136615785132828478, 18346563908914941512393788778345366795679126767751330480020851156392767553691110487065986470119941222484971249470753493338773073931171844956687556894744518305002),
      (6970026325367462923045852396832820970150046110710712033600429672186398130749128184826007309763579500135307736689078664943551594827491413456916267998501787771426, 9898719149202821519684844232207089789495879329478359393327753234624604189406624539071879778375531075244315323335603322379898910824198297065998493753924411107554),
      (17949761585763049481078324284530155639038980143957017042177796941480267111880448084529150847798168248083053691903317909080667980480517498473010710608256328169193, 0),
      (17695369153308960346644384804370253793214708474651161559516961683318629048750979492146726072621133446278851958492295201935381738309714593481741690567967109144433, 18664663230979589605468103537851489647492027634033921266729494709568060980984294657800057393819075876256509187445686273527513564514383313625409399709333296243163),
      (12699554623144113081510888154238590916595227815639599333854491097333307647233166758479350823694247485275668257022918993498970817750278140960543420419585900564737, 0),
      (13634016457777173140554551947693732786297865168992184477735252335602598894581931438871930786757236446700302769933624239919574904740296397266423201098742314612436, 0),
      (9584684542270656798277297803979539652420563146446073916465399894414217829608255298826269587246726613907854065438691311246729621035316601234717815671202312107449, 0),
      (19263052224718008347479761698036620826709139098529818399107614256201990140385326635665082833809266882206259819761675382986692906549923722737549735420802812304091, 0),
      (4759986678693157365370368610779914650357861883345024739414864078071008034748465799810423855991059485228644624550589247269520766116757224810971024640814559028909, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def factors1214 : List PrimeFactor :=
  [⟨5, prime5⟩,
    ⟨7889023609, prime7889023609⟩,
    ⟨695864724733, prime695864724733⟩,
    ⟨6391568743817, prime6391568743817⟩,
    ⟨2366069394177173, prime2366069394177173⟩,
    ⟨2280045643161707961300003580011036179865373, prime2280045643161707961300003580011036179865373⟩,
    ⟨15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441, prime15403835953879173962068206058299265602737531886153737492481382867963001285981734564522264468576268553949122452441⟩,
    ⟨19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857, prime19350370572424185455314002378323318922940429483322651791752166751691440923969086180557199732353808498909523315806368808957967400341972655455924331197109127840857⟩]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem excludeFromBatchFactors {d p q n : ℕ} (fs : List PrimeFactor)
    (product : (factorValues fs).prod = 2 ^ d + 1)
    (checked : ∀ a ∈ factorValues fs, ∀ b ∈ factorValues fs,
      73 < a → 73 < b → 2 * d ∣ a - 1 → 2 * d ∣ b - 1 → (a * b) % 8 = 5 →
      eulerRejects 241 (a * b - 4) ∨ eulerRejects 89 (a * b - 4) ∨
        eulerRejects 61 (a * b - 4))
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ d + 1) (hqd : q ∣ 2 ^ d + 1)
    (hpbig : 73 < p) (hqbig : 73 < q) (hd : d = leastCommonExponent p q)
    (hn : n % 2 = 1) (hdiv : 2 * d ∣ n ^ 2 + 3) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have hprod : 2 * d ∣ p * q - 1 := by
    simpa only [show p * q - 1 = n ^ 2 + 3 by omega] using hdiv
  obtain ⟨hpMod, hqMod⟩ :=
    leastCommonExponent_dvd_prime_sub_one hp hq (by omega) (by omega) hpd hqd hd hprod
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rw [← product] at hpd hqd
  have hpMem := prime_mem_factors hp fs hpd
  have hqMem := prime_mem_factors hq fs hqd
  have hres {r : ℕ} : n ^ 2 ≡ p * q - 4 [MOD r] := by
    simpa only [show p * q - 4 = n ^ 2 by omega] using
      (Nat.ModEq.refl (n ^ 2) : n ^ 2 ≡ n ^ 2 [MOD r])
  rcases checked p hpMem q hqMem hpbig hqbig hpMod hqMod h8 with h | h | h
  · exact nonSquareFromEuler prime241 (by decide) h hres
  · exact nonSquareFromEuler prime89 (by decide) h hres
  · exact nonSquareFromEuler prime61 (by decide) h hres

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem no_divisor_search_pair_at_1214 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 1214 + 1) (hqd : q ∣ 2 ^ 1214 + 1)
    (hpbig : 73 < p) (hqbig : 73 < q) (hd : 1214 = leastCommonExponent p q)
    (hn : n % 2 = 1) (hdiv : 2 * 1214 ∣ n ^ 2 + 3) : p * q ≠ 4 + n ^ 2 :=
  excludeFromBatchFactors (d := 1214) factors1214 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hqbig hd hn hdiv

end MO239499.At1214

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- Exclude all candidates in the finite exponent interval of this step. -/
theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1.H1 := by
  intro d lo hi hmod p q hp hq hpd hqd hpbig hpq hd n hn hdiv

  have candidates := MO239499.At1214.admissible_exponents_between_1202_and_1262
    (by omega : 1202 < d) (by omega : d < 1262) hmod hdiv
  have heq : d = 1214 := by omega
  subst heq
  exact MO239499.At1214.no_divisor_search_pair_at_1214
    hp hq hpd hqd hpbig (by omega) hd hn hdiv
