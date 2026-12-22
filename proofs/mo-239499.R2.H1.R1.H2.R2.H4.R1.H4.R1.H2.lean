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

namespace MO239499.At1226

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

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime241 : Nat.Prime 241 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5 : Nat.Prime 5 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime89 : Nat.Prime 89 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime613 : Nat.Prime 613 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime17458241 : Nat.Prime 17458241 :=
  primeOfLucas 17458241 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨89, prime89⟩,
    ⟨613, prime613⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime881 : Nat.Prime 881 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime43 : Nat.Prime 43 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1549 : Nat.Prime 1549 :=
  primeOfLucas 1549 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime59 : Nat.Prime 59 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2833 : Nat.Prime 2833 :=
  primeOfLucas 2833 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime45329 : Nat.Prime 45329 :=
  primeOfLucas 45329 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2833, prime2833⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime618590811011 : Nat.Prime 618590811011 :=
  primeOfLucas 618590811011 2
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨881, prime881⟩,
    ⟨1549, prime1549⟩,
    ⟨45329, prime45329⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1237181622023 : Nat.Prime 1237181622023 :=
  primeOfLucas 1237181622023 5
    [⟨2, prime2⟩,
    ⟨618590811011, prime618590811011⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime7423089732139 : Nat.Prime 7423089732139 :=
  primeOfLucas 7423089732139 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨1237181622023, prime1237181622023⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime18201416023204829 : Nat.Prime 18201416023204829 :=
  primeOfLucas 18201416023204829 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨613, prime613⟩,
    ⟨7423089732139, prime7423089732139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime17 : Nat.Prime 17 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime131 : Nat.Prime 131 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime80173 : Nat.Prime 80173 :=
  primeOfLucas 80173 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨17, prime17⟩,
    ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime41 : Nat.Prime 41 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime103 : Nat.Prime 103 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime13 : Nat.Prime 13 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime97 : Nat.Prime 97 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime141233 : Nat.Prime 141233 :=
  primeOfLucas 141233 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨13, prime13⟩,
    ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1745639881 : Nat.Prime 1745639881 :=
  primeOfLucas 1745639881 13
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨103, prime103⟩,
    ⟨141233, prime141233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime143142470243 : Nat.Prime 143142470243 :=
  primeOfLucas 143142470243 2
    [⟨2, prime2⟩,
    ⟨41, prime41⟩,
    ⟨1745639881, prime1745639881⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2003994583403 : Nat.Prime 2003994583403 :=
  primeOfLucas 2003994583403 5
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨143142470243, prime143142470243⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime22061405182131487143329 : Nat.Prime 22061405182131487143329 :=
  primeOfLucas 22061405182131487143329 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨613, prime613⟩,
    ⟨80173, prime80173⟩,
    ⟨2003994583403, prime2003994583403⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime19 : Nat.Prime 19 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime773 : Nat.Prime 773 := by norm_num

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
private theorem prime31 : Nat.Prime 31 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime167 : Nat.Prime 167 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime108217 : Nat.Prime 108217 :=
  primeOfLucas 108217 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨167, prime167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime11 : Nat.Prime 11 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime431 : Nat.Prime 431 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime29 : Nat.Prime 29 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2089 : Nat.Prime 2089 :=
  primeOfLucas 2089 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime53 : Nat.Prime 53 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime46747 : Nat.Prime 46747 :=
  primeOfLucas 46747 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨7, prime7⟩,
    ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime18554351771 : Nat.Prime 18554351771 :=
  primeOfLucas 18554351771 2
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨19, prime19⟩,
    ⟨2089, prime2089⟩,
    ⟨46747, prime46747⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime277 : Nat.Prime 277 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime182821 : Nat.Prime 182821 :=
  primeOfLucas 182821 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2193853 : Nat.Prime 2193853 :=
  primeOfLucas 2193853 11
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨182821, prime182821⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8775413 : Nat.Prime 8775413 :=
  primeOfLucas 8775413 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2193853, prime2193853⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1228557821 : Nat.Prime 1228557821 :=
  primeOfLucas 1228557821 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨8775413, prime8775413⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2041863098503 : Nat.Prime 2041863098503 :=
  primeOfLucas 2041863098503 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨277, prime277⟩,
    ⟨1228557821, prime1228557821⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime275888487051264949171004057089 : Nat.Prime 275888487051264949171004057089 :=
  primeOfLucas 275888487051264949171004057089 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨431, prime431⟩,
    ⟨18554351771, prime18554351771⟩,
    ⟨2041863098503, prime2041863098503⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime446939349023049217657026572484181 : Nat.Prime 446939349023049217657026572484181 :=
  primeOfLucas 446939349023049217657026572484181 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨275888487051264949171004057089, prime275888487051264949171004057089⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime9003831118633720720040010935485711204769584289394863093008931 : Nat.Prime 9003831118633720720040010935485711204769584289394863093008931 :=
  prime_of_curve_certificate_compact (q := 446939349023049217657026572484181)
    (by decide +kernel) prime446939349023049217657026572484181 (by decide +kernel)
    713637028908065394960312162086816535784116903289692580592303 8544424181753511098933406160146286252548274531678446024680737
    7149661445005190265542663878038993224587177710690924193445040 5798137246296086203283030480074989794630490236843241272957192
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime145899608925333121263946153683839764239864950571740276481998620337298539421521878573 : Nat.Prime 145899608925333121263946153683839764239864950571740276481998620337298539421521878573 :=
  prime_of_curve_certificate_compact (q := 9003831118633720720040010935485711204769584289394863093008931)
    (by decide +kernel) prime9003831118633720720040010935485711204769584289394863093008931 (by decide +kernel)
    54802887957661925053140263958952385224799954278924523734839108637380933171494904674 30116172801032872865414294924335543661216390478601499991467370680815316849430395309
    11514407271229573504595645380527423535216624105046677702396430148320449154557142152 74226028864200204079037339927881456018012800407834247702419345024931281179629601767
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime249460390096333559955893737327669855863293783916206603958171221521114297282945268353916757032492420867771993 : Nat.Prime 249460390096333559955893737327669855863293783916206603958171221521114297282945268353916757032492420867771993 :=
  prime_of_curve_certificate_compact (q := 145899608925333121263946153683839764239864950571740276481998620337298539421521878573)
    (by decide +kernel) prime145899608925333121263946153683839764239864950571740276481998620337298539421521878573 (by decide +kernel)
    102819548801933598507684758941716387240644989486489870086156989720197318448889703807141483836259154875095702 0
    58924701474428495931590183787494381587915714444598641544843763233666618384898843266415405027583593369637160 214608655420975453469327559627349495684445456249837832859461204181630656716715304813790416694829000615648211
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime322557452216000528668998648659339603639972926597682747053944775299477390617963763755861533934038123359139076741955571 : Nat.Prime 322557452216000528668998648659339603639972926597682747053944775299477390617963763755861533934038123359139076741955571 :=
  prime_of_curve_certificate_compact (q := 249460390096333559955893737327669855863293783916206603958171221521114297282945268353916757032492420867771993)
    (by decide +kernel) prime249460390096333559955893737327669855863293783916206603958171221521114297282945268353916757032492420867771993 (by decide +kernel)
    79413489460518970782927202976109929138425520977178658333876001663745121411845855757631132636784310717064522612078007 18521638072023643124826970708169664261558821837982657025508365029404440050232932165270388666431536142626693353611761
    262077274849513421074660015899626845781283306804649959226700798242131938069042586582172970631884992848285323565453275 14269764544888083684315725875748122417097589535041520193351688280128599571444323575583786141344125169723030059110035
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1290229808864002114675994594637358414559891706390730988215818724251068363180898120646711298316984464761992047288929391 : Nat.Prime 1290229808864002114675994594637358414559891706390730988215818724251068363180898120646711298316984464761992047288929391 :=
  prime_of_curve_certificate_compact (q := 322557452216000528668998648659339603639972926597682747053944775299477390617963763755861533934038123359139076741955571)
    (by decide +kernel) prime322557452216000528668998648659339603639972926597682747053944775299477390617963763755861533934038123359139076741955571 (by decide +kernel)
    866418633974755443306014005559505424531950717316397021490252737544286096902209872161066097265298677517105202027937018 103033884202443205080911762107287672185103772327145013473929270605262920756308879954902477265202004385270822690496769
    427744510117067900211302283824012779688442313809125945347313633379602097750409793174258313764963529478382700194470006 420530705594938587775462369332260706946165871869917317460992712892667081603089432138146520938917216255052924766471258
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8397035425441760010991671317858962875082447939539812124054320468620190804609003730590592916117942144484150391961369564417638581 : Nat.Prime 8397035425441760010991671317858962875082447939539812124054320468620190804609003730590592916117942144484150391961369564417638581 :=
  primeOfLucas 8397035425441760010991671317858962875082447939539812124054320468620190804609003730590592916117942144484150391961369564417638581 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨31, prime31⟩,
    ⟨97, prime97⟩,
    ⟨108217, prime108217⟩,
    ⟨1290229808864002114675994594637358414559891706390730988215818724251068363180898120646711298316984464761992047288929391, prime1290229808864002114675994594637358414559891706390730988215818724251068363180898120646711298316984464761992047288929391⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541 : Nat.Prime 4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541 :=
  primeOfLucas 4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨19, prime19⟩,
    ⟨613, prime613⟩,
    ⟨773, prime773⟩,
    ⟨1069, prime1069⟩,
    ⟨8397035425441760010991671317858962875082447939539812124054320468620190804609003730590592916117942144484150391961369564417638581, prime8397035425441760010991671317858962875082447939539812124054320468620190804609003730590592916117942144484150391961369564417638581⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime37 : Nat.Prime 37 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime109 : Nat.Prime 109 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime137 : Nat.Prime 137 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime409 : Nat.Prime 409 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime953 : Nat.Prime 953 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime61 : Nat.Prime 61 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1831 : Nat.Prime 1831 :=
  primeOfLucas 1831 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2441 : Nat.Prime 2441 :=
  primeOfLucas 2441 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3061 : Nat.Prime 3061 :=
  primeOfLucas 3061 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4271 : Nat.Prime 4271 :=
  primeOfLucas 4271 7
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime13669 : Nat.Prime 13669 :=
  primeOfLucas 13669 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨17, prime17⟩,
    ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime26317 : Nat.Prime 26317 :=
  primeOfLucas 26317 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨17, prime17⟩,
    ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime270841 : Nat.Prime 270841 :=
  primeOfLucas 270841 17
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨37, prime37⟩,
    ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4219 : Nat.Prime 4219 :=
  primeOfLucas 4219 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨19, prime19⟩,
    ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2582029 : Nat.Prime 2582029 :=
  primeOfLucas 2582029 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨17, prime17⟩,
    ⟨4219, prime4219⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6961 : Nat.Prime 6961 :=
  primeOfLucas 6961 13
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4260133 : Nat.Prime 4260133 :=
  primeOfLucas 4260133 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨17, prime17⟩,
    ⟨6961, prime6961⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime211 : Nat.Prime 211 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime23633 : Nat.Prime 23633 :=
  primeOfLucas 23633 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨211, prime211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime318194713 : Nat.Prime 318194713 :=
  primeOfLucas 318194713 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨17, prime17⟩,
    ⟨23633, prime23633⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1093 : Nat.Prime 1093 :=
  primeOfLucas 1093 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime76511 : Nat.Prime 76511 :=
  primeOfLucas 76511 7
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨1093, prime1093⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1326700741 : Nat.Prime 1326700741 :=
  primeOfLucas 1326700741 13
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨17, prime17⟩,
    ⟨17, prime17⟩,
    ⟨76511, prime76511⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime147629 : Nat.Prime 147629 :=
  primeOfLucas 147629 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨17, prime17⟩,
    ⟨167, prime167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime15058159 : Nat.Prime 15058159 :=
  primeOfLucas 15058159 7
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨17, prime17⟩,
    ⟨147629, prime147629⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1505815901 : Nat.Prime 1505815901 :=
  primeOfLucas 1505815901 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨15058159, prime15058159⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime484074637694471 : Nat.Prime 484074637694471 :=
  primeOfLucas 484074637694471 13
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨17, prime17⟩,
    ⟨31, prime31⟩,
    ⟨61, prime61⟩,
    ⟨1505815901, prime1505815901⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime181 : Nat.Prime 181 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2897 : Nat.Prime 2897 :=
  primeOfLucas 2897 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime10093 : Nat.Prime 10093 :=
  primeOfLucas 10093 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨29, prime29⟩,
    ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime293 : Nat.Prime 293 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime12893 : Nat.Prime 12893 :=
  primeOfLucas 12893 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨293, prime293⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime77359 : Nat.Prime 77359 :=
  primeOfLucas 77359 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨12893, prime12893⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime12458723489217613 : Nat.Prime 12458723489217613 :=
  primeOfLucas 12458723489217613 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨17, prime17⟩,
    ⟨2897, prime2897⟩,
    ⟨10093, prime10093⟩,
    ⟨77359, prime77359⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8263 : Nat.Prime 8263 :=
  primeOfLucas 8263 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime33053 : Nat.Prime 33053 :=
  primeOfLucas 33053 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨8263, prime8263⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime239 : Nat.Prime 239 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime72778369 : Nat.Prime 72778369 :=
  primeOfLucas 72778369 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨61, prime61⟩,
    ⟨239, prime239⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime238495197879143209 : Nat.Prime 238495197879143209 :=
  primeOfLucas 238495197879143209 19
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨17, prime17⟩,
    ⟨33053, prime33053⟩,
    ⟨72778369, prime72778369⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime151 : Nat.Prime 151 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime331 : Nat.Prime 331 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1321 : Nat.Prime 1321 :=
  primeOfLucas 1321 13
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2305843009213693951 : Nat.Prime 2305843009213693951 :=
  primeOfLucas 2305843009213693951 37
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨11, prime11⟩,
    ⟨13, prime13⟩,
    ⟨31, prime31⟩,
    ⟨41, prime41⟩,
    ⟨61, prime61⟩,
    ⟨151, prime151⟩,
    ⟨331, prime331⟩,
    ⟨1321, prime1321⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime83 : Nat.Prime 83 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime23 : Nat.Prime 23 := by norm_num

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
private theorem prime36358649 : Nat.Prime 36358649 :=
  primeOfLucas 36358649 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨17, prime17⟩,
    ⟨83, prime83⟩,
    ⟨3221, prime3221⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime107 : Nat.Prime 107 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8731 : Nat.Prime 8731 :=
  primeOfLucas 8731 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime359291 : Nat.Prime 359291 :=
  primeOfLucas 359291 2
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨19, prime19⟩,
    ⟨31, prime31⟩,
    ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1151 : Nat.Prime 1151 :=
  primeOfLucas 1151 17
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1109 : Nat.Prime 1109 :=
  primeOfLucas 1109 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime674273 : Nat.Prime 674273 :=
  primeOfLucas 674273 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨19, prime19⟩,
    ⟨1109, prime1109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1348547 : Nat.Prime 1348547 :=
  primeOfLucas 1348547 2
    [⟨2, prime2⟩,
    ⟨674273, prime674273⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime26970941 : Nat.Prime 26970941 :=
  primeOfLucas 26970941 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨1348547, prime1348547⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime53941883 : Nat.Prime 53941883 :=
  primeOfLucas 53941883 2
    [⟨2, prime2⟩,
    ⟨26970941, prime26970941⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime745045287997 : Nat.Prime 745045287997 :=
  primeOfLucas 745045287997 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨1151, prime1151⟩,
    ⟨53941883, prime53941883⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime280137028286873 : Nat.Prime 280137028286873 :=
  primeOfLucas 280137028286873 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨47, prime47⟩,
    ⟨745045287997, prime745045287997⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime7334309359646255843738725819 : Nat.Prime 7334309359646255843738725819 :=
  primeOfLucas 7334309359646255843738725819 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨107, prime107⟩,
    ⟨8731, prime8731⟩,
    ⟨359291, prime359291⟩,
    ⟨280137028286873, prime280137028286873⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime364371848053973128400380293624417256758401 : Nat.Prime 364371848053973128400380293624417256758401 :=
  primeOfLucas 364371848053973128400380293624417256758401 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨61, prime61⟩,
    ⟨36358649, prime36358649⟩,
    ⟨7334309359646255843738725819, prime7334309359646255843738725819⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213 : Nat.Prime 6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213 :=
  primeOfLucas 6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨31, prime31⟩,
    ⟨37, prime37⟩,
    ⟨109, prime109⟩,
    ⟨137, prime137⟩,
    ⟨409, prime409⟩,
    ⟨613, prime613⟩,
    ⟨953, prime953⟩,
    ⟨1831, prime1831⟩,
    ⟨2441, prime2441⟩,
    ⟨3061, prime3061⟩,
    ⟨4271, prime4271⟩,
    ⟨13669, prime13669⟩,
    ⟨26317, prime26317⟩,
    ⟨270841, prime270841⟩,
    ⟨2582029, prime2582029⟩,
    ⟨4260133, prime4260133⟩,
    ⟨318194713, prime318194713⟩,
    ⟨1326700741, prime1326700741⟩,
    ⟨484074637694471, prime484074637694471⟩,
    ⟨12458723489217613, prime12458723489217613⟩,
    ⟨238495197879143209, prime238495197879143209⟩,
    ⟨2305843009213693951, prime2305843009213693951⟩,
    ⟨364371848053973128400380293624417256758401, prime364371848053973128400380293624417256758401⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def factors1226 : List PrimeFactor :=
  [⟨5, prime5⟩,
    ⟨17458241, prime17458241⟩,
    ⟨18201416023204829, prime18201416023204829⟩,
    ⟨22061405182131487143329, prime22061405182131487143329⟩,
    ⟨4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541, prime4848958981993710493724177958101828229984641082466898510325509992639309547157221556434971599209645511182360580438245794181257178185170699541⟩,
    ⟨6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213, prime6798566308054618863226729043871598429818791906906008616952884968965165566218908707061280028942786735567620573615483003373156134599037061786593887711927122601408878992751613525311147213⟩]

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
theorem no_divisor_search_pair_at_1226 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 1226 + 1) (hqd : q ∣ 2 ^ 1226 + 1)
    (hpbig : 73 < p) (hqbig : 73 < q) (hd : 1226 = leastCommonExponent p q)
    (hn : n % 2 = 1) (hdiv : 2 * 1226 ∣ n ^ 2 + 3) : p * q ≠ 4 + n ^ 2 :=
  excludeFromBatchFactors (d := 1226) factors1226 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hqbig hd hn hdiv

end MO239499.At1226

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- Exclude all candidates in the finite exponent interval of this step. -/
theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1.H2 := by
  intro d lo hi hmod p q hp hq hpd hqd hpbig hpq hd n hn hdiv
  have candidates := MO239499.At1226.admissible_exponents_between_1202_and_1262
    (by omega : 1202 < d) (by omega : d < 1262) hmod hdiv
  have heq : d = 1226 := by omega
  subst heq
  exact MO239499.At1226.no_divisor_search_pair_at_1226
    hp hq hpd hqd hpbig (by omega) hd hn hdiv
