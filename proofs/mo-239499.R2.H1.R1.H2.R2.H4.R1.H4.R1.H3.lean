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

namespace MO239499.At1238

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
private theorem prime47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime53 : Nat.Prime 53 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime61 : Nat.Prime 61 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime73 : Nat.Prime 73 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime83 : Nat.Prime 83 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime89 : Nat.Prime 89 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime97 : Nat.Prime 97 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime101 : Nat.Prime 101 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime107 : Nat.Prime 107 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime109 : Nat.Prime 109 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime139 : Nat.Prime 139 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime173 : Nat.Prime 173 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime193 : Nat.Prime 193 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime199 : Nat.Prime 199 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime223 : Nat.Prime 223 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime229 : Nat.Prime 229 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime233 : Nat.Prime 233 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime241 : Nat.Prime 241 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime271 : Nat.Prime 271 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime331 : Nat.Prime 331 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime347 : Nat.Prime 347 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime373 : Nat.Prime 373 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime397 : Nat.Prime 397 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime409 : Nat.Prime 409 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime491 : Nat.Prime 491 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime509 : Nat.Prime 509 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime521 : Nat.Prime 521 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime577 : Nat.Prime 577 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime587 : Nat.Prime 587 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime619 : Nat.Prime 619 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime727 : Nat.Prime 727 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime751 : Nat.Prime 751 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime761 : Nat.Prime 761 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime769 : Nat.Prime 769 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime809 : Nat.Prime 809 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime883 : Nat.Prime 883 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1019 : Nat.Prime 1019 :=
  primeOfLucas 1019 2
    [⟨2, prime2⟩,
    ⟨509, prime509⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1091 : Nat.Prime 1091 :=
  primeOfLucas 1091 2
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1163 : Nat.Prime 1163 :=
  primeOfLucas 1163 5
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨83, prime83⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1429 : Nat.Prime 1429 :=
  primeOfLucas 1429 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1493 : Nat.Prime 1493 :=
  primeOfLucas 1493 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨373, prime373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1553 : Nat.Prime 1553 :=
  primeOfLucas 1553 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1567 : Nat.Prime 1567 :=
  primeOfLucas 1567 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨29, prime29⟩]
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
private theorem prime1627 : Nat.Prime 1627 :=
  primeOfLucas 1627 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨271, prime271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1669 : Nat.Prime 1669 :=
  primeOfLucas 1669 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨139, prime139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2389 : Nat.Prime 2389 :=
  primeOfLucas 2389 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨199, prime199⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2477 : Nat.Prime 2477 :=
  primeOfLucas 2477 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨619, prime619⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2531 : Nat.Prime 2531 :=
  primeOfLucas 2531 2
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2591 : Nat.Prime 2591 :=
  primeOfLucas 2591 7
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2689 : Nat.Prime 2689 :=
  primeOfLucas 2689 19
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩]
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
private theorem prime6421 : Nat.Prime 6421 :=
  primeOfLucas 6421 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6661 : Nat.Prime 6661 :=
  primeOfLucas 6661 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime7691 : Nat.Prime 7691 :=
  primeOfLucas 7691 2
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨769, prime769⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime15383 : Nat.Prime 15383 :=
  primeOfLucas 15383 5
    [⟨2, prime2⟩,
    ⟨7691, prime7691⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime16673 : Nat.Prime 16673 :=
  primeOfLucas 16673 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨521, prime521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime19427 : Nat.Prime 19427 :=
  primeOfLucas 19427 2
    [⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨883, prime883⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime20249 : Nat.Prime 20249 :=
  primeOfLucas 20249 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2531, prime2531⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime33347 : Nat.Prime 33347 :=
  primeOfLucas 33347 2
    [⟨2, prime2⟩,
    ⟨16673, prime16673⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime47059 : Nat.Prime 47059 :=
  primeOfLucas 47059 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨23, prime23⟩,
    ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime61511 : Nat.Prime 61511 :=
  primeOfLucas 61511 7
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨6151, prime6151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime86969 : Nat.Prime 86969 :=
  primeOfLucas 86969 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨1553, prime1553⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime103993 : Nat.Prime 103993 :=
  primeOfLucas 103993 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨619, prime619⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime107693 : Nat.Prime 107693 :=
  primeOfLucas 107693 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨19, prime19⟩,
    ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime169003 : Nat.Prime 169003 :=
  primeOfLucas 169003 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨41, prime41⟩,
    ⟨229, prime229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime284741 : Nat.Prime 284741 :=
  primeOfLucas 284741 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨23, prime23⟩,
    ⟨619, prime619⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime294659 : Nat.Prime 294659 :=
  primeOfLucas 294659 2
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨13, prime13⟩,
    ⟨1619, prime1619⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime307201 : Nat.Prime 307201 :=
  primeOfLucas 307201 14
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime336029 : Nat.Prime 336029 :=
  primeOfLucas 336029 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨11, prime11⟩,
    ⟨1091, prime1091⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime404981 : Nat.Prime 404981 :=
  primeOfLucas 404981 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨20249, prime20249⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime686423 : Nat.Prime 686423 :=
  primeOfLucas 686423 5
    [⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨41, prime41⟩,
    ⟨761, prime761⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime699373 : Nat.Prime 699373 :=
  primeOfLucas 699373 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨19427, prime19427⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime704779 : Nat.Prime 704779 :=
  primeOfLucas 704779 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨101, prime101⟩,
    ⟨1163, prime1163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1360591 : Nat.Prime 1360591 :=
  primeOfLucas 1360591 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨11, prime11⟩,
    ⟨19, prime19⟩,
    ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1518709 : Nat.Prime 1518709 :=
  primeOfLucas 1518709 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨19, prime19⟩,
    ⟨6661, prime6661⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2735983 : Nat.Prime 2735983 :=
  primeOfLucas 2735983 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨97, prime97⟩,
    ⟨1567, prime1567⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3230791 : Nat.Prime 3230791 :=
  primeOfLucas 3230791 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨107693, prime107693⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime14289841 : Nat.Prime 14289841 :=
  primeOfLucas 14289841 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨89, prime89⟩,
    ⟨223, prime223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime73276573 : Nat.Prime 73276573 :=
  primeOfLucas 73276573 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨47, prime47⟩,
    ⟨173, prime173⟩,
    ⟨751, prime751⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime114519953 : Nat.Prime 114519953 :=
  primeOfLucas 114519953 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨31, prime31⟩,
    ⟨373, prime373⟩,
    ⟨619, prime619⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime166114367 : Nat.Prime 166114367 :=
  primeOfLucas 166114367 5
    [⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨11, prime11⟩,
    ⟨686423, prime686423⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime182484821 : Nat.Prime 182484821 :=
  primeOfLucas 182484821 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨7, prime7⟩,
    ⟨29, prime29⟩,
    ⟨6421, prime6421⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime332830891 : Nat.Prime 332830891 :=
  primeOfLucas 332830891 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨229, prime229⟩,
    ⟨769, prime769⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime439387577 : Nat.Prime 439387577 :=
  primeOfLucas 439387577 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨17, prime17⟩,
    ⟨3230791, prime3230791⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime607235609 : Nat.Prime 607235609 :=
  primeOfLucas 607235609 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨73, prime73⟩,
    ⟨89, prime89⟩,
    ⟨1669, prime1669⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime52172919977 : Nat.Prime 52172919977 :=
  primeOfLucas 52172919977 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨89, prime89⟩,
    ⟨73276573, prime73276573⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime213823337311 : Nat.Prime 213823337311 :=
  primeOfLucas 213823337311 11
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨31, prime31⟩,
    ⟨2591, prime2591⟩,
    ⟨2689, prime2689⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime352207925891 : Nat.Prime 352207925891 :=
  primeOfLucas 352207925891 2
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨86969, prime86969⟩,
    ⟨404981, prime404981⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime417383359817 : Nat.Prime 417383359817 :=
  primeOfLucas 417383359817 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨52172919977, prime52172919977⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime148515637351463 : Nat.Prime 148515637351463 :=
  primeOfLucas 148515637351463 5
    [⟨2, prime2⟩,
    ⟨169003, prime169003⟩,
    ⟨439387577, prime439387577⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3315693410386249 : Nat.Prime 3315693410386249 :=
  primeOfLucas 3315693410386249 19
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨331, prime331⟩,
    ⟨417383359817, prime417383359817⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1219416313117078333 : Nat.Prime 1219416313117078333 :=
  primeOfLucas 1219416313117078333 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨233, prime233⟩,
    ⟨347, prime347⟩,
    ⟨491, prime491⟩,
    ⟨577, prime577⟩,
    ⟨619, prime619⟩,
    ⟨2389, prime2389⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5822502103807554083 : Nat.Prime 5822502103807554083 :=
  primeOfLucas 5822502103807554083 2
    [⟨2, prime2⟩,
    ⟨23, prime23⟩,
    ⟨139, prime139⟩,
    ⟨2735983, prime2735983⟩,
    ⟨332830891, prime332830891⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime10065990519844346663 : Nat.Prime 10065990519844346663 :=
  primeOfLucas 10065990519844346663 5
    [⟨2, prime2⟩,
    ⟨14289841, prime14289841⟩,
    ⟨352207925891, prime352207925891⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime11645004207615108167 : Nat.Prime 11645004207615108167 :=
  primeOfLucas 11645004207615108167 5
    [⟨2, prime2⟩,
    ⟨5822502103807554083, prime5822502103807554083⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime52574875485906530523839 : Nat.Prime 52574875485906530523839 :=
  primeOfLucas 52574875485906530523839 13
    [⟨2, prime2⟩,
    ⟨17, prime17⟩,
    ⟨109, prime109⟩,
    ⟨15383, prime15383⟩,
    ⟨1518709, prime1518709⟩,
    ⟨607235609, prime607235609⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime60609674796648994443787141 : Nat.Prime 60609674796648994443787141 :=
  primeOfLucas 60609674796648994443787141 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨29, prime29⟩,
    ⟨587, prime587⟩,
    ⟨1627, prime1627⟩,
    ⟨3315693410386249, prime3315693410386249⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2578963482974710418109699343 : Nat.Prime 2578963482974710418109699343 :=
  primeOfLucas 2578963482974710418109699343 5
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨139, prime139⟩,
    ⟨307201, prime307201⟩,
    ⟨10065990519844346663, prime10065990519844346663⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3514735575983823378579684829 : Nat.Prime 3514735575983823378579684829 :=
  primeOfLucas 3514735575983823378579684829 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨619, prime619⟩,
    ⟨52574875485906530523839, prime52574875485906530523839⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime34176658344304009189761394763 : Nat.Prime 34176658344304009189761394763 :=
  primeOfLucas 34176658344304009189761394763 2
    [⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨397, prime397⟩,
    ⟨336029, prime336029⟩,
    ⟨11645004207615108167, prime11645004207615108167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime560079284668351601287714471778038037 : Nat.Prime 560079284668351601287714471778038037 :=
  primeOfLucas 560079284668351601287714471778038037 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨47, prime47⟩,
    ⟨61, prime61⟩,
    ⟨1429, prime1429⟩,
    ⟨34176658344304009189761394763, prime34176658344304009189761394763⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime20882679349772976935629679265442140557 : Nat.Prime 20882679349772976935629679265442140557 :=
  primeOfLucas 20882679349772976935629679265442140557 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨1019, prime1019⟩,
    ⟨294659, prime294659⟩,
    ⟨704779, prime704779⟩,
    ⟨166114367, prime166114367⟩,
    ⟨148515637351463, prime148515637351463⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime66797380686648578351720140298435574811279 : Nat.Prime 66797380686648578351720140298435574811279 :=
  prime_of_curve_certificate_compact (q := 60609674796648994443787141)
    (by decide +kernel) prime60609674796648994443787141 (by decide +kernel)
    0 5251189752187689870078247932280813041887
    39051483153989549190594483180886652031287 19532375538253969043915339990065964978880
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime188325857779557844229054252905916313506893 : Nat.Prime 188325857779557844229054252905916313506893 :=
  primeOfLucas 188325857779557844229054252905916313506893 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨33347, prime33347⟩,
    ⟨182484821, prime182484821⟩,
    ⟨2578963482974710418109699343, prime2578963482974710418109699343⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime709551678946586210318825242081193051845747 : Nat.Prime 709551678946586210318825242081193051845747 :=
  primeOfLucas 709551678946586210318825242081193051845747 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨809, prime809⟩,
    ⟨20882679349772976935629679265442140557, prime20882679349772976935629679265442140557⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1160826546756615040081598096044831832819642093 : Nat.Prime 1160826546756615040081598096044831832819642093 :=
  primeOfLucas 1160826546756615040081598096044831832819642093 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨409, prime409⟩,
    ⟨709551678946586210318825242081193051845747, prime709551678946586210318825242081193051845747⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3341323264795554889786232210977030022188649851 : Nat.Prime 3341323264795554889786232210977030022188649851 :=
  primeOfLucas 3341323264795554889786232210977030022188649851 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨17, prime17⟩,
    ⟨1493, prime1493⟩,
    ⟨1567, prime1567⟩,
    ⟨560079284668351601287714471778038037, prime560079284668351601287714471778038037⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6964959280539690240489588576268990996917852559 : Nat.Prime 6964959280539690240489588576268990996917852559 :=
  primeOfLucas 6964959280539690240489588576268990996917852559 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨1160826546756615040081598096044831832819642093, prime1160826546756615040081598096044831832819642093⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime10023969794386664669358840418479323920864495891 : Nat.Prime 10023969794386664669358840418479323920864495891 :=
  prime_of_curve_certificate_with_inverses (q := 3341323264795554889786232210977030022188649851)
    (by decide +kernel) prime3341323264795554889786232210977030022188649851 (by decide +kernel)
    0 9675671321049526811598661535766452938325809919
    7972072519995518046343398844137582923591560173 7342309529779476801285220728895762613641689877
    [
      (3894054688729412976588296818936457749729291615, 0),
      (8970393667722911693614283724860683723187372105, 2096377308088409297514036781304689682298927899),
      (5697542956429731631250251919415308792501137993, 0),
      (5004709436549622540334702803286803098219130630, 4921104472814438323560559599229371540117300579),
      (2734839139125310029477101138718899572515830231, 6552345298504655546665845736815781853682023808),
      (9152163836532639832453907049773609914418679484, 1216894285179495552095338284007228400582246562),
      (2154875502746243746965494167836152691132277746, 9883606625364120728389372237333996044820699594),
      (8804700187496990323940601349832593315000778179, 0),
      (5919576839338497988711885143363614020577235390, 4437145249633286949571463648123810925955887956),
      (9327411400856812360982108331144262792589982823, 0),
      (3896133335898807748633236736047107136270682565, 4326817299213245082038706134431093522468976582),
      (1623951996175527079193090202165683885070239261, 4535218350211534321839732479057463114568547950),
      (6354278042923410026889372452561387249515727200, 0),
      (1724704892440753049726052393415717488129869228, 0),
      (5561717058588851099926799593142823495793600754, 5947850947767861133843187255046222029120907265),
      (6161671388910891674391133311739677415194310849, 0),
      (3497054688517350246572992902211323698650818460, 0),
      (1824255179373420307961555434361612758625529199, 4166084316407929691388937335754617825670187026),
      (8180437760252576481735242148143325213379011399, 0),
      (5926479444820658654694058819931054081056298358, 3126541668119825758072743731869422194087026989),
      (7847677567562381021724828071910926250284257588, 9379061832987618349680646054373941519407951399),
      (3571682893974973918049629865673041360599519562, 199551069738618176625608475250995590722481549),
      (5684578170870273015156104996053334621673114750, 7132564380844625359781089486706015589087913644),
      (1035716066453676896155530237949453724940912213, 0),
      (8770483299567015149598992750205443514437975086, 0),
      (9099400595319292482088146371856993495227309478, 5087234268494596268659248086941581640248265075),
      (8658887989729562708917445550633576114696631582, 0),
      (4513870434903456862736534105566229190652056717, 1683581543340693431004163683000602232403625779),
      (9121589655208872283678915473006206549591965858, 6503844940506348076417293612084923870443241903),
      (410810877466802790670867754774265586172305908, 2178798016341623735420166712793852767572058733),
      (8245170389129175982525511987262202638140919550, 8252564015187845743563658741607736818019308279),
      (9716355977475976352888071903073602116586150853, 0),
      (6515119816725426634137677663638653797325555130, 0),
      (3054563984135476375179188517620131154862941217, 0),
      (8501470575543360715426810713277607481067626743, 0),
      (1962545915430774059258944694889728069308920844, 4247850410595234195483508487057886530853326946),
      (2416018562021675986249597242963603729647895934, 0),
      (8328378639490875852875953463391856261974361513, 2117219370434994714813047757875192315874400213),
      (3897213549393502114347834423516113370870026293, 1420959116325585912313051464037825798920151531),
      (8691174170709350163050250397529569794503575402, 0),
      (3259796918741885855135111489340631176747152107, 0),
      (3706737497115814470078108775719958496599731131, 0),
      (8930118830128330012323487683259306196418784273, 0),
      (1255842286597802910137091666382824049541531877, 0),
      (6043352183864437408777109199800457999933265984, 4011539349164074043383946699130718667150302932),
      (5857515889652629843428206736820442911322697325, 0),
      (9027008520849356052835721409155659165210585942, 5636326977719870403364450633091073966702734486),
      (5729606581958854085484324029161759662192612213, 0),
      (1502907894074424644866597019905172770582651155, 0),
      (1952174757419440606624573204884394525812204281, 3873587933281039114932386337148830474747093102),
      (9457322036210201656796806486395712471985064827, 4947599277997976930789132126589378369611855778),
      (9139634463274583496453708205953942941186685217, 0),
      (9351681384036204360181810224029059170257582787, 0),
      (1651074085269332974627337109424480897390829196, 7347184659725438781059363486666998787804726096),
      (6040731313854326288791710180844023728515724394, 0),
      (8925029190487937690671252032041793977083924046, 5648681548257230766713311126098956166074150168),
      (9632778782077659063037189950789536791190939557, 3418297925980398915500527734660131090789561312),
      (3774699722782184094951064592874817744385067575, 0),
      (866059767321425995997363153409720503605736817, 0),
      (6034710516908504248279198489306749844415623161, 2944613535578786099602618272111926698233744992),
      (2783387968890325240033394440316134974981884517, 0),
      (6828566883903501377399613010304177224855373332, 8875429188893639388589965562948284287963864165),
      (3560930707836330265985102451816786095842187996, 9120567378534272297108954661748247141673870599),
      (7623255434467899081680154243651606415249887151, 3385436123640993737254969913394880208731447849),
      (6377763701892702086064588130738439180071088264, 6712573846837160336811352012691213322862666108),
      (6777353078818097564794119929536530759750058104, 0),
      (1707673735361640502248130842852194496548482785, 0),
      (319708926506583550515578121452180867495234922, 9650170168919703114663065705557500071679670881),
      (2000099738386899244992530354293548749473046547, 6905832641968325485839813985641904366699055292),
      (905264472670378518923483018005784080225627620, 0),
      (1992803723033343949754481868172057016364450722, 0),
      (9800187488388602183298494152637302769647784530, 0),
      (1665246849151076177893466406767628737292719850, 974370173340128035415654689407277354108397035),
      (9838762166840901240436099037590986168238946055, 0),
      (2910024019374161170748248611421928736595066815, 0),
      (1193350095720321833809616066322332910315184464, 2194370845897931760365241492944224443455754898),
      (5874513321536513430067493625706432261674972427, 3335876365516950311590777304067773403858681292),
      (3675136809906648563039311543477238651583944919, 0),
      (6220317903688810032885550631768280602813860897, 0),
      (8488165323426796507703070407572544253596256623, 2962371022491424570167721451195996539953581673),
      (1121668237400553316743273400996844257110434945, 0),
      (112843507727103996532773505256927111716857227, 0),
      (9136726333294313783604437439855873072468276106, 0),
      (2827312495486349677260314101007313820729744506, 0),
      (914842773665596284037083593993918926208025837, 0),
      (3333209712751024238286409037526675135954216677, 6898590303804060467478826354195328330485681918),
      (6977071986756794849323683664130897040381641569, 0),
      (2166289752913855892378273652026371345008662000, 0),
      (5100166176857046512342937277604631912119419167, 0),
      (4841333908260408748508215027355752508927043738, 6289980497826574551654474733950989475161194793),
      (5410555706184407280815838372162066194050252443, 0),
      (18956705757796140386923436553070709877289031, 0),
      (2441209814887695268098699317006326993779898785, 3513028096557287095031157112144797933971548610),
      (3026549462455374135638345486750350331061615345, 0),
      (5504044217536716732250306179325471605884177992, 7017702068528445434024848611819202446624453696),
      (9259018462735167316909739053323285119302515414, 0),
      (8620943331051340150484736982420253156446428972, 4261507836817557429938686950773432346829998523),
      (5583035284234096682124827460043281697351180934, 3707145740723247915632095304143959608827121197),
      (5947578246946591306115454680678032236754185949, 8612912166801035662678218391486432849861944680),
      (3933007246125627716918254016317021499124811200, 6842574973545856113433421550498662828757530418),
      (2260129266246902685925508619874425987980249245, 1213093914444795411606777443010950795296624204),
      (9209407025788037077468479949936496012657833480, 5139283256097870433925002490690736613834734136),
      (1905067685330315227906592444469206644630268904, 3943959078756076776705314264201082170416442309),
      (8033493358678856235321395787570917014542494221, 0),
      (4810102627872665439536477596653012788103066640, 4411611584839169576545279138408559699344017810),
      (5456424875305392437374331507396057354788912852, 3014060558654649520788624315242827600855251206),
      (4804969304473460208020423669838960354007215767, 9802834078061448320122298716922602850060936904),
      (7064645137758491532620651415320487896214881223, 7090088464223678664618953858558734176442600816),
      (97605525875553601972231390731130795803317989, 5771282810040386225827562624953142910192898894),
      (2870369167608645354144818135311127752801819722, 1883277421458363012705222561274342102894088510),
      (6774272046993275519961464431570949079977958477, 0),
      (1920254912657019661582802627411759344147620728, 7753048388118668435223397704035417209558760509),
      (5046494563530135346941626672620056428221564231, 0),
      (9547154271220166027471244509785806106376046880, 9226151828190413851623918562826378435324681265),
      (8472451559672309709507894558952102370438387546, 0),
      (1852406122696987025123773616581737884902066198, 468875005769395729574408332105068213668837027),
      (2436397553512427930758021202626458858093889285, 454455368284435308047622834380480336493763355),
      (3564651905353775497573738648935176378148974645, 0),
      (3690764075260392211247040062336686516700084575, 0),
      (4434192780406612414749425637994023827002835856, 0),
      (9652599570804463615462999649303464267080421711, 0),
      (8793427651206715850544100947139563910812518003, 1873156847468222565086641694385094683080633720),
      (6482928952601276142976980709318277571353568601, 5264991364620859880354023316238604507923845129),
      (7212710481878713346315451961741524228843787701, 4035816372998173342732066629080466636767863908),
      (4526279802058716523718764252926810667991651303, 0),
      (417603478922281145227769032603579275211102943, 0),
      (9302852495437589615155686667532022219362824934, 0),
      (1454825578744737054825653359952003074427809772, 5693608399372694573386097790451090672394551916),
      (522636731641715129600428146376628099243007979, 0),
      (6721552589855410275058667084159622388081541978, 1789678997330432077175612545304654139916097529),
      (629764734438157026287193904130457508644446652, 0),
      (720626170221379384265397727277143677783756834, 0),
      (2713522623533268595383082871231198801321366408, 0),
      (1516056071604470264863730909605886696178791172, 0),
      (4905444147992636587931350499262589140047127656, 0),
      (5418246274128086808547807213209198698169693720, 4548350225428513207526849389444971727379500017),
      (9049280922329568009308093374898981092856044289, 0),
      (4255966490497975043016614246705158466854007673, 0),
      (1980496206977231086845689004034714935449627124, 3422868196108022868598168839120579520019525561),
      (8075012686987025954942587055213226684303642506, 0),
      (112321064363781140075991320678786149141006549, 440385132034243993922504893229339280404200841),
      (9052336442920385873477583016300028446964744690, 0),
      (8048118280907188790722236512869097618012571307, 2290467949097376197290267823542209425399033481),
      (8741791391590229855787816796422279336328439223, 4100923250838707794659575477293163234211991205),
      (6072573035035250469109099574598033234938636533, 4372794981544751138023012407041529425408732294),
      (7012074861771818271360998975284501071622435278, 0),
      (563276849613893270819087502700785618201844168, 3646093389791474207624298519774008028513859656),
      (7544272482345230445214325871980407903524544263, 0),
      (5016648091934192441557500777833979167633276382, 2689965239586606275076423100183828438828680725),
      (789301106489388983344439770065877736076970398, 0),
      (9099105552103532630615976818829744926067658972, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime72997634139862751019281384791167059372293233859057 : Nat.Prime 72997634139862751019281384791167059372293233859057 :=
  prime_of_curve_certificate_with_inverses (q := 188325857779557844229054252905916313506893)
    (by decide +kernel) prime188325857779557844229054252905916313506893 (by decide +kernel)
    0 34584244240451484072978673953429359880104535607197
    30950169028477831664634317656698419358444348000164 51361169822269191994802445157559022246100313020700
    [
      (5374196843850106408139760105324676589016199898132, 0),
      (9612288207371781420343358604872664568603578017740, 0),
      (69459260302807947167368525123116962507596260144687, 55514819796409412704617504696686994156635943774618),
      (69268466459236786906404500110857496767246446383139, 62948822410756841412291145671172643208580577831195),
      (55614846697627261043480836806395802329291117722365, 0),
      (6529241284942026515179791668339407083403516799470, 0),
      (12222534572619607128243177606812631921847720892394, 40770939795165034172278284658938674211624667224458),
      (65975461577750793563090821110653829021356965485868, 0),
      (20557801589190594435550896569455724961578467421521, 0),
      (29457020013053285244218581126350085318230028921915, 0),
      (63758942918382588435579501742727961634927659575272, 28399823010320141118670241693264598527176934621248),
      (70102164219891443115000726138494724376324144284816, 0),
      (12801155950351777577119181960072404289195984105360, 58707522417309821119045814079726738537001092457459),
      (57278784531278885405383126490207987905020949996409, 0),
      (19437916004982635005503508394200249639660748999949, 0),
      (2582547355316088995992680163086646886717929008094, 0),
      (22923326434280022019802964702405862794905299949390, 0),
      (55959756200452476525138209218173536819233280312203, 30206776850907793825739334013914131933640050163460),
      (15596390024745034118577961844712094017239202371530, 61936873104907234738320059956473054763687615074015),
      (25685169651520197171672608841957909178636780579304, 53093396069286109148951157777960362274791938715041),
      (997852375633052694886405902567076286020256447383, 0),
      (45947194964518423180306937805366725954416290506374, 45691932415929493327990910100565015874167571708140),
      (23339680248708383568167572279855780878941895843272, 0),
      (59761291658354441351320286163374434294433036641369, 36541490896002724218245260011500008330762158818185),
      (20815641289624662524911506162476670337877642329244, 52916102119476396355110433176010280712866117524800),
      (9918568705760889043577690281420152746949636873295, 46829127605369313556602243695955411473555527735634),
      (58270795216187466898508913216728581422527532115508, 37844650477479927391658336663240210474633265260397),
      (14451176929134239623359626265077276061347468499437, 32653001558535938286956346739199834010732719127328),
      (48266708259111852699565544473722638503729074303790, 0),
      (25290068758560177981615071559811237106979142896865, 0),
      (65947032033357972450403680890483260903732052618743, 0),
      (10177644072005149998605075064978137381682594439791, 0),
      (45499186060337364728928688467612985902845554688249, 49937053134090760340789806985657380002939164780533),
      (27200774419119387909204004335307058992562771365857, 48411735623924420611994950315802342678023509184825),
      (54940719367436385204765898608856224528437411357305, 0),
      (70046941074777220514157855346221635890008830655828, 57175215790247131324507636963956240671772927175814),
      (62636005071794509075408402063198843324436781778734, 0),
      (43041711889115707818932235975869766826656332887470, 0),
      (71815551043809321280450628794563392696028515488954, 0),
      (45761788793153958541227705765320214102733141885781, 0),
      (40118127954101849014753854156402191148299270809167, 0),
      (71118475420733249358247836327035549227495233658519, 44356535119873900294197958264181773348397970840975),
      (26786539594475080654292538224033573289479775351676, 0),
      (48538372263249770953477953302158849468799501177552, 0),
      (48768948836342138783077661899223532150906296248219, 20608190601349003469817075080939608647316336654421),
      (63341772315978999642128335098568503218800635440261, 0),
      (55262738950182629391868328424535633410695588500409, 59975952572249684540749832892828931029357475002201),
      (42148200668228410644149147748218062672438185725892, 0),
      (2648472742300235671679943112859456396341813188017, 0),
      (1598294169314366940096821640986893513338444484359, 30848957073219142361431586447028617627768276312636),
      (40467658463873782441975046633903020741567133700865, 0),
      (42400861976419301889699557066366466844304403218118, 53556531873780678971219553359853032807098761748907),
      (944802551417590090862533350451946968987181101988, 0),
      (27359034136274128575387747378634348231315136381404, 0),
      (53852919679706785275488949011339260217168410582254, 5366753098810499757691204857620827029729466113452),
      (44142952116672701536404872459921438940461081827178, 0),
      (34324100800306308607565519049389635969644167820457, 42040525719327491366525442016190293259580022011206),
      (9701223704195509224792374956969367042981149557862, 23887981525113098340414695486033285306151820281272),
      (61182409688032539790942534440963437038980928207382, 52637969519046202830309747489207189255582021714321),
      (5430039163868242392126274614904150994969596472179, 0),
      (11240018793208425473322217631826764618185018210895, 0),
      (54378210738104881033227168506594035635272886394799, 0),
      (69903946977510636760746716691317697760572606108716, 0),
      (2570127686848220134572255451267515366640098818896, 5562227340842815596888889145604180628621976988167),
      (4715569326366682291199700509870925523186412868148, 0),
      (52501496262316593168990633141410059771994806923810, 14365924137702548204803884492383284143312012312532),
      (57739980004962506882352108016664120216634553936864, 38914359118857099668526835413264302776013232621100),
      (66490076873818108828749651635957882546824953721940, 68059591384858171046329425938658051849234289282892),
      (34176491693690334136244501941632749853195127836146, 8521709213752174110243162043442692836382407851050),
      (2328561200615461279244236732974002738200617148792, 71631683772323144478869335611755073965108273609009),
      (56319684495052611470566905977921484994590955072610, 0),
      (22093592354474520421408168192114312149908053987729, 4951127274188830730311768813430466591897143653141),
      (40845629328944053139545608136254784497234665719181, 0),
      (34938277352064840441015293454250882487622846139115, 0),
      (28060580187170940590907777037336614768521113202936, 49751698918548936100026907346230277855062535500506),
      (70183475544436921385130693461675188849420359718497, 51272826296704386277398104441817723302525614311061),
      (15810056114185783062530043187607091374645223568993, 0),
      (36237215022524338726983932860286346542900243636353, 7823131804856127440232844347568496569915732385069),
      (65663250715122375620517418500879987957005345054015, 44389962667918352925615151754190173976198648709222),
      (54687592993401611429065560634106347967798935467433, 62264905724350447103208918385947768752438557107464),
      (50990798637983232590391079458999146087564484318390, 7042614729332999282338063821148754251940627163002),
      (3743596477667398121200924312615336562038075876498, 0),
      (55270204326773169433486908946054587427418759296505, 67548900048937209724020783774414064142701628351990),
      (50311595009785235791328365452999440456451840725495, 0),
      (31899044317701580866266002858115224682102822102472, 0),
      (5022713235802477965571137497720421282212339927188, 2622698436445334735629593582313377309964681805301),
      (54329600138718550836432960586441676449565369860272, 0),
      (9777895138738086969062767634621027096553205699749, 18659788429545233173606473436703704135161123538272),
      (57492421281152843165106378363614750096308555555176, 0),
      (36973483244849895109662218582092297525167655213223, 28767746634084829306764616732513771382159243842436),
      (46533926328492754887994033271680590814243937938164, 34697185204219205043223087282336345254521599807038),
      (34826878997448818800370595475904812880802045964290, 0),
      (28028758602872639043513710268976647556741030286351, 50757282072905340936806826180815174547140315926086),
      (47415741109838623173670014577361451158113083691395, 0),
      (72015757678859560801411223687940101833656951506293, 0),
      (5285516881458321283746036063499365413380443630684, 0),
      (52699553333754067681704891698919083558446995315878, 0),
      (2629602742246434668623623392123464233283121047391, 0),
      (16851957544446502575743213259485956259710176671000, 0),
      (59694966772233692153486107516369819620937349056761, 34669223512704635099234550036145283685607995575178),
      (29757203252531824384023299447275759377567488518496, 0),
      (39147081406369728374651364257743925234217988486834, 0),
      (62096769761362357744654120254217330460884268197503, 4000512127409937890878298809435219842556361536120),
      (21838160216470470228374752310825030944205228565775, 0),
      (6131993485245356938527137391055028979843351333699, 58110072119291606543783314655743954967453693793636),
      (62391296890927979202136599385995340790324858301509, 0),
      (25658479855514866379725311851829166753704199948191, 0),
      (8576612140934731748584061608653932706659058431930, 0),
      (60777261555601678876694418839530432610827556540248, 0),
      (35694398615757268587893186212196894085736991270409, 3506648540965320092555836065690171391319425226115),
      (46373293822149270795715104233479169891545149663502, 62956982470637800210835830985023177411274711522586),
      (37186288835309305418184779411000742720655415638457, 36940416258525862145153771344454463351029881750292),
      (30758628452078430006392766222649011741060161257085, 0),
      (55399036871342239283603654550643258018129535216292, 0),
      (6420576855499178284523521226610507433706553807303, 0),
      (17066822818448234679664511623457346137941029832332, 0),
      (35414618243260284466558400215574714086723615216440, 0),
      (38767102494487858620842175164274520782707785226969, 63252390887207047057609860016576763914842915482071),
      (63100595277554099530336095858561125947246755458890, 0),
      (33490973523516443232001220582292169817552889641784, 35313905231384734708033689510574169700546035426772),
      (64648967043871066859371983122012502309303335747265, 0),
      (439109997425166998925972270428950953320228670366, 0),
      (16498848750188836557195419073742825823189491092011, 0),
      (29506436248859218604763260785237724701647230412744, 0),
      (35921095743985329131983519568599835626242020281074, 41617706423463284280207000564721187915355699091020),
      (1424172663914531859402799371453988110392723766427, 50839577065580437056113282566529406587036674538089),
      (36274905718994343685987785858936452295269351244039, 12224468575945724092053497889175767092697243975471),
      (23418665932242380990568496811719460689646951247346, 0),
      (46891230700002432522297943981931782525398124770172, 41282132129755560225328077902035500056732498057793),
      (23696388786733600790054319779125221761298756060544, 0),
      (51763913966074936380399468794605762295267186725210, 0),
      (48292622334630148053560211085028931059734326709794, 42899181407561705453349778863647839423112326429349),
      (43775393491109429343101661118967816924630619339059, 0),
      (25001246284716225867037910673953642587688222300147, 41508265539654019053980793828854093703636492597515),
      (1675899045008708846195527925005129605426493101757, 0),
      (21942403029161027664970440964819096604038515248735, 0),
      (33194336032805961215787134178307531053381196412911, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime845312603339610656803278435881714547531155648087880061 : Nat.Prime 845312603339610656803278435881714547531155648087880061 :=
  primeOfLucas 845312603339610656803278435881714547531155648087880061 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨193, prime193⟩,
    ⟨72997634139862751019281384791167059372293233859057, prime72997634139862751019281384791167059372293233859057⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime973739113218423465059069861407783551429056587290970507 : Nat.Prime 973739113218423465059069861407783551429056587290970507 :=
  prime_of_curve_certificate_with_inverses (q := 6964959280539690240489588576268990996917852559)
    (by decide +kernel) prime6964959280539690240489588576268990996917852559 (by decide +kernel)
    0 973739113218423465059069861407783551429056587290970506
    843858333238149803431804518971021517706228047339097366 125769893897950001033773941744105480488150937351085350
    [
      (339863659038060637825494961295723030668949486244168222, 0),
      (793973270546373300898325045087283796100805536962474512, 746492287958483076549934809110804886894759510170779809),
      (573238568612584132184744981756646822791650080443058380, 526844542814903721314788409369352777080994107123082811),
      (195049696919684006757091018140902975801856052267861163, 145556862464304065352441701850327085125454181192785805),
      (627131562784057660112806295043501686755681524404567064, 0),
      (363872661179126352127987274109476273013724084279964557, 0),
      (164960248928026459167514625007245473730129084335228805, 0),
      (77324885190647047862044872851625745003549637581551975, 485881635854694360916190050355188850921904414568105532),
      (346138884189632992044779598324468437183978512187247126, 157561817564553553288391038301593320177935746090206184),
      (771907526577549132691992186952947079788337576251954421, 0),
      (425449410556109818134952000522464811021191386718427880, 0),
      (840586110870912836512784052939777085147979408806289436, 198578372819822755176559539761677637612298879959082661),
      (548762612383846074055232191549646697772257295935353317, 513328288700919357318209472689522288605797221402744686),
      (20852631665282055792805642346181567833484087326376632, 0),
      (269392143670510288941968162164456302656619441676695793, 0),
      (771028733399778008569596943284376168302380783036487225, 0),
      (780389930666090482298541314648900014780149796301864962, 45166124369935265036649388424674325000273585121204772),
      (875261309900460581874615599024725994888705220414947444, 0),
      (332316756128794182548404503542889476920225693773091079, 0),
      (875983108643341621442897653484743057238457700684889238, 0),
      (283120245669092914392769028941558362917407092385512935, 280255512834730163862398539414325667786468199149658972),
      (641159515412773864940218726775048887950476482955191189, 0),
      (926554930510181243584076884585313644123702355279683768, 0),
      (159810538010900018270972316563629782157912393718090109, 145091740496694356741059029364593604071892546745493190),
      (73160969466003563532505547581864891201370455512936962, 0),
      (812628002939213509745901245979207815353907070750475245, 0),
      (218075177261172701241792884292465078366100485012904672, 457733660668230908987370000602788786870483598100201632),
      (106408569923043289729913824635074498627149290531420525, 0),
      (424461829714930322407171174681597534366099242692254917, 565874969697643763999115670191648294026790959926366375),
      (452467158768948564486122466207270373930867753564418260, 55921611488539979042092176506157415015022889903526553),
      (754114515093917894905037546636033795888923316962908357, 499812992200211719983222477605634775247693756655439710),
      (7993338118621777658505110070231376901498923628288639, 0),
      (971408085172161468247694446545678081763556513739503464, 815706766883796868572170606166296499339028291895568366),
      (391302528962953958400025457250412934416459681414783517, 378119005828135690813385104519442591667601288408492834),
      (865792561022444568065393787559890503810527713556861421, 474102554952661590999073686464444994118749018495331577),
      (365502953659701217264624760738070069087046237696484050, 0),
      (398812544510284781404657472855710711990697321713633577, 0),
      (688924129464985204754025385404932371877797063140550790, 0),
      (509306970576255761056339593269904243116293704676026142, 0),
      (618939766111671229429391941143970871751755500179635699, 0),
      (341870314360264470614273610061849454578153981696735428, 0),
      (689879045311255155547284527888257641117270735903375628, 614226671196789085674904535620951716374376168818580946),
      (438716188902963850727793817963214615296411876444555684, 0),
      (318614386258431922566058525439891351813627044972168658, 901135826943836086745920906389313560491418424895244558),
      (883923171008362160878072460745409245638493004158739913, 0),
      (90675742512185850759119033730238991043704368375070774, 0),
      (68769141301003408656865912192148522753615042992770407, 731900890535395300658313388078431406316087253387314064),
      (833499912954974605978397902535425417446957538519201821, 79504007197736825985229293636627792369082780245376357),
      (608493649254472477792394669233903268424085620520268760, 0),
      (65854976299751505943218905215616885378119118640994257, 902045460111363342709717510412936586300590223484082454),
      (843479039146846930838646445614444754787884303869640898, 242982625157087172013495276261128369344895521918791032),
      (680994530892117276873967441296556856547170174745389665, 0),
      (279911402246999049012801713057419264599129500745060456, 435494179365621725057452871622182725183985345798436138),
      (446396026000941639866242700431329510910479939459008667, 36156377357798669738946977278390248300682993780764812),
      (579893971203164731433404820283548923566266141382598400, 75056497025478286930626539708951641583871432359840551),
      (77326051604108854916757814267582810317140489997182446, 139274783230913458240337727637909263230900118489225740),
      (23435788089819568870182719455504770738691661534588862, 0),
      (966502693285596853994361713565141174221131659369240231, 331820942014930333304845491685389038512288045316976598),
      (709935263954124750463713241116012111797934821759489484, 0),
      (630101378204478683748543332855872090627497797684995324, 188951452434621027224456791468762068012645565415150573),
      (511662361648879483069562782091383890538726601818688520, 804378067068522610193140627202432046735172823180480333),
      (860473195007827570931242696446122082778879975102528861, 0),
      (817772643677902535492690667207729331548534791498431272, 405558606059302613822680840485867439934335015449820728),
      (210024965573665152925002946485468420460488748024981885, 43234866443667553574870525940657654807629631037018513),
      (68140879320159813479979807992637010511505005452150582, 0),
      (390522808230791771471566516258322231915459718832983226, 0),
      (231214249910528720606733749446661776528078709022344579, 491018414493415346294773412913634215554740673140369790),
      (813694057719762531089637498496002732828194822786328931, 354603009066910000644558931925007079305166317450615648),
      (812677966079984911294285001112433963457696866018707293, 0),
      (869727123512817961877289537850422827341159173104351974, 390135734010137520984026609457857196752243224554671377),
      (503387987131365447488825951712661184909112311707034707, 150738484981514136848771254037772464607267225077571600),
      (958000966812733919855930939986375343747402549083685259, 0),
      (388132391274241528579049877760743283779617921953815488, 0),
      (29635227636372956916985268445474710145646197286122444, 201810673594720327922305394727818215140311704332471928),
      (730965717491395685928215602326694448050070413849805892, 0),
      (107226792212983572718718154161619439185244498829804886, 0),
      (301148390749398293231554079768159715686242609722357164, 0),
      (141530629202517261351113736482178137785362368670917941, 0),
      (457102243745137703568925303768077529257717881224137393, 0),
      (466658967656588844168389722660167642022249435936458693, 237574818967870566286426789896714358704602644981757864),
      (343081850069961652799002908345404562044387018625047421, 291579225761847152361984007850805867132840768288706861),
      (482484248438227175915452935330963532109115351100336498, 0),
      (277667922202340260573962544389323320231967927438495646, 298902246130288748109102082908639723423299180147331830),
      (768376063875169636407870670513572300436630238762861298, 0),
      (156409040420141241148891094558110529232488446552567717, 0),
      (282937377382639677389301212883779646402909718340888538, 0),
      (489663963555586475923469762383959214817544526477792324, 0),
      (930874953230437069406828236686933631531281722482530980, 0),
      (145893854564294512751709416733461235606032349274368434, 0),
      (400461703865457012899064927055326465654428839456571960, 372304233027153072044731772484044823361650584282557544),
      (381710235994718890293998983630645416204223932846148924, 0),
      (18848209916738342985081701660494532582033798800088271, 0),
      (775845590192683713603742388543518447670926507950868758, 0),
      (784623393291803892789729396222368489480574863406629660, 0),
      (88311530185787440159653244902311527086619487127068679, 0),
      (250070450897569944157372388344160228395060853349876119, 209811759566109163532851500724221223398259062902280233),
      (256510168896981868731005303536998345041272512242953773, 0),
      (544731965897084450043565162362125450532340789390144544, 713787051060376831775007124942797366574148216079322496),
      (881265646676155224991192146570228359018024407249706404, 0),
      (870126447582441252765031296091813837909867881017519930, 0),
      (333342563136939120518784569733574470846326521451135587, 475894045938221469087916116160947167218126748203186697),
      (425723445631255620411109125004854571637415711921088234, 859380680663301234543759388876882233595738271959758894),
      (175582527020592791160781020011841330087397595601567456, 0),
      (31314349154188672856162107787448446272275638460421363, 146207947692586263979280591293604977710538394588160109),
      (793496681045265885594790493387923996679908137868022850, 0),
      (410549521963592162786873841620990413950795481219235015, 108270714450392630055750019046642623762798079153980284),
      (872308629266305244948690155731933645403971665332217379, 0),
      (789504718063306645253684030857416502736184583495018667, 512110907772482050559866592107503831653653091036906083),
      (736232328507023234319700962865017309367838973183461892, 0),
      (827371006412526240851598900461435117983235589672611301, 152188314880753036424101367614702549516917671766262916),
      (66478748505030774218660143513002040994617469311940323, 904863060934139853377367615505712827868852979290354439),
      (91812662794145196324907150424101031916376388511263387, 130325590238974026388499051936410243598158125075230295),
      (375302703707335955852444492833795781651538485540470947, 0),
      (182932922927355132064174666281056253959442451164729082, 935005129856809154442520339082254746932818623226500292),
      (271928273741128005357937847664390964587099926536773401, 626676792408079872081756479010023523445706763367319943),
      (257096946086838621658368724766513754199747012240981746, 814703896147891774484301239587165627121375815411119523),
      (491665892201190976565531815067395054889291633709241333, 0),
      (40088553823415287185838508138802482387524498158674736, 0),
      (949356275236094760067113232346920349818634197065522166, 85659143648100069669513351486667630201729268372294556),
      (952723121755191593784607209446582852370131151084567713, 0),
      (428762779479998120344457352651060695311938078373757233, 0),
      (475917990772659055205824507892259664861348532772119079, 0),
      (234396542726978645821764662297427782179270452293272576, 0),
      (619242091985428082052988437112725508696105467185878294, 556147061656117044928892138193304737700389474197583306),
      (482779698675816543409287657335808771419282352131187100, 58357977156774202858086011558169681532760658856106880),
      (163197911046558232026148427578838726183157050620297187, 711784902648830715584601193467667985637946403145302076),
      (569418419830409012389579221464265159375487483933932302, 0),
      (759212054039931576034990847720859497938308322911810617, 18131617876830433191165102864309822652611097415271711),
      (84996762792400203116935558859967797374395814876055854, 931317840441208103982977161729733144117377804786212290),
      (322258166719562454467829241189971326578389100880795670, 711470967032610717562620742028558534900206117441571452),
      (212108943546455220352824808249006060678851314697092432, 215014721170365638246040662627920435267706551458787485),
      (299912425250691631663516365094844913797781677147806787, 615097943016901134434872395145769382177401873936897726),
      (375102714294488863548251688527331385631637943429382296, 0),
      (440515428738245303029456672045230908215864398142961805, 0),
      (358527154985070635163424841436173397698016733247936122, 251549255754489253741839498463095638814242745409638866),
      (236773602623565933103877622123383907685286383265375227, 414790057990281537128096263457469327178299983731233215),
      (407571619847879999583544259746526219966417065633086785, 865642299174675929520335870859237522564990809755830466),
      (233581236432311226197747131849975545051918339160728552, 0),
      (734908058104350009618292924867102108474287956961918387, 0),
      (600720958765155753457082869415661379824513748006257428, 0),
      (790751517447467916817997164950323994688412378777910705, 908028209660752085482925699014632283459856543533976591),
      (858664926653959066596269246042131105783726992330360212, 0),
      (23968399919452453681090376925078840730454350493316176, 378992731708867694105632277707781029867442161152989228),
      (523950151447097355531418911194568861084830255351059597, 0),
      (335423979922836740147500792066969609882316277756859556, 0),
      (445357441911654788979900103460289290271468829495651701, 0),
      (655923445140465048622504405629681436535849430100829955, 0),
      (512311349841679948864644317954996911256784142133814594, 352618150109110846617280436460311293207021653681431745),
      (45689830401618529313585345208010027649584871863982015, 40687610996360510030410319316309271353189149455825095),
      (97601444895353977558400288602774563490467295524217084, 964440303258375547522169336768991645859377785532004313),
      (202788665838636206888651313192775885221268524192305720, 0),
      (212714516467410953679892582364759905411621379829093014, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5842434679310540790354419163614705667905902018261225573 : Nat.Prime 5842434679310540790354419163614705667905902018261225573 :=
  prime_of_curve_certificate_with_inverses (q := 973739113218423465059069861407783551429056587290970507)
    (by decide +kernel) prime973739113218423465059069861407783551429056587290970507 (by decide +kernel)
    2206469716568808509916559793829323836067417728013041462 4420895477377481458524495960516296849969710876425582140
    1243658197539391761545478692765378966506331891467855352 3846033987072587897917155688171586460502493131343033719
    [
      (4035487048554955935721415998952322836878651095723065959, 0),
      (5678415637167736878122876115779997858412733462840679843, 1848821305928196461298256748327867733998190773232898629),
      (1496793110951530641371117991493671432814035947691840074, 0),
      (5316926120134539336811164186708734469150514821236818652, 1519360189054185817714848468890031684127450800101741445),
      (2846852060570657156553981576044455448418428238027688064, 0),
      (110730457512457043440131405159637888150851468586134347, 0),
      (1618051904810040991620556808053687371249005087051213182, 0),
      (637190756463192949873216085443610910390611558649213787, 1077505021637672120857006972926615664295961729185122295),
      (2779067903363016933921026112769155893864191729127685240, 1372801173888480617613212496058716735000093618922931713),
      (2900810438397423470240929656188630168352129197227270134, 0),
      (4324031555148733876518519200869692941558528925810504561, 0),
      (518428663971279816113658552839675678200946240756206142, 5348181217060037433752437792014907574544986520635478767),
      (4965404659517086641614436721087912724110608689127270897, 0),
      (5177117517959555452708212358041095754042985222894149216, 0),
      (2002810098146822239980564893350469871241501297013836271, 0),
      (1803163444280630225537070219246524177430727719924738574, 0),
      (2274112676742744879010217160045232971521318287252506360, 2053735568899405686412294783741244142377354944018281009),
      (2974276249434832486910319435259064937298753842555220411, 0),
      (1193978533831578059688668797059288797061674316492533238, 0),
      (888649552293658518546666093095360391616873180250950523, 0),
      (2683018018279228254981139617676174806784213613789653105, 0),
      (2082866892386224615107887890315605271245018521776972808, 2949246184098201688746131550305030745941640538167590666),
      (220282958315058177816610614265263667160060911557494162, 0),
      (3282834223606386853599041750263690941012014494429904297, 2871813817607089000523135204206903830078633669643050829),
      (4738237442819081133799451536829616413546694971278192072, 0),
      (2465357327281241389950858434641332466337514547821755658, 0),
      (2173959181513547721236658638387135308287294544680576898, 2211226567415911777889338646262736311150311327330954364),
      (381464272812335067314239995051244464297627509559400570, 0),
      (2566529155866465116254634896035402805789577975733113959, 3511261920466589732814245533853609762117348171823219163),
      (520906883855696342565818680904794002113853849727655009, 0),
      (5781126351780972386725439172215354561418902011895552879, 0),
      (1772954101254846332062593023596336121924632879296850538, 0),
      (953676286522130741192954575291081448459512101480571826, 932328455224017201923545418667188680658257636308457860),
      (2478358392546312858888847799254890342016671655215039071, 1736489948311392036713585580735745443495449571235552338),
      (2227939692434099114263857677730187445125621562114714963, 2322343822079618937092643906284913024702499256155462284),
      (2116742008753412659347719721465228448398507213016256885, 0),
      (4476311562839679379535261143888134517300057422120463700, 5065571517919741926711114582173943954621202670473479351),
      (1365231186847868027569429863783717859126291782506549374, 396186507610994600357293744589262137891608738548302284),
      (4599317937316479341264363319747984547669031519576217302, 0),
      (2348768799134215095669055505705190147988484032815686004, 0),
      (2667950861921494723524098971035285548105282540163329005, 2325789282636939286257332373801041987029842602426190342),
      (444830592187898811014192284088985928702965450409511655, 0),
      (2682851803042628486041461773433925457319752305441066966, 5129189690471965977755991509447709745593715399761419553),
      (562482141491571492978594500758890106296149798968875842, 0),
      (2998813218256190191486473260133269639987286870777822533, 0),
      (4082894647275747700783917486098368979990047529753919138, 5027501293018895434555972000381752874362630446499308162),
      (2054319517119802484356072686267634176064238321630461724, 1000498090737835759408970137365835436287628951403141916),
      (213581969924847754969089197990824788659614611338392158, 4913554149543841938107602710931954370902977010917911799),
      (1994947373314037756027406908915156130370978964709352701, 0),
      (2435936611418114363623857648755296254634107122390705421, 0),
      (5163005141180819215169895365879133353445849694004328334, 0),
      (4296803905842273357132803543222746322204638820311289729, 0),
      (2151259280473356905507352447405876871234065534482047143, 0),
      (1480127148224590608362860559633160718161885302546162777, 4303191687480697461656936213322324975850792338391822619),
      (5136194359285735405237284424619909129082037408594314438, 0),
      (2590125005569141040513162155230387977259962703021167746, 2892165299726080351337713294719826145732588141019826128),
      (3981298475205240941294005140216501992138742008283978754, 0),
      (2267445580605305318180591550628687688209629743399478030, 3596574598015120312411487671515305897067919132539643793),
      (1678365542485822405565270410893435607517430380518396632, 0),
      (915612515446025501783128202911829716831167819031650558, 482282351362845874494033722643619073670912193159982111),
      (3859426943387850451869194526271170277342148851603453938, 0),
      (3697562935796310824928310494582025175811537849043676893, 0),
      (1925506186466959615215995256363003416097371406242078129, 0),
      (5229292577060782672154498234484275325909161722614246901, 3383034940972719900717908957013557536528108550196940120),
      (59023469948337706859078810613510828440931157646097376, 0),
      (584020621827785286864541965495395892037153261482593559, 1204984641009258156289742481259363151384378113248198208),
      (2295309311426799963557683596772600820031428410895040124, 0),
      (2773694445057024621886346280161753454995567962419606828, 0),
      (463581494155339308360241433890372822322894612757594029, 3868620606274686437272070440652350901478128364088457404),
      (520374296539429649673334449497526133222776961602750271, 0),
      (4334542877677548412205027195502898819721398874943857550, 0),
      (4892789505380442410588756359187526407028989542740412453, 0),
      (4946744859412126134927890617993198337789269113666590809, 3219045436650073283958221464335534007081557202278976559),
      (1379679174166752104295167391584458111265811332912586800, 1432849681284203301434210338227488758777979302325986036),
      (1118529294436668767504508835131706824176876018478834604, 222636186939825746594032374094365059640187110018700288),
      (2271470749169215246971172009834642447919292949802471062, 0),
      (3727900929650178688609804905850399667524080283538072978, 5176681826509066788417796556183872181173341503663542809),
      (1699759012679109466226448770237862588977755741283723803, 2207939987321727705889240638112009036573944777079540460),
      (1446067737466354328946092312954962781850092742689600362, 0),
      (5263464960489178894469963132035486362393253908872752726, 1473710827043637081612848479656645359888731375368992228),
      (2867160339273184791749886623114841446691320857005746996, 3783462135678765002774931759813147738754521173198726515),
      (2563763403179882411776066191453579777303007340938209340, 0),
      (4864174860061147851548529272255980497878659057132302334, 656276716536350443536869032885282284017529265232989608),
      (4636487328479481090740814930323383669893067213757792225, 0),
      (4962322511480758622025221191465980658681597218606267633, 4805329807654387447532579737691420345469318581548913386),
      (3112749729367290917465293415456921218566227312018788773, 176826377148262898203933691598431795398158561628505316),
      (5032888369500327977543636282108572469452209325714079806, 1796942123787656762680294247832771660049506809329131105),
      (5130259151188634813101544964235005585500653861159707651, 478121622865131115562378897433425246816419388687532377),
      (4305756073239691733316650443002170329787614902692354683, 0),
      (981179169889800865744100297580959841185853844786857801, 0),
      (2561500669502048510331461714261301311556898521773166596, 0),
      (4348016676054474801404466174395026719729209082676505664, 0),
      (4769532536354721294927246365884509741739405823175762123, 377422537628262004211782475606060762513096577164394204),
      (414235937609545323194552090556735165362632026314078259, 0),
      (2097193633044282782412536146624624831582864922745986602, 0),
      (1095265302799233604898480231787644663007644527661257819, 0),
      (1286897511471141471514269406220580165820167152065468950, 2305527695564904060706199320984621809880734989253824173),
      (3225333546048497105511000664140879487578431649529688481, 0),
      (2871613811956893540376577320319698938913598431762008040, 0),
      (2077818101008552127203210304085767902796014879446776047, 0),
      (3854505682657182153985546350152966915309840997768257532, 1183550958939148472698449731916582944704192250643448654),
      (1586988846637447106537955358419089957465834398573195763, 0),
      (1779930551150996278147270477730620250518741548841578891, 0),
      (3168834759356894232278360725036312890807672845700039359, 5616251279366343630451858762164090708469466470112321095),
      (5526324459961779676224451700758663065786365889408890327, 3672644375559010366332846764910083518905488642896549801),
      (2358100186280534732183263316698440921994628593466123832, 2413360127284507234856868078218856980720926783533879101),
      (3331918656825428576840615123128684666474439880406193913, 596383388910186023453037903535727389317524778257893000),
      (466567239425299271998568919098509444036093090341440997, 2883006507700507959880751447840975009991428505606461971),
      (397514173738202846300045825922056488908445441422507370, 0),
      (1336856623584233493606033019564729209853548166945728274, 0),
      (2437432376475211321734596524163846766431249401549441455, 0),
      (3379726951051959953838384120269626586400228251778193720, 0),
      (5398914561145133234242316850807196462380615842756191256, 5141512892698342325870603532463780496845962513327323263),
      (653546841564614806540802800482759084031322405273649099, 4068535573335003897366350614212762181270026207411285202),
      (938948955817433486121319360500563398553390917854422253, 3385531867986303071499845863827715279001108070081898),
      (5501146989565463377070022188804713298344264722824982824, 4931178807255756644556218496236850733631834410113752145),
      (4632434607994711802198085056255446625134389062645395640, 0),
      (1598331067605548113021417466544471123644737810833763426, 0),
      (2243820032781628864721786043253137997449684371846933055, 0),
      (3981935138148217977736695594888560476430657877244891067, 0),
      (4675996790447107965989751786579023837820704424746831933, 2366244364808456751405333375412426389914586406008866687),
      (21577842490498432820171256501662052787525563181625608, 0),
      (2153826137429005833182557054099251731493254863614477787, 3135614860317663857781716306400904276718007333319687694),
      (528198445076252868427544804018630948921688959450540160, 0),
      (3263317452302679204470960586393032474077231320394869078, 0),
      (2058108234447713050578907510698474807649840520348047525, 0),
      (1753155922578609772299265737041607663451166374632821681, 0),
      (5254328040228581380736610375816099665461709825924575208, 1328000594830798401124192822252147301660614315946233421),
      (849944032857828079335821465190443589645428011565176001, 4293625372525151342667145654473592271157167487124042052),
      (1006788412359072999847473420844645878401529260646956128, 0),
      (840615910976721428583269921596644721036741627853965276, 0),
      (4926793219611966581503198862913406104662429814157228138, 3156232240530902709685953450649314602316935153747385796),
      (3127075947830045616319790793477224840791432982988569152, 0),
      (2019825146226105915929976573204906441958036225178575034, 0),
      (402725373673499705434061905069751473338372991916977043, 0),
      (4219324577092578219953874845149462755998128520742104392, 0),
      (4598418327700000370315171388574946909710624527307050334, 4294570299604096372564048304950958748851176147489803198),
      (286118545225963689404702934979096673592811479948537307, 0),
      (2516330193214170591343111694173371034401066578883891804, 0),
      (5538181275138573647214372335269944358256814322322035454, 0),
      (5117000058670335128330242079924475493650146912410921988, 1953068263308853310330912486255007990748534989139529215),
      (5355769967047734376426833594136205274194541571440553442, 5370643264673709302019343590057725751402202431474903746),
      (1128569962759333429584233399703421827390921573101149726, 0),
      (1784998186048742051297416802363263083464016885611176125, 0),
      (4903886883372949091295163265155401676131308574693888599, 0),
      (3767764150991829132194647980717311941801018385632780690, 0),
      (644243721870067384442796728018752970631670544682839566, 0),
      (2688205530504663984657029036758331565873685372639863864, 0),
      (2633912886161140853240255282082182087241066877228651206, 0),
      (373132573438352421193932254772097413239769136933522294, 0),
      (4579027457858817568878348650492436167885702822373849283, 0),
      (1723167455615837433989126346430445798448903106906792645, 4704063942510260201262928924476247808554950016348438498),
      (2091496747288143316399181349852768239729883350203291337, 0),
      (3270116797401602556215910561666388051343247431180977199, 5005880793903180514787248092827607643473357364000915159),
      (2250148842941067232280405284028337329684534445496198870, 3998046916462762268141512026371769113952882474100119734),
      (4409199908089592823638762631612999114739037834365583058, 0),
      (1674643228252963024014167663247398188364426121846085764, 4845841086664459605367454775847350379665693182765335748),
      (2204989878153642455798161719205282825492666431529202557, 0),
      (720787552930885465217991978617574662641995151973686006, 1459475392173029569220347295038614452620555729612988436),
      (3109870459148817167923872746468857060504285242547826463, 0),
      (5671806311640245197737880020865125131222239097964647737, 4466889364253500562990783947257793231170627811261924109),
      (3337252145370346385378132152007017142733431385657755030, 4313911388427865393358097469798700790548725603802194595),
      (2153769111871126626093802908432268976161003011925859358, 0),
      (1751030870232916593130548156714769200666858236649660032, 0),
      (1564535215607466176885803394319453564529325106688526595, 641274533294704919685717245183193117317432606972159403),
      (2409853596611659042144779661542459707890620255461836966, 0),
      (1719814777432872078982352776019788871134014544601226745, 0),
      (3581517726150442562792604411408100785742634619299338817, 3714895821747279638401051225799954070275160373763327204),
      (490156794831287118083811220254525172802600424548566150, 0),
      (1063077547841929378541607581011731191621555709984294896, 3093247865570892847504971715307047436363972268135039794),
      (1496721562681101751746325412121323669998871225205163289, 0),
      (3494842205710844652224916320772188898225489306220589525, 3242632216446859226784151467500799747025962463944964772),
      (359572590643687265934428782105655752020315113587643647, 0),
      (5800032041920905041094399993577014470545576182818496879, 2319505684049837589002494229432122703164606656155736220),
      (745143813064250610189380796723235233648535677670072671, 0),
      (2211235904621757599676440908662044469664997166505829325, 0),
      (3866927527071843664454889001779915720125531132720738992, 0),
      (2089287842744192094089698497030083285585185988427800961, 5053175980046326404627748082349026519369920775317738774),
      (5642730435862753227597611200783042070714844922443035700, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3067278206638033914936070060979964425377932183065846430361 : Nat.Prime 3067278206638033914936070060979964425377932183065846430361 :=
  prime_of_curve_certificate_with_inverses (q := 5842434679310540790354419163614705667905902018261225573)
    (by decide +kernel) prime5842434679310540790354419163614705667905902018261225573 (by decide +kernel)
    0 1453459571093267476358883553326621914041622908239014431221
    3025598682601245290184969515468149308663245645203596666692 1727959205080098883907480007752806175726124537783817739290
    [
      (1922680423264890254916294361785705033351488357163722522865, 0),
      (574328454303960872502282361358157264274934612166628186962, 0),
      (1942089432186454954040140945494261243335871433163470050809, 1872681036760454396274005726460258186617769195975785132001),
      (1643348840937719746979300712975574508307439577071473774714, 0),
      (2107350681320312007600435139132751841456796795022559933683, 0),
      (787348759098741072333858141155728989167570261026732686881, 1231704799783053170963699137087226426082188425309090271029),
      (193291975179668595184228908219578010892639546726127748787, 2454821333294319992353630662333468892850100904740013194316),
      (2100730466674369694500737055226342670214458631111798658036, 0),
      (2004458285509604280551826301377931943332284097620014295989, 0),
      (1638665386233896122114352611016416091691009909499797937333, 0),
      (260582044910870660180162026464943321500291801453846790261, 0),
      (1852794973038674950886550137592724026806666620393920657345, 0),
      (1621458401433263037396116392344120252822517464117357307372, 2446347140195479168026225388791110346239788820239286849446),
      (2596872167378888462497257162468724272347243478036674748010, 0),
      (2074603132752304378250880956739636667177512674482336414389, 0),
      (43183917099621563879150063947129220561149322213621020514, 0),
      (524767838392799166142505691154256798926348104355390617284, 584352976989140681877511887101355416377857424588803267372),
      (2860057521773930096159437630942272815422468839419886939700, 0),
      (2430927672541982529046403440921915169339827330092012563216, 0),
      (189651033745929634949681109806096319989502495081763144116, 0),
      (638185893372355326863001559370928120023766572434350105584, 1869326638963113293643554717251099930507995905293883969822),
      (3012674930065161009512003102246260604334050408458380263065, 2237543615704519125545936169519430654613176067801394173750),
      (1780435030523030704863638522218656558268177664542424315551, 798830727502735421771664686562252186515062112480931686271),
      (468890059949408082882499004621033947911684100955200147751, 2005703546784442909645521547339088791034853691574202370921),
      (83688446503208856740801938477129190299640315029117891847, 2347744136398328875000390607198906845070037848027215809865),
      (1577217682858350576522781436723308584915004682672410653133, 0),
      (1910966732446259060967947936137742790603275600268211698533, 1278979453249037965104738155403654010141927840687761565739),
      (998281307389254877862084498531434762738562762203395469197, 0),
      (2478282922235853364947006409751114623221022937318565015974, 1845497869871789432248758600282517309422459569286739212861),
      (1136750116710838212925214457678653959311157650316286839197, 0),
      (3053064140790769775278645694791713861527408709705138516161, 2586356045123143511198554645135808728377172520991979336135),
      (1734103104628162647858604672124730556050844523723937205445, 817033958751522610796398208604103446263118382099991704844),
      (1233470455853439701326185975964410020094777227022530563005, 2293677174899273476907425029624226003972448992139062632909),
      (1905493665719215914311597414260557259712086588073585156724, 1874426237784835061672832644969920602470822629047747355960),
      (183948224275647924688976212858089596654910900780396685554, 1423422253556575720946063833206091540510270982092747637488),
      (1414023064094555643475411062519899838214221968128901007556, 0),
      (2915144351487835225733313809023014531432368740478603839408, 0),
      (415517085131429906032844007067819404946108498307027951318, 1987136046159734631736371828627259445269522050625808242254),
      (1291286390585772816551516027435122012187172679708277385432, 2479310597929479343640788003030067378984060427812868275789),
      (554181600630931205586509645065033016624441888130166588085, 0),
      (1251362224936829295736190863180862183766527091653223582497, 1150123290316245555211764774086685515832752461236635066131),
      (1306749438978283248034536341224807354315595379202712517528, 0),
      (1201903213235774065517666047499284191474745092744967743658, 0),
      (3066698498488534619049753300253833089172573444497087529723, 1232943607789455591608668028080262928868112722867817568450),
      (2598788228497383335434410978561085775744991221903706403283, 1404746647842875221354033849313162723951730724367751582987),
      (761950521412774102293572655568658937514549452896399400973, 1403819541589690610700988844554845274751767342661835092496),
      (466973045840455988883291795022467207662218978888550006128, 0),
      (1729724318039568496774849858446434012151423195160917700233, 0),
      (610029064562505198373299730153940679069571052600974275019, 0),
      (3054173743325428793936324966273763134004012464684957845290, 1578673284592632991609792089255007011002672893382741531602),
      (2267925369445441959229300715305472597138817099636426392976, 0),
      (162731099312039051070997201234176384532180091284815707168, 225286091383599285246450074117548834091762737554953336392),
      (523361343950340347049816513253731790980521898096299362343, 0),
      (721024864364979321769130753345391251018509678535487836807, 0),
      (2478505514659803646157718815193781906192478350000450848387, 2998150076403457886869395551147398800888086357069353903023),
      (850201449652635523116779742161362903355074972200191103405, 0),
      (1237483458027117859048125032869758015003185772734395880974, 0),
      (1668233590441524975654223851105688394161071905238557292519, 1573851503087503151201847542791697411328030440534769494700),
      (2828068569601675987043792687442686310985067804340502359122, 0),
      (2719921404015941680258751988359837123799327605492291590074, 0),
      (2580684415655035109518178156916751125480354329868825383999, 2482746127202714867566183586532343190392319087680259660726),
      (2345159890777515298079956179473298498434553513282712320191, 1487560983318499881401029425795951930399937037026939559295),
      (65502313566088811649096700443348332900388425746615079797, 0),
      (1856835029928745329714150820310798536683773306019775891417, 2235355512894093680362120853844018596178849130958480879747),
      (1890098935454306917195846055623911689926681067721061518841, 0),
      (2791910000506804894099730195454079713008709198390086636695, 1271070646239987828094410141907961787281286400597734593638),
      (896457923163362375813246583548423521560702688232276354481, 1201499832928572892297749244108179889020404106156360832447),
      (871698274657383374854096252325866321518254983133107852227, 552562291854308844915628362659739851432116255449010186507),
      (563087233123450372285475392011839847896764364133999341385, 0),
      (1354282855948861252042578165157861279752593770378563877164, 0),
      (899939515974946919777347763875748885168698401989687869628, 0),
      (2806600666709522954976593945468827926076575032633247506821, 2044915802183657704915508309179273044625522485562077223485),
      (2403810375361048667510121075348192794490365406908745970031, 748298614918252399379292751056913590349759125023537820115),
      (397054779230012585261436850120271263163497070738398555280, 273541522124197203682788070826938890982632017076214507349),
      (1162644614174233509154781755487482101470927916472617281612, 0),
      (1199370255060628289930611439977399651108076122007238428632, 1894555231077913173445977266451360146759933107057030031667),
      (2631174839174764691790909890962738183331251047770127450587, 773750220297309753070222332575848592960859119594464838607),
      (2006994851941343296701967665788831271491806901305515050336, 0),
      (2504429512131372974322563413155500640009207707081378318340, 2484135914868229537426890383239412903531715901070281203472),
      (2057488035754866391836745985428973609032764596098153674483, 0),
      (520425024812205581332181886694740344958177954757033922543, 1808122766008920585651072496269186358265491546640755139601),
      (2820260349929297240636538065490592851911790842973755799880, 0),
      (2862822899020981951621082131271434550060885873394871665728, 1412799665374372701094122678062527848035667431851596051138),
      (1975478987417900908428190133771716205862021817103849277764, 0),
      (1941340670867959637718824747297872378536845391217976045714, 0),
      (7286200234722387339083266471157202822232882814932991689, 2074927514723235156334112585371841836453743918530292527952),
      (1335121497987392021352764636143085921592058582702950449453, 0),
      (1099674215108441967068478232895382918626819816285381826744, 0),
      (2782936471421822843242324425620132864800271480157964435609, 0),
      (3025325522540688621043977186711265512678716662812162471142, 2295100171906011690749768870776352832371297272845253344355),
      (177233704169287926242067411841068096845675959488573857108, 2149613894372506872874934665339858745549867222303586311098),
      (706067449975841579554983896178208235111453865556540912810, 0),
      (451412135242013301887744609613652428629077514641836823038, 1777260709939867542122786557882794964315182385019595378377),
      (347658222360509693123817792254502583047116168044659991896, 0),
      (462767854227694708865552201792955144447386583972701254101, 2954468476759491763723265420557425544014653047193469246416),
      (165524277070696083785375203607593962784142680426379590931, 0),
      (2576905100955140834511100189192316730545387289845939363065, 0),
      (2559128342206798555940049128945170887934638802860880720689, 1168699153584132419505594136744055395581866729085168633667),
      (2403376155387726954657123500282831202156924674608969254685, 22918582059723605092028274045116804110348926796441605351),
      (1166677745299032294564844346729674943696838614844251755684, 0),
      (2696377143605545118173586844510697789667490396084972304334, 0),
      (1471230270589304258204239958801578655887184423189194165823, 1312043653477811340901048943799775333656669251068164353682),
      (1054546682691402458188330387610777328470782766279758128329, 2787297384901552751087783999928581946389623016410276584425),
      (2188607205795290499599017214370125119202819310450856164182, 0),
      (2357104686681230279149792876335734052755025625265842117767, 2602045853183732544575197016465267082660180141688316689147),
      (2957532204806290467559249361060701046577714239866339655298, 0),
      (1366312428626672903254041710733399468083631501028988370647, 1634694060596050030880278694777343666921931390246680599850),
      (1829644320705656029990560988485457835073522543707916804519, 2917996111692168715030152697366224459856450117774312577823),
      (2123240813476768525267640598008011754559493554272226479731, 875567871575345181818474556462058733001412212639441936510),
      (1108382068296514459610638141767867524680860940746595176788, 0),
      (3009390713173677485435595664423267662028255120683903897461, 1041811474197764197557583832516573773958375732937567618486),
      (2710811159134884385632591114378815154173517340723637397322, 0),
      (461866654660661798512840366133095603196153108997845263939, 0),
      (1655073729597879230972621077802513891597846892205091781332, 2407877415398297093382480368110093368096224750212728739153),
      (2642952981221101043731156284786835805136461435318840560204, 0),
      (1311855491420576173419920293509974171696170005097815381635, 2177846501289232312614061543296911138644640230702964734551),
      (292695567325439175425168458212411293555950289993316123685, 768844766345781054439268714611393823291958003467619597169),
      (1736919882151337189092779338985463087050315470071167920151, 0),
      (1907086316299539277145646521159333291078208623413176458540, 2180159679035249717543504841360593567182156408985420271826),
      (652493042832090467263772338097949336329955606498812530182, 0),
      (1678102668972731401006512568077943090102872358163111894521, 0),
      (2362318173909474616889778012876860967225834245982337161823, 209543406380305127994760108090874453761186914341881345370),
      (2216468357243752189817325049743308561487631187155478953754, 1571483475689752503275066370662979697321123872921354912627),
      (797301699138782243244889138741837051336501136083417105777, 1377615846524298612106895101545369449067320815311360971545),
      (1232166957522224938705180400311727710448116394491466285417, 2070814415511310159245296530847249612381524743199669517176),
      (1949054784383634571634475868494819108291824141467325748238, 0),
      (1678689096636654124383694212977631033965566463332411663519, 0),
      (758457875880841469692536829825320977431040848608994415494, 0),
      (342095921893241996496996817746388262748605047993630334110, 2009753755805019882830251950627050631838365731939446657733),
      (288223984019885777816029925068152037840230591786773708240, 0),
      (2961891355334209914613518470312172698453289942853214244597, 0),
      (1820162469680501270074093605174155591603862849780313689962, 1837425753705602628657041070086678514013518893959283133926),
      (621937827210172092667651040809815743765169386174642836194, 2592568051318128767573925046259209072436377076154761311825),
      (647614201034781173941213559191467535910766687662838318820, 2699453291631392005740273800051937772867081435182721521707),
      (2392224421601850200004828822661740497263618336282402194254, 0),
      (143633364779017088013815576944811231402541017597115783926, 0),
      (10166986849217197939642885081803062931611771445110530585, 0),
      (231495565977225919820042138557480056157196390544892657697, 2123563164663461534665937243252974214389021845564692458729),
      (1515153207277030997205669100964538305190770885045865944524, 1227894636264587341558064933849914841955324710433707062579),
      (1197097100853495742756470795015542470219613880299960154692, 0),
      (863266549737248786638814554859974300759032262765106613619, 0),
      (1939363583843109248471641200801512293812590167867572793203, 1630831588422327331052276867630816337015663624137826731978),
      (721602012547236784273017707454193046224052891012090350977, 0),
      (1991152350717539012931876451673186776563034894085949429699, 0),
      (1738601490179381139933738971365921666618389443320200328326, 1824294794457238209975162659165302637840663172003717113278),
      (761485099412423795697200706729667064716821525968459929414, 0),
      (2500139470637271267741302352008858308018479089560184359375, 0),
      (1661654728015629576185322149510276119853357107474766164071, 0),
      (632568730584148968350975456550766489778594143957885997887, 0),
      (556721045026313553004463850918408056274500362539042494833, 0),
      (120814375878912177205334212377199600166405218431208040083, 0),
      (2608808602839555840368898523869445105725299603728407182502, 0),
      (2261766481985949319383379800454589811577146524322969100623, 326766460008469716679985938602052313451867357141849195102),
      (2871634066903339126254063439113371391760440764298437302525, 2339574886165104809446425432568465160130169263866083560468),
      (2289870373758486490464591580022295599542536796857852472000, 2504675595947421737653874358893559505895450267419779761744),
      (2552475333023995568326491555303390557341537927381907091652, 0),
      (1186938136637910424927841601147923855967676557042187943413, 0),
      (1848419102341723353022425229142902217851789645349124869609, 0),
      (926884077759314787682537032529589229831502827492125719057, 0),
      (675856600490046096820103827433978279151887537620897923498, 0),
      (61611637744451405888404663790376548802976759731780573375, 0),
      (1937744316841628296865943195314907263392344181185718692081, 0),
      (1479207118639481041752882156279778233149772539443379431773, 761829939968398870194321222167027064704718554718068523881),
      (2711233410007862233694410347730012204306680782020960061966, 0),
      (2908815996595999262155281055501163708405792652156637474412, 1340872153854536500433190014875936984430290616516484559813),
      (383968142459788591604736872184661112653142877733824806246, 1062917572413701947019379464334927339385004137266972300793),
      (1351789250595900077469885983405905991942678157027604530247, 1621025112041841866880961529047983961331268084180820923858),
      (2839787187218289454474404871552064775287380206352984770612, 0),
      (1273580304665187246933275996419779964948976276514033178474, 198083236757557143964476150973061788435344881719620536742),
      (1831244712821875813764924819283428828746412053588800367017, 1328866456506175596299578220878026980279170528877271763344),
      (50404789833421334612785189957428317230492869906615787513, 1458657685894256903497351753663703557568851197834814763398),
      (513601374293930395483984839736021872415642506210464406484, 840587491340946887453115581228971166414904222782242979311),
      (1267890307255678508822379811488305961523544048108562601581, 109909884119180922370203272906887266163405464295801737600),
      (71313199055082983943586754624275159772431265499734527964, 688754593943105494773203246528097638355378998051561556526),
      (1196299724668565604079433500377025314870670178448566856561, 1597430770344218880545235275311679323225436548070014389640),
      (541227502171061969184546785881285438419667090646509547395, 949781713213343703525997894326190605820195895310534686679),
      (1921393895868479859186672552938084047577498042931382593548, 0),
      (911174328297169181289897025795844488725058083612017521974, 0),
      (2633623647460231445559731253376063844607224167743276925898, 984784787534873119122731629077623656162228385808022227012),
      (2860465526151288428255294748130532129636382279912386565404, 2059857810887589296939443214286961342870207405566952842146),
      (686025636620838017924107889328826073897870843139680365499, 2331951481397903639949798460755361187033978252186229687270),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3957949833305689842972588540650129861100759779965101194501 : Nat.Prime 3957949833305689842972588540650129861100759779965101194501 :=
  primeOfLucas 3957949833305689842972588540650129861100759779965101194501 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨97, prime97⟩,
    ⟨173, prime173⟩,
    ⟨47059, prime47059⟩,
    ⟨10023969794386664669358840418479323920864495891, prime10023969794386664669358840418479323920864495891⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime33019923851624775329091875329000059433135960021502931620341 : Nat.Prime 33019923851624775329091875329000059433135960021502931620341 :=
  primeOfLucas 33019923851624775329091875329000059433135960021502931620341 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨53, prime53⟩,
    ⟨727, prime727⟩,
    ⟨213823337311, prime213823337311⟩,
    ⟨66797380686648578351720140298435574811279, prime66797380686648578351720140298435574811279⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime255320754650506021612832628610018497830593052490577162112797 : Nat.Prime 255320754650506021612832628610018497830593052490577162112797 :=
  prime_of_curve_certificate_with_inverses (q := 845312603339610656803278435881714547531155648087880061)
    (by decide +kernel) prime845312603339610656803278435881714547531155648087880061 (by decide +kernel)
    0 188192767100193647308863092645384665141189155177672153136973
    200070616039905007038773084029232348650329775100257003275121 219655242979655660501740756832817335214958053749436584735636
    [
      (46421619240786174186440536691458882549318283822420870091855, 0),
      (28573363124984119713592032845670351804071402271096854457448, 0),
      (232447988824070113696149795046645592168820163224217368097637, 243642035996934668209678380832383799231498597431867107616707),
      (196211841688802347942769017375379795714572572296234249288581, 249174922580614991623980232112276182947123197378746828319947),
      (24047601529288772302566659993751191841642523260634360598559, 191500014798459355712749002371988654221207725716428290010125),
      (98180793536851846369745948199269509442918991658634574210038, 49790365997214485696596105937215479072567506976738813644108),
      (215461934453408948380542082958213791397896423797902799295869, 81414158560033068260196957765178317752528272011434147021599),
      (24570702702700927351214480901390521664037122912614245883724, 0),
      (86123375060521939106950291827753387326398461429874045970829, 59608151112182353208525881952687769090264680952540386965330),
      (236484167068039991628002526599672092005598384006897235565372, 0),
      (54326114207124024556536651650207945631959032269584503040393, 0),
      (43706192465133049710605511404475717018411806110726659192814, 0),
      (153637718279311664353537048620553909744197532034313747152150, 79277474318779724772475506772176123206217276310323987924927),
      (79912653313843501689914280517729139284336864166723762743125, 44898025568844830904771037687792434095513171207883868426828),
      (246648999876411147517522885355393188120987399265768485606488, 61963522083350486179517253139419036866308570521796496808981),
      (169569026036018429995404165195535171356975928770553793502642, 0),
      (126782231348721798988983147779398349776442062470939649784119, 0),
      (205039355000472325067952012083483478709581393388245155448206, 0),
      (46433058025564583369832773034356674796506192507658023394913, 32394961370019994949526997979393185865435968109256451963257),
      (169368647385894855337196100109496712612199424381783779473220, 0),
      (119133526192892128743205513539872696115610283458749985812099, 0),
      (8050109614098128371990271735993416568340929708537023193443, 152494884961182087766796868142314002213610867195794172707338),
      (180892938453760275422633807428686252034500337895231439899315, 0),
      (216899514795387573367356569265656768851743130548162677582638, 121170957521693119773975843931269396888664692892298991845794),
      (80267463376897495454749799319510276356718256320324791709265, 0),
      (66083335946123359817797030454860654070614700477650029410593, 72893391886313813592848052103235355028597124231291515422561),
      (48258811867834858890129235900595002382557094247695427152193, 0),
      (207519878959212990644677145272891523925313374070784348493469, 195891730295982339400340624863669226138726016357741619108451),
      (38538158463085393729544697452235832854161443322548290936252, 0),
      (1762100222913267010801636152204606249043755665269131150547, 0),
      (95965219406810058524240036670290116967640354950255327769651, 78856956618073568605017204617898383861604381215199495574843),
      (24883371348080595752911335230090411999989741802852583301854, 215362356420171210686003336812178331228718706152013079700910),
      (128444975875378042460296468644774749195429943887397929261067, 228004272056109034250215364273387990226991073095157434147828),
      (157149226854065998866096556129731430516057192644710227809720, 0),
      (224600251320061111246356560988825501517922131565532371620659, 0),
      (186444963275435127658433367152657113280389343183730902377179, 0),
      (106360474546821559239840610650465997599055694667135820455261, 0),
      (212465321477990104755103313510926791133292991780028510670936, 0),
      (81314751329263956509800289311608075898789544987641229226815, 0),
      (65434866390527713359221741190502934950225817097508785072841, 0),
      (21528292013137314658592028556674959649479598007587633285996, 14130134873397358594625061413757296225073000786112809849656),
      (8409531774933560740586093245897101383024978554766102137793, 190008979513905126304218089753233719464490090221685310994742),
      (231521907512136991374163736021933135508276103347691536294822, 0),
      (203755204770698939427731252683427269722476775017296825717548, 53190194401133752743312533299644093021808797809358458064872),
      (78733058868098566390811178504613133645659576312836403445533, 0),
      (32375832716651503162609146677617961295172175417035698515699, 127024238804825116059726500622643040225546216239247647833037),
      (171805612870437122797716905256210523529422463288614312366437, 0),
      (92087094112334665161384608598605128491358523598886805482598, 105168323147558234125275318836713357696315283457150648447504),
      (236664828311321508779789124716647545592144097667592969775509, 107454171035075838961926647539335513725826841441295823355599),
      (221041657853895276077072195309849042936711594444616500771010, 220110717240863950145972783881568827551671719458852088145527),
      (195120647288722587985659690620391157029680117477659103866092, 61086149129560504328876884177212043316422798121342544402564),
      (175544152457719720539902178660241941189152834281528113000104, 194029083147133934184054325245329634451590058343498753709066),
      (136357377795719900812070562442098744614752588065252766629708, 0),
      (180010693223679108388291754154357486994396716768786018622672, 0),
      (192394248364989671088433345263539490759507938251473045980290, 78910923373936161791960222709391824148910621577257744603554),
      (240381212164500638153923805394839908245204421613150326598927, 89005833103928258550111630296676824327002386750235843173282),
      (100875976636428927645368511647252359470906536707303834722919, 245734443175312226654834249883375827611379456711564285571624),
      (240061323520603130006761419155774662257853265046043445799827, 0),
      (71973444037390452363966042256344146499070781659259667840631, 0),
      (25566641238613445517027974797755557468911522492771451413425, 62777681965225588081809088979061652637638895500283720286577),
      (88452807323118903200565075367734761174638873747666875956892, 27940972583203354885974799973317185147069974684642262504268),
      (226679974554968459722995928258486780123230135132963030588999, 0),
      (125049413897637925407761022152162529450163086095699083283381, 101144951883912445574562957490451288579330717384830579233883),
      (253164564830106293063180901839563089187660205890862764213725, 127579627948836779624973372613209050966575401489450363204480),
      (156013803412459669710421125412907756641638515209249058819353, 0),
      (206244517806557296059868657508354806783969648957860374253166, 40645372573406197724957713464660537564412043409555254290274),
      (211442826904004411531429947610338226009199417292258949416412, 0),
      (122148072414457900471095563279510903224764461825677813255297, 0),
      (59796355752817579533837652923657550129423420416734486989452, 0),
      (108482151373793979254629825827714248632743096777375694814466, 0),
      (113080549951743022301485867779602705158440026539682180610260, 0),
      (242792261884206094455449624794273559425995302839553938102136, 149735940630119273626550724278660790599132016920394189185269),
      (52728045517842423311500238245889625178049563505108943061012, 0),
      (149989170775715455728512879165097910692736832800601402659001, 168094173051321724226908811157369480057404210069517714260900),
      (161785235907106958465265035511209973230918315181821281356295, 240594159962692265054417656979984131571906189891482590808761),
      (11385512109424630831214966600815227695809282821219728514602, 43701797715062927545979678642371132822373752519945871050637),
      (169363639670819024671246226499672934411765417093384087411814, 233807515824712234370177816807261155763897458084078081598328),
      (193154165627797307128511032428373662778199048759097782445648, 36556294829050036690174202103618706635105582252165156477354),
      (23922223452224867067082513681015181697858097339709979644721, 175481612386531447063392143463403586098276286036965106425337),
      (207867342348173927646036505855847387499506302599401964114858, 85686851770275739560657621791427235830739189700908939950040),
      (80296582855452713430339271801235589841906835214384741493548, 0),
      (146897265137191684522259004289873854254214771811259146805439, 127946042959745790420865028576284628194330326356158118166209),
      (222237621954571383815084161975770765677452985849096556152258, 191908104411400812855863191730480783858628748322415976445657),
      (136359057269136545107246858921498757927354500720231479163236, 0),
      (167247577871386334457054609162958476876829170962146692104281, 243504437015183346824250573150614942343227110850577140712534),
      (255097187901921651816405528975970854282761441956616663038513, 0),
      (80765762830989454233945069502596680053325367920040272945837, 0),
      (32018602448413517689478994460490201132224232795171153467713, 79066704696132684116261710909958462103630268731080450698225),
      (254312759425367530674385364070667863771813055344668192127449, 0),
      (91444885022448474753508073550209639271582665968747281146523, 0),
      (73212399180288377401265992314972231601192723890579739099820, 60842341206269183917367315446272686542749125241790234395097),
      (146743421215083242318052246745382905795574824553895060485866, 199029131954477053561558679621306946081128421618193176613750),
      (160134159229981503367464028731431195882881649291728023371140, 32613918772104341848154850199436142425641469035449397959794),
      (138144144634896216458649728965988428093167382015247844439059, 150996082794034166638365747084131268752271222720765234751100),
      (94221989282362912985474796801573834040231842279880058236994, 0),
      (179556823198800190007634710626017566814947940503649042887078, 246902554665422101722064520068289873684157440438784071757702),
      (230443226858050493329337424536170142160055578487016293014625, 201384734168770811730334550478227240184068069159480939590983),
      (63441451969707783356231616399682500952136183980924741215611, 0),
      (241224304689708634198163608873449592027053369879809837529147, 109324991989118766817660184327950269666977044910753410929734),
      (229869122832417558318450771824061806534676227366246494835470, 0),
      (92598763006004742824329649317541083093561977855364427535850, 0),
      (212967216599965151368932168739850449385483145569138461764792, 177348538075289543179026345116098578849919402904123035608205),
      (41377510361018465523067864239687798645908489612877795669942, 35501836039344673304416605059657758901597131248277418351587),
      (232617779228595878812674167713818874720241488075590726393725, 0),
      (32592473687683595539624333051460943781762993796227722804318, 0),
      (69882347473152373029871438193200321042661208189013232236298, 164297822499342004251220894670985926029614792797877457873716),
      (18085799180497089699327507204147114799307971341662172506678, 240438424784756404081426233436225147153866786913349981955720),
      (131892440353094912288693881690542951213646899306928932494484, 0),
      (201141513176355264415132738931745560090624021288137124620156, 201803114931192164151620903434152240562893776824356721473465),
      (19224026110240212384565283187545489757326511093400955113704, 91824881867530551627053937303524311962819024046405156111854),
      (238707024470540695636519319307952797260664633196480126728791, 0),
      (26781859928457548488040399089040197263340697366117972311931, 0),
      (213871706190957777132653042196096928733506815421867470588952, 136444960703342709584730385209575302023839244900969986341819),
      (186655051856272135116505136051462440445443374483147716388565, 0),
      (130221327813022328809367401822453084831453636367656568042116, 70446918547333815305931467997075455556934266500787416669508),
      (136178738086153567122353438067064169429018506890197386444883, 132787199015275740794977155287617740916141963061252190184311),
      (137186087195057822759121527424949171440615440995681923731140, 111956526335989082539881757106668621222484568754954002903034),
      (86380717263265521807209302951781679466025396357131160752100, 135802259064685105147068992507564526206536464177456780464475),
      (216919398430278287025751480565581412810550993454482417099893, 75365127529888031529794067766578534642449476592239596505419),
      (148905110191573507082727094432885890572869906466378086879611, 0),
      (105915903854597885078005565939283847712387669142682642546986, 233595062715575318851644691825979085380592733646189838749583),
      (173964961422169368086778385814683570891165752514998071863214, 0),
      (121448612784536114724960951228955029646900248670143158097436, 0),
      (30356421821854319783753062031183372946433403453810392349528, 0),
      (101085664413283444859834153467791568249355629180887586685482, 0),
      (114720401090279269752828632539338715449253740364582424904896, 169773288279405769956613435489920970810814088347792745790015),
      (105537641751497024799718472644079150760534659929265999964575, 0),
      (230560053568011283309663950035738724266246967616005508906702, 157785833970047754437349014430267928456985148124930166072878),
      (6686974283539837465364111127551731568877694283848889011572, 206862784274399527838918337040747806950344126515461933387492),
      (157369800758889068905641826211275468681792878156480463827856, 191955120666935460177007171903106468174947079687517997219205),
      (138812668234910717395343759293003929260218479871821280037091, 0),
      (33594616147306108631005635086271913557164146219760852061838, 174053007381188451437391908904279413976176517737455660757952),
      (96232095895770734644563586670515555944752563354586091460627, 0),
      (250548352663128536744698333682474693644918309807950013115919, 0),
      (149520224126712083934189251151819396697826852466514781639665, 0),
      (175449454136211080841758683929949450382031881446554934215441, 0),
      (109258772875459006591081083470378626710025754791889941444295, 174725665283778854598934178080776348371418989547886872660036),
      (38763651041681677050605160848854936477124963208359954423489, 0),
      (99330604039860575001446498891708135408309656091310260950926, 195791497121074353960932508074519753801316290379861676369187),
      (132862693173081067301396031078390193750001847839318897822715, 0),
      (159964444473215054428952361087601462209767595400476008121475, 0),
      (136877662732716132891414918285810644905732866625360658350592, 86965734902035291337737936538680848300112674932100877826186),
      (218969004219942858038992821355281418144445134494414710032108, 126111475235379176845726269729930268214800052436106096626338),
      (251331739550888632136267010515908617571510388393367523015066, 168218677995900068636453672245745668751791714240672457618527),
      (68319709638642790010397980902551206495744123646131641871540, 755260935028649187680684665487907734777552888392110668600),
      (133274373809399494647392446540060083342838145476074892739316, 0),
      (69921118811538051261518510009158075095741766999907594860910, 123494279601510780231805383503029001109299447833012422357323),
      (72932059802743737011027485274399331708502270536249798862025, 25899711985686410709197071598875209516614642870018545159063),
      (100015692589288367464603733092499293535439268148669468399287, 141126508343634820824034116734765012227452019633841603254774),
      (95677764452188807084916933774102930274632965739061116488586, 0),
      (169815907063320257948035021141139512444145270226755042186627, 0),
      (144987395784088937753493448910144306934794430857854423918463, 249054398206708367800441412187608267108326027726638220463887),
      (175077347410340298331919389764118259986543049467857936793728, 0),
      (80499648163571276451839438352372795063044678938868706082136, 117832697947126466427799837676304765437051060659522280816527),
      (89649529739450523813299873855314902251337833794055843631732, 0),
      (93022022421161716145491211796817956712168577608555690842142, 167454737856368965263955950335772342070844579744649109597354),
      (220648038788787634290491071054612331063851034303897095642201, 43147636721388710583064014538847958784001000324088102281718),
      (245308837465305544980051092957692956240304495389079082802227, 0),
      (222094090918563960195159175069305547101280491563656450352584, 87172396761756551141839164964935756731190524921474896455047),
      (195128377519430150906993108427839720314515652452348047781304, 0),
      (143434422121510529252375829599055899466094553819779212482556, 0),
      (65650269949606980925832909919151637966829564061885084649105, 31223609452780721317909153505221091420764044683248356639950),
      (33496027631035986414174713663482186813351933158631600275508, 0),
      (94385893010036476249991721697989418877961892997550518651623, 0),
      (173627262028251945273177608694557619076372805016980809457402, 166361182137458747467044384776640137330489535649431439727867),
      (83265410434265732231884082280023862619954086649109850372769, 0),
      (84453103188653177808887739691202786358661320741429728739398, 126158335904596587537703535912544897433537685000196896032848),
      (49056689355749019264019667797746353583321344863676451129601, 0),
      (107267968171269030771657725997872231606095220226145155383891, 120384827897082811060056067979661096775810285271987589144299),
      (48830303745600478864719521271098897009190845030193641051610, 4786711255247619283867349658770606108391052944414627549517),
      (249341322290213866461414063572434998348608602230044415902716, 0),
      (6359662403701838088074587877089312818183202028571283135321, 0),
      (33779606979132734977719250194153385195714696926745748067173, 122898116790233993473148797503760717448079982582276181468723),
      (64736338571610866015560689805020172528477371494612296150988, 0),
      (87782772562098313146604121352811472517437321292940952002178, 123406488486139454283031847233299262760573940610647731611398),
      (120317933450541931975436328672493623843386810673704755157128, 213570867392568806846973693255253729853011277998139588088322),
      (223770722054645508075563422508630141608490855250819072707224, 0),
      (197648877860244835656884032704983814497053049436792646655813, 0),
      (28996835089789439818413657943328928191860714780466336060090, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8270665426735715600554287473031199193187772258721422171743565621 : Nat.Prime 8270665426735715600554287473031199193187772258721422171743565621 :=
  prime_of_curve_certificate_with_inverses (q := 33019923851624775329091875329000059433135960021502931620341)
    (by decide +kernel) prime33019923851624775329091875329000059433135960021502931620341 (by decide +kernel)
    8270665426735715600554287473031199193187772258721419818883725109 8270665426735715600554287473031199193187772257330938474637145909
    3405897283841862657796446034461343498384901729969976835574817021 1038260102004477237079147536407671577437680306714667763435850507
    [
      (1519848839373487177453615400756095387344554725533501291552012013, 0),
      (8152976494136376465162679305626208326048492557446750300481077210, 0),
      (5758047063434432997682758067409016425693440300334530664166478038, 484462652519828621970067960470943879696236890721964805012310954),
      (1601928752430841326160098168246420107931083276526475471163728763, 0),
      (5662834765439927071808716329303562100629568842114745359130260717, 8125392791170670895784453003553952152505982100598840602369647384),
      (7952923234262301799763379890930459213303787794233646370493485920, 5827089478469030094221296763292903119523226670064281895715607592),
      (991919305161951135007678064159655194580536766270110781589584341, 5080557346640763812870970781544766782587168947977227395121895733),
      (2587383365171321859044739249505302101333043594065325185425903136, 580717719232162472053586722928046259235798630643091924397871905),
      (7460521444694794160726946877560019363488908592593238219197583094, 5803367098864909537202414121211350643953591809596000447659947416),
      (7669627063575841146720489810202389128378903010999818988923697328, 0),
      (3889687933379272045528916583710550466755864827253012998570506836, 0),
      (5704308075032769717022950849080012587674715180613198305604520326, 0),
      (3081570049817437980943189950285543582008945297034620639633402654, 1520333801024812450193730658718897413007462947838772697699439747),
      (7327167001757711837417070657327930931551641677727578456395747565, 0),
      (4119826125988453274156650642803592410799608134465019283382180356, 7265644468075883542657148213540785533217489256343173763006949122),
      (1381880157057686810325699156556315850978329301354454695306615986, 955135255780497167350978353898702934724872671544776958496644994),
      (806217080705649817678818220180606016206877933278985554587016046, 8094798785089608473020320649262035026557236204692779383339823720),
      (1003375488883614029788601076118826477446720672169542727522470247, 0),
      (5442833264667512849195611379052540083143177851054511460039662721, 755239702427278567922540273137854009373040021030786984512582468),
      (2880607366100016093264072945355015313469384847287414880643237689, 0),
      (1168271768586887156175430435877887022252671991584123804715424305, 3377464614943959582361303277118638651312362058683587640968378784),
      (5783967502697868426110562526091268761903350716623882664935845122, 0),
      (4576902318040091425351330457284845342995467880544773635278625012, 6811239098786422478383011753500172645716559430269705297943494216),
      (5080403478011350393684194179790044357311616375835322912762099500, 0),
      (1213079865771152187079169057178149427764753888191492093801328747, 0),
      (6840813822968543020214183474831575420347597934549444933423101258, 0),
      (5361830535614360920507693748459479667025316688638971904641898380, 0),
      (6041044643790961411512339179644489389398629571290825093664228132, 0),
      (4816847208443472852655416404886277183340200917884409706648006960, 0),
      (3065921844854276843448121356957763881554722019349537294727787196, 7788196906404473102729382716475602385158561139190502506858347184),
      (5174944259744834018228567226575619863537102499138532171070271133, 0),
      (4916115016653447676386497300967487028554917414706180117417174249, 5396444674077756124417691233228465172418124009721830244527520643),
      (2420638006303947699647478474973534905519565993622142513081779408, 418970915958667159430845512848630717292452329551654614530118320),
      (5799858797243861571178488047685245965127778621443798520231336478, 0),
      (1858316967654859467070634655222064670571000946436563479846591298, 0),
      (3591304851485349942922201585842631789813743652628658786831209577, 0),
      (4436551773149114303203081726350265898152472746327189721628740027, 6715407915606297577070588739471492018673428738963252315147334479),
      (5874140380692493189250280937047872298744621053079560083321777670, 0),
      (6161996485636790231553503952747758775230537918549541829288453522, 0),
      (6872318010016599764728636481292160855114926379096344189672110203, 0),
      (7726526257742420211404299753189949766735497884570852614739185547, 0),
      (4122233616301137496322557062326931891686725701227723527080572336, 0),
      (7713984481794860346741443822591085726833492244024997027515718297, 6010014911348764309023434703728910411046858390083455823656973895),
      (6088244781753025796271932860837588145143866511222348082340723977, 789888864925457274816035953867133708846629666999907270008523587),
      (6740341788180489143633751892134273957622659003545472318303881800, 0),
      (7860843930562530200544534190145810270713594108710119930230822448, 0),
      (6484619500115486309734622290680354896442170778401826847814155190, 0),
      (7450109269427496172720120812725715851849542364885440263778141060, 0),
      (2189238552740461858235895521253236837404761672454949984286807702, 2539628016868307913904601114675386910364854818473033021786737427),
      (4265785610772028443353757051606395199101135299608127624007828905, 5373705039337468782541450471191133351788748113293489956108226467),
      (1770994973436433221570311970894137754168351610165049484365287128, 0),
      (6721643849191932427256312764920078335066594323734643592307530437, 0),
      (4509508440003946417302075031237879076937641901635151491937537266, 5045004800593993853495122831998293551031483381541677577678982239),
      (1183637585243114468435197973148913170628041298455003695433346348, 962402160638990056637141666201273818612498107185949100087447216),
      (2347629345449272977328717832613310476269807903623088672674890620, 0),
      (3594415897256837445231542435160846873469759398146709219247530464, 0),
      (1879356329905565340835142437969760632212278551570050127633924201, 0),
      (2498262257509919364783862966244286741527159889564430366253518805, 5326371710987192988252685178569531139315360223299498345346609166),
      (8021826776225819097688386393924347480922234057940683828611408371, 0),
      (2003010298207146421789371073437581118635030597460598944091063022, 0),
      (7119957278999466001150096350199043464588562589972220673380395339, 5379456952774093720530870938979181858400276753732528903934344856),
      (596690603478469895057191050794171348847185997645127409867686409, 1707711192271631347598559425002567306182985934505489634797689491),
      (1799607929527731001627478386623716698177232421926441862452283302, 0),
      (3512601070594782738308900252606192160459306843038447068286607986, 0),
      (175332120842611143304904914596941143394983315848719030187891582, 6855435314302864600041482262090435098019067064090334136752855912),
      (1254160523308611541883125207510944696695235576506173097922996324, 3313208471843012515110353749894224777817323186544360737953134937),
      (5170527053322292398392647092728173751584988159939486302472267904, 5606374210973189002602412824696338022867084069875132391654643148),
      (65881591254208335652479749317362756853712119385615156475819728, 0),
      (7747673309413457998250821906667612065914371676752799174518277068, 3287498006898131871462218615876634024122796054359603097614769811),
      (2225564144671163021621020330676070337113294858233199715735674335, 2542429747968230955379744046578154616997338673028480353673925529),
      (3177857254687459484464935668693264090137074196523667579334072350, 0),
      (1411448561599257036352118811249922552901212083514895867532636218, 0),
      (5945139460678352443707768615537434332226926131226499431595441640, 5887225088419967448379843448524718766766106818364227313972745192),
      (6864472513319000260677758294159853221136485904154866223372163893, 7424181232437302045167272619743894215148898152840079383843793222),
      (6935034796039151816576783279924787258672239421419704082816709699, 885393052138752049441193106731245439357271523288073690397265457),
      (385417875325434655290842781915671306815612988441878632322308708, 873669425540383350683085631875136333803029257160108724246802724),
      (7510257239660490864794470750235605323849115698391873598381275646, 5212867907039201467932547626786758260897262485784845589963106698),
      (5043351464498808578220386035279132083260989451463968173824927824, 6822577250419444937769556179671179348784465020168758353917598629),
      (3235303679344464805118159295644285132440555802961086127401895119, 7125635050060678384741724547144154453580673838686708540350695071),
      (4006437256106152990990044727096862957229197615421674452456034713, 0),
      (4977176872305436317102443980151022800234026295945724475838175482, 0),
      (2944088290014815947055766623826247542472953126189307451180855044, 3323852642765461698635572294776571132177451861746776899656782667),
      (2802911971012341811171452746591710610009320564506794446082522407, 1502311642897892945738349955077355205018741701104765521693719729),
      (7056744658115766639134388308301294831331343720379058900265864726, 1595534280097411076563505808666103976311027644451351584151635368),
      (3688122149531498346948900019770883076153581557571852133529534892, 3523096180122298741367662994801408994761485431793482198796193403),
      (8264787065316624708602861062597888490648722860636971250792185328, 7679661393207907986329636489320143163517845097816062916110187327),
      (4896113644340608246828487945738078061919252321009479682429588963, 2591496804031922810198737611181971043235195949901053799494485382),
      (508213967764805132034793627871519544717169686205608941210351580, 2609851669600181203884230212881396917475347435750015932278127878),
      (807648558796946155771913085910760705483376475739059243551027930, 6078979047250851637670795568148555159418587646369707797763189878),
      (6906230266495270230733680857240710776626198717582667948069252953, 117652413014376705158279709203690680246089220958194242327786183),
      (7582423164247041757213635083422703674259813822135338961289855446, 4672016386688225150916690792078815533304843595874941175670916947),
      (3235889565103781290313095576352593137847969872556501864205212755, 0),
      (3786421771300699302217374186255615751375801324380041830331601856, 2287281112439836292070770858841243605371290129681570920784558225),
      (2012594742648559385671797268904174443233887676573472953086535910, 4626298249799108103644547315067456900899421403037088543974318337),
      (3080270486616193700783813402067908643209136760352623132733338222, 4736442235348832423807162987357125332300861126837522706207216729),
      (5056238774504969444336477810478221438117878316860222475346898252, 2894052574957564257113919916726875332896279456417750356482997653),
      (6598891563884512745005905035821302943748349330306473105583392207, 0),
      (3314870571178266570616852785921289203398757276032666348716516456, 0),
      (7390802941472943875397707131774567355219020895976857767872732302, 0),
      (1504658916527254101941378965546766148460392291934264521068727048, 617634487280783740593710665404615390473008113694529644900922631),
      (4959461877072390131013189394430493039513099557278817061374505228, 1020728964641141484474645468082868339339173613928967945781325676),
      (5941181465972498145135730011576581016661405400986158653585802898, 2494533880073981277365763681750566509072053832856828225825008829),
      (2532970364625769230241852342472254849573291124994160789790367989, 0),
      (5847416637176691601901205093606086448428052524520378057977405847, 0),
      (6895549443185397481228737290754081274667101147680591158925747991, 6657101168683295553788231571766404566081170524793240922858578247),
      (3700158095997490437945598756995105342918045871803092986684376130, 0),
      (1662433504580049344677847078911341967850589343522722654596978871, 0),
      (5007566725889094646649356847229177207119112123868888439115140607, 4692653868074152630322898305029885615741056780739896295541873282),
      (6967376239465354196481399031999986150307436792151187302018503681, 127688866367919887112089857906873703334175085187550997085588030),
      (5094368369202110533776448846314989652608445000253733191938464706, 5709863296955532269863498778179952672732855663309785314264443310),
      (1900094580862987474591310973987032613599778477891955461687136842, 7151039900038696773529710924136728804688016548976570832452397597),
      (5015768659944916345460242019802296425226635720330904432745581452, 5781925554968858438777918490111693648766961230936752816834628193),
      (2564434393094952303951575479056052101177730651937635704488403060, 0),
      (259376310878692161254641532431425485483905604579945006660687570, 0),
      (4743417970902425910981275211225597235691574472163043920943276441, 0),
      (7747628934967887224098667152218031689926502275180448405318552909, 5683478962764852087902173181723945349961137322694339968423834548),
      (3422458201511499310973812599119132434337955284284953917145128374, 3610563357225499282111701439502305935029210753500731678454387230),
      (3822922296326918344888470027987956354145781198613432666224617677, 0),
      (3479635877825601072041234859406414102200037754604251708055386137, 0),
      (6245046577651304353242261233887538878531547536068720751960708281, 1555195954887183148673284643976671488089604429176579940440403490),
      (2564911208845501395112315944838710304559418078975893532015155296, 1599787726523927134355477173923436755198335216729268424492334036),
      (3031324977475812328038248271098461966900244536224448281957206120, 3493300471813526803651904831309092126183628115376871944249902262),
      (395968973885089333660346093958354271437978884150908123722732412, 3823380133137312008553870860437324153362566440832140820304711166),
      (6021154051365142419771674431772108908738591627765506947532228789, 0),
      (1429545794596670103903496502361879409037788918082810558567362151, 6562505269358262823571952178209604499922087400080008420375214145),
      (6312674661418506165660774571348888651353418558121450099991586317, 0),
      (3427545256033344786390079422402613945611564582050205294778871672, 0),
      (5160257209562918845013426642022862111223471005705657667404961140, 951032358495819212707226206278936599098569025795688442460701818),
      (5504440499639171443137394702060714559437120064884600797592099134, 1623241313262615179534088224735015058689345490387239909579612706),
      (2466133477056375266559735038171392308451807280409367122375779457, 0),
      (6978320993424266904122496521157337675843932785140378948910076185, 6229228639117341673526627610887133878644119565870578850460847412),
      (6290520779097090315171164711720907667804362632753103912043262350, 0),
      (2897304710373441712590017039282805256857509829266916314540218606, 0),
      (6718419004315277196122414576914820668571702493984762211135390008, 3089902617791534801345166071435267074820042241822517601871904980),
      (2974433116796737478466838515700243539209168016463697563232729203, 6852173746699396499466771908474310343957658571450687588230070237),
      (4535001935600718704665846309416252909087151998899512806885161296, 7497101865284033135816368872880999657725053559303534962785177210),
      (4463237679129739027983349246968942371850457705824275959973669972, 4030535991251973711213518050931029297957098731979185132171411623),
      (5493167438971856032652532499927049507033545028355984455651558512, 0),
      (7448230095146409947171126077395379806763752576858446306044320356, 0),
      (4732530540268158302636634306068514638522417187531803233032835931, 5750746121134466927966116550756168430802780776479896909114647497),
      (6595195208447354004578547383861294304694638568100338527976692122, 0),
      (398940776023594137270186739512750034376472204654865759699216157, 0),
      (3482554240476197187257553586402487372045198332110771189432411200, 8043069783017885963734563526898822953728360475829795370269016694),
      (5889714507772741075672413169777139210348005375286527759418719460, 0),
      (7826890180630415217667921892893488282635535590635785958125904168, 0),
      (3419299839871312157270279487910004342068678390194361121713136937, 5497704572729678047654579150270034430617940836354565267891778347),
      (3967142657597288678117052123358219110464431181771849824377066088, 2281874438625894555167501857910788932134311423742579269059989179),
      (6597007007670669455214930972002162936328579703029413905133661766, 0),
      (7690477111633243948491838263008224246678946493261379062040282103, 0),
      (3067028272750706377355423554650387966234971212366325687569908265, 0),
      (3366288780199236474988433874764009937342797725743296737570821443, 0),
      (3199046187288111565753811638250600974414595321875204318609383788, 1927706266201738144939908898672417253924559737908284663160761480),
      (643974481696896707492339786155058703838044815485357850464628906, 2782229357991604468498393453329311241247000088964045590207362204),
      (2021796090383748401839217267447438517244588252047819917259967407, 1815602778791111241598204754029106587977980282604453252026702685),
      (8052464712318240763084591897118234442086652452827872689615740817, 6548522718731858106349233626804019135061015365086779167029852455),
      (3257329560397907063927882252223101297373212159287326528299659350, 0),
      (410648396204220606610721707877107574169655896261682178906960424, 7824128426403547083812286504298674790893497233446322235562018807),
      (2988359596708836087926572961464654989159290188495089578771587971, 0),
      (6719883855377171975534788846190851038676491927839982880427083873, 6549760644565284486641604271867663147896162587169260813656918636),
      (7059949435374702521878919697233113117342526923134395661050595540, 0),
      (7728036628214811736705520375381931337314063792706434931169882138, 4130665875650627273218919678850194496284490952690569595855834651),
      (5768049880749021714246370353622667857521082493369311353748768754, 1807787988465685985493014520085556666120349135750610341622112211),
      (7237366220686404940274720392159864098850240808256030843307242394, 0),
      (2657271657253140117737739250831210139762831747546969340289903634, 0),
      (1390243781749712812187788980832902605590744396936197456301470099, 4143229243282488823004138601481986771689876081056334134824099931),
      (2518407925393962311209451482821684785011659229678161409801083179, 789403069006135331490660405412376733065372084789132084528711670),
      (5966584054808977653444887519784525760380167559703233088361857184, 0),
      (6170382416469793818979510668936700310693946845775106790489980677, 0),
      (4605388580764929287967331921792767035797903750677882028810183706, 6675577443060653073748074994378570053743347394983571724716426155),
      (6590757654789084176286551571030213107982798288361863482890329255, 2620531662869307847353551569758403955623004475285386233143730391),
      (428038578331481405769859165102886874450360874083011485146507219, 6787160280221011358719954730467137602580561324185930828564540575),
      (466907106206957459414900063261968055483385359143830819484899830, 0),
      (4371815192216157668075921001498825146048196204189777803163008656, 3809690435931408178400025083564087023948659886127197215284399071),
      (1871674517517895026361627475806980946784977086605150056588523481, 0),
      (649815962166426587729823940816224346714534838510136084491204809, 0),
      (4835624310179052593204086256054288534258871765518460299938533138, 0),
      (2179789074113880331149775928819576058619623873136075385733523020, 0),
      (6058755016610951630677785690705975672162880364724929503873922786, 0),
      (6354092774610545324216276052898396448740879439831906809466745414, 0),
      (4860469434138935747720825450210220270632820714575706214487233090, 3053904079232064181931202853422211876756760355879531513909938379),
      (3876857753944202570229260841761431573456554278685083113309488223, 0),
      (6981064927037228257506322379246945253312167700992853577399728795, 8019273730043275983734181049140397795540986856514423278325777785),
      (8236873462730768590955260720136967325653041556688055397297444340, 0),
      (773337581461418113920622812939646424770354827522133520931065537, 1151340340048056809933444515469592497752264556347156438233445157),
      (1565066050639918301289031408115094702856573805044769920902613704, 0),
      (2331538433244039718944215201243763544952983329208478688095497880, 2866404643380983363548585413530227111134992157585754989793657062),
      (462980189898467752097270771007993380030836222021044181262282623, 0),
      (2666325632111020806588954064877291225441223420382154420544024681, 0),
      (6915392171544412553446093908135325059327333778975087319042991058, 0),
      (7186965594486265084964681314039563850434913130088926657426639748, 0),
      (3223141440430416501572116095789869654901411765194287416347189645, 2441090452475976208950931275509831955241302313423090263905489262),
      (3639952955220136696478564988606808428142176339945496424622582271, 0),
      (3055135853592284120911970131159048693157159513760380887370423895, 3392556673682749422508607817551655176695836087620961925051666203),
      (7206975227881539876207711369627926392487032509144403138396333124, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime33110213498719415158627817546454498752518961536258934182193337497 : Nat.Prime 33110213498719415158627817546454498752518961536258934182193337497 :=
  primeOfLucas 33110213498719415158627817546454498752518961536258934182193337497 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨17, prime17⟩,
    ⟨61511, prime61511⟩,
    ⟨3957949833305689842972588540650129861100759779965101194501, prime3957949833305689842972588540650129861100759779965101194501⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2908798476289498060515771027091120516913818535125491537783356564981969 : Nat.Prime 2908798476289498060515771027091120516913818535125491537783356564981969 :=
  prime_of_curve_certificate_with_inverses (q := 33110213498719415158627817546454498752518961536258934182193337497)
    (by decide +kernel) prime33110213498719415158627817546454498752518961536258934182193337497 (by decide +kernel)
    938291092775453227696355373169664533293010433459725425406645391461877 1852010095736437395246636040360762071213829565858009987720151474299258
    1421453955053747775492893106916509257458941730502814819738434684844244 313469138320774811727713044202732388851158850606312431181576791168476
    [
      (2737201902568862189081549494425644996252108035709370900814499732600374, 0),
      (2336734313781302196381446619329372280882436623039527244250480031438990, 0),
      (1585921818731405597223170687469768185728895858875457481314383217600273, 0),
      (2648008540403944311616034344765567829634288804321522078197935254161724, 127443345369920375675083084599366676423411671905878631767458928606489),
      (2153432314352905104553150248445571877345896099276197311397618873183041, 640440378687858560249068326697301794624826359715018345814419785665488),
      (1220756823004831998925584226519906813252482732799278997529718625054489, 0),
      (367693488543957919257695558649741881883116443042079329810585341368252, 0),
      (1979706256654795910115607978722691949015354633297338341828386392005899, 1677531894076673780183189860103516884586212279596640344421480896365420),
      (2008956943616983494067911756521815797457716269727519685512745193961418, 0),
      (817154897439779467916558009215855672171548907022296305492135962818592, 0),
      (2890655295074380214803727086155438811386852504455337461899584233193972, 958643923535811812825889557877820030237042624463514907720249212821226),
      (1115839032892198820519688976561451631969399878141783610875232503163249, 0),
      (2164710889901483390407872490867680702477220935467670227360061508580285, 61193898573843369619331503223306382679926861911565013786348138647572),
      (414486673464219766084453620432622538500754843709299501637274110376650, 0),
      (1714488475083430769335729855806114999762039252567682076945644375528309, 0),
      (1245873888909219549883379881718456518232412379654767509457911958214827, 0),
      (2185377160562923110772445274364573764245654447175107275461636047817433, 490707781213977676354675262238508047072275844541255156345355622590873),
      (13895410781099930273304409873106447337705833876960469952811243768837, 414619430220389116511115503125889058729897922527385613831356232487223),
      (2445172500851115915634942357607887465839602712273288631222304235067789, 318407878414824534599971401184933935302308664601725912015509748426889),
      (587502744580557471551039637706334398164944093080217105936280986546239, 0),
      (1824021871942733174365645944131251880780113524967294635249987626326212, 392343252479086505465364953272789500999991596619888738612285137357579),
      (2132871710462005401602159424345132578113248775094690295838822756679105, 0),
      (2443797578703475176766150455832245721174522110912354510209670365562200, 684013051026388350738831424870185396246203657344314480945098865789260),
      (180445601680730471818217795284451954671392970127394352895694932124932, 2525011886040105451354468423284352547479514938024023248832511238944389),
      (1533942781526164362111918261091849919608364871477458878955473022695039, 2856577866976546897694589125638998777936369382718430688520332769960433),
      (2708560027109979985692669475108463583120913551857206558546288176772129, 2390261080501638905419168001261777355155692223480044862603766867899722),
      (1106216342429301267147953082050453650099827209997288389209994414016125, 0),
      (1122805432310465723080005571295668222038835708621991832081359730673397, 0),
      (1508147860784712799481627420944480770790129083031818010799784736745761, 0),
      (1252121083740115938035907707029588462548323088409151958039834906460475, 0),
      (2672621847211535720057483514121190623231830957683256178640941826661892, 1885357347408873655776687487879701292566261920830259851255970114878788),
      (1643502951677421031341223556483195934516486635987291089118120158864877, 0),
      (1598859859940430690559720021524086036805335461338335590583583190448104, 1297657697352262930891626097722843235393315280635570408502804877070154),
      (1898776576394944135871805435723422954543932326342728686068408693633804, 0),
      (2881239149165081666396119835859147424655743619853270727366901361258311, 2232213614609694738210072796329412596826762856371778513639456433021510),
      (1218136152953199462670045869162552306972451146965938357356089365063727, 1891721879617985565076711970678498417163345268197478895633951270878165),
      (1163771519243298279255376368551543081860430418214164717516601120319407, 2648511656334103055271712608003344611883236496681221297359481852037772),
      (89008118794355583212708137382145491292638243053374047603482849078254, 688270824472184930430490388734381807838765144436913112449498509885642),
      (268632507191458446011465903172135445502168411123878706567465837919806, 1906727070676288510776553438729360280906597018174008263569631161038327),
      (42658794781252811251605770446720484738019469355980526458206491492488, 1060322290212671444104538143756817768365979237210494974836058604019060),
      (2314469430075732540453616693856744999891589375283135270087006181474012, 0),
      (2365861431849883658733561938930318444691038346646908100836949689162525, 2428633344843108280108079623451310428584646380523606601913030653222527),
      (858535381918782342337177013617908292220529181991007405764131818083976, 0),
      (2219286231500607802735500919730849163834834042151548852193818905461188, 0),
      (1365218721302664077055490136629133989058951266151965108371013144951357, 0),
      (1022294322261380901487371526532080146371968498845221757502021272553726, 681288609989392932368953006193941324072595253224608229064204135114619),
      (614843910013326035137548225336758710468276806279727826651746911611228, 1860262524194936342349832940274398429986873145535567650131361378090953),
      (2015255139532191801682524918947619250749441308291702115886149381084204, 2736157456584269937874725929318696041447560898850357820903021047217408),
      (1699758001399410026815553445142963791374680281590275790416916039099849, 0),
      (2316535843235279103527032318269179992979036955304466178720605086847021, 292988426311940501207261195482428795758677229455104736546846438744305),
      (1112830085704548322055616070182158331206842470189287367693218052831351, 2408133766293105884959402588826843888712943849986930071262399563540513),
      (2424751531484093149725634132717163596364063828606674026984998885562630, 0),
      (811713636160253035321692295852187283746917733592950741113946442711240, 0),
      (287537007332740450752396930933876525687256221969313123713192491387237, 950968584159022387482273093390737511032271310016658575857144206670576),
      (2551330026416962480816131039816846309228496494508857267213474861002816, 0),
      (2173906847936913181619990925187543753724714349227829502606811035822021, 1218163823800867926769789833735220830308943652527791648981342268415510),
      (681422337967231788491467085294123806205970906204012769720618323148991, 0),
      (1740943978650781480121847509943350280990099618369247000124667584631361, 1854815901252451495209281140983376078897321963711448449401966529923723),
      (876377355329988496089358709926999645998637241022132561046961652302222, 1065045610220872755410427091047958571340676643113349423248512742522912),
      (1766595277200185445198908487311322909121261298654958311367668247584632, 0),
      (2681165527575599447452809806195956136987289105899902104909262895165909, 210658404710016862441299041142890439272355241245075523910526596241687),
      (1996599237877029483314003827851678617611658229343201896396002726462932, 494471320082311110753259360073709944532178372863889715673993448723117),
      (647821779573762331982457691577474784230860340783021721408859591126127, 0),
      (2275177590996611294837084261838290238268267698240120219730079015217992, 1079375098984840787830683579666287136491364254195370128795294106518643),
      (2373121050455705232283473613030605533392391272707004219434186946564942, 1452721166440966088620350578979543101552351951919735005692405314384091),
      (1175281618138670995073415619195509293124892712809820412811594492657053, 0),
      (1063851792912552804686722627489402251133008569482076867153161239102426, 1576133248425569457198218911891138699551858791555767367181807934245148),
      (2855221057180639814894995568399113315989752498974698699087668596819885, 1799850907841145803444239226970240545383514559662084821075894392366999),
      (2531429787880574665113018966226064112384424474948300876450783999920861, 0),
      (455660223801924480624539355006833207254279665105753182405662730315209, 2772063202425615926661382562000458806369768392513973270692810572067104),
      (2768309436971818678808318360293235563557368970620208511600499464009629, 0),
      (378468708864649652400684521873384730726322805557650561016398361683114, 161864388630182023636301435301758978028526484689939049775685800923278),
      (1590804865067315653249987693548869406013463953367470818855969823980427, 0),
      (1132145729871994274688558419808020081370235686305990970962200067150387, 629856883160220468015762485775922691133375279792469187044907846766861),
      (1153938154296008480076866487903847724246198217807086625269567906849296, 0),
      (10972890496075462163270528661981618864410053751231578366892778329213, 0),
      (2830719075094955515292916231949441646800276232066012661969854190551173, 0),
      (2042273131834150934077540631566906756830885439729713831197032948928636, 0),
      (1246002281256838147730210175834153783275017290075502679730467738185668, 0),
      (381044251027984159669484693273892114626158085823426143184634040367693, 1074078489411251148990030474619039729513568992749280230524783784199184),
      (2724404356993423381982664191450126751309726881672792310768742632707525, 0),
      (2686376556496466079570769632449815426245097825826639331546216853268623, 869348629829265436610498853553791487994186178585532134398376148308482),
      (801033833689410413963566954511863642187909587664600139028788904422139, 0),
      (1876945024445886313442465351861491430237947877783626603293861855517286, 2062799017072154544025785282164366321016363871125200822464655697488694),
      (1575885379075535884714297263691817186738268126247546164844066684540364, 0),
      (714248118953206596817659028514931936840407668105988512584646380586410, 0),
      (933066129247603688571024264165349828976363632095055405423331435271214, 0),
      (2622441151022095127610395210031647937050675446284076105531567773035272, 1020845784817344326918933648354077822914561900068829189806438141515272),
      (2592770137799795668073076654882497379971599905322393290886261543017430, 0),
      (1155856964854732092275397311616459273188561680273622727715532589381233, 0),
      (648283379341763119383415080668059907709703856629450984875985013112277, 2158091191096382991624141863078742439378037436336814474345189785165238),
      (92340333831125990448608904905884050841704158863908282752592827678192, 0),
      (2360393705845375259326904009790596929587109480574650947165998858966731, 832985464036297027510587256902620859969668682101392846779948862335642),
      (1845846032708637069580002831475334925038037727677316501678527353030157, 0),
      (2618079909366248774329622683057448692352264385706129333253555126760093, 0),
      (1432154146716025989850996096019221700574291263188853268723296003835288, 404782403316109353817947551054466039330881832260547212224291082355965),
      (740930502701488968085926588749770418100994018016463035702770530228854, 0),
      (2289831497299294448874448478890505757488982007107117446345201104221403, 0),
      (2579762568479815382450503364887922453379975958748996686222379534775177, 716403241135789503144902675871406071841913115721782291330027700925484),
      (560933303226944920762254708479432877708332988620753303986079683411233, 0),
      (2066192058660850489950180735719283862460009019971091107250831580544343, 2653420680076977602357924135026510755415023615434585816230993915436141),
      (2797381259255100516679618241055756767557921776460310347620075579547098, 0),
      (1345673035939500273828228598315822253545398540152408340503152123040908, 78302520188138910243495118101714606055722750855227888485027945323357),
      (1675757924843502906374237751044915532668245062837759010112380923837425, 287146105647560880143993998079392605219462884693730362890213827840741),
      (1873378100817481467266862395819648763144886742197505237450234180400542, 0),
      (593458043260953388141426366778022505446558155984699061499358374403110, 497209523938422157416568614130451859044393463112246703278429190653652),
      (498337432136453863098077042138822388245680301879316841495834115394696, 2540556747397950176883534046591833875757540178726647717633956013186203),
      (439192703483262630358427229439846054913500075854844537094340217348753, 1369760001788971185525377294226598115715064616455844297345067380117769),
      (2156497047203597938312063088845193279332079499067999389601739342932562, 1417357789601872504292554218137677591866278188870682462053435271776646),
      (1875519662108449506638063029108876199075944142379485905373810945854292, 0),
      (2496532110007105216532510723199008303770410570317590701936842547376159, 762584743852480160613067995865636488748093943835210076597588037484338),
      (854248591841017732713012620175191844287400637878249235809814123490705, 0),
      (1201786793765686810767506820502143599141532831569919639862648929362682, 0),
      (330374144187228840592426130974329167696811042208354977783213704056962, 607922172929759097111103085728159646930829295666862214729327833577261),
      (1979979160305602213324052897917222150873335319342470674236029961399634, 0),
      (1818070998182036769587606707804637988537055546684521446093098793919358, 0),
      (436856034725778683587012564541634358229357079565125298150918012186429, 0),
      (2005230778970959565836941849330000889275283836551636808130164514612526, 1074566937829275247739984371574280615776604193761046684811678132073126),
      (1595305179564105539087487197728097397919141410470377884839386212969133, 194554765359743426794330578411029990414037751408337242051150661467253),
      (2340158830387663743069070444860467911796281551826795777038604953413301, 0),
      (498836987106457101619088582806921757113899270832605880033795639490269, 824771657916672907566382549263979390424810445963130548647846975650722),
      (68209221971177363172093720131605483385102521297006362668369180178959, 0),
      (2288257752732840345830477863880325184803059871514564717981723767582434, 1343489350236383730216431745283741147551148087651677705298288878726547),
      (1279444004317662111800043048567876019579779137029574635781623708089069, 0),
      (652464559112792540722774789281162989388114438308713943676931925257871, 1278554643723182344532998770227297184566954321038732740279106571478582),
      (2542362770800310396026727717886577141687819019004730227516160965372898, 0),
      (154994756209669386311390895381854908739058560437853211404330514975769, 0),
      (1334175975576728519520266860153013951599976791998305919798563895275050, 0),
      (2038927017749444717697437262776660913975077697744174692982775343016688, 0),
      (441835685489596195296994511192290377213401129164203359774508293713583, 1162106430471234844636648244222640517068381983333423077971990507322279),
      (892469567327689334666521722718055535607971978373483924250999025131452, 1578733949374857302016639900362457598210668857628160765387015495237809),
      (1686827817065004679934724455589281074772642456611033692618541214933323, 47332631339997147261345030275647368749015846656283810095560976261570),
      (2260899538484715912316648897088478952304478790177873805658902967060561, 0),
      (863016394059271565634576904447556604498407000814332747714766821919205, 0),
      (1701589070328520096690380824031157304840567599060244306032678750006419, 0),
      (1964677332222782603047081419456649875629280154366707210329683980976592, 2798106160935138404511259391082688100342401322165524874091135209907656),
      (2732225781634276560602861025091401316524218745845789153879535842444044, 1497393150041152660157477051121989613876975365021182446497763894764138),
      (250847386984167957390126489398240873734761289738254731514623669004735, 0),
      (358216831794865319423309020550472676077144836706084169008612103855711, 147345833550817569151106494696049890952678416616432561229925143248551),
      (1357194506497450105268427740723022455551237590184533006409171113957309, 0),
      (2743299064852864623377423378722540275912758935390368382232658527322750, 173336556009169952374201962914901587947691522690451251028585897839179),
      (205913072679722291585465676782166914751928518638439784420829154849330, 1883364648838950328728290320691002613717465181116604057788660393525840),
      (863666625039152430495612893150660847804338609067669152339540699435179, 1811645203993839817971534727546060911552922484685973279386240054865600),
      (409562575837987396260718928153946703310762913260397761667259809119839, 0),
      (2484022112862597627031930601123263216555658213236581356625304539641852, 0),
      (789153040863075228179633944320447958689977921920118458538611859209736, 134972192056031143930730593508541676832953651370526370663697355898879),
      (2411132932149544520714747499156131176702614933525011362130118132889332, 0),
      (102841503756862650810665680601912347491837112883278312117462387984130, 0),
      (536403675965071770863587067892709163430502439197268804028201882092291, 0),
      (1904442163069704429874755245838516553051875220932650243323096299971584, 1934153191096326084889795637542424255933055610449169262867254601516132),
      (1943644001335738503091704022211046586353252844418749388752078695284812, 1308807005160482139266554655300714702802968560577970602511561005610874),
      (591544099770269034079313293617319343507890993861598069567997358332319, 0),
      (632118894526094235382361878370275354812705737109233903441641174471488, 0),
      (2265558821445710899027962262310954052194588195111492077230815204100347, 0),
      (1670601558610547630352953535993848006125445873772845677676207947183398, 2703207498075728831571875057994385037199532492064661202060793535406542),
      (59016413725492940265541513470134639869533138541384933042016229931327, 0),
      (1572847226109377838237926698426063735938580821686588691367804669789071, 0),
      (245257353089105384060048356520313365940946176023190133799051735106750, 1912343596265534429268579323526687701361152570186337309947680060191553),
      (481190382875513808639130636495261392634440692125641330747859270121221, 0),
      (288494423399162588903098176323178456767876956748085685215405671969455, 0),
      (258448533777478423891815858986187403343031142106519948431491697894020, 0),
      (1246252969831455295711404327559116385613687371446503923433208899208339, 0),
      (1499250141361226796140644190381441269665212201559382455124650663596296, 0),
      (1889105299155392988211979828047010897885427441506113542080979404688472, 0),
      (2508944845246528929183997541043906271160140436256204532262502869808905, 0),
      (1489146452756291495948855726058689292017594600140159527124909711463504, 0),
      (2049531246097317703971428569394273243422178514739172807428746076180126, 0),
      (2009040504373294079036747587249660598385986507544750954380414395963377, 2820096144188148415099967788203956666323962077128195136569070758497404),
      (1750885648575202152543995396521483749794685584004976309591116421419315, 1901413630955410894702209109017452015990363047881065680083806243914096),
      (2692588874790323166137879969264261000888470057291473743878539994711882, 433196668942034986814705633194034402344939306777653327629809166188363),
      (1663240323373609557516022323894385484490869156050975593216106351899205, 0),
      (1665159728867436952979703373132224400053905506099348168076744186185677, 0),
      (1378894295939104079299447110504851277559071037609446998409903211005066, 194876503910622336936645273790788549678367874999713559729631927870767),
      (1158861100462520070851976220105048857233829839470142406454388257257790, 0),
      (1731226151275284464236219722041778381852212034812551445883948296263642, 1278468404501620704234028712506980421431140202112976409961733292273357),
      (529829301624991276517888071045926620142853444287516010429222729871853, 0),
      (1888493462211559184489685269157748368180874577927039240812416406180964, 2012127535462042189869996672176294148319362604217785436744249327045814),
      (1433768380427805452148969310050141987201694330356732813334281120265001, 2232592175843839469669445858095140421844381871847552931249876587970892),
      (334202931690199103449009237540372914180797996862550931002312376204039, 2027895949050939736637241418821501301371759085082441317911705802751541),
      (1397184218448756716661035743257552561027098424585422079708546236471768, 2080036393269444211532258451787152988112010878110878471877383446579920),
      (1169103895968167478000267476064451419766086325494831273053058909611111, 2074454822419674569499793752454511229761023695237283155548751086682591),
      (1898650704175936594910270345445282143771285442523032927307757803713401, 306644797695162345995587250346905305251190439876110120820769565436700),
      (384847181419044386013500078149301596068651350721615376213350881625375, 63370423572124564684817750816712835865369147979042886939335089753347),
      (409267785810452458381134781084599823624599563878138993835244859599443, 0),
      (763754574199260312257108608439588230756716257184101091188920368972509, 0),
      (1533658424293483098364822747188531011222299799947617390257752614338142, 0),
      (2829570411862839107354177423156890438341884133598913845171610967754526, 1191653420938641133743765280057267725337663386541001623688651120386292),
      (1622838906423646600493579605193878639268319248345958657320957946419588, 0),
      (1277250478991096262077007931640988855960438897271427200644257573662462, 2724317420997865525342573913251167333779388221720329086036394758236204),
      (475029990373018480134259905094391215898352619017620360855030895604388, 0),
      (557035196932788537233746731025683598423796352101470498512182901786811, 1368159175011306369410126072977354781345477872053332386347333211655295),
      (1508320788022257002166659850686863774354712274984752791991479189421513, 0),
      (2115233224387382063379317572273234563578244969390783132407462737226475, 1950673716726355697134648298215609952649043025091807077026520333925373),
      (2524785354133941127401537751470506779987223624205800105776462974957123, 0),
      (1079726174770438667359140417799107878702700519943782684498404722955296, 0),
      (631963036688948286714657270675555381709093825295302592176310724975999, 2199204849964999184497023857024816227075922925971120327469435732269649),
      (1128583562027188386505627052817375456830546871525527767963669045435290, 0),
      (1754222739744962160916034727700314319137155760716638738225227252198448, 0),
      (1177155758602815965394487617607673880469688205259783686851044554048055, 0),
      (2351663123851501130073611653628963868563727507923658126006699166933209, 896633625316709253100163212523056407276602065705425118337922306052191),
      (1654459248947334829170404003291730888477503780972339998622444858766643, 0),
      (1389626044057974925458283184941852479519706148793606361504350369171173, 0),
      (1472682287114316823224156157989347113296410688599948155764119971686011, 1019049850816032197015480369331429874597681784832656141745652747796481),
      (2582675032945746407123164877625101555192233272920318558112625025371253, 888339718863984823478526017520771918332743734077575136526418988941086),
      (2813323443728198889107329398036690444955469331012916102179834289869867, 1731123158558214017249197800404902307162149550052709694008961140014167),
      (2191815414335211750819908324081727604315307679645771417302622574139857, 2265986778981752873227892828305257229292487706466171876564408792041591),
      (1099718597091560390947533779345962843414710965183102187647526320507616, 686734876462985566619569507447536631820969134557484814986619634473180),
      (126470155728360963569401244148673471744200693141368824704036278755467, 0),
      (2097634134777584923427053780315097219526363041878659736950927904166015, 0),
      (2455576690608766655429648782962235507439061314558788447318954207508000, 0),
      (1236760394165691580452574441508247687120392869631317697495531480585783, 0),
      (123708909404192913718459333691839099710822772666630116053881857721221, 0),
      (1854881786719352223446100962387712957430451522571290922196443606725736, 2395562841794678279280605458485975377048407195749840633109489846333845),
      (2155836769899444388110927376304301036859589021432820601101489398535617, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime10471674514642193017856775697528033865573989485634605579565202537966184101 : Nat.Prime 10471674514642193017856775697528033865573989485634605579565202537966184101 :=
  prime_of_curve_certificate_with_inverses (q := 2908798476289498060515771027091120516913818535125491537783356564981969)
    (by decide +kernel) prime2908798476289498060515771027091120516913818535125491537783356564981969 (by decide +kernel)
    3391094784 1652970114854479885743820707292828290126840592122932027781078649642771450
    9590201216363326950265626627973800134334137937604111496664422156660646638 9619595762084516001929768622583183737130788481519441021345555121824072676
    [
      (4415339274972375547084706984442944723183730766707751746290496024798840804, 0),
      (2951226870761827250755263331613802754376680167287469029867470096659114403, 0),
      (1654132206982973007035476251551206754214475006494204500088229028971382847, 0),
      (5935857355914158232598023091368730012144402258405293090941977105464155324, 0),
      (2347334650271607375359619852732534813428507917679312930892773092502995108, 1449448713661660475371831305797306145919214037098934742409444776194344738),
      (6337293478518455382707328773503799070777659251000788437065081951026449457, 0),
      (2111145877334559971385613930538247258989803048044420664290219772881050111, 3487767091863466925889940123865507066019570831015106405053109306978959896),
      (2134572298846373970666935885421121402459710739905122612429203036197098111, 6936931756699919436272393596057915324399427468580204554398202407498909568),
      (7819671108377622254739420486804201650860508001296622903209318093768527211, 0),
      (1470828103696536535397042644029831205754096817609426000471196624503664682, 0),
      (727594082064558147811400678707692374490654539747471598483870907326878766, 0),
      (1747019978530001983837347985525893759945031923877244700626963688065677356, 6565900543609204255478845825444086094034735150774478102712416061483534958),
      (5709845802316993312801289385348885792328933021467676742799931996428585491, 0),
      (4234763996757332918758456461237345719188082659951692300024937848579177922, 0),
      (2726578561276872172674073664101368797275912019934928189060198204266038392, 9453433961604927993059798224126141396465564651943020243341660051546310159),
      (2979892004146075066694567362889613103693211423539460404103002120464075556, 0),
      (6438578820754491889214562106585397210192787056745448680736837913983869660, 0),
      (8397792523600748923649602131689939140368184959292920246651182093710281386, 0),
      (5244148452880703922248477454858873114954350685453722533209221995939654715, 0),
      (7920516077939105962956710671281399867388819663426954447270243494763401448, 8511231311227626088719236396015408873876831029731588544053190516318410540),
      (5105756699605823628086625775185455615166449485601557642438348547066624010, 5452042494867979757383167888817318926787280910165619367163040151367217790),
      (9780326488747393642033045254383137913781644902964980679821762206844822162, 0),
      (2309373266357117964322473987356265746772303924335978783089682118485428467, 0),
      (6018965948546523503920706567240873989865840928407360678845654669119580165, 0),
      (1332589578528920353333511039488431856180868347922591875353450893759483737, 0),
      (9258981083537131040602168464530356271151230265895278788322857325152898857, 1710567889763323947850804322029722602076919869212521275682870011563155729),
      (6769674965116088965038976406680054374726272972098932305103147339791199337, 5240637396099018259606154561642885147982759031150731668963750876246379259),
      (7119996851494895300581845171715627926155630686866621159017194456749871296, 0),
      (3963311769480784364440958265891000920218276823599809993185606171948003072, 6155010101144887908427202530303363826314202151657931203298565596923827060),
      (7771002099443510425944832718404557478238070206566182805220433293866120267, 0),
      (3074052607753920771929086583899382226074507210297724068946514621916210406, 8246560185506532296361423014946044707065238095762126768130685077208440930),
      (5627259475379648220658202126935929535744179984197501899302967455539189568, 9752712722667855633255650699269078218389583985690497748871190444133679691),
      (1791703449747236760475070132501470940966829225045137545834268782214845509, 2207299300818418420879497257903500110196200886532441919041016310385270669),
      (8862428058494813922897268952209728710867967509715436377709874027769404632, 5709575287599759141932634280058982379480111790172210363780948689947468984),
      (5673650855809098836707264729797459030870914524101997074830932574868211105, 0),
      (3028587786000161344520756693427086717383467216860387931102040285588037433, 10234090545359613247955861282571264207165752654117610189407025240145765539),
      (3907627459378441019302274973629599965230817265792725116901073382900055252, 5916541499329483915699071000930361512467253764845317665159504763844767331),
      (5055289597754854998613115286369399251035069966020811749277330585317341540, 0),
      (6510655087642301584397323595614191483681982205248856490678649570017231753, 0),
      (8255110599658292777462955557526579253954901681024004707417144893060385450, 0),
      (3639620732474418745533449821928137780597662876923242276463827573111996649, 0),
      (6161472456620137354816775557269778100440331488605558040520778067591506072, 4076681990154883816529476650650476587354816922256875107225190565809249877),
      (8571582916626925335137837962613724371348106226200005197414708616838964038, 3322348380509434680705183756952072539939114299422713744672223967193732273),
      (1433555580944530358623057927779114095200951730622794991728145090734076738, 9343437335775948304105056323667559442863309643696058861125390112378061243),
      (88196533149033091813077563923996472780132940001849992985597059010664049, 7910459981347423217620595531631194176784304295246771716175000830289249030),
      (507503372788562345545201948918075535064921115265301308904169914024227771, 0),
      (7659769876649110840323021805818182627947086745114412684832482163827340500, 0),
      (6171094875320388091751873842905037592064742438480652498638194119688534351, 0),
      (6387433443078955278789073584290641776625675101775513117610942167403899568, 8551694878863449212496571510544325830287359525487653046692390031897824057),
      (5110053318711890838960113309441182265857405265104858155385033847711091699, 0),
      (9679693901656919257615625562064424538252955206783429534369934448128740325, 9329232574092732759539523880839185232696630124447046360521286772717927730),
      (1593371828573428671528865785078398775667039559614100869172554470054416882, 0),
      (9573714870614542143797873072792818204717842857394939596995891705646358439, 10247575167657181043667896292634446795183336814535654936173642066128800675),
      (5871088058628353406686762264517968090845864657469382830360832962702445663, 2531795477561575889331406018680495314110101135170392576579107823100008489),
      (2340892333244570112541346199800261916122402307244604513614290390916807537, 8688103320041987449750902091025008786509449671446267800163574089614196553),
      (5807390872940170823903400274139559484739677488624049287847734189629137158, 0),
      (6912956768933806393179273289013288758802902365978531156762757039826048959, 1416261331220321437042784828131927823911023344464549852828205928581589678),
      (5369976961775349361450067927888938044742375969931283569653295843780661869, 0),
      (3839969946731230530230187874701514500513025402554127065425820435391055435, 667972990108519632690122490101499587181979412308120854651863582811498613),
      (6756865513613165535317002598921410669260550355975930208944213024662304529, 6121299355578790086164477199608347927301995918462822518649915630133830715),
      (4184680043320113399006057266197974530816668267196986315522563969872278976, 0),
      (7864279371245014948008460357044952434717650333492726395536845644096420795, 0),
      (7590854204280253992574076609403808501944724217781725579540173939691675502, 0),
      (730197970009480329514178957190638654879764736691265873165411803550945231, 0),
      (5324227444301643234623820926985377946820982536853239445344255579016835214, 0),
      (3114191618372141007828514721387406517334525473932357066710341013819498218, 0),
      (6915391527804252194508618967632053090089888215723453397285246853223207785, 0),
      (10441609405680691036754904537963272910233746403105961153327322935052985948, 0),
      (7206362470931586618473427319777986076792595132973449880515707829397297987, 750141336210761873383621482238548114113551873688401144531058707246354942),
      (7724274389119809958700415900897508890599311457699209551982804929206081883, 0),
      (4808265105449133918050262193316491409177348048372383295110907140701641119, 2384657422996341814860578082133452294165665922394205619762919756605734965),
      (1295548923215402161773710664454613099384778933957110724693233145022561989, 0),
      (7917394386030479934109515443896950301122801842215969061827874965290420896, 4509043314996029810691721028189885991298261881361473377199417661750101296),
      (3793935838400483196082972692350147351336829349265737229341251730017891152, 5480640347537439947188839113230556237371451692453526908618008688590063420),
      (3000438317525574722935254992591956192725906613639874288028965551199277017, 2187934768268127699856424940558830722433425649723183267252314891769215919),
      (1224031867509994447806902071602826188752776361328288506752000709694182471, 1503532962186544139676824262901743538609898097560052302612585247134334946),
      (1214575768457476819716934189556741477233997425075371144461322680369447224, 0),
      (6127291534518774663610484070713384422885622961206284110168996947750199406, 0),
      (4424035776956421597408848934393060261728430707641069079470653901532877271, 0),
      (5343346509555275508607550073989174324186775494122065930072103648097597939, 0),
      (7197897307597629156153475708332028211285974416233241922752156958989212828, 73332344907356852589900004598512641517085541638720291213492125306886270),
      (1800387867380423767683497520461999709868228854268778034739558965021719531, 0),
      (5509189902949568919734226878523565838802960274984548880535314507671966160, 0),
      (4603760931414755102681031383887378006041889795168870785280678818255944432, 1181203905817728157136584829324931215413273395624526547779989574372471067),
      (6619433616612287959634715094295097860399973150504512410959150656861216214, 5143343862240083853353543484416432892091792017660476220861186368739555024),
      (7628724142886041391760948542762700617234416119778741679406052234006686322, 0),
      (2991224659067063989313838675421933572804681816045114000652817547057095905, 8183379493811705154130706503856483917700568681210093887818036351560985665),
      (7192957438141627709041309009623918832035301080165925553517220132208726457, 0),
      (383314352790822479827623441107685215562267331810868930981416598104055338, 0),
      (1357670564103742102838581668326574473482026931509568305299752494198674486, 8633468711990398873958454078675481043776816906619131345732443577686066963),
      (2939825436011533589972386792187607705484813326973013872817205974324389705, 7381106106456635939674465686124635918165982589375091009951735950431762415),
      (6774314010756732132087707958883777131442330249529892922845941857547007274, 2943128724275290754444232194158968135033274011736111751498471785831269189),
      (9395956523012568325839775387347680034096138579398373430505297997672864737, 0),
      (2723488195490808755691242550010670531385585996499216577195771615259664323, 0),
      (7966437607774663513485037801866258687381279772456560064993915703640776765, 7900758065233468844239787632026536049069591651916654146538713688882652716),
      (413476091065910585310734339481414325300353252106339564185046329437362515, 0),
      (10037932625910516961501704415344686659233352475619566633466492104821022641, 9314242290556164247311287519532699338980999833558321659639488418039517515),
      (1732489161633288899653813321782455189578470629420923882274438585396473239, 0),
      (5112827340787469994314374305658684394049987975607999398075767683420373376, 6382861232365540446093158511836429379128007166681914195359568106388931561),
      (9307090311374917369012581826830435993230149959545824483677145613466019316, 0),
      (1907070659220800829754553681607906159940480338194226736063319118224127756, 0),
      (7340080635330531686159506639334575416203563294458821118726712623502234289, 0),
      (7184598587931702353855939107555981577177621339053448437010531825000789782, 10432846412158469715377004025010821345070716286859754475847165708311981364),
      (8600246593025598050721287091790253032957072131768034376211404280200632799, 3817077586591407631329402071258760256476973888654047108672023537207534569),
      (6325794540203393665254682909273292475210049680490344744740021163637444667, 8809227427754000280053517725543747023025730708753678605143332726303410525),
      (4304289648191911108879778642432532275043452700077646355447701910388964935, 5216522774604316356188078986518769029410137188533606046810506262201571388),
      (7524355958940417676518841550421608721089231566357500822874459960577034343, 0),
      (7208827343513524757093219669486709328247137111729427414890039271743863987, 1603427119943833727535289388864651198352101545820485542589040031829058848),
      (6188527411470873119455946189933597951395596228448664038351900790533442976, 0),
      (9154978557248605830178800144614397708773821014933170986504075091526664009, 735209410601990246436460117012660856630391102997228365424272060315281544),
      (3977175025994832018662224535788692963788772330121979761697443137397835027, 6402461270503056990119210818161839624859082097131859461095998493701377499),
      (6116132748443492080289530663973587179707225612654145867773430186913406832, 0),
      (9978065182947202472349572130421000627763049700931096271375419439971252630, 0),
      (170861643064290125895816150524518381368429807087726397178039208252164672, 442513283193869114150780050708113517101628027761443858752954367127559277),
      (9649382493850995160969383417854762972865027879895936694642489218888718770, 0),
      (6395283094238286731372288749652278333102741607420739529514825243730622126, 0),
      (2679985660722286178077136055000810047164130848580662539194915463726284842, 0),
      (8181176420047430351958578654911534954030386066998267923744091965408603717, 4207472801094993306421704278054780829570854044014207001877316792160770486),
      (928383133582157543653418564342844409869383432461457023660541702199149223, 9048457668711410176547400810701074210351889485341856989769779178957937488),
      (1824032710145438620974268735865226231761567976846888798328171378168424615, 6377985912231860210952997109014120701539123840174318256768972034175691782),
      (10066811054220890659190003233682962298421118668032744112085212828841603151, 10358698753584673306763324325454376542815551879528436155124063500903042669),
      (9155845142478333113577999017629336848801922396744739467714813895184179524, 0),
      (5705663250957742909826313377823923963051824643045811822968223574925355608, 0),
      (7167649564947317496836486118259844395029323985926693754451783179733565401, 8433809380211379478070853522120090246355444398641447303037101997145330820),
      (4776514027416281210523705376936518356836581885605045079316602048469745199, 8323762966256910022738816092857276346169065652627886484772232993331856266),
      (6965554911462920163533123364223229519702707390655642701180661019261982269, 9645759689709208226969234187285233377525841644344590365164809800049346866),
      (5086601391582099601139359440767878869828171594450708609958572975594602712, 5095071249813461468448645491494944515924745970157569206801865986804380540),
      (7703423369039175054172774935567501014324909514443625952026921650729093235, 0),
      (3151770745122644713894167600487670960857745618797174967488440867239006657, 0),
      (1068323016288718715446376915105772985244420318848902438561399579314740355, 2492308646300437524217144209858404394658634645970533526719031074051708124),
      (2032264159827515204959248584983232602304715229354848852989165600933766952, 0),
      (5309882591980059440182507614404113100376969611034036650615579095283384390, 0),
      (971121433782080673699026864978627623704364538892587023578192903169715472, 385805175266050470398445656123206216062375360370180623346776526658581927),
      (1103675181733767893481723608481710505108068344338615817090983622655728024, 0),
      (9994516463491669444995421202403867572064759265343552542438196305193374500, 0),
      (3030314197066815692790886719079823764045461813727638730981408135968815885, 0),
      (1381357886182511429824219020827424255111516464584348558577035804182890993, 4470341698362006351604674203579240103836854532858089343208240698048611048),
      (5129605982197375404052327822016499007233633025358116490008473563202462331, 8848847037843595610082358302487085816603909265810685554635301702967574196),
      (8826272468959760344842244428333059602748044374465828460745579420207371568, 0),
      (4871234297184655957486959667007129159590532128059974972642355046880171555, 0),
      (7692931320134458968459621352240250279373489173676522313821015633993496540, 9180861583430573655194309019650555948240719633645377883569693280246902175),
      (4544840198590398946456117493814161421284122785463446994630717342184485153, 0),
      (9117139152150539731483221762405207335892290228804728466569230322760338886, 0),
      (2701936552757853482385716570441198698250944047232966311285591464293290146, 10045561932174000434695792985006481413268320780629383044493097946621701757),
      (522128081521939106121249801246274974308439613761984327617587223291385430, 418870284478951593275166999890758973290830415121343063952914944539125918),
      (6037385221980112070131905328226508031842639092651798533565188082365778420, 0),
      (7462895169615197509262304871567425475578407355905888215280501328399947296, 8307139924583171450452855553861716080921183267314704047478441194778423622),
      (739189397215912620811384344734267667576955497787708785280435322875837042, 9407628368394162893094863965132905356398000497617114819000443056531632080),
      (4984068287341692840422289035907165637788716827234349977542778153645130834, 0),
      (1353572892635818250636664639490912609602149582966156884359034473007841941, 3024365615319237626382117127400730098431939539327836574844163112086308842),
      (6040618745578196892403494257900486120659524586468223599390603095807573719, 4938927013880502339771346895732888086041502212622402905953028411641643951),
      (3384875400830192548340430031715226695937831383488658339826216218206434718, 0),
      (816401902078775344995093192771560018961245446783323599223165309194037547, 0),
      (4224976287582720402666730332787038848137770935898544580310856476320321181, 0),
      (2890976666518905223426179025904801082338264254042298440080058234524422395, 566701185486600043632135827011958550009535752366319325272363190160272400),
      (5680412225184620332441934392566246565128198040316732280759140008273631218, 2441976226899635885703857153402452088946018286337462699743760324365750994),
      (6388717598210312044045276983522287653358256303762607535647406934426788554, 0),
      (2135333073283117117986246678716625697623504327012039760135257296073654007, 2168971844266039671492428677318618027604547671666389836191317147952427431),
      (9338181782791713924263792231717668943684145964542633913941071056253428271, 0),
      (5955310003334046802740915061990135591547624345236108420393746176927220869, 0),
      (2970357769852125687225805189618333611839785163359276182229193509863979338, 0),
      (4444248451702971398175076550453046010524425583651986399082960594206408354, 1289241658166100839278546644268451472777278477758550702649173632950900614),
      (4331494848829428074308340663944184305327134762177079365578942963707262249, 10211087897614061697694694278441926270281204385220221971167101723482666812),
      (997423723437141290526357066325096106254674213194600400567571774478866601, 0),
      (239632603619914452412934451554031771623028753267960737808063476456795639, 0),
      (553578432050293554652448142118091015598617883900113099443657214667177135, 0),
      (10118708121763350349978634756935505375107268947681056373796335684980112639, 9029544571970642931369076576130843218117572069603727674922424752747054864),
      (1116634865888174643069442474262196137978852936791387495948614609908232913, 6291210290869199630066441447153405610127466373019996744503825013650764134),
      (2865528775951487262478027865506035217710261609751940398966590785132183882, 0),
      (10191343027103824546365370045846286533293532016051084390049204265569647226, 8032622948438133009873015707603218283936937212093289423283808831080583065),
      (7712707229344105094525290542087086735704650712816874019134883607104433920, 0),
      (2589719294028814901012085204672777675904375840203805514231185934613478095, 5261742762725100115134905333422327722517107631817530875276720320848200834),
      (3743821337033444233306733119539178261110638956686392804347099532828648604, 0),
      (753400016907382769608850340972852703818649475463379758737897023363099348, 0),
      (3160419613569082624587945974175365212197578851623868291375082093716036252, 0),
      (7488920831860799885828200675643040577815369382713141459460480919289810777, 0),
      (6455495245786861084700918124275349199453662719391605928933990989091177141, 8337440996649011507956991406227818351746125520760303249253325853478313948),
      (10355506275483731581558524642987541631037621964372585049872892932727540250, 3970469775062918057034338162465568047965748525765500306702329510910639256),
      (7044692020163911260002984620322741122386362819228372652822601453020212787, 0),
      (2858522010998090912980765911574860254028122193855140933618815155813266561, 0),
      (264228851973275246575225084026505021433988945616867438966441013252447952, 0),
      (9703952378667633072833079566159313515821065025986002691576443114889704729, 0),
      (6481557446100264097935876002961062171261533676125304284394612153135018564, 3455380527975677777261323805998866149113545011580884652093907943444349922),
      (6758553026348626406000646454731567637570009386017959523079590896591481603, 561856176955969159090444856871651153218799939039982160879991283949059429),
      (8027927809266273779120468621808087922512928382128028080826606428057751299, 0),
      (8014929450149005274401273907281245597102282903216065639943366997581116827, 2952227539204966472646585040713415916505572339196810942439498503521525391),
      (5419880478089265536706990927291113847678194464009650430779468593240040183, 8670275273640906315312960047944201371277094046858042141578452471322308574),
      (4917052614216526520983437758464386169981713888097146581791712556522031581, 8925756114677808238466944541119363534440220111349348067030303957676466739),
      (3743193798163340872102362580426431632041421567637171753491986512945075119, 468675443425659200939228611126870776628520243844293680123277297448823785),
      (6909795254689925530205215657153755246073528477656559062383544857873182903, 0),
      (1257897334639610809672106265716112037218776600052079787623232725980026281, 0),
      (9055600023439845535126930193466604259934274628003555726648498412272684504, 0),
      (8641150404537190795989305383047933742699063307747350742712078227105953271, 1893480231804243528180549229505652630289536779878311721898789542093549713),
      (166138918348667332833362272604746860522771466097198347977230772298535062, 0),
      (8850395553522601309522655569779582606945980461581836505797734295021936863, 0),
      (899321839875869450301892437125884051313852323295972075756631775378115074, 0),
      (2175699523471010093967073616965188494976184913132825957934797682834510761, 6683805697622329983988503365667871318824562358553354423819335402084980329),
      (1969569614578183292120322910370844336012793382027590188292619417086837492, 0),
      (6593839960517914560621796100970962386787941434037703095928359249367925179, 2081506696631116518239121183069039059588049602985490047787560915845126545),
      (5806490095111270084783232481340878515152144617675918310163145423062622444, 2043703597351951652940524788231714502499950674997900036229658715727491514),
      (10008500809885044936042148518440842942127324785330756690203984959408309256, 2945351835078427610148808276938850856847980389749811975053086616853303187),
      (656394434972508115470554078264777776072394771517085079899077013128428142, 9903763984543634378460300117104115633104322386856856378681467292702422897),
      (9027851808592227395842799480922655340794180271222126147586208318750220922, 5205774044135910023786221306270637738851636498729400558257434048667215672),
      (93883356527017717800615299453991565893672190917279963005294895233519892, 0),
      (1727955914891345215441516970976775675146254008959700332910379544634603689, 0),
      (3426194145206279195785086924903900591105128100159826564982661161054799293, 5640274574347899881618010397319161059070963101224509426332103276355841653),
      (266912651450166201433837900094163974558210871321854714041886164095253392, 2457567934856699883138011277505028472099575600399505707258063903488919388),
      (5683855684145899438761912776851963304820569688410555630004771865413450291, 0),
      (7884562662083348291132951224642291138075974353661743714974090852622032499, 10233737326766343767684154975454482413370777031338860812515983496668393890),
      (8654572901828607039100646034042265372295755585485161070008578227959329133, 0),
      (10311112355936327395576354863992485669836738753853356580512567883600908461, 0),
      (7930200461867061413348949683244648145214218078771832456041018451625473836, 0),
      (4727300702692560860625792362548083921674029278111328965922132092024346899, 7523875952113698890019809794728729750038672633618584306384119326767061877),
      (8047634666528023767107036528590444751217820573686158795911735662340704263, 8187841317488902606051834611490916293775228008331898160351693572112120166),
      (90847399827824826465456492148124343204140342706348162647222396571833577, 0),
      (7465037240695409863622005591049089329867504863491867002735512041554983085, 1579285897971065701831554638612692849005834113336965017241835914517320287),
      (439562322980837598227262294460448301741348421011724695114858595233829685, 0),
      (6039623445804231180061582395454245657527500173533483119157124079174009203, 0),
      (5945445300039184239004964087405138382426200569546322711937233582569549679, 4057885104048182022280219905978315004102115971433194836662709760135394509),
      (1965861941525150439091247696083045105093668269780651569465739282625230063, 0),
      (34038827342065765682749323581410607762404567822424715995022031702761652, 0),
      (3142774952727418048935707248390063706200374526163803227262176445250356308, 5752273778476714818830369726109676363527623459647527624963572857261655156),
      (7906455708802494463750477718861405723441531761002487809532031477338779158, 8813477700661907043638728568806794438379470820337138774186557178282510603),
      (6115770797975417093053784272115437558444893753740319415032763440851628289, 5531904877726711306330370680040121311663467064752175491550630404520691436),
      (7408267807697158745021535151385884017491573319230566369606951561354658150, 10363550308908323977676577465896365735396412767041511803690197562814339811),
      (8577040594803516498584074172477335460253954457558519313191190562074216207, 8033914685020595624945120327489114034322595823596177802302708976491472428),
      (2637554107767411137382830935788221146768975289496252631445359431091178550, 0),
      (2657706250291263648661008687304443530685610362292271788839979994198021307, 2960426251827589135547194554782186236313491884870349082301353657346142196),
      (1728434610948741463985645953105950971916504007255974397884485532620264361, 0),
      (3177769914219805233407337582217303723107065222220907348458768380507983251, 3563033009028925374770476052673028094458303811950968090018676328978635546),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4858856974793977560285543923653007713496913052070053760369555609616220973081 : Nat.Prime 4858856974793977560285543923653007713496913052070053760369555609616220973081 :=
  prime_of_curve_certificate_with_inverses (q := 10471674514642193017856775697528033865573989485634605579565202537966184101)
    (by decide +kernel) prime10471674514642193017856775697528033865573989485634605579565202537966184101 (by decide +kernel)
    4858856974793977560285543923653007713496913052070053760369555609616169305206 4858856974793977560285543923653007713496913052070053760369555609440446862331
    4270782084389848762258873673189769763150148833234609142367828552501323597293 3894026429974746365462966188655644260551060652661867342405472427813781766293
    [
      (3704716542447145697694498617674726345329164097679068087859710763798097215238, 0),
      (2175069643462422057362019053891054665634500994974504067262940089514193398146, 0),
      (3374542238206962655248193566399596259019206854838967990963445336345101550803, 2469888419178669217745240838527715057756776492505409203962414993546397264651),
      (3389895591506753335992354499425318196320683118785928721012844008716335160723, 0),
      (3920434419526238120487173032894692740395437750256553848169216160024063268800, 0),
      (1990540280736718202620886369721104103310119284618100705730852917601633282202, 3673049445836474718811362946590207836284542036067799803003346316934246094388),
      (4678543838913603348563452770661593768386372283624367708204607276876708172737, 0),
      (2042702293470635372905138832010971204478765638367582806464474679112329624483, 2549827170352174147660410054121577738743883335055223003963213900605267436858),
      (3096774353907428728448327341818247028249604328782769411243367719327747211515, 0),
      (1911302208721250974317514922243845262478292505648971141541293668018760962160, 4330682663418927898421448687220025430297650228757554584163753014545587008380),
      (1862392720099883238484747315668942086413548271893909794343283962107366525420, 3540565700694905362583365038058236699695609747568143948591496960086591144952),
      (2266604808902476994805352815845633556488172144944939011409686828744820279297, 0),
      (490282475247413378335383931370224081761958204338554365079031065597775248712, 0),
      (577445936675017738781085580703973075750027541868359738927452258238910407251, 2761131342716736894784360874029608329139829195434555265831383211595256125904),
      (3030287068443843575517532705531321205622572248569270234134060948375417662193, 0),
      (362231873290541308379490251587954768926474406743826338205047198155935522973, 1050084364418109217084156440960553729397385970584749284504836777706685065544),
      (552633549692409551834369996246960558415888148419156378719283164860623106068, 2158334052410745302924385805440461502202136308501177802683537986433688286189),
      (4139518936775977452243120008177580850397255864326482759309855955237111555751, 34786332481092098344613428765031750673675117982362759804266723303738367833),
      (3515613754072453695322989795253530861039830804613461666313222986314676596982, 0),
      (2612531562057530167184079834860302951891924733868921510869180489441340923688, 3004332687833679857794485397499002463544670113240892773374507872451674391279),
      (3035894241382684679049675928963982015381561907008006345674945899009176989217, 0),
      (4520663087411627148412691976390914156464037746869600785374456615987842309591, 973054165165771312100609124775124322609292866198662796130506101381935871657),
      (4036207795642821531605602674661463656093590130633830832339563575220396538028, 3793108278146906305490857691943725512068424387620559161180151422115742250752),
      (3132725434793090040700899078314995846887188624521899192551219297306842646828, 3373217623073696916671369233584612454594714600286736028094116835453504523883),
      (1631797592470703319841390910613095935454915262717233741993808531444561089840, 0),
      (3720930605602553602097337614186581910823231250764530348195873900268055156026, 999806992124259205319382392419173259392955555271148401175501138537352969909),
      (2364400983369344588587447322039796877716100997754522382300636947630690815332, 2618844058623846593055148715775736091102908097574953030779339563472750200562),
      (4488571773376940376034413484272245338571549277263245486098305546156213441707, 518911415756598466813212624095637100112772470029572005410374000402143263655),
      (4327385079591980418723970976100554637148080858065630390528193860916128283777, 0),
      (19495616530646009881335086097688229805393571655879515190615081709066466668, 260394380745669515584953358847652258725758988727051944142009914362527307953),
      (3934406064759395120583536358524396972047030574136106040209803286925459604544, 1917379249741164310286588535355510160511438450262366570942822801803095570358),
      (468617852224166619784126875627186755470662415827722905267065477112446751131, 4528238351777701445716151927980743758782299746594999698996185120505869889566),
      (3220659265085850087825099094768952520779127329238588001483434752433047596683, 0),
      (194974001131684620691358792559133683559610432521021538296850974219186845368, 0),
      (503248097311301906551042795459543552050051483752661732301213382195125374228, 0),
      (4464563237121944239923119839257836013643866247997139012346815335482617540859, 3822374731954609759092062740205261179612338838600149895016351567427572961866),
      (3862135149357743307241587764138699466107922813153554840778565717596969098469, 2791788370905836514022187702118464483387743581412426655131904712180928263890),
      (2033301287298131880286512883468506824800589410200768016775136035920224834041, 2390583924163606681835750165156102572986255924278077704756567020919503165367),
      (723887265035250791685726420203209973146984438504112909418740725002746229934, 2925350426496827468993350992277251086005359844025838540173202243851522480923),
      (559137926762834058723530496377764923097860178333088561695553358342173113825, 0),
      (2620361652126837243271525695238104442541057800569410520168591206571491968603, 0),
      (44581337867458069295905414819534221139879818074178751928209599696711785072, 0),
      (1127430271893195892259507086996333389032902936017367190895067914446896623112, 0),
      (1072649517711683828571481614140044505868502835044828883303262779566978469878, 0),
      (2527608015056322169653779530663564627824757402444897777022001702225291851009, 0),
      (3858895212579956607327155989163601638070192086983287703124505654470347550331, 0),
      (4395308146290442032158724154909546139864148701795279038684402054833667782986, 3385344569473925553104861041693640437510839978111101086850066407918866532429),
      (925263362245419910574833581228675384831567684177547839153104299827694561604, 4488306082887767738995688694685813197095015358764290114836489557683402419950),
      (4126381731434289468997292924566277221634691507954137699895316674591104326996, 0),
      (4134641406770278544888617653621532047740643110962496528649487189995563366958, 3362238314491437417505801768863067486947959213635754383451220279378251274054),
      (185373967510966666333999083605661365979820424179001206024906626098038864401, 0),
      (3409370870857770192675123544332255640530099909331211044298866146589668496246, 2033224744717805151641280776003801508459232894687665484625497389014002702888),
      (3331760609309094795992260752741639095054075236432332475176035662604334613266, 0),
      (1923868285459498515818583838416489156540359230046574205204701003947518622775, 355888396534788973344911853441869195132936283630349226345790247551750241988),
      (11323860776657204420826180160714140809777188802142906613157182575221207482, 2285141768954901500223451461047655890442920086330871903522027032972034309998),
      (3225833355806469394064426954085302087516228457432694921273778951765142011353, 0),
      (1641811234145792662237518926657847987984152524616820379544561482041765221922, 0),
      (671809835776838809859707523375791891864208539237501142563252019240396958478, 3176090762562536178632448697323596335079413647405022472807952236567323635449),
      (4109914584954985235850635581638447084087201255899296602330151837018525866584, 456951795617579628408295797804961792906428496502600607545278959104579796171),
      (227212815513144398549614814066667073814961412895657505453121142974946096238, 0),
      (2389740844093220382281601033892347934254297542996314259373299261133153156885, 0),
      (3296423013974549007122497800220870011255009948096204070732621283296087369983, 1928768740846765815784983053802370452895161151045398721925972684252549742747),
      (3911608455710771201417684108789468713377291637730410107339319964270728142618, 3294939389864177410124274869265785459486953839616903976214214749067853845410),
      (820578722622309028100758595242301537325192421056277263410384622787903227364, 17268877485347954982509835894745007407958661040616035761722532672534166999),
      (126664552066805441925225481134708356367012896509559389686881537623473002292, 3163875504790909868737706084156153573042078909857782051858285652722005718920),
      (407406390857755419530733735855969749419637952829176164968650186537263558879, 0),
      (279382747428007140709639323439031090168938603241075998397744318817410022267, 0),
      (2918437071538006229273751434327557555979387447959075071403460046832906348785, 1638321004288914844927131522268678913192861598589917898457491553298710222484),
      (291526861499318946177227291356425469455895614240194846355497049812747336534, 3637603988513985971388823738354760574046175082056564458840148374785605385751),
      (4313569825603923147880692044494213345082122700126746166747546247482954828941, 0),
      (3130976877801332675444996826380637052287761765594744437301492727273976609352, 0),
      (4310395888835568932361821840041584228074130803739394359133821805771578028725, 0),
      (1415007087551116652578970052300201356285567655583676051161690051949924073128, 137876610370329827866963085805802670046156314132597782586788543310636514439),
      (3793330548799470141215346604126517640423827780901384542502552848121809741038, 1775812332021246974078732895610014611219434617993592498308066662063425395651),
      (3409503121743390018297187600479104260739101138380632063023647207007137682089, 677558723913644489130136339002297532971572995000141935134440565952469729399),
      (2084017566379254550434192308268321108423860964720219472112771744003344147188, 0),
      (4806357393658883768261352887980348101066800806016502571105008110304250960445, 0),
      (3539806589156753786824727257190896296099888052678052543173949635837641074860, 0),
      (1225203594457258802678760786558206317142272576638898230541678428266101393572, 3608123471411633464319903129752835010794527973957375933379734211939475257455),
      (3639066509797383820928318211451670289892954003640908927163019858454447455726, 0),
      (1147498841170911548592435646877302668327253588553971208065570493802868888787, 4485719278903393105103071530223131508516278799004030936622010504040930193308),
      (3299696628523116678311543959307093554183363869793066253948437604341832125582, 1781477842882314848876991219425201470454135712864717985238019500239037215208),
      (1401743470812089170595311763612380996195922655666756666838317648099326103928, 2101139718275772367450590771953357724382126687008816441412074793829008652006),
      (1798964529075962876009180946859261910557051091922217562870449139425727904979, 2938902635503245682938605913096699193218797844799312463031152171600921695848),
      (4168356033793021276631844540589234638209059855497597482567543103388795419933, 0),
      (1508115284147657034062288031920294776381016017127663067985686298110560088721, 2689143409162281948080032537202208166099245381351188354648154363366543593469),
      (215299091663115754230947690662131536053312020607403974388833417824047304988, 1879008336563572583770412612122121122615317316378476988026526676462469864693),
      (3743023573967317046203139839707353106682268479356128887589232449637322707599, 3098269270612748660004248705407474326877457907070195463291922486157338289349),
      (3947922878399109128227409033971826111698217202352918213008739954399566316352, 4186904955649673201471834590602825326843919189544460054509144122601788233449),
      (2715721229740054600966440002674195244958047242507673891790213571078499946703, 1495984027292021814254676693807594540673729147702826553710821081277486930686),
      (2497118210248285882820924548244156095137925644887008872451546378746616185660, 1456254896497837406195136058020565325071038420599238147748323826810422065138),
      (2894283480265866650661478130240190845462984935543293033488033840588210407676, 42020022006606394276755543254596835236936584114781504345814470308693667985),
      (4747331919172182746836750102632498907646096237773475669195245818703113644836, 1916911793273355108906194558572079254137122491570996821948476105303323273929),
      (1329793486595565976524646661284351659250860259540402485492239052385652198058, 1976574324082519918818975454737322123182210091071398847631789176000424944693),
      (1508637606875870574431871312941415254264505425606307687257496142752353308930, 1197475082138594463067012703679112163406468826130722145792811060080977299764),
      (3572559761303338894312943286436905298243270463322065822090027333966506094863, 0),
      (3795008211361729540556426942268357202835715906874339599882300041056053696800, 1186029038504199644730760625602114628970533820121632576244646984236719544018),
      (2156891470030009737722448900977542974990548889813507150122654783006346775604, 0),
      (4057316722627735853191823499215663619911396007503294588619325727695549629815, 1808217218710790468638796889483922841107695794108570241985262156184629844676),
      (1780834147303635553366863988961868010862136811437922845643771222958451032567, 2778575453563943335812726257164083183462130427477610786708742772937951644459),
      (346044193455308284757999921012444676770387841998966427266445646555844382545, 784502905448656531967471457490844532393988712455516289499134272760396098253),
      (2002953623191449308964592756774926655585553434963839238469575030496436560828, 0),
      (301918529015371651271559859962138822585226804172834851716258299080786101117, 0),
      (230241300698110304814830194295850122456066098985407248853103916970651247876, 4357540707635049671365878537701405634674416450159478976672597575679813694670),
      (743612299037409433496576897827079812973062397202861791318721369274746582106, 4598834897354308365900786644345513081977790124689737552701763521613240703189),
      (1135736827618943988599357549781697952661532916086019411174315441285015066937, 0),
      (2306651977337435057730542409286372411278980129172389160098470162768404737140, 1721217335308193333629313897228166644399521312920192053658826915690487686809),
      (871914278801694957923384743677452976570364910114394161362358086290851638619, 4560471847123069090007376808902959331758670226079773926320254142664195210223),
      (4749827687419917769764616835995574516233581955629109649060372865142061798040, 0),
      (3469954434253045337161095457418131896739225200357664577802145060494938846140, 362153127254861508331872091369868423245165816448005088935426581245716235443),
      (2394204957252259934674603255941940274681559762571078752877476752482752938337, 0),
      (1672658782345847178037581674660196435037833821343876461260630167811877298253, 2502162627076477215626795556052609250397730364986598252789852145593778722881),
      (4592761692274816846078952562816182750986893503026374209120559465999164015727, 3602860723293284202078094240909777296970804293183352351285094932657243162108),
      (625941566875280237974183990309281127925718667442054283809832185087236669544, 0),
      (3573744357861161360101402924101634899647514703839821599464947698181478565937, 0),
      (3650627883642437217303683542599829932378463372775234847128304932687407870690, 0),
      (1830331472448479455023321927054119682746783596752987388688610034721232124159, 1610425488007615909547932646751805650821590946562203079358116976412428749415),
      (4352396070568694491603749671121714153584409669921812170058766994175460975844, 0),
      (198631440952257807860393743453347989900228821627660001331066484986596688125, 0),
      (1314670455668301453333373486305694873286092332274964286927419988074360663939, 3934289906004516352165354865634334934561516880589039114702744529710346761881),
      (4855197596144300238730628399667767770943477566402244277493148099529543392995, 163294204351364900677611376309290850376406568896181635934544932800973138483),
      (1367200115652485143061797284581174920989077345230227841568968862614176222420, 3435674273496525535189829051438220419432742930804862636984794266031357138065),
      (2311186420585815217859526312243334771308044671402604513409766676410413925614, 0),
      (4252020075127181575367447851331170740683685567483489121955101530604950732864, 0),
      (1950674411459984397675719887132055616804589198330644638774440546749192022468, 0),
      (4465139861232432477424506842047850269822135351623778464165943828948384868305, 0),
      (4076378746561574251104958273091553926381300073485759004365750426032339212158, 0),
      (610789925564971749539149958595469734236499546793881978689134989658031691807, 0),
      (3333082185066971363608161893319422724906551021165167097467311123552019176549, 0),
      (2199606120052840255369755481058435433102068677827949074026681657527528820958, 3846899925963688682000700764502427532504109091434022585157289118159029845281),
      (4428080690384542560285526008803038140516393470889080403138504810032392912721, 0),
      (4587562342190789575970759458211524998330254982770916886586941453230488904614, 0),
      (853609339175676534936181468177356819419878768935675346272372757921095715701, 810102614585661754565725135974577314568577532669158816926528065479431959598),
      (3483662294831383177555324195824258169285322294782767847786399270816635855810, 0),
      (3309742447146210339134770952851032451932311736408129900739283106168922695759, 3393493060685410651377665149624954962418769657916305639435666858289339341995),
      (559286172052425750649826685826721674836498192763377350483183769284266778058, 1722178577315918026048429561184316432095357247521666725772652146587488384099),
      (2541532467883379133249185337496621376973496401656649940189700207006322365824, 545829364100026080280843761937117933192891131786728505816029032937876782949),
      (2026733982376816410053727477713213207369428369872459886645090644442450069881, 1255191824106013596570390658857035133372718787525913308552247898107973204856),
      (1458918181594718444351050240681059764205478211050894272049523989150461761212, 0),
      (4129702458789728133336032575145301452963275878364199577736203107645144544116, 0),
      (2983973365510954865679884607511344724113932273769898545776139224705857719764, 1251079819210267642093838913835940613916456769470492186560652749949533092779),
      (1484759682680490320378441011275707535643595870693942981007337659700386519532, 75759043816592607285554167820192124864990154898616581908738623559039151948),
      (484092607238691625722485152763090234008884165575423980936842238191144928813, 0),
      (3793915707050343686983913669237519573158752432508024976375878909947915305750, 0),
      (3531760865744674397608408449010680763527972159338661153281546783699456230491, 0),
      (1612273302468857221591097867586717738588852348318553144468364851101797223573, 0),
      (4418917793014283216028700912660644007877718741291959090795557982828333381529, 652172926011385836347549734335254512732180192689803355822653624440739952129),
      (3449724609176885903020070912277295399244697771366470986180886923237939770415, 0),
      (516545220283887066884703371419476824446812382383397685500989044319268253072, 0),
      (2090634017946594705658188838242571519344091664509121384522277444009427485917, 2616575985799756299982588437695594168909489685157676505049895974423110321210),
      (4538134841975879693125802697086744883040080588723555806348580789612143327523, 2553483918108758803213215267999531326095663661248874216041242975710274868321),
      (2489450142024760539032663903570116109491860609950573116892125111576674512971, 2421495268716583842724337664468654212988224090757245152738915498937215831222),
      (2022934846797555254130796656183140792808312689950257099315232628754991307350, 0),
      (185570031644984884549140112150603689287304029933555727627962781324921528904, 0),
      (2242207851638076911205230112733563028329055871538318163659819976139124440188, 2159086124455003694320314648757955717770282199706418044303278222553718731636),
      (4459563808883422991602160112036667800603338548975009636799851689064723217129, 0),
      (1873983601785179255429391677926560661849434633044484102900983191856522861744, 0),
      (496825191803249459916639905601249796238309658262885523434324317287177623813, 0),
      (4607240597434675869806168162152576928679024756311822527435576877255390483841, 2416488462497259883468256815060255512477144494851402369058917413924352362403),
      (280550074353706599591820346069758312492846801540061705190335063283076966856, 3688923308026643504129936415609094701001668570285047966747657379152240722804),
      (773067899789737531197787788279889754387416571846809281504368766933197317022, 0),
      (3759924864080314362256502025877974506735991310368221189044468257220428188590, 0),
      (4300353538105392738262437394696543783656727289018626509730254081178147152497, 0),
      (34187419767215987046857555627792902438633875072655449085299435984999386953, 0),
      (1652306535281160168367986152855879416311076186326472457783800850558788638670, 397736757849439241606364983198894742916695028211437159111604675575282686691),
      (412848001251660684729711595449534712637562995268984417252563722823353367090, 0),
      (1845228591655476888686691189949406241195460870147178272711761861467289336237, 2410630241037533584631400140725691996623770862814998896240071801111411131960),
      (1932161719102486548254652398491322094514722077121320607634906971835019487802, 3879036673472119113572856005900269548057524162723772653562789195829106942166),
      (2734528805683542335121953931585007068126572609899616199765256412821877921273, 0),
      (1823713148364566727638451503820487958726350024749345198148490512308963608268, 4277968564659650403822687949144966922360788615011401051378602613135685186576),
      (213945831509264094520889437245527044642166067478639759945457798874703499637, 0),
      (1166649176265961631045580800419769921184410055170822090176670698479588253638, 0),
      (4735078658201263383006524821346970981324797649659691756159472268469242396095, 0),
      (2907081301361824435947673322911760082025209557801982169641282658738524172805, 0),
      (632339512460861107189135980656217822275762058486338985960034255034400981330, 0),
      (861283143444854514013612649730265843711004750053012570956494585585746742357, 3455929126091591092945782771619069885231295042434401307954203768810067614071),
      (996723201281975188724749065404433127072587264974984717543704752064635664692, 1811485625820077890713854616778003082949049466266713602646417756986866142943),
      (4501711091605096410140651564677494916892660556449503411178954793778357344451, 3297587788386123648570883883972216697391776119736868609500904760687077918858),
      (2457981417061665891281756101468411964631608247643546666486234334400264833353, 69786101814672415494535929853036653953866762180853041319406068645430933848),
      (2485126251721910857152366827031907190709260896136438933038089368431225260760, 0),
      (472229399191211770625752147969076783571673001983197457967102361261483787467, 0),
      (2275893969461237281057379319621540106337891998927123291761155758329108339361, 0),
      (280594389034143229970374109970878735053788677298828308016110604248156652885, 3057726280840595801238354585761906553447392833402351629164759866613731646779),
      (1819362513785165230721756843941636395944556629764155365832919590993757405963, 233363220661261304122424227845036055787111539950653651262936529039033036856),
      (868342568433340093360469483147688385929495177785340711221868469379761129999, 0),
      (1645726715795438911253159063763397871139583153813346946683378087262125073148, 2693840420879152491660889065462015473131477239933309745012072672626585366458),
      (2915679985730132000620067960233122519867408721430755979160515010305094168039, 2153972537424019450445408037887840143637613952755564053443998337384650952613),
      (738721244997033442847237027344558529677483917889880351845608037129660129756, 0),
      (3202849525936500477183333052600407837774244094322709945731832896524884043621, 845880300119281652998130978676217686063567613900265336165249225155370278412),
      (2170437789658942595094135591808772978517659473064066891608006410042940672163, 0),
      (3654874150710903985145309947959051617440395202214000553878716106521138976224, 0),
      (3401536804126978046292552390127106194880908549307496356294763175170510771419, 3074303496328470274699120921904988518815345302968429162219192389201886412927),
      (280533946686371106999873137570877681034831177272001489884866947069224803443, 0),
      (238294213355229596237954641431822995919794467652544150545745988547918501950, 0),
      (4679419386300815275103582959764864182400908163400941931969881314461503558683, 0),
      (125329828578328317689279657196811685991336544246649416654096254451110630529, 0),
      (2094500726627791605341643881058761869919188985810080507487006759025517308233, 0),
      (301953788206371541391944524268489146674181840723867188621897927656178882373, 0),
      (3919735335559079368464946874294907389920233304083459445947759116311469554354, 2817706186503455035980222975570936698260675523842025978110977367697570160921),
      (1182419157017028987926585224108089157459144791820226109887802433628039808485, 4302301209415790385030222839706001175375558265091588534798494348860575175135),
      (2558119485761952738012471812137066436396228384829505019625915225990352847187, 0),
      (3808248840274690116450767799697413244229287278971112750083088990175857707602, 0),
      (622749899806575241689826169556900995478328056255848194799888298628834242059, 2458744188781819789796629543299057753645634229602788693480450508263561314600),
      (3942498689304488524415467949251512307789328894973892120091102320123650424837, 4591259181628714832227071873834081334248164226730787379959058083144305554475),
      (1817256154595416690874940775663263098856345158038318994489850884379085034303, 0),
      (565701846001492235253045039009629364464401797080048735703020340786436157754, 1076165001688466522950192881568731369220611753029783690229066011414990520630),
      (1524197618676218807966787056665374455745232013907011748704371881490698660166, 1779816668741810305223968532825747888901921415202272119811230548295058646183),
      (2555793209693327386024290589051318807021051896661338332089652121690940760151, 336888852653448745134316906090128457763288339357699077754349882788286234084),
      (1251627040068057142229194803089327083250616337024348520156635747296374100973, 4800475658348977797768564622499071130090489544745093754872652103500061506686),
      (2033300359341462654116600574002115043833827842125865354551363785068925395780, 4164645699232545403122580778316012686216955400485132166757755764291248847395),
      (2693198522194639653891568597654076268720766854145080314073121933463779573910, 0),
      (2517231611757775189471867086365647570720632851776794519437085465168666429776, 0),
      (3827317813441732323189926956445698993935215800806087598330281131756913837768, 0),
      (1116247177547704150579963443701238692350266846823034470399896910865598350595, 0),
      (2629046730694690111661529508279395708401704726746421104220601326772363695647, 3444848580588610208773733398074615365534805906972144384962927314695753550946),
      (1651213567815386444792533666907086485635477857138428266963189040229098267588, 4254575536142119359777476134806841075392516069148356961910073250687823105499),
      (753890893080153204601169140186011027887131517432041552860224685717776172192, 0),
      (1813814715671947076621220419630092123244975894516031539003591241452457955132, 3778499451223579344369220023595990814086124943090181928677015272994606818941),
      (1105249567328215535497202563474833634879052551133727764461765734513223409170, 4030133868416383291535962750174946010140384159049769611245196268869750916075),
      (3396600919934781213292337358503120701498566278646283787525888117472054595531, 3799911205254852502340430720413559989297625346938512116525633987258671401291),
      (96795857254096263384101416713877766707943409795882952305847183076272494673, 1437463781507723179734943660709306711735184567744198541474054292957898675673),
      (3450999321394148262261983210483729942769240145240081457489078441708993391596, 786589976750962845503003642343240287778860099266608351926036154233764131366),
      (4237071421232144975197802315319751979733253627666387422553449359212536138698, 1958238965387837570301894358465957975423485651467504647905343581472005445424),
      (3197381819246909339751257448582026013084563554191716495779605703157289376246, 4051600137860402667233324034504623753437188299917814582506338620639588300720),
      (2042258697710360251766096887429011642771177334733831898533085828890881714478, 1611617787145608424977094423195537356296284456295958575456907603176826827962),
      (336356384544057859493332568262011964243143037112795895748872953670873475647, 4698171139711674334237363716579141465647663833588387333784598063159422683687),
      (687044871115566423292014663010469586582876312396031303130755519982956657198, 4259095021374507940982656151675969641113421327661583154093010420959379869090),
      (293049832524520066427849066832264500178051535734349461877365022077885673986, 869469648309082004160140521897737545910173766086819699582776830444726459803),
      (2730331499866572685390246871052655140756670637736795494125380346141838025781, 668857036627894494708932309074587230273988391481410415377580625968195526456),
      (2346806005774028450928778011447584656923446722245246850891385413593285681307, 1592938354905129766598498536804474024905562131150443084476812910544059759834),
      (2508827635350683375731544619626868836976176173826659065690260738645957653871, 0),
      (3521769986408128270090167304767560806479032600086060660897284161718218377727, 0),
      (3038309363221363175971448388318133372535139936810850393088869461289052688947, 2820624250617893884932911241048845015607199426335122222594372458224662366584),
      (3588625567072479789831854328436470050775747462937096130316845224527475573604, 0),
      (709352282783640207780521877125216123148504528777344127660989790883448507658, 3402182239027126120951261091827631663568896105013197870041043169872563691293),
      (497457090897687180140130750294172333721509198899006386812638033126189488793, 640782823861059066781112531916415981974491018319594708439494342165005718417),
      (2606556848976979124468106070393732401398820749009392800731673214392319486941, 0),
      (527988921305949747648365100698504539065872144033879510472291907891288269585, 43236297391148958312774612857930787885671987955862472222873116740665268083),
      (1372797082473131710184724434652577046174082949575362460160483152982264670412, 4842266133716662897031724800499755570331504425504190749820155929561352345466),
      (897574162390837931184097618805428788406935843591721865972383492780704571047, 132673091540035381389018079838881867494992942735740396362065682554580394496),
      (4188021201457003284976458345761418127573895032020143614916861594531599363000, 1921641372220055325310032614865828064854143519568842512447886705118114415359),
      (4018957442538804194923787038758263777144799415719016388113082934847954003303, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2486287252650097652050135941291277101578869508807233667265644335795884148189249 : Nat.Prime 2486287252650097652050135941291277101578869508807233667265644335795884148189249 :=
  prime_of_curve_certificate_with_inverses (q := 8270665426735715600554287473031199193187772258721422171743565621)
    (by decide +kernel) prime8270665426735715600554287473031199193187772258721422171743565621 (by decide +kernel)
    2486287252650097652050135941291277101578869508807233667265641987517928588765249 2486287252650097652050135941291277101578869508807232282192242259709378315741249
    1284939959432816143764536157623763618658635744917636394768453295706433918833079 1853139425673962512284640300993120809029653016723479109993176751432053130134066
    [
      (1410078171654059295381586069646832655155926305525204071378623282032197097904960, 0),
      (1768475656980817049926626643628898774203512128968785224817891804397936374934178, 0),
      (982184454066364465540135046271228596583213173853490189820582387624099469023940, 993673143704854277498338764130938516508166357053921408585054006285690154428943),
      (294241254648154731320727289225121287009751498183208493190408761799374507524328, 0),
      (2097681312737835503358073984282578144991436718443077623575738711902540732675385, 2459927680096138351623772825419355855707374368148440152276329416936931130366034),
      (2152513386842244490773438128772389117656590365510670782641904896487276105308929, 152771928921180848026433370298886724550213817587807753152666188913039383840348),
      (146129602713878491983048996360486166126794025840081186767754000730934558362848, 0),
      (699422414857552051207627066027468456564923201694386086298837602922401167439213, 0),
      (2106015305595025829293385740003300275303077168109630106546085296050237339996731, 2481908217189353421725621180186785795352504436469537199093193586987717878409184),
      (836471952803466839489002842840375047047003679281227112559221314958794381125564, 678273179894429171922491310787727397857106735439805201848677347873820862017492),
      (1640732417361960866500129952169917499964291970970871474886635532463908386323569, 879630945648852335267495321177062168772356465290841338841610756627349127218965),
      (36517723867517600547104872086536035747933887924918505786786391438316844376364, 0),
      (2356611078913444287965830361967367237821626449852650420607837402370437124203897, 185828465700907477010515832105874048356284247530112249851433919037326678198821),
      (736700724612184026624761487328703094998892100296199158337338656104056996182489, 2002554767177624637624384021678781252533841356893554033092609984037081962179970),
      (2161146162012411218006578028843705769506142491085019997566385636032713397860851, 0),
      (1080351723765622075166473192380787002497953181205022864697275547501215857345820, 102791572041937241958216266482814849559894315398270765954899489312013912570732),
      (734994425276696089202235592677537418311239696433603289179892487099751662661438, 374870085905470966974380495034611841270088009452614043394121941746096052916297),
      (710740854863349606361317611910380071470188233326438371632988066094205690774496, 0),
      (1329843963516842788056386894166811854939297214329285929426076625115229105336545, 773779064027566947234328026694572544786344256189442410944763486217733523833098),
      (843594399401147689013215803627037149383762692046644127481187509287478816470907, 0),
      (994000369434991360725700636980934690296773159027777100745599655259696223373887, 0),
      (257991346477985335661495557580455924359948115597338325168061015259326882745113, 1015949812590859095073909634017824305579211052790991617213743156320329672004540),
      (1929864812911341943983354811752842449896729241657868470475749062095657589285951, 0),
      (991336214081777464848587011185494029251987741751924050567140071496675625010600, 0),
      (309330582126228400302264941366150633150147777616862835871671966007245610520583, 0),
      (1177572229567754968594924522238066565958154827822519922439518649743524100652178, 0),
      (1257621058153327187090588559128517195860503531651250081600642834024199755040430, 0),
      (1451641988695131886661410840462219060373745248452257725420999449156939280003657, 1355112495368986920820951978491958845051880598643900663436559537268544308160413),
      (1569365401194874209618135858509288543462734284173177081608970258516558027438908, 0),
      (1062210789251740751751798614745833798122217169142402148289732809662122800373697, 1897870370028425336769950393789819984614431019815567980733851284783190125436264),
      (2175190718752613122408172148015158517757258987273974802531384235807613324096958, 2104615816266044694981300803364325866219769913328573347556887853761515302522256),
      (398074656523978465409473037043031997128053543423970998589143016520033826175191, 2457614759030835692831219759701809955724750886421626580001956386076752434063871),
      (2080634263663016718658166961105803333424973370846396881883428848143699586792225, 1097474141183778523042153652640072171822103458698255031990943745248735553087886),
      (1045281413958711596257536283110443067292793377422820899920411368604865136081035, 913236865268613096927134211720660344005258773548657924787138997819469998135118),
      (1329049839258687590080654272943593732093356459826904163414979450265603301539158, 0),
      (2213185238219412631803657713287433711739156889104884651966957421614607321544541, 0),
      (526405304364296355858234368070314790343865230691348213998955443200069071230457, 0),
      (1567250396852558234239425554639418870275739536611342743902184186460786320351027, 0),
      (2244370766617490767515069706641636669165586748824488743323296988274461091479594, 1221192274679820940033307767745446411590156460760723543419821599840326571120553),
      (80009761809769435616459675997543161341718472167122946730108718778614682275048, 0),
      (2420410040919625765413319716488979500209446482560083102258742027032253229044991, 0),
      (2077165156831590186094927149840409223071489551516867232954322952372148579281449, 0),
      (1874594601720166663880384361497563341623718853613807518750090249200269982402643, 0),
      (1928627292345336634415812727911492202394028711356254376432600233359782638107634, 670462136825167568901816992352731476218483395888217773779301896432938700705037),
      (1948226307605762656847603873871316143352382464428366852956589158718025260049299, 0),
      (721511706730289982059144172645149848677755049774784772135413384708046810950055, 0),
      (1663908042100241740463713028972455601329224034236449999971807095813607734933598, 1792967787983466759212367315194120075892072336643383093474709231932259181323146),
      (724990184691774866561961679790930684602555095493728836656851041820832875896346, 1256495687484207215287750974854610599880526410948901389735886079843251347698641),
      (211199081585942745396130836302680790901428198968367329818465807776630467669947, 0),
      (880284921335136896461223179984677710260651603645492280484023460622581876310165, 0),
      (2372226379547069478943405509622728528156863807270237836009459549284435553104180, 0),
      (931124373626563760280264734960760382789684825670595382977030790240445079472937, 0),
      (1350570134907522336330755960616392943799636305409987945060464946129437390626709, 0),
      (2352456321952379567316425904102110190533485561222461911218701764848712883130662, 1384953995227195009657104569698683071006365814266702317946147880047755392463049),
      (1938667006281875697788391984555844500999067863225944364404836891450678978673088, 1102821122860846695084272375698156363979519306842502403063765795996823045881422),
      (2051418753331816138147201211230938168703546467132947673732539031827064771305840, 0),
      (1035990365896789538634130362785504173685986263511900964683270208077191358154038, 302337816544915934500649563551379531730020017679356053818090286163478861273926),
      (425075396993135605249852582715835462233417162411090626625460356262639275270023, 1181203449214746558365877085213271783849180898496427531503791297869264805335852),
      (1874310398845403040523865737017318549577993547978417332498292178964552637599153, 0),
      (672206955094368634711807899529566629437397281031337500596651481686968885268506, 150755228777062310560539434038246805347222147378322647999282110725226279975550),
      (1498690873446907147035748814143148187677913136961088245398029286060364273840672, 1588210132266745127467595155691462622254374270005363507013492641706057135556898),
      (36763216271231807264065152141996815919893694184195106515336402041423491861254, 0),
      (2152565853125172814595691132761202661639066957608260690530691938467802974082193, 624466233433499070426535090394237209218416876905487815170574712732042838702236),
      (1943479550651029931914119450992229625542216230058154625237902275845681380192357, 0),
      (388601141136675883506534668244119827009119277850326541271061079548428960811280, 2165591689287707678208229970638896063340202241967802012524146259170101715095486),
      (687674176881858058291506746289727331834046222444659086129643045161306225869079, 1643290555029253991580934192276382415756183194777445899997715058157312326790787),
      (2264849482111828616008071348502490943232138530293557185323362461673044497143075, 0),
      (1366490187569593954191939906386952490382549639183166809917145816199297847894271, 1354248291692076915128106881570534397620056737287975422549101114334930142480898),
      (1284762374544473606423201502349337944163711509694919819793625798570275196870863, 868886489862109498539626591416836811564175387271989386194368576957039474929467),
      (208017801022409010039610451606990859120258728453107213753775875375877798801272, 0),
      (2337539566605436985171107304457801556009275072440316551608605312647115294205116, 0),
      (1287414782389741741701630250711038597823286854160540021327448261292753165202564, 142989917432569923041234822176411417808554289449891041358487751392117632176378),
      (1048060295606063298235608647136225703500767468379852225350561592088747493649038, 0),
      (2097431888947503791240738166695079390714100794684435247069092281368513163741273, 1998366983449972205136549485021749127472355963857371830118369276292028342825835),
      (2474358363064827382712961579533129835115756678852257520432523026346724656554936, 0),
      (1448672314461991933845559458116421463958093870522740346171574293066954452970518, 889987132830137689460852718901437941657412035537503939883782920226318883712773),
      (133942452690866259749477183004858604647702919350501121755548544532261845431198, 0),
      (949501746793085168579101742551042758382364674521400894623332837142590259911014, 0),
      (784506320456172575940055270759478256237532740520733796264388983581699225241026, 1949127093577092062308540021388620094812246871748605409012225526903990183419029),
      (1800510791480514797798192687640228822733039600372873686198956602458325604230521, 0),
      (270323970248030013244177089609886082912735955973973495793454135428767158324072, 0),
      (980830465495332351684487668234786961736699948025742856804250326733891684934636, 2473013477636987236574159195403610205178605552119460024420975577277328159348443),
      (139570524720707058767413480492924540027449694831204981494973515184783251461078, 2235762542412303945316482094476049101540021884155268807541082724007342294293115),
      (747719358381226326885484448268143135323672889224748105663412646988007860749425, 495446305668724879644859864931985247812825454156313236756029404819459913715477),
      (1536741599430812898796310134045664270357204369996150522899863346457238921667463, 0),
      (1367121555725596800310718576687435645229051100738358473351178257427378469832806, 556739844557405766320140084411598721663927062607581956241683473415601076309996),
      (484850419347770016468833328375913522328444827250838515185969216305579690885905, 2067376465979223197324491826493393763052930392268046061236468010336833523676095),
      (1619524009441827708529574374024369605306990532077924099979011233508001133578230, 0),
      (753247314469043016185439743625497180951272497328632336037705618555008405455930, 1317351632629257026391225760060541032717669508715836536687219498806208283196836),
      (1668416929507929603525028670185953558201538818447145149707089634416171401171341, 2007904167905283922912130195021348453715951456764877370727096785994584159749876),
      (2152386376841115210093823835584010033116759145972021539456752516293818890216244, 0),
      (265721083660259921845046042450710663763466975099418215971467550648107576485380, 0),
      (977538919370507422749305761665803911699284573798774306424048947607727377886434, 2226335692763197698516847454458355446882331168848210794536470179904330194942363),
      (1061389839840390268176797438358318894431995982994302949239163785327636932166257, 1922525570239327070169691392087801528447770999225106036113080100647581621942333),
      (251564490743712058224837377295883004093936375458040360965214145194475303574122, 0),
      (963348820652941133993353261335202559605245097863359155982472152845806714320384, 0),
      (1700441602756276076625758209141229231581761929965557317889561226933654277184738, 1756925138378640926389003922156813427587012803744858225640973851085850841629094),
      (2376571223874170835577733780464055338279884627617377382132807074142748512042118, 0),
      (2185401213612644965617365151373217078770602536866962103787684188231416463213651, 0),
      (966546099838002834964025714471757415771160117850314720600410652567462210720763, 0),
      (1819878984168844930576770428511363584111416029502257162453236594482156117521026, 0),
      (2135416899195942195966711232182166291229736928978273731925791196820744011944779, 0),
      (887150055119465238091402286011926666875959721941602853651674785484131292743011, 1079693760863508494515070473368157028041077521466018008306606602269151942362856),
      (991110769887433987837590176487623455866268271445075489713804873694301223817642, 2184144938757821534220254850605474174872142005025818748360332286679109922279099),
      (1114688164647788231035004354445837996841767418787453092719830701951841959895125, 848743905889194069179222956772833737517931522230727887454000646343083986231189),
      (205631730321058899945953364017912772247499275522516383610359363640441070817192, 0),
      (1472445454942783729082629951970376879877839762141582979806436605134101528785987, 0),
      (680897635889215940155480584732790976770117960031595492203969472230310911161369, 1249404985637717757712859610119048490221712884213561896380750210149917129489240),
      (108881644758873722624968326127560664416356528214686777338708153892817934269838, 0),
      (1221438734283786285895844530694454056206223684697697184019877694300274850589226, 0),
      (1147487364816619874659807640441176966015427953578689738634938512398664470236048, 226845318991802247890686809154532238875882265854178978201467237766501671588424),
      (1937214700357547117880817852625325512802443228537366608492353120892434814777743, 1956589521255958353543872536683004269387982451119009414987741267175827097147025),
      (2110423209793239767334392308356575136136729485704334933265777800841147994465220, 1554797433682817723605873286956458722408890634920814057272087049797740279147739),
      (2188343060233637411819288331523712984001684532994535337261705332413952264085433, 1099239741061925837893849266280589371723773915359924875514357797331845279785630),
      (662794039038679120681407415901419691812798933189674254723591187998712632539065, 0),
      (1508151477175845593555814497355928638258856696134625074674258585655005974759070, 83726578883126933341808110412846074802461297189645512830320442307363080404136),
      (1411035794304670069291419556757024212216201042122819939727502636307737117870294, 0),
      (2262317380096666491879680782715549852901000432069539044600923121121526038250721, 0),
      (305033867970863460102784721722592392638762893425510940737438490521475691300442, 0),
      (2452279049703264542489651749673936674057454423564619382702410960767719963632083, 0),
      (912760570909733004225516527034664790659596557247691626405641029034778447141109, 1586162480193245805401824118171354587932421346940793140201356453130756524074558),
      (1219199177262396800682316970339652867053697144788565522731572300186571491507496, 0),
      (2460811449339102743973240850125355022650781501379132580155525798192655606520211, 2145511348556435453771427460952564248894576278069964430027994330459095811090183),
      (1808730793663112257857183346641489923313427187944503327445977884023771322615414, 0),
      (823761941352638752224463357941335499814436893673985681404794962819973532840239, 0),
      (1397559470392247942509888078421426590528991213314947780955285219149995891945607, 0),
      (2300143799491662898586631107009003293595650107550805431887791954268195081260342, 1734763145828266490897585774033869123091914174968267618930993694420799504696814),
      (1787240069156704845473023323871127101591530758278898122286346971943345692324793, 481162941555801903789204198386274916089291585030208826827321749041804851957312),
      (1307365858623637633902639486195715578796599388818349827331115115036282837549425, 0),
      (881817254393234472742101352941683145570842837292212941292513023018381343731842, 0),
      (2127127158740955531760239468061136499110471427675116426361310526136920380351871, 593416519032831903613295266652763205193220860404665290865457804042200872271506),
      (906848616668071509103196326002271235170711275740784572584780857369483333974808, 294862604829229008374240653512203314045740131198292689484259673574676687695981),
      (582731903412487973454692922089244191541096217329664413350493520652079726498436, 2226135411625029864502093630929935602330926251845363516764783295655496296945712),
      (996966685731059702326359268230940771516489422534491878191354545707268744088877, 0),
      (1311403667589193439497544125279546781590199581327929556575451690747871090392963, 0),
      (449607682506989620383058834233821705283015238735431926949606436615543222115642, 0),
      (2376880137280692362257745687868527786012280472124986959468688410811100841577371, 0),
      (1300072829784776104549776828757779634875847462635451731027196257705710082263697, 0),
      (855000495191669150531590091786129162181484144144106782255624223514116707512276, 0),
      (123389965440514750824422349546890415650731445785091968457405207698937578061797, 0),
      (749625550706416094738677806881651401216662847611028529752051000876905170518660, 0),
      (1907739259195712549746754118073191113339846968991166632124438772669209923438953, 0),
      (1550360461362869054416193034813730451373596201069414177262037149617718199840170, 0),
      (2221197003385740225421749388782639444057645088680589035478099823970379444823782, 0),
      (2063913099596836372177149280681932079692903682464007887874744637776656683342421, 0),
      (1120358932436867366719536097515584466367119021751401344613901462358670292115337, 0),
      (1433898249447327705318083308087227117524981805900954149245303447617317831302856, 0),
      (2154881640968387127358780678827956868564812914052007149703432135284641679399789, 0),
      (856909864222704628531002765455128760770291260389584018859286664907786919936243, 1398659939209571402211212752841800662046960252739349064169719432614059286233817),
      (1431995628520937578482873259917232858799860584593705264416738048173195822300695, 768233548171617196160056968833380013938009926520983910861617280439532592273632),
      (89675220231382061969305851892033250431414119422129734818524531896844596810107, 1090180486151286377252207327952477790933355326150081225808188344686247025338362),
      (1321960446659279735257682319026429157838225357840046249234238582649811073832749, 0),
      (791936353068804649482696043085720877160518576468860593843036293180313584204094, 1382496708616743224412562948270833739223096056275491366222926796532830527798230),
      (1245801453360461183650100617560960646072491358127935989700799893914700850702275, 1322896246439515182449598354177698326882215029662912097442040697088209206230376),
      (594919241858332522248051410957845865553906036019933292317837779203578321104727, 0),
      (1299125660594698166608472965185915135354336444821239608703833478443904520388029, 922831515351289689677299525190999293219150324749638901718170093806118758054289),
      (1777615970568382130124194530626296740925604193818546179190377295400261583644199, 1971637566520949555920964751186918961152739877131970308912063235731258125745218),
      (243001712646499247545291556352611984107015578473085485087170779792635425943246, 0),
      (2144000350713129410982065362555865709607349034395470551457115488972386051820949, 0),
      (1660066890562930637463405359024640871643237776589529493473742347657945917958302, 971455221730632787857006218016806401913485878534705427880155756245428595130887),
      (1231687189726942494219833088326751799132416118120570413112099971280801908081891, 0),
      (1668437780568347251957953515263731808856426870996771461320678202235101657155863, 0),
      (1669627549387806250774694310264970366624447198470176719559849626386133144171389, 306372647555018986155070320035279617069609936994550976214746677413827405304235),
      (1005103557044167791278389239844368034254128463923523310810682655078255583020720, 0),
      (1259626252122848022208585465983850704097550304867128020567156460470481205919583, 2194129009428223745287931835673700061859775758990566142498925689831664144831203),
      (585356685168479545932767492504033220285138734527849853283310002021165518758846, 0),
      (1122599571842618832087819552406646379386670073758029456654406721377950461478019, 578816920771298306898915518058200479373267149464769477496709727558243984560293),
      (2342848607352965314364031862084647621700410102217120357417756793035796889429957, 1086247874445509275341011493895891421692648668254920569616575660819585615612252),
      (156939648332967299311760385500463131624646412171351453260584290834511076406311, 0),
      (2372469320394833774927593301032581227214017690781015833380890841651775553227923, 695391595955479762279048130880905097906902198708525662092469801654174875522716),
      (474949538762591707022683564619289730008129339496709472034620220236552920851236, 1036409243428171651273340375707709469551857298534061236227085531022352397365370),
      (124865533311696145784482339413120734620208351193126488697857686335718716421314, 0),
      (2188213810397188510135769391216324000124819510677986538525542650022015487299075, 581282568717178845790717649521094792787010132201990317807671184703274588923000),
      (1751957978682743322879265876360510076802973946543545370448189044206548178809316, 0),
      (1023244613089331956900122554107933297784600462410894833059083481976639723327033, 2387017941198976107211100587035061291614071918499614163751741186846754477904636),
      (39816255429632408125867546825816473320110024001857902116595220005843028048308, 2021028920500496060379086845181840375858352792432437363552972077499581845979774),
      (2391607993322067480573001109256768031637066849905211161765848443367227013027361, 317738237477987903294530446645946515248452450637429691923068338732764912199056),
      (1773453275287982964752414245695826683867350461752510586238086628872634439907566, 1001101154008528332344677375136531807523821614686789277904085605027235055134929),
      (517501998656569683519307945113165502597480236019231266181265589234339700243516, 0),
      (99576052643799119450318851420550290376202881468803824030233982985285992132950, 0),
      (2253446836752515954187784335711974304104740078426377775703472745421510620473654, 0),
      (235879299580061478153392381923253749200704910635602867283968950464830753706658, 2381655555070740254101991423003306992150426561220112015505791238017503117495896),
      (25837750965154838456018171066474634679675717379991708353740810168191938657088, 773167117119674105623047055216913097285706391620114848544594292753751687716804),
      (666916632772089616969606097294359064593218361627385304248781056741442357545153, 35208234704529623655289514974363694195539067231614473634679410470568191308798),
      (366259633164061033247690687380767318450192087296380078731368643296825528191001, 0),
      (184232160812951967305016092845396432027611388078831144721742871608670024444910, 0),
      (987409863164209833166675008612740531205407732745524081543757305995425997613976, 1767640176329063131925987403477975403870286165048610877731591011436172505595862),
      (931679142545253022771723592237461076466878149468389056033584205465107931586108, 0),
      (1694661412640061107693725850142482065506427741340453044248056166805396847359401, 0),
      (376481056505022445173763306413422020510971898268422344489407544011691144797453, 0),
      (373631532788791767867294272877318867318223604080294658277173571848522188405147, 0),
      (271561390074606061159106484525960738472706695308414906454565755019086888198873, 0),
      (2039380759372927820157850536356279755353936395025024096229102001640072172481820, 1530306557241570382559190281868504254696140135297712517762712756696145903426199),
      (785892681341170651133001192096447487024801672738290735232354778296436272240121, 0),
      (2054583353765589609668597862048833704843419891797395293446719399754447642275883, 0),
      (1437729326344753824294441435648344466550702895865349559390275226328724658557069, 2291666551606197224209582852816807038067688852056738847551712229662435776040906),
      (1602780124513457130172348401393327718900367146485027265511144363062418205818317, 354052935379561108714458104217077283477583970112082209451431655915374516112756),
      (193093643583523071089938625974562485584382716756003430933973559120888510979848, 0),
      (2081235725383134539226984441894993875715435354570131924689299470716223617130247, 554960994340451196792673672102371694514678371337153131913129865397964251063269),
      (711669694882077233185830700511402580794653674541184273835245760659190446680909, 1033107016264652157001334644545901805095149447819955675203269692120674741684566),
      (1150745078415372540506394500511030550894287067875396957132391759144412897307710, 0),
      (1280062019097620271308199111651503552376944455274716281222356855325281112700147, 223289116087807032318014832246831277170841394117912810851913474582119542857349),
      (444918683774247945845116902433688017500873131481934718136263322818152324637456, 0),
      (1366109145093611204584169744886609066181545864295276430638899329350092766426658, 2181733533730599696056523317671517628942845015542600983510241133200603562126825),
      (474467239659657056325494752900835464829619819413360293742679208949654640527941, 2298637292457169377535716427200417738618770586351847033411189759026615005592855),
      (1543757251235438162651730921506264437702821549787366622010559018627391817138290, 0),
      (1345155418116001040157871314073686170438652700490500250249990467273350798450686, 0),
      (2148993722617868165076344383483892027429362378991705813997934663142784052664137, 0),
      (1223966337980131359074520815519560516569551889534635361274413823694231247340612, 0),
      (1580585584664490616041242432111689876156951687763921614992015905108504691895058, 0),
      (238657220387314071339782904734243169075238868311090518774769737332115746498561, 1245616632026617332841688312213786700076062069619742862171145173991040102361747),
      (717706750685046668262959212224917207834927087150721080182692639633404611470584, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime299374238438696924348688240562225458531616658066670180261621303230992371966189901101937 : Nat.Prime 299374238438696924348688240562225458531616658066670180261621303230992371966189901101937 :=
  prime_of_curve_certificate_with_inverses (q := 2486287252650097652050135941291277101578869508807233667265644335795884148189249)
    (by decide +kernel) prime2486287252650097652050135941291277101578869508807233667265644335795884148189249 (by decide +kernel)
    0 263575014040229398787170360298145064891555344081602102035093452992585174396528180486144
    35658967549954226429025607162702156696213133546170274631592109868851900444310280165849 232994875534788062339336966449248367885446763365873546212768744886079649998890717741835
    [
      (181921827980765229214256029938572582168300249289368886799842070980401507601883969296097, 0),
      (164831708840532790731906226107824685576479363256926859411664596198928352731995585558458, 0),
      (172200733885634674102359978753463704716582664913333701055346424454961249885875600316625, 0),
      (74036725014596216396957132205169314392194460086935384504452875220445047649539946062195, 0),
      (299212418823872291545579328590418650214324608811770573825245564511045052493152484535138, 0),
      (93102934732678628239086530872055842983817283519927718297104577322437722478251343828635, 0),
      (160906799472630096252594173421203314396538468867594124374815120661751369835844019040815, 216162888245094760607944612436418228722353755111006453074274669691319633837458197717045),
      (139481336206585260062686775894598047729201907654081128747668295864756227780501699136851, 0),
      (8232084567721727338316420018702124085209456192941089352701483702500908841459787290043, 0),
      (43178166595374722598846846134991344303735800527130631491875181687817715827635064820754, 0),
      (145800123081330560358522522471050286149483007653558324299014854247174636737459410926436, 0),
      (268752826503419667722320461692090449867798286748087645341083952394255876849599228960768, 117251738773320565062330765001568314881315197916637633622661250480957584827091317516201),
      (214012595854711835011560381110982247752976887177747490183388500903431018257042626518151, 0),
      (53591926564664412654357749379865816140695440315089020727897485018241631506750337764939, 127196883252752886200627407023453775981767102383773790509931912236468469728505167860877),
      (226516192101166522005400298594155677300880303171306509063552239748137915093669139863405, 187358057937413127539867344240977938831493931467702234798494595831059093320841183250732),
      (65272816120622991044282460197934693420951471405806375800274600836625618838448599916541, 48126361627744740834582438679843596310742385189496263323323011189429699246957558398901),
      (158130321982708911906513611401072687477008931566789179402240893604679864689373126103754, 0),
      (18355916535362460432084033464283570129993851247512210713218979926285170263041108953159, 0),
      (249345717037415779638828007766640178426527158403251780600310547133747553531831913086766, 0),
      (236821639882613629195514462510951406058419825678773636554496335198843213823502968052581, 0),
      (173760444027471956517986376467043054629791275739805489095860029499179095572872649788673, 0),
      (204369342967518177487087348105610779530117952264761829331235751899756745502946767647096, 187585807514113792800523191236320770177312546770319327432638286534640486381359587310856),
      (116199218897590361469169036226419386783211095505790559309578263586938233579629123844588, 24582401361699242555237607147073047594969131453461763262297475500934219540529735234942),
      (235371569461540892164301325847769778183323064275734488721396186930046848111456293600330, 7248878664934287499056499862142135640651433842084490654243280420347712669944006000419),
      (218599431265602710154497095195468898629859149099349130626308911183895638551393347776939, 227851596550551806588249461332620695167793371321533212565439565188170203511283428094951),
      (125936530209422782832781464020210539991142849204528348989748721654328756735143558693288, 0),
      (54646241541993570689516926766087448267160570462168255298726270072932473341895294390171, 167550448187554516478399053362826790377144000034135311650647168061316269820339067171347),
      (52784995529541239053981416146697889703374662718828462289305806144735031710364706134523, 0),
      (205316855367767085846283421744428077573847235547444544040479357145987379141738558756507, 0),
      (189704410802081221962285404686171055062289566207833224613046921330276069675699153634170, 0),
      (240101128766180113481448945596037364318666436851313215979003570446364962162000332852893, 69542531345046268088316043625180426894994377217041493736704646540697870788389568162528),
      (68975417379614600430470780804521326213494490055796958794013373733817219514113346154164, 69480930117805263908535735072611569477031915940063454816378270064002058627744495282219),
      (149780375975031773366299381071307107125034852656772354458899646185354466903573019796350, 165657757467398049201871821558339818932707810225515416404803966394127000443047947044535),
      (218331377948444720581565942355184343206683885897346927100333093198263364320155040052285, 0),
      (274121906675265879889197610346445971944056582380458258283104952116943368383850102344300, 0),
      (112884611502834761128220086569557790837740213348936476467614703300786004596441008151839, 0),
      (77420688779186515995800690081162529379468419482431842693079858782506618014534051409693, 0),
      (298389956386291863923543863091123482629052947973510308039176058022689162406505736820921, 0),
      (171237992414192689426526794258592797583203859481022311530288403988661844243092767047648, 0),
      (213615724141084031831066178879378740388728417743185896359506614177610022607926540374969, 285438402349809648533235466249366839038710324842824857081209572799770513890466976555618),
      (182314673126922886521330681890337466870344705658220422935741690110030576739069039439461, 0),
      (37036390066704261387547888300153071369861720122205649156437897547362494547761924499386, 0),
      (33904648935255995004447838958954790811416358312791081128256873688319701405873713471774, 0),
      (71860401904838842844189073951822710844019464053007305626478823053095155549619279842264, 44876558038018017480102898446052597003620786460821699785743831606551886966254896827737),
      (72665355074620087521638101817816772636484159430506736135021939684291566509082414638140, 203650325483269915123710679694377686487430618986101728023773957240424529869002422915138),
      (54546645823521273440999607381490779908289354318526176048734365635764377456635346145999, 0),
      (63572966707592996189238664360395770542309573086324054113453535403191045122074346723709, 0),
      (218006389153284136676306961111144718448635792044979419249146689721496312127535337743417, 0),
      (275433680309739411169510289884303478325579923599570165925168205986474305708655022022983, 0),
      (13852316609232379120617457883238879318844370664034887539538990407841517861018029049416, 68370466059392017729906134851935540584387206891433121439550392575943252546097900030987),
      (175532927950600500606985490019749913460332252334782151037762788194909639001652786090284, 0),
      (70034905496946806850344642992735292548666198771016465756686626792206267556902179456813, 0),
      (225234536641538517012439464154358079336175785760427738099787204682395304013036941585986, 292946577427257151628694679745994813577900654467547439855828165521785099024946778651988),
      (219339879225515804009800609960336643614825558546248187210917519452756775522615038482496, 24864338365931469932686714635402561844500312802346135611987536958122912340160295214767),
      (160957031332204388832237123679239821215546545986616510911419544898069654361689800603103, 169211800081562120090376151581919711508001955768874997467135986481516275573640558760220),
      (261359115187575009695515849585202047528984769401945885552264103560175503336663373194628, 240420457026004570055107293924435114145188421435164212340192459915617296156263802104028),
      (228185272400285316434707788965224671026120197591752875854966194810957657197888143632904, 0),
      (186875127858696530844101516373530446689314111810896996573729568227458303813750486576262, 223205527571858115418399450004861327248823036653244077973664915589854453423830536259437),
      (142281022952880712445092277824408752384408557845311427014964383079869419595894594405146, 0),
      (84965640020789519071670315597749813887187936314409054825519805859645651018653448774514, 0),
      (246669747894743450905614062595816712855798312653311516518845926872812896296567870269241, 137197747699137582780755914672434510834689828027953954102784176899868337107202547946358),
      (250373525025175200529130163716725795030078746126541872738645463916279445211014308008871, 71435823247313727929528022436039223539752476608779971706458059275586435820315069008459),
      (135544253140154986624854446286599068614946216068982729231676984996345283938804424376174, 186938541786278165678905515819418229648931218472127471189073964008612649078334644515504),
      (16952019550156764919098837745998780115084348410458649704022728843872211539023405049880, 264871133997281640316187519718328265749709757106334480072495310794775839808964119459447),
      (105520605428403728726771695603185419988073016164277727700770886893324094334404182547947, 29365155564768447876649103454231039888197137871758595925263256387216519002921901012638),
      (139436424543842849900695202016460790985223109965609650346591724822994182020081990020506, 150980513964570424291615126865953075499686008449525532934326678561188646696488930725296),
      (244581744772679165970497626601337155270214542144050697345072493385534825452303733059723, 282094361918312715141678831741537929879402055972413032126659704916683366808548506163724),
      (125263383225010539995218224519101823338148706736023997476981936709140674703403780428193, 81198135881061146376624632897379815423014362546531120622503689906574527301856133641650),
      (201880766398922800664942573335026535705322802222995470191714225951541937793246605131610, 237814317405190590856372074987209103107361229421247186360477121371056930102382394716786),
      (119167165621433149960209810794588360944341913904354565580506074168014119457448652255182, 0),
      (119990589076494833464001100493347549617756763015775707368928101812406875946500573170792, 85514964218198456504764548036155553740168529445206067142827097507787240497693456188091),
      (208246157787201653465711561435566942617377688243295859281277619975752177091374449948810, 288136147266816541563537815273395045603416401331159390654225371791311988275437851592023),
      (222530616948506285662870793451518560241296406920063369226634666629482408760389974934513, 0),
      (186438451409035453262561624885946160131466764378310122152487257436723398459190442594971, 108968206179241977047011762209466631323592663920003171051510553242305995089548251627178),
      (296150878413434090311883544553929412641096468865618878790534559128683715624619662638106, 0),
      (144184053331649226607429125780756418169649784372480308573202973565523057420380199864631, 0),
      (164703184886152596663764531479319871615967252518513063084684152939060896767228034557189, 0),
      (174114749808198557800910791177774850376198148010280228620483956009154688807942578419193, 0),
      (126295054158132610835485327563948933844927119195153965756983418292472453736478886188415, 0),
      (214369507418184068560583944712839344294892531519821531704262066092397753428963262413708, 68977075078702302618602881297755038454204582741514251721791510656378695839746185294297),
      (254288359421870301360198512817592185338138772192761310316035716236955149900588342495338, 11999265833123018578900393667578251515524455158228257820801248748740006842969433903476),
      (102397218238423873928640432779509712046961147728312286440246082044074376906482020326450, 218278266272379090386664303271975707323948555995957176091221947152757881120620608103476),
      (256519634990966989144903192850980775533339311385503023101448269076561637444512141574933, 178931176730544111287173308914954280798739622333462884938024351150495708295888370082820),
      (121110252704245618060905269519403120777222924868048016422896425602050331249219938712099, 161989739939042400572320555447407796435803131164556350810632581057596309324497468680873),
      (180796820797742814821038619607961745582806252491230204740786928665782671477056222252049, 0),
      (163167612975121515795694698061607086937685951125683484916723744109023090131921267282394, 91510130056343100315517729052971462646562115756721600906704827033062694377753304637038),
      (125198746086709929536971255060051736957662912649607270996606690438725309873500987414188, 184749435406974797638860863942915730319216947537189719827567414728780727415343725180319),
      (158282459475676054862838129547118649719777765719180685415147938524328184655130925343500, 0),
      (190779436634053876940241567954838553450620342580459613405962444452123566065421482685581, 0),
      (266620598349786986675659412498121054512410013808043189084875076027842297836562205470328, 16412313167350843392737687723857898631465122721810140609703301332497521191384489714592),
      (152508611857050252145266285438710189261666090709043264712932458374136761773906340414311, 0),
      (184613710436926318830709784592272814340918316157263516933966775514111478342761042274904, 0),
      (296303157009398208402577220096876827093463512786480275274628517186096926248281442775207, 21709518173272665623432836119196542977736551838543990362044173106399222451405640962715),
      (113689572839975454184237112875028664470033467283791419483011626054002564831513427063791, 0),
      (130555060971055958768317000983232267772388962683716808953029911090264739419014586069971, 0),
      (11842884251789853034348165501760237389148750555672489049427626210509893669102100828188, 0),
      (218230070895622824119276408496904248404792420525631867124696240609682153156451015860161, 180245848086302525355255393973042007059068005421360962342333280377679954899270740904016),
      (226633619929891432392893093672187070518810808807025115305080003221859979629338486952898, 0),
      (99616962564351370421792311334571548972268169531651527018992388190473316667435628539803, 0),
      (29897705008240107350364540505557593558732466550682918010468961347989312421334494561263, 0),
      (57558087153294053516249874074703873629896204628710543320540392984635405074539411600, 192054495953317878212985238613528597494802090217682281655428290254893685546298308592419),
      (220266248345394165953348631927795649630756298223704664174082370694412397003071467205240, 239115531571008697581877450740067011534748502312021231102811448778417023814660160402558),
      (97599544804970887684178202598754107826460668439628940437770496567359836635367733201915, 0),
      (126544112911431489575374653440344399524641941000661980989917289001296058073291582731725, 0),
      (270889875148542266789395138414901597802245580043116099842309220114920451219618453851304, 0),
      (103125223718127224163732860382053412701840210620855209343082864896727387057812953942220, 80516269857994432022309878924577547720541575880030870132492461283122802835387185788122),
      (174635946267158416472635012241500571797489352933462669149999953375371131868358133982667, 0),
      (62618693131040207806274788253607531037203371835043490534213219219453158338731290347758, 254419904397238183209016413539281876560493455477992748985025308904639878227173914523430),
      (162329022614236737781640783141481938447262096153296193608184723201700720884903333829904, 66174837609252737865370775420820223253340828018768725347191139364911925687249178390697),
      (93462372251814400720103050306861822239948463412131611406378543999866402027051517543332, 0),
      (160192032493746778867236240277069845705366780703708195896281685705692301170566369302413, 0),
      (198110059596472045975913831184181312184335997322603287153498460952724224359264806863696, 288058810175499104481532636374052655138796386440114500021337753305548363917572107823152),
      (61747049752453045546481322721111032248690786776493935511274592903980390676865546221662, 0),
      (128410002698529979002047583877306771948580399051812833928625235974498822348974484584697, 0),
      (107940007613091755510371070930460926058921271971766678738849308005440173703758798605264, 206341744744544552725365119855527276893220586402172788772353756979584108370717227263377),
      (125966972514245985831680244623746074999599020521043117675730557352528413582431724373603, 0),
      (8314463261735555827500981870780433188428502517102553804112241100825393313404686574242, 108571089635794423975358568429966183974750697915181182218963246978519048566578663496270),
      (153244998601785149604238113110761914518239207424893008690222076038735120836178132447077, 0),
      (149557471798668100978621817475585497501583761829653022292193373063254749648217981554989, 294610951969646049583352962106198759356374218615978731335825552659825172008096956027690),
      (270013508531059024142299046410391624920716203782962763452348045974244586718798429576145, 122861081668073922116049640249065927889958612451741896151032613914580787672042399454357),
      (136944853632585225793210328826183014720174542204442378003080997633597760614495684861781, 0),
      (273785215375015850059212716848497306332359031421500962312746084406672836917342235344511, 62368103933325720025335183057916873965728932996878281315340383941099576026068870483248),
      (79092460309342105990242358792719041006936750534210918956547716604583903333865856914519, 113743777656520286387111722137056367539107793027863462857924985606142802973624090859533),
      (151695754632572040298901073904778612869843763876425590424560412235369900082378467063783, 270193097668277873070674528631724447008365664730766921737571736943536979307821474879590),
      (256889716751946372884341613761075363255382001988306220747977498464118694437137999865982, 154061899981499840845115674894351761166088234703884662046498941644146560472365959343095),
      (49524247085685109281421579983496261804512422469620781045014390243701436952419794936937, 0),
      (271939908341611844429605810851710675385037779247570907198533360543349985084366692996965, 0),
      (165063648298415207547526692417775791184812562645531764400550367202589781080039373150000, 96684975298407406737647392088137979691750817869953309028516515132503537406415743557675),
      (281591815264601371234588796351456522662072532188471160083177349686760169405243695132206, 0),
      (167241481915557804118574765190010033843852439420762086122499061849249748175118049315084, 0),
      (39703090521468980977097334161261165687132200408462840929397289736944733116251020035063, 0),
      (23510919330072905111052409149693694679967023019809687634940785835537863982316196232517, 126383288603345781078348897358638839116349574926945817209609551183441475875690256506362),
      (147692473246895026102399606851850999937292460862564741907526099519497291286065300270994, 215461099203375473524648683477694060310060498309406823121657979108739384690902991799346),
      (232426911494360273466355123754357743834860097480319365004476866912814615146442823722700, 21777813526755586729510199797193246420675926877304301670331158922021707255924242666467),
      (296916056608185602606438070494336014962214863740495608088154876575530387413347012162069, 0),
      (255509461557306313530553943809289141132700718052624711467058635987386324608907534331550, 271075910151679263063360771529963533779989625288102272988548335851480033159475944456937),
      (264020589448714652737106136706477785878423040391386274586143961697247735742473705110726, 0),
      (203359511458035226461923287137132146397836866146055897909909383104785659306146405102127, 0),
      (234351640525673561357884350673603093379756196585491146019912546476837678283666076889493, 106686063782189531398612933531964793202016799912412492449306850607117871340459659398089),
      (156798617285716955088044993266802203710805205637630910187570643372732683513686456994246, 0),
      (34824649361828429703473240228384076640426449707367228896562940187355094173454989799197, 0),
      (142219313457172956582420212621772655407251555133526076431494422310956821780804737553062, 81642782074213109247358639844055540799849036685774434191297535358914629039444207378087),
      (233625611059365633385529276891439655080705567787695607599440391731202569136857099134780, 219587871250276340299757503040930542157814735572324360384860468379759961044991652792700),
      (165719141626217582568933031529419932454437730123689428216454788172345574166183342323413, 92713675452772593837300029496392683370927118699816980352289857076957064647742040122145),
      (61917752729900646032305024177513079163155376524661495117797340801533860574622284455489, 37851754476430619863204014143999178683006571433817837825222801228253825204292803702727),
      (149106006216970087652997422510757191883918436166025507413555262627160571058922272620125, 0),
      (256557183674069496453287060198354467926493141777981122824580956544251745983681335448020, 0),
      (9442974469524701957399922902892033693036958577602811711986056416477407604033631172702, 0),
      (203416791253850022124973119494209788048841068776686956914416063969923858345216871648174, 256927637654444647292151415740501398857444617141140444452076687500749215983580865316021),
      (118641497252141434108339487091690661168093293767196109648473117550209675645218870300899, 0),
      (22170769854875812948153097150493895538112502570950135433639885457471638676330623326326, 268086685569603258914564480490637290937735248903395095369380169926374843231609190709422),
      (32014007091421026257700245225749930676142811640825815697524721626244817724468121200087, 0),
      (201510370817705408003372627067465497838337646187827262981537683873719933381790545951402, 52505100381074940126157399610056750595006695816999950786661512926086469271113855606200),
      (235204265316686636515036045767167313165966344820361636336127172982993852275978422275235, 0),
      (140958882283642971094378510327760285086071295437438532008979171717065084696909952633780, 0),
      (179633473480340621366056903817717473050426489255424769020219391051818589365149345781503, 184553463869470519435241704599164192572473507839430686896715481257580975565492023577397),
      (145970290277568895130885183335992215783516976262782588184871984327594632964712750631705, 249127702722389092858885724051125180384143358848123377332723017666875769883291656170530),
      (126002961506928952506158348656591534859841432452840384874236701362113424479643531991084, 0),
      (24781401735011768034721305530645496932095011923187423499959693900919722780299305231146, 0),
      (216619310786333415437858949214359080459396005212842389346769993730570893206757344490211, 0),
      (185619635423871601356638659267845142677298068013822296247833261295847492346445589233997, 0),
      (108810808709312686538645109701343906443600889677456048320885727116332816500373994703103, 0),
      (216093963887217197839510724490220050530173876899614984794031123716222252621571416864198, 237653449069640791246704876136277215426312848623484492667701640786965610360700140270043),
      (285818362586167723784687538729863856469802634699871039112292938469058711306404351105873, 0),
      (194459935135215842829816935365561307504038103772886885606044762229213521210871622482769, 0),
      (200534517384299116480140904332194315305997019667144627123220397000429520600750010128343, 204839077984989137788399819939067933372191717941077351545425303459960158866648569731525),
      (1462428438884469517031997448889794855696704500147809063138167792141148879470823232785, 220529259229192276541274452854390177813396050008735927349409915197880132498402506173868),
      (165032769117836622055244920439601789700895593925605643667211325547509808803095493407465, 0),
      (108158329914456909722145978714760565496385050430173691148389078029497139731801129337955, 0),
      (182513478443171280055287986557931447567618367740624407657585115639186306101859914080651, 286758245280120175954946930481384651159923150271600069535084271498739052798685792558154),
      (104121789792998494617970982122022885149911346977466911759279238786942112356081995445166, 144070934631790382282149550979016335505819006921227519752516443353459677707185933559113),
      (127310661907834641961611564920413493938447662195896119370047412832935932102883960965453, 48253019279755401873125292910743499888344424742145571283628821118026671061295152701026),
      (122368960696885244161679472026536844142674747322316176611068443826417555252265789376146, 0),
      (220192982314994227879086391884871171521840282233735661726146910724483354338150238538718, 16646247417661692323463486847035447883512318099130030426501287698306525439784301398796),
      (207574341173939524205943658930872759503676205129574755848164437648065401293358383012064, 137230884146354993564244416860851977570315783598479979052052188581892428820993977662824),
      (101751055338228710885634909407611561374646559229875061951412715238193014257528610600031, 261227046152192048332133379218997429045981406816189004424053546430842451727272910540406),
      (145186888259846482638115167062602586027767648802848053916414305701797127055756535724722, 247484870151422468591298725741280523545514870411364695441427991904086593492584814828987),
      (155558116739830949901934831083403469095500628791631364826409914175543054909565860727557, 9673797362951434534903526482625721518110576653840388108808797579585608204143207979403),
      (279193127725266292255463155421316304750681740935059644675891090429875956297228177552594, 269411114784567773287241196608122285005727502365418190492126939961386633911831804160149),
      (155180161836290449071223669093229840306631019241289545033086753963034064593420432901488, 189310686643255878413388620354093182245680401204637056545432764682263165948914081798103),
      (58382941221886583242215086455822436937951717759709747263438289736126522394558277000849, 290602751826613326394537970438846006325931032552755453754714559317942207627458904599471),
      (186294935933175942079615435332128415244513926755979238024958857398758257606841001507034, 47530756321578375260651169066945813272895878380441132433976090704452725780989982922137),
      (33702494188736065114884819293607542772888816304229541756546313409320089422981899271238, 0),
      (275244065718303516269830200599915103439458345209721099794241157389221143287883309315132, 0),
      (298364854528882142283639827700492936511147446578936809518143683785420232617290027293212, 96481348316425659876049306600594404964986785998915130205881757673227192866111894208881),
      (22019849908319255429466774453167585014553138421910822009052489313164213215961478486589, 0),
      (48007709795129347755562877179295997958554944166265908882108852146348220345763682389992, 0),
      (94789411478968496288317378743727655459228224166409636435967982728621070708002137234252, 0),
      (188914911475279187252496251484696879552501785873047285492230070786435039546265109544640, 0),
      (27386575052822338958273104491476074056612758880498916490095884895489229064169517560258, 0),
      (172867197932503886580133918282306720839383011952185030725693146415193544242374541715010, 72927696153747715867879870556277022064562774928902622842818969565299060012961235688657),
      (296393336879430717667332813616040291737816481523984228472049632718240869994474856715612, 0),
      (220752319440576451582295137007205849315728615729317363244508655651092697459577767061339, 0),
      (104978793635914798395047338695746529424091089642080700710568419518448100413357125634269, 0),
      (16611991664307350123950086143923374812920459804980730845728884553912475864278116443784, 0),
      (267273570731587851988300252174574814084186366387025000350841379079307086339600356495449, 286278064921212850962782980339717042643399165603682813388062153866761462386918458895307),
      (59138728693262784464706735358018778789144200714217339728386967585079671665261124604571, 129993665191413797314794106828265017751181703582899228697851475426492316972039072107691),
      (28753072889783355555977822780388889474894579621617097112931333138467789939123626762535, 0),
      (98458415430325218285185190996062290977055556135893142464648670344976540099762559359915, 265226791209458212663523348596590756321746102207110213340650347859334786282822805650132),
      (242728528927050361270771339899580993068722757215218125989331175005665430207241868395611, 0),
      (83442046224657463649937756349580183440109037993225100293281800017604313472938890751286, 190775466825394263149880309325831706611123005412298618045441669557039289077905328348478),
      (48251554907280533381857063315595077745638515307546995981339125817803750051272771173974, 280431255137629884581824925759568588867507703827844107770345927979578897919316734235185),
      (183685505139445042141098856746593013874096174488362913951780753998629304206388294004779, 25096489809224739047812971637248706766350873301191267303253671333729590718278047975678),
      (65314470326436880821804858376613447608796624470575380277708343040266934927229983979510, 95913931003087215459773637216312934936297272461703132493335438322083236085175744611640),
      (277011461669818460256685726304435839101260965622299513194806920216242805853707822985698, 0),
      (26647639988571684508701502686082361576951601287288842131037179414095488742890339429345, 0),
      (283105675192134683850946910775101294873392617266382206795396828087951420147797309843872, 84975094331417840314982932091796675897868893669358645074924927375014956153201638914462),
      (136814936145452333168719188040081992103474622045215257352662086503223168914050080059624, 274495565401995119120044543201689685309027401885273042750281842334027383942537507127875),
      (272723064549883552690084562119414960808971194936413460530155790640413118335927075467035, 0),
      (86248541206814199086058236982810650300675763638442832019281618130580240801819688725230, 44785162512316066573324449142307341958128446888463273620778555293323115510197787126206),
      (176867327710858480283856127591112342050240143196841523898792280605256031477355999045723, 0),
      (261334592041856847793243994226830501445114097621175535329318638904797641180577966203524, 0),
      (114090978640729994953486846881862810829060913626489697224933846869564222344276075171469, 0),
      (185636033330064831590306076085295533824712893676999019017898484484933833574367582028547, 0),
      (178391382781169848326868037835257255569456881807604336101075340724516944871653969040006, 0),
      (233997827997851349255900840645466767416757341848075838130711605012804057036902683244129, 0),
      (213184520546228382208587685149421262103052464061810685101267155595012567597420438301759, 0),
      (80290092600341120881362852869377148472838617653176562408178497444150031893434737391482, 66080424840060245065755815381592377290822010947035885966106931919620279770243341094509),
      (93142497083475545177838973283298142929259501906375866448637612519245880039156822602851, 213112413016233934780108481272097380934111218326795754146710547535617472696560189041016),
      (139852232571322251248560429494812480000511828678919225266560687169054042743080179013566, 138377661172195633263683434399104865353763224351128294004698018319080958395232430429787),
      (8685782756320788233715690130559725619865000868455830287675594996084713085069754007415, 0),
      (93843013594484803928008680110936426461404028667707344428560731092229630809283756620843, 0),
      (257016514981006535419028246067691408346704903433021252102360251911404266206611805515713, 0),
      (287354706936232377936313911709747975691739459273239381282612084929551821411995991263536, 0),
      (30320404096521021863221776531556993797408836220061100329196814623479140814444034600897, 242836065875471509450647917267875133751518916650643105671935554403328719525138617989859),
      (120231899394257910574010761750213200791787628027494122448073782324615581230698028273724, 146258662806626404664370693956918616137311599441418276812399853731125312477189595177377),
      (4397239382573011048345329083231184990184113146308922957444627967536197294503102797421, 0),
      (87726549514727705339380807874101179085987442493962190099774732616708405297334716708607, 0),
      (100077216452214257495780049160533712845672618809943713692335880172983924640315848846312, 287539307456393884841906262371737774272839978453399457655500931943878295894984789070634),
      (263403453777049529975866592468401106353684322011788710097928348620232050309648493290167, 0),
      (154236400212910344876287857299917859396261352263503260788645498541644330244890938241328, 68315818196143498937998278962685034362192552194125747168408220818064262248550851124424),
      (264986384436357289729198828695732189855539144921616082936115740203456796172260672860341, 0),
      (287803797425634645920537550447948797632245204238349042340281074439017384798610944106825, 225833080323376527180491326254442346872202057867799240540951150852560219665813176494405),
      (56664272962606243388603104640493156700294641047551937772726503588299347813210154357439, 106840648644418044850626101596855380495328222150021652533669412531995865380837263892750),
      (155450401656031002889562944720892639635488717687317215880527047850589620003002698432961, 31744874236115838841982476363675599720395533462287254386593209471113935390865161889369),
      (244931211150405218666309461375705317408292408578667934295132688819720471149921565855441, 0),
      (246094869672364224776468486577662548039869058780138260821554602614803050831726699178701, 154845195049818316642066617153684628885658026927790737057476097955778939911540711239146),
      (16270910243369425943784382683849756810743794382251854955110825975947851839451621335751, 180592027533506904303343889468127247210732102233792801794992541094254028877567460730778),
      (269656245743089834463811136268098878169773258237605326895779981634399907194811262610098, 0),
      (153701018141072519682778091445249633044255233029157430632472011801985631444763842505520, 244624217349372529698179491276149293881414606972672429774539891560824275245532858586917),
      (41301784683900567680363231586313838296119805545921432646060149939888930191168657918825, 0),
      (156809523698196304364054708342656345662927664344322017801100533278037187260275530988866, 0),
      (128975782739367678913649368223424496163531125471937205163385480979502939824223342480769, 105929903112125746481425413479299578903964400656685384575543853591292180898082498295522),
      (226995131156532739739329866610201616699755161254769174618429034067636428358152407036855, 0),
      (102227753827863472364355052691267344695742632026243001821935323707429413290924550844445, 101030969597216376561501707297531545415466219268876551000738932966696551505040739748700),
      (93083521569460470636431497789424336901679729032320456112975277240332842314265888317013, 0),
      (269121624985241424202202986478256363560287527579019880038721214314900946426794823478850, 68845829454177078900690658508436919516844366720056817603138348337186482328652264872077),
      (90477152286037665272830485524898885301556390818129347031688840826677973734413182217146, 121016014079402158743988080983132814495639946926088862040558018674347427203667625288220),
      (106634674836929611149609260423958017787468648012484557653264951159544247803323683050117, 0),
      (233142399649537646930863030980839267649847791639679090379845178660309835565116332678242, 0),
      (111838912730625517993640651905241588938849582533395204419741477079098463449475524281082, 0),
      (130165717298864737323640976903171094491315753512056827475303945958258306487952608803190, 209752050570005012921913744534976486624313751950172048320728795620077152364744465211281),
      (7376687752067177365600643588293648726971662990696480779094701617384874878774357875045, 221246468720582854186900661131732696528589694117960927240317800957099751869000406957352),
      (297940555550012365492883310415979623461104224349524937632626998383654156567121415737321, 219469852440243961961089473165345862955437051111393549171020907973808797182537096529258),
      (17893963098944406700657396551666223600030414346394467762924301564342341610356850253470, 215911547985315453751307867846419780884469298363960402305608472765752101719324200552451),
      (86772805929124534347303865495495247714150603072225803434991007557891784429074302140937, 0),
      (261149073129050207346965458048005884795453959719155276939570467065725606988622568471016, 133692878837975341218772046046897953531860797727204944743561501610910531797596882851729),
      (223170565697523791341324285722395020920592474430378027005489008157946342189624801236065, 0),
      (206142931543924800556299295425543357146767879091134722549703676739629048019526345295865, 252359853584629023855891951114814238168597328632106577863922305418659143020393641334712),
      (112811972225239067214093376006413042785967239434258590280350160558821223369660991322939, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877 : Nat.Prime 2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877 :=
  primeOfLucas 2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨109, prime109⟩,
    ⟨619, prime619⟩,
    ⟨699373, prime699373⟩,
    ⟨4858856974793977560285543923653007713496913052070053760369555609616220973081, prime4858856974793977560285543923653007713496913052070053760369555609616220973081⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime144897131404329311384765108432117121929302463062543376197755906128570666868272300578564321 : Nat.Prime 144897131404329311384765108432117121929302463062543376197755906128570666868272300578564321 :=
  prime_of_curve_certificate_with_inverses (q := 299374238438696924348688240562225458531616658066670180261621303230992371966189901101937)
    (by decide +kernel) prime299374238438696924348688240562225458531616658066670180261621303230992371966189901101937 (by decide +kernel)
    144897131404329311384765108432117121929302463062543376197755906128570666868272300428036321 629407744000
    119021086158885674912826864166354296210833797976312347857749730255412357725520799062286149 126644583059691195033886443226640857001228321583146827643590100017352884623010564973839720
    [
      (16038251539159769233901974212822999283175848313797418702559932933516100424060650364638505, 0),
      (70735367018296354368581505045121733438531324908988345409149299158503386809924064462424894, 0),
      (135241838226830872784641325218525036242708458704451623113603657556137767408986006932951222, 0),
      (62056549703713848644466423506389984772406466204194211845149837921422869379678138326424526, 0),
      (38839978555033281152422427287783072455406005850556915492421361828447343221156772039490209, 11081919990479428959419178622835860768663385940791231295771421703359568740026299538536852),
      (39497187398890867805796212571190486791114582197188877930507976964601974571901880001754639, 13911701000802878642086252793690795626413389764684162152207100853117371312308109598902800),
      (50955003775758331795879630180691417932781590006276875244767649198878214809451093871064965, 13332016827840166630354553155915198524698563889762007384477728440488429595767332604600436),
      (129834488997633457626662334513870562349613816545370222936985929785599154442158090296931815, 0),
      (113386821863220873355018017848665188019952286128764285359533720266029136576550846253678817, 105455940151295237385835841131550795960552224864697921088925900481327730664200256012536163),
      (20524135259464715855568823026173326851629244544621217795668051877770672814795158942354078, 95691984402181798906529850179232876967317478681311877014925302037280241988611552802391120),
      (78443376878397675655221888864873222240280612678522571847732019369905506930801009205963901, 0),
      (32640710749931645890351576733864857054443057470840888042879702225857797625624329592030738, 112919688981779555708397503793201883636667326672800518572334257935719251075282491514698017),
      (139574634452692679934483076219490625026563107646522536106637143505791239402053838695353964, 64351418837685602167463950916484109063698977078259214908631466370204335526258080836295188),
      (59533824098893138380478855801073267729960803253179949163645497404395987353732718101276470, 57468418235602943980057931947430852922455919631037916463362358418536744178108132374358074),
      (63176819870021716437181515486119705588979323336289399991910957022067844390220984355095198, 0),
      (48697272657660033121073480550710400148649527701051876475921684576214828971261627490090393, 22305681845552952809233468416895334637114032588010752037073134593974761324281472793788489),
      (113113364547236092435012652482193965549486995526676999293571213977166130276615853080767010, 0),
      (97440039954056105435539253916542417720936093294185233864814287996786433235448393510916058, 79316912031703671955781604538301258211300429398463532586334326523313229962575999151678581),
      (59226434547227499162691760000616235049648766228883019833659434512851984047813747909014801, 0),
      (81918380237642941542309952232061751236623262548777878540677300527155918157793478523168512, 0),
      (90128354695995765656536681384634530476939334338358339025540390788791206543060720206505027, 0),
      (57652496309265275481329218340000704644310290621710707974358241101809433314558760051155993, 0),
      (92946480100156967504927304620508951915893270483252516876065239957154675067999939568728006, 142748777612849256864548982855750275050852955624739646917876222870350384496723043384250468),
      (124064674002771676576490408194894034369077575254738395635721178556456832050483144788414710, 26644026265901872401285400865995413670478296519860566230770974842526357699402301974657091),
      (3061247497316333507321593931430630610584433496424612610752614057376795268148123867124462, 106365530591770936395242442007130909194359328732782285523778249850702610443083257239073387),
      (83375246179527533554612851951934015462496919114608062305827628565524963721124493427766483, 14684413343994038586018211905877087150331638725130713930085017009012405221879175689008153),
      (134136080175250499660300768161030558708395763286466481676038121393222936475275528754410233, 89910056711440864775798446354990345722188757734383376540351846428926406169377185143589951),
      (44495281856913702704621083423830692662662523003832927560918947935202585115705114743808214, 0),
      (14797438716912063460249664754122982218057563968433208066888317925935022376405170864167346, 0),
      (95522140984493571717571763585227294376901326068620319631196243753066791186749638624748467, 40435376365857231807915177987234453576882193239197085172349675648443709656918720793031070),
      (49120067945689711036645183548620810556570760583048887856780036362297955292552739642292784, 0),
      (10283803526034973702249372721426246301786711010241556921333291534675968833947104531801496, 122773514946872268129325442313941034814074131453776212489070305807692110401349382974947997),
      (21390475491316969343788132111467864882237328299496256155197775147917226416088207932533616, 112625077318439905982256795107711918857255280519775354751236151798252868801358641748783248),
      (30128571801125643624262847104986907786792678510394190259316102495696572593163609998084501, 0),
      (82745109467990695004790146834343374956288331319178276433314684264871814276606694895214699, 0),
      (120355647155981430047512371855102674873326161795943555264523704792162927901882038538245369, 0),
      (23498365657392591343646163232733663386401525865509974173398459745757816353996590424453801, 50987967220751976035163752174695152236700402663883262718533264140993937868446502899603205),
      (14000637553779287936104475251855048710893415265165344024687731116593425143083832644489745, 52868388306514342019949735101322113243270262570941344224602450890940801751625695825186880),
      (23845854190681539595248083155911439410271787045751612726404894111328705582754941812576387, 123422126532039530006253821865511318195084073036873441630291912215543645116675347858991839),
      (95227945194826547086890688216115158569782718237588708004401456427481535292936852248418238, 91004195809895034464175586864256168346490921415616592168240280210406811393878485844815430),
      (113159306298191867361182169817852062023034448573491976466585706514008843957647735805652229, 31521596247282806292576052932749085443833885432022351540164881780432740464848920628976204),
      (93345535779574135937654514839758365408609879988460847550439791449698609232488030486923886, 0),
      (33738597733720313357193547991076879038416032927904351846385985639341122734327650700028326, 0),
      (78562780515190968016858618947023009922827682168371492757759695705798694522817515191085939, 3589152415798575087921297093809735160157464719349623573844460299047476702540829708255650),
      (136481756607141680737701638786248833696508225915510109089039654817719168890318591741635143, 0),
      (68607945232374022254720766411058491396699633040708401683929226042940244337378742250937696, 100970491155883188299452665094501468186876785210554748956042522012729993691934693553149768),
      (99489994623758030793033523521430688552323884470430720310449651437916703596549455146599806, 74516696760919519795806185300428617016709055752714161845738923569117667562310808424459705),
      (94268479286351948484867478737229745722387886012944061960054259210624797857098065493207157, 0),
      (1445610323474780366457913006235457361181889191533649102024888680970118500855699158134292, 0),
      (56980887098712830473970314746814983670526629619185395118168883719676339864128765993792144, 0),
      (105543856329456226090690826297041507666324818362731706136721315957238925571089452246774626, 0),
      (144762914976444817424860408552633456443021741912932037909704663070886997844756255380354512, 0),
      (108024812084083733662733342224715790851093362206110388373751938612239759646639095120603112, 0),
      (142676846381881756389822609391124949849485681191278466498936950758822386566350043100581, 45581475658396443876734353536769431476754311555766878708188112692301642812197122514421433),
      (111206071331940297519494514934928031184051978676797720314783598582652198024411993660588687, 28672912858388750061910331293272181387508675164887321659011913686834569907747509386820830),
      (84501362118298374291069224693692002314419602182514389941329398506666183835225232769767404, 0),
      (104681874986779164346760431054946310165899108062496491226729558683938151933443887559830153, 59581444453035659621189202679185000616386502155307885658487476682319926719907369775874618),
      (60448374978421296956562403832241747709501774576684916934449226926829701957645435844838326, 48435039411929314351626621009948723535732157412109756643793721072830365755877663354046845),
      (133736861598451669803578996702965333438498638460561940132403272829693480959991295785722572, 90725809787686355190569983379460392824159274816294528889710763326557175895014011841291858),
      (33230879831186922428705689225626851261129313954938123271378809479845602544372337237609977, 64845227487043030185949598216095439134312441171447177973796434191318378528867923667376619),
      (139324378921030686364936939533159342100921951478926643095435799713665481540982790286204889, 67093586641808181517412273799440369966958497467287928772760618303869023407962822009463358),
      (35151890332458988326699983968353834973016515606676558294355330496705029164130589863464641, 0),
      (11857506663657767637365925705552210724322531177172531251334158219078606438238777074419860, 12456395928862440088688024940792241343373229763281885275244007841808130080865866460946686),
      (34284179466306946509380291140718774675709325350819883281379641642733802153080811859728093, 0),
      (1061202374349099122691623634339409075833789836309078841326012514361907818081380806242909, 133402117122496762211628369667933633424485955902695875620152059742718881404604640252720637),
      (19440743566705418470374774188665722701708135801055935366241175980842572704111681733905039, 128736409402294866412539478984534942416479060713635513688950953350024705078560263689081576),
      (64996371506975281440823786522408250914400979144796944686557130207055162577174994559518079, 71033631659195845576847285652017285359872373697677584690080907824521734967598740186566650),
      (38868271450633554518056994950374807389360601684838726150216065728232022367297329394370079, 141390559308248467689505747971628522791742936515439053590850080367612348218106770801647986),
      (101587296931170534610538763283681668707271413147886996040813249195966541716074012880991031, 140635192612965463447286876850787744977351792966713943323348621444093765523143523504943296),
      (141546261506902941412142080266075595952029186482575219764114550412863763788880849891603163, 0),
      (58955841936238605454861988958715033388248145209227947454618895983465307225453726983953898, 120741658738638841487870424687288135017030640161472301506945304525048967622459371395788854),
      (3167196398809944566761281774723308876076689416211584112539418120496300954713702594303732, 0),
      (25203530652849972574086940824911009121162695716402658822825053788734057208405910869214107, 48748890204178987569674056567127207148860721077764933570276710774665698051734741582981372),
      (65820832540748815637023724628826505223744903875017310969986019070042035435522831971589103, 44830449516380483972264902686462562057454227513331050796454778891377383845263298708264644),
      (119886361058792493020132047187515772265624181972687490615637545698487530763770270831593412, 0),
      (59791142132489094090272104724685038388094555734526778203055618936627450789863285470773932, 0),
      (127459676223897382839140763475090165611297490325406481148985671281043018605455150981519084, 86159565296429935481842258615246064857794031796065035099937524052866374642700961864565097),
      (88904137687226919374011047579174884890597269390572945697020594406185387818578806824119598, 23706365619397628954932431759165428054718975021678811456098160829590035760611802371415913),
      (63308032428722868513471262551805232762973056237581406983367620999731912942273210222799080, 0),
      (79926635121455541683589297491894285213244951883002689538642079295139489978765246661324577, 0),
      (134105021256137547790892065918853547076658359683672819150641166267376426883469862205640327, 0),
      (102225001554191022615436581641748345885569412228672530817652884094538876082376496032574190, 0),
      (111368739878610969880703646288074580356557516704445724464255616176232862208619365834406374, 0),
      (39214530658749530164008771629977200694531967517275954904115216514173103457125045987594093, 101169976149695587065009073250981425901092907953663319434371170162875291883808373848990857),
      (89701960809656955168293841963232227027070116155581454801508725115787454384177928326902862, 60456596084489558325023456968951951948134719994401550060224901969740742423149056418488698),
      (69276249892256838089260200757878051069633097782033121716451969509396929904750101022548518, 101191942677668212620657808425806291015643267572106470187002061521000033630573019757354225),
      (67182410219750745202079718464084045980776664101300968694757716973951000660355515877514875, 0),
      (137621118942111469779679497143625894015199013192810874590925008138330397158888878331881101, 0),
      (142507260250572770498822575632100046758419990007724943505670545689620960755157019659301177, 66720607600425773715085549785419322632621881748100324902201113248078724632665524884804669),
      (382788471711211597149867840026585674256762352392957382156553288588100884783484639143483, 65853626639796969376993778850917480592442486059227184704162412529803364876025476414485156),
      (802897319475775609423542883872113075329085189133250845504924065663031557253845903377772, 132590759298657264325671803439191075969735805896118780366322146744220723270052409054089616),
      (3308033734839531887312161699093401691443838183089794934179924496872713100982705200591673, 0),
      (36268064375153677497291396906878949063310282196132093282478625834340429814979646557796621, 0),
      (73433342039390626933895619615655040801985663297006693390061152426183678886797504060022629, 95817681502354228031954486054838722242360285355391828281728240376879178980945096987909709),
      (65484509665170727259772091811838382237171773548128900068321946795025513606063982722489692, 87211326159628843470330829713265362406838069085631697744105032026250675657869430851144199),
      (29995517854404354482340899236473644140156270727152160591609437529500217884321498236085771, 0),
      (82763693216452343656037603108012606476765176607745007965378938321090797664158620065514788, 0),
      (41904056815567245275437753439512881797227515318885870851060516381354323772360765336353434, 103376197382284403154468947476236865270122849818562422970748250907408479740447202208157432),
      (126620320334452374286437276105818436870193806808074205528942193198051980769377931655522355, 0),
      (87806458216866353442552187242719763165291551933687633867000606590696416447301202764284125, 4520156948704482546033049932994349921739215110106703919178443527458385693504336847207600),
      (75286551152765556994150868141015530995847463086945652947560079464708907393018441791709520, 120702003483531226374207007434640597713464810232988963725749633046973919427353954239327516),
      (131127824159409672377881736977787220318810781375889327850210808167672049789909353795891533, 0),
      (5450606395412778755614980016401025736416219816185616406043912221599378483726966548138942, 115828495641489005792738180965501412102440971165204922146231305855400690043780538782686739),
      (14504689445138775765420164988731509323012248465138276970857268861542553636534081966634355, 44023262672908758413885932204295361827164489203218713345015232081277245011179624029388437),
      (55215453831011474844803827260066307726526920736487764562503910952425626101023875049043525, 0),
      (93066542849029862149428398437197776673185467692201396197573747261199207279512324888717395, 65459004889116234696590426723990263137056466728045597304740213233385228135596596248583309),
      (122816399737901993314496267878991126761525862461378869531914588156053245906756824575096507, 100571818393801147666778684076058894842578481601607514660431537457885910102047736425903178),
      (46024582849721118139829057887505045995000212173014948587381217452663807232555526753614239, 110542852289841561347368632661045802612322078263440020466897266626414240136738521296481155),
      (41287555115412068093549868525542490006208688160142914975615994789428270668678489680656387, 47502106620507759876443375656140538793904898726201837269194911411419523975195427858103533),
      (143455218900464602482046157076377512499014147590643448091921996434099214014253715489902926, 112088788647819021177535336284345615935407569594757855068895541167075408761387007979501643),
      (137145698890945806882880469238016187395573209235926662848559194731453929640072425217103515, 79688098366283416491843835531068365517593612621285754263498882880591052667425871530088183),
      (80603119660808127822339135787524862960380937719957998021208324590345450621248151415385714, 0),
      (97876390516246583266989738971646947333719152976344097444253415412744790578345719542039835, 0),
      (131121371545209571956146627132375686971959305601544952787457748341314687603267945385234950, 0),
      (87609600857171692955860439832053654853079037621804987808230222114820776662352663326524542, 0),
      (23719344848705516491659885573419102131286290479091688839032933112913481286467915850914961, 103772543205876339828494719940936505133358054739103972022789673742599917336224995004408253),
      (71729392267059195907443673479784510877314529083391647931963231549054580916376758168967091, 51161257229138973696323354146046892465500125339486222185880217685224855128737204868276047),
      (68663718907128865331928931702319192670936672434919186562840107868215669384262501659148992, 112639121793330816604722463995441348033056312616073473436486048553417158081849998212586897),
      (12653626979599945335155282414084334936822739326057570250468679148048840335110880572864438, 60035513787368367246246446534836469701838606835778809372801333962423827928582393453278599),
      (105366264274588228575013195799540674514900663533212148903935518962031818857302452934305670, 71831324547276517351586819021442992748287985347273500381332422322333086825578195903580806),
      (66880491471907078478969049187530898124470370526388260968665082156134502401261671802774249, 0),
      (68782868568807942441408152959956867853839617546364460601706060629734837804700454561061587, 111112092335332619725909217374204527290209791972526822038186121569296896534830577302801753),
      (59764450362963985046561804540279122176100688562980795561150237196490073622385232539075038, 55259148367192222245759381420196100445103271585199409591754118314930441563030319070881062),
      (105058349043983121337305426765953367983884366953899009272608569757396152316296746339442923, 57562606885784791192633155340228806416395800666444363772858324701489248077248341142047732),
      (2120790103855537122950237381981636166732153327536630123020662699128099768712865709202239, 53950250719362160261681851115322980625764770356451644333276950450856252524903504695637655),
      (142620992798202197645954729895721422369290333466757044151633112259539822946844856386859004, 0),
      (21587513282535161498581512324356134338868600539236928193240606421278996538811109725037768, 131116262087366716989587492353322888480491781470204211674619670385882188035673959188691629),
      (5527781361874025518276178708264111486816770442000214332926735316417575108284129303317602, 81125164937477093336741781124993813422634247207990483369540273103007265220150138178585855),
      (121206607255368031672021476204265543992201948451284597202859710059715334767825228322111385, 65692268524141864188037628847193635880408095502239111942486430816603895799695077992809116),
      (11556406988524919253779136520909715446642727269026671546149289452250837044779224014096036, 138279851608792945645714413322744240089109117422391145376942331197141441755204667426513390),
      (119557197533014658252117821751957663139678819288348470549985784159512520854055506351902328, 0),
      (121904110657832794528771953248611822039863720369157344409594198960018229866592473281727167, 35338725346673186736302262283306965498385774623307934527743701410778720521088483518924356),
      (39303350721498352920971867552505046712355410898769335151950517814371631677675313498892782, 43535977137070977711861489866694761872688526703419028367376628028657384646893265819491603),
      (106526930478609897546787034727674390692996767256640417574892689464240798280106470153663030, 5039875886206553910340854196126674551919731846503143997406385561172956931397907907538951),
      (46474643732487048734371038125408868229484585529092875199238890475441180389927909820971898, 0),
      (15145067345669991539687178053344585305239728921086210133171714926484901579756182549826740, 0),
      (53366559981781135937673334172894686049428138629072636266411554772108116746255304374709655, 0),
      (62717928035828274765017255891842676575779706402397215381398913033803521821907297940673976, 0),
      (138522824479735017959301355834331472768849438457815392801951612667581903729230410244633267, 0),
      (111242072848423170956963693808403526192535270005119070238661764780477182595072588114549706, 129060586022645701639074711902947666947715328787261667536078286584623422449704531540072576),
      (123639055603489112407203570120716585597728229737620190660480115967664212382082271573188113, 138833236033846600776631970995578545276311327198880548335812897113509670237356647078821712),
      (143631754509793679291772051301028864939002654571596100148283685373706374605681397276934044, 0),
      (136519002416720473324405595316682989244627857042822379009894732348121510277360724376600347, 0),
      (81038621576126647233761956428252927530746043097723191623317814020959023686107231548114569, 0),
      (124056204620332903427610606119904226973391123361049601115094010251286873930350076396977130, 0),
      (38209883712593007590784373372332413606241914876184159236006591332130271151036216387006811, 0),
      (138029200087107116708804383892816290113381464139940841168640349772887614414629340263107578, 78065542115597755294613914616084495910662674296305566047790364166106103179445389561214052),
      (101593093650124277026121263084359209807172619815387712535470170529347477060614605363440850, 96868488689673390150933286661726094339788196875351542818978892935971182210535949767004318),
      (66815143805998405600601718693285095734580120293197273004297227713089289698384365812960447, 0),
      (12120350281113071873835376699800308451763288399801678258051543734948882021331820426115538, 21527819072156663739248371046166442431826121954559055888220902795806857801514090199994810),
      (66897116049826434782454648900358495861726584185227823756605421951326362837410377353406474, 0),
      (131247957716583038788023365059336828324276333821221424023064655665518974749511478978576547, 65693577398811707914319012550125489734391173079580052800885600636156887597421005739079041),
      (97097494042974081062217266190363155324549069896361938299951892304760863609590800550789008, 18411355735891859980983324063321303186557975778193253369727240522024328574877033186477929),
      (3575843562426472742196387855329156742226918077991444185892457411796999997613987318449672, 86062041069079081553678066821795130618434794608242295917650805013232636369152365032940486),
      (78769651032868676569706033629425193328550443183115951381103383104158454987177313059127783, 0),
      (29282057513163283956992817859591638317241226215160663823130203650119591809447109863630685, 63298687390579848984437948477345904950813361857685012290296439912648631151949403801647331),
      (111203422773130181344335256942068914648526334570291031140800146544714315050071905605525237, 0),
      (129321005427943242838316525131125732713605112531459072389594951922571083308090096170275937, 0),
      (25113493320814931337321917679232959263056156017823717471957321642272377418074743310181458, 100756541106902913792673100652063970669360198362523813599677506508476038350446208727419989),
      (21412033615304014124542559152571431378946054276915084725908071063251210467430086338739347, 0),
      (20649048760068706636014711248386369016786478553319203879376981659658000690208404585028636, 0),
      (125524019340352685570787822336038913133659882883452568036686944084023515753459582286813309, 0),
      (65358236536474371624749739437830904911236663254165428711041391196414955294951393758132090, 0),
      (82775556711862550173467758782762619589228641066834659093410952728623428332120498057930650, 134869709217268902478244113342006491618001165655969056584625579619805301142568683346572181),
      (120679900532221529292857083726420842232996955034052306029148985056042482451907623552102351, 0),
      (1786755537824021323296844090651911081896268980165930298973951435165103352340362190152052, 102535886454983403440338716503686012629573434245017696386252326089214439971380270305433783),
      (24794120167909779329506647219733126714717955532781857942126467155236592901252594342095294, 0),
      (144334681421057936695854423022171218091697815157683856334740808282222980763599852933789414, 0),
      (63852183433121411272553946463256038934366208707784963132408159489523402464738132935222644, 0),
      (76506481822455968631965631998932892890593493915699858417281025466904017658869968797560053, 0),
      (136474975205010813788992444958593851086616149969395518231442956127702589169148604679940179, 0),
      (142277437127578726122247343084255684667970039530514727349709063865917760086778207035884443, 0),
      (123554415054072454079220450022535307700097784119880607928624188397377009646780251915448173, 0),
      (105390108250087380587306572359478060573861620980202358966799701164829321650972767417273826, 43150939709274824441863602278864199456136742466019297732369275315080338673766507442222247),
      (77599886855308489862075950509307771624867041769333727958764177449108244242878254646492725, 92101728705739318750085800261634937338235565206149093686389908131732918381014358370386877),
      (61948807097953848655824971236466505075902846355396817436712700635975785959291250882224258, 135261139913054461177541592918933768212093926373122242430281875733798905747569670617076928),
      (30368146886966713974097953180381708316796176643174278610899849159076518975052836841094616, 51171332729524585067434203776824240249793209797265167730820769454911797012696975663238166),
      (98930459708318662067480284226871077461008564126749117641483132337136084621066696220896949, 0),
      (39586476276510853472717583537886432905485149731136103235584085924450932715685787257930544, 49932894394673914073878114834849637855998456546606540139404529620559864688420445085004877),
      (22136411747164094932200819611865597790303931069592076728696324231025610668930724820758831, 0),
      (63163212012874751491009351759426362318639537429231598754028175407463067336976191818870169, 0),
      (142585179649534865040964295151808722065418996424861048809451414456931697241554743983789750, 0),
      (90822963445276111922720919101655304106640636959559098715015929709233679801798104348543315, 0),
      (70310528576161270494619417425130681811699120590563210637876365056024700225973788333129171, 0),
      (88136071185972117683541676291962903633397924582347821581765436692405896708349633689949365, 138238377252642472324628331023563706332589970662349534728769125063138696153148552360947641),
      (70993922452579122518157146917179274861738869356876286815775723051150764708712775949064281, 56130899878510506293445300550962361548305492778910567942034120936953104224208723791808910),
      (132069227703332882467102941044658898611977889559144100070994107513507725625904139708455128, 23512817832020899755360201444111993614246398484400895487760722037944743938616851571759734),
      (92263918853873363156044550283994844969963072342246120478313780664178580252034582955666085, 0),
      (5037128393216236183786559635519681285339141866816735857701615150930219514569423813944937, 88284565172659583225435342844205951726098541048653282552196751156440679964859407346417192),
      (62015248331959552564133168044646055304210584350550499871414815623223372905897990831799396, 0),
      (67883968941662701512192238928562347945395892407336656297610791470723132229216180733108110, 0),
      (115192718072565239521440106057380182270269760181650894246187920031754548440030819844665923, 0),
      (45928954982442869416280260111075809928339777829856210407289284034916715538330037311645795, 61640010278084598278276446513943086801175610247039932854208691654643961286633543776916781),
      (18614331217760264526091263321051312699092941178598045530537154610864308217771452849613283, 0),
      (54835583359304265386695559911019984929546922125658999241920099357540310161514642628770574, 0),
      (115723390864173576139293683426034773188030918727739719862508457505203253275133277424034613, 114697353594468198059104563396900390394649508935632695309057120432955506626592052336846537),
      (79488786081768081601098174616978376815664089436221024752941942524442332074646506112622753, 0),
      (84509027515925077819175058007604575312249409274050243698927433889785084825235758530330784, 121191456558915744376683085491878998288970386362355692270121622508162026652902745071865590),
      (88960087634750112675732456256526012066782444159316424479111873015110264332865591207443254, 0),
      (124727478949409726538313257503345365512849226267029600365487610116365654549113835779819567, 9454031753406005664277931120614369017884977802174195280231830939994950913306921426556205),
      (42411514873123729144118419710175028515174150570080385171221408842639281014671318044505169, 0),
      (120132480773581288868994703951151742593138420075460347484058459557267823081111722434832406, 81968051578173044795350673305695471085468757464938180543036936806116583060175293911316500),
      (110028282421679681165055263480712044372032312988985565492379879919134923651413895207723201, 18439585593528567436782834168396055321720240582952747901156514235663960542108787049293782),
      (112966260676116103451154137776014550704433115879736943728073113714902892182921617789645760, 109686312736448404560362483267142820037941802460288922121840845906828793971066001679175905),
      (77605405678136968743800512995071363342148133853864967382264018232693113132492531623788496, 127906617316453043536629749118065758957942871792064353864050143540386526163531155160734569),
      (106900722955320737627858812564321401235643621594327148959476578766613145238013902853914321, 120680482631557314474754669571837473738130433507142126309588627200124429615301318632219039),
      (135852543999127322435016194408649629335551477814825974680479943098099094095561998025490893, 0),
      (67609768403202634346590912900890846525427037723300925095951360228648930033223680639636761, 0),
      (8532807807269313445072664720102793920748382535731926799721551997468771919741746030531606, 0),
      (119949956779337064820665813545255053756964533774782292793077966684214106609100058650768034, 98606356612036941708524838892904373704235390249628800090318093364374209571568858520033202),
      (38235522661980142145955210805220420154251047833842286052846744442901160910299041576776145, 126118385000619818804627740049885873845971638832080798688269369393478723835314893700098701),
      (78732150567278640686544049101133457978733105226143659403229333038422773911080827752045617, 0),
      (124307701524410473465005041072519432638960748682380620982773564550690050022450990310189408, 85654009035153203659386282201327297346107821825644341415656743043754887544914176782620902),
      (58528927298625719778153910608819731218746667112942497706748995173884250356101366565037197, 0),
      (91413860282741481571740821456444642118995940947449226421557891654438718579990692604040257, 0),
      (93354450143170731988979179099448658759655246147122815262265313390273146767163789988617724, 45163706446373384768173491605297091840624663671425024202343711375936593759331345016628913),
      (90737603368867337590366557329295571053816724490870700164141523876125466260535931072663460, 122406429667644825364404181702967558480099621335084421616731443142387416465289028261700735),
      (139427625603052024745689219235557236647955697854946100146465243154064751248998072002170025, 2571983867752239265738864910657408745693305481394848477369133328053644757492001186275279),
      (129834149497250432542604205466491869352863851035573476698965120608879744205461599062558900, 0),
      (77879147196549265357748915290419768952637346139427538716801257328730238234837160173433731, 0),
      (85761506739980035146242525830606181773655858827063677505278677460353239205100841031383509, 119958488411958111193843939394251760476964444351585330036369146508433638351308236189393730),
      (14085368462448928700058928271219574893303238477179706945692029011325480769422389451834103, 140150784847653020766326867914424244871522014122144765456963020711846758504553741056688196),
      (60783502548892504297065258811455112089497946847833791783709147704628103397990446459475131, 0),
      (95690790685359040829781992967501228678195779448700725550193956242774248842855943956668406, 0),
      (19094920464615856921538261211922342870599362527370696817315629815138582201471304609827490, 0),
      (133779918346947737861790144895677512053364206946115191077605748856323910375021516133271483, 0),
      (86943791525982125711793148676935441543036989237638823373200927294328903339046305332155731, 1482643228218542122724423305035652295939043870417652940228866918280605653654729946519553),
      (58020662502570882438459669083338388896900494961546251946934591078466403214692670547248743, 0),
      (27262023105045710784216984893530663428130252089467585398125435629471147420033815992139488, 0),
      (115551735526570955084950496769715406826078414721985845093487787691370627372984039871337200, 30745394514238232290216065288485173188627351716745861367869063460276538246472857663865820),
      (139211329087061414586558089913740246801482460069362350969802082427908190075599093915018283, 0),
      (100082619863570341232492628155917789807993549477769501474551208914961950514854374150008636, 0),
      (134849050099289143762079116847663274442606350173511347055408690407994792186274987424197173, 0),
      (61991192695821597438288236612848510988893906799759564086142417255458586123639137019298704, 0),
      (34388746433346058286164858208554043860976200716197064198870249387313207578141002992957491, 0),
      (27865230352526097919267111066628748701344362506196106079842509053138453326216062499564528, 76626618913649984057029405965613777144690419594698392974615647488556041727353950043712407),
      (103913273215880649032180280013617123663858862320265071463050146481799902914290151113614445, 103814779161939243328611626881976813085937521126160538735705865364993209959508945912157430),
      (112000011869271933534002913456958442761014079495596671084736148814797748532424362708734418, 40488572577073811821501086230421509009995613310578886207374794874448196566214260481060685),
      (110540896262041922090088482142547541385585894310697271910969455240255419531341315766037655, 0),
      (94477178838848048005087774186199923867374722048345339285274078068362532239096359225410111, 73755426634453633327395807366290008378569284750487523535996350117985397280130044493825601),
      (41274172669394417775807096939121356291702195508118932931375111599816612434932548375087510, 29778331670849285252896247638106603105854942400312465963843766614798148683961115569633039),
      (64617683777680133234739928769310593851977538159956228395258974843962746167455006926208951, 0),
      (70109951692422860775246422020213425077429975050869462831332655986076652337212122908599138, 0),
      (37022866793944119391022885578027236469042991244305603091415345306870706860623381680693187, 31295024443117447490338780378889993748589019927753469375391642197207684355271423156756055),
      (23907430228767511881916134232278892768094332977192023236634612932920175449672949350976375, 0),
      (67697911861256168176233470805951270169493566274914982230780060947218123569900363482711771, 33989174341406152628930589809383140081062530818006529753544630168990624939805830130367510),
      (131330177917190843270421067967135660759367802328036293610846982411571700085002451470539408, 0),
      (100135447033453502089425890997422716363542038121313531280284648457097289238074638642100412, 3145684694601303388423209221503264635116805857859816771183249568750234406660258973349185),
      (74107058591447897736726657835433276319850619611272927574547146619097344244496204205224064, 122676110235531395803867396761126665246434375251926616401445195540985681044740217228563852),
      (21971890649100215481205103162037444968207945298436488760829910074328988601054064437141406, 0),
      (118577172654547796277051928745199616779626359551720569383985426954029640405693941326441071, 128284788494114541707801314426179102112091854389216181047407822089940548140959818629486453),
      (107272640566305032199092975058020999609661977608253071943696026020988555739953960346130908, 0),
      (69744670820676414270309708299134085420081846599171829673622952761360492004552764260373109, 24652235164368234509856942244026553226149379682401339242770826800597009698915744805468457),
      (47937839640226017712505567519548629640674113236181634626952643724994499318221580688125488, 137972993613124890672776953065417409248288766182147182082518242014232068725926241234320769),
      (110120958327104633831827096288136084030634328169197799685430870440644688578804193007888991, 0),
      (4093665733834790925432979553917206314565283112147942447499515116972614648806782786800034, 0),
      (84826118439621614588091118318964282491199438766245108543489471333703073478872954495974869, 0),
      (118473896834823335974383779814998432402220780227733805502077556801592265798574089591937800, 0),
      (131921983620107360313006230333415124033052218325376853596907749816753495832075666480367817, 0),
      (45370673768231313662510253410146273608824425147799965017083165167231785646096527069201299, 0),
      (72509155995618964494519385137750753944212598674288988883901820830077240431269637115431797, 2051995710340758731295075762394110078112363927776787682004388292804140688541140913490024),
      (29709016011012913688891508329389928757351079269201363208068268422063646466784673786081168, 38626143727040820223458903164623925059257175352463552051971385005609905943164197346513894),
      (62098456939946870285159276717713652551650595123830696737434835676124153608145116037531452, 113265835591669504652814771688180106708983661342023253778061688364094179964693104843215210),
      (97123014457944029161146280332186342724478215286026281600360588399026264349300532647757476, 118279179657779635704969700108240542305452098736771768106509303287457690487832162414789380),
      (567884201487203686634686770070091301164403996445286855601550005729177520344079004011851, 85220278088725157303988691805639225724433391628236979145757833744785495609919045454470538),
      (34546996078459534485652603483263442466113372663465768739752434010778003144023311007432038, 35777818037335061461240567602833740162402347952798804013407951094724374587852739392434381),
      (9810487646666060231952695407540506337523428591388057853183570801854431960137876709884353, 37944399075106169543741803976653352655378115628411031441517531351015518091401795656999778),
      (1978215632230426871569924615335077751744699258541192969175942268479748286407117818742642, 0),
      (115381219037454644172324640480031038247922846006044667995796844422753263189380577612241260, 0),
      (66606433820878516959701950027605811008445875141039871014312976802338523534199486219057748, 0),
      (129213529671603823528114758631942322476877406909972012520680407858813679093220945044275333, 114199618923695952307162660503151265690034860760080744208862037560538065276419382364899619),
      (90380055583637950481780742384167448130187761208557301832808299917018894971171678646617939, 137103882880071528706172758309496822228666388384651014394393245160914420438893502701687245),
      (134092214086633013477999240965371069333754434733748807627086140478786283706321256612574182, 0),
      (136578827712580219034604533470012251574274667705173708651941338228263535734199016935808753, 105068983204926671777309383751223967419873798620977898329576033026238029523091351039183520),
      (47186728672790612389389152229131850427722132211282511274429509460169521936622310811529285, 0),
      (26399316420242722347631882065273222700529445075587607971526953913517224604832488540438819, 13906982239033051687910141507738384715652466442743655151606371698437303499189978252538995),
      (16461668205781126319578236208185478393301678739044548097340095836003605197638746625530228, 94119460564605598422181088501412595329557746521791340394690983816195172722253790479284913),
      (62929430891803214012283800204615877213887392576615058673845091748617853214653707672168909, 0),
      (111532492104827479168287956381170971174994467643625198116273994009121697074821007468065218, 0),
      (60338180121432833093913580863209545525038478357016984248922962162572527493588739611005210, 0),
      (94365462194601656895361792143455519854472026948954218357534552906673222338035582522815362, 0),
      (128374827535416659246144066311976447020075386250814601920896099602078341328690780870067388, 20670530554516902405798956319304820572963570387284873202028416549320922605640148969565131),
      (79619718977335585457253601912795368417443559108511919871789930523867195398001415231323477, 0),
      (103012174220964222327203838910117151019794558184096634343569156047295062279623525889891434, 59607898828557374997508491228390199793208901168415786322965498828745089842298838273456961),
      (93222914411175199764728092312966231940952428143775502945618995154933151812260354620864668, 48473699878539554938907666888292770645322153034770251359481595708226381120801317187238960),
      (140613871498672719926427043640571719126065318774612180223500899311779880290173590174633411, 0),
      (20986053758580423434166528029811535334968505817678014002017360936384032115900638771049170, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901 : Nat.Prime 12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901 :=
  primeOfLucas 12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨619, prime619⟩,
    ⟨1360591, prime1360591⟩,
    ⟨144897131404329311384765108432117121929302463062543376197755906128570666868272300578564321, prime144897131404329311384765108432117121929302463062543376197755906128570666868272300578564321⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def factors1238 : List PrimeFactor :=
  [⟨5, prime5⟩,
    ⟨2477, prime2477⟩,
    ⟨103993, prime103993⟩,
    ⟨284741, prime284741⟩,
    ⟨114519953, prime114519953⟩,
    ⟨1219416313117078333, prime1219416313117078333⟩,
    ⟨3514735575983823378579684829, prime3514735575983823378579684829⟩,
    ⟨3067278206638033914936070060979964425377932183065846430361, prime3067278206638033914936070060979964425377932183065846430361⟩,
    ⟨255320754650506021612832628610018497830593052490577162112797, prime255320754650506021612832628610018497830593052490577162112797⟩,
    ⟨2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877, prime2751321679640493318511403371083489813237959229444921708307683418293994785983237263311877⟩,
    ⟨12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901, prime12203320867410510188380523611734609089956226029533122299908988086065903907487610670650694359762710901⟩]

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
theorem no_divisor_search_pair_at_1238 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 1238 + 1) (hqd : q ∣ 2 ^ 1238 + 1)
    (hpbig : 73 < p) (hqbig : 73 < q) (hd : 1238 = leastCommonExponent p q)
    (hn : n % 2 = 1) (hdiv : 2 * 1238 ∣ n ^ 2 + 3) : p * q ≠ 4 + n ^ 2 :=
  excludeFromBatchFactors (d := 1238) factors1238 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hqbig hd hn hdiv

end MO239499.At1238

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- Exclude all candidates in the finite exponent interval of this step. -/
theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1_H4_R1.H3 := by
  intro d lo hi hmod p q hp hq hpd hqd hpbig hpq hd n hn hdiv

  have candidates := MO239499.At1238.admissible_exponents_between_1202_and_1262
    (by omega : 1202 < d) (by omega : d < 1262) hmod hdiv
  have heq : d = 1238 := by omega
  subst heq
  exact MO239499.At1238.no_divisor_search_pair_at_1238
    hp hq hpd hqd hpbig (by omega) hd hn hdiv
