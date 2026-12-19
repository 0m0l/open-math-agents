import OMAReductions.R_mo_239499_R2_H1_R1_H2_R2_H4_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Sqrt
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

/-! # The first admissible least common exponent above 1022 -/

namespace MO239499

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- The congruence conditions exclude every exponent strictly between 1022 and 1046. -/
theorem least_exponent_ge_1046 {d n : ℕ}
    (lo : 1022 < d) (hfour : d % 4 = 2) (hdiv : 2 * d ∣ n ^ 2 + 3) :
    1046 ≤ d := by
  by_contra h
  obtain ⟨hnine, hprime⟩ := exponent_divisibility_constraints hdiv
  have cases : d = 1026 ∨ d = 1030 ∨ d = 1034 ∨ d = 1038 ∨ d = 1042 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact hnine (by decide)
  · exact (by decide : (5 : ℕ) % 3 ≠ 1) (hprime 5 (by decide) (by decide) (by decide))
  · exact (by decide : (11 : ℕ) % 3 ≠ 1) (hprime 11 (by decide) (by decide) (by decide))
  · exact (by decide : (173 : ℕ) % 3 ≠ 1) (hprime 173 (by norm_num) (by decide) (by decide))
  · exact (by decide : (521 : ℕ) % 3 ≠ 1) (hprime 521 (by norm_num) (by decide) (by decide))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- The first exponent satisfying the necessary residue conditions above 1022. -/
theorem first_admissible_exponent_above_1022 :
    IsLeast {d : ℕ | 1022 < d ∧ d % 4 = 2 ∧
      ∃ n : ℕ, n % 2 = 1 ∧ 2 * d ∣ n ^ 2 + 3} 1046 := by
  refine ⟨⟨by decide, by decide, 121, by decide, by decide⟩, ?_⟩
  rintro d ⟨lo, hfour, n, _, hdiv⟩
  exact least_exponent_ge_1046 lo hfour hdiv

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
# MO 239499 divisor search at least common exponent 1046

The Cunningham factorization leaves two large cofactors. The prime divisors
of the first are constrained by a multiplicative order in its residue ring.
-/

namespace MO239499.At1046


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
private theorem castNeZeroOfCoprime {N p a : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (ha : Nat.Coprime a N) : (a : ZMod p) ≠ 0 := by
  intro h
  have hdiv := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).1 h) hpN
  rw [ha.gcd_eq_one] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem zmodReduce_val {N p : ℕ} [NeZero N] (h : p ∣ N) (x : ZMod N) :
    ZMod.castHom h (ZMod p) x = (x.val : ZMod p) := by
  rw [← map_natCast (ZMod.castHom h (ZMod p)) x.val, ZMod.natCast_zmod_val]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem scalarOrderDivides {N p m : ℕ} (x : ZMod N)
    (hN : 1 < N) (hp : p.Prime) (hpN : p ∣ N) (hm : 0 < m)
    (factors : List PrimeFactor) (hfac : (factorValues factors).prod = m)
    (hall : npowBinRec m x = 1)
    (hcop : ∀ r ∈ factorValues factors, Nat.Coprime (npowBinRec (m / r) x - 1).val N) :
    m ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := ZMod.castHom hpN (ZMod p)
  let y := f x
  have hy : y ^ m = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one, y] using congrArg f hall
  have horder : orderOf y = m := by
    apply orderOf_eq_of_pow_and_pow_div_prime hm hy
    intro r hr hdiv hz
    have hmem := prime_mem_factors hr factors (hfac.symm ▸ hdiv)
    apply castNeZeroOfCoprime hp hpN (hcop r hmem)
    rw [← zmodReduce_val hpN, map_sub, binaryPower_eq, map_pow, map_one,
      show ZMod.castHom hpN (ZMod p) x = y from rfl, hz, sub_self]
  have hne : y ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.ne_of_gt hm)] at hy
    exact zero_ne_one hy
  rw [← horder]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)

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
private theorem prime23 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime29 : Nat.Prime 29 := by norm_num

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
private theorem prime53 : Nat.Prime 53 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime73 : Nat.Prime 73 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime89 : Nat.Prime 89 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime131 : Nat.Prime 131 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime163 : Nat.Prime 163 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime173 : Nat.Prime 173 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime193 : Nat.Prime 193 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime277 : Nat.Prime 277 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime283 : Nat.Prime 283 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime431 : Nat.Prime 431 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime523 : Nat.Prime 523 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime541 : Nat.Prime 541 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime557 : Nat.Prime 557 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime743 : Nat.Prime 743 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime883 : Nat.Prime 883 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1249 : Nat.Prime 1249 :=
  primeOfLucas 1249 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1373 : Nat.Prime 1373 :=
  primeOfLucas 1373 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3037 : Nat.Prime 3037 :=
  primeOfLucas 3037 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3533 : Nat.Prime 3533 :=
  primeOfLucas 3533 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨883, prime883⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4457 : Nat.Prime 4457 :=
  primeOfLucas 4457 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨557, prime557⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8369 : Nat.Prime 8369 :=
  primeOfLucas 8369 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨523, prime523⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime9739 : Nat.Prime 9739 :=
  primeOfLucas 9739 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨541, prime541⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime13367 : Nat.Prime 13367 :=
  primeOfLucas 13367 5
    [⟨2, prime2⟩, ⟨41, prime41⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime34981 : Nat.Prime 34981 :=
  primeOfLucas 34981 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime51283 : Nat.Prime 51283 :=
  primeOfLucas 51283 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime258101 : Nat.Prime 258101 :=
  primeOfLucas 258101 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨29, prime29⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime351457 : Nat.Prime 351457 :=
  primeOfLucas 351457 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨523, prime523⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime879199 : Nat.Prime 879199 :=
  primeOfLucas 879199 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨23, prime23⟩, ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1112131 : Nat.Prime 1112131 :=
  primeOfLucas 1112131 10
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨1373, prime1373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime27749893 : Nat.Prime 27749893 :=
  primeOfLucas 27749893 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨173, prime173⟩, ⟨13367, prime13367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime58154923 : Nat.Prime 58154923 :=
  primeOfLucas 58154923 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨51283, prime51283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime83745017 : Nat.Prime 83745017 :=
  primeOfLucas 83745017 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨73, prime73⟩, ⟨193, prime193⟩, ⟨743, prime743⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime665997433 : Nat.Prime 665997433 :=
  primeOfLucas 665997433 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨27749893, prime27749893⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime106656128783 : Nat.Prime 106656128783 :=
  primeOfLucas 106656128783 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨131, prime131⟩, ⟨58154923, prime58154923⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime547912280753 : Nat.Prime 547912280753 :=
  primeOfLucas 547912280753 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨43, prime43⟩, ⟨431, prime431⟩, ⟨523, prime523⟩, ⟨3533, prime3533⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2021992410589 : Nat.Prime 2021992410589 :=
  primeOfLucas 2021992410589 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨43, prime43⟩, ⟨4457, prime4457⟩, ⟨879199, prime879199⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime10517093353577 : Nat.Prime 10517093353577 :=
  primeOfLucas 10517093353577 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨523, prime523⟩, ⟨9739, prime9739⟩, ⟨258101, prime258101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime279567074445277 : Nat.Prime 279567074445277 :=
  primeOfLucas 279567074445277 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨34981, prime34981⟩, ⟨665997433, prime665997433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime30679391590990129829 : Nat.Prime 30679391590990129829 :=
  primeOfLucas 30679391590990129829 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1249, prime1249⟩, ⟨3037, prime3037⟩, ⟨2021992410589, prime2021992410589⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime61358783181980259659 : Nat.Prime 61358783181980259659 :=
  primeOfLucas 61358783181980259659 2
    [⟨2, prime2⟩, ⟨30679391590990129829, prime30679391590990129829⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime47643611200860147977473 : Nat.Prime 47643611200860147977473 :=
  primeOfLucas 47643611200860147977473 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨523, prime523⟩, ⟨1112131, prime1112131⟩, ⟨106656128783, prime106656128783⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2696104933016212609416461 : Nat.Prime 2696104933016212609416461 :=
  primeOfLucas 2696104933016212609416461 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨61358783181980259659, prime61358783181980259659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime127532599042261144978125484544688931081 : Nat.Prime 127532599042261144978125484544688931081 :=
  primeOfLucas 127532599042261144978125484544688931081 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨523, prime523⟩, ⟨83745017, prime83745017⟩, ⟨2696104933016212609416461, prime2696104933016212609416461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def known1046 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨8369, prime8369⟩, ⟨351457, prime351457⟩, ⟨547912280753, prime547912280753⟩, ⟨10517093353577, prime10517093353577⟩, ⟨47643611200860147977473, prime47643611200860147977473⟩, ⟨127532599042261144978125484544688931081, prime127532599042261144978125484544688931081⟩]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def cofactorA1046 : ℕ :=
  20472495904992014508515447610997893400945773811002926132283954877060969676643057167627787250194690360071249

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def cofactorB1046 : ℕ :=
  71524734742969903728015051968752485005803698463404930100756245311341924488156267434225082878661380071322218753933

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def scalar1046 : ZMod cofactorA1046 :=
  8329163957249158518774652141368845113676276929535261852336169078935060150835772080825931327760697350691589

/- The curve-order witnesses were generated with PARI/GP and are checked in Lean. -/

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1999276454577271936777687 : (1999276454577271936777687 : ℕ).Prime :=
  prime_of_curve_certificate_compact (q := 279567074445277)
    (by decide +kernel) prime279567074445277 (by decide +kernel)
    0 1
    1557153758349561207350466 1470322568123780492780800
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1486807918804845935303909539861 : (1486807918804845935303909539861 : ℕ).Prime :=
  prime_of_curve_certificate_compact (q := 1999276454577271936777687)
    (by decide +kernel) prime1999276454577271936777687 (by decide +kernel)
    0 509099191192438276233033389263
    876117840279820980397175605140 218503648171421890699142264423
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime38657005888926000763521132657737 : (38657005888926000763521132657737 : ℕ).Prime :=
  prime_of_curve_certificate_compact (q := 1486807918804845935303909539861)
    (by decide +kernel) prime1486807918804845935303909539861 (by decide +kernel)
    29041486288037099903242584814076 0
    6882619186759979478729108191139 11525745384932939893919834135682
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime15308174332014696360300733892865497 : (15308174332014696360300733892865497 : ℕ).Prime :=
  prime_of_curve_certificate_compact (q := 38657005888926000763521132657737)
    (by decide +kernel) prime38657005888926000763521132657737 (by decide +kernel)
    7753353715842045358488609749181235 538871783756884176968275911389450
    12336024646747408637468963902308618 8753667485201918204425414476854256
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime295156683500003963306165553143183932261806881 : (295156683500003963306165553143183932261806881 : ℕ).Prime :=
  prime_of_curve_certificate_compact (q := 15308174332014696360300733892865497)
    (by decide +kernel) prime15308174332014696360300733892865497 (by decide +kernel)
    98511363178640325892995951975219356904428118 0
    192777229118931584287030900309770205187106473 191924272336365683856948724426046160357496208
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime741287216281038548834624297860885849420605314999834941301 : (741287216281038548834624297860885849420605314999834941301 : ℕ).Prime :=
  prime_of_curve_certificate_compact (q := 295156683500003963306165553143183932261806881)
    (by decide +kernel) prime295156683500003963306165553143183932261806881 (by decide +kernel)
    254955427803239896828659991622356827504835005887297380155 0
    566162613993197096657713613279323501656245873114893824162 309218266487675574145540325250883158840827452226166508003
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime10006424124433882993693626694275069716925153780739525412272193881 : (10006424124433882993693626694275069716925153780739525412272193881 : ℕ).Prime :=
  prime_of_curve_certificate_compact (q := 741287216281038548834624297860885849420605314999834941301)
    (by decide +kernel) prime741287216281038548834624297860885849420605314999834941301 (by decide +kernel)
    4360093045556376755603021740198033505412615800466427695264503801 0
    1908713869470910959602696939548241079093708466130227338142520688 3849421813050670370732256338243060522878264910892381363240802865
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime163622381877272503858641334605836140430683003560117377061566923835733263730787 : (163622381877272503858641334605836140430683003560117377061566923835733263730787 : ℕ).Prime :=
  prime_of_curve_certificate_compact (q := 10006424124433882993693626694275069716925153780739525412272193881)
    (by decide +kernel) prime10006424124433882993693626694275069716925153780739525412272193881 (by decide +kernel)
    0 163622381877272503858641334605836140430683003560117377061566923835733263730786
    101011696167940126963547658319924898151066595179485068138952586647069332591271 146333389873482781790955402831285427158773463659677135817787124787556832506566
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime120753317825427107847677304939107071637856803260092539721246171399363413083279531 : (120753317825427107847677304939107071637856803260092539721246171399363413083279531 : ℕ).Prime :=
  prime_of_curve_certificate_compact (q := 163622381877272503858641334605836140430683003560117377061566923835733263730787)
    (by decide +kernel) prime163622381877272503858641334605836140430683003560117377061566923835733263730787 (by decide +kernel)
    120753317825427107847677304939107071637856803260092539721246171399363412932751531 629407744000
    47538846202281789949525284090831107744383176694460325018744741267769183226181274 112996770829577102043624002355063565747016138581959152484377448118267294221237778
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5503212177770313825959147851196973863726989652369470125238285329690655527885529527484043645887 : (5503212177770313825959147851196973863726989652369470125238285329690655527885529527484043645887 : ℕ).Prime :=
  prime_of_curve_certificate_compact (q := 120753317825427107847677304939107071637856803260092539721246171399363413083279531)
    (by decide +kernel) prime120753317825427107847677304939107071637856803260092539721246171399363413083279531 (by decide +kernel)
    0 2809700463914342707085286470477799731014839389487433188867425979469484526430996311176572398748
    3885298673358967696000649436799217149680343352140390754966997253335457165290935857762182219826 2726122211412126141848382747039388999255480380585314123712233378156712987623924746053948922539
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime22012848711081255303836591404787895454907958609738287542478181205597483886691071658867938844781 : (22012848711081255303836591404787895454907958609738287542478181205597483886691071658867938844781 : ℕ).Prime :=
  prime_of_curve_certificate_with_inverses (q := 5503212177770313825959147851196973863726989652369470125238285329690655527885529527484043645887)
    (by decide +kernel) prime5503212177770313825959147851196973863726989652369470125238285329690655527885529527484043645887 (by decide +kernel)
    51667875 9214209146962095087697031880189654930355744445371146918973375491064664011771414663674230550548
    3938469347898521910993697453885621232372805657073971000984075028318703917386020413159096350689 10583884430604354313501769082450205877354076203307310392816624679712110049301576351843221637502
    [
      (21991058286736850336956348564715602680139085568440496793584215583446626687819250153795333862384, 0),
      (18878278740876440657937494392031791253957563506632547816694150631346960569197357022858150583232, 3626046424904657921026163058278254329959668282353669831976140197973782321264588820957875611139),
      (5029448736255738958060310245242816115591870127852629140900459520260785557684897842988716390815, 14925444167912250303917138833254933956734822223037763445349110104977963865460691636600554364775),
      (4456189073953269414439469572601608780435263803020148638890029165426905226753895555945917698898, 9637274381716985296063726474384378150005527311079512026605420564864962779436564715606682460666),
      (2640669953957397427619644706013184280562358910373075920916944879617971001468834422318453189304, 15033704751643697966894220700076509782964253546302092602250900447923137031297295904643183274885),
      (15195300100435664544131219454763284559223945756376876878827490940740975379400872538366844389075, 15173130246841639933692787925280862501574809065712073207004520679796321322241493680054460369487),
      (20389840918849115254735343905849220410440205710370482389121930059480075687952202697606780909020, 0),
      (13548433542190144034508156517753676527213979085674468832323572060706302124991086670284440596235, 16701686170386445697480023553663775622537926251486127405801170868992073260594390661028007607397),
      (14630027368694480681487430750970069844090289566424044286449737269323024927535678701327941549112, 16961172662856058163740116401993816491872812831811860468756611948354538618071292520024654206879),
      (17913703357772475606375300023817684952104121186857118895184642064113227864302824808892634556322, 7858758070720844451460900747000132932572304827919859458777055828075873217197716056712829841747),
      (3379941046163565038057059751355578888582144150983803944509511983363957810785580171633448050313, 0),
      (11990808157001069657357286467607439813315327657520726038102384504012083019353383724987549342532, 0),
      (1164663457854130242609816733441533622044418383670419354654701424148357211743681858334734790925, 10058614945812225924915395896807851666016773794414324090624186787966323541531027410312928517048),
      (9757707505695631169367859173158066180320391490373421063382255175943255108853351063479636363055, 0),
      (7364271966504084040807905148511045223544465827408355740006799579711716708155574297765439610484, 12058138235175326755704122383214411908342827807119964414596739221516130315574533044210058006741),
      (5438761713966025493169159066126083529199438346363830824484479880558815042444291724720059810585, 0),
      (3310542590919535180703737806128301415154774600573182187287477935750531816287184636315096911144, 0),
      (14619216314391543900974366228610034866462327077600734455419206579653340827227893828373383228623, 3820470903776822452378485494879344395187751795425739597494552548321986088024971795230585616397),
      (19086345472074070473661992325660868089672964369417180843685330876690297164230675015747197181823, 18036991211901986509146385825982880124237145036151300989224023879748659311881254030793387178237),
      (18599461135193520293279570376266030275968770193012420683878050182891144975247146324075393114022, 6657682242092921633107606780378464679474289783933044566425170289427898105254893648755809412001),
      (10266729500863843913148508063714665190229283536922935267602119563862262162297670574580652698012, 0),
      (21716270228448647192045113802310608421077672350621956853890949385233928827457152469712419755851, 0),
      (1948854967272320566891104433880263832924996357820960361024576750794019740965456578802992633236, 4078480224567064115826198479918328799428222626562169823190159312484737062724144711501067129763),
      (6069409978392443609173262931627804659769370860611724383844132844589997514031985789883328704013, 0),
      (21817300489131741060234445395037368741871011381410200883870302538865390998877684837612916557285, 0),
      (4300254121918948381215933741776751853222694543625669021677803354605734590060655798152875547255, 0),
      (2250434857677558319314589452481711716512813079180309796680752224634837466461401704422203902847, 0),
      (11791232421056597659757513819673022588575550197441635133254968606573092496409722978330854338043, 14860911216922614318479656847279977425872136606771827199303749084752066591856275361353543950839),
      (4931217496417782134488326924060044214419608290026207639696330665925332834139673440606621582554, 0),
      (15158922105712301096087024036914635462427736724539875790154790652430340764085294341529338111904, 14288429214236339587170268475153320737710967319270420403349751900949684746950113463616803682198),
      (17400024894816355876918698581173451899049251195173614636751297452704151409522655798167888990795, 18131323470269697867482390688780377094176828675129149674055364809575064520475625578838611584572),
      (3969142898221628210848173805233381920677287745698617407045222057824496790054017864678245544064, 0),
      (4924818996516434555310340066662718103730225891776553138435805675216749925627855981827707040218, 0),
      (16557631743291217508265891179814093554609115807858773978622892020348993752385218455923609749854, 17002100968169449680302025102759732021530920548235585953792955446454847885945308846155001782179),
      (2321989918676366794061168053709555162834378401842836107869114110576018979161170515692446372328, 11304230989202090276730022540465494048635275574830685948124353233400878079412015578815964588267),
      (17457699252960921844827057528123450056335207297409632220737626203225250748985256712731488243719, 2627863262469677594679456643584589952461899101429855022731056290629306935673918460308121929973),
      (438490820009870879538190836898258106414450994285318791697679407443043322911031603681205169018, 0),
      (17810724477594741644074154885676943329537958511255196349594875514054967595018585010405130769559, 0),
      (16784497730961907845017135864516951654793380358212663650301544322325304658445073594700774605615, 0),
      (903622606043131931953633055373571301247282119590979057639037926045767053014004621798934749124, 514411538823926153039586545934608513427966024360212694076864329343417102666449799915652561192),
      (14092381016437718208932306809409190572934491490791443347676272090068022825474998752841544889033, 19353856723890170052213556249274698701004312558967189895405997188481853983938012326373938629624),
      (689185159500680862016242294759785023672954831210783572205037714646862934984090097403480555468, 0),
      (19226222730770885146706939636205606944482770158231225877582901751226983605087654263279584819637, 0),
      (3119402972844451274326926227128954120253835269238135602128086215772095408519073617622977540459, 0),
      (5380082881410655187433392569286335556231032820749254770778486919558340984666058272435854729126, 0),
      (12977940054723824670072725401999926602024155557520216727357810839033064669977569677911774698655, 0),
      (18067683046011311322136399723366586802455551679896476013459891526332457271250871056894674612954, 0),
      (2265691127604363526412332616348563901617415108395764077249875632263322796982980377451726058562, 0),
      (1827394346020338441550509474116055992747342264620729964747540660633399635676199973981432594518, 0),
      (11111147105793976691089331610610608660140280102108476921649123254247732164767791251392238675005, 0),
      (14160779484357056764937011242832219762638732571951540068255451940502424389892950455822791467804, 12096538093562016761385128186965748590676177032034036310754717736941820076726034360039523164192),
      (20593662995599295719166500174226077863146628128050770519331520194314004176611329054779239554529, 17466959091105307388696334997388226556292826141573798291423483453318073446080955254842583666722),
      (11843887932134821154635772217506633213450365929743288366871720826708516512214001142766578796162, 0),
      (1158655323172167302865396664933121526031851389603388209633019921592354944794014701639297614465, 0),
      (10579652417178812651675189849099248409846921168895666227996325120684598261310524789635115527493, 0),
      (16184383591386983870151974292535616642782657193026017458373523296438765213895576526134580283205, 0),
      (438220632081121741823060619724570579001689297019562244948421262610638521062411090824257435098, 6472471093087801684506277280195585578308540899413505902509749955126569783907955937507009730108),
      (15272074384128277924264060537420103623943050226822376419780501674257692717948547570420641786574, 10683304428692459732229280490756129858926886588322671813113210054532779987981075081028326195802),
      (20826189522200019037225199204989189120866609754316978600486413499903166014159290125495818077368, 0),
      (10857928636728315058001009307496465842723408911890741281528482609275028515572618670106571868745, 0),
      (15318314881994645232866929678882249910020032241728994921414206840376914180491465322075857626456, 0),
      (9327797451058594053060526068697979041615183614149668254426099524596664820207305238673859231093, 0),
      (14245348425959718677496876028494071623714532658124741923653819026734210161012212362782488142739, 17276466547648915862209591042783423986587779868335431509926015157130896709523527598879082661125),
      (2944959633245027980136110367848414972150552233096866759154402007466461152965281617471795298519, 0),
      (12629521156971082990918114990514031336599110346247139783876435900380415911696851474802037466674, 0),
      (3275917431944246096408621732351927161069588518369879453953782075005207030284249993804215978034, 9270023246394554473977583045246050434951217759225592559806911809379040140316124167073176524928),
      (21296668393981975702213891652709586247816892695629920403850474471298279305241851146796001546661, 10664590469988934433310008003657578873095780142244921097904044621356105693874380560810149028901),
      (7511848049690240515113626892437984509947801658946285123790307453296964268568685549683034530327, 0),
      (15979948141581706915616975819912275748490950502045198110790038431861173075245114056640523036508, 0),
      (10899632273785031526058474394662255887757912864150076682728685777296195601007214968148250105076, 0),
      (2556796093601346959638738393860605479360220081289608285360724826782522656649143783830406427405, 1938180788722876910909545209596043037999398556432553451090794875983889968760711406167120280099),
      (7524243864404558920312722732276664804442205717878459179309044043460108041839452268934671532399, 2146037616976864866289380082874202065128048850976405773969391640739189705599856900303752660672),
      (14741802610560404818701335248906688293455049398795517937645318247747054790609382677639719053907, 20320272757970471375578266727233695536043992686381234742595778507027759922433126001731099706061),
      (19554138810331111072767208248675336702531625015037701565041982657359735337500506285561598746563, 0),
      (21753235139004793908443905455398104811266254765652914036253218279912017519072867909268440472269, 0),
      (16274288977350660253890407951933638399865504653839073231318650105415062747991920132478260694474, 0),
      (12818030869078483126104073344713229123949338177187404761761284553798949173539125953024800870787, 14296281360479904612917396634068312258046270430691694393431847675822830203028825364697903282785),
      (21257564954339390774756727406749665945000766720228247518204574519526353157835566067933744849434, 11907774386121290854645264343939099233971724832594104676710192041707498430251044960386805274915),
      (290699066347222349655003682905018504875636911247546726479636462641248595183020068330334647554, 0),
      (13601842210328794320567181658096316807603031529713047566193452335060783837514688155380101850736, 15729892200021412942237974101564795435798597145659932206005212617550336401117781940843493754015),
      (4467628587342799789699557562496457245510082285086845171838292696641672008892573734220898284973, 21895059614724019152089307694572416675549961847940840987898417415911818757326423341829283214307),
      (4084567897742760144861606235531405951612756755970893063258668237376414954144260851714873416968, 15565844100948633856576931918431251686941611732459233888983047667821961532919774703431982152158),
      (12655009128638367368541977842375970416312340735344050232279000367189216620014267122486110286641, 504285582148834471772225415202440461206783783951273302134728812543519290110439008346967150328),
      (17891890609507413596173229568413051991024737899187206961309446719523747495287474206911068343431, 0),
      (9795471767543450010244281062542537241558843658498698487595145224466771725819053136592169616474, 14127489079034406093834476821735159025836347681852230101400485581473888292860544024944615084290),
      (19760321228537058422367299658965451742318433954391596050939472816068932937946006088153173417196, 19595856933881612586887167131128058343704396611009974320718464944643280362265590191818350285748),
      (15643280869172848193700756368767307092703489893684949587607689162855955798835073195639428363198, 0),
      (15476561448923556967319506915800888386575476402925281468129210806587893230977893070757261166288, 4628007580311753953472780773810625642215467019972229348004632786525890877386952522680865751771),
      (9221894684156849015136364870599768824799392345728457763400795174487124706865501946327586733823, 0),
      (644836551878223746069189365983923263132571578683260517446500255390821853053016841359651351998, 2118728653079526585958851738801559283163620168720997541039454677458326807895268962189980547122),
      (15424456662729367725263590677100207352869309881646002104117475743946244292000597346145372198429, 19235690461546725365995323356432239784907157398546038001586232195498209383331167329095235574286),
      (20225514809293217702612436595210148046177683795442544039668825814583742486597743468011202730133, 15957721242946953076432964709155921123343640475643533757695515024331434288439819278712361999518),
      (10024767625313922359471210577384458045986129648372243486636303042467857296968280259924011990857, 0),
      (688893750130259166117517891274708817483004740146803288536396826497739763039208310648608020281, 0),
      (3908609660801902041324089839471539110777901074789549341173285959719538472645178465544047439907, 20997270326318018808741742716276835803719723790953714016424175218738490847757565803086901104913),
      (11681401498770458558082556200734945719518981987749896925286590982056708519077592485983661306173, 0),
      (650579914721368543101852729556634917062251553623882447221292156220724580384115936048385476768, 535152081354111854641448321829619548028852670927654025043272804111458464367454705560727284282),
      (8031535562751330303157436259372947695170225495870198328767795174682259718154256154877133461233, 5393531363107900621578435905914238411114039170275373914306899500219075275418122803974675197136),
      (2728306732498130673121119554837825093536932954491141174443818753746398480783390592119523715769, 11584808793218724789886733186422052565025553282405497684488917056945971972445856532627389662062),
      (5460368352867761104070095427706369476288122352733182896005132805818999177130713405872341078775, 7072773371792670171685259498728345117048811921063220117236844476629447848329487495679929023649),
      (18024501721142569022092657225784877864186476778461321627951844199753249965607299485145908881190, 0),
      (17408777877989476540924353695743297143879089883029913621090081395735502658065880798774468578693, 0),
      (251471409655904590814265567951415023574823484619963430192467715725159372563015344750302933188, 0),
      (15623964977694565317449604235908853838429966315821972798524280162473547088943912980947722001216, 0),
      (14848361431442867263235431530097736100852310747207953509050798214711049770995059289210056531523, 0),
      (2489531054463973439261950919851993934883421817478560076973910532913628053303468466077004752517, 0),
      (4240181115446687135700924322872114636958751643709167449583707302463061974299251001055317163236, 0),
      (16115714257575107982512048552775985678922423079180849178191147646357497497721916489568019372071, 8176806109711950734319259555192438768809598987394471528210924105694531529995283899401609111925),
      (7938731405242141047054258874223687120481314480829041600248066267994258672408288927715539607935, 2779752091072198803072922499842350232983499976419815358970950599038028988060962164255651375262),
      (12163982842473751637597244212660563814494092845899602187612222694181565057519486267852330095166, 15475505530843499103423878169002774220265083091729084439655618658011263035057508572132056683837),
      (19207098285150972471686074390526116325373090357872223381125163817156757553817410637517871431918, 0),
      (4675849094138859079179909793899224471346984488151613844859234503628648766643249809918580521053, 17441593344304316516323235404660318510687525257011478197120468649759116552851540488869678732292),
      (19383736073144077243955196787886249410854970270403142060059985853224804433529318258902047022354, 0),
      (7930628516586713192997285632174372142894028369036858905545529744017438083692565008447689398839, 0),
      (830727746380374783470804984743095316014293140133820719185111420116442321954701961355567581658, 5521538158263388636637610400917782845551218788363839866338658953351351034943406892018745846956),
      (17595799116919938438742352201473494383217171913570490869585247203873988572883802315549437095070, 11223385139183056040850521103737110000457512511625725388853691926597509128543440783097728801552),
      (3092688884053144537915521021036931771432218878354334617553216474349914253052238294030076378652, 0),
      (17081923334544020055926466777994558411687228419173219286878258120554401114342847156231255208894, 0),
      (532786379612538358387587053524113088588979792621463500128116958711115736849033437541802447905, 0),
      (14239589668798203621036570076289499110014060790834578343026722369132889603055567139302984940737, 0),
      (5855542204262719928109390289066600628140359115885014817694659646654393039485775637930704388238, 222948632116608542730367000327473427595580324224536974974324614502545215429033249091207263327),
      (13372650602167111978893780090232900715928065008821917447321448061072820284487516162969467492122, 0),
      (14902121096144765363962687860233887331083756561882385351453863554086118844889720670869576951234, 0),
      (474006191061085535070290430058230030793866514607027918762453783294361464378790887529157055162, 0),
      (16712601663136875633344051823884030101069494754220209056093504763577751678616811640418529959518, 8807031835946411241069148502497527602231595380379415062523364610756406110638504141793006971306),
      (20749882747136888707661745064772914563949757109868467174849679670640434366335417137210002163176, 0),
      (22006132063607772347297628172187655168329864513373285867912251464936347447707523274374325775038, 0),
      (7969636964675047548510938112940374374103597003256524993670020827964411872705167671367704003232, 0),
      (8218999355545174805240221142306098614031745633408625335805350926001177789125307779132936700739, 0),
      (16922614716363153359717196245042364456561502728692697329682912170398513585865169873126453386792, 8356003025826301165277724416132112117227457601645593419868747335901075877898793221303909430271),
      (1156367892102084266254958001918611576242256949630002693988648648502299884244861954003748257080, 19671689832525260193342599638841025256902362235045863373591642309519304572579525909527162357327),
      (15990381631489247880880833181164128297414721853276532403473269875595252448013862033351238701392, 0),
      (21959533588160902680469321117817775126111198676763721170594620124961046649220569986212108173024, 21125396629591146438829875012958344379883919706246694445855179022472615787606003528840984923810),
      (2204164766363361471480245349045364684868413488090711362693590818191008974539598045428089278578, 0),
      (9740675433372399135520812473059703006738181527202902081624252413691204039453864463663918412369, 21361624618743318699990701207142157824053854009677523904908308189416684201642036622011545399701),
      (1886214260799884255137949935037096898104034486801984362847968711344461131878049576971667814907, 0),
      (5857682230575773095774487302251549871622257615175946561046901852988393367803264003079559551799, 0),
      (15101854316479868366853219399258894512004435791693999210142237309656577894612100248712550214633, 8378062055253326189854153119960243930815311046736675187127499682993591948442044248606827695759),
      (9184916921325043691654931116565497524575840847388792514713588510256178831636031107880268131251, 0),
      (4903556799442656086797853939206669950774804231835505302711952494619124256551667707798713239958, 0),
      (2744924365590438695450972575950449418332037089122657360168837649958461379266642109345285951942, 10070756828687304861191609195166429013897584662854988898741031807303575587670879768828739934559),
      (16113715607621675792387183260303376455655954919016044152983247596592220285146721844574209171371, 18465346906515822563120701387091024664327899340806473949470092217371965814719644926127215577407),
      (20145451205305885629580818385791744607953965370136997111737431751399211353206944171312427352952, 13788185573812029955286010594534580096615846182897008512935734397882466701189520077361518353139),
      (9686944970488217458351434719444952563661294034042285700499397239543368899667915650544165580106, 0),
      (14143420070612741606906146495168358074414029620451077259466016089246529485521365501541407263039, 2082682784514893816406363613097495392457848948795723212280552843972722441445579435271871314810),
      (7108032471212042044249025904843858765198308489836531931617017028213434883045525880911858945168, 0),
      (9520264199598575698609137191480375460515781595448861156972700717496238418089515726885213735362, 5427603362589951963818977097452036326931638508407293662136923006170813315199833470321630936520),
      (11648950053976769278847964662210656262415791746982295045633924021949719423717725221369378317831, 16167375051143445551631726277584317029160702122486527101975670965429395803437390504005868128479),
      (21222242192206056125190180518674112600161571611402155763798746147042162688845024532790661270428, 0),
      (20301928828286006734120770425081441292502417964597402978440360125396382283556829723740332697607, 16906000105468726436689329681207115052063663753226063504567582187946579741327658954751162950958),
      (1029747295327402592218446106083750989898081396502316108557306130457394973259483352863459034238, 19766643777997255479842582807454182117100998206392559771242718811260396498524768430610988343483),
      (17543706143689463844320700742055910706197094599237861923182176833505234914088576480945594962508, 0),
      (20325863039589900121966450766612106743748792366592217846400882618245271984240330197622046623495, 0),
      (13345418686507953927416244464165490850232176289671044714913458980226288265605531495355329696481, 6266710659279488794227909652519011904334133528943296862545114477947317375917301910373878773312),
      (10926844624677454076228384441829887236314092428586643124225580039199965560742206654586617733938, 0),
      (4419632706823967121934215929402786991082951948015403169629328088230039490372151377465954498645, 19056569207062585329717241657740531456131132980936505786518117061290337198680943515100689879731),
      (7740728031057240258312261306726143476143560866063055684943244737671977330223103085710870649111, 0),
      (2822913009022937607417856222460250169241350985491872986623487530133261612916205915509224550686, 13449410377875520659870379117860629344614252869075997759025441467188557507201420371570777232784),
      (8971616119365675138457252292200015675016209299889283587312743535115025254470878004405558451219, 11554302727910117089382440638373402059001858369880750554876938489818722782045982370229278816898),
      (9951573787450621905350511599552872466155834706212766211567300268419122844882269832379793387805, 0),
      (82565067531182962428461372712849042483423196182398759068562287400941330531326455131336555503, 7635105741755517415878706873115696781610056694671055692007489861315711249458031452686684493318),
      (19562644909985023980117836431524550707625617929120217829068882498426021756505387202230726587404, 2529122079113126717871247580998207870157377351236616710166833900849904033174221397108468296277),
      (17203581394511336531978380787371566922610929712938767803225457831146016424412392534406358347661, 10500787964460951316064338155592172602435191592809534057393286379658786939525794654135047555962),
      (15894468272666583675102157638891529566158221121948232092571009440760784967820450449610571761017, 18757480163224215846477322667477152363876709521892583789490433631803175868219458573901420319920),
      (16723696038917779219984008069664317623748459449772354479832254379586220109575494922600174797463, 0),
      (19507521609457868932689615991345232949022386478606913360713371965574206194925624694187282614659, 0),
      (14883236963250214418299772515000726520639847647685397949554020320966294423517570053140885141654, 6587106713520510960474050274736937636241466012459255637496618419242924054496243559700958311491),
      (12727507970291426441525255144353301439486360841329631449551248455994338198807768618404874777850, 8430684183295805924060693038700052222738261670621763649915923575313839137459586200451428594808),
      (4944272554786465314806449909085581926841270384212995165182393610309228433630432982158896325876, 5976395616972079476149405491449949265439268074759767265214068276537042256737234941927394905374),
      (4932586337630983102692193294305277723352210619435367055835451028192888303550101428200845787945, 0),
      (21303689115984475883258909230653832149494085596140298105247877612136415679934234868850814289248, 17826881608615085320325694686625596317384474225664695631631337141292343861484558994921825467650),
      (6397049132319567420423085964792994616485129243865943039703643198177207695237112177918061922011, 0),
      (9861204097610284571957293360396996122199413089331238544141878414836503956111042655277496109869, 11951640958641926658739493157400336472289389629857192280789454420071112786504723856229464681700),
      (8283261203047295917439753723043559885348358993992616929103229949773195566893093559867809980269, 0),
      (17533150051663209224755178936548833921070394769272867042037406750073351268931697230381586511096, 0),
      (8937582371815078241908577456743322529723965405832280039328275456656095463482534869910625741978, 14273514230371534921056489375241985411934676425135308918132377457726572550971475307385160500668),
      (214445771064623656195049315040260463981869263744003686007834604094513917803191214077190523682, 16685914235063494314353955269319339123101325745597718575675387554148061129250797921876520992906),
      (15570375412873759356652703672538352334768084540901688853615436386729612342715791417192366384430, 15575937504175608452544293382503408173569214761072706331889105678186478976946647467254726317523),
      (17166828800257234699150334006616371209634685997433701755012805612647488487640720196055586602818, 0),
      (6032024530835982286066035771973981675818224210720339859929771176649551352997035565298191234470, 0),
      (575217926496017383191433760534747272077823183705586148185611448832711271728057693951326489022, 17812500281198762826787615427932783588160405135029627824477185477092382332096285571262772775270),
      (20300393746308502924467219278483368850987961960288065711376868026414207740909295788505521997637, 6327659641989429494954669634684083269957905960170004841473866595146211386954738654444405252350),
      (17661256681155481785413064933911892453811752914374930403134895181950820473574810911195040289986, 0),
      (1954755377212210699902003174665643644641992574267965555894658263508704124370145239550831394594, 0),
      (4258016549973371081882639563290330550889643014882660396048726017636277579447245114592625840776, 0),
      (1452120660969066299516667763532653565274372691872225080630851594889249505378679361695812569820, 0),
      (8068511657872397640920448104829777708229477408783410050275502710981668470937003734159330057597, 0),
      (3045383525399672239478544297933200994456721303173904737600537217628479216715446835195895614887, 0),
      (5358001364855590305704289784365169679870521701958840741712016305515513370435714336323972359606, 0),
      (5032040185213231187710063385822650363549894062116528763731584731132212819454621137484309089138, 0),
      (2043709457741655233911276187587254376768528763937173860041302007097367961563685832623010941696, 8879255157944959820148089201176845338733501895711579201772553272809050626890861489641671951492),
      (3725213461837889822459951785519383700864877571662481697614668317888962831008304146824126812731, 20696871905591794013526240700207484760919941948159600406558793121013725086848870402768672071049),
      (21610695703375515266190094260444072483015165173293468392535776090340143145334463628776027887312, 0),
      (21328439946479221805614716178222687156887827950222625786945835890725506941124370859720128299130, 0),
      (17682862982349541852772808671592933647213360051826794347481049803890841976110171704251975302009, 0),
      (4677765597046582321527676200518053599805996241727694214796088239333219589987219461817693778764, 14140273420104978755097490328674681355656558653209715639263737851966985798735629963079925551368),
      (4610520716046840729465456619806954706368587531755926497344886340875051981644459835598464408225, 9885688261390675891961774664310662560068592177284311636367758070552497854188273030792326571420),
      (5992027924201198260571005384671720057602148511705319481719505654521727672264580505467626041145, 12888149898849911998698120143680720968435866444988330133729137210857055170246217786931394626426),
      (14762959250921206059169000814186962232333948992052861112666462425166573620737435391478020162198, 20445144010157660817341128099425122842736249772582360396823662064264220172336668976338183692153),
      (7118881628691921870403458817738508221085347673402784433806118703279593829483659312490077824178, 6681995172680272223399581964103359886944471030593628271106140215517472561642878141237169141302),
      (4429093936142930050007335027859726604291247446935644809026308326232405851899198085323899183881, 0),
      (18142578155938975520249910624721074309653567304901422490841960937525101469342709910717299493377, 12934671693373668344037421740823254984761322369353201911184486491541646567153902950685928527875),
      (5014864059586611275504377888671420991253753012018086699131639228763554986452917398723183050335, 1074712022952121403246639648597052330188498132635788793585238887136256646073645699515260369868),
      (14025293624308239810631865122118466096132482264808625890622295201031491487625701354638278895539, 18870457464398868822358530307161340774501148296735789238734230048459748267607107152691305573228),
      (16308303207430960003951341508691394552006457653784895170645335943127956756462991701487612338205, 14481848151832690972057789371890414308961201069784022407822377795605050944518818884276721912202),
      (108669196156106227278735307258024270414828313233270020088453929525588700246409473740004677886, 0),
      (15405810673736219092258111960957541944612125179462420201217577876295307681933502102226734170411, 16091601614069216376902681034631556781576704748926023720182943121875739575187204876300389537340),
      (21470361015685348224964536219228354122775961504255190449096019479457014803034041769171450930106, 0),
      (3865609323969223682080601670226942625614012277867480479592342749075005587343333317130475289362, 18610767937162648949199607836902888990423574971615897291102974390339170809637161726836821100078),
      (3479839514009645000100774059432365344910099957753074389855500063434744677192190137202147233097, 0),
      (3157749245058140727177671519069509582118066106295334450003707342302521547095919909548107275935, 0),
      (1830699424326437120791496534304219681797035834962448727079707054376494037010311622030721386079, 20860669462310969554097896408559929012685278645684358497143198599172415063484955469265524329576),
      (6416412563984785901405558129800136854365944941404048459415178551482643881929759059155426476650, 0),
      (1302525394239760750109328032608962455191712232010932490353611774523906715059668998909028321697, 3147556800867280824751971214208292208401749231499544397375883911713453724593382209529017710181),
      (18718497179160855656638872780848091312716884111982449823093029750335076239002056160376752794481, 0),
      (21038070126107049453420085196319891741775383039786444612427828623758209051983467630810675732800, 0),
      (973052358499971350752686031726487186719815964436610985881515896473712854376379656906263834898, 15232587079216366647913968366195991675955094433398995657345034057083594014048563223076990669514),
      (21743995210633271718410082643463799908913876009677449834316425721959880022479244558718684311180, 15933629605513371413513468019540431257162614010092145195417778838019881618910355827553538536369),
      (11129227555299948025564130295173387266496628504418268257289216463741457273276424599725810898129, 2570061488753483090879805279586272333977959562238573897087868646060360172384868703184503413131),
      (19518677377439275815140802615741998686958926250759913548438035278891624329794577897266422295910, 0),
      (12760543795769618049637752737522061947613678446478012970812766318154505097382080760155856231173, 0),
      (3461367343689094901542293322832376517835462068618872440300955480811535038043110129559144881470, 0),
      (6074561888156626648976252899734129190838171876840212789492478723929072738748720941456220583923, 0),
      (9538704017306395775304041717670105146750038139404395329410596128513744525631127210053344992346, 0),
      (20109027049752249638200921636650558901777987981619406771652420289445067088489434908150295868435, 0),
      (12542563472779356123554527919757063636052133956943586170881565456615274366970864309424815053970, 12959904223957500569714171979563239489875654906086446569283252591540477465019540286496304312509),
      (13644024208604222647625452124221856863425745929301678453921530923535204938253461612890089668771, 0),
      (15664458243228278531924823000599918826441279645345360610429415363985600563148597323122206943885, 11856422744750156287869540979170673037596834321328087419590590763848267702569606703435145330821),
      (12259220629712374852360248897303985284938796132791580577470371225051559324666909511145398281767, 0),
      (10298819190877278394270330940049501614071172433627563422148458617866358459694415341809165652021, 673960033130661077127813135585109541810905819727246186577157003233896011255595738223277833890),
      (7713747543299314502248176829924015436704026323836582811605751541518094028439475202813120906675, 13066464242192122554152792331866845244426585738079990003282525771357716500625929706034284908915),
      (15792030041325433722385168157417560727169474420141518911304804709484857313356510337232962506601, 0),
      (17048683780123240768232947802645897266186248533953617323761247324588628007936343194807389824488, 0),
      (18693808586556977665945673071711999436351240055067667185929061662202152037456561808057699643343, 758765831707000824414770872847765389095271471689305335563337058740386464619840707169591567189),
      (12652025116298811747788591589859624573980849686706900633496473708787783442645892784508904640234, 11169533424671986126518359132686940325984835344822106084731490932575667512774466722643457422330),
      (3995104519275055343258775294913178045059814617154492563637238182795139459335026382157105958365, 7529913788121902555326383236596987237138528790648480578682914862072389836571657361368923657218),
      (13228142185323880319735232929858916083923251906483177393856010501504157690760159960835125458148, 12153017474208836893101530607499784717989577255622194422519076663544513167890198296133826302106),
      (12816526344664928842305816882393658833093746436547108868906587484761180506470930582789309018929, 0),
      (9596757200114372394474212447269760012575809408917824886765771078627689731819338951303627355515, 14833099780360902683948579680443114837617524197373569546566013303947166775481301070058093151026),
      (20942267271415637579151640176943607524241739604101944394341138219431418484362549610966731427765, 0),
      (18754224008090066679933672987525518258373003467785721990754815735718639663425810268546331983474, 0),
      (14688829309706527537831247137224360874292064178677086715899788395263531540417113962551437114929, 17678567074559407667890462066744200120829753437827811102543410252753379980526873638210698932286),
      (1486665219295187816219952529291662780267242045710546539000769353311392720542726759511349297940, 0),
      (5281230145479297923756093001826917781995932881761898537859186772625374327296798147058694249583, 19931130968284221910558350557839665965322486994458192411281217814556344624179751470539862617197),
      (19494444750358440009837786074352547885102617461987699715631224266863408921231226412049517612571, 8511891727599057523413546587038231149865619800713774347467343808026377027972067594607332563363),
      (20284897059682173363406210416021737991286549370256155760880664457130506013253185276370790814052, 8183692262928996401364955720171912118448794519523756487193736356227107903043110004677141317715),
      (2718480502745556701390422679114559594515051283318099720249539213113827200789658315192819653257, 0),
      (12492669943854709626948777433127337666665417101067283650178228000864183226086560656440623862769, 8249469673357465223640333607133641512206841448676286784784941026925348147933227525305626971668),
      (8231163157884817671727816440120412799173734748596037215502158081271244505198304296133364320703, 0),
      (7900481068312867139195608701434233075386156499689189367329042915388916945314334296251346620416, 2816465478876291859223157598502172715506743131520548604612573806270317438246823978023098407120),
      (8372359959059877626478174663741994293749157952421613878479785778381618010961568231470836126443, 10294086878414218491227227809770188575855892227488280478435697819698984976790882499979031502498),
      (10560590378332382272143087113999684458034061861799720240389377220530668160524066631048456212971, 0),
      (2671023759292309365978665902646867827460092781557829617935082245232753774054531403132766867949, 4127741272711635393229796463166658745639116516218346675130782803850682500748357856113517701375),
      (3950401206760738549179194859563686180640877560291097740735437439268970159393665651025468648438, 0),
      (5271531581398932773779859582008497393761632149788117799319082782768455921273526723614745274285, 0),
      (15922632435640996960540452511311131068020720270603374048786552277386326074642221851670759773493, 0),
      (6772002474175557769781305553229149613010651218751590556730703425725847426217977910746648182944, 14288539762881392327475304719486649667634408801492310224750787360430435442854292564002672382469),
      (10357479783628354010059156125929717421998535993742143412228107004086395993157983486528331994881, 21663864465780749540811878582298892094482321773233593145407273927759235839030517670621619828673),
      (15880385663455647413960469948434276224010170279988058796906124020584613865163601313066908910222, 0),
      (17962090585612361128730648021855290659071680499457503212081291939974794163425749630190792227268, 0),
      (6630279993435010360915620148369592299374194389559952697503152389197524085713673840508785134810, 0),
      (14244454688195358292990602728263061034226052719564054541012340588186622699261008928482588834704, 5578628313202189519508064185446014767200820653560178697259104669827699231906960538262591730107),
      (5482960228580793553057304904367429217851092528161341252966354763322899879652701033808891219422, 12640755714670181529645026203956072262063585936644758511969348925414591125689086107583374576381),
      (2279456009605851110815694175184942837577286772454758813244300837813966207451142980381821553476, 0),
      (1849580751405309436109884073725121649785913826680639643077173582731831616631018925565967528813, 0),
      (1874033162341556852673966350846601747545180607587194149962831871157273224532448958555118595911, 0),
      (20025242065642603162141407906432829850723804429486126594631067952084060601524579557918576721830, 3109353657066286768607761292752681337928488450042410622034337753912683661447048185630461559764),
      (11349798918260142666638638143971883926724914061266784319068890438916827187700690304681674109468, 0),
      (17263456883059977478816417132727824231127139333872641191386772335720332664293236005633596586645, 0),
      (4121756067389630089669037938471376820140346007997247496432089557253785029330616479647777508214, 15763026188231322161157835294179321785239913600405729311227201488165440659515179455182041252127),
      (9091897090052510555221760104092735800997444878346196500647183802096914874797892629757052821034, 0),
      (20181427289751424002076711749860982904712507228098952188143434297492289390202578052558189814985, 6256902112438985204347532429704358851784207995879047501815861547868263153872290648606335492534),
      (9696622660625230141064572417949101587113500274892209820282737268871320673408797226059091412097, 0),
      (5397179538924390612333297171528999330067623245455145108709755125970036669921454505664706345190, 8472385267578792602588373253922657482576770991967030774407235999191727296458509081188567982943),
      (21763275404140104356887373235748046944290451151909269226218507519362646836991805456821992251957, 15434806345749590917475512237369524420974546522895588075098664835928739083841072961594746193643),
      (15714827067732972943817045982556529619868479734305259587470224318557233389770991984087867917393, 0),
      (12138834363508260549696869256587074729883328701660213713731385887037886045529284662556282578628, 8869182584679588784046051020052136086084686820505615472154005572324169343866141166419303439065),
      (13202475756824977356475914325295250225436408382240294913877703503954356577166342919393009841424, 5066813882752106411700382312819162686371071903065388861100345007411283319289749048917808655636),
      (3003379550256386366878657753411539563314723853435900090915297893393576014007775394860927304836, 0),
      (126981833664111132197011998862620454440055237416611583495281552286927440316833797186950699077, 0),
      (21265721246089044032995422396735277641799674874730820473448697786574630152511139550835274881981, 8044062019846313535686706755254868625969096374475767615534540938531990577513054412833044784041),
      (14815928299463122501363930109455449052936463259646294595507115582243465600177751633074663174214, 0),
      (10959419869597942400450391356597807211810637087560362485275257251545937627441641399576467786725, 0),
      (2365600583393893891362151183822326202095894348012989668531911534484914981594246757779804681737, 0),
      (2282614846375259515343407231790687499227835017902607355359800380579436495405870690317885369223, 5516463432433711703287852720918923552038609530543115276403143232773714657469190457689222244676),
      (9332088877912835382321799726598328079507316552765651438629038495995153912821560789148347783671, 10804827283830998519284198591999435413225898281348338827549867247951867331645965441733940780582),
      (20056210052937661958344944012494038400446601575988911472716253009286324858846828960073847188868, 0),
      (9819502312651791450503423438041672242594328716725767707725212161690644706740820197983778196093, 2183017515980873456817300785334181795326664084593438972257515464883796352483089164169769786448),
      (14906501849555552790021059301115235436815253918753110043328670784573457596114872976219584893518, 0),
      (14198537824872904606277266714276164817220154097583040449502816569008102837763921360164433770501, 0),
      (16167158996538066272346692920402529933598757673754544804931593177075934421163380703354938862655, 0),
      (12107851550812105869384045904835110519160817896319396603116747250571768042174209728697844679098, 0),
      (2619438095709623803814482769082228905794906746739454229240588740673429298792440735318353413381, 0),
      (19908338049212595624281973049783974041673201852914973849745986862752130416870160855961890761568, 0),
      (15792350194290613712206491192769488009108838681379560701330784702414857031911813976906027817814, 14125182228559720818765646376989259448185896286189816936844239738712632936802418012490336255181),
      (8846475513529766088232516754182184213271390659067865741250913694776927154939966078297508326923, 0),
      (8966848904898781635769269922695868806065500656538267864255423137820149108471622240953439279266, 3810235990713467886127305225602384822827439493856829773592120316792977883078064963116266899603),
      (19022899595144869359610102252989382641937663410599499216731726115014884875786488057618173158015, 0),
      (9249535753288787991470457750764119084320729287400102511768253715093317591763340709407603745697, 0),
      (6501176884388770990335189592229479457996149818895533633412967327622348550501527997130519333063, 9265139337343308610542483459078417722005011135499782560036278849283896165677657613563254672381),
      (10004932521943026652230617198331907110802834761055130166773720552947897567788160453324093233448, 5223006405685134411656743914971243924598768896447507692654087533992834391251257471519730005561),
      (5774628451899447199835081349971622832721762515049686340335125492716937746581070440076054161064, 0),
      (13707623925596216041004775100444300994753684652167110720337964834683045706851451446438633382058, 4536721803980037603066390269226846968800841159545728399729414362804293948209890271574927595792),
      (10329199517506622247362071599092906447178545229473655023351678309491535645743371844028462591714, 345795350925569246336151890476380435496501704969418576885908921561025427874710481496566629078),
      (9753807165000410181929036239577313886572603045543359229540490991148520979811583612745522582112, 0),
      (20174966179302356141255879873996850201220508692426742485892487849363509375831753947670346315414, 0),
      (21420852224914087721913801197997514899696092684381484618880756449136019418764446233912031974206, 0),
      (121322356368720703763034448803288813689514319243018372578352648557776913807124850757097528335, 5639725740523090098652119504868225033816980095498706148135119905889994270347057692432603425536),
      (13271732067903382150294696517191589178473320640121163462592866522766520950472031987221310839927, 0),
      (5273903355984187531479162201872533423186330210734179477906979640968143977469161892908581417584, 14587535154866425619791823116485295596457036223956302426472988122968239690388117966092119607672),
      (13328067985566475433711242457348916381262768104551780507452684845979363529480359538245719788481, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4511144333374323482131642773359803332034301756366708678372687015611926125882806276148567138685751069211609 : (4511144333374323482131642773359803332034301756366708678372687015611926125882806276148567138685751069211609 : ℕ).Prime :=
  prime_of_curve_certificate_with_inverses (q := 22012848711081255303836591404787895454907958609738287542478181205597483886691071658867938844781)
    (by decide +kernel) prime22012848711081255303836591404787895454907958609738287542478181205597483886691071658867938844781 (by decide +kernel)
    2474486635516808183316673353881236948027041533820921653519996014589484122541247200561410173865041346766305 0
    334117904399930175652188865902943388707963137255804520951534440285030708854514785618266685063952493255243 293188465407700447038634919895855990916456936915755021513756810837205273672278283069971290364516339105449
    [
      (2369062561761197314190922247864020995083622525151797337894168077220856409390914428873972246795108169951468, 0),
      (2269391347672388535496351797948740803305484953288375284477839181435859317105546958975680772969995979213129, 0),
      (1844346130896307940314179849299469622454410814584879750797513225786598532643869218054161132240066917584321, 3183888652897980455239056508724344450566693093615043562034948813896041320924797339253830414159061286658625),
      (736137416837755462726969733711511571111636336585630864669885892935389636740819372648501813464250098437944, 4050838594041765580188191196837224178921058090772291293609169724686549948738787830132489600904738429340680),
      (4362347754454330100410240615590973714016520353029531623757247928885076614664559171277990921137884347708700, 0),
      (1694419475644208035174510530076447077893203902115869951711553694317592878059265398329878369194031207346569, 646164054597751674609441579212809982351959242857081931432867304497568871486886170628071921201443855849825),
      (1629119642925757092941635148213245015206027568057704965034718473242837855418951677446903034011730321819898, 3588496945403896175055140519222691623484371494883188026705957205187617360391248610214177277563824999422167),
      (2692083350518098528889529632705997644336505455809084653640181583699233787543299418551975143660099935505891, 0),
      (849138704506588406612768107769199800675742903813575854635112716497785992569403001742502434393708158988897, 0),
      (1412136299560084135619109529442028664061911839173803516482069704452490595475093963830283441998501460651368, 0),
      (4076524839982196156746880758748392861334037437669616168826116740802651483716081716870617317278473594290749, 0),
      (202752816083467406428065601026633098993830785740948638450052188309173412482473913214175627880716528448337, 0),
      (3974968808247639629789013411437003882232937352530110976762951849957011199462283199370722263240982414023272, 0),
      (2012231799146434691114113408194322755569595711648962290734459905411679100943564071030819021381569150020774, 3384047581418727792831190307527434229738661654084541258507281860994282365009719912828519660258081691735912),
      (2202291463979855614323409369463531007138306642980821283344046470626868644055152574832157745000009224146329, 2988876011999628678478349705894054110031683290109667357324277401066316514166822126498017119666437472361350),
      (2720519499626165603554972497326248088595385458418142743752623024676349645786145733472242099892177475003137, 0),
      (899121129932376935359271840999226334935118923536739735496564755416493058961270143707210530367157377245937, 0),
      (1428826058619310585247897367645025159090820220778148621764674820546978658091817784812994291157051517010748, 0),
      (1870567161213868268296826081580289177782408890579924821295882865818816139523788720493705501243149397833559, 3415261551533698358450608071003428384827316361376936976788213951917922042897616341720408044926503487907460),
      (2031930244430896448674764919372702019086980881562796826967407386335640645634301620895043288076864217780712, 1751795844138484578398876343079354019429962673627229962908850349435232960166130290720045583544121378094438),
      (1187525210106266156194284903717582603210138780130054385160509430361441195482475828799444660686511430426338, 0),
      (1643806545066865237604122414125960832512069092245646407159572642395879791007825320448499189346934018563685, 1950118646031145079817637474873021091354312767113086837748765681260546554891893340160211115142476934566238),
      (4049732379191276228035210666849254798876939730346081505849355996521304000550783781904656954143194066226187, 0),
      (379982746962022926993235408990206181959985372265904265812002553313987692682749873809766950661838993947497, 0),
      (1121462725480359196137836758280756174475582084109354868233382860247306229444847014162082348614717967223822, 0),
      (3408580150840500769483860212409106076419276237795102311975633323099677903641180766828775512389996051831812, 0),
      (3400435046770725456775267421638746690884508065072950839757177493359957835905896991201829559060545218114390, 2192007357361233710387716500404485094284836318869801551228824754940654522180636265100705927146755474749587),
      (4085693993733018222086739195764698634775684131842752335893890679765908725704355136595745948067868932650798, 0),
      (1456003781110813120501390339623262704819539125607454313323192778816110459925203783908432530955612607213837, 8165909857323008174946533029391215328793717403343581336812971980201448575653475637698525346189659287829),
      (2058047142012895949681249781421306381767996966993418322695128207406396901849467065437528923555205652395434, 902748934966245724296404959698974772055632439210659957726887216768963843623220773826426043788108083264955),
      (1086134651538508855175965925629439042143158562993292351600558131175413041589778109442872025127088263285136, 0),
      (2174732664525172520279361033068589707284176868220254642339954608875794834153635143925648150732003148615220, 1199750039909157282934728710459657558737295279967979979693730814641059061090404641980618740521487716619222),
      (237428593925293949383488596373855385593797315135817699265588889279414246662576405100111460752100328471797, 0),
      (122386199027289323397359264919241975429624097428954211827013396810317678435219261497453714768635816773400, 0),
      (2170691585396804821213218826128866675274752073343091420185676205022198204411621077610564752648917777943020, 0),
      (1176932036137720897679445564964905446281996593720778429079195856444251871616172989093193649638657719544604, 0),
      (413464442010082785723050101660711722881337063797509490831526465709236714428423720913568959117367935725172, 0),
      (4205064749571971459781704087420377659053231417136584369534116145336032412087020414707960371661140881578568, 0),
      (2241389042189619256525572902275982461735581147118202158104966215610443809226997572353032527563134383387453, 0),
      (248965440810580907281411205965200361932630579699939128852925061749901126273578180280751972733403990785121, 0),
      (1366231114508166957605488036512887014236084397876862251968982618188933030568351033523084687758056909027190, 2781172062980322741149699133838904942956888781234728271615927794493962051065957915172726993287518399603197),
      (2627158408462616212895810109884071246906226894401150681276233560523211874248140549149303419448248698040092, 3584569268151126613755464923517854069469987453402309981518830416542128247756053538896332990164209278570236),
      (1853774563976123510772879855381264566023040942462461955801337672933658458724038096642870596872192741773535, 0),
      (3274600131254807124083518503084882148298250259170274441041235780317670871672007647580036259092265205289005, 2444444495847427726478811712585773732182307612147930034548193523268288909965106989351140597897969693473645),
      (502111749758384874173873065530117851822872714923315078098997993917640430478139211347316334518383342479746, 3315007676716502972560892826680407386595400091972067461329857035690720226379940447469833078304402265499288),
      (3923737891733355704666665511530562855615788521385861807510021021604513423276070650657940258891058641707, 428539978969728714410007521744634534601839423854848832710565440790201625404209638797399869862209448138117),
      (2589577863038996072560400193391410631318084276168884898640934151478603176904561775043952832346562909319689, 0),
      (3600637808620494919358054154848655082810610859164736962359200031716041977724019896232863360636297298036911, 3748303068553578071848820721218366645555025821122834037214190073006571879844794594752967992594474527427414),
      (3361136586288593270263259313810686791360760591914537371674726920531953963860787030635818055579481537300202, 455484388860886576193741600166452035437448373929492898952800003562804293717780849031375395705394409686783),
      (2056044980416834145604699979058796272530169691835962822448614366204908330498739035874509002784104508954616, 1254721268198389397193238533115452059876543777444811350088571438492238573207049758478038579269298018784607),
      (1674373862174114742192277944789094547264321358777494063149518457345104913999163512476500830080496011476669, 0),
      (875117983521635676430856785063879059367353818285601707504751254851907489241736319831568455165790945316731, 0),
      (3935294457525681282037447798809862128065069199566391510883432426070420704493780740147514437233207459536770, 2957708179606072407835759771125627558126959899940818801498525235405351763804519969192859467019930393266480),
      (1915469013758483288832887276106655853521715697264210472808490575141708788347004010798652790022310336252651, 939736699010160626145805384640380579521048194100833416074932278068478549234090522244228444017006745750156),
      (457959992378880393687562537246496983691698509622658153614221190732692611104155465348173399998878747797027, 0),
      (2128730807983595388206430205756081073064507774188872094951200185143397122779888587047908087134847844093853, 457610745838080067083302950841303663144107455410004318887724973509553458427831537688230720845823400737252),
      (1701252966562808953598972742077474490983087276862235390294939140048100802640198495143139334514416456502360, 0),
      (710532387217526386405952282272854186326358359260682717246864003513683865798220918714242584508576366996385, 1179102548361610338430885578469906286612139551042423444472300346975993379040610094752797910817202124861077),
      (4062398501953564723766561140245982165859524777512055478631448476751028410015591195009287949919347349446913, 565357598492206625922538459323990159789524392759030303136794508434382676769259294851034215796711769168828),
      (742845333304552552504788706128535153893189546474712371718010778616569633401611121986325176516599111422667, 0),
      (592402092325726101872563866722691968466213221391178714334697072757653777618249416087099288738830639083504, 0),
      (3137265377503159839717076791187298212798860555071032863988021257271320970258764402090564634678363889275709, 4327706235435910886489851562406479732926736773583236196697218122732004699858120267284141267816055383520846),
      (4139604780741082947187536420101527722561332254976199886839476175232701942356598252728860360058815278292721, 1537343231299191006042829638583616938727791409171801779371048751583304981921513375124117859887373837035756),
      (927419175136094080268433887424348554140820420964328930278591242683691174708641427574317164961562668157835, 0),
      (3212872330650437158687515454749601686339459174984038031562074303762472611504460523246475040176462724489522, 3507849241162373578280989152499360389266519587755918977520011904380909756027067789362950739770011865398854),
      (170943110766820115690059034601801348795768169778344900398196808139325994250566685709661139194729555773657, 4429016708975990116270897468738495052240308105660219719051143645479049764708173779449895182501833404166237),
      (2858418811145895009696844441706774175840501827736098856064070354709504109347156374857980058417374054667703, 893800968745864352724111392690440630275015424415228586359866242397072571820097507607101591463944415072691),
      (3957379574708710177922677370823601588759786385190388270360117217746409878852954669116678351340963586541921, 0),
      (4374991776358155717171298899837428386125805239082021089011902299347057327874374726523124216902356838508621, 0),
      (4257301445711286964249182613092675280592583188221779863708266503819719271562624088303710847042055454419231, 1800871225347509106170496042739070242338631002234907690885662321433793123526279127976896041757618203670821),
      (1491049697715432677634028646390707206696893275856641174580109088406914241684360406926588265535755043346978, 0),
      (1294359872095954912775990407525862914418231844267517291277389544931161219621503483912010816551472992816224, 0),
      (3463459076106413688709736090993654431442257736444838981155369726523509348911113738185704078651320174927220, 0),
      (513325848437984273888861395875764005399387242466966698411299746948896486580907289485622932161930302125758, 133287853676890505009153209602473989170683124283037400849044193416383503078792116196308611902848686959851),
      (2009439242975923668112144536436254663245106339750714546135369379766228382089678068762112122874266949262398, 0),
      (3553048582930586799351176621822806490841035794671436161580155687112489690740303816376123143355390759316413, 452578047419391876821121858464044244874322289549959802970517334422421474399258119570554709582688290401562),
      (1250671586516806180061824133792952812830675664243543192787446495576785229633922095732660755252949367915315, 0),
      (4284308240545138852630845247450663582074709788536186113961177246472625237958461175575784651365730153834205, 337328643210214271900493434209705253067311564508804247463157310124821285803757767186998549827423441964480),
      (590999709572548437157626878712114995935963798799793436907542411158047417300816450323697938263029275046698, 0),
      (2615869897210428105490708227921839074962511861887994121699675808697435240234627302486871792324473343070095, 2715751355920962930736600271118759308470399753135909315118315608666349530166013308821185210907301540896189),
      (1278587759464813399708939371242742842578532972338861528426882839841093215695067286363327283506412157342757, 3655421009354871309051182628023359806108364820547263097815606650849513032094132772407067464170880780688192),
      (3779568007464217510605307042399324979090245730868339135709248570229111128576443837308661746527287851534762, 0),
      (648814823495198667670258115199485645148269176311547223734651941108295155290738183412757530635145438344124, 3320131703696867202379886901871409043055901459256943194814823011664244688851410472869011839216135192073261),
      (2574054536501130249569221186455539231168813175403493891827693586847312155063453253566212630618526095316375, 0),
      (1287164666561848796652037423061537058240565734075412253888398629259672949537164421531776379409391331221488, 0),
      (4073770266987616140475735954671604227633937804325538187726958416771025494145214131032147115460354162118481, 1920868706764029174015611623435487080237312140806077421807603482853061541682446963267309976838952241124720),
      (4090472394126675230900762918419266785196638675068754229074568772261713854739010962098626377905651177545816, 0),
      (2707884793358824927422100513321926814526670322655605169569920396902756036566304609694849622182091289968940, 0),
      (1179792523938255313302626283820956471210579427824596685911157889676618225974043586419668104710947797287218, 0),
      (550951430526040037877723528724879193557743870788915831425987617025888848234788359985758202194993547796861, 0),
      (316237720655196916837094656792341270613239288611108953303890679246885616056937207837160834493725251937779, 0),
      (3882093609537194143343634367186216544857138204999585887951756730477514360876540289065639714991288361529621, 1518283366523990435191705612872981009333161820423485736551036449158044672434821551345745358739525221316726),
      (2401080685230927537599065030970311328378432386795768899793532785660677350200799772143724969745412880028694, 3907796229168675265572913403071732403221593220876594405012837826724795420353335062415467217724474462264954),
      (2508566291957419245902614050012489139659466264088564598995120630083201288267252445975786760954524214661558, 0),
      (290141658105348565658687286695231230561429386789459548701043721821750018530133571277002639681409095345792, 0),
      (2798951967660258190963822136512636192817711424944756142738616080213145388588370884681884607303780562485935, 0),
      (1979829779948688089427586320705747475334491474837512913554198077576224806783425234590641816715226854245796, 0),
      (599776481178049011881856214993029647267952581120911815442297439306542783566014386958837768777530529926945, 0),
      (1716863720165177687404157419868239825339336564503391756049336319034832327796971064889610980436722317652327, 0),
      (496293583300632327592372592820386100833842848650460740903278180971575396844478178817593599798978357448491, 2850510508389792985732119974993607148570859442408703698308898546254595916783372683206233151318217538719203),
      (2188995320235829511573242278041252739433853123700808980246668638001651575638083586169968973079570430446206, 3168397405818755550120046477086989945468073170120004899604681214602387707653960770133877523638586809139107),
      (2958531210237812204071817560666440180834117076750690353123210753752732800988583521196414099422756439655990, 3799228992065635045698170529814783059129364412467636930604226994104005510475201357098770317042291035862165),
      (1601531331958489139962721462846549503414089043307127716183344005197260529510285152933316587803903005545495, 0),
      (2163688878480861793365681832356517424275211950136227970531026999154516108930327231816722936958889382714996, 0),
      (661978668772128103649496421380462007858884913708729012982635531436552175241267915286654866961858089283487, 0),
      (1543337409146595088243691566358746075986257667989793340241235404481285373450263486578346681913510130361279, 0),
      (227910151774516391855622538029258412856449423516274781710467787328315744879307404326368369599533474198166, 0),
      (446112840963650630981349332682738995706188961103511322192754137995741086164451531805160664764917648222461, 1899804455765561031174311935583137918547719769642760371835822844067991182121921363614586173943815183754889),
      (3454679561988580171267784721219953055242702260444865561382195336093471225632376525729674110523365806878454, 2179415485139704678376611556558536472993602784223060395239477333861879301574605932997274649705170561652198),
      (4407166861080576056546485804845724274878634414518500599232955053518107294184037836446788071826864437909377, 0),
      (1637252632854353385407286350745304183534587260771771363974331436600073337448056758336989807029945101846447, 3811848670320048284364138301050262256579346206466308196567220083640785359602260909254778484303010493618780),
      (2365532317390634952672578058273179350404765622265100448015230686009473733563595785145839739824134552197783, 0),
      (3922783179547172170164132351134394283466465172331430109582648388039002797124340177496248988344334718150361, 548907912920213758451592202331468054518976694607869571196484033381176118668351610799538686954007062385667),
      (1015504950470058794762923700472571269811302568302760325218327133995835248688426861946663570149697152372403, 1867349966742921493862609987536955213180360714561386044026685534201689018162977813053158457519709102164541),
      (1243949763164549434335886238241750564852216711365503111464324779511295827312100072818027120743279677986274, 4509121832187411365421950442981932759959958007725033715227987246984407941885271663267848998770042326195255),
      (3411528139669250640464479158840332862890135141327359908040930541860324205325163610155887482070128212029997, 3714463651778458545662887589771851783978475156621018605416104744133578942876037423475306018513663263618678),
      (3704730783169267052771065479590638400347845789816947144785267304510688644613332726145772132011252896978713, 2990383011055060254999894859486209291038858104111009369232726808386903164088445590156182897848889473055817),
      (3567386978029439664467082550140750901534459915854882869245257836671832141409894278868129045601566040522304, 403052393051513853292690949492581478631365676156867898612157974043514097289490723229664426185301619704092),
      (1233523573489277877862294901116235530676680453569581731123453363545820596819447098571315364768393889921812, 1606414427867291496850350277970702800408198360923804248039240908139241099160982383414534930078318791453142),
      (2038412290485785371911925694143472064461464953766171751861092741537922537893813307028119451979145974140777, 0),
      (2928327357772500103525583230744297456201511909072324491848887915874420503203110081226930497833643756483094, 1925730954181763609837577357968381741159831524440848681804412615323033036715853258908126810169581525768799),
      (1522681829103602224210054468551176025020534545230139761487239976349102097878090013068509064194068589543429, 0),
      (628077089282798072188789072905198885821191492783394186282595967791806723991926041335917907291509552376497, 1486925333285419392551972620931988973432675564701941279749837734416730563432503624290732813520699606325279),
      (1179544176552121777699733608234830237834438075117117082616491586271337696220351171722560120943042333713600, 0),
      (230309952380351633110676180588798867174726974407630726546120358683777621040332220930567035740591054658876, 4392608416318713846101379448056576103171001939964219156569764013476748217579547016573488176693076027793871),
      (3471748804126812299678822328679120786660783718899181622013839908442572148494797104681062519713029677271136, 0),
      (3056614808760713544756823768904167502912600117537607670541520164593229178161337636058658943116679546609074, 3049936697837660720505488854413435905362305644243930559042359688655199388896377768971240327555421234868932),
      (2091754091667079199522561724966797403043365621655885363299828384942334788753378729227358962742601534010070, 471792892090669373688966366941860972569382822663054627314406637435761267334446519250650480065673692978256),
      (4262568109725341667838318998042178134677161422557562554341907478174461862374243668988286587593184441802754, 1742208165462354526111146195023803048649999718778259159375986471687900779757670177804737970373095614998675),
      (1076902903332171329015605165233105477935363299372043804936948119877976855683411472219339094759323960003055, 1801587155433262875603810452782206930130393735587053208899247400857322231070397886726232170023147799824945),
      (4043135869416146006929335419219415593591220927719161986518971291018369853838150521478407246594194056062763, 0),
      (2873259902674501000438341173011451799520106351761848418961186114274782113676986258921192842038481898657034, 0),
      (2794750070901302402557113578507038865662288936014131514802201345846724660241061382431238985146684011414955, 2238364933495403631826275132872265035892299788255968822630800780204736804535845401638888933813971360343761),
      (2376051979083637308181764626712308342453636430060988197808015317002710217343053033667593517157384070468229, 0),
      (2678957849484377594841071863677018168355832393118705498462177163241212359695588570200687983922924311451911, 0),
      (3264825398566587418548667863081199464016563630774068227970462351159203785454130299805414825332230542546360, 3156393412666143465547195222772740694789331320783513610161668029136940087413392715913781385020194011492821),
      (207048672567970063838988032957835966580524394196473837796715072538345368934930906695746848350376139184141, 2789178555677165096721726705402931784640351912698706114210600658211021867423053017820432243951447009289554),
      (3161190071956889459583183183152841629981411324493104297225049404148417928644329284114870350482502000239597, 795334760759246469898183826029243735692762354403066157904266102202658103531495870151897378371510267070321),
      (324139298848473717534373218630910819171534691512124421488372154169068494956131412434892810554632833204718, 798988580224112290199701457067211007422994708619931313504475331367536777255963303794585054906057271109332),
      (666698174023838255000601641948206802725343081324289305273693874766139050059348282472314896122534720802263, 0),
      (220049714654312166628237003225665351523457193530671772474910919228066673793122232556217968260707573413921, 942355458070432582544785760871022860186429468074991481853575497458353457724948608162326654157987863819089),
      (196513514638498024700865049099244791015355739114312484187603934969612981378141465911667093060148145127513, 0),
      (803723716044268210553887696762028503277278701036771044612903380990270562563222363696683510094029004020021, 1035755067571813228299017104305113694488806175566765711900102459101418485883693603869575610832358766361534),
      (2330316248003899116116324705532239349277899542702360643909194323118546021465761716680882358103495284721781, 952439323260124089132800423175340988679575494915123709681374664919392191933670406595931456345867254857645),
      (2371231996339781240813602589818525410815202106688160809733151812922245229299642936351268029687378999324465, 0),
      (186849857611941686372706516517854064901919253771987196835778833083396253593306289919342173017224262567849, 4291037717929563682143787200837355974361905035215347843035954250124131399515425061143147897443029581926834),
      (792802484519673952915193526247267653868717712525380768920690826108774093637066888498151107886300834183787, 0),
      (2013270708475443007919447707960683466332931274694155857023240920874408012282700999202330753061088520072928, 0),
      (2839029216464513588119332800184965873705983337079568397364101178140093109609649872959508011570466320426114, 923530290481364004216429113368811452262399063050548535224274507261613510480399005730724610980720324451067),
      (863533733397763464708224164877917973590071924401421342043770433053225243354832501780091720346226261638212, 0),
      (1572410164369679260893289836546247408684176809794653525459561262970110835917349916114497182566903953887561, 3399530636550142543651999922365746815359593881816563375187610898035510176751261666223354405252678141364179),
      (1012849085977108636897079178418000461363499748674861633575184736942355769974096727236761824039184513899779, 0),
      (1247822973641217538762756096014498086655203210767341791899327968729049906401843042439080246610833228510924, 826764141743698567986603427416227125684248473857267419409683095679666498480575104367836339993646837866336),
      (2036334478837796069714124403800742651083808690581248985496463036716213970237530962248065727952435784881782, 995031531096653321048439164104673011270376243444831378045878898684716676210379075128821558913217686130196),
      (2807467995967652804924200710006392179325394848477422938831620473524052752051760866983758421449458592558100, 1848487720114982414035009295614651509261842379512663995125144080376439122113191103854365696998003391844289),
      (1256043685694367031445659476170754437275319627312035930144520631913258990409069396489290884631885804128587, 0),
      (1590235812227202887040474413182929340321969446801364686230098656935573427164821882663814813128681958037443, 203000412342092515798038814721051617256240819609374525741763812015340122411162971236014181929051094705115),
      (234977098529342605539613857278546795012939769651541202896534529445543036033573812478085144502011958669894, 0),
      (439384312003912576640947159131581217840652261614925572926558796567366060057158262028811887203233783450814, 4264542966559113093646639317385212149299734444895885547035172705193219781796195761777047127083650490521366),
      (2269250669836698733124497545398445623914773122964119455391608193116456184357958540806664657994949192249998, 1218097661882079920488217476055071645865258336055680407485967558338361962125646636656547177238840464562288),
      (1955560625805507621521929334407469543295570228450264807634887891884921605519953492000258087060847605323998, 3321116835912117319166993972728879122184829515627846044071597731100845805612225961797046787782180815783543),
      (2047503284827132498776572962443382262680482009381435214457382460944307061540615461569683992219000197485028, 0),
      (248383699871542369520613585848199369332393073596293307398131987207221747594328722103024598213471702214187, 3471174559317995114119765935595447366657063700185265770687629252095279262344421871420083358651391986684321),
      (1543523701773566382634207915395559308615252519915910913947436743050794249811081149090333987708714614879621, 2138641322289341024395600878659129947749504398177786570190276712332209920680966841333090065415056388373804),
      (651849737317988419372665181836715617344823435045885064173425588055812155988262556031551256564390501630102, 2801532546679551097332911933141500436119349946304772995057675852886038283979556439893020932230188906279865),
      (4326029174365938829724794088659936776840422231504776554936521874682005339107740362649551737157429759977878, 3174739456725419860027722883461033913541683201561047870324387098033184095093042907716271122361318293985715),
      (1753167547159659296731778109681267299692139277125346263001416191176357003825697655490459963586171814952217, 0),
      (1191518396832040358883421533422142226711901283360378359918755168241351810409338919461378832742308584599882, 0),
      (1561067638432099551991510796192304377797390978601738861427045483216740740617885684745882535103168607638438, 1624320332406019188431948163668517010486425921405852937956557324035457466477903826712777246611216320326989),
      (4190527815729335691820779192346437061687027804095454494248684405200224823836237760800681686269632118660360, 2251681589107613793727910624843139382860357616691821616952901352457130417412789696208339537130217111895742),
      (1824342569689418546619840982602797368694718408279623699399092676846572428980774731233732332451563345230169, 2307532826162921413215412260007316773200538581016998743579062156386428688663262272624858417739865183430753),
      (2801179327474261637499738761777088254770316388861492044783057685098940167578881133595612457151422254647596, 0),
      (1243424599373492265351886797730586774072389070621026759057642182879648185508916820597424946913239667267008, 4447882477715849344255869280823763392067933786897377789999435240468376112083576226233693501324379085207938),
      (4011328200205069591895756844852570104884926047688854779348582782355441746972555413426505948820339811071592, 0),
      (2841353997239162792561389066534887483896389577774642264063227981928179833414493374783841632820327645224416, 3436616149623569450900698188044470795565689415495800562472198885521186182089236237590304316873257140881837),
      (3567012128651609803718910079028351048720944708899046682367854964497601370048729040866188707798218478811057, 0),
      (4471111142179708119793026774197346177056287348185470779938777024951852675785143195760266475171108007613782, 0),
      (1672377197889481728071125937294807477467090955493718616421946309595902072440418211469180503082818245513867, 375926096523697105386341049541652634392860786130879494617814586140080558829413722020442110407647975048923),
      (2212639296234347089537559121293666437988913176801706471616168410671019849175283704777205518733050311535478, 77820454162547228903876822164426540631924101217875158217090255182486280221963384984464127217368988345915),
      (4332162458676478681867419606583121659954808392682695229250190985255041600142866475599105749256768076556125, 1847987466867350081473321192500445203952492520469626843442427618363859584129764865837372825254184486161082),
      (2118378643349208415398764288762175416989702442181860538677851242173374579563568397362640954579365270622085, 0),
      (4286941031782781232032333975504733761324581758462053327961935287017024573774366577186059354846790034437697, 0),
      (3471513101329082481754651655998898984403021738462353094808808747166756224347631047049205329993278439092371, 2260924184259212707336165078425288490413706716922808643637117083763336946276836651170057343485208796920218),
      (889605915411459286215484564373239292328944373270785131074290063263709900593409224819320814151337616246530, 3932617373078612159752314983795728903609247597024636981843496980706283581183881573253360752719298016151760),
      (3403248453083535085909508706070000584922627926061645922076292764164471678169085008442208297725659722428271, 0),
      (4326543887538938342418064219369188444639795565810352132864711998360161708259436490545310115415276571917595, 0),
      (3633882167252798905487384918880187395427232817926248081499625902246630588544513548184301300815182183395974, 0),
      (3721015722506216261504893401129500058315369055362727615578750235575109803103016913047340217514206219756396, 0),
      (2767465962150174733970037663093327615905859416543483770612775241509642481318774970619342552256470978400694, 0),
      (4293826718743129539702785553900844906911600334677106703731810181103868433716480923514059281338311643376735, 0),
      (2726757216622634993108536980525842005300371724757992236303258715003828695689966273268938212813019512141440, 0),
      (2663106368557557876937971409766903127218344240829971000876954487060692696589987822842979642914177128378709, 0),
      (3915558259913088405816731282429931973963089264990579032031846467235582162765584557042105108838424630347062, 2114553415438393739946694546467524840865653005668229885950449097236755383925709261317131535781948730108866),
      (2091775694245691778327488236081233003750534266077910544855805467221446745763221980080710699052674470863751, 1082744139658609204320834632983763570593570384242763914164586419409345468606133501567351366052964770707688),
      (4224118271290080008622150090868639958692115066572243105336305233908593035335778463000326303534670006103525, 0),
      (1827236036144864616638688099442421758282265481698357109158341931937650805975466098956237714950113222144656, 0),
      (3451160818155947827700184315992129108630517521984589616803932450211934236056355514109603567074616562701672, 0),
      (569635363675204579663040705511603188006931661979745237291284818944558917349559204401555700515277501722776, 1867229545143848820332852833451766152026539109397251641935631615016118498021845506544071163323099635256894),
      (244399567981572061750178491162619498783572465343961017769869783747626993621652005789621117725365763206634, 3580192393483722760303829526221987687378720528511651650910860174227332612953350220332156737722387922308564),
      (900349735961867314277617965336741445052641989242639097316907919255013395433057023840094135728368459925419, 485372275824787540202781734476252596950439502187224295948781049462087019867689893921674054244273093352087),
      (1596414574019294092347464354161695077546857352719412631333419934415974018988189972933516613979742817713775, 3201751262034980130578803796764763720424833353798948381227225375692177196897014488966957802794081242659128),
      (2077970879126629463226773829422425389641790788395280619125467974072718694354090842845661898710025101936344, 3522206299563935617419930512643433852636474531939000348243847464846981497773944080891586193479908691723125),
      (200905159462531603272189496216280350846533743360590063735258864358201029480301450523876931002816960631618, 0),
      (253744351198379560938277950639841605462871699315206745944670970341479225006777909158529660599239762276221, 4228762491938942935460175766386671242097205834981122641511706249989737018361438626995052837785550468471858),
      (582047999461479419628228180526815745926879819830719745252973951202418208331983945509297334928644182149090, 1657976874108763642384625123489334362429709261103556702477654543604402688214290968968234399958120254142372),
      (2925283385372493299354324621846747782808508409337512908253157612456396060555713296419622188943703863876055, 2544022540376816081891107448562246745823484197302672640698488608685063987789818472036968734840223012400546),
      (2882474186250633279313649686106811588673901812002184124463438314324932510264047428466802317150722551997717, 3490691243995814032581842253904446812571330343938934185016838024619775926226838077685818542000806506479677),
      (64481328817593480465749957188815590834927746656886281787329192663625425374310908645080504879190419958440, 0),
      (1547750247648420244335136358184706011922339213195864945980829788682893063559564068244287263033244107220455, 405711143970854014471451597123568509817750820734479786692254348512166642466651622414927996731766550471573),
      (2450024742681347161083978741763894561565107932212068495658576111003571231870532481121690355797597803670368, 0),
      (3469079471530297082901369617750677196071334700714715764805912893678649647968167366365546851145677162276170, 1996249904263649264647025511136194537417584002132881742088945426219242931837486941358579786773679844836956),
      (4322261066523430715727016476589682870484204568780217203687046361153002216948336673493728349198356158070599, 0),
      (1063289782158096116579717853633122137599061054479071003161864334294900117216582910948641409457227330999923, 0),
      (1321966931779513121329739827413352500866276301739927525413752230386928704937844302575131188118993887899521, 1745753150394712979575608961526874055904104757032919037093936691934102075303328091073259329195510883979479),
      (2936644237116654699140815545555020193653441862283426842467626530511918468958282649343555183635096703040481, 0),
      (2920607179272012710298602839215912305630584780547448310932017755959577793941589998407006368531215415152181, 195207526010092250317485422261728300492605352894908699379002050856775529321937382237486838079757120512511),
      (2191467163046850886965607045718039189446247582114433452960622712677052252254964139834541511023580657140055, 0),
      (4091452948585378717669136166640021990788357216599314624598902997683378179568569815437174347469935019942756, 0),
      (1219143099359873898308067337157508732612817343199258145162211568335906677982270863228894986436461544134144, 1641831571453219455544219129676579667940463051067724803201757754685492946790323119516826549825247194970568),
      (617664680737631576007397405445716791041885794284003749921409011983306948231946099648581980391878359267342, 2949095437089955303421827097725040227428271254708290207316271250324394793489353452964020651846111770816261),
      (1440019748365728924906358387067181174825294878493806472534718861821400827493774685844692929855958936262034, 3040704213055599597416114377196350051274782362773616658189051425457742431977502138690895108483784341435253),
      (1973320708493612738502871189814610465339466998902015243905814079954699709557903298745635852894080625342108, 0),
      (2705390271829261796346765103895221391046144896892043493297831699578835344271764951124220570590240632676731, 0),
      (3315137294865521330827598868939392092731414931931245346213786051481652965582644128366176814163946897148185, 0),
      (66929329975757141409106830212443833765467813241409237416465621444057390455325332615898321900852144374320, 0),
      (668853572748886467624080616748264605974249191689893587088052516037143310379825280296743500867387454514301, 0),
      (2985963187626767334099190807797705741965861245130302548751744872779871817916968281691715298607347828612968, 0),
      (1905439677023106652100712778892663183036251514336187848082964458706608309858390223745367512713394289132132, 3929046593642415475969735918833634776369392364004148519179805971843844878714229575108891212841508610815062),
      (1517274443063541378277925069410403738514444314898440847877562169399465651041143304787539330293880862512970, 0),
      (997834368252308019173517508740302474842534872121408792414087784343401429558879869421749140695005624036768, 1553548831056551523866847278618284079315622425421016162055194716619490751240308177352294380065553654920291),
      (2531436547157921861893629588670478048583804313379228340737760788195608714778404727192088151772269021746179, 0),
      (2341353942654851911144501136304247404598646632808261945332805148031999130054879076240543667429444137890159, 3146410868321968742240178213066080313204225215125501276114847015608517413644364785405745797715062647197657),
      (3824273695445560826552761988409297186189081039813447544311767876465301056470230887841894022889157376176719, 3550180829154685353189697866806322356816915926295311730836115012456818398455235021361318948590722264824082),
      (276181671537957265222220806576234654463357423249943104089899059740117510701462617618342425447140105745671, 0),
      (4359190072519410083990984672722686772555882817148358940649427560757929438862509324795746007375653725437848, 0),
      (776596633217486742120121338006313768656780829265009453197956134473211717091630686664976311570665391574969, 2578140377584501365268866217191451011886408671055969824081081559912097515900000364076420109688143505748155),
      (3182553122195418049097684800471559419666489135727477356326743140860010685375019669660176932169396028879474, 737097546197704200765757339842057952701860758924741087887149336153391543273479914025756388731326313700612),
      (3177069193542409574539743029865834992878553014616648350076928242668772885624681949869864609816494337271222, 3477684079726033394004078331021965981424816653244630481203834394712475958309266923810906213599060626028680),
      (134747577287269299483310689773211176436145277014600726746911173427660588630965797317654665136573903585603, 2705771059472225164264636498488707040743287989718168597775872598605085564102229138324523520311250532542631),
      (1672230063799091347322551449847158861895345939245957721866126296887476329991052336243639651377159016922934, 0),
      (4367685014501336352165961815998894413366862168114292393836512480961920142956246056932558583450747521359623, 2137699055587036647372505195734528057014894538774556354292496823940989689052431231431611424178336720312670),
      (3465420344764009088329107464877555919553998244914782238649290465574961030807047768107882070335302105855843, 0),
      (472952439548753908766027093744475634914995163928875089563267624851282537351290699693021479040401818871413, 0),
      (1688681662241619578613100908345886561907374308541991100516795045030394575905956125677934921161382262151409, 3679108714879606650288170428587706930139446044368160686703578477791783336914448873247795447189589169358425),
      (2763299334164984494099713741738250062384482662851273925026486581836239539131577306001458276221271028312250, 0),
      (3092351492812049737793338165922279114014313244337619769690797223740677541005576370735201314486864409492724, 1989983419278720358759254078130258708852152487269826389398147741443519157659143315023565792941380734283684),
      (3310167464530669354801798714942795864302322371049383473908616762340371092789650539876076892297293743077539, 2163674720276070171561204041200871192404205329330930430955247435507898762873481989503014054273240486570972),
      (3339588022126374837950550476227304776265005108823962626257588671049891903947748978130044755432714445813421, 1004914948325386547096310871656527262494468470634392568990660154476431025748713629491800425231337473001163),
      (553896510833653802199381405283312844515498862008109599587232215153162880561250699272792726618629841891055, 0),
      (3827050684408763311790712864087601796124800878146157694190968993669289763409313906355356815355091649687420, 4218702798683981328409464250832504355884375712452984769227833298183455737520866690288083831631539379525059),
      (3086488824231546084215518797125229168819192625145084082188020000105203256356698407527397183137257573071921, 0),
      (4113895508994024736674397594491861811106028202042026739227966419224032864807683956783214211642023857686520, 1142731090026998714697984892367906747183597250841063592324118830463175146852290223825985961188080883892283),
      (2010070072286751064779588136893513682828059908890840670217489475507610868027093798667919378361357774286053, 4127015312152278084878959322388003569079694145745880152259747520715978396147541389158546586300410229274370),
      (3793532222673203770710343101150318569423709296666357349624540147849350750023989500643543356590716325842247, 0),
      (1296378898074166493724897769608657930848617193322657683562126686237252399082509635779055145452244599869196, 2773711919768836179994177077977287697832480765844642846156669902844872657454167479318671666536259140306007),
      (3527716059822267124071666891487795682615902227172888533814386629139840307697232418549094025155390202217486, 0),
      (4361779232229815570879367419226258110705485183983680283627558067188480400806294862181624735781965086716930, 0),
      (203954804707986218866255957204827015897830465839269567572436767585291948240883654983435570719100617218824, 0),
      (56822058911833496263844267396405465308467828453639789795083952857269980168582563526048383116489706714243, 1256019066017562332198585328835392320853444400079966345602598028811320266257105899481163731564717238760813),
      (3688390622988047787743483891599930376631057754585466348677193053605615344961504845780014282314264186011066, 2001011416658866212683031315814709464865657489075405223271887336065780172687025547667480867750420226242320),
      (4496331331564268587534339944064182050228860450911884152774299783658644584039252265061913164717113307581634, 0),
      (3563259857184824315569196184413270932803237234291307245541712835794704754648733320785470180623391169882611, 0),
      (1731509000726807842061168486127733751461224070376129822731627527931918961769979284978060728901209748303922, 0),
      (3948891268143341422461880668884682251646552904878794420108674937185242541308300586825820115818687431485677, 948515413528990847502016061813354736236482350151196461500587731559907625531808652264327931568652455909102),
      (637482205674671228564586825660087796524176746174095878932959992150565135849838060428442640480889415623648, 3638815438934601364232199097333462255451094678057098998693379583324448114329594907233828197643319682666746),
      (1252082865127663660292243923267183159939412443853168474359811952002436327140703532458020735428477581991910, 0),
      (312422598533417733873655691904529577552807757653822785199566652174339757208857542068891565110098064116956, 0),
      (3569798214417149562052785324174373484490583398761096759821679820799377538587983643867259140819534096315103, 0),
      (2882755479820057328111753387053670086001938979753194635659945698933157437946679066276191126529099246217682, 1029063249674848697562624496595561871933098977186987495163160023413600015012805537444489778748929839966904),
      (3622050631756063407620971311915157529293976908714346174276694329084032849136740703344191071811148277836527, 0),
      (1785988872252549376927766816158024166789204045117071652744333530644552101548907684396846663062945597664667, 0),
      (4041783589794062992269111972240076063656434034163722362397725101398282807828068463358326911251581424509316, 3536550005905984251902350119940879141100354288598853158314128079838506494782377798167303890435836751617512),
      (271983702473895416748550425266256271669799263411701755315394794662327882306949909948090723215864694446307, 0),
      (4135370267038729483929087268826685839247516366931747841507087561492852360595153919585971891308000384151534, 800098594027052241918646350140774422123495496999561549170004139879190529129860545293020764627952360372565),
      (4047823129916028558894544049583831011281096910296161771912831254362113836093397932442129429294774421601803, 0),
      (4182011221965687941198014826485974334826815451503748641048790537018274422002004014932964929857971154643355, 26445250965212670912926422565940973428689085269217257487803268613675859446104384498900310178735223384487),
      (4495466720141391425266663416335004356931092715617360773452774227966177073826892247749042704870683646241702, 3927909796306598078961388610297486871079343114199621790435878178205341594209867972967835308821262740362115),
      (605047672114435570067621467448086708903171038869809115877539624627622897660546086540149601551113927477457, 0),
      (2444069142715655643559820386619993019976924948827922290106027353034575460743118485892533650693510317218117, 1061657624172426780643970149180172155404355893957943737489414083252980715906541385810428495605421008784768),
      (2772992386651757916357548366639699852080122983074838473557730846375435087629146367281303295134782613097751, 3466346295867550579319489553352888701967369061926016551217743743297561086696718614328571954046373197348275),
      (4375012137107830224365084471833946200788487418925413404548550837821690481061549348022393060169807551062482, 0),
      (2959443000639941369963699344549380466481807824025381493280268646914721163532767228936777891198014792570840, 0),
      (3823335559408175177668579363743373025755913533647930900072953729496577641602651098238818871741454748668602, 1645406972973364731854568500233738179005625556587326600358542517128193137131416727273022134625269138194089),
      (935678719602974857432999577654132213474151303326670435145143002273264841435340449105249107954130122723915, 0),
      (2798138725241533498616679664835969940792333528628315955115773206126293191261042150769850723292421404249242, 0),
      (3281118083175866266583298203746847506155789348479483194601003046875691187617507751097497931880260900862277, 0),
      (3428133560708929193891185367948125800772924157380853013074214419808466007678863703839614783024578036544324, 2840500109652705094370713093191570554175176890115505395069371015512454555736415641198197396588748564471887),
      (1072579173497743902736476713271390667864237632923684002471089210988806047309173640267465464202100238083570, 225157309093995130582222158109472833106052961730173343378726100795568529153640610516898569107160800261763),
      (556054734592987351172970398347586138901555924286784807585943706362664807755435917751887724492895117659342, 0),
      (3653925781109890018157331947923929827315400846845829268291106672121929483937144689126514125489675615463503, 2354320747910406403360208914059633057724761854273846326749402813144989248414595477832895111058229166932286),
      (3235981913685239768053259501445652104153800714831728451796914638631760938751239634289309546575914204069663, 0),
      (4129505546255298389333253220899070334440723985845651532925245593909475152983420786845027635911217305002026, 0),
      (3417943286335069511671133948821396087280423809360180984665229869451775903838646035139002608119503450293545, 0),
      (1195887966548673969359657526006667528219014123059177448913758087682412149230675492366228624345785975802662, 0),
      (582331346779133736286850807025525205787374548188038831589997447745192041599135067604208896506285377193143, 0),
      (2754009324336231200663990514320687572770871905030700865193935191222029119425564479996112698951550338441393, 0),
      (1393859633317243917421455241802260740285614351057359015472282504483620417670646248078148439823929385073277, 1885912028209988944023932397897347409312679149765870777783037567173650964282299805996094231397770341665587),
      (1550819524657189205069980994534731678832158104322440920324713277619996976709880179058360345843095442537833, 0),
      (4199996623556746364355044620027224176467375272811079966137605287361209325785565446808157285006299085347115, 1404213047378657572787952984667746031607056772986036343509465881751039355107744022466420030958429535916535),
      (320297070348369193723403675471110288732273152993690766146171526271283668855775146926429318313126712949020, 0),
      (1799493228494832455279926570398205015758619317175650763728174071674041388249101224064465468668049663421844, 0),
      (1507967736893764735974201862192962889003445615120333108416765647319760258824320145070596148735973960177895, 3472619750487420137152092981268477209649019449653761455309242655149501067032389972393161109269876198571540),
      (368089048974604615232104507876579941481135332930009598161937704826349869827782759061499806441727555341733, 1520442788441709667428624140266289831248813540090444427170379070682431619199127777713937766737972141421633),
      (352885764272136287077652681138131205562389964653546834440544096496684791702555334332663179394726621245411, 0),
      (4005349652329169492263205276313429095547812421809814513217053731363913346714239273696014272203158333319383, 1952703684580523284687988291228780101751623777685523241953394380756827980663533537115490667910868137825235),
      (2838742937566969125518400910325701300573846087948793901406549685626302451310430908840170848869849270711165, 1426516356547835111934312597674059087562984994796764248543018052536966182649022363034092489029151067239194),
      (659449180079561120695659470890644921124481875769186280390051445876674943797330684186093235702088048371514, 0),
      (342228219092217486569728273375904792689977577210331057152710898199984351517070556346979460327785887295353, 0),
      (2727777945604813655675205581292359536497015002596838381636842524421946646921902382690581549205914989676751, 0),
      (1225790384319796654766017373707778557605507835626045933994337208439266885443262408928483721234563401098813, 844911142836196677934060596503299741944103002078291121813144727721610088829275371532845128972275139265280),
      (520945625042767718721135242593575585137241831767703284246488718118117189021291352906196194145416842765670, 0),
      (2310670168017850889677718441753777370731372720568510768843936379446744299862159427761915546076323922192054, 3690252844125974183967960275210138746623276472594587973492526031838600317303515394323943554356658758498399),
      (2080802452367948916239759434041378182925877826100828412721554951614217520153083304251404141549530988094674, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem cofactorB1046_prime : cofactorB1046.Prime :=
  prime_of_curve_certificate_with_inverses (q := 4511144333374323482131642773359803332034301756366708678372687015611926125882806276148567138685751069211609)
    (by decide +kernel) prime4511144333374323482131642773359803332034301756366708678372687015611926125882806276148567138685751069211609 (by decide +kernel)
    71524734742969903728015051968752485005803698463404930100756245311341924488156267434225082878661380068969358913421 71524734742969903728015051968752485005803698463404930100756245311341924488156267434225082878659989587625112334221
    21221492935781785588083062691553612097962481067154281017129021869544809487150460836057380945264238388104636923493 47306345185954561800330421926991712024400535426782856954283003244644954243553124295475071836470659068090741835459
    [
      (67331305537011587080162195333146596581795420043575426450021676756535157391721786064236339400946903293579728220315, 0),
      (933646445041635669540031114838710251876669426204220107958267236511217061874588919749442865917331761095681520187, 0),
      (34909623156785431694635730214714091929216064617801199630129779021955507393000974096183634500789515095247576981210, 0),
      (48526339756296937849971567486495902977862455713076366349262233007155728832961765365348021425845357648356630064767, 68038459282831856182161877558593618124450179938813002609619473765916888438158206119117653842638487483906381845966),
      (9186450718819599955632626697171640358507853821787094673388175489767300380676082806578572650444024757617261005906, 65817969262561167240151878349274544747998546353707332843665094197987585091172411048693386119748074018775088758057),
      (16561822514806284441252612928767318220584713861855930649654454928140240636944047242652948041328365069547235890470, 0),
      (29504780118382242315859843800731672792135723927812266209526391585612558209733516344757089092660697070539364403684, 37998612465671686338595856558454782079387030917785061044675166670585775217267832013698649159592529695488355066247),
      (52905337892410187910245198300349890615331925643249747604621710645692307908159838310914277515600933247364801839358, 32057374774716431849113974838202746566565378043144358785093715943415649434958077584609813672707839009173258743690),
      (25734305712312154767368330710432484891383086294686384628608603436457704269965533247813219642493013388877107077233, 24066170364826978024437529926336009201118201920966957533779042415093889545465368549817683776064563719885179874182),
      (58595827047459584293720770315994699796453666166568394962316441425809447392652066107543780155261290508965482426050, 13316835583291805542502593578645264453132151053445400110527119793320112185325966066828086312231779921383666301353),
      (68141391821460512864671876138738022836572521896736788829946671039641621700911691269047634342033721523623104895803, 0),
      (40003310783707618306333952041484349590991255670980366509840427404117361323651406498033921573211979336863832506253, 60318250734023699753621546576063156685963310138289879027576571774390018480472854972788656858833720190316824373856),
      (16791066966964737197801507392095269303918309866230910065876372682997452979514403771765919131250943126280319767596, 13787887954862532193355529508535639288614998553496955400639733017188984467463353812918548946555196491863850718715),
      (42500244101863756079720933800015813678127746029471588943076899867147278349237609025128780393557043649467173267332, 69620474867379946059324547885005257692140036839651550866101413499913366017521990187128936443855393748156933119893),
      (611584822123835728643968130646960439761096403010131699357954721061421695288829662200242515187186941296492966899, 53694341273200412243900437523581350701546897840409087718523406501692433463386724483329821270308852215018965191925),
      (26378289181913074355208981524961871658859637202722334434468365601046660642744814373340703036770512199068162103632, 0),
      (15810092429296520520913809868288090183152671233049204307041827402579150579594368635623043169099710091159144982302, 66037777267114507143706593728319057899714519533518443783680387417460601288502980413463812655648054908404847160771),
      (43462725067271520116773734669391517254723705872551531956559188002416572313983324523339731580851709043925694319673, 22608854051299711660317918053762932901313531564353008651712773721652378303300217193936484806336511776168747817924),
      (56258317207834696205809034163472558225527116664374779948970801384932518988021260343673432532659148285913323405442, 40010516629182243695737027695013827072752406157786275338356374162431006365180292497269019468698800641550899678597),
      (56447586485767420361853305808003158933964612032774040851084241553796863131773882121382663381047253613803256375432, 21275213528559964999972297798595855933678644494488018976643635783346281344922668590250676532748589486778437001362),
      (13198712471035087945426572413801596349611730758257698413092881893905862032275668615290542941333519756902489791707, 65295381557479768680002710930455370993177717862489377598419170147068443548373786710479095315541564754915776316818),
      (47796708237509426603073512930860956505323854511268613094348063030670401081594268715150753793819692284665523332946, 0),
      (59449096050825318122736242320424756845043904748050290809420438250293650070232638184257859614810376342165353568900, 21025119597342568498988787159144743723061426724912430046057074120768756970201809419220298807307830772219322876416),
      (60980288439281625232471355354571617025971925033398181018762648115506094153116492819175600979806414776444029364703, 43789932128913880872910702734137201051984283506237616431282883659020079090558777828443119911530844669216791208083),
      (21373087720381586253903910791182078576415417475974181589502196830886664104784624161209485499478462538599059685836, 0),
      (31716831878211523008429230409426690738796712472552075985770850825375675042652688661928476392351324522843644835687, 50570686246763578867380190210686769726235695540578163573891831263753025525664250051241453763176154703735295413662),
      (7941656159907863937362480950694939256657612375905546188493736435723436944894329299864991977819839037064379862827, 30285271329538138027381331389629921384583545591913485247747628367072304949000668815888099224665992283263017557144),
      (64112661744689846492528423456384694118836395561152257548047629883919036050376385729379026836147465187498502564283, 0),
      (13862703311450354693019136214549722274005631328459503790316313639016142731575169511385034855033559220759099853339, 0),
      (66444978387279283650325841409476360523979401031651811165695342825571473487841546930314523733952051241966638926066, 68421725029136593906660775356872728701620529654277234858639309758013963694941255442635210173996822282125582663779),
      (28220802561212868434317613876019062875965837375252821992670311862747170867454798823715089434773731372830569970179, 0),
      (43031151049912878651913510697450406594882673708668582713314033232270406607499221650431453311390188976926912656446, 12892403229875639040651137648247046948327769394448200937167604693069001781022098837474787442657082061831352057259),
      (33262775311408488981431226912911771280911566135571875359605153025566926617398059886442238585285946017766719684545, 1405216203190540819130956579344753342949333202439761168616177436135293576011697785472541059468483204572827574091),
      (40136964756666833966009143797209503868782395339031354632049210772902784109424316236455370159836437115369437951131, 2679137986868499933139330241449751831122145598621133849766453502974376023032312992591969029826873427984560643987),
      (30210473647146344309199966305822175091339215161328446481911454879247079606447401548946463875053266903502691100070, 5701983180008987387399876444112714385382102370269141425262451653210605671190742960692724700468786090133002861180),
      (49335606610274000552986671393083935868719493681646320886468924783180462039580728837227575228082089494847637621414, 0),
      (6763822957338050484200233394384454019601280324317393291468839420321543803349917591932242509148932037337463284856, 0),
      (12711263536598424948307086204384500298102119017808791589490280944499770119207700799171833810694130718718286295014, 0),
      (50706665537209524219856214644964605579679964614294677705729148561084981980725535102984723089217280857871332114197, 0),
      (48310571750716051011649815147416964130926583604491899034165185555564958642380148422695342832888216644566624117634, 48771584295165366854413428548140734642924424883627871396492993246790196213571607428217204901163693788052424091422),
      (51992052619375776520407661383040216416156448455048991573814711692178572027616601895237989036681894783258122634059, 0),
      (33872878263383975917388378768762598156231826742282118197103348094431954715060451800565811162983092567754054112570, 0),
      (10859380897957814616555019998249518336777272984298455319336133079019717469429236061771148304757389353879424454060, 55283016033945776669467595853659827011750013438864388480373454821583087432436673702038509461034126161022580505177),
      (66697847516810698987061123316786131212206694964475172810592060194016746188068407680320532845414226015408745577403, 0),
      (14365928931190172004321028479767777738264719077731185087104873380503225829636687870156689871269178440745817739202, 12907097779782550519822213422719986348741628456574210723960233625442500797666483710970061258461121674916259112989),
      (27133814090534317725494459955826107014676245242959904313169253979276137579663662112466058063383048822301475151698, 16215422866046316428834077001999113793753937169580703963436789819535054246830303629608473702474811318839695710360),
      (53230093600891791674262439981882816357670581077483702342394144257629143222863388803623728527919765789294048865889, 0),
      (22376960955750636281628586413071743016156590209458793580559164677909651723428967896792204235287552596241241190915, 0),
      (30621484375476142982235825317501102142509753846929146821727736232328585367054739989887626466402455508090184217897, 0),
      (67176114112215614848707564760740309983255141057061188684477727057941240438457746328862178273281771801245452775543, 2892997523436469296114745688623326950648006432787744040649706749556477983711042731932376750138136399284819082819),
      (942256966922523314302836726766118853063318835246882010496269001558794002061037588153847669034835209508831295001, 0),
      (64010571082323765176723350585303372151097026717488848209200202173275198497624425229086332557514564629566669228021, 0),
      (69328279468391825308811697337837734797751224426080646457122458623530657243224357616977526815198492643065714907681, 0),
      (33137978327238262435573570784485307271668118735887401802953641456715496665033779213564035698215327792182293436751, 53004850091996031664305263897511294051419035222890642457246843747240266086424182961253083889695618390068319385861),
      (49424001964923389644952746858354997427014325787587290225877845032210586389920313695605306712635756499583309794108, 40960253629775519488306875942383138596907252559698214242307351924810921506134000513008696086212219262035978076503),
      (3394478592557762508645660375352506235925328927172155437699881361336209052075629966455989830674442420321019658707, 57877893323526420765895342479223877548770534416016730408394961423444101558866060046708251060667071888135646160728),
      (34080087525951791875976267656868193392888526844548036933879846188311360289401451379084189924641902041424824756331, 13725773323326004464604966910366652957185593723593203758772267640761588474696904386613252502100092691613401822612),
      (23464107891709523568409306970492634681544109805617724442021308961662950558741606949775315630450593006102290419241, 45790039173234726686907059245560442973424967090046907154629292311427085300811528912689100317385604963627858498779),
      (69722432514688052598371361224339941958293508878585129567031252015572864406179868562246013203907156183700705041972, 0),
      (35616313857222477684796872258309585865601090943167481676470717347270783198545069169447430269205233507071668910505, 11305491179280916472848730178356649031851023342638618065150729414108084142093397133033218488273723161194912147809),
      (13950534947810557130456498664754610235729131762847394054281165832006436233664744705831637815188328897361120507288, 8445992136191393825940623659605952649751926048152283239845990580786724957103499132171800008876317757790775833317),
      (69111371339608165094702068524428312092660723433578622523829233303543380801464048640193987113401581828965429625204, 0),
      (52874508931571262891452220051910371547393563685474219342727453208413919063574520024450620999851198723945340984214, 0),
      (52828797375152287870755267949119531647158259498806913829940622847950795207674807346446356730691990364982161584706, 0),
      (3157474761102849454950963104146270933198344498904145022779773446280423687122259685420531122782095466080273538538, 29993685891678526198763333090460715889656918719325160492377222641757378011178104565926045320671533420039821806579),
      (49737514454221657762985076626935528097602826097169858094218691531424287814819491282622584968432665669525171499347, 11544216133185641978606395768453222330642348815951147663144786927080991348398312110228846508466849452237955212876),
      (20624053703739823913101794277682765518248987667265078168976861859163562166903817757653989897352617939106815655902, 0),
      (22955833205481065055571247262846336777114400563624862763910546976917808407263398603203663596538417837406126397555, 0),
      (24696565028574368838458416509498910239332256849857439390806399516282031090783989669783344637039608965189911760445, 0),
      (59965003104940782998019933373575485895596487597581982143948474869884856804177634331143663649825614045607999262731, 0),
      (12947621885904189170953670184173448693434770797051515866681780364853897631353180620699288589009627955548982860741, 61422950019671990282554778664559742542783830818541095191083459768229069257539541663761878347410342168514761682100),
      (41378786041992658672706628782467365465102110339949887675800503444621684094544351489699767131194377656389668813483, 0),
      (66438429659946450142859990452716116329717106238750195341030589520200201196555676575033045527706093187801841005942, 5207286022743592113512513127651597326188308305345108079945202282861261470975599251054379468763866080871584520564),
      (11548407915360859445205958130295575180140932595727408427245446335735320097138081810250004485227831443779270719389, 68216548845132744174224233750597871008461817474820918088307965705522496281900776132902537168981361380646334251060),
      (12214214989533151858755881164866331595008349340737112930529070990467285403496239767596260620949422145539989039322, 67449016408223038308735000400283515514682719659422188653114787967124624256113861858579496239346237069352268895870),
      (2717163799858475773636709856582650901771525992083952277565572317133785269057925558186669515919847302792694031147, 33885851709881954396560433924179988209378125874784887099167670044523817681013555451223436630141287862672750951644),
      (71152715110191337898651530728450117291684227006592400884466298680719094355063745346673263258930711875195087406966, 64148362468648423666324937625655021827866673094768049276893494566875958972130224501311227795205504422401262404544),
      (71210879042768557881079637093673343758816949470043096592272947432842948238467481304572346335925900227642155778996, 0),
      (38341165841541590218005625825858099574869122611349118232172488872341828746485721952030426752109786800854321786529, 0),
      (53751103384956117567646258965374564520330532135940913334730344417549086442145992877062423353149526697903047892990, 30713863119771400447518239091033921990079532368610089623055049034035622313417168784264672623581114494415831953969),
      (60394024352515628667054212197460808580003613687896655489611974505028377551888639570593726234480520544558044801911, 0),
      (50494874209957701648007573941417301583162088087687350536305311997210446126417267225255290456666276049244586129359, 9273723185533786626899723864597869882699884564560519524199057004614907869248289168166311685132729429295119007535),
      (35625250057288423144045191207485431201311461864486754628792843418384165449624932387907624037658846628090782549123, 0),
      (67289916582670679061767246194904905936611756839359199549634393323526101249247293658019533148561076615297082600915, 64576526086992717262369764159105969900893274795252163547816839546314038799111531376768566433813613182460857969787),
      (33916655114610164392603457083260422066235260613946847045722206124987788284105356925649365317686823334174720115636, 0),
      (60742163543216439909664577380150408873972835929827716010700138623992342777047509705927575858835992534340986042328, 0),
      (53489300530828350324602326415285772707470111186973669232355158211644234883726750206152894453902988371645679949317, 13180123174559409714597288559774426324197656542745137634806633518508548600498388574744387118388242904196856661483),
      (52745918394706080441738176411136493942072058664636893201530266743802339183417367331477530266635326125054270800265, 0),
      (20563651153589045697150150286954800048511774376410583203062384900824981578541590477887328772875076066864252932636, 0),
      (68070977749625620007938104261884454989726934695320233755263886218968716629812038179793064168261087813041452197709, 0),
      (58064298424719974114715062645942544915690137562214427510863521014681144291945473527936167817666462061258030771207, 0),
      (29934551650654754377671017484782032909913900079527870259642527090592784318658853098107754484749730930516234470294, 0),
      (18636339335208629412298249225382663939809408007377580863038293911156227476387311790396607598840599208680841259896, 0),
      (13240421643978679076949327987776274644052160588297343457218168315982595955755210198627401360888638678856233552915, 0),
      (5770787291967133871028828457084833119461803846258785235098472053409445256725200980107516919462102589846424713861, 0),
      (44853307872795991835694659827995251037143069344679467642167148734262629015101884064254050290524666224533562488766, 39988634184091070730116082431897868055777605687645085677881638476596133353449753497015318359382770586049375856084),
      (47220614369082036326299696643020734659607330456248793296342693029887272854729527767113363642499271247342779162582, 34848387166199551875815341206531956551560102481724791113651031076854744034608017142080717607159454381650670740408),
      (5100817884834207409985704872105332197417758931491844108391657757609963101580751655718615839936341711874857687010, 0),
      (22275933128032325772418397712978681807671831037075346957488872927278847575062612481039850250122666805493064749468, 0),
      (1315419137172030963806607833711002757099526794348576050644624703127427317905201178596262542647576014270865878981, 0),
      (49605471972175495779393672107735053071818298734351756902775506971244403697229733400548601433581906743736104945808, 0),
      (20138443849649697368090884882069696092875179565952624618411993035113554336337784478310675061920845118417340577508, 7865876839812018693658921578128836601044297833418803486280623565138403459030010466199479870056089726909471599471),
      (44333506783179987014441401055695039379141049644237704942023097396827185927028845043265258775284599064225827535756, 10021163876182288258476573044844101572408177079574474967431289622392995949390795501186263419763033927268548504595),
      (26861550026563851229790242523274898623564415914511323759083984454523001477946327259497691263370131399107751652674, 51542514794651648195987624632297345421446053844238689364510879653326466728456145249830925184763062481641035328406),
      (32831995706671265479740980944850096090212960889166980309213976427491034279159104208555519782983485290800266362249, 25764644215909444551346918189416057100528090440114280336690820031087015216840814500886063206285753478067211248209),
      (10491364733400783155427198505449643090958449809932011543788462081465935670640959386066331223216079361042965393778, 14886948806979750465316920658874585187460427206832318156474170297637582144329110203888085876976560858439258974259),
      (28301077653040590593248573640948938367385665441545036280403759572159023165478903023871440940721764422533320723149, 31249358918351359182072611375499753332612485482014175965913321088157448347437570314494236239154727208172347252641),
      (19323225398899161026612048446792663426186107924188629748051036923133189757297777579334925700422109308626844154428, 0),
      (25519708274323509468548976731354215037434776726003303077575657307363460830968504531972491937507195577838014131122, 0),
      (65320830170551417804914176952657828981771972131028746638034562583308859832750985927568244618110972329086832576558, 0),
      (18914445684281274357450045542529585313953518165975564329869236277895453245661489815755124575628166369639268455919, 12962309016960060499798773101487547897994374485610902868233770329474587753924047372572589499498786914085622146465),
      (64417146570076330951488135388699309652048084753322506087865303141314755077561875756960137537721859482951378566266, 25604147282200799643899960164741781610122793800315004203813878167557994402160205411431763853908003476786054337640),
      (5504217134288491403759106002311937332825769211825885459547421762269548948092547640418860535870295537056243692629, 0),
      (12127926734307535862206471924677884327491187424479271081534265288177245941425159410371694755264505276151961792877, 5671914660467660603509326105506049613877949110986209158038222846522585193291862571219564645551969532815810878806),
      (58494736501067709977932931373155905597048459592541586118641500396777020404909612151240895523153968627116052201622, 9236648727378602852151856863267702041365149728716167553055188786370046304328445942613121366311389995182087603038),
      (49213423907553755911154318097194069440285693292995890844533922063894090119130244598897779650778527179536277047793, 0),
      (16630129748886940491642715067155277081858971624034812136410517142086663346490850574761629264728626686414212322273, 0),
      (18704632107913177870449032507761479799429410547463756943353161131846403833562102725181297268509593154854913194717, 0),
      (40163664681205671598876048369395015207794029158315072769428669822319474896217195009239023373884803631220016877920, 0),
      (27090647253645210206245115749206117368228550104266699486760106229490576488091419531776558912786729846875084361896, 59897229290925613501708365087754949928910637714489783976333541659715164478049316610496977449691241428874758918042),
      (67653949031606018697431963575930464716881778013299996455936004534008598559940936904027401136873877682519476157946, 0),
      (63312826281655726353829670448593872370681748324463682793685138176859998368192354995689746354728560945979975245719, 0),
      (1431782046700903211107847518703898181672510991534857388741325939992763327003425334616498125784588863594724043876, 0),
      (12295271263099260256875112455215634581835467339823501752829612592935709238158690326640092798861447112197361965413, 71000913652258479817906556827348442744966742038425997680378808109279296497899827912692849949390249222071628656002),
      (27595346512657656161989663442540852710420900548161195636364760588485817401191816166923036921279540584301770148968, 10065151200416489219464862651150536024870163304655845566563434485295676818762815988948257031785377744762143916090),
      (69162158257058732222354779200183968403760545011124016515950041097517130412506018442620244711544790069291637037815, 0),
      (42152238564090295621035651375634491082990321690295811331590092709237992140155844024536062941160546992274572608644, 62654676907038200109456370374246372383420285359875531068641626380930222398450854174446743618049028989369634318402),
      (20826121641683600934611295959529104806838532424315059529356101369903411391843722935673271886138341297403692506723, 0),
      (28709221985603239851082353418753117400160139025936539322633619210145752755423757169949467017561040303450287094359, 6554047889822361489164760144237506883000820958835659479261589967006118491122004561116801420811708067524652935098),
      (48846076077856574847081428175623540318273477042000583794252929754184078964541207176249217050714003624363996565778, 0),
      (52024241539525238840221003746390790153638932470774168240099985234425199497704584193317552514050763736366091434904, 0),
      (18005738567788445502743655094565873295990027902707107433463231692099616669717066322654730529115109082620215170228, 32924865471784772781311562332439102376231628409578880703945738214320455920836683499984282262854097917824216442966),
      (56537995412591162075696393999493239222646495168517223875221168736791831141250849288149722591175923478138247330905, 0),
      (42578133016406243369312928248955195420598529126348933477434061261730772254636794967370859409853239513185206929274, 58254310219431527406674198375633566230678118697657531907506244693902930145618469748309379869330977988051792604591),
      (62895989944159440003180660329691725338597849012749914495891449155615842867941216988259199996990890509604739534732, 0),
      (64690288193891381900001867135955728279355228945262280136879410328917913039634873415021144353468335790421817431698, 0),
      (12873799099930214112997623726372463759091207390549667420845311009977053914780326112345147890315717949584409701919, 18363917368428967228357593711772700048282795162984457777137043017221851011094006857869338055404915009923356300939),
      (19265307411182608403815033053928015166227683205500679945506793140179898298821280388918633067259124588919584995016, 0),
      (8247814557090655291629539945698757605350998491914720658862958261594301806253662254482780251405262993335222156064, 0),
      (56866408200203008053921484718603851808793239286284474284870519877832470160127015943098551367022098655425204758711, 47426704031304489648419779320997902553061638874945985219353143228733034391883634347725493558316180016894382228465),
      (37927030245329467590246033967327887748772387772844875474583879639709292041619887104730597766046134526469468637642, 56679250356901901853629137538484249163789777715273775538950358149168121550564935889423767133482557351728730007252),
      (54130443505561005060630255423665390277303722472435205344063074906153761691249898580223230299686256721222940978686, 66785383400853584072811462115879763783176219402682767403306365699548905649047988842150305565586331882805503494145),
      (59226317687251325344392472054888384967982210003739403153203367670206903209967672934890407213915238339892694140863, 0),
      (21832388307140576458196848339159270424945348013480153399522225499308192728414061498050591981227112894648396444598, 61199513105183167771601301532131394955540224121177597556764001179097850061366605797914097026670751218805065818019),
      (32699808048718592002512993352402534579250910069849098413889281485918283074679906299071216666357345693964163664120, 0),
      (28653763447664203157742479403364015668066084583443311948528841498165154355700564740442675871943778644973635480281, 0),
      (20069479208876779527792968472896292908092219699471023233765196639770912429158289385898628052714369724194718083484, 718585757093215117907567171206635189257636167140823870255278117386025416180450673833959484122100421499143572394),
      (46810162798125770438780609625834314068084099645008784498375821554213531455846205842844421793251852137808075510356, 0),
      (24491488556952250154911989066279362401196341752169558985952792719080525767625525472367607570612835717452819692060, 0),
      (70364420061351768033932317873978666205721996238672608074279353617084050183415986540288335873650696712898973980955, 0),
      (28454688586559487372822206738415298152325565254027719898977819015122538930815991500187210995148049740868289910289, 66129238767451672002904110697996331853858717701495006114978393782788811285262767671273686308525952358016723933351),
      (3814335587478257235504255478987766285594230068398821222523523107821499123126679942885596930525264550493819320496, 0),
      (37004233498008051909243147505274739006804960747264394013073216396770227618219837357075722993542422742925851838694, 0),
      (13988640058479773549714003067067652663625337142068148031514903403958307900900836537539741963481191359476637112817, 0),
      (21186564592423706143278091830635583565820555154639076565530071645065129645092477851415042117757724561845702667231, 0),
      (59429047309515774029795986642405268937572142802171124751025373768095389324151631625632155995790267959053733801043, 63637137245475944110110590490513124412765063265816598461306400007805379580045414365625246934523142130570557966270),
      (15708232929232460437565990038577923706779780674148896132982302140757641069208432654023586943097555958727997142966, 0),
      (58213016916050154579554083065586755826498359759086203053598958189316537179778970783669660538587547164053363865419, 34684133275854556111825597202722075401805245850630259434205159941426917155140953737970847154367686246661915009035),
      (8381685687511236861675099977222777791383491801636547906590495796481261268223553547044436340409757740583800650134, 0),
      (24210716482336002536157944769107656831154296433868570421919182824797523204661987818147753485054421392633507064875, 12554536456235816139692280549328502338032863180556940215049414334375130239416854759583947224174965385306474434765),
      (23303377763984691451388272984573186601224213211337697865025262760206959434393899389231890631264967294447195140275, 0),
      (29337609939852733860596707972071372128284684731702065194191991399395796245425026774219221740929213080078064155583, 0),
      (24148741432883314743930142705338492918877216830885432866605269212861565075302184331618582722438058477554776197728, 0),
      (57588989688173736584353790168652980880463534729682204438599974892450936057274304241041742507573620207816454479799, 36596575314371543693507689541827073274314360088365905025644202058310922575061194688129588202710021453349508612917),
      (69782278813929903230128522710290374717180124110672595693607611013462737905329650103648538347898553453800112182096, 0),
      (66611537651691444728868413771462387609827085589740806419272070886155164904779089740098672413812052699008822815406, 68630283751951744679279175140685686189330346302300758852830478094662296177273819347491415436239340898909834051768),
      (6661189245248434824707841451439534909703720004151511677220530829780684053315510938047614541911509818988568405570, 68991386431139290322637806287674601530037171301992834314687909066191500368390877572526826656644038001505803884016),
      (3363721582803140452350000128551005287164146626554769108843180420870857657858833260400121169008257241938082725274, 21710071156232311496914031182354898793223859555960439749266453833201905087215079186607425060209405354599759169974),
      (41439973950701427112833573164279727593291899706166988425922103818055756560647114548467782875405538545422396055295, 0),
      (40283618574380391117868211947613452249432165020277949843879007484144832591862079737884101061437652107206697950044, 55353608467076890341788276436990719731390370383551308899341811906341492447478316723103096698708176882696185848725),
      (44633299512263822255847393829762076535407030075386650797779603352424112550943354101703063393351095414015431036124, 36222374415606626410019467684807822522716490900456766998359002155464608451577126982533431377079121523619130064616),
      (18378702387387988635985825318604463662566609319784987490167551285200170304640943382707436218687549575811101961953, 21222925501277176825128260150057335825560965078357278872520855779435534192645877287401233305845594877866490359656),
      (57335747907466516466299523080697145947385813485242755478571115691060040246068847007300084620475064570377284666670, 55127092713797375040847701456163412691550783310008819745172683721332359247173198844961787115697808104759559851946),
      (14747453946076373117641929687607937728881608827809771200445497449330665721067254191973774392888682749900723825789, 27020503985856704306377759190007729314036141596258522440468280748188249393372636311214289633144814516521557577615),
      (30528707765306826134219273374514471123836960112070972999584046155172120756451413170766293424085198019806938894203, 0),
      (30451768289823063865589027949246845398164560457699495443046641185895449432062489793214806974638466469094369264186, 0),
      (29228601695259447105754272381158752945774938937369713837553106219580878666541136703664038296826062277430130420941, 0),
      (17423831502028379473877356422808183442026389908943652177402757567934142343622515638840731630158008263003030645170, 1784710460132103700944516035976169688422140664288171567917691754710931874097877936867928192068010005149371835552),
      (27599227880797189434891506553267522169101290855820958655795216863977797184576046301365433866055363945228142131203, 0),
      (11325547807420812930849715381770944748989966134921720402819165198645946428558088313624397659435433919345093797544, 0),
      (20750926353141061933347800942950997325412406415838587792895753928116923116549161427355749902169789209977156311042, 0),
      (30771362450280442440295940944871541060048663830002594223210413827262985637514118282794406536343185741822602532173, 0),
      (30759313380249720767354642544020283816432103802669042770586763389584363707599005681852118082570373473367774269231, 68651821851703481309193492377347317812049503662287659261674960018770657229629021917338291597347491924656699213068),
      (66213989913914601489411918415261882501694687671953335347570685901814128712304529769154658426982520354605736104734, 0),
      (43331717079237963820830776607805114052364688034867067788460561015589204200700146515499770784367523811823802424890, 15715383225329155143607854739694256151200812923652135015843555149935445909891561600514979034343558466885679313381),
      (26857419217753609618543010523197205244419014638049352843101442985470607956161048794021846971130097042492019477656, 14077458400996288365410815258847394473354442943683845717941820496232578840212001576508409455976910787029876213666),
      (71494349133016548531597280143561640030028084594610784669661265877150075560106540059209524500301949516189155003207, 0),
      (1358979695613425699452298054200821939289257357848164133733355281673493096350334910627248719399688877791734700819, 33367400620404565937760099545451534855097319784729915168067502498751832363403226788060484035356435148317752630788),
      (63422302840368055963960141059066448048997229175644280887940042301505769221891564038819847060734450420945558903755, 0),
      (45614280618622832952330529309632835901401641082509496655730879034693809320005928904426449163586281675033431368074, 0),
      (21873380042290767896332012819963237589350327136713198555496272877835480956464200735215358706236534060440411081329, 52552375066030932388356937778405809873030111571943423669096014183963239702873018938681906194601335494740972013093),
      (67729431460012006144667411155297850077097148668724662393401636743942143435466758564565353856557097098504976900536, 51115422408036881922602443680169455526111634131481760055389306793733241454704083421418531304117403617074617826589),
      (7088570949978868678398612550161072323176325979949096795807982123811932072080228014852822198568960016426306863858, 0),
      (67934261721959111433932448213196862217302583960706319626781702903174682478214223339511324696927412893330528121923, 21541273793679930543275819875373260110543808372999478017002376223777046319035918921837567606092786285061539256258),
      (60539308907678064413138709193551484247778737448529066837659434303585146577460128431907845337472696168680166047481, 0),
      (9952653147786599333750915638145283493268546010455476413578530032897514388180437111719537264955147408478384040318, 0),
      (13429057526486117577897317254510729512893091851994169078445374555483865187240624400840948968190010684542284889339, 0),
      (68573822805993338778380751696335868619908511804020819681383928642156464611915424047068948161435085295189513734556, 0),
      (56576662476778740605800629248358998643806720842905305928282541870547555009163124403654970183597948841102452031888, 0),
      (16522240239223379292283315713637671802770283783716322777457446227128970640048455204284665180974375624799158708904, 0),
      (26975650507692448567361040357518069730141441490000347558289217872882530179484595005566728686399484563537282325946, 31430527877809803643855484457808742319247311586293394786376898941221043774000629444609043473455413191121510981897),
      (20918608311361240303033199099530939473219501293805706255208600825335746631995695466120264472249531982784199885426, 0),
      (51309550732294270655982748169713110115948626022371109020632557062215910369950863460501274947597097291039983558905, 61316898490162057523479414374049643596764233752388396480433012717825208189176131279979866909078747550074249407004),
      (28437084170910345442094823767296938039981729333499677451647869877548926658684085614847199773826734629177371477464, 27474586521244792943923524744241431932402383861692723411173709383928848503231920240444685141923916490769246731229),
      (41637580765099363379421925538078569654422062121081873268952022147501069042878491201604435826787084243374544190250, 1554493474343864838654627221063487594226574721094451756066348809478965331863916490569227655499349903492937657510),
      (32644061936779339348288138717623820956896655511651463070645738875878505929653523493953037274672683775053433805307, 0),
      (52827574139574572291418087794740341623287948067235706066486223672873487881464796673398240071989738596887779939402, 44906791178530605662999509621688923860019130307968305423432168089790572447033586764731849059519455631876638954559),
      (38498687081998647371874315439808737126276404247411528846349372200135504003721540173969887475077118067861483270949, 58260633625273160947833078076661339926672712559690767354037821535405946962142291980252663864250754250013851855570),
      (19597469739819323020386821057433335295120609897656648595606776263719055522171679583169701461772132114555696783665, 0),
      (39873403471016008461728003566477532898665016243765524093285934590989835350609010121779913306696022933954898502152, 47496577893670943586352137209377336390242124490185275794568534080657611409792421594523060404047179848836916924323),
      (59762174135902128865533825979652878261794666475361953071269302742994152468465722577350739995305537224266436395937, 0),
      (38007225669138782509515185135240968076380588813235443656853561774619313390024392730747423594766095172454674236566, 19569361294988090345837409428829237021314824675658153788028087837629549355597108125662538261028538113605606996669),
      (5917684258635006614732608557359424443298014497948165034561642766650270282538517079417236463545262943436170058330, 56601021902778467514631394734283645587006572725947211583264992710149661848918478417906964937291142953638001892290),
      (54019639322743156223099659569982247359474247520542360157874384234115185235024151194476368026784169050037204782420, 0),
      (2522536003381289781889610185218299734050745587167153494248110967741084542263959409008980366540936640275210927791, 10097831571523164248493813952837324245688772958593697995502436664110142891026256331100426052019730619459516871940),
      (70912839151408420825153211213040501413326428221184171584259979594058094834495016019494497646119825808192958980087, 52937803567602909584436135236026493554368788990139956372275790315811708474594748376772107524121787504415341517837),
      (39809195443439032607440427108772237219526805417925093812897780555743491350064208332031443945056313679575335788123, 25067996663131626982652749847530275296696103016694260862856748073336291307542817332261445555980511088682639289283),
      (22313152471099591240681863527610424108801894474332852835660822385474109356796581214547589794468609161888800095435, 0),
      (38129989312270229549828167772214223216071239025342046269535121713599104896195434897322391005855175808270391120226, 0),
      (36402485109717950272541731588471302728525003145082995262038266522598732058874092737288116627948112586460236303677, 32461882131881441252770803611446291285750193790157026460043679401701499914615781687200109737781547022614804486657),
      (24002514103613295065973036577073403571236231641134588200419920724888827057667029453996680948323250400896150879718, 0),
      (53742197225310906440063127463772435864013163554989089849058423521910848778411427313988572666626000437425319963640, 8095335147293671216097493023659447636759464263060360575784364835557562976615735715307103616032844978016800355077),
      (69652591685328275917123158153103503445585094619028327934812167678473030980441181136112891104215766694986251108195, 0),
      (22586361254982264959077243072691525833548001728073385814314872821427907855461816771752201120771218129635890830539, 0),
      (28443609573118278381816794454238057383971634445192996372726357658871394324768371363978624341922327296935906663632, 30257861520990491985075807011849262556894840001250329212305552283763603384264179755366985690185807699422086265606),
      (21285306998851944650283332451754169445976494689197993310617924145467577480388184026597883631134873944725239184321, 0),
      (45154244960787929132574462968577284151831935325030121073444997690735424779940796442877700497114813236411574561002, 0),
      (11280022054447229632189149063696524694645662391354521336168355805469867340541223120819537490240566522706119197655, 64245106524129699110384658111786678255669002703335467237376449220850236363093749832167925239673453304692720948905),
      (36352770493060104269517916929158030131434751870208515165501818921084759288568591256942368010903259471286900160059, 65506862562182166674410714064184381010773900808922504757319641102065439029311469196175907042163451188278574172434),
      (9064923727559314509567675123373465682110858310182456950378780277610624078949545187681776180873478375200164940659, 33901474943215978967158729428357276341808190939029501178408176706705854065799987464077828107439505581821215547736),
      (1752255165956849249548606791989050751653690561193734879850169069223276222994801750111912631482953043971952912018, 0),
      (4563200513056285516241779614466247351063616799503383087431220564080052973395543739510909979896529256681789180820, 0),
      (43981550013886697356579715430007746905996228490905560363933305066225716338063183695609932755483672003166907501211, 0),
      (545383808112013750347116594913499945532944179282401396841649544720010756165132194307302056018697765499354050874, 2688887265913026898648879318162150769488729531522536497175925821561722645772459624857741658204136914856097683131),
      (65309540742103305322326780083047403816761151686561741280773455805885717064854081781349147197741921669384827220316, 0),
      (6569890998394107557094678176814047241792295243364246241801138136185821436929556866074614753948555089198198719768, 0),
      (60305144970965653558954274592831454784227482301434956810026656499423357589431343622221857873863334439154522214181, 35297636305559289497130578074583222724569500109910784333736036826528956845471163442038810363804585197403711292850),
      (63041905529524528658909144064553836828159859177125530231030575834752358146194519319570383881372333703621768149115, 20472763942171726745010302805027183515489188440791633693802944905282962425242644368574575906695567655080184351567),
      (1327580100985479631602808720192721358574254756997067039752254810422185239930214625791679848359595268209072818114, 18615522433374966288484402530926379770565243794614277592727406698087618438212018573089599325332079067157707080705),
      (70099783890093821492669038834069353436695271942553112142921389278123725726951480525178735165353578654736083317352, 0),
      (66740211625546073297425583460383427085836461299127477060204021732940599003940033784868429529676114946096038222213, 21109542211536079048308172538942713777052092290449439297905134179995384785742485137959160568064081627375954723822),
      (28115485716623010202580503811841525076393353996700967141520650436788003483979445966550178021236995708601290311986, 54960159708699788949174834350778492432562382802686809515304802966682694466131641921575199634043444633039408512268),
      (20385882612755466212999365433672126180992294416050397713569487373776898245015815882786253774572076654378112179188, 32449576489178720760534269845098057078708406764069175896916352059479614835234378726304841882669265959814774616165),
      (11150161378193228276081007579572976407367847501115541504704664315145099954285384102655013771598074505710221767550, 62568822878375716058412469507983797835247227277827168832263786489078263902833037717459055532148371248829953612853),
      (34500132752378619533481166834142342004156426306297970328291041255486587787580963616271858288416856822961218043179, 1517841666055125470741905406409855978169914875348863415098111398939968822868707512367055828796938870679510360360),
      (50076651138904506638746773900705599950730249094348274298187260205206601449061608171743415707368651148080430410785, 26786544309922216874098567938952842547820555895266700282825443481353400889225983595728143047945726969406098794427),
      (602411426601815535405652056466801857287266671369257913247053923718724414479598654909423017012511459127819638092, 32884305305748777674358097060559639913562872160288692600849691261864552072876099666068584606096507197582543474952),
      (28570379351985093859197741279310567015279370157397134530059271793392529240435599201027711377728079475765915784022, 35949612228285547845660616133309562557213296152274826750946881186201699059990365266107227103193909191454939815488),
      (22739014230513008316562296596143585609155473360114724206287159121702213754278580503551661602638395135732403582190, 45664203936554630380318614548599215171743204265755420105777318683581728304917113468124383019238173674701264059008),
      (64666030643660156705993092891178161722711216402085138209478045820955559473818224681015578476414380101661002580400, 0),
      (19617591720747762646203712816701055717075563123404522106348135236417500486340602649977027340428515651367557313487, 2139089328322419130921227156847751368043192378207520905642097339353792323571523893957242574285648752838984810274),
      (29989065266767140467753098688987661933543489555518150751392295190904393866055373990584110681007095442246914219725, 40935506265459288818152562699028614964507598652559220229845888252758452129387170961925100416796821524300395727082),
      (38374822021966117258434208567039378679339161375859543302988458788598976403246065915536973823074712001431352738462, 31054604986182589512475182071542023397079290129049698056132689200427136979858362433282999258211585402245788394190),
      (4617882240463087692663824539098298000114019894077247029129778884751686340690470162960029434038078985589664530470, 49942551401130285525875977646928219879366094574694263997380437807659318937221450546013679499745309866159372941658),
      (29377671008075486775657461322286114115518836114771683653143947778330121372570788244335718788262862770912586273808, 0),
      (12335549005183035023213022859591310177561755685084648331085567210761287239987644348884262822809602775121955488470, 0),
      (13444458247615358788471946502174491415075381311882203761656366696865118455485864889285544390431824426380279190697, 0),
      (13793212031998372187222062441538055874343676615645223257817887920163683601235532363778340012929141082709894720336, 0),
      (65103310437376228076538275180796675224750596511903422485540084378898267585358664377574504733121914105318146521150, 0),
      (62422191798100664204999811195288283627735405310129937653058292652240871959461834574632578395151921201840130336951, 55931206785039265422998565444192435081966229901052540482651197223543448126048212973160790567214028616750350522450),
      (67351595298480693011674305699841982228547283243999104269355196334680911842559619471617922147723697395891295840890, 24171362114140061345793263501261209110537837168823284210491587868002980640793989015233564681972687767187965323619),
      (68834382432344357190313372543881778322852154926612703169203668064602992589844273887557602482000970712801235285406, 0),
      (58462972282288457061482822733507020983467064395039302105914742687514787704814677459897934817966331660906833575131, 0),
      (42414786836619035917917995808898943888349741427223900974097049150014872346363653989809870555643903118793071216339, 0),
      (3288169718504090000563796633891719387705752420431650353329660311104444171051970541176822828465972231393745474588, 0),
      (58328202775437981742970503510814794091889924514859441526589316194165757695784124972582130022777230165962579711975, 33245955995641606906208232197708559565383071629844415620426236154109578656964635883364179996187063091507684878058),
      (68194016069109973888490661079532681684637599872630996627144845388259725282957898823625866878468915870546590802983, 47252105650073548712324654151569501217091876268984076953978953924491400855709450182535922254179733608220722969110),
      (1020015557446413316166793968635070177444366520384599773045760023113017798109971550366638906379244323823601418210, 47101227539944098447204070551411051524400702232764982528619465012621971767937888074323397262197644827418641147203),
      (19986976960594486700139607582096969423866575646559459059864329857893813957591971731112422754267681548234446013567, 68898586422191398710822417272194370861301132108852716489725753348158711013510441537979437920828774452448787658494),
      (8446612656146223060181362407792752611667680666513209204056050162078440183967091948966763140496956394420507501442, 0),
      (11569381442331987426058857345323743588914335536443409922637214508098546358481219160834051441485170522680085394402, 0),
      (43723878208299934109179126009065324172931385401831339402390654486591455330944839204154781326969470860434517971674, 40308757244981653203847053550378974537511307502785438526128788210850191917900370849108728170141294311549499015827),
      (47234971821509057927545196123023307213741950508282090230343808308311961387219220831473321947014366133719885573467, 0),
      (38822454529286488394731369963976287160657834425231408655039158236453874027588175646573012117259696640802015770962, 0),
      (40648887351736644241299505285172400027475788997260715510617758619344868204951774476958752647257532909098151445546, 61619471303973366110655055243755186448784089376284067301106237674351204695505320412745520806608035455200937160574),
      (28789191774693452993364953668190013138747072302526673024554855483157479306961455897881958543722560450325996120587, 41745805657615326791656831839102605374033460019466380647868921703017123221496710875898433856030028290714104645179),
      (5393646111978934965647123621279243476712493270473623477829374348779916803433246145683654322275744198183687016120, 0),
      (60284047985571127236108488397239148070766535130767510974705434846699981365410072234175887064129143960790374479381, 0),
      (38288456992479390523583636134594924131573585728104971379008981135138420616060298867159485677443007683173799753574, 0),
      (18126580357517179904726321582398956763595889415838702433134604417816739330909674837258925923479122979665962770618, 28790967045914681886887621686176381195543261447415948930162042843134063020539495992223472918618163528290852585557),
      (43035745790485030799540019779238243532723608594517424792743347460707948849958743862941702957151901676693246558049, 0),
      (4043187781718305317327403434864157218832040649351597016623590976398448361342988294499880271962464507893145599928, 3319146784389521220681609738205826842358995431155198600145957335578805804934273140665724413120841515046494219512),
      (64035487479164394260190297398606958633192939402376217066958589678652738021964300274652363395181917165395026346950, 0),
      (31921662749406597125191719209752026203476613048246024077698812993762644778001506131116644274914930327598115236253, 52687896534387184563508491632267994580397353941247558148541030058336617671441491468107212008423158220002203445037),
      (50965562443230889467740996125199745637678559202266114686234023704276082135187250959512169804864028345430634945074, 43366681950143159288799903329731660030549771128439885322527171132562754212788345393552493959890973763682647473295),
      (65005219461531852036002520468487643745113727382148597327720753418344832991501666612990741986919193852345244153800, 0),
      (21438575850194671732657134186438769383060561171952338440645331349653743604251658205178485160921166003957917998939, 0),
      (12321515592800084396641719939587801415305337031614994578039995031310632948110010268160638475385242595899596227249, 61872158650083156108523796915034945643368505788607265981558642491325787859619208508359700051840939727946671640124),
      (71193647160846618658692647531833088716676783888520894546956900869502235181068825657466361660280194843994381004084, 15243363048045102307153654318665742267319659406212841907924658529112477596867451436913802798141763394152208520162),
      (22202984696380811931755069974649870425355227177876681967371801239639660967289350943294066961623166183696698878504, 0),
      (65112960371262122286862211078315495249235724742853398079479699019960699526140928373563208226320565692570448940499, 0),
      (41716388508891624950173346243448274361464224076236815374301633613234715643871617375239674204353972409547615208735, 23586040835751042966215260790111251346955258485543902088554218380706568431790409815336129089224781456238572806074),
      (15072742183343017036005548874866389994518336742722111404006636746736043294618859060849752801563370083494261014353, 0),
      (38832962944411816051376411801888650756407182586147972543319584549769718246521852950092298154213799411603509315264, 53786524602158855632101608838662501004137372849262591434782641101412811176248508992228319140563355122301620419531),
      (3088219699190841641299616741195276195960770010521982821214475079879362978979839191281166602130234114689820369612, 65479198631138695954369274296580649593086801294868069926223446985507563299824816586974372398047533424111309590797),
      (32608413056311986086280553742533962996656896271121531597267517321852001422583690843232003321150458425089107261149, 0),
      (53662547416772520126004617068493063639542197769638237431378489971201290272191383851514512414298471534979223768529, 0),
      (42586872881369819322523976287556075041307660006596999216388499053708779609382935115436589204766625642301936445666, 0),
      (37457005274471914097398090625399398503957845159923500394676600487655268131435704061498256219356401477399718621285, 0),
      (60832182017043100562484085927356233868872854143131585414060673140596223598938170024067395208722595679071858183990, 0),
      (56688619832729780049014902175392828170572188778968938690244332892975841376441289712446071946042534327792106008723, 0),
      (2785858539838432335470284955586992294524562252730881677504975381597785707768965763660230924247990211604550074509, 0),
      (15090380590232144799118688314692777095118866348542160327496570262819174510061010691812396168256492768289297574450, 53498076807627354665866136267097361471574842859547792255990230941511821137326259901579567124962324356373129275764),
      (52180329027216405090304219303583429839017213338636959052586231621289345318188264419385577092251324533423609676507, 0),
      (34429347537667754797208181199549813300493773603177974810234307364341225336456168296678646696416960097481632289311, 0),
      (4508099189119276494442069234540349669075679811771639958184388338019732894947282183013978478459179582698884364097, 0),
      (68093572293873486500530439179550414909952372981644673982895917986062186185181003994553160121927715942656337142220, 59996088806534843213551743340882285975580230510009416714372405690328443620062199077129884198183812807866041726838),
      (2658848327668174119275054516436409508678432773532665320883073857750800419956147236071098829134199783313281226668, 0),
      (42982601723811302760893243120805837981110654669269447742383986935745233019953502245914636758338452539359709616934, 30887392482539969204812470327624800357336631004103743367175056272324925328739503594315823292528128724770414885815),
      (50319871265366215134627048756714022554491870709218037930882877078584415558496002595432381324455257609492270972900, 5770666892979141205367623869866690245710651911094047743561786204051952275625540078511733518940562049213204797341),
      (1198091454482830812974250860100583198565788770823204728391817115563569643650319743649682696100839286300018893124, 45563068717241045031053290310648358068445937008620492749223960861017791840774407167571905592487451458037623422238),
      (6016120031105122270807028894102423462303203631954556363265858884832006529677791524675068905538454893760222080366, 10767223584081121204775995638465062232912232060100791731517915871973880980299416195123159281366575117923848204518),
      (13500880697271656122875496219003155774620127219779264770822501076700036915322520239431865630173098061669115420297, 0),
      (59600916805752615011277978003651682880615091683589372657820872679473248352066195028320865650682806425571794610387, 0),
      (28973154924616122802012609789450460565243382442722404143010041364601109627402990436053031185421871968632640604333, 0),
      (24105184885606659335184723090744435308544005093352453475803126670258295209978585535218263194496990322977894064281, 0),
      (57674502384198556183840541782165788378622367528471864785498216000536446387483009482738330896244199929652168071610, 14499651723697226999973892634870535010645608421054145381468238815795646305569899459935549431586035432482779907648),
      (53134904456368534651698275818959798388047434819056303620827645300728812735284591328481500039277316565195359192648, 0),
      (4654905827951974950020927947318941911766776297575035369532867337821160841942705482784521501473142550859599515073, 41564028008825052068476263858169113860833395131527191760343083093764462964366886913406288673309382540708430475077),
      (45303047760064740480933086138541352726288059374354863045984698007616778311225003817126378897224931170880317354467, 32329010468606043469938410891008155509171093673092758278181225397750206861006548336121850138552941047466923167359),
      (37010486839716778154755885063515336505168172374620764471272949012195561021402840166465279882014155514601502405295, 43350329808903299727255906844688247202801632045312782303885627214450239217214302446699866840468477963277070039008),
      (9187385069854591064631893003571482023604011857386817725278959015337272413649306425246392756134395966410541455327, 52902604106185442673684809047152062021590068845096671963891941115256267405904059440286253130692345132566667036265),
      (62026000033251952300172704325421805081123716052517105577124927358252926306761544917800844939006619874539444522843, 69889359647187201841271993154838680495153851649486703758017111791377196131977885648684625654643120667588567858166),
      (7730137815599882580539686435317397292535303130044360674181264986494655430140859276851366890528189908097871761638, 60935534164874798125397739653048637659597556487614900336889190851124402932978560569654790396626318927716300416525),
      (37803459186847153802589830485164931254646949608583734062104166994148879403115535078284391483669292549415951601041, 41939709372095822508481509980751529130620107985651870265101599699425822943184373139802435060381196404261124097992),
      (37550358309596076845966823853180177201721139396877127345124592363418864799928836865891465720476843073491740466963, 19727649553495405299402920897463110920383601204474477065133634905273408475801658285758792747341065167560470516490),
      (12485640076040607215823308374400488317948649931003928945060403460170222700992291331629722607724397452543619768046, 0),
      (68118006242579131404186103618297542578968251145829352622815339801623120608807732557789155743108654659984166799030, 30304068660747261924953829807332106074538957922969412568098245838849605066780472927613504505873961134964840080271),
      (29850306452592304137443106953051104685469535711993759227432880818528374463419630492053746129373707898128077527658, 43647364965480753501230544410640786106304219740066489037628483325167354633120803390167360455509661457914155285855),
      (51239294509094503912878028790371822556497321934542808424847205446851870420240964004789510257350380234082810814225, 0),
      (1066042711123350468963216418717873150647963551480685138641619064613200762282683126770863368813461073231287584196, 0),
      (43548840546247299644036664417169545308310724437864524448529656237862517907433369609410937816988577962433690538739, 0),
      (20506411894125249530130514483080400209765684753830861274687282841093145382042241586650472638609376164139058815583, 0),
      (35857113863574376977656918948452505426422745067552437877912249695716259828112042715553223851849468050377508147127, 48696284408523721899639784699880817996179094311690966220502689871717082520103748744068810520210468761774674466432),
      (46859363071839868095898567637497172429823345601350763855740280193406563021082285967896787500611059073264881912605, 0),
      (48521751993920819380937878222041454380889372486248283095180166643362516862290027527753389923850303321530188769253, 0),
      (56769043829632435868447434607831451347237030403923589717048580581007934091471144626962623817686555363159134258035, 0),
      (35898893864916254741079216712897042195726909758594484011039649457431903959721623168720700706583444513047072898003, 70921471046168280050954293248670978953730048298437190955368726960816707709305874510254419240461795187369142606900),
      (63390036164873024809466651542766596015196264832166637615385133053225042756026862237624940656584137455953199693052, 0),
      (2098468263221225666590558457362389497518015419592038580816975970124991067969918678294772700643482719154936447594, 0),
      (9256097148293129250305907600756727983477691672990327767788146158185724593775904599774102452145345584239311927589, 0),
      (39480015077048683730735224826302787405741953523025979474012209408380368711478236422961897959033337664944478410637, 7766203429613272835040370155339595236050590649446995581875309777997482878087758402702842621804329291590118568914),
      (56567601969968897023942602466681542637489396592464423224554267860204555072591567161488670940601480413285614708784, 17320754592129364669615222925066742236205040231593838862692062737756307112427092080954112164421722788703194802650),
      (44718279810451378873132082934110609843773580333398577832140574248676053452970539119727044150999652873487385182955, 56541448831035488268695962401674489784003956716919669352150258026481141178697772985991065561155252905401432464060),
      (18850287851920172455750094016902694893539676451890295511276065606921806889181810052566525570313988191665225835021, 68398418989254378945376013417541350340383158279323015631986603854061399925355037125039377122930040557401882393076),
      (33173080021740171013912861435868248816011418127366899230162039654271782356521436205917891093555958740303117937480, 0),
      (69344543841344818949863657068954820347390535484541143173682050790967863001203986787672901359525488433114506920146, 11759586974570947579390865426062476291661571651701538408657346699096025107135522681166713177961928487089775117317),
      (17227528019280547227784859550026614825413364351401252331088790583044226848435961613545863204474070284059869912744, 28824032910916904471995932049610289213050878362752062745061714118605601005414017142913420363205396410140624532978),
      (69770949513106437762593903453155016620401851878655561312011873516139327210759756367643233105888212392824306126737, 31360013636427768219251849755734113939216918583945337924952284738411425510611065221296032832901230416301554003916),
      (7645465839413573259708690852860408800436503942257500556625033604272509432859733119439313272096966375345138579725, 36819324236842619704746804721604396807559219854331434895954850615934242493935516846536289778972254335437496556915),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem scalarOrder1046 {p : ℕ} (hp : p.Prime) (h : p ∣ cofactorA1046) :
    2264 ∣ p - 1 :=
  scalarOrderDivides scalar1046 (by decide +kernel) hp h (by decide)
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨283, prime283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem classify1046 {p : ℕ} (hp : p.Prime) (hB : cofactorB1046.Prime)
    (h : p ∣ 2 ^ 1046 + 1) :
    (p ∈ factorValues known1046 ∨ p ∣ cofactorA1046) ∨ p = cofactorB1046 := by
  have hfac : 2 ^ 1046 + 1 =
      (factorValues known1046).prod * cofactorA1046 * cofactorB1046 := by decide +kernel
  rw [hfac, hp.dvd_mul, hp.dvd_mul] at h
  exact h.imp (fun h => h.imp (prime_mem_factors hp known1046) id)
    ((Nat.prime_dvd_prime_iff_eq hp hB).mp)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem modEight1046 {p : ℕ} (hp : p.Prime) (hpbig : 73 < p)
    (h : p ∈ factorValues known1046 ∨ p ∣ cofactorA1046) : p % 8 = 1 := by
  rcases h with hknown | hlarge
  · have checked : ∀ t ∈ factorValues known1046, 73 < t → t % 8 = 1 := by decide +kernel
    exact checked p hknown hpbig
  · have hd := (by decide : 8 ∣ 2264).trans (scalarOrder1046 hp hlarge)
    have hpPos := hp.pos
    omega

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem rejectMixed1046 {p n : ℕ} (hp : p.Prime) (hpbig : 73 < p)
    (h : p ∈ factorValues known1046 ∨ p ∣ cofactorA1046)
    (he : p * cofactorB1046 = 4 + n ^ 2) : False := by
  rcases h with hknown | hlarge
  · have checked : ∀ t ∈ factorValues known1046, 73 < t →
        (t * cofactorB1046 - 4).sqrt ^ 2 ≠ t * cofactorB1046 - 4 := by decide +kernel
    have hno := checked p hknown hpbig
    rw [show p * cofactorB1046 - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
    exact hno rfl
  · have hd := (by decide : 283 ∣ 2264).trans (scalarOrder1046 hp hlarge)
    have hp283 : p ≡ 1 [MOD 283] := ((Nat.modEq_iff_dvd' hp.pos).2 hd).symm
    have hprod : p * cofactorB1046 ≡ cofactorB1046 [MOD 283] := by
      simpa only [one_mul] using hp283.mul_right cofactorB1046
    rw [he] at hprod
    have noRoot : ∀ i : Fin 283, ¬ (4 + i.val ^ 2 ≡ cofactorB1046 [MOD 283]) := by
      decide +kernel
    exact noRoot ⟨n % 283, Nat.mod_lt _ (by decide)⟩
      (((Nat.ModEq.refl 4).add ((Nat.mod_modEq n 283).pow 2)).trans hprod)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- At 1046, the primality of the second cofactor closes the divisor search. -/
private theorem exclude1046 (hB : cofactorB1046.Prime) {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 1046 + 1) (hqd : q ∣ 2 ^ 1046 + 1)
    (hpbig : 73 < p) (hqbig : 73 < q) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rcases classify1046 hp hB hpd with ha | rfl <;> rcases classify1046 hq hB hqd with hb | rfl
  · rw [Nat.mul_mod, modEight1046 hp hpbig ha, modEight1046 hq hqbig hb] at h8
    exact (by decide : (1 * 1 : ℕ) % 8 ≠ 5) h8
  · exact rejectMixed1046 hp hpbig ha he
  · exact rejectMixed1046 hq hqbig hb (by rwa [Nat.mul_comm])
  · exact (by decide +kernel : (cofactorB1046 * cofactorB1046) % 8 ≠ 5) h8



set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- No candidate prime pair produces an odd square plus four at exponent 1046. -/
theorem no_divisor_search_pair_1046 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 1046 + 1) (hqd : q ∣ 2 ^ 1046 + 1)
    (hpbig : 73 < p) (hqbig : 73 < q) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 :=
  exclude1046 cofactorB1046_prime hp hq hpd hqd hpbig hqbig hn

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A candidate with least common exponent 1046 is excluded. -/
theorem no_divisor_search_pair_least_common_exponent_1046 {p q k n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1)
    (hd : leastCommonExponent p q = 1046) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  obtain ⟨_, _, hpd, hqd⟩ := leastCommonExponent_reduction (by omega : 2 < p) hpk hqk
  rw [hd] at hpd hqd
  exact no_divisor_search_pair_1046 hp hq hpd hqd hpbig (by omega) hn

end MO239499.At1046

/-!
# MO 239499 divisor search at least common exponent 1082

The residue conditions give 1082 as the first admissible exponent above 1046.
A verified prime factorization of `2 ^ 1082 + 1` and a finite square check
exclude this exponent.
-/

namespace MO239499.At1082

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- The divisibility conditions exclude all exponents strictly between 1046 and 1082. -/
theorem least_exponent_ge_1082 {d n : ℕ}
    (lo : 1046 < d) (hfour : d % 4 = 2) (hdiv : 2 * d ∣ n ^ 2 + 3) :
    1082 ≤ d := by
  by_contra h
  obtain ⟨hnine, hprime⟩ := exponent_divisibility_constraints hdiv
  have candidates : d = 1050 ∨ d = 1054 ∨ d = 1058 ∨ d = 1062 ∨
      d = 1066 ∨ d = 1070 ∨ d = 1074 ∨ d = 1078 := by omega
  rcases candidates with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : (5 : ℕ) % 3 ≠ 1) (hprime 5 (by norm_num) (by decide) (by decide))
  · exact (by decide : (17 : ℕ) % 3 ≠ 1) (hprime 17 (by norm_num) (by decide) (by decide))
  · exact (by decide : (23 : ℕ) % 3 ≠ 1) (hprime 23 (by norm_num) (by decide) (by decide))
  · exact hnine (by decide)
  · exact (by decide : (41 : ℕ) % 3 ≠ 1) (hprime 41 (by norm_num) (by decide) (by decide))
  · exact (by decide : (5 : ℕ) % 3 ≠ 1) (hprime 5 (by norm_num) (by decide) (by decide))
  · exact (by decide : (179 : ℕ) % 3 ≠ 1) (hprime 179 (by norm_num) (by decide) (by decide))
  · exact (by decide : (11 : ℕ) % 3 ≠ 1) (hprime 11 (by norm_num) (by decide) (by decide))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- 1082 is the first exponent above 1046 satisfying the residue conditions. -/
theorem first_admissible_exponent_above_1046 :
    IsLeast {d : ℕ | 1046 < d ∧ d % 4 = 2 ∧
      ∃ n : ℕ, n % 2 = 1 ∧ 2 * d ∣ n ^ 2 + 3} 1082 := by
  refine ⟨⟨by decide, by decide, 259, by decide, by decide⟩, ?_⟩
  rintro d ⟨lo, hfour, n, _, hdiv⟩
  exact least_exponent_ge_1082 lo hfour hdiv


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

/- Lucas witnesses and elliptic-curve witnesses certify the factors below. -/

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
private theorem prime53 : Nat.Prime 53 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime59 : Nat.Prime 59 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime71 : Nat.Prime 71 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime83 : Nat.Prime 83 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime107 : Nat.Prime 107 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime113 : Nat.Prime 113 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime127 : Nat.Prime 127 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime137 : Nat.Prime 137 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime163 : Nat.Prime 163 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime173 : Nat.Prime 173 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime233 : Nat.Prime 233 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime271 : Nat.Prime 271 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime281 : Nat.Prime 281 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime293 : Nat.Prime 293 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime337 : Nat.Prime 337 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime349 : Nat.Prime 349 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime521 : Nat.Prime 521 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime541 : Nat.Prime 541 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime563 : Nat.Prime 563 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime569 : Nat.Prime 569 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime647 : Nat.Prime 647 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime743 : Nat.Prime 743 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime761 : Nat.Prime 761 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime839 : Nat.Prime 839 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime887 : Nat.Prime 887 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime997 : Nat.Prime 997 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1297 : Nat.Prime 1297 :=
  primeOfLucas 1297 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1601 : Nat.Prime 1601 :=
  primeOfLucas 1601 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3121 : Nat.Prime 3121 :=
  primeOfLucas 3121 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3491 : Nat.Prime 3491 :=
  primeOfLucas 3491 2
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨349, prime349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3617 : Nat.Prime 3617 :=
  primeOfLucas 3617 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨113, prime113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4159 : Nat.Prime 4159 :=
  primeOfLucas 4159 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4447 : Nat.Prime 4447 :=
  primeOfLucas 4447 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime12037 : Nat.Prime 12037 :=
  primeOfLucas 12037 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨17, prime17⟩,
    ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime15377 : Nat.Prime 15377 :=
  primeOfLucas 15377 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨31, prime31⟩,
    ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime17789 : Nat.Prime 17789 :=
  primeOfLucas 17789 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨4447, prime4447⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime31963 : Nat.Prime 31963 :=
  primeOfLucas 31963 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨761, prime761⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime41681 : Nat.Prime 41681 :=
  primeOfLucas 41681 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨521, prime521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime53327 : Nat.Prime 53327 :=
  primeOfLucas 53327 5
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨13, prime13⟩,
    ⟨293, prime293⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime72223 : Nat.Prime 72223 :=
  primeOfLucas 72223 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨12037, prime12037⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime100049 : Nat.Prime 100049 :=
  primeOfLucas 100049 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨13, prime13⟩,
    ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime138007 : Nat.Prime 138007 :=
  primeOfLucas 138007 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨17, prime17⟩,
    ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime249541 : Nat.Prime 249541 :=
  primeOfLucas 249541 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨4159, prime4159⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime315949 : Nat.Prime 315949 :=
  primeOfLucas 315949 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨113, prime113⟩,
    ⟨233, prime233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime367027 : Nat.Prime 367027 :=
  primeOfLucas 367027 14
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨67, prime67⟩,
    ⟨83, prime83⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime828043 : Nat.Prime 828043 :=
  primeOfLucas 828043 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨138007, prime138007⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1258643 : Nat.Prime 1258643 :=
  primeOfLucas 1258643 2
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨11, prime11⟩,
    ⟨11, prime11⟩,
    ⟨743, prime743⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1281089 : Nat.Prime 1281089 :=
  primeOfLucas 1281089 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨37, prime37⟩,
    ⟨541, prime541⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2684893 : Nat.Prime 2684893 :=
  primeOfLucas 2684893 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨31963, prime31963⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5411033 : Nat.Prime 5411033 :=
  primeOfLucas 5411033 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨17, prime17⟩,
    ⟨3617, prime3617⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime10393693 : Nat.Prime 10393693 :=
  primeOfLucas 10393693 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨541, prime541⟩,
    ⟨1601, prime1601⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime10822067 : Nat.Prime 10822067 :=
  primeOfLucas 10822067 2
    [⟨2, prime2⟩,
    ⟨5411033, prime5411033⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime63862699 : Nat.Prime 63862699 :=
  primeOfLucas 63862699 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨29, prime29⟩,
    ⟨367027, prime367027⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime141849821 : Nat.Prime 141849821 :=
  primeOfLucas 141849821 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨19, prime19⟩,
    ⟨53327, prime53327⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime262302769 : Nat.Prime 262302769 :=
  primeOfLucas 262302769 23
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨13, prime13⟩,
    ⟨37, prime37⟩,
    ⟨541, prime541⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime427470137 : Nat.Prime 427470137 :=
  primeOfLucas 427470137 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨107, prime107⟩,
    ⟨563, prime563⟩,
    ⟨887, prime887⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1236281131 : Nat.Prime 1236281131 :=
  primeOfLucas 1236281131 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨337, prime337⟩,
    ⟨647, prime647⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8352693761 : Nat.Prime 8352693761 :=
  primeOfLucas 8352693761 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨37, prime37⟩,
    ⟨163, prime163⟩,
    ⟨541, prime541⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime17588277283 : Nat.Prime 17588277283 :=
  primeOfLucas 17588277283 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨17, prime17⟩,
    ⟨137, prime137⟩,
    ⟨1258643, prime1258643⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime76743839141 : Nat.Prime 76743839141 :=
  primeOfLucas 76743839141 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨15377, prime15377⟩,
    ⟨249541, prime249541⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime119654309587 : Nat.Prime 119654309587 :=
  primeOfLucas 119654309587 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨71, prime71⟩,
    ⟨127, prime127⟩,
    ⟨315949, prime315949⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime376279773971 : Nat.Prime 376279773971 :=
  primeOfLucas 376279773971 2
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨19, prime19⟩,
    ⟨569, prime569⟩,
    ⟨997, prime997⟩,
    ⟨3491, prime3491⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime11010437461930831 : Nat.Prime 11010437461930831 :=
  primeOfLucas 11010437461930831 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨11, prime11⟩,
    ⟨271, prime271⟩,
    ⟨17588277283, prime17588277283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime81450272433310603 : Nat.Prime 81450272433310603 :=
  primeOfLucas 81450272433310603 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨43, prime43⟩,
    ⟨839, prime839⟩,
    ⟨376279773971, prime376279773971⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime7173631228267151597 : Nat.Prime 7173631228267151597 :=
  primeOfLucas 7173631228267151597 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨19, prime19⟩,
    ⟨281, prime281⟩,
    ⟨541, prime541⟩,
    ⟨17789, prime17789⟩,
    ⟨2684893, prime2684893⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime9656436652366870237 : Nat.Prime 9656436652366870237 :=
  primeOfLucas 9656436652366870237 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨17, prime17⟩,
    ⟨31, prime31⟩,
    ⟨828043, prime828043⟩,
    ⟨141849821, prime141849821⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime719212410327043387693 : Nat.Prime 719212410327043387693 :=
  primeOfLucas 719212410327043387693 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨53, prime53⟩,
    ⟨541, prime541⟩,
    ⟨1297, prime1297⟩,
    ⟨76743839141, prime76743839141⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3906847042550239932867833269 : Nat.Prime 3906847042550239932867833269 :=
  primeOfLucas 3906847042550239932867833269 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨541, prime541⟩,
    ⟨3121, prime3121⟩,
    ⟨41681, prime41681⟩,
    ⟨10822067, prime10822067⟩,
    ⟨427470137, prime427470137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3076254063196155598800044221117 : Nat.Prime 3076254063196155598800044221117 :=
  prime_of_curve_certificate_compact (q := 9656436652366870237)
    (by decide +kernel) prime9656436652366870237 (by decide +kernel)
    0 1491046095827892594113058864906
    1978022078731919850405704326968 2097464750645157551202309398309
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime477592210575089859694965587112037 : Nat.Prime 477592210575089859694965587112037 :=
  prime_of_curve_certificate_compact (q := 81450272433310603)
    (by decide +kernel) prime81450272433310603 (by decide +kernel)
    0 143759678883120923995189728692588
    33446068511124947298298385829042 123409618780497472100496568180589
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4703562030726257921424807731395517 : Nat.Prime 4703562030726257921424807731395517 :=
  primeOfLucas 4703562030726257921424807731395517 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨71, prime71⟩,
    ⟨173, prime173⟩,
    ⟨541, prime541⟩,
    ⟨1236281131, prime1236281131⟩,
    ⟨11010437461930831, prime11010437461930831⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime58390378373526229422718951075596793 : Nat.Prime 58390378373526229422718951075596793 :=
  prime_of_curve_certificate_compact (q := 3076254063196155598800044221117)
    (by decide +kernel) prime3076254063196155598800044221117 (by decide +kernel)
    0 33753173250297615027700453007780294
    48237565386728776463007192735098501 6922124820784186198072805189325315
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime85313814198633756970175832902213497 : Nat.Prime 85313814198633756970175832902213497 :=
  primeOfLucas 85313814198633756970175832902213497 15
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨17, prime17⟩,
    ⟨541, prime541⟩,
    ⟨72223, prime72223⟩,
    ⟨100049, prime100049⟩,
    ⟨63862699, prime63862699⟩,
    ⟨119654309587, prime119654309587⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime133786950763978772239762990694073676249 : Nat.Prime 133786950763978772239762990694073676249 :=
  prime_of_curve_certificate_compact (q := 477592210575089859694965587112037)
    (by decide +kernel) prime477592210575089859694965587112037 (by decide +kernel)
    0 1
    99814227288159073812873082688121752276 69765344770258849963931812694997088333
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime471989925236341665925044527049992483486364493291 : Nat.Prime 471989925236341665925044527049992483486364493291 :=
  prime_of_curve_certificate_compact (q := 58390378373526229422718951075596793)
    (by decide +kernel) prime58390378373526229422718951075596793 (by decide +kernel)
    0 340576805105176200109456852456044783253108229356
    293300745756168345776305071763849284352384262445 227571781096861656925185241353092547443951209486
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime275308488834993014235029656920187659689180226777241 : Nat.Prime 275308488834993014235029656920187659689180226777241 :=
  prime_of_curve_certificate_with_inverses (q := 133786950763978772239762990694073676249)
    (by decide +kernel) prime133786950763978772239762990694073676249 (by decide +kernel)
    0 18626901938328199129681600197974666706452466386945
    146910385689945511544922615289498258542707791905857 41444644997382665352455281427885424997479457600171
    [
      (96304897907933382743761646827695670825603316497519, 0),
      (169994976871158828048942222151666067620152661849888, 0),
      (194370680441654752301964211644361693949027900572809, 0),
      (232235070694439510374510118871816118089587245545134, 63670718514846640137637696070665233270094858436031),
      (202886502742176961850342264568822772731139930181153, 152437766848907144689225434940015157644717213848754),
      (231129933407906737485802540210116890690575210046702, 0),
      (111020299767113658595365046780577423830993035296688, 100442900554525161388383264381223005934270594180942),
      (36475511355232963320633856290516163593978510134441, 231619457329246660456821459890899412485474156155148),
      (229969057285777806508214163539187834051062568805390, 131159964173686385427191627013216873002634548227040),
      (43673689986124842380854346552709325196641476626146, 0),
      (2316457343853385378038178833104022122724651136040, 0),
      (88604564676934029220963719603070659260601951643249, 0),
      (55097215353761590578251451588487588546745376203794, 47718127086575123152567639641668327872670389765916),
      (98417600753857326320877527187263466815863982449741, 211192437855437348417285461493076737251601673535860),
      (136080673813434044895853703025396759529395514373281, 0),
      (109074765174605568167087018963283399705080452682804, 245269877727857860407900149553972519697211186875373),
      (96493882069180923398929971999290168500042918278160, 0),
      (167453681586305593043705675911243620311049219078981, 0),
      (44125786313652337090753436579670150615370127960165, 236376447170286372165243371785508622572347922797704),
      (234283451713381731214266317266324425015000173410482, 11398089839835551557196015397963363664651307668945),
      (72749376383586125626668878715590215761162169449973, 0),
      (38508668330565225074197928502218579371857061979083, 0),
      (18335036376493684883932801311772883335593282306949, 0),
      (119529024437374856166268510747861822119536337361944, 0),
      (21423139154339983111229257152682780963284160529298, 0),
      (204736000965193571902495752005971398633787574709338, 118866130190424896135428009223692572155941273559744),
      (233905487117614911386069035565792164203717909234335, 0),
      (74799439058844751326674013745256436571255070966629, 0),
      (90399717913217045503675022694385566041744747600280, 227085730833511964592779564012298212741421388715903),
      (27565258075558025726446964462172148031296074892981, 0),
      (65726462382284600181266924468165547206822339413791, 0),
      (3150834774951651957867655265540053538265091439399, 0),
      (25195867527359333697508224948648652956017295523342, 224057677151340638315476278822740963678242490165718),
      (14220603214369132973891882034849597475383062368258, 0),
      (98294388793448117086363349111956513519444909778601, 0),
      (6654782802259513964204336666553147299707305690370, 0),
      (63930102724447607523418239342352424951167835142611, 145581704783794209589722915447421386797387859320747),
      (7449867867439371797576927213057948779961459638139, 0),
      (93019782978941453231607159334188416550190272426271, 0),
      (189096743847555096805004007875519467780770497534695, 0),
      (34011428516023800432417226206423623290364540296923, 114754572781400291246713575583893413691807232006356),
      (15962760222690397757876353484457583415442943564928, 30954759085720832161705333628222573595178267268809),
      (143010607840982153762400485396161652266346724006801, 36318230478686215194567843641535845631471353049655),
      (151804969972388990867861715415288990697840791329163, 99483646872253470161589603912693178961572124405110),
      (182854446462675101208957362980257473394399798832133, 0),
      (129857664684761496646411288876303867113324490885410, 90826683141411043759706317848410630547521717349632),
      (116988233242865665648948211489029025344205244518276, 25608276310955788605584021924068343276787913173263),
      (22846963500205355362669500226726876921137928029015, 0),
      (130367060740422582080886605460625150452874901090486, 0),
      (148213615569647132741310100445677918356050481137246, 0),
      (84764906636448482105405935494519079275929696906262, 0),
      (33065281286212880342587321834728922175514103158690, 132174676731724242885878197476533392988026137132453),
      (120119944639865048935948500607326656519842081703319, 0),
      (31403311910675890056555747323570383691615213950036, 135341368937465157735671416062138987418048824363648),
      (72318002324466816546080867058627084068290249015107, 238385626685515451096173273059372801978287431460628),
      (66731855879095443980170222637164751884919307612433, 110567199055757482607739089228218457772594251886366),
      (12970950500520900169169763497033237922275680111330, 71458447425411324175958697615659095283714154653279),
      (149142897237802869435208743610165607435275407869370, 264492259366430198346658559748824520099171126278223),
      (146129384412100466414842507670579337844330077467532, 154828649543085696881320452733786718465453595691071),
      (210101369561394684853979253202408837141548088980683, 116041341514962214986792835383312180961644088494494),
      (153398150566769224611697646124501119101464287732395, 51291000235097225804600598756657585984042296688405),
      (76949691506635034979309791635620779197766815405692, 0),
      (250939352077223575008321946426298856536015978741337, 0),
      (237176837101211629179946348950498500329241771785397, 223116931067761478477965666661299229449559218612965),
      (235060127508925646272625257988392053070517372170302, 188504276176430102774376310166491678541760447115250),
      (74877115923541519250892383344240900932168748054646, 0),
      (103179875273521304358921282927145217167256686545819, 107960800345649587311088558461383839882493655235423),
      (162726543719010176082810834151487660067713461288511, 0),
      (214782282789387073453926331090148492575597615688850, 103053451497906919054298093619494388769932662398594),
      (163247454118793610300106922405273459090006018199527, 13270341275339742750549359340662411788257900530651),
      (243965196644468621398666653280785684046240050367322, 90738435474328828080718815182451126400516187867417),
      (111942089292472011825784714647644523447181572630738, 185265917427438669630332531211548397779769035551764),
      (95808512474953876543261701017592703236848306123556, 0),
      (25918511846496663516622978137230095810478499913342, 29232146767964089351634534534185663433121584260116),
      (173665737481763330499165337749866853588778053686986, 67072108475366240189736134104574747392827133292420),
      (180775389547220114564628370068060623767372055218430, 0),
      (262377514653318163394554162874425040970427543874065, 83802273750490126220636891405686419725899931331243),
      (18159361524212897152576116531897741059461062828163, 174630966986954085534882785030223935668615593763128),
      (7808817822722397989779749407446303621499110485534, 0),
      (1864915610556088156843200008611179486119047587974, 156636703519084497787964906684472719045348415830135),
      (124637964352727101728063423796731772224017268756801, 22002527127064989428434041744159024240118073318408),
      (81660481129147750970444817789710309911428886236115, 0),
      (103060613455562824076454406465953694895498718129182, 246879320848618602202779695781802594926051012987183),
      (174960429921824964056145605195400881007048943678901, 0),
      (154981490673924658082304630446316535991457945407433, 0),
      (153020576031635651602032611197258845077828617764020, 0),
      (6635063485900620842983034425815890351434237432981, 0),
      (192345935072669004424704680032351697735019960462193, 0),
      (158509520217264383267358277975702445825588094286920, 0),
      (7271051586217774078462150805995921223515098374763, 168996669496381153140727618631065359219301986318054),
      (208527528413459088928399771726284039087460711184556, 0),
      (148033310667813690309426813534664261651824633162252, 0),
      (216777062842967678089216304984580781436050737403970, 0),
      (135670181977660497025501125482676738215697797505274, 266208645946457832571414287838906185388275350693601),
      (198985485654753123429470349238098969788521328466135, 81472940360092672275522017883336565940495254534010),
      (44619228354887256940401321189699114218068838263822, 0),
      (152784206433108135880276394189731771634631688641682, 143365315259013648736425575366383395048442330303489),
      (37244613000541458080705858818014329432797652977077, 0),
      (18881990864537492189193024138513734096335885653472, 0),
      (96939122940440257689856453151330815593361584711106, 0),
      (191989331419633464292031513378478542041793447241832, 90790276429174709260059192325783742719610756255780),
      (227322582084184738376373323002973689094070735457257, 121064430126644096548629863213265062547408329656684),
      (229693814013221898425503273199901670217908660474818, 125622891381228602183198072997125523715307497434481),
      (231069336925406047984725656330193737781841426698296, 150333469464747986343850651554103672603677721739450),
      (35611770323490466502505049810422606377672927720635, 51300769581611816214181404610017158183897638155155),
      (48277348659158994712577204392543990476878547887189, 0),
      (111272336764211166096400512465994706798969892296597, 78373067047711158484937659723399867065791963576206),
      (77739522982686573673989954705579132315746213494322, 213740843535881907693010142090015140958080888399267),
      (22155486149509238853898481787324635088305657445416, 0),
      (195078626091563935565183902935539632026139140499623, 110236361576902561863855523493104424446624170191655),
      (271478662454307897487137945002214616182427698025522, 150401068292744328573925919398260207169975525369227),
      (27696904105255896474293049009370980598880263094373, 0),
      (171435267548269487275088917712359358151036451960748, 0),
      (224984024606916036669970936426853366058972759414678, 125405433706286597086629381456748023871086109991476),
      (32923654961652517138485888219649789700330339914060, 19339980955248408035131012116169961283524375243108),
      (173142310016602817159510641998465597497119221491598, 0),
      (101932638591675000826194060503710474523813297457109, 0),
      (29811401245979251215551592989671516788439552482500, 134328292770754039547137903945486172912982215858643),
      (40679344211587145081966592560398799818966934914834, 0),
      (236749410475976171347765953382956041505240152313539, 132767661730590016317472887444981730849887525107300),
      (176125880968746895723207375666694947488896686800807, 0),
      (246917838679861205985420573382035370595784491005478, 0),
      (150640011195051249816259803971950068070272818455784, 82391080204275503366648516533051983168192116551960),
      (213401306717822890896356430124403419787544272607640, 0),
      (84935479858739348720398762568543731779587745043412, 0),
      (233742227364885171023617606823211500117933757873234, 268070230142823968593497502892401181588468405295855),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime53998160321399444864854478827138796226087104782101617897 : Nat.Prime 53998160321399444864854478827138796226087104782101617897 :=
  prime_of_curve_certificate_compact (q := 471989925236341665925044527049992483486364493291)
    (by decide +kernel) prime471989925236341665925044527049992483486364493291 (by decide +kernel)
    53998160321399444864854478827138796226087104781951089897 629407744000
    48587895971569817905913839103683325280232439007863727914 27779212670704618649523351255971411305532849664271445132
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3981005899146167924692863384021898711905312639609112214261 : Nat.Prime 3981005899146167924692863384021898711905312639609112214261 :=
  prime_of_curve_certificate_compact (q := 275308488834993014235029656920187659689180226777241)
    (by decide +kernel) prime275308488834993014235029656920187659689180226777241 (by decide +kernel)
    1 0
    1173417947043644069556226001659160182580983874805967721423 270037516904589756610920774932229297135429560760430263024
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime396083345615101754161800759860557654746070140522627657541820601083343864889 : Nat.Prime 396083345615101754161800759860557654746070140522627657541820601083343864889 :=
  prime_of_curve_certificate_compact (q := 3981005899146167924692863384021898711905312639609112214261)
    (by decide +kernel) prime3981005899146167924692863384021898711905312639609112214261 (by decide +kernel)
    382472167749876208639426595069535972307266787152669035760082283920661649680 0
    11260515637108243703431012322850082252545243820916304737070917140871836902 361754558987936164610008857100330156440658756135032734331168875073187516372
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime347582968984967361518333770204702282138640508107569248345634918877050211439808501118363 : Nat.Prime 347582968984967361518333770204702282138640508107569248345634918877050211439808501118363 :=
  prime_of_curve_certificate_compact (q := 396083345615101754161800759860557654746070140522627657541820601083343864889)
    (by decide +kernel) prime396083345615101754161800759860557654746070140522627657541820601083343864889 (by decide +kernel)
    347582968984967361518333770204702282138640508107569248345634918812048499457751405950363 6378745995050415640528904257536000
    295176376241022529134592588774059671941126001925038104702980167512070696271035049125988 152932141962953638468851900864975079467974982106695070512436069238975288030592931595239
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime813315137962641612215721817131097319972473676364680241935668640053428823831374338149000927005996493721 : Nat.Prime 813315137962641612215721817131097319972473676364680241935668640053428823831374338149000927005996493721 :=
  prime_of_curve_certificate_with_inverses (q := 347582968984967361518333770204702282138640508107569248345634918877050211439808501118363)
    (by decide +kernel) prime347582968984967361518333770204702282138640508107569248345634918877050211439808501118363 (by decide +kernel)
    813315137962641612215721817131097319972473676364680241935668640053428823831374338149000927005845965721 629407744000
    67419196434756252240613297645795170930065636936621830691404454880845855304161420537250475297316171451 536474139567028748089767001699020036609349055697413804168469537800098496765194517820417251042458680128
    [
      (691117392569936891634528852880817544951136135201777036078089876596427335307059921035692396634239649647, 0),
      (437291561153696780334643649586434640998836476168301505372934704855384287008479663686656283997065603442, 174007889090365096782940996511191076117953385597673877718264559508941627764059789353456511731064543201),
      (481814365382207504379198600204675136484744804637741596872393691040541243929635620709209409646895198270, 0),
      (258929145171198668462528336884202305405529473426078253323269545197471243083962287334033893630931752165, 480967745847599021114863353998681307574079498137953466255372082950894220004879794875507984713321842826),
      (59595819527029048210103948260217884652287133836650791861093819834704949652901487198512005864901135295, 138377193317993878707911007366234271726324144063143901780528967654464324866566648300156881670492845272),
      (535794794300111587484556392138126805415788496618542099879316880080879359786896264669377391813857321996, 0),
      (63865696211099172249471762407305280803954982359096913876393383689098648253905619555939494906750869694, 0),
      (796618293995350121291108920332882149224977348970813613973166650099681867368746357346504870875018400037, 318028220051093431836008090981266452471757265683721033680573514184991738253465744982701333635822647759),
      (407358986895216893393308711516897891231597210438097964424972729623837402197836852754620650255970252988, 674509259552022874216925504639027709668656800538642167735921446346544858287761866278664568327456472477),
      (785955143500222874170029398139625096567663687659860169259243454095290714790754359863433290540627163050, 0),
      (324117484336332691775668177997074768600565758856813860398156818661239605900675712817424721658001789939, 417587320588543360665345620170492821425632952286407678797784800345846282672321988417128777981481827136),
      (293286911829779170064846131031722070667201196150891274349277002497621987338581791214293161306459419849, 0),
      (606673209596409956951294255023629601124631426903195990437246751724065772000351957983700137147038126540, 63546159894326836068955964706484266804477318164057729958500176169236398667078731485706326870174570999),
      (593373892566280290357377084227172787302391001106187185457831651914592001157225279643995041457163798487, 143729490556303528399105374030546921954834466309020718568825725549552482022899044781866906265283494941),
      (355029038415941449883560641197219819686476878732668689746316809743147049859217160932144626484949641472, 265203268936193089616110939096264872270993750752206918489404785565084297331569603548758882678122518741),
      (734297633692586011516658076318275957311018640778221717301532800391045683475128604585216154508421820360, 2593502944980024737535456802166144311362924800643618299998051947525957935472516855440449723656696470),
      (300095690277886545886612130104847453108653126244516728669314905487259594273263778546487374433680470767, 396185653803506393728750404283855069105219906421084925598721699144203401060060437621060083132516376779),
      (297652444460003463826418541243310285168924361016223541943701401165504106061693620349421354272353967692, 0),
      (73685099107600493786310820290996239764328115936201670113992393623317275693598217915097260330873360640, 226286322204583176699017805053475475878397044015302479704531373224573633105383438715487137105992749689),
      (245910614550344098973686118458469527282935898497925112068381617139416013062888409937430648467563480432, 398389355142715471298487126634779264692379992170418024302440774803750795254398034028157308788270411492),
      (206443056677898123135309843938720360934600389003912129493967206043799267213928613823071595633293171707, 543152695395568438410466985935263549170719143793166925960077171304341903967635954993555305604713257879),
      (811947048851594328431191203502688608205595756112640731337432417503226354140253758953740791061467869342, 337418930616067429049031166026451526984228388501580940584228961044393825327516319630875865693372596155),
      (204448263441330074305600642571779047177683296035745841395322648915280818997878125873282954739843678384, 0),
      (357653858585263783256480456524788009845701224098960159915933628823454816763704075772096931706915700911, 687404303631257247873549710851759821356610269819959209129937603645173312737956464484691705244804078245),
      (131932279925339332825173646825018550834131458421724096837856968661116158880586062698145049491421913802, 0),
      (525626539003507550295813238026306860115327471135799896181719525949367420715660882685440117275203607895, 306081725768441412758661637301532699473594224829852895075349023424638104754390457401542441994678622121),
      (149265372455495333085888491841920374124172052166965346128092885271686506212018181260573685850497680013, 259073164223618557568637695733934306893775849506341600683644564166292336081725921730812792188421358574),
      (53284776371994206099589699918509221720909094384032721837516763137485062437624707580436580341039635302, 0),
      (194309391337438259900124697213028685154180188992909428278086532976948201941906722948231431416983872801, 643064812563720689193655988493812543978376475939360282467192116161830914552495940398085823582404086004),
      (129087244617889365993982369689435055148154545453019384155378759941961276593879277504515135604220830783, 454036189560502041353649435975904894136541213803472761289311806102101468357750409995634282223018755617),
      (71124780847402281726976155837270779325851197979726483434997287262987289810961720136625595662620385302, 0),
      (174817218157320725002982919952319141583410180663197159769004109591503738213735775827973765033904312264, 0),
      (795441303015230454211455611327871601196899366637656353689850100450480623784114256758261381978694279126, 96408920782935505134471210237040001771164851837356764377220882825969697133456865801708399307008862304),
      (707639643073601400070379606935738169745319754216153928976173865300436022707194652018072767281069994960, 64662658246969168155946398480374132983214314112875893763657209433536362271071274834654451718388634773),
      (55139486785778148167947521502511333971495315739894329908183975534227541149161875274540846242694619333, 0),
      (251507144328183762221859283537617433939892278996614988246620884544226972917706826338236838970472642351, 733383601262371536127070378146630739117579435576014816585865638134015798197186660401831061799035118509),
      (501498252728705896203017977584613151189635044037729214906824093755027163640763633048351441298802550, 567261637329918542476724411257608684240637524026497823698827891522644219350647571463631778855151110461),
      (199648710491110961533650099525778949114512956280949769402320015566503883093574798329965473305684840792, 521363422515301645150121884570530789895600558237207709190023368752403795322534536348677749098621907147),
      (687205887053437367742888619945119519204508789555141933299012606646713982310362139296695682846953224355, 0),
      (128050694573775930432071789263441354317270600324762992492789491382959339885137149016988248396404125003, 308369591850950161936032628662117626292471264193606540895279361108612168409353825388829643155894150237),
      (695473342159217574298611027117317348095073809953817560026956227817886614671576919831576693409047744353, 0),
      (697742740236722913801564281005098817856541570823079286037650834420605624080549077621149468709327843774, 0),
      (747200905442592703900263910231752562602390990959959883036538708191043905057273077300279330816955529377, 195387043648991055285999878084035892157643348687246765044581601866625153810178289965622914791953516681),
      (616970876711197844799274793052721143340598160579460182440520392523071416903625901218211215906549575314, 0),
      (629968963680257113612922976758019911549363790831636326406673924417305271393710893527973871373781531229, 685730643401459368569931775070510846753192128296633605996930655686308948427026971468001504298176348455),
      (210240934381896860785420138619877755225846078046417973194411528204199751964438203295745503779028179809, 0),
      (587340097895902546015766135003185397319294393966465992717638185822967470901556626890802993328681598261, 0),
      (659546566603186348380503604853376618738001734433311015331912063532147916923379797687955752261058679856, 723965031328681375415224150905900207630038662253157553869290020249294422736166733501945141011263287041),
      (474362050896995336777571550248743622560506306558299929156226605833943925296814296420318373813846634254, 0),
      (302177198910360813618415924880449018411287149854754132415537595559519613449925899750107258547653543629, 177149659378350752045302828892145250811765095550031239513208276373010996266634230291763582387860724044),
      (332901995597992098147434571066891132478264883345577458000414249073075539556547942853115687357753251226, 0),
      (420413617256460319797014255970465715981211585150892615255233359668945047723162298128139976136931285755, 580576950381508577559475679831503748884649238446730579853990462482193193873957876935701929645256625807),
      (482100197846622894625889044377922883883720748849881849473206585972988673983704552680225598866941822890, 0),
      (130088314455126834351682075739043663307957669825990646350216818474195306102295654067082452232918275730, 0),
      (432227280942487069387388916192010072427025160884496621988939719737498797424831527034713715011118440950, 0),
      (753035006835805507942047563461117832760273734559402833286033403279080307249069007946416946127894519040, 0),
      (700163511280617019291139236610905660015129641593016239238916741868332955899169638531459574801372749241, 525393085113719959287862674155654431065773285890112927893383238722946304505656538112644562756020646834),
      (282390660189601482527392173858364704585106826317875375651029512524314602988899393763742947538083431464, 0),
      (321834895796697518681626869452741673656388480027893401764140444646210621241036784384794784637781598785, 0),
      (209628735354351964212541410054268640213963361972805172234585688250563000581465191729379341308971609839, 412396558769259265236175938770236632178586083587718569337212207784484015953410769092068594545739797884),
      (567680872037126100511690712997387503249930718806280336334963977906286556510954819414774609548758256761, 0),
      (681728654353812536790982154961841596026307598548514093003026886045639700548867526694128536149422082869, 255713939858946456714845550769770327480798818459435725977462060200616082222115196239103626854413668853),
      (717800938631790292065794811080862084494071884148809255637727894927789688386547801963365917714567110695, 0),
      (536615448867204060505619245354023904439831556579075253993281305044557513720851159680903860994144725949, 0),
      (239982713060112582889549781330340481683708322702970095735296357101436638479165510258063358875507812679, 0),
      (504060090063295361994647418035784257005882348219161910322433650676855959949346230825095042446621751797, 0),
      (229331746152220867574657197093449761215588930209435388161507074995618705184172392930615371296386651991, 201278846299036659585623914981299068235963825167663504019525142518982143145059219610135693189122487780),
      (100673924675456307158704985741389571755256154227216833988090668202903427910466594618564704669508389500, 0),
      (273797561164593478540818004546890405103109719539394975411083723606933040303285762185639362349064268163, 782551645722451784484620914664121470741058402569672579960353075962133040503713571791443334276994273861),
      (84996828158604878396219445979771600993993195122841675770626759240738759037882094923925906070803514239, 216318598244440102387312894458501806559974214264265947170596817917373920344443963268849686309196936624),
      (4703363973186972993486197167194268665250436713684108313666542180243808102215224786160242422121494996, 18482529326737960309258393566378985296348120642428172403616657513419091570924038675501852709362488378),
      (67011840602540345611917165895495056225534596324820274623875739758243821366491068664745154147927195747, 0),
      (624589067025393340295776843064561310547182298200927778390978365465547533131406069868121950637203757349, 335691016833166934435436434191645160799883920570955583579244025647040091283010730825485857033794166999),
      (690920904657466930283549537225296343649247681239487895241027141469015912846250646904424083677852667482, 0),
      (368662357308109592151852238271022615126931805002864589240889467268854314340431287792529480291581424844, 0),
      (635376428457162047742874278523903326781854668479064872801759773834835749542725944260198034434592267075, 44738402165901402351198930407585138536073542046520844647524722370045744050333761207998615569289059736),
      (734381026810724205899597441635361809541793706796346570573887011524066516604206785185933044016330246685, 805455028123440606119348289706405094073534625212028808821439777025378355519932569168838812331303459824),
      (275732509442427973209190294929874678643030494709114355281612620154906287152572169888982097883103205527, 3143636173985067846626770671772792100816019237640421675541196487567742215544141305340644119448577985),
      (347320410553201210089079697249415101800865982695284041524307556368352040418998776524699572307763064648, 254714907086242679790047320608528457311311773696394734226392429714809356025726432818311500802341428799),
      (386109107299456423060067558840216328791683288943862804460561516065985711961019936991590126439182036601, 586809462367309422533829054205466178559408881505695735095796014791386931594220309300607071798540416180),
      (206014853155571003148244787162352271626031535696004145619915288133594766686352186799338627994881771072, 382244542962302996140614189745187586320350812299238112805519611278077506718255643047394665704190670177),
      (722869626356104648302848739709866184698006880248332015129172742431444673873499982914944153300948348748, 506263099798473006806395894917687557584030325351919378103468811720708256788980960034285318285744489259),
      (253737794777247894198795108949665513994601197792174548754113967829866540761229516679185601739145970334, 590772868690571670576070015575055541553006220141964408065906078751621219050071347012231254425078455530),
      (123537197861559981552902432344679898285776064181907804016907479964608036013851638611997871122728419064, 183328515190738001598627707512621437911045458372137340822487273102518987216542836067348678963197716688),
      (541214702248758064078246957357498922990025823110393235885146927219702423839555040270099007469784268713, 0),
      (644518379126784217181735210643192815762785471430831854979071671043225579751738370877601410148263359504, 624498932371595460958124855766295255982767359769528857725744505365873011694380215937019993067395382471),
      (526085361009074499875513010776901926425915794867569551956737236951730891496489542252290544790440531402, 716851969293693370585456165602370333907367335030922354813790508887387971704455986202859601476281746767),
      (89728762868358999487099075455521542510598157750934971675756609852453879874666377445062724667350426167, 808009746184971720089236913535635936514017348210392246941823803568677081987908711129660236166006152747),
      (813234187032142781439549032533316265396866712968129775962831469133654808650692145600429836712098240503, 669817765379152362823868014102470228343387766775371777167009704153588680543036288603347600395835108335),
      (15252110336160270435052635548325078923624366796337254549970747056416327564249706028333349263283126808, 0),
      (260682224280267330514696684806772412823907980487889469924827211163773566703494673860165751226832659854, 0),
      (180544338617120763610308156301786580664703621740387828607382081553457542337856743045355749728444161901, 649526993776998774199120250896922756481817497265325918310995823539164703550414746205708000513636399954),
      (26167243609318658379097700117624323438732891512112262452710508574115095315419028698028262330069665880, 67532291189342878260296339185877952035476176185290552967657253517440094397821043503550918604921717047),
      (602683722480989585461638753982699646963183963254609769100214111798992832655980793544884665277285815304, 0),
      (296100544499371241217088214861258810320618553480542901378459568048249922776373246266905591075567397304, 532584777097070787745205111234686396321858825897669081519830964991422126945027873540987550195794371386),
      (704795234536348828008291863936705674507102072038543738852782054102003156993372447990092781666776223791, 706787756516050056361536930102933615597959988114043007164723690377788199844994857267103230514423250787),
      (61394613145160861186699913774959482581405265858763651354165910570214061190146792362899693780172070577, 311383575242827415646560318335065203041364172734112507089281480635603003876858648804713069571947786989),
      (572916616487779392660534647422094653042219606951341858135706157254259911377478628153735825536653408642, 0),
      (581988484386797496000818585753861410393112174416768609295273151921755536177663949965440811485946787388, 0),
      (405186638296700297707733629525942531452532792978813987830135668219523562792581004034965480877646023382, 40956604601968872352461314787003605389925138867249932678505897424169451641959513997889943297552446526),
      (277642243849057899201505809523870799429663816982597184774106293058862210892419862577147846442688538299, 0),
      (316439745489835669847355626574057415297051695102774904079354561755121846600207262411419376543291376973, 0),
      (151895081288094900687599265192137387643752866228379101294887134117135646119316309112216471895080798766, 0),
      (687898143010999256435256661732800597336873748535951823698779400990941337011404851644964771493327461142, 808275136085950755060207484360320611859742914682080703619825538033929875143849170553932260816887893920),
      (348587938316269014358065904012514390885267346652133900795644123368586813215728578722063473386155585284, 166497750136341397755209548695500152532316099982275507612198194074660016376789516618816924556418801212),
      (72161751726189697663380969595074337694555721437213362879857804522338260881361288558826608132522393342, 0),
      (748581612984675859890610819169320936411705545395235996564947448591837241566651085860322492403003822607, 514916174307184600203475519066948045139459984185425071156743472969776042710666230842008650954415606089),
      (684125268517153547550802073639971597754667929190126705278944899180362725370240711844164402075660075635, 0),
      (611050271062938249015669563246648964728927550622972983010005759798714561017788960814976718526192909559, 0),
      (801873631728397757233216716010923729626477220558178119609350922211842372880642261540100692505252120023, 0),
      (736699749569112833301752867135093886107318273703711102475868110534154634187029702462418432536267499724, 0),
      (612920444124489290157182234574881536444579790284080734593073938131377307388082489640711932169513305214, 255063237028940268111135400660449816607992640132702011818855963736489605108921980462383359822476660715),
      (35994521246855471806660590512871285543044742809148201432565627363984250377019493381217564954310514089, 558365394730921476248935501097930260418166030249882771161002579787594914826722082107316950823822105195),
      (745613935414845117521540373746189030545772543705652502001746877714191679626906879215042337938403466024, 0),
      (328827264821562864625640472997434524551631596190899020998272616613809593924526395940411093599062072012, 470190426688529228848620724341639538681311209133155575629322014348198172825580032310339102744557330940),
      (527150057145133329314333919110640628053854577265544488064724811007441721234225139989639175622991729051, 0),
      (377884082147683585388485096719313840968228595620229347745192500363503369755460915017570952312953529994, 274068107507007904637121642686039517427324017614226075233370995588997014993705864308512866049828687959),
      (660265475421174050822148600003359310452769747526041882773027785917636335084128958571211396840183663285, 0),
      (615263745058351337703371048320143332323668772991505540295079166026789499022789270987066438311741797345, 588096394467853121982712672034925621769037294471647541501224665485979540096552447292481232662775275037),
      (664559371590959733863525039622949714982995714203801625756547281017380818594416519506309798030123224203, 658902235620963270131514159098311309933328817529560391027062052105603847902837496290864257351185869866),
      (800229923323362347157690054655859735144714705995835150851930763770085027272290065403835019413165982342, 783612864541193288565595826165035226326832301298332664121799256777126322296616013704558362308684713447),
      (711203675341008061823695350017421858286238529994617524568171930441127874437590606156465592118652833394, 0),
      (686090406886030903414119713621858659375917475709519937223335400964039434053659619032889593878165924345, 32936371575164140290358068524632788624870272808928315602062697289053603395427221576430926103282325202),
      (665832136002423708528730017060614014826217862533477896920306128700361603033700865291035750841149801494, 639756507392743219679154047102159853309077512078566039262244318904838705468947906524007329899367890168),
      (220179525129816388828148455497497332181978831083290286543294798773832850184015620043601980757392462962, 543653186550926534838961817638869725422870066893816347355677509849759093418567979629754334499340865440),
      (407985303048812175686128425778026646636138515800261385301610228970607648932147092524458282642225557118, 0),
      (283519048444899255717643098783163505223614264330415996196204658249087629552204100091766298269105784244, 232471132922926804549459522332313118260017435350294780394760666495028602231565421825360951298014231533),
      (725902080663322882837099474652598973002574182010506465593063033468225601453208087360338887863389703990, 0),
      (609456262108318797763153617087262382009844188462761786478033001041515059676298572660981107717694643935, 0),
      (801200537687227885502968505263505809120929026424967485798864876170967039135124914970876668330636984582, 503772949749296468032543216967918169230049471341763873445123538897041896672428409979512953359838113118),
      (313222650723741025742786114357447092002432289083621495399166271873247115622055481278815273910997568250, 0),
      (322260441549035007681804243271565258845499448400117053851220906196916137207483523788570166787187345119, 0),
      (746963128689962718096191620728194562348436406764778545868343855543556273572550753142359909018501375057, 611703889199017150522229429597310234312006615837906741192387962578245478237595726771073003146302831849),
      (212731566280175269471651290103005171047800364291314499472194309485026031592040020504347635787346764133, 0),
      (215376787496638992586740948186978065923441004791361450965547241062794737763368188063863959175979432701, 0),
      (773878431604986127708737149617444815346455576433814823052228628054861209808856508742847811398843639444, 0),
      (100024358032964716432903951624734860641771500260467025357586553614281119214311535573000796566399508049, 103455491713527431207629805782918413455508815380871249578756859142437067806033207577499694934727872232),
      (67135891667638771388363007226592793410346734151772739902434336499699579139211342605134738183268265321, 0),
      (356511505594875383112255106121335594026005922337226480546201865949032768142270705885420185709854916636, 0),
      (754702530354323194048918084692212464761972447126560622532592596847792199944206435881653698565166260247, 553635112309161790883009985381770795953666286252008842815913198085934931825339738914818498473997575153),
      (191378241305583542725732339374165246089593532257954414144816337782421726514364800972366063261559671785, 531284497924355695017368459285111220371306890036853748562497190861575465312499130826143146947681523600),
      (221493623659421297357621049009665004473687905859832186458221311223114480385241899425696789917340546029, 0),
      (296176028970892008796713417066683406043459871184686164785455609247194974750827368194292696764166516893, 0),
      (746603286983192950670167210431580255582276971844790267075082896584863057859071347529146347283021289216, 269262062715639377088414153480603741900542639658497697140658018994498968886326092574756093208866320606),
      (795226185820765431998545057281366176994175442796571723502818894625634701122069888346451949678896284506, 19408345888353391589949203029250801951134385811594330090079673659797327032903172183241772355539230070),
      (765762819193178802422653612173048104039694220940442722909218140134589604437134278807359191537639331571, 151345877143335043223551092378989685624652088086599152350131237019607006222259427498342472148294463213),
      (132972924604655093580900277063731788713053070846997758394144129041556141914365295451252811867841951083, 200647721113269594494664234004521417866085602229719408039763912128414007185330564662443782145803037819),
      (382864173148846219085375195306022176453171450035911447383673448351481203787474799476536451136414358493, 158343276118341804931650713279254564201918299296473599504650350196305355229114940219401377801400761106),
      (637824413992993693138701661374936608876808477618815390876194481399848533185999815961389637867008727541, 272967545156540472934229506376008702523221824637240252303278757100243184055201064770337175895147665247),
      (464452397731701496513136293251064339384594568522606784295343722640728818421812643734408373208606905022, 82483837787800687906030284365162661974542876996014584265147945448571689290266438630589654314127936856),
      (335680197406801787307383112406861976167153392518958631855477459226027287047699673816570210365524727232, 0),
      (749669959162633267939716121953190120487105715629780947431397931781789567558481889495667286196029553125, 82652899128808373597896340370796680612837319376232902165003351239673632149770514308538595043739384661),
      (673542368663246896460954827371931752481385312280980273183064706934092931980748204749142313645756433791, 241467349953814021639323560185162114339147502404860719957209341621404738548547569714898919942458174335),
      (476657572619255240702502888755380374106129649878072099096392762624110615343478092180981432513112416218, 579225790719253556883713965930836004876398643398131749674874795407304536328597067198229232396359741524),
      (55002859004928793922278136490966799980636705048310745065584132329084799928600780132277407073431473254, 627345411347325262909988205073224105208561997682724478929622133051885634910625700295793254986055371435),
      (236800839681536978254308843549031122675279932840546289515232350299880902623871391431325796841564538273, 696052355628859206597330829698573342705683341785819449784620674413833747326766364620351962298057684599),
      (590880080232076077200731155185590916146699680742701007969536447822281054228759798841078450020385093586, 0),
      (551415262227603204453730247422048584733866079695740864139839327807541547405010837474004016074509202999, 0),
      (347986007243620741433881668344199293879123490557540555506920459545606166950889604297998677520622076777, 0),
      (10657885892355729303496573249451945173780864634188866612286102316066403648181706443695857885954326378, 0),
      (36995187864316137489325990609333317893457435142741870909072805903852235900100105158232217837594524167, 0),
      (270400699679816847403563904737270546036313899260805728135899507232519546383791323035677157269627236173, 0),
      (90546219257738442166064765724945049269612152602899292150421021912075063702773545200275524767592798278, 310306893044336289106807647784509285837469989857516121974898010305893254077773740750212828006649966196),
      (790698809613144810651697316862031419358688964289166420603573106723042762174675311761685885945210681192, 0),
      (57308228070042923385918540670075570121450832898317786230703944810841710187910625164714794113174980176, 334301958239950149521878923842994438115754728199053336497690203633297053907192759295988020895829260198),
      (798292812778056477970639617225080772559936660090612183438169138036072212570955818620390583357395672339, 0),
      (565141403492829317549519280576411164787177519238412969336294134079392910123327895588677094326717977453, 139525764784537825719489511117166818291194629741916810022391016719165605320150344279522215862560068681),
      (304266054404819831975358659957704963890258477467260096807773877846721252703746205889437859633867333709, 526132742597009856952959057284130556595153456471292790987272988347407173498829501482092726256691155224),
      (308475940484853559210563454167948241385772431162757984533403808389267497570735254603783998035276503936, 0),
      (491364304428199018985315523587250814638041649810040860940889159207423627762295884714825405231360143927, 0),
      (483174396644198073582025896968623403761484814365816059666052485084222264389145594571663570476546944946, 495638818819189786065791806439627735041294913870874644772413524634920045021565721795243995959369674792),
      (756007896616072627217881635535287199790252397061550007636809471493102921815558334697491701139276734540, 0),
      (135406711371213811219141375393469247814299412607969596959724577739600404961369399379386980590635722186, 0),
      (810864656226256211960431915200400977337178323000062211537712633769355410062901080619492387470292277579, 0),
      (748749267335335577062443072894175666202553897413546384362842722438936803209485395212828414283416522487, 0),
      (659086431239875965152203015214306368027097854627112081395305546781364246562269840365460526508489191837, 0),
      (432136691643386339549400616724768905465771847897088980006705295660061179357991560715233825567456933298, 0),
      (71804268253704182747582931839030891830621437882979919994017489093959591551825824192440691215161712199, 670716072124655681384220800396098367570745412840340790174078021923453882047361836753549432140948843765),
      (241943201674497403545925826176600690058232768535787770226276943358656132576036035253046958638178969449, 712511679087487551363447151565670439675593749543761178018670431444037509479212366721116744544907193661),
      (375009320400425670709152504314370641337517472933343474964924795081286033348667338979045362873995860346, 0),
      (425898730124952195795401207627355688508848536194455199484035344665725219798738627355075271034052388997, 0),
      (658253276138476448804119507570665181197275879856539640319100554175836391340736805872217889168356024703, 83382178475760717191032384581996312092195578697906365547208533017086028462936831566099978084808160989),
      (758402111716882309926013575136578860214698071156794118594784354987092681168173666864207648785590526190, 373601377485923043928318737648149736976752721162955473179707833706486269090457241827816267997285321143),
      (164865168289395929238529552323964560355731298078122665469823545019494170898417983263246035481689697684, 744190456358948984733746121044014703712385213624946365732523808121709645602147732824414844160759011464),
      (599229087244402033450220538517693433092500438042401603899445163769911468584673396246106551508010102985, 0),
      (28367053919904059083910975680583354425407407658678997941469975394236486098647266054581363678254440034, 0),
      (109311299342178801088421063292996257498869267193109271042455055829830884606883671798799920967961486238, 0),
      (312833076793150406386520908262742706899535913671688034215150754116961060424689719634187598886587688487, 638877902598879340419456384492566821284914730919519058512285223715040998671889719039400663938844671434),
      (506560802636576311775290659838064559130154238483243176574448427606637457358435190479854719959891007453, 0),
      (628071170591416221338717100267230747080140812126096572440736102215245351706072638007614101166888406972, 139836483309439316305240039019344126133570426920679972700919006525700708320520961892048742493371048499),
      (477453499094727818787176152751811640815829694305210458075364550738688891107092014603698390611658171533, 0),
      (135832970668678096499821689867166682526465643316484330959994849612785490485424640292423418451558650763, 230197580264762851670072499931254413511291408309544614718988895404135131301525598338622368528281475152),
      (738474471057778888154346479284837894660276355409045577965123030812504209510283745285319768239048320240, 612574290708271631034328399309519445893953965680087812758775047626432702768715583414124741721667885455),
      (155550923772717114193245930566450147722500817779232970231866193877368894877633657246880609431651804035, 568646131682233014660600901016425657643189302861565261080100236597141548416527989195609070448992712261),
      (703850328571487885902669823725054989056750077339812398969241528715464806564556006832672176872038868141, 0),
      (546560768220281276085235169328521072136318295958489324661836489003834027867057880166520255475894162235, 0),
      (350306777521160022474489711442514045674615184017796397070952755604726289886099387956686237574048065109, 0),
      (187328131977439323579586713244277592954244331819469832911651810410592651600613747299165681433141407494, 0),
      (496276940773958815192150171159763695605953457844374977087973530087749718626551758060625843550314820813, 0),
      (762661049288676164210216908918695507052612718912942181794971454056855782897611494177763061564702663686, 0),
      (148271519751972697893227358145805284899152532505846944392789450055416199583778992142057197314208095029, 217977216471088682937227617100006544842831809982003049559139973831986424628413440392560817538143061178),
      (791060029293056570543215859478901095260611593068155674572754108902352669436991816844203591952562143665, 713924088195526963984134108620139487453800164869603846245596183880966366260478928475244956161263408977),
      (1706392223509299505800569572365199577029550037922035112535863124858710050080833533445236206741100551, 0),
      (489769433815143921168969664543348184119969303618182646367685776304601449129753235588500470217494727163, 576673623541444665444377162839009773091931858594394955099171043201152936544790412344525159825427724533),
      (232538835512509437342754520221260870427303351813609250521833675131551056992536402474717926947350631030, 0),
      (675080663854264871113129599872164638425409401577713765985287431739867663200372961060465224004004813552, 473157934246756544952964622185263911484756262892640185377091546408733280621259650344037676164118835330),
      (444359779257385325499891542708069906885304184268835575476366497534531441651374813525800769687814421812, 0),
      (785585255063339207903376612580519964307212020214124633631608961581402459438441141223186754020568006214, 738026705887282860587044205156177809710433726217601051433346981111738875209259289882628650027942930088),
      (737226733011856467585620275064174303397204433663245087288422125543705000808755702416753860994232573751, 797630278407247949993697314557424909618671054297318101715199455659648673885876281008137539938066566240),
      (569142565304862156237100984912033094630594357587869502654422941339983266502223093231780955233573466599, 0),
      (11240041045378973987277259296702512777452492067488858261683802105044698185290197397196755652579754983, 317693627429379129152030235594267060918688218427319379498801732842064383928388474612909192721557581857),
      (30346431986352461031435163891406840072275176729934771182895445765077710335308395965821688986201142332, 789282251676368454070125782839205443655441112535324371693611482736367508809726079127338884505799409101),
      (447676980062888520747556652770876109363715543525701715365227117839411766382076473605828904368916569776, 0),
      (579983053106648736662538210973408682197177755480223232533467778621308122299772751147330194002317015763, 0),
      (499009036675386008648651506781487456122727496071551722954302270850436592823939221295984555376473130392, 0),
      (340698521195994638489903832222645508692839451225569743844945765255209822288524882289453564404768992803, 0),
      (571500377491815472851814516446553133520058924196240244094451584591067457431677746237175848706774090410, 406994195167839238234475970998361805399135576027475487654555214864790242828311301183135736270137577642),
      (744809373102888194581530115201971487643227973338338449261521844617776918430519725958836685622871536184, 0),
      (617718124548173400908584226230207447584710572783174691982730762546157398093020476700189670308552425981, 41991520163218659988156135610069102890310772305668634755631409729790545492555537667323481078392359234),
      (494326128192443315424380419547026270327590130917848214939199427608528282922468109609575416749685908263, 0),
      (633071835247999233852797627320143709170103265291242213577013463143314867943300663252271703948901882394, 0),
      (132966441326042517338240748723014677103325738964637735222571859027764561722606961072607593783859584043, 236193417813931721523346881746105615215278042961010600964255232292483660320210749852188334461856976362),
      (289706717636049468049340733899057848391878291063789725470093293989570627428670507232913079722811230813, 100071281371487344892008810810928886488343141086808906071130325047454525594777932149781666627753610214),
      (185199649484994731627390963260170762225501889412896186061574330239636099557435464560760218688024682071, 403982280067217793342837704857412864459725439952675999478117804644018869162360875677126744927774750438),
      (339024801224115696578370111179609193874049604369850700056420297663177020169379603572767556576877386662, 0),
      (453466964496244151012725212538252117181866456898226607791737589342642720696665266731421958921318215443, 565542674746180505936764032765427325653537159447883749900124148467671538166581590404753246898728581828),
      (747070829137670764245790307097387194116962555120478998063198154938762607128783959009739124593814340003, 0),
      (740222412067548736562240692567021738860017159821774554110138839822444915043655074224357195723886229804, 557942839834940070534597528780109917253783278179294472840871637761369701431622437855640300370393820180),
      (744119334043556615635033469645063963117970216201938154504749153487860148536542013735397993923940918062, 0),
      (803926910993223510834773608207128758697650518645422525060045008540894852094704231009421788824289348807, 0),
      (456136914544297504215694791640164240936020553767614406982418161531403931868333710423895965466089506796, 0),
      (221416383511897886145231342313403292859135064289779584856802266207734647116095212811053312784019126568, 688159623234530900495246481281217427620303891141603992824040294515993844845253018075381145529335372526),
      (587110242810351369219175280086835495717852491229777406872370376779378801359220832284091693535961615488, 6828638289770847815959806905875708162678376516152769778084967482033579879084323511081328093962939449),
      (14236490305169792842108206105894140702964301885262919103161060483696062420480348519750304423297947816, 342742918214144692315669290992173400379461519034162954674220226018003807596718953160661284788603766959),
      (264287131454132179803547100595723130983440605089408113655032364375372466513893938959584042006200145067, 764829142076871321911853916899797855693406422503001174975358174819745883790864805141874937578005280927),
      (374215238355296197803437235284632161956918947579159658063414060183763704304159914831073604093751655321, 767149084947474011994038526327369607173711111504941613318783790205203469826740408170582960347163172274),
      (158786212178426250094740819600535868645267947295401666462615856085371444560632070994177056018652456259, 0),
      (314760250196114046914487766090012958856722133835243193788753188734727141318087036765288789867677240712, 162127786735899281998903737975037060153915251757312347726027888742690506958830971334987832648215413335),
      (112736482290832371003181983498947158211429796403545372380219590115008706862448169335941774309713014775, 0),
      (538034673754923960789709209054501036092301234015010052812142287144179728733129974136858830603519482639, 689167133151087562654027412766051093537107493513922513931718037643595459199550314537247343931833439988),
      (108217153484852697913271361838082823851542644893757590937534660230099216720118103930620842529839287033, 0),
      (543272222833277007830496584673577722726532916761176845610046828342800279295024130294935824941745815512, 696191945341332107191635559450985418422563318142154463979867663457652929189585684791387838376741734409),
      (393556695882111166978064668725143352213294982257831798186883181093173294833498227258385968856119656907, 0),
      (522530129537033340204766852154667124605908334711518757309871774821874917067453786301438336705160082069, 339451186996631957303163865164566040032914918135897677507038233751485538030557978088685558538144134642),
      (162466943888385073487410369243898388185516420193387492170655484871389158915373906753498942686866842986, 0),
      (666410912265454448709340866447765651428257411372420225881235434178267255633798452684406034252740658096, 0),
      (725216485039635272758033479833585826082933685823975939806174813880035352236942166638435427960579726360, 686211692558463165565281690604718032132565979555127300420766445170986309000916871154220715927666082898),
      (22631043694207465323505192299294738647070047298190404884655262569544892161003133902786683207948755370, 726728071742611235837602285470425081458915701165341818782490503055883914055653803935782639287034901135),
      (558893863423654293680336065076418435369480619338856324210456468633678259315711069929869509046606585967, 0),
      (437231212506397782851470985897244084131350353161501804291536939589266178285512472309933106835098870439, 0),
      (120768633490993916075875004653048332890856838590065571167154192902355517445235563959523316963010079107, 0),
      (777358929013467468198250126602845122640381785613246459118290486352843327246828805345743729491750077749, 259499398619444612901556747149186965240045115750146936284820759231104869060732290576996350417422359),
      (62480051731396955483730154309050652702458380576858338000180148630585990523819548122554395022797880888, 0),
      (580802998829692124014064659642613589676179511526464107887286511963331256704076934983212657990552313183, 0),
      (304776047210635552834627349256457424497090808617706829689061143714143118162499510708241374856561171796, 0),
      (434111162833772569943376851249860364169945478629844053747383211333311105416915408655722528061763182856, 0),
      (620284026997153578994345300810938648274992698294403246881563567420809565627595091009847672677366095508, 342014637658445071365507924309152969804968099872458453933494823094139792188836687513478906262156885400),
      (458070785657084417994323409909633385805332392688498339096643540979085073210966759358468360741548611330, 654213859268343293791510287783277385573058018097708862721428821406577239650207357058065458189246913912),
      (3520216698436950938518569824494446887750297117695739387623453971125028161759023509131231062634080602, 0),
      (314445653924154001780129560264613490550264327643969884683252928657770122925241845768633657786893144448, 0),
      (360596414309712081256117856534777003202567423428768516930031491838776164723100573703732000689238778397, 7906759458527449960121035445136650924618210955918837569219774803175600704934086675454260226329791860),
      (210017832169945429237383094478313151992209619144559421448567032766492063141524916063210729364913175085, 0),
      (387026111039145409409511626675635816673198918827201726870259486780352553882966217142179302211905491090, 0),
      (247432957222587552669686294537765203099084808223185547779448616413974421150085276072801663239290518985, 0),
      (614279552453696709427642686505374525182123990798396217348871166531081476257418439707935475464377029556, 200965160674086104481459607881090313355152209644045828927363223894655183213285214089765098814607839628),
      (631156215762841132197397528565312225625838817772863449778353660048868669468147154967501513726646359234, 519923265743484515334437410303204530264565734239068786448289979015343195851536800188387546813747699361),
      (46798191762444853026720077170367897587603048521702575264548932265325445132393238334359222704583927070, 0),
      (203810832083842146493642712476692150776216987386293148353146701229087150198428430203434256389629482004, 783256907013100700254269209268826816362974143996260670614159847215581386722944032231070060422915773540),
      (536271053984911678224138708268721426594176579003274506995117114376336947954917855770752202514496825215, 627416231500569765402546139294791283568357495229389768786321006872170924337903230423859052910934733541),
      (254492386383290666354936687593600509848629563801559803909760725962924768459533346167100440179611912752, 0),
      (301856370697426873023687642092956440788349754827477413246488415595206821210065916026235838598595449688, 0),
      (496569772322375138470357450527716661673867284941596700287940603598380862483818248152053708573505536368, 105448183011736400860741924690915219253720241997946522922738780927716417133759675206303397953650645491),
      (56827743884914447985724314060897126717682825593182881918069569610397026019049581653181570773262399819, 32785471579192742337939584563789342503030684086423069837201202503765050576231117504015946065086549682),
      (212743046928703535263986134778024666010818795795832090435606424178926078858271712460204555032029461844, 357461640588398894492876029305526469220902074546504098806195231662798151092738437785728638969205360266),
      (169434526635910183704828499342276394156985615388699460374380483771460242230577582444056241953075310201, 0),
      (383262629699052904202431864275880454029748160014090417914522776132691908119883064417518624984718966334, 614198970419558142404463651658225119092603005557601283693449532561648213021884341770392191119452064182),
      (26111802246618570760248466077563941846942463530582362108982088288612859748774788084977766552695335823, 0),
      (717902818790148840945932061184132318805725311357483581859372847534258484122664289063198032612539040511, 152416002702028414776206131940097828699336076313274110708944430085707431968233460257609842067902015182),
      (718037371689020723618288401785869760388097011153822194514164756605352438585116813237717326249903551785, 354618980838999833181512108778815244008683343010102450457177610077088690875236996207709382704447997925),
      (209329956256905053328406357567750826261826325312209724677156788146259175004567274009231549263163303299, 449914298097614331819307634549911170199919731925840687874334813471204853049205464399443266307910802006),
      (203214177108379958470012967884823159962266821432105778137854939418882495388348311263240674488277817380, 0),
      (248324475959215656915224417801800028496299075714287056183073295915128323194404375855934841187396510606, 592855351363765032668701030908772077646976579488464020868057776342107592951870741400711482249333751981),
      (225742497975451497695087165978401451614026928930045486954798820454132951438516694507211218497309999820, 0),
      (351342833411749173692389942018978762469010774019513182380038628812061606787196653127543124964399743212, 0),
      (634457223279922506489766823278426234073149496337472590758569138742658210808182009465332542924858940264, 157365242448196682401766242360266357689401892401673705007353892306840496174245728181041971809183389978),
      (564800293616618032058117579196031035989801826866420625321263507668643024326845254812696864054545308055, 378477481332642225008323662282794572192568251987307330703160550541492177257784041912221690693462428025),
      (140100575557926998429414779653724827362341133872237729961429065291287651296999178245879833077116239060, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def factors1082 : List PrimeFactor :=
  [⟨5, prime5⟩,
    ⟨1281089, prime1281089⟩,
    ⟨10393693, prime10393693⟩,
    ⟨262302769, prime262302769⟩,
    ⟨8352693761, prime8352693761⟩,
    ⟨7173631228267151597, prime7173631228267151597⟩,
    ⟨719212410327043387693, prime719212410327043387693⟩,
    ⟨3906847042550239932867833269, prime3906847042550239932867833269⟩,
    ⟨4703562030726257921424807731395517, prime4703562030726257921424807731395517⟩,
    ⟨85313814198633756970175832902213497, prime85313814198633756970175832902213497⟩,
    ⟨53998160321399444864854478827138796226087104782101617897, prime53998160321399444864854478827138796226087104782101617897⟩,
    ⟨813315137962641612215721817131097319972473676364680241935668640053428823831374338149000927005996493721, prime813315137962641612215721817131097319972473676364680241935668640053428823831374338149000927005996493721⟩]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- No prime pair above 73 at exponent 1082 produces an odd square plus four. -/
theorem no_divisor_search_pair_1082 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 1082 + 1) (hqd : q ∣ 2 ^ 1082 + 1)
    (hpbig : 73 < p) (hqbig : 73 < q) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  have product : (factorValues factors1082).prod = 2 ^ 1082 + 1 := by decide +kernel
  rw [← product] at hpd hqd
  have hpMem := prime_mem_factors hp factors1082 hpd
  have hqMem := prime_mem_factors hq factors1082 hqd
  have checked : ∀ a ∈ factorValues factors1082, ∀ b ∈ factorValues factors1082,
      73 < a → 73 < b → (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by
    decide +kernel
  intro he
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hno := checked p hpMem q hqMem hpbig hqbig h8
  rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
  exact hno rfl

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A candidate with least common exponent 1082 is excluded. -/
theorem no_divisor_search_pair_least_common_exponent_1082 {p q k n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1)
    (hd : leastCommonExponent p q = 1082) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  obtain ⟨_, _, hpd, hqd⟩ := leastCommonExponent_reduction (by omega : 2 < p) hpk hqk
  rw [hd] at hpd hqd
  exact no_divisor_search_pair_1082 hp hq hpd hqd hpbig (by omega) hn

end MO239499.At1082

/-!
# MO 239499 divisor search at least common exponent 1086

The residue conditions give 1086 as the first admissible exponent above 1082.
A verified prime factorization of `2 ^ 1086 + 1` and a finite square check
exclude this exponent.
-/

namespace MO239499.At1086

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- 1086 is the first exponent above 1082 satisfying the residue conditions. -/
theorem first_admissible_exponent_above_1082 :
    IsLeast {d : ℕ | 1082 < d ∧ d % 4 = 2 ∧
      ∃ n : ℕ, n % 2 = 1 ∧ 2 * d ∣ n ^ 2 + 3} 1086 := by
  refine ⟨⟨by decide, by decide, 459, by decide, by decide⟩, ?_⟩
  rintro d ⟨hd, hfour, _⟩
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

/- Lucas witnesses and elliptic-curve witnesses certify the factors below. -/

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
private theorem prime43 : Nat.Prime 43 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime73 : Nat.Prime 73 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime79 : Nat.Prime 79 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime103 : Nat.Prime 103 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime107 : Nat.Prime 107 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime109 : Nat.Prime 109 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime127 : Nat.Prime 127 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime131 : Nat.Prime 131 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime151 : Nat.Prime 151 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime181 : Nat.Prime 181 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime193 : Nat.Prime 193 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime223 : Nat.Prime 223 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime227 : Nat.Prime 227 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime233 : Nat.Prime 233 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime331 : Nat.Prime 331 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime449 : Nat.Prime 449 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime461 : Nat.Prime 461 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime521 : Nat.Prime 521 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime563 : Nat.Prime 563 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime631 : Nat.Prime 631 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime659 : Nat.Prime 659 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime683 : Nat.Prime 683 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime719 : Nat.Prime 719 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime761 : Nat.Prime 761 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime883 : Nat.Prime 883 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1103 : Nat.Prime 1103 :=
  primeOfLucas 1103 5
    [⟨2, prime2⟩,
    ⟨19, prime19⟩,
    ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1237 : Nat.Prime 1237 :=
  primeOfLucas 1237 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1367 : Nat.Prime 1367 :=
  primeOfLucas 1367 5
    [⟨2, prime2⟩,
    ⟨683, prime683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1499 : Nat.Prime 1499 :=
  primeOfLucas 1499 2
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1531 : Nat.Prime 1531 :=
  primeOfLucas 1531 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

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
private theorem prime2113 : Nat.Prime 2113 :=
  primeOfLucas 2113 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2393 : Nat.Prime 2393 :=
  primeOfLucas 2393 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8647 : Nat.Prime 8647 :=
  primeOfLucas 8647 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime9227 : Nat.Prime 9227 :=
  primeOfLucas 9227 2
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨659, prime659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime9413 : Nat.Prime 9413 :=
  primeOfLucas 9413 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime11939 : Nat.Prime 11939 :=
  primeOfLucas 11939 2
    [⟨2, prime2⟩,
    ⟨47, prime47⟩,
    ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime14753 : Nat.Prime 14753 :=
  primeOfLucas 14753 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨461, prime461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime15443 : Nat.Prime 15443 :=
  primeOfLucas 15443 2
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨1103, prime1103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime16633 : Nat.Prime 16633 :=
  primeOfLucas 16633 15
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime23689 : Nat.Prime 23689 :=
  primeOfLucas 23689 11
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime23893 : Nat.Prime 23893 :=
  primeOfLucas 23893 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime33713 : Nat.Prime 33713 :=
  primeOfLucas 33713 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨7, prime7⟩,
    ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime37717 : Nat.Prime 37717 :=
  primeOfLucas 37717 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨449, prime449⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime47743 : Nat.Prime 47743 :=
  primeOfLucas 47743 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨73, prime73⟩,
    ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime60607 : Nat.Prime 60607 :=
  primeOfLucas 60607 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨13, prime13⟩,
    ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime62219 : Nat.Prime 62219 :=
  primeOfLucas 62219 2
    [⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨2393, prime2393⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime65831 : Nat.Prime 65831 :=
  primeOfLucas 65831 31
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨29, prime29⟩,
    ⟨227, prime227⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime67427 : Nat.Prime 67427 :=
  primeOfLucas 67427 2
    [⟨2, prime2⟩,
    ⟨33713, prime33713⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime96487 : Nat.Prime 96487 :=
  primeOfLucas 96487 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨1237, prime1237⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime148997 : Nat.Prime 148997 :=
  primeOfLucas 148997 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨193, prime193⟩,
    ⟨193, prime193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime578923 : Nat.Prime 578923 :=
  primeOfLucas 578923 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨96487, prime96487⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime898421 : Nat.Prime 898421 :=
  primeOfLucas 898421 26
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨29, prime29⟩,
    ⟨1549, prime1549⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1316621 : Nat.Prime 1316621 :=
  primeOfLucas 1316621 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨65831, prime65831⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1348541 : Nat.Prime 1348541 :=
  primeOfLucas 1348541 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨67427, prime67427⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1378141 : Nat.Prime 1378141 :=
  primeOfLucas 1378141 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨103, prime103⟩,
    ⟨223, prime223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1771633 : Nat.Prime 1771633 :=
  primeOfLucas 1771633 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨1367, prime1367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2226767 : Nat.Prime 2226767 :=
  primeOfLucas 2226767 5
    [⟨2, prime2⟩,
    ⟨47, prime47⟩,
    ⟨23689, prime23689⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2538769 : Nat.Prime 2538769 :=
  primeOfLucas 2538769 11
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨227, prime227⟩,
    ⟨233, prime233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6947077 : Nat.Prime 6947077 :=
  primeOfLucas 6947077 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨578923, prime578923⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime10155077 : Nat.Prime 10155077 :=
  primeOfLucas 10155077 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2538769, prime2538769⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime13360603 : Nat.Prime 13360603 :=
  primeOfLucas 13360603 5
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨2226767, prime2226767⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime22022093 : Nat.Prime 22022093 :=
  primeOfLucas 22022093 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨331, prime331⟩,
    ⟨16633, prime16633⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime30299089 : Nat.Prime 30299089 :=
  primeOfLucas 30299089 13
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨73, prime73⟩,
    ⟨8647, prime8647⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime51200353 : Nat.Prime 51200353 :=
  primeOfLucas 51200353 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨109, prime109⟩,
    ⟨233, prime233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime58362869 : Nat.Prime 58362869 :=
  primeOfLucas 58362869 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨23, prime23⟩,
    ⟨43, prime43⟩,
    ⟨14753, prime14753⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime86896987 : Nat.Prime 86896987 :=
  primeOfLucas 86896987 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨1316621, prime1316621⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime347587949 : Nat.Prime 347587949 :=
  primeOfLucas 347587949 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨86896987, prime86896987⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime414938191 : Nat.Prime 414938191 :=
  primeOfLucas 414938191 6
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨1499, prime1499⟩,
    ⟨9227, prime9227⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1316239499 : Nat.Prime 1316239499 :=
  primeOfLucas 1316239499 2
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨631, prime631⟩,
    ⟨148997, prime148997⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1470213697 : Nat.Prime 1470213697 :=
  primeOfLucas 1470213697 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨29, prime29⟩,
    ⟨67, prime67⟩,
    ⟨563, prime563⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5272041487 : Nat.Prime 5272041487 :=
  primeOfLucas 5272041487 6
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨29, prime29⟩,
    ⟨30299089, prime30299089⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6012271351 : Nat.Prime 6012271351 :=
  primeOfLucas 6012271351 6
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨13360603, prime13360603⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime18087011573 : Nat.Prime 18087011573 :=
  primeOfLucas 18087011573 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨719, prime719⟩,
    ⟨898421, prime898421⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime539815671209 : Nat.Prime 539815671209 :=
  primeOfLucas 539815671209 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨883, prime883⟩,
    ⟨6947077, prime6947077⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1250949734147 : Nat.Prime 1250949734147 :=
  primeOfLucas 1250949734147 2
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨1531, prime1531⟩,
    ⟨58362869, prime58362869⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1555482995279 : Nat.Prime 1555482995279 :=
  primeOfLucas 1555482995279 11
    [⟨2, prime2⟩,
    ⟨43, prime43⟩,
    ⟨18087011573, prime18087011573⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime28739737348957 : Nat.Prime 28739737348957 :=
  primeOfLucas 28739737348957 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨181, prime181⟩,
    ⟨1470213697, prime1470213697⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime178925762979037 : Nat.Prime 178925762979037 :=
  primeOfLucas 178925762979037 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨79, prime79⟩,
    ⟨181, prime181⟩,
    ⟨347587949, prime347587949⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2386147065182149 : Nat.Prime 2386147065182149 :=
  primeOfLucas 2386147065182149 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨37717, prime37717⟩,
    ⟨5272041487, prime5272041487⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2439351981586651 : Nat.Prime 2439351981586651 :=
  primeOfLucas 2439351981586651 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨13, prime13⟩,
    ⟨1250949734147, prime1250949734147⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3830538323149121 : Nat.Prime 3830538323149121 :=
  primeOfLucas 3830538323149121 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨181, prime181⟩,
    ⟨6012271351, prime6012271351⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime505922441837393407 : Nat.Prime 505922441837393407 :=
  primeOfLucas 505922441837393407 5
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨151, prime151⟩,
    ⟨60607, prime60607⟩,
    ⟨1316239499, prime1316239499⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1268908473526212307 : Nat.Prime 1268908473526212307 :=
  primeOfLucas 1268908473526212307 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨15443, prime15443⟩,
    ⟨1348541, prime1348541⟩,
    ⟨10155077, prime10155077⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1346522293835831353 : Nat.Prime 1346522293835831353 :=
  primeOfLucas 1346522293835831353 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨23, prime23⟩,
    ⟨2439351981586651, prime2439351981586651⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8079133763014988119 : Nat.Prime 8079133763014988119 :=
  primeOfLucas 8079133763014988119 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨1346522293835831353, prime1346522293835831353⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime20302535576419396913 : Nat.Prime 20302535576419396913 :=
  primeOfLucas 20302535576419396913 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨1268908473526212307, prime1268908473526212307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime37996084889381217127 : Nat.Prime 37996084889381217127 :=
  primeOfLucas 37996084889381217127 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨31, prime31⟩,
    ⟨11939, prime11939⟩,
    ⟨1555482995279, prime1555482995279⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime95016376135553173181 : Nat.Prime 95016376135553173181 :=
  primeOfLucas 95016376135553173181 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨181, prime181⟩,
    ⟨2386147065182149, prime2386147065182149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime929731798601457857977 : Nat.Prime 929731798601457857977 :=
  primeOfLucas 929731798601457857977 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨181, prime181⟩,
    ⟨521, prime521⟩,
    ⟨761, prime761⟩,
    ⟨539815671209, prime539815671209⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime151878932339656740319930861 : Nat.Prime 151878932339656740319930861 :=
  primeOfLucas 151878932339656740319930861 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨181, prime181⟩,
    ⟨1378141, prime1378141⟩,
    ⟨22022093, prime22022093⟩,
    ⟨51200353, prime51200353⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3940110259657736019867352093 : Nat.Prime 3940110259657736019867352093 :=
  primeOfLucas 3940110259657736019867352093 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨181, prime181⟩,
    ⟨47743, prime47743⟩,
    ⟨37996084889381217127, prime37996084889381217127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime706682198676491225695128331117 : Nat.Prime 706682198676491225695128331117 :=
  primeOfLucas 706682198676491225695128331117 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨11, prime11⟩,
    ⟨181, prime181⟩,
    ⟨1771633, prime1771633⟩,
    ⟨505922441837393407, prime505922441837393407⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime189950937833558891361335693127709 : Nat.Prime 189950937833558891361335693127709 :=
  prime_of_curve_certificate_compact (q := 8079133763014988119)
    (by decide +kernel) prime8079133763014988119 (by decide +kernel)
    0 1
    63249169472018190935535218448454 79902795639627233603319004563318
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime106646454159157789533685339377679881781493 : Nat.Prime 106646454159157789533685339377679881781493 :=
  primeOfLucas 106646454159157789533685339377679881781493 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨19, prime19⟩,
    ⟨181, prime181⟩,
    ⟨2113, prime2113⟩,
    ⟨62219, prime62219⟩,
    ⟨414938191, prime414938191⟩,
    ⟨20302535576419396913, prime20302535576419396913⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1516674964109821515301824764046138340220281 : Nat.Prime 1516674964109821515301824764046138340220281 :=
  prime_of_curve_certificate_compact (q := 189950937833558891361335693127709)
    (by decide +kernel) prime189950937833558891361335693127709 (by decide +kernel)
    0 550744736855724603642880531254712517557947
    1196184864652617008361572566981434771868855 1468817451011426096560754707313916299008098
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime32136825814523008087730422538910185078997089179 : Nat.Prime 32136825814523008087730422538910185078997089179 :=
  prime_of_curve_certificate_compact (q := 1516674964109821515301824764046138340220281)
    (by decide +kernel) prime1516674964109821515301824764046138340220281 (by decide +kernel)
    0 25182475907908899876100334313356361147295340790
    13171153013390983816841050903835406058641342357 22619181849760190124462927285351722049767778202
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime200951571818212369572578324303026064991285932742517 : Nat.Prime 200951571818212369572578324303026064991285932742517 :=
  prime_of_curve_certificate_compact (q := 32136825814523008087730422538910185078997089179)
    (by decide +kernel) prime32136825814523008087730422538910185078997089179 (by decide +kernel)
    0 177466983464023363842959838969306848750112580450147
    138979768329088496851632064147701167624613412657515 18375418116472058076775096776426588829130852491448
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime42626048365651026046104886722451884387051860581892250649 : Nat.Prime 42626048365651026046104886722451884387051860581892250649 :=
  prime_of_curve_certificate_compact (q := 200951571818212369572578324303026064991285932742517)
    (by decide +kernel) prime200951571818212369572578324303026064991285932742517 (by decide +kernel)
    0 26136801269092119801542230279406250201228945048104325132
    41868327514020451362735370287107616742268507504130483649 9110693399912649323482547645063276786668516388608575582
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2046050321551249250213034562681754745672147399293979991153 : Nat.Prime 2046050321551249250213034562681754745672147399293979991153 :=
  prime_of_curve_certificate_compact (q := 42626048365651026046104886722451884387051860581892250649)
    (by decide +kernel) prime42626048365651026046104886722451884387051860581892250649 (by decide +kernel)
    0 1
    500193199128684122622223415170102233013040686866577148356 1379031469877661984234962834250651489802158359154543641104
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8650700759518681829900710131020741935147928669485240303461991 : Nat.Prime 8650700759518681829900710131020741935147928669485240303461991 :=
  prime_of_curve_certificate_compact (q := 2046050321551249250213034562681754745672147399293979991153)
    (by decide +kernel) prime2046050321551249250213034562681754745672147399293979991153 (by decide +kernel)
    0 8650700759518681829900710131020741935147928669485240303461990
    2466781922443396786101564948497014448964128354140186870191654 1865729252951752205937428432981753680455865145375648456304240
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2115848946668395832729924988815969859309723014286591949685925020809 : Nat.Prime 2115848946668395832729924988815969859309723014286591949685925020809 :=
  prime_of_curve_certificate_compact (q := 8650700759518681829900710131020741935147928669485240303461991)
    (by decide +kernel) prime8650700759518681829900710131020741935147928669485240303461991 (by decide +kernel)
    0 230809102530315869518663977553651971458647233260884563680333004390
    1978334532558404316089965600529455328977613967594910363666420956972 1472651452380166250926061194017288867952367900112914082453840836367
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime24118843550982950993934168027536752959925708964969331032950418444933277169 : Nat.Prime 24118843550982950993934168027536752959925708964969331032950418444933277169 :=
  prime_of_curve_certificate_compact (q := 2115848946668395832729924988815969859309723014286591949685925020809)
    (by decide +kernel) prime2115848946668395832729924988815969859309723014286591949685925020809 (by decide +kernel)
    0 7069543120885790046048407542307980908682280311156489347747338174187297418
    22306188171266377467278723984012914645242367771653581489452143042205081206 671913608535343947047882901201507688488828060074126379411974423970812982
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime13185047262126771466867789420496386929237309613496602770204580205293804582494810370921 : Nat.Prime 13185047262126771466867789420496386929237309613496602770204580205293804582494810370921 :=
  prime_of_curve_certificate_compact (q := 24118843550982950993934168027536752959925708964969331032950418444933277169)
    (by decide +kernel) prime24118843550982950993934168027536752959925708964969331032950418444933277169 (by decide +kernel)
    974760597805637779427988543381838476213986032231348886941041005766844382785755417782 0
    186759278921053871351038802299756121314674007090590509887783975856081925006039862378 3733034780106882097702802234108926365669112637210563303374882291573515402630309271043
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime93411089089350354049915278887605374255774016149584981021130851475560981190421405059601178959 : Nat.Prime 93411089089350354049915278887605374255774016149584981021130851475560981190421405059601178959 :=
  prime_of_curve_certificate_with_inverses (q := 13185047262126771466867789420496386929237309613496602770204580205293804582494810370921)
    (by decide +kernel) prime13185047262126771466867789420496386929237309613496602770204580205293804582494810370921 (by decide +kernel)
    0 10827767169991332703569792750250247658137303007220871135948429686449343300007748925772528758
    92441456743420406669227685002003273306389009609692899223871362401346780018406182614328086787 37889477434672492712883617396733782537044747847265956307063969104845342601176512894674124574
    [
      (53745618086448045429583540273892614478451189318534935892585515461710205134177357403844731649, 0),
      (80641893951460449010545489797173659672747635367267597055807530170744801661823180720882749021, 0),
      (38535170878554018515086815447394194056794975378266381859001030566347371757105332129866970132, 0),
      (48314151909241315278640761715018123323809723083193864335745640967715717142584600039233124690, 30307776612628692182440178589348552663509765193495581015844689074780143459439075513195635677),
      (73333724161134310463799868353450334167076469471786646059627084540313105731353002868537536178, 0),
      (39244323458428023392983390392672095337695479577612456469883478595526504937036443803215187355, 45025072408354093673944912149893336227280625790318496181645828014781945208274259349866552258),
      (28653041925095448847715041685616038521753326829186011779169813580078840168959641696070475882, 76158455747729373956489862729742303556195919743968037989862910236799907275709906507641140089),
      (69537642713039209423540049329627095478837532716053406186928586467571608354944243998751439026, 0),
      (27403513132343482158730432219009236225773868788439192163504943078886421702968115166816760119, 26256671179251306199971164658066478337986140687928898892042836936246530337002048475852483052),
      (22414838362952189312482423342803071004752086145448182090336346017051204754926524322296724246, 77925239796685810437178909778093529230524681944264949346476521528493201790256715057892004952),
      (4333151410764810210054189946905093638590010684557281038846543608658961854507161194578792789, 0),
      (25817334999506904813660687329786619230559369224580122210405097279534341199148733405837878680, 0),
      (12226568374747686184465205363220401205601639607859971772583817237899278362469102366375111162, 66044318502389177472445414060422678625320974936857127409858750895866432418789942497015255786),
      (30940809209682941176887380322381664566122958455470172756990803985060435969802073092718898664, 54456571356626015648253875710907283859383122473652881282175677680162196341562150912048288963),
      (45903168632478270381445485313324030417287908061637835044132172164607499880725683765064662423, 60535465676537028716150834206163171781917808999825201036799808954132365042701233068426434676),
      (67262314855736101279028163006484336812230707887818097118569814975452203467033903681633383312, 0),
      (91288928050181027137025394074469911246058788500460228961409898002780207064378247885849791538, 33507882703577476856677999712281478926494757934102431829432796118773268086426797264016600604),
      (5552021470211622360666574547554146209541583573349554362562726401948288446856691632375716868, 91682394229403934843358164654273253325020132111606919416359813904243678152415466827350819131),
      (62396866637424273335488792166734702281374771263489996607643135286392972037870144288844455270, 57424412402482346001687467164254407590237963739605280726714710115042052864912031233564031457),
      (27739508230682695346928407245436808367112697536438887434938203635223207004391403333018157128, 48837854658763795449786920999050009548482623894819737770562117649785363750703302641741832058),
      (77906758768817671366929685981438581435538658340953403830762491893600841178814369240231085107, 78760291030653001743752342038255976958276726432344730377912626121817999626368804231230613926),
      (12810674146781679829634573911153464950326865511764576460611570677543396057042555590943150634, 45141634793340655362344132385290161137567652081205111168617057788459161473677158001382051452),
      (37891665912796885483920565998131774156270530858040479637682329837172444952590220078533979777, 0),
      (66728833350230061928005111391770674300724336356702013167415507273076789930540618128953274033, 0),
      (4696706906944462988173338279205219157189683120767056520071806585884450789849883236634842687, 3591014714799382742433935608462469818895014518995850751303713404764991880341308438302478353),
      (53771468269937497975864756679774582170356798950369376082621873703612309472540220002435348230, 68018322628975653412690291317800241022842515948672466548588124359398600858512472479482890412),
      (52599352777945449495327801206937011247025829137275439954413480794025304457400209650600066750, 0),
      (31710351627746618495627540175551051335725978258822179260673443258227056044840900835825562128, 0),
      (67415947074613875120367519889473821410965213806881126799017348598540357012127660741165579546, 0),
      (13833811110650204346655663913201794593315538386055701800672176091672902398538280152928830070, 41433661962875792832527082460404444493113088350534896131840682429221954932192819921098146170),
      (71127309155159231924750221747928134685516954864061831039706819691683103658184113713829944514, 0),
      (21560451560166939567727402483056548083916348767007424075872154463428153690213719039808198691, 0),
      (55443649179128604976948608897901908222908284184417087340962034082063839764243926971022489860, 0),
      (40878857394189412298203305133339628428558054416011585348555482253074285619038345665523431570, 0),
      (67007202691278379896722421429215209051330224712284912426880516935911387086009632202799982829, 0),
      (1285772483110496478230958681700580373721262264471456298087821913242772030375965383946824572, 84354368927294574388929337932281772188583167203067338505411621876812830052972516629859580265),
      (57619233013995333083010077128380546456563487548576078387829719567773758394795285401227167342, 92879766180066360800702460534142977115538452841995082654684856520103974503257646004830483685),
      (82729966753316037231524805020359566959067519702430136329946186485714247295131047657362494961, 0),
      (88554707206354430342974517374325453085922847152566081377494571532573130494618094266053312070, 0),
      (22657805210650671523670601765271438678105221173339021700010270435040358067331454850445708407, 0),
      (31713512674776015685672590754671017041591265328556099065302585815844248142130972345687837853, 63034124978726415641024764280104301261289678570848838347025151104090939537138234344864898132),
      (76881379252297502884557949955843633998451844193334495823576538953731656004659129917967523824, 0),
      (46931778822685709927303099979067375385609384091259809295497652387062082055690249950298663233, 88013364490946622557200451061493338851199826874642957029688180087809091658954644664665419834),
      (13844767970819437915640875306984615996809176470103877626603368641260102177783623713480262789, 0),
      (61226749153830706930944650142152689259488230218151796962395560856843556806601315617408390657, 0),
      (75948090932412106477109084253731299622564396345858233432116242501414541273265719564433659829, 0),
      (32491926605198999845047054492840712867730459988959625670354776049022331952466828607089534588, 0),
      (88363611614168860315199323691494326520914514004967407955956332101327246528448476385414841458, 11137844750599460430166281045410527086939253260205772881299116823361425758566776841523805411),
      (93253637123136840625882755480422932253664420397749529190767978658831086130760997443350909596, 34319576951807306402900689555732067326533809490829601777706885302110331722611359557815381904),
      (3065761366462677917452278318970856849149472143722760322878675293971787713177750184373294999, 0),
      (63034168932291466650538213667230900755169914120424082024785181014854718297088955646918182111, 0),
      (35010286619320437193160128072883937928967520484922247391899434443131992376065626304993431713, 55193884766140315177138450163319777821891164204780771277557728047834979268191456612751569521),
      (56637362548684645140092975566288025601291055562641733411666719018455324327202965205098626984, 52428893656141240870205125001848553904393947272553730677363099919765258969319943469402799106),
      (75306132155544616493381057448572347811685093391799576464327239530950120858077870989431112630, 0),
      (6565714989252289169934683469474516995501005716171221651707992444566218203012995924844600383, 77113295573821132284729798363163194150856254808928013071330577604828146155665498011650918982),
      (15189287683840770946497170763630475291631788052208704554029641666930857579588298242387277865, 22473947005403020334878251204838654067722139515352125426165740788820098152787966155268068911),
      (20469159027622621594039135643844671023156787105745690547559033458367954298818576811662758319, 0),
      (49286456563290713557561404891060372381487559305083373398482906145309036555669372827339976950, 0),
      (39753326694784298651273272833525698269607138755240568573939414012383169416737812602538947441, 0),
      (1430386653620988523104679490499837758188498930931697182514855399405548060146283489367486182, 33790693817630923944734975197531316997093011545336440348505392913550450453906376822854851411),
      (69540651807979779461603171023415612415401065484913441439904259379259697834995487758244051075, 0),
      (23065227906505960035871387531039665665079943855399864486824084726048043520752088107211203106, 0),
      (67673259611986286784701824785915405592180172227386104908192141648605656554481257519236770467, 0),
      (54838426490275615077584418483805450839266147016954518465310009913063241015244697077025982055, 0),
      (72783913862754292266082651271728491940624903151404005316558022329025319083500020615802053093, 65267632879531296356556208731777751561233888874843446003645530023871325277468255682783872443),
      (62607270314273644039825925495712844962785321778125785128177958556678809973013294918530980777, 0),
      (92425602435859121580514766913139738014226706636944468694605757162586520886826496520837564719, 31728161463084547511418563870831545847158791394386664237273702116658570924309532508856211029),
      (58009884157400734947034961426239079144842609252425947041138174735371106584043759695611076457, 0),
      (77377556980819374402901432779208019941827925486425610158682939362590068175639587950092311994, 39514622495936879873056200183099563341905171819860685816270850140979525468734818687899398973),
      (1016434357797112292046112474436760705347493877743718172046523149401147276190647048529281587, 0),
      (46776861692758583228176530316990701057703702327558028700324155907364541378507654211628626513, 0),
      (1304188735365814629549255023745826284933468191469261663832110175451223545683897854792293705, 0),
      (45068926386832407223191522250820234792945829621632031156590804200757820764948601707935647913, 0),
      (83525552016792683252979795464293402909830837214230464666033065137340431021598767347299466168, 0),
      (57307028273264260204024866484284374503968880773321259023371095710089743044161922776214359762, 84180073172141459635584454041439332038316586077150953524418677834320750440093856754609316033),
      (59866878560228723575549329147007973860328278562386602533588408987344332368565548360446831437, 0),
      (80307675885718642947772883437436709705868367874660411006991875117058401679342222261424509462, 0),
      (15174794564440190611486614178562665969614442184763671611699130578480299775522867730080935362, 34892295663836313270576005832098059249489130508633989544628253080874370822829184025603323719),
      (54317592701029756817056517584231421380952632706918517641630360603922144546165295865847026241, 0),
      (51020174914259020417261594129143006125196147016936883186111446655849278605829839226805925783, 73113462989051488068008904563443299461840335544575185089333888486616313390763953793715868487),
      (41381377153395203779016869389672438884150555548545067370314805246603142308478307098789361514, 92168039840204614065295983501309651620074736094795837426277894530946671510785157417119234245),
      (34564305696087669029302445977199554749753661392024362818906635562195338047745456069196425562, 82113124002922738407495917925112891982584813434385524737470218312404205883480087491940684216),
      (76881887364512126382459467781329230365971549382208773774579260922902538080512523466599555482, 0),
      (86307875612033989504447667840927167596612617011483070764742860656795740756662124111437916373, 0),
      (50589022859241762624299562084020479321587691464061422874301859543110823680422305263246162551, 0),
      (30459035757657374629919826459565704731876223322789698780077485837784153118139241307999578986, 71971072848957069589892132886789397709577561392316033737230008309018899576587280096017775293),
      (60224417022911635599610252865241279180582078097175796051683685462093511509789784160775712945, 0),
      (78013082621601714598346409396037856731286797473920945278793475379787306381145512867945697881, 2954226271645073996950500548210055065705144240275117209761895762074671442800388486567786553),
      (31311846828579179750142424716169714654128769223080518290953815493018480337873410996253733077, 31998362430219901986764978129035266244394257873881251795359945119901202816405297040031462605),
      (66558452057573629135640845354366221846895560975622399443305053903649986305974745310481483395, 12958594079093395724509306004595664765999187114473069282261521395630816052824174308385767027),
      (11400593752694792355608659043688820161665528354733255900652480863997313636861173936671840467, 0),
      (63535734142670411069166352303789082440362305881986456157489628616469868334940892221006755299, 9951417401447665578931199812449216798463589857650859343042784921732513176024465958914003502),
      (62644026727893616981945525398449270840387285243246846488949079439114026545578353728522372906, 0),
      (84669570891456087879279136959322887837494972718737547762592159974980725859427493881784637755, 0),
      (45606474918590773822118972717268884923653129795116996753632935226572814787932592589840210185, 13693242523914634629947271791318037250646108394381569650835116009518547474268739205526674626),
      (19537045971075759999465612482998585920331634206383385432080171206569974710172177832083740266, 32724755970027726712766775757205895308278938459143643096607803399678740912435502706014279449),
      (30908794449211879861054360333858817901907500318394936020516918859723521144468693575140074653, 0),
      (897553718339477946529481503239722142854415260699386245988080671050344410009914650362793358, 33477342915508846120485557914214154345503579233945625541826042560540729783680232368724905081),
      (1826060149669254550931459682720307795745839723838336710923822025901586913316344968199403309, 24903466265892991934437543224120151493408172297107840801143562389658519978050751918888411292),
      (46444103320464893806197584689902076076988452252108069420967723248052834536640600323940907579, 0),
      (61854269410859559827598906182292240098166277174493889397596381230708346980858439446924211545, 0),
      (46867039895992831246719016965848205417397909385780461605864326258783474761452040668544404471, 0),
      (60896805153515980719889524775030996424366952193896490565046359037524087247120940925930614317, 0),
      (20392314142794512509288534852266014808915019303952511357956960149233616871584311724786235246, 78410366407102920028025024707330232335977435379922109779039647631968753233486165382639923968),
      (62026930689774779943602019475178686541578194225288159870119826551543602056302332854805145238, 24524608756075769331624963637177000267957433232038520370817684634214420041550335826317263404),
      (56139581731335201705702939258801148342115253579631290642270949527943347767519509190401225146, 48497180084446209351185602218071988838779870455069584629771058502185491776801372315844728145),
      (89050332399012795516393024068827217872385490172761904840368596695233218888972069237033120205, 0),
      (66158824301946807936879910591968170729185369184363425040372465314368645456425523130432417394, 40450718566565017834289283700482890337993846792127121519675374665235932432372683695109682561),
      (24888169971884185690089453495459897347345572738844472734898421874785487035597172415344840426, 57665708519039681332116451153438466433297594556592380008228006321714497866255502313411569706),
      (42331578240287922066653790707707291072716506579878917786939032049329375593226447455078896256, 0),
      (48384316676951756688611586492608494315129352494607801839358693742618221169602567837018825432, 61324431347384840037568183238436158671259751338550384759664314746003144814072875183344574042),
      (51480639577193110076681809183664940055889345224248813769043618772773345540328284055198160865, 0),
      (80039252226577548066411675614097215408066701180095968695127498130132260803547769106226758385, 0),
      (46023818822763461787123879485426501237854843971768263444301099866583109296461218938885580658, 27812048145500969630970372243025802623074218879055154526476950723226828944496428329824362524),
      (52672526958280550457107020606226658674468010238363685200898539956464194701506298331417263656, 84667113173717430631431774857106416543872983319017865262078449785177748760716956129736452550),
      (64805319479833609486544705019109924207692219220776163825407112964823782742075144164159173032, 78821790431471283085778424330668558412113826824182928355293501462936156632312227720866080130),
      (64854436588151061274987817582091798753416843303018222687666623376263997365955139253453865851, 38767112131579984990079623654752173826172909682031215300358523150314290906006571948026352613),
      (1797951145265947508530904698678231670199491513682199550902438134578493756424779547333011300, 76908431891487880783250426377274313898076640714775297159041690989255940923206247269501801164),
      (59093462411805974754101323297009360153685950265141100775419994887520541033846283790383730947, 8710279188594329722388922909025908498592418160877669050616701468141301508165990885594722362),
      (29650289480832690390061922069788281533131590015874215709936163113458831274063440662528276914, 0),
      (61473226562562662944934792703036364411819744314868802188810654950751372390207667146948753688, 0),
      (80228711008792018703814512357271730425694736589503254768620210688874828621734964305506681916, 26406150183754041395783362793007204875724157257270050250193038192174569459335594887412058916),
      (64223401057250876749182687009623642588309722507113742091012833312196985708768255127277794680, 0),
      (41750747976703584508690886012247804352731877624604858876925985433849158403583724979205011452, 47000796829087557150317225263102392393355917236571953933893592273509802802167864652988750000),
      (19746226199280176955638266256996786671430883396083636770980835532940157216935830924899270566, 0),
      (25176440241030530774599483778490342092025338575525751691062095203360918962355340904699905255, 11902811464091310235476894532375292399179415892143634296643769393595184664660214807280053557),
      (22572402572977459589186457835866933018190230845820894453658967218054007014343502021183911981, 0),
      (41710997089524181665803382486152692919839358858827662532850800685882466886988400073177261972, 0),
      (4635589200904119223924486374845111099440385561747328981554996276620515280369331733887633448, 0),
      (36732205853481919838449878262139535201125045909774124168673763649625314608140723165359888602, 0),
      (84036969434246231091229241282831059355777407184860523185083953005117963700174147838519302832, 0),
      (47503542659035699394547456229941865881461657215043494358903533673640473402635172216938330743, 56016802197221708236630610415758145710036456978088964361933194087641645326892600079952288429),
      (30799171129536249943364364360863098729343696500924889489264424437434457132421427604597099750, 0),
      (78262212720547464626631163320899209040409444811902126475872562508892547246558858725379173025, 0),
      (31151668617052486566951847974006924979454674508647050955380875202849172069468513887341949896, 25004298974455452937951272389476009113014949455307241369576229946594837416236615267861918079),
      (79407154622809049152814367993823835263060884758969042346536304347806302699659003089355550485, 0),
      (26206207393765073830890039598491075235032759939464464622063764909577517027963637764215769272, 9442782203101234838154052383694813851773926084618378649979344961433090240239075087427596350),
      (88446281532505834466593304706160351513549520307521885873102619208992946623091069827375923659, 3212474072039477241520985877572888079020377714607300392768994400568049205319716712682803696),
      (6656849140830963055384041422179992252561693624056720069551624182166102690122090715954639203, 28058668295170784326645658771232902444632438709155165210665975454111165400378030816905545616),
      (8128485901049762776981679134868526279693860909841050226498750605788300751601531126850986165, 80427235109081353597426262966978975710124420354448838501073920189203100878725866294172576337),
      (4070624107251548057704039892437176758149620371078071517921017968732913805676466698961538598, 0),
      (86985625517463465464564057022309048938091862111798566938879402485081422275949509914404311525, 0),
      (74717088850402983004978899255561435411897437200226951514353739196939148659462501915098307221, 41895837617730956529059706583105379677506421049277973298987771181963501379608204091098517183),
      (341692004718347322093897833951710316629308504477253606107008333416665218322191631916382410, 35415405145004095237631035860101199528304404958750858659060328889091872101662761989774896713),
      (59040153963676455044947934000915145521892598934179441893655132948359390885482773918985993861, 0),
      (26835867885303194421190755166365352021349626845840627086454272712216353307375306078829875305, 85181793068906352484818330912869658368648713184576667284747248695953927293091955877396412163),
      (79934969630622450932950508733453987596513886310309173233157981874364625043553309366805986962, 0),
      (50871089122549744819304699325260173506813907760968823739668929046554042381980357368705102287, 52613600797102111425381438052817462193201179843132739354903666039242570153529463256292045383),
      (5107292397128523541033410497674973989831437022539431532488411099149735056498711260878747860, 48929195149415471821082649400400949891444395952840165803780431993072058598144088253396056483),
      (91954709742602327880355931846452239808390889397159657787234909246099099701229061041571015411, 60081303555849418995119290321613479693814213877886086889792038354308132023080582833876083610),
      (29400283603981858717944608016520641239370387666048690839158613776084908057798497133980668876, 0),
      (39602796665758829597914637007666244768550793095585363061970397637417074823089860783977827546, 0),
      (5123554467860734085010904567634283234145714358877429615470884499684039002783542201127071316, 32893542650288088220268717409092770905876194910700439122756143384005172754172570256601905999),
      (76254905301877902730266380948678679824931927289029472127129995668638448172617001189449815611, 93181345362817106814563858940548225319823837056584001860100878134117644295022915633858117604),
      (18071263183785264975791339504507438279189057233684563729020615526837624043871181406765166967, 0),
      (63923497893176437144949083993949421586719144388625684752425025952465061839631417490778312247, 0),
      (53710766214974903817286270888224620655228679531948184402872619636689904480196878049081662133, 58312601278497851977207707953979790371810202929313493081426909050421391541751619225353095217),
      (9973850924130688737492970653304470562502005274606673786273301300216050283678778192564276537, 13952092923676610651267997260051312347845723211623302036347067721668585946301640032551156733),
      (55781429709140979995427210731190817090177679591593899731326782276209791594912321579290243597, 43198086884914740732152569579047494908738125566936836798247822674202134020357039649686107234),
      (25643868450162576947507610505178809073524254627928470729509737427885170350847001668258457906, 0),
      (84062321585769426782306518470481476529508077497486739500995040379012384475143547688303492864, 8983110720076943721229400678311544757636825192892141757301071066018000237245898527184459818),
      (25749611643424203955762512921883185616124971778036161849087553676090239298348155828439980623, 0),
      (19213653985690363535467719244333693590401633658180103733793723137847789482869434667269325304, 16819548046447536646523634526685853194795432465826278886059078866928712333010323205764812693),
      (57744644261203415619883182153687714967062015551042282815304138057277420687215574404286992390, 0),
      (65433322813297841732982416476810593895836030458936262443424588050490899023115845850627284685, 42806900204167635208123779202744590554811102166611210103674331831935289702609717923402007247),
      (92097315755008186145363731856815581360472485779703199813536186190705847646765646332459566080, 39592985604435213528241412306761319315914849805834369148699328228107673894296737534048737525),
      (88157355622227248278051976903279218157345033647436615688956898477292455266315221944873223464, 0),
      (65363160262377789956668167709865887707928126118751386477836533903272601860653721187203207526, 0),
      (91582858589440590216335948814154862231846133995099303784196729775109073206151754577633724881, 0),
      (68218099664358040043736285300456685814784578175854326337459580979173036356855801039868312674, 0),
      (74698959341834200791988652288308187792982509735304622676586577425873922666983760680352689829, 0),
      (84827632526739414276248326723370558465159341719101116305963653774943881560137792541928242765, 11490339990529201475468318213979143305326274633675571165962858393049040524371212243421746983),
      (81697674424906600833096646705032077393686975648285204083117402114671349456285047086978109291, 46867361774936491897579672416457999148913947216226284587101580051493114396677529665075443825),
      (78754297106833481958679313853892889342808980453128895367562984201596865416468219223983443708, 0),
      (35930935417235396508066945419750277845222024995028943548671825655636482018616511776178955237, 88228395606836988782735777378375943380687759257268672512021554440103106032637728899739890592),
      (83645331108981044945850984357612787801319140050963133032872849772388111684284265008002702338, 0),
      (11505056582349005476962800142332282396450792681401714462102405772234392637053363119270367506, 0),
      (64555250431507604407250480074289705553395285286817156665816767702355900094746963867574576835, 0),
      (245190903692204986597827574217047435824776491070297748360289095452052401443359836552320325, 92121774500645242307148508402839294400725693842799449242466317762551714746685237073981558247),
      (59943994788685751198279481089725274306545576239028210454375939710034558095797542653594775155, 0),
      (68895519083682041046310270808973353387926373238244782911577814253991519709052287088868284971, 0),
      (38723007674815529023751001141193130167468045355598151260743804260526668885966813747398680399, 0),
      (35408582891485033455303616303925982620719391350299398025245785954219498997665834501574055634, 71684283460753612402608435815999871605791494857389814081600006260186874955489190917963767443),
      (81010216392854187929629967052676530122382479006740007468920756025578674258974860597795716602, 0),
      (63902099103877599794103596298283430333800131119593751371388880713446937509028863389289936423, 81026127652031589501711432993342448248000097055069098937592369079224664620337492099255239),
      (33464190383263848375825358441761668465185467542505803906330719342147041997463361124615108335, 0),
      (22036069346688139723026264298131419488885655606664915057823561903185039372412378712688472934, 87405891084617565294845412959353897395646272430023207506020017559300858664740157565940189855),
      (33587933022447206382876290315576188943943069901038355258916645325426887749679760370401420375, 0),
      (14859563023578586351068003188060407090157417639546119145138944698841951892635841460493124481, 0),
      (54936647610629652538898621410268750272122043562659266861456334237883739182552578269148400985, 0),
      (12992393864740931931042506284616321731412613612572372292510435382311963550352988376095524212, 0),
      (23447976866605185510355600933700505149711644268065746967808321226681001699519378075031335683, 86836264314687020263269098838712593750427887404661187040513722085376480127207932689458715596),
      (84575637583693211326936614751627576619670255004268832951923654086491038267766559254391361372, 0),
      (33691571208865955927976949256783845731319979659463847793822459020618762549681277807920556020, 74045283407332516540625376440668407427053961557421053639116500129888283493893747475843727208),
      (51841256007871289425040693321664616706920695593115869295547042877148243683574957998330529267, 55003546173991863482983877264803486309888061864923971545039299578118546033956791719029806861),
      (56501424031757580510843404149598823759104257498164943711969182252675968935725236911247292416, 52437107584404717151784121759928327299921770829691659092751559759063978687556675623511164453),
      (42331061464672717965459992323871869831361390400496686729068539429100437954276138136564470503, 47126824242611882483856164026453979618374677374575248832407407663903617023052758004161405202),
      (47724257662405537772085855418658588535303487444393880579261453383133119421271345302121238916, 0),
      (24810536536332517313544853248744259340222960877384543475600595414565374827815940226659917897, 73632423085586442804532363317775169536744947531551762598140650868689507132680889692838642100),
      (44080386900212302584331778127760914366319955349286475813490130276618757618658274512842343081, 82547444768881059027914951381898095956510801389965612176579847901633980289437671686682680565),
      (38246722265723934091541875610295402521271060417922650955576702027165031968314442097782728882, 0),
      (82615945525883882186309297185424917510238906759983440432146129553547701664861365745584596856, 0),
      (25298187011004426343469490772352092660086469575790211133959482670069503944599334976363417790, 0),
      (31742000712177565197835607503376507878820236838318135657500237324428731563317450033867183446, 0),
      (77331315149229085646570547125997724578381542313264269529450156762627032249820853342781811140, 0),
      (73249604554942775907232078009086294140884125504241980123201917391029404697768066948212998109, 33599666513983077093460317631402613170469163311644062132591365489344374935895588870284452212),
      (64619079232460416346762119685506614257380709806404382730640100518748080351940788094978460395, 87943597635899844422789463835485507233955861909859477807652823295677877880812387830077794662),
      (50445082551288666536811528098248646968489503406840194895230893119529377457758112113381593714, 0),
      (38125411560812065644326034305136344700266664701357954195593775747292976259261919179891410654, 0),
      (11046193864933159926989236835811045192127808530366412274136446801564185483809969837501980728, 29138890975676011274091904252070227624544362923384378965283562736627137177951475692760082912),
      (21546182969650658924190423933844290390428292148233630212766649177362067483251771800305460063, 0),
      (43789723869505945267471902995259824250618161061467614616965337025374207074195199868673973712, 26545978784730296155405889955417754472489717198278914819419635639525999878645985651108677213),
      (12648649971451337943062235449240261827977311486201367136199767977876629681903022775536100307, 0),
      (82916856274865965972881116959924165015628684438435070737227983734748641142322244196830674387, 83529528910035787411504676430263632473021785846129563422422274919598769790544003834427834246),
      (44868837175751510780540620472878521068810174069134538069195597288145060181056179380547481752, 80023375975419262877763807673312274904599238027893338126944659776108407940569805221741282929),
      (25793018502386263358355479571335539607340221082545400935267035995411329446277214371111217977, 16369280847636812629128325866718917473752162432227180801222017934214258495305451418075157513),
      (70542507402709127157793017950521352035393782176335348428501172915743821310832843753104961099, 0),
      (41097674523994702828157603720928267989752150003416817028593764488077477133889527429651141654, 0),
      (18762721840080992476184876203529296092612608143596105130503573308898889530959808298195929821, 65651620236850938764355570092915060087854026283944165724082401188811001903084930517563440848),
      (80329834400779049337217374605339466129462059625363050803200440588383257801969285701869614757, 0),
      (55082758115670879044716386458582235253345215412158423617362686552214221918467110958055888331, 0),
      (18413573355137809679138416332249108904755781227523029739042627869542483160560903488622239451, 66450895130802190415819992337377728203193112174675237881405793002756928617330962748819295099),
      (45380493615203395939750624830588104531563738751751318096005913129170163433583673115321679532, 0),
      (85485551965491500071481397020187524939961555320166237228295170288933375766643011447888576498, 66397069214343272361968888031400141594495907182539559692526043546644629545716551601255688979),
      (61173053748414510661255710417457173101011266769221419758010449532983677523324125385953355665, 0),
      (69861346421316116435391747535851347181228465593758673064479161224111308725441197089998014269, 52550172490947244456530376973286011594081772268304437113813496523080440578946459350409166341),
      (43120663393947549172451369727209428486124424963371593159037066802539015606221569050017746109, 62575556684609905684505479880070021201915530609898569458777672637133630139138385896294086262),
      (68535831882820013748437979507468998186997637371916284627077536933661485616808792915789574402, 64946432010588362049856258863565781384976393035602946591414047660942430280003913543228440263),
      (7981564382944025129502373129291776128961956214936860752979154702053617633632465547611717099, 33766986390262625391264585781174157476755622749869003636699304019308621947027573997585447807),
      (42990781572309439704440093341193742297130902401119948995264477310076031992227996474578221093, 40263988553291845991048136164928210986242823274674211687764672313522847876205448318417257803),
      (24081981270816411237880235509754771785621179051026206534894589655720332002819653912539758010, 0),
      (55468753424490751676997451418287939399898022442690990356735345594650516239235805141365109320, 0),
      (58062424909304897693510906051563057581538537714753771563202170272576060910597748395124967973, 5105399285926395541872594742182874865895318847866388647139703751378523349569991909034043716),
      (53506723232487531514775924527045805682130648769533615866704597199903969277786820902633082254, 0),
      (35157083891196505359727709486372759846169504512269773758357710079305053064347560520945068843, 21777445032317151227260281802003511016492744119375652588569182130891048264011673585431421391),
      (61314614268461946338935142727159708372348407355361321926948808385823334048324570534343409643, 58887626206380564999542886334501288301091736015789799739847380392524368749019705429947551625),
      (36317484180993861828724882494942075551095570450532679912440124754995434817374739893581305334, 0),
      (835940501574930455504638215204591300605981110822492482198183678250650926207538013898235411, 15688240699573559871754666487977938544051067607442928466429197133269530910727401510330188443),
      (40889506849902666469278441847973922109871505634963494999963579783529641830056223579869389657, 61061810205771793682935887300880954082872519383988194616207875784207443388299803279389082226),
      (93169766629483909146935255201792089563369304054812220680887118295684844280419567622875131708, 0),
      (63895003535317276029646798144006677545114910941139415247730652249696995265099441182285173290, 66712162473675158589848009813578417647290240054644729109278321043144029052699879840972839219),
      (62461191100085949773201558907764250414196236039852096331434201987755101184097639176753533213, 47723793658482306853315380324772945046611621786354187910464682418101467849940453236777448997),
      (56957618218140127779673132326014600711731170258634451206515701340441518400836068573985394171, 33037971786579618311783349878310168476191743904760374905716072294458457022993238789414222857),
      (5277805686614593489064229984124091109252368064106108832114454278170473420028979130650231671, 0),
      (65954305783484837435062765158236691761388501752642800617837183092205028903643682357136901534, 0),
      (54601432078431887242150122440369352089093385745781648155609090247188214777530135840679101193, 0),
      (13805427283874935828428833934110507253412828443952428427652328186384722521004859919732936356, 0),
      (79966646667002588693247899813272013721944074758170488520704194662275593155644552304099410502, 0),
      (67140858277961496260463017171161504169101041074781844449684785266922383220229138248747122311, 0),
      (15324334190079864753546127952049078430149482642435686238593203899957543294998242767436660013, 0),
      (61721282722846803585525180210422358822131406978780379300811250245643902811155640237275356960, 0),
      (88046129718393706718236163756765258326084134152501849075848456486589346360991344407770616423, 0),
      (14716775831176208739481962566347139067994215487306208843873128471016585332526035547581020862, 8432465238993490981852406958805198582850325884920559045585625044765239228603196683317069202),
      (74749862638992975622856404145964954038508255501475796518103660723660351546722793310296688917, 0),
      (32235107232662171753210444832340224341856702386701705974578906699511344466355597336398740384, 0),
      (29044477508745428560105560328007631574696580878533682987536388112710637432738295187375908089, 90660079834480603236788609514065746693816072821573734781205697631026751613817978009986388026),
      (44366823473353943639029454520050885669944162398124072147391050020708216274517980171146340013, 0),
      (22513293903408446994321036349013297835213981266682019480065046208122678772388878652518434036, 22311152617102514732889786668123184323900134306213739697174906225368367145733758350793753850),
      (87424901754324762439491877180964601386270087248958106198164101820373743460459795258953495255, 0),
      (12738320692939923076285978748813899184506866037977083185945563311790416427238786898107390048, 0),
      (67529188623679010076544394943830582099271832616534037843172993747373708731445603540587910900, 0),
      (33593800612128195426147952269890233488426904281829624863749832609866022542001479748369603643, 0),
      (48318990690637701965096549148850430743658698362691024145260590788239332560903403602962788796, 0),
      (33652431225843646418177313424208327117926007339999893188076907188239079724103293459290766827, 0),
      (20304230072950396256612510434271300139000234031015217311692248573758100944601473426029969305, 0),
      (37733183854880236087692925139180842415011994540899229907563142583665686001610782048741707569, 78670508787070146670508837779464226859552938794940416328456137828034947826420837337346854971),
      (55057215852501866686916903215273922348013076259534324463360332135815673703210261178967258685, 15349077852962317282364045265295791173690756655747974064577278721219263423089565827527728130),
      (45822996915491988706438483007006735404678971425787074481487179728022488828376772454774972797, 87191121151906877153382612914480171367445295741323288198734059905661298953078962073673140838),
      (87866213439158669726546464992740829579699016802741026883921593444950649411660179497983890288, 57296501929638844381529064130894438395839045942343464724484145420003938186073788384370202052),
      (32252072863598277002493884748088973692895340202768991056209012895953736392205970805355749369, 30306719783499955204611180480595139967443690430762001222117435552265520265573736317650077342),
      (86764728109840427058198238959126387810951137139707046989862818208036345406392415222216316356, 28923809025578819796211020754415794663480999858716096696012304308471047605846095819826871677),
      (57731976288245503372900169709722365599920243780121405808758253898871902753905877440489900923, 0),
      (17187345135215608819065710799980735612789227145588686956669434170295401058967970695136555925, 74002728981688259243413151014230337372094718289079464193848673558752427857209056802918267536),
      (54913014178757845123263543689383724398439444036723106601632693440804334242494193192000164586, 0),
      (65973500408634284881658624907511898155930017209856655855016399894149649540512636278235570352, 0),
      (72410525138040131749646469895667351362938952576935627209177116184455321775331979888673392231, 74691790794652268375845979033500907514539802511323783865602637900327003896074524881599979074),
      (81070898633677085078198144937470070504554687134364740342917431364064239516737508648565921263, 0),
      (28356147544598454956627189300858521120936376942655371725188403458284547771611318651987944882, 0),
      (61797092984942273144114461123677613514390234957976330736515776170312027810136013407038242857, 10800892323571023864630721672187523792364227305605884648927074774445208079330213147760492612),
      (55810407798163092201637105687562802849007594052808135550953698067935541214118143175430555269, 2093356186176412556353256342117422244347327674620116208628320900298329013665150606358259805),
      (84670131503580886958581265357462258628731219228402319280315500119558498217758565354946891032, 0),
      (40633413320186169510970793033614167871202644148484983165801281370640518708204355685734020876, 13497363862482366945750405004358922449171735931849405011373591319504915570116195142851024),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime597898985868374161860803211842436664000926682859044045879594492724130727062985927592542932333430449127 : Nat.Prime 597898985868374161860803211842436664000926682859044045879594492724130727062985927592542932333430449127 :=
  prime_of_curve_certificate_with_inverses (q := 93411089089350354049915278887605374255774016149584981021130851475560981190421405059601178959)
    (by decide +kernel) prime93411089089350354049915278887605374255774016149584981021130851475560981190421405059601178959 (by decide +kernel)
    0 378597691585839723475601036176902631106128202653263188803159644353638896601938115732501437605113438487
    64949825022700248628607820530887399723493114823866005921642196967813405606599736328338801041710866472 164538702716407792754519524588158980893185963950361394700977961925195369901462440810021268119989918773
    [
      (173683379382536744494495087803489050344549661163130461190715601018469771612154740389141794217523552434, 0),
      (222696945024711919097168249888032870436625178042590017823971010084426425276652130462817971738063922805, 560695062122792604997121949107864029474682333546173228238008884824883762131736045279411246800096694715),
      (542946002588489013348334382869708417234792839187090382232237109250115832746065189695023338196704233482, 371867143081149765496070757704371291450970563522384672011472180573368512797053062553159834727529058164),
      (339847411393788904848130506483166235307272556564624447642009799496651888820712848188449348630203079910, 464800369015150465915398800950840862172206232503012907430423888582469181269435964392739410270132860739),
      (165086370133273195236592756679213417938136547049999289864271039188816229590032053009116732078502376490, 0),
      (293953799760649633920420590360374483453859878693963765921056827316971264317500046760823401966020695100, 0),
      (423537955802597715764228704499166554768930608804670891536263944257332450935613318627837046271990191892, 132661242379415382767432739377921085694944938245357374284087059803999400095012057073097460626157455787),
      (137890255580529014485007586497256175334051602438038285956337569687684008998206108726158042479897700906, 0),
      (39965574447997728329079820743751768296132285535533353993798369612646022255983125399443902722888956302, 339173151131084554786195803244052474411339404520464766847525696213845956660987863873239671113168815948),
      (139635425378529971516023152459207256908316678780718643670545699669048530304059465898132318160396825759, 0),
      (144147568058934457413186937474679030617702012719707719698515122612959615790009901862907050812993150219, 0),
      (328563635434761515803371067782141095985005612398666190677988675134207223861726170352399891525751859594, 0),
      (398343882948664921149233207059676134766075684994985420561081776761494861655050145142489428798271796580, 0),
      (142380300210793965731899876968851967135397402189279174974147286081428283997381135452086907287519294344, 329915828951468046444338515452491514748484968134605620558079933562427239039222032475401747767435965557),
      (342850436796366573736054401272337501302598327377270726803128744626118859374766847265256325248956250779, 0),
      (56080979133522369082166676400693452602464824770560764527540898480237025756499872281051343903324993143, 543727660030787520895622851982586180034105201105496059253544583557106045438744193487865546063363850027),
      (509011771465581303589441101015438687487739253974355487053887083935394563420293381486358110543466411086, 0),
      (27587484290044896812409688145967325448359169515310543654537951385319006063263996971247434836711262604, 0),
      (113355746800824941942670591644239964135612109654020847322883163824349379073570940216111185990306333536, 38804490820702453199302185276345243534762700121444512012793670952529850185654464249544367942784330973),
      (200086374610714551278351276193378579863968367706409685496178548557365504318201193248843719698843778591, 432367229558914677778473713852775647003930284131524687033500577713518896907044263394306862488363513660),
      (142660776326113175996112575161061730155415705951394453812637941774995536160533895792728638904076351314, 0),
      (570249977382226154351481548679019154471678024969580197466653008589746616049012828515058138457847629895, 357204582041824391649306035814779513941269850110472367424861461558666519319362592020029469440161325729),
      (54502251727459474831186228595039467855365844503480876610318139668069512255494348508999596453278725094, 66228288260263337000795748538206575281781353954332286115299039314651819810455018321370345097824244042),
      (237411763803255626943167761432777715106886100925636111708806464250899519257264707248063562623391908748, 0),
      (497911562111160081132828710017478739645664336050797272014274699672300220198771646813596848203940365300, 31558943635393203669893049375197223025652842154318938027234267628639822770252042804545669687086460530),
      (38217575994909155583766086390799439345409591468353934145246971630045033322528717747107437473794377814, 501714575801446479260663654707866326743214246871600177988997474568841135034920402554860269312167290612),
      (266075306668953852051785643018177658440200239859439902122255833237962449300191738802422017241689021037, 0),
      (120801004909291279594603838284505492610870368370517840829623803347020553913765040936090920326275635649, 0),
      (155269259285643023849163116137865399923715180080192027949590933986019033194476535809970313155183685843, 0),
      (415190983569038485141056828369204934568849452671918091239018485121800582672844001846062714966366178572, 0),
      (112456377332829578369388083828687045774801444985970631721981947457551491653583340014675492120853579133, 0),
      (418631645798229048231552231075007586035862898190836750451474577445430303306689269769084313094741715804, 0),
      (92902324994571031109720837718450904947340514020096507352258828931358388157908631943244851329882298538, 584851744170304827180426272171084882466441978330257638703414262149552690550500647849191653963472594991),
      (299673252900124650822709219695474902784395769786581407071322104950450189382633208852351908168042253585, 0),
      (4447133116774293747581831507320839750063600134673127661944880265983273433525227880069582173227751387, 0),
      (294454997226895130147468101583537881672879880315006101752703403699741916913682315230197232925230714782, 216600202826784905176775768087821785167665245206979299891883174691904758367431307748169567546433812771),
      (54996656354041747474564569330032913308027042564410323892410864638555537719504121873488592786819053288, 0),
      (316235568446374178148089442230716055723288197011409235321211904717337233646567344841805749308875477618, 109321197145285558546908317037440755730376359811943115632802268176850123401193895272277411441001625408),
      (357254936993622858139113398400095671905989058532164454818729492283907953765327117023636969336302394047, 0),
      (52912967817337095133903481052458484700101984257222003182317403264533550325719813316247249738340590559, 515007433778789269262227160315261405786531938207437310155367890563644663755484171111031206742924829031),
      (192967287242557825005555259447524810134025720596506291847937836095086567824693715763911549284476230088, 0),
      (551365382183695129349326633965173195422280138429680915792206265334940387258337700300946597291797942612, 0),
      (90487245237349533054467723269086870682196575800046331916578112237377918880992690192501263599061996645, 186964378899669298936186023294662878641669964679367611690686419368516709994680595988855251060903526255),
      (521245405345718496171800564196433671056810730914378816841939250607374553935465452547040630526793233971, 465415851590208468166164899930176815126734438356196304634206404197484654792457008147038713040045104884),
      (587720446017820292162241254776823612094161980070535257996420353491440448363878944900075250526336888788, 225163395613943940444949703054627275107944533953709791981371940320879727634252482495053351647856516953),
      (406598445450279419633768994633039719506845644015068913047165516063066217447604101130924457055830915504, 356462464801891300898725401410097554154784981774248728069774488052786144957957070738731721061115861985),
      (525903510954361347386122457677499137257398766207296750042290131680421226381321334229786173442865654489, 0),
      (384934446766350945393161954538127858937264201341696325077258949212801366799169186412369823004864419725, 76770400907881508411195942893866083577275683280974712730310962854243318488314262621324997200878035341),
      (189932328954126710888444991488579617981904079030936767322963987182217935434903482756689060079031915305, 0),
      (185881384410313370133092558777587335046180240556085458160539595715671400013950954690171086466899106897, 0),
      (45758344228517141422927779999895521026185295588625831810964519072610725710583117699237924416290922288, 0),
      (288514824623871377457250124411608280933863162821435798861936098233333346729396369693123546465135982479, 69593612354662949212229342154849035773169700314881411102428768634979064359404717277575862963627612454),
      (103662240343814805203075174503710399268469388984611849172546608620915126708563009609046750172984251930, 327245747028500352529252013916097523275829642830144224242100039584073836516607797836197699178126142655),
      (298734996857158131339917391787740799585352075182337179778944647942806794978610812987262562202819116443, 0),
      (563217834075762104106630021895029080143500212180504798845611029325178067136254665555141458321175564237, 0),
      (533445147786640298430836099504909018200206318585316148130297836419695977086131457378785364488380591994, 275231769304950484688968298164113252750545978703576340016516374416363851997993922409684546195304847455),
      (35730094940751731583921195352120448077234121623895983074993960769450521902154558258216099459121514600, 411825437362136989041462683104079221838592501335338013484780836333828623449207228939656684200233328542),
      (407094544278687873176113803535070803563259720663930178059799852806034508002034341309529264746234848745, 24808892197855365863756431823264369169578970584090965299827719379215814581855262319415029049258040055),
      (322791081449266710281740460947470908690832381268067278779178434268447510859621827569593774474573581900, 13003657535429424845347067288844009343836690593657519385038769387535297576642740124145614574342717944),
      (527419722220423232955960278017978516153846823148394830705989911037965395891098502889345682435048355814, 0),
      (71551726691698343608446584635977759451105294041328665173501474914563468469648486060949428090046692726, 0),
      (41110310690805104577172316326289399900472864791745016904655639856385241295861355510603961497469012703, 464015314951536638960899135506370695070531925795373058275981782002052068474141192327256015306752921279),
      (357713621452469225658352791093039372565178566567603172853413154665847758498898160934231497955040095761, 0),
      (479156568694227389691069880452503011215163820483718123096684341679932147333343482924093728442410505235, 524069937239030645909854402004232515285031111817424081069183564552715227471670569855054249850569629299),
      (541176770114637476363854498095124059609704829757916691772573963898169420835596061442097999498158918553, 190080224608508280596660489559527856859284256946779790114582157188173547595547646990487974843709224590),
      (264072652096013832930975435231026945854632465009354823291484374609748740671416722307856559848889443480, 0),
      (120732623868492328661127876526738961653991609470982236125254412380632386720101913588449563444548249316, 206882616737873796834059236282894140218110347890754125674810402585601117024171963377981876112039911842),
      (86911304176418927392180724673981621091442429646934149285647992303330483721076201174350775074112092747, 210430068317109177226271841934446869595362240515236026334924415053091588921734272017308347859283902078),
      (508739588235697802894605015020987169542176946619927086414041711983558343281804267049565158376147389367, 0),
      (12501132076616314632939520363430008821744106057686962442312638354865587323309087943753341911288094804, 485062013300439343232256277475807675018260473688342354295435196243682492584380676756245519402510955729),
      (120185533265629897204417202988930453014219092482118188992977637656542906452173927980848163654553769749, 436805530374685361732139009592047787147286436568948960165873073728196127103336581296080681111680684254),
      (348340589243831639376877933811715220704772819249935353711948964682303907272931898767570809835062055184, 440056240057856750794852738232746454891165860586568728830101922485264553525476246101024484225665776040),
      (556733562628958905770308902203545484548797111434677151411492427261813781077477688800103304003585352754, 83318571828067662900098670665025530122047301964780833388880282317821018004294652611097100556572596849),
      (178015947610274039265515400374615755172772464835741693169888022094145764473537796961895974859828796461, 0),
      (253469738167229649663346886078717133873956741463221993684538548180974188073042864366905217883026913595, 453627419978539853391818912778287733879244256681069692878522475918529261893172569146055226820157536018),
      (143265914055777758718433842390166290911894828457284159894390397536300599344786039588992795984745484559, 0),
      (118409977394147505250426434561001879218186243372229683619821630979203509979664798195444688624906217322, 307981524772705552757163825608921537260875424561154002675198102913339283839696901290866184071301385493),
      (545000421441719304035633410874256976317578411923533841763056112372736750696073553326236424284350845031, 0),
      (120129890441492016107784013864434811551107948092344049396926695724710411825673314653069997808063079344, 0),
      (528376391911040776639859800264271768485924485259635358399409852348091019702217872728431231940147466458, 11827510474571157270411088246704049810550729192125093571974470140489419269462012558309482104680049459),
      (411401258604706008071937415241377125023992692534911778866921554494884342332554863085855193298802190237, 302640133737409052539147017870166679810355253587439389919418473135185426726278415399792437075402841214),
      (50258545862227956810969997352186445456351837743650222348265845707548462700804146116079089740590753397, 0),
      (66187830366968675426304678175264913046174387168012453473048784355028785609603119124192861656020726418, 235461471978044719538537956887897773680857988364098413503087872933661412992364593015231235262816687102),
      (237520370812897513802488890036322716491248651326637166811865106226176841919162446493476129766644201416, 0),
      (180968491398566698993525424022356051512657503394473122970681546115769493107059464631285405539270334856, 309511349908816154964510578127733666818075850507354692681058841585052914740093595183740297800800764790),
      (568823785243124930794863084446031178327246019503223422783719347449726372872661808622820410019367171715, 73573081833493081950823977195992696276801575814080881585387703590889782161416890527247886987823215454),
      (99231632361334004092769708493306200865473144875096849103722142940530970573493622130448311491362524555, 0),
      (395144350158214052516770616001833185262127537045369020064669877760577173500787588099933741427350650707, 0),
      (374418552081739507052695899100146808201962587242230175122644412253413350046239546340741875332290940318, 0),
      (344079995972572953240600271172307314443110384117965100047740024195215702550540809008087960858488941606, 356447159630822660128813141984182253038245368739383321405849110691337391778254839515958174271268269469),
      (90345616363431909215110107566199555958657235254628965783636001861427303236997937006870954725581984076, 0),
      (560020199906541872294235959973852638884448371949731980243317123026001029364089953082705426465346112270, 0),
      (423372947275440744460574392322457739077642954941923278292130986509158946871874284017727668877226627945, 155474092498599047652955710652741226655807460028135166118682511310875616814967083542427993435936697474),
      (353937053344087213391365665881081865768999073115587304216917654533524626205703839928188200757043427223, 563216674629724148133482766204904774841629602444588431556436458441898958799282126483345917080981437570),
      (338610940734766148967847112902089602960342121150825339231553751050189983738757163910029161385332149137, 568599550910549477510903879886254669533332669945951552092560712715547576152184198317415014958708093409),
      (156546455431069539373336414601796999756182362261303378218075857585021454260599589150697732759712917413, 498020221862393867403792485576396451096459771362913419195577565000568030870667123074480679318956995708),
      (498233423847039477389480525086910369276328584648218623302683624489512333090313408282381636385783990896, 0),
      (414808534992495552495944507362529777029395567796306329226418089801312032982389267189226857260787276365, 0),
      (205138945317930990348418738959538533951168910518055933243116159415613962708983022032749048387377591812, 398715021825333117499141664837312782121436720310645250301224923581360989829625011892818525843997275140),
      (31324007807664734749689712744505409899837144751755985082692152455272793766322614497243132856711513567, 0),
      (187585405692449280473629526442021535650262159094306301834869431786498868575880928779863169680002731680, 0),
      (16114191563946560267141943029506587325042666003403592702375509506237979111760523064110063308991283534, 360242068224560765692711015935315860776205306646015113902504781976740234831591251894259460543532238687),
      (433732237488098308218638147181723752900875628678388797247121602354712743752391570241730245710074982401, 0),
      (210989146110707093490489335458546603437062894702200160813229729792800080615888119766624466999128248145, 0),
      (494757259451786868047538305048647514646504060403756480523090412311509579342626039719641676055868816972, 0),
      (352417531386602499729869260627410216806378018951314042756030304093225873776004941328491533501962586936, 0),
      (360969300083011715962172666778045509227848425907721198205148283657035451877880449200975433695268012011, 571739409305000764447761102103814234666373451010237995752794381801006299446984492410666873473789228673),
      (519729242465720091786817180940600499723020848425759326735426761656002815982322413124314186543923812067, 0),
      (330491630835612518426713194383564214766875409535316729164992430971123180405084245211741373092735419840, 0),
      (315477514013424264853823846997057359075247851082141556935869513854222272272702438395531838384849025522, 0),
      (304340858567067448105263214382236770978121872560894245086696020732529349872026716389069560559982585344, 0),
      (93662199565971334842652167574647956940863080548718252663558493991414712626804480701065819063796843605, 0),
      (126943020455392967209384729369555968466630610322160381982026044540480875736714318155271932034573156709, 543947714122123260042905042948216037418104955494522192906810692410611899610746007407401457281906490345),
      (299839584861403766302640524734895930266663724053068726318834533366872069382977110280946609164211744851, 83151391517464016924180525692531748678401715498791032537234722388525829608061277101764139358979053784),
      (209357456438671452804244236301695201358046513077517145776204688745612101372998522253772927135408688405, 0),
      (531681281140551591558362715721731989722228033938612203917530805745259267561165151325726116482127771123, 76414445335420397173345755115353367476083225351877801718855688043051972371494674784218866678757492596),
      (370539108091229301031406578119554327678096649006813462841488274268345330035126366560480037014627020549, 0),
      (166536249008446611038847315099959951730455267171896415971672992211726545443108778121258574767136404588, 0),
      (321398766668864658089111661478910585495017000930109038250048300361271711828173204410249743156337002201, 134423229864492486062086626787708564494591585115105946075549179329563126134279638737041395139563882535),
      (150131876012095872654244771745839341031482609099887684565794466194081524643928956365752184281492009145, 541746233589327899997042569535066723221230752866422304713560737273025133743648643562282087849120113450),
      (179364413866984333836742819179221055586990810218647767639467445671809875013708192733126417690469838339, 0),
      (559286963185365822640206514004782371364424678849980494211392597319590162074035558571371998347732768589, 124534934227000469789958770691633710967595646757763383526137371934777249180899977105976232458296728994),
      (489105421042760857255448990961175164912777419932356710279596200681828192159870161611642239150254680840, 0),
      (120337287228138136468556163628220818840195604041168979228929399139058605117696563748523110940762802456, 150265044956533433715924742687968116968331630831981316283275288646342007944275122245490862708770256764),
      (84115555367705514978453331410707769337839421614488834040262951351944867579610524222636351460087531021, 278689287657708629551426217320523314100263848658748899613411597064998152491740953122719746276363123594),
      (538458955053998824202177148103657362414004395263948077161756955326273247531897413767089155040064327304, 478338314621613741014381950505317692662283075258448411369987825341994082959152952152244895237720911490),
      (530739829739833460120631276059952597102592163553561434863702170905401457986070363731795447662091591493, 0),
      (219524118266547209847204685826499869629852753459671949256943643493292221202421439492258457618141380855, 424507535837980854669089575201396585362348135959424694445409852646029082285110821760382732742876429734),
      (188222935435996836925953176081167923387288908211526912626265337569583469210440175613781697917009053688, 0),
      (364550632528558357907405993358705293493589256443405324531185755437791799101762028733765319699834044032, 123671862862180146572074499647593432036673505216686825475093621668857584197625320956409595302334464870),
      (453488493015333226855089720641778112762461673055263983108211083685193709911653685925238096445829046344, 92257425136790030365586455661585032551837504174245422839430408113916357822889898496607144984323886559),
      (315507720764408407102825670735668116631274782706702885588963148992269100914720567395735487840702540942, 125815400823125654852027465140330575092986311926953394325740746034313445866105940955127642979443486636),
      (481016469184354544985717066243435572422673461394333717114644796461805565785360985105264525258149645953, 88256669689668138229747433204796768801255578325929977300339828356432507455742583388687618101058257877),
      (552195623687505827153568572684623923702618080039748601728435458629855342883512292480926966265670532712, 79053061872776605748463432271308306888880450620396909895907089274634470831382950587513403839195696183),
      (387095439317276185002322583161694642491825895501763001349921331624078416152603340009273611816438246839, 0),
      (279265449930116933098624800410776954429870414200322966606233664160954490232988649436491413936673349874, 0),
      (493046697623643762910276493161672925323619896473985913689674371902984645438571184532802920193961293650, 0),
      (463448545268326940538708634338115030063091659620471162395236569331677734466597122595601242292916344253, 0),
      (567028664437113875437618525979353666488999349532212431978112582468019011993654424205764028083939825723, 0),
      (368660847779477152203053991403766384333665315636824737657617162739593567330552759891522294848667050440, 0),
      (595301677379044251925775076100835877030813528767898645877281800522200749338810934220493257835064720652, 0),
      (179045065324385130088502271201886826247769822488833233221506885790310315275448155561532589088254417743, 0),
      (217524262501575144840476429252882614695848983822004774370792914235678132688779153070244932670927901740, 0),
      (378497838366622548156098901087572179645438674874423732422748856192340678493381837865546519000106514683, 473892029714161022374869508631132062882291309415942929614654960071962628668598036202584231864503984789),
      (505250368981786089182902761117801509124101197907120114303368850258160974115114740281609929128607473457, 0),
      (65546862744899275791666941396381157072334869080979594424060437306139875049779980274409883242081207970, 389236428196008808101770912195756957622690822338170700766014623256300240273743659182309450231622199718),
      (525014905347132435534026482817124530735499679509564521010655864919112843924106794358459631378473597932, 0),
      (540833215841659422990152293225311581230951865116257361363730801994915375829866146531505695644483216999, 473341377291160281049793023393638554570014708329472126568847185988270416301421560738420798303572188882),
      (37184505537792993005481438856287616113820946659812197214783493194316139528757161100486890862855482613, 0),
      (20309841052613029299004824743796138567698544092013460165606252738882120298233636763105747175052493203, 0),
      (507030737239395426526075210147131007901004486538380799936728477023294553464055310961699947876705324509, 220590653533345126969993667679437204242671697268573605806523430593847900201381650363704588829389998493),
      (284130818719177904342932317539343661102112157312089517476678518701303504899943605281752308288745742679, 0),
      (588375157868436573266827321398308232882587313451783923626231364377057012936880994593067399869008277155, 221216021345191152851831850739387170510211581579572764957640201892955143095969392060203143650487041443),
      (504587077360994868832899836431053108429392786324372506780678571734781302523800536788928277722867455227, 314417792756739629200228514093054883894560318017148510376371817684723355234794770240679494164097492027),
      (544431719724087305296591879172338509173724988133034172734727865480055801245546019303087636139455454632, 0),
      (231575326146202114266023889334179937979937082241206334923131979246626005889940373044460927335646712928, 76889141074897166789873991448322328214450174723659056076717669139916277530389183927225922829727560918),
      (275197838900215033389216903895845689594055684264665147466595902148485764374983622094293617851264258560, 411735344096275878443469318557190659619308047711316132092166347564936980256097585739686260240906597098),
      (382620041062260375443579476626468265446678165778140360019612790599052136187100393072255642916418369168, 596671499032763793154707507682297429022942591173812331556570656357469995502773394683237100292112268781),
      (274220377035186789487973249519844289322408058718618409178782417570941323459620172822843457900339054686, 163287918675298919931153984953853558232302324178353531552333007040886922785266074588601736748813199761),
      (87511501732722019586398839045155525478460192370931900577932995846097497728635452969405235086346950913, 426461016939210188159384340909300324570512280887172656388946283050035693034920235749948486405950136540),
      (384440643774507959727055945050259589855339357613468171034072799243384160066498760280134340986664222278, 396262687154538923560633012914675136671128686291834048048145739389821845749206403278458988750891994930),
      (286929269709079447000809412752707120305696655270928237829567165486385701525855666920051731056059708983, 0),
      (240499185311473112613372896614449350134429718070708678863864481560820894352339003218403607066010265886, 0),
      (431049640828628796219051464463283434525987924203742046720614302369525783317517678473912293044862587548, 0),
      (249070184116594492517254776692351271333884843963235438319856886174986063582330482538782414021990861133, 0),
      (164863043554141856506188190467394624988875631055632658581441869573645163411674300685564443516719673365, 0),
      (490462033666829495956250577486605565887433876338017504496024748312689553438866048899903280599878911711, 0),
      (391117676324778111138116888430588105955304627851044699213164667677673390905020407045242099911527476106, 0),
      (509492692101357628646495709331239711357542862687150403494626362201788651675122060609072147480348554592, 39916077002158646552211705632605642940502539751456838183741806527736312260744611548013654734435128046),
      (529083041150500777173413335320013164233891061009609999395137238629364268168552013398048666087343734061, 169580163631055219258972822838709108847116735084959648233694938249625845476333943433358453427714706926),
      (231258372701194986496713836823719606042817034822121298576621241735593462381416080415244803414938828984, 0),
      (477791155231529035566689227397188534626341083255318545789214418746097188903972790211460751964333183309, 0),
      (383321175152884948444775949703013704153826098265304473824152319490850232854321306400623775108546151883, 0),
      (26922265695462592618723702019272854006290637420301968004616009381325366562685400834662004429115077896, 0),
      (166300957225048428401430923473165742015659293680320899062445197590163621204109217193383762513490108062, 11732913346883463547812245080486973211589110381309450706719264085598223681345925320051279992579589787),
      (375520441600599199603705568908962218815076402184190112278013058879048040877527235529662240492480746631, 0),
      (526667764880823134272417186195177363232523645148511163964339289637289337822294900405099946125996297980, 317675131387496286641320432654426930577830290444516589571781888291699976542864312703626896528943526599),
      (106630375102218894999307633219767204864535121226977548428574143652737222170503620893095604345454488288, 0),
      (459680752845453030043110854881755488781083087994551384851606885826779889247598780845229843476556941168, 0),
      (470597267094041278334693149967640719648828576230861893363202630894895712311073094918317273938614019339, 237045533848748009475692543144659696657620475575799533629480977768661079404017793134305154411520255708),
      (123507115682254225230264012816759154653813591511351116795637590652835568273035048468313568056726131211, 350794332586376823292112433261893664948778548244920514879022056870726980600448017511615391815411721763),
      (29487798947705855921255526997375395791501672404180711774972324858308951725688033013532860775900164888, 0),
      (283543939361947651458922463668641867069956971712707319353651616540970457122179578019081901561985202881, 0),
      (372554191009648616342397963104571704578485031678123996273026850467041065392187822613338787277666268361, 291964488598028249630212432465654616150554330346936690194979151379245940565195180961710085244725838880),
      (202287682294483609303749666307809740262128950251589765782874725900261151019359134732439650629799676485, 477816055166214958279725555624025969703999193940556116433702454551298435845391526170808190495736524495),
      (266243888247129967744941000943313795293586858887538852672310571556093185512002581774537562690603475137, 550304823013256605009814046230101863762713839917492500704690116508191545748427759513477666837205154432),
      (445441788954815108749933755688866551868855650054451825724382732237531020040605002431005582312817548655, 572756451889804357512839874205943302095942228208768377080144397314298550488197427393043822052362973707),
      (478850413220768146202735790752290296993297532162642873164191737957241420786483692252393433691491720813, 0),
      (342778744748803203559912153476944474290794037983268911643990462190886347921424047559309105023984690021, 0),
      (467612412519144632050051953032110655189780307817637260037412016150042259060024382361082280184287262483, 0),
      (108980432008877961341746639192122683130932791627785273063892044572388590532142239546341820823737173348, 293903058424642765100793369980190442423076817008198366695513011567983878427804271137824744900718499300),
      (305372632786151013692302474197120460405680797337784433473769537241017787247750508211781840819184909374, 0),
      (545683920375414772452089913027032033130025010240168835064803623643851606349433722670926567659247681005, 306385612524279043367797745233607550144571934821709695728214866299260249980088340402406335252411709502),
      (494579309721683739611909505393912973124649992723056573786224646808705600616492734234354771004535364772, 0),
      (22379694414686071527759622251387082686034412929316689812785932739020796140528237420267362316307586196, 0),
      (528868737266255913346226075323149552217323790428079033453528896816421399422057955996308460238109455822, 579615211499186925639216691120860400676021088433853784491493003398436678886851527853425283976759339175),
      (187795510320498577882401883464577185118831864719388318160176570762877113536051422677615782197467439851, 0),
      (50912853404613214477808698089565870941194516879277057592365952701636316698975694488118290154061017120, 0),
      (88804975584666844423889358375911802419976966210445726445392077682700807148536339059190447187448026651, 0),
      (101619230051023061572314357446301312990761226107527328240957329384662875484286601475078384998349706332, 0),
      (497744088760051075706344432487700095854486880675801615788157631994514500844536084051080719628350847027, 492016465325190235055339612669728068028736098916041057493214892245374338458719990445240667351923245603),
      (578210817000553779567136024453588628460697754585135210821992688583234341365378387608537986882550432229, 551800359426799676761233067936303131927681430679862637801570144335393424382884887601251826691322987809),
      (219728798363548510553186819186094290276680070897760435783153364020445020248932470538023867583289925056, 403507285589772800397772390751930367424655206505427309432180086607932483311236400994735388975337676108),
      (120445694620886172305619544734170787397885772660845724669865932550983079219116694597991348603251684790, 0),
      (333685047110801843139124455023056741635281938798250364215263451842647991542255258202558196141990840477, 104199044679036068271032418131844889951156334522339968667274960997233852497172783322523023172451096801),
      (319466292250055358254744268871683452351772431847234388309307632274986611769512765559921047689186451293, 563353486129574990059298075755957567579813086448586563440211364847826110305211368208829147946967438718),
      (400223529127830992601481973938633085050391383818216367228833849395222661008325003039399590045121959155, 0),
      (269379863379349347784961934948618388771478780305353497003159168435637063751833725288140833003175709302, 487496026072199402420573145972302680718065833036490054923078212022573663852484655998299070114896962178),
      (408947106721387376897800099582578714492405030348229190284455000805221845929114414553771411670132221962, 0),
      (162521228851853842427879330940145841118703733999527142846886012674742381903232429706271185902925929114, 523721978512657775208920493611571106049414559369759291376837732752468573904514047853076364906402888239),
      (524631895452475760056876022794425607590298316927426041980258586866208614102418135636308142919156515248, 0),
      (301723199241419731623493493605997835124738501923815257609414380528481851449835893070464504147980285441, 325923659556081041625263372884991175017484952052450363471665310757436284508629404450331487883113460681),
      (502290404752308651220121652747239132392221597274070519538906313381212841271846786808111937225681915169, 0),
      (475982228685567052572384044719949915307639774243754808680664123278080053224288512104803149001489230434, 0),
      (443786161787929510743884787285515890188363313089388001880382294630718638029339024670943361599928475651, 0),
      (401446567815599943513404304732231750601357187300956011864062942902970855238947950968258824548768216905, 0),
      (253432769833707961825134906695905994605752213008172195180792317133046258174937438523088920251349361916, 0),
      (91974186547894539593643135467966515689408635019115098139198475731482575425693442386530532883764646459, 0),
      (155125113063749934024851406824435738944109590669727203749651377275917159421960945687582513550303714712, 0),
      (276428007954675510973980589804889764654952558564640398055534036039027078850399650973895436241320498171, 0),
      (595628981535876640983108307462677559333332857360254896658849317588184905261986087193845582684844007912, 231881178946813392558237140445584878375024363112966554345888086124675800799584694061528990400895101769),
      (403214119173496202349236827295184672497724298563635501718433437197752604492765574245824566867122399803, 0),
      (194219362856442403157668970850893177843306328526632359615626555922401501325623575652014910502506647790, 0),
      (575230187129910958927577290879487367218129942364986218781412030667791464598982668344854444175808857942, 419806480675061113692804580924574121219408680239665133782802084148712844521192153682427004289466409956),
      (329734642450114107858723705304531112122605084662485603142175324709797250696768356983890634980487098910, 306076120103056284360751367571931328456874161659367152395981553591579302180368216547118431952357008373),
      (79175507170082793402272152818847147518751304856643298273690820986426655960153775590214102565119538031, 0),
      (63482442071739780948793254670004197046431119287271927112309444826631503808161079830757536560727878301, 311544097290830630736864919346559201585097266473151722232185684334977668975320532912579694926442960146),
      (279400329900483373040370559292843928035567393974328177676041031578742605832905334602629600396246001872, 0),
      (128527696995853525030475375038237706272366854094479668330636683325553645129434149581763411118826458363, 402409214578902112796340721138894603425669527225274480688663236844420425576618204965393247159998929795),
      (527157804028542769609124590093852441669252098481337870055853543944376164178101625730957743253365131693, 395215785026241030163323949947026888871587357759676545468605642153824555722484447314081965469876622833),
      (272547826627165802885335971975781065833741947993027180324898971208200866352868567988950750370353675980, 486827359225756816188338853890172431675475485656206446508458286852424106579998337901628817516858892461),
      (34831159332650811547831481651882376592701890180839931887671553345659799662864194713167779762703563834, 343515272694042913192041609396753571550807384133537565265725438073015934904788830398701373783702135625),
      (487837537400143691919101610048059325812396580191767677178769979638450833372649975429256782360061075945, 566431838082319403532410553297055968896720919399346431750271947252549291696828675678065946965353692648),
      (507732577945048691259644766106989460998943877686396453274024186179317957568691773132330955278053364976, 0),
      (105895890168461269656373080077866480531089683024088426373746491077262625452107393553291904647611970150, 127004835686010590761041971808430068821748662992964645746961192838963778579402626179250369968648769190),
      (357571636395921470822005850318872869726017972357432734996314995150252047344125303665726458520952329587, 0),
      (154545516087456512570531173792659716480605951750833829910288217167441995394709113261894254532303862186, 0),
      (576611545394189182266254874264565744623417678285694753915491777297701587709065758250427173614442493151, 572734614544792383795764115428782471003666561940755433883630842352394724812050345460585156006544403118),
      (228120076118601404938670796612589591970145825856041577001551294012502806194631702290356559273337298773, 0),
      (485686889185107221698108297958778956798237055962540752205522505451700930670747922744832542674277470464, 153961568332188643589164625783382068614205735800255710032493152523500609374110113629975186156915087342),
      (416517330139446094401408856736250500466462008962922552474680673550113052766028517190947560941948075846, 0),
      (504262511559883690324921410367876560438152462225714653132110577576065346260021289868542509726131773409, 0),
      (537388385964534907071758033729144037866916958137313126999983245357503505567207539436191290363309109483, 0),
      (212817924697777947763093976512865020694404058379661368477452500554027463546347871115368675415873318408, 0),
      (191799719975266646681683441250896097162672499184809579352867087602606482496410395143155460047750897030, 104006808399028470629964952155475484175074839179831248813158967588983096014869645488245073442396542784),
      (554029700587601306042712669815272912236503358192217904060643905604186968248787478904435175442316908952, 0),
      (503112702605813089012824456752773547148847166449981544065828404344362283897464034243648629939051029673, 102973208697866867074184896415786989652419574846217897571660432265486947960325098740361733535901700166),
      (316954161512623453600540709883699321047023488008371123869408142995755570809808111591027244584063692875, 191312936342458282296468246114857473040273758207373615061241836818872771934735610008515100509130505066),
      (459679347712466893855738152414663347764614295057595678980752023457860867587969886709911006532204269786, 36209343838945364422534257702260424898119353530191405429884741487008058008522330019756635852349828790),
      (587142689462550008016586063454743473853282669225330240836764419491799890214355076277421415231712405006, 0),
      (105949591165035811565823300133723825784602197195377857788235046435285733873055305209271118725615749427, 0),
      (425982329092004107682209880630568105706466490006881987606005480786413092960565220600811987691434716232, 553763964325231842216520603499605069563754962095087618168413458229332203939774906670736931259471228145),
      (489991220865194979104545628696553264543133672525998034010946072424858387400919143686271465106550870541, 0),
      (48930552122749121981546120028771617898074486686578121219535049941194017359906940223998082124397909103, 0),
      (376494516285254629982658263311652228491776745558790676559175175196153506055375758531317965545805027979, 496933843875898806119414651955018066913316395391784246598013382412338613994058542883612834693665935016),
      (451246380248065102047476368465800064846387086788278895085025205892779008573936677554954609177038862975, 0),
      (449834668965076420015789671097318613969685051855104373057827480827001149164470765087566649829261159389, 113949761977027324129357095228142792324203378213425066678375698950526816832471133118241224411222678167),
      (423514162812519651982923615976898665083254463027455901797978179530224224794826426614810370053587997424, 0),
      (445024693749053488471208412077088910928144997665419466987786799126216453163659169270441559606043255224, 548828831432019783891303046977594185972539709466318120651514921259489229048896592088949044580083340445),
      (185862773201798635567303892428305919557119258692939858851894247954015796792141776699782892851383792729, 401104568020754129424665871761289562074566129010418978539008557050271774300812290118827491343028046954),
      (75661260179814624841892197565192692247677267064747214208081144451682457767672108762779895379098775031, 0),
      (281508962243963341605971115068679117947120230316284028716814220843181495067454145563941632623380735642, 0),
      (155812491479416741504344000763620585307021978404899222931605099857078141316192874734732524730851254211, 0),
      (385811349869516351126341626904203914330253433871468052175723240716818329613552493660559107609594838347, 465544872361108141635167962173656794749381326470979606170750301548033053194923754878919494943612757378),
      (23102662592221082756723066583640450770614598243062201550946147856647906888812589493848353099499383155, 0),
      (421627339449392688168775021119002595800822235718028732046766763398529935936948821534314797717521534574, 0),
      (266848034582032948916951103437550494006090408995120371068025523768776906285738396106772399098014740164, 0),
      (165709539830571650436041931932192799718955047944031054264650655806811209144979029171988500940916899872, 329007518563501341384187372622018883401716395634206612299851026418106582072359979244843336114351050192),
      (216138060629291728023993533305904226503436102293153353876432712315705709084268588283784786511497523815, 0),
      (75388912243616034675720722185744444622983079936763326998016193131362478064392000534938856746028742906, 435130571891029677036846864336918567431293402918141531120442283467444236272764238249692571875410495980),
      (308049210226126208320437454933143403491780434186447889199983933414647007138494196758668225185398953650, 409047218890665401725767950873464170393039513518488721141001371690674120165449891810241678393893321915),
      (260072989955850482283441844665628944388207434913778109275176774760936106371132893565828879861260195336, 485835257687836801109857868355292387847258019896029364627936391892391690853939155309390554902137006825),
      (392015865329048895245781471335714191187628729847426766731502808820161296460815003595121168482176184572, 0),
      (168509561671747562346516184647736167872529643888768492475939437691896369531079485284969799564950138091, 398924845594948073204123546937915076225572792012697792318284003988023459977505170347023422398371112826),
      (481202405309630308042170494834603839444961047311682003260835274061003117998613993280137566293957839650, 483289873630564447537350169547581990884022459790371057005724782363776522228044907208280186826668354728),
      (445607151234590952111839631061826353709158875424998579033301794532738832632686345941364965742349630108, 201949306178328335459897580371382621880903351748974984705103165911459537620897095460375928974115407948),
      (554569164936433617787146163264886809644097379087969235801833917807195306969588458457398741321209920556, 0),
      (516464183840531539183400432355259963149328024327922265460708109286516888806264453327972764365712852295, 0),
      (264965392840796491014355080643136115910594115542437836899650384558447955189132424185628247201957343060, 0),
      (263109795718224130281868530537508993585398969759249980219283264864229272099219468426929724630257712015, 0),
      (184654279227771312390560439281550216602357971615720115216874477558931560341540434795570159214465076345, 0),
      (458154643131205991541788349103874066078995167814148891724319301883112550171386470437162393794843338159, 0),
      (462762986320983012470546017091456858679136704670800319801909373090100256483322176557565109418476605523, 0),
      (338082073298620748303750665673661928494042842397948527560932602636374187943437396406679673823823497715, 355067997569720011249896229438332643711604321721079052901112303350128169305680954186309974517335174755),
      (483797811174217303673630295898597431795963635560498492616553187794101860456517070201168603253354410072, 437772859586304229345508176546030272323986780665325453095951552639237650285874108758161313596674257250),
      (375840406774229271966002330768264210913941890380026718995209247623746079449370882586095869845534397503, 866676799496342633347494290405767587750925944347047553326578606040141667129203087595440607772885841),
      (319771000893503396274200147661046424590054032722166074203180386415504347587312178437123129195018731870, 0),
      (507213467105619063372804638852817404087067188718943288178174473592803246225064541417008184450972240428, 219506263781120856052269628286443282242199936147357770638438096927279722209106909899469859410239066011),
      (76539645408993103386678495162373594491370146501757408137410852411422060926460500178856561168449474260, 490568742371047948222236159390060452265999152698325369350301124765414718467262055403382269033339772090),
      (588463336142291718999569472341757898379497692932848222453040125415583678603362209997614059973088606531, 212143488175843808254923647557898083228452408738245413056977293762037291144634607963516220629401682658),
      (464521063620436856753436331307119005499408437209821009116639232990682310771841835665263925973211588660, 0),
      (220814650195180795785911502876456960875133196034485538740321903801277796990195617663628754047644642559, 0),
      (532258178781378272949357545717020472687435963861882666516256696866817049639577400168811402018360162404, 126997396444270529976126577631886668467610350371689766103693276392435941999050614275618396429415570297),
      (219889968437816573601395633508728588065032800127862908816081772643292949000035001512460011174714493163, 238243306534975382350084473590527731879155389460253753602182083562195557671731503333751888642445135837),
      (305894915333038628993482386480704136136191592481753814075820163485048723482902959797339455442218039212, 0),
      (106204748656449602114912809865770773229142043415955187141074563767682247982789652813788023925778012428, 576606240763960931987094621609458233101151856560456133023189900756221478511517745593128657942695195649),
      (94106717912065813633080354147516684114155368934116659410696901967813780954822375378382596143986993405, 420118241000786116466184004728628631951929857501471722560155533750849725917167866070938073634845994874),
      (384596213485969572998345908813314542577663770861315919238833046733803737858923844976170626333920962715, 0),
      (502099893711078112922117738154314026021103697651733003335377195119295653277911497322235027750976664956, 31684587015320989200872557416220636384478586534132644467305227078230167965668218624590595889675574250),
      (23835997769995254011916193024328708276391817634665321306798053603717886942460048206820993122611296221, 100507192234259555370108435490564327409613872126638237381846584667505387413454984726552992678536139867),
      (485250344694862523094490884655104284797251194800428134412631837348918328377944525028508954201979882186, 230540703537041034670714290801456507806728356267406280664165562261480627233600678646435417819397826293),
      (315567187858958125679750710490158090267833976288141538079888351266680250017135115197596806381732653735, 0),
      (246151833430269795790352636007207132686400583694859461470885332193906961858357671594929111075934155565, 372612387177128867673820670863211796142794997575728821822662290702349495717166268185297123996900352630),
      (225828545971062718324943933970839969727650344253657066801646662416681909948253725136353959302882325335, 78235928043454573830008990516927498127174590203336400927993652377563589686640052732813464850436590902),
      (454911878234503064663235927225801853708735986697187678006769037500143139178359253824031692771703963943, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime722628487007333300889070952274522903788152000950317800951137249137593238625208293906895542820245972508757701 : Nat.Prime 722628487007333300889070952274522903788152000950317800951137249137593238625208293906895542820245972508757701 :=
  prime_of_curve_certificate_with_inverses (q := 597898985868374161860803211842436664000926682859044045879594492724130727062985927592542932333430449127)
    (by decide +kernel) prime597898985868374161860803211842436664000926682859044045879594492724130727062985927592542932333430449127 (by decide +kernel)
    0 172676641397903549698798935695749100078094051281126183092343894925555177523471466264712807102880107960593638
    24000010806409185516493916100149595622402078576851007129601848768143976043003467950782655586122397333483300 628954986820905082309088267399423331485304609198007886532579247500322632057206402464272592330833696274924839
    [
      (108067168100124684716080335244233739234452063913827992945191164079892934515465822062935791855058631657829786, 0),
      (475036777287840178339834197800452689131323934708267572871895110550938236740876844230013439870347702977161578, 359970857692543781741692407473484578154840282072149679294186085155864208531022415079848392498389624302125377),
      (140279006882099188321213145419247125797975780954128811177227571398652768088419648627992816085763838712883250, 221497409622569644193317675026448627702335083006791861949166158005303960773102976045259814429010137656759877),
      (375674707762551777463945555217935685272031506767003017877393358209510494979855568383742867590471726248356510, 0),
      (571109494654058514124579101014043682254545268507630281952653549413354209558995300854122094360760183831453301, 0),
      (627467180826346577380750772691817323381618555550160556397397889970824944409027309034713980994520471384540499, 681208603696170839687987247065856564136072216578875431196796526246001603567251368927131409230734036242934545),
      (346787926813378050961481113019629974527194438564684274158173053027393011818998086943665453017533528151467287, 373910142606610571513494076011223861399219351936487402386501233890733336517709660791330477028745727022397788),
      (531494286059676061747233882213395507940414391915377196929085372018533137772849527690497996101758142746176300, 326536267705312444352279106604708809156670496369909337792665858557018044156792219693090668748714502354064719),
      (105782475318620880111117698648685772594822685728918820396838673348764597421767501173688588026434531926375030, 557360446597605858573259918078763222692829793857332910444540416008819417134793946419888877007172085108739952),
      (560168105309473383297497918952527007143199692890105062304700736670733053751998940535340686309876974039233010, 542709918073564379459074937475185104274799802395977629116374403207077457902217549927279024155870583979507390),
      (515496537437669282682159498048595906727461216166625106817626704152514231636981377306849359750833833885526875, 0),
      (565517525392530862880406750164436694005708660112861721621427060922922532110468458204708660292412192121782597, 0),
      (306947777091722261951185461063165632273325875040135679529324972774393962479607232428708877629697730036063611, 0),
      (36939463761479264298730707055506931440462582364566407190233241515601741962392443156877590297215875704359298, 30973096227565055475359468905736566767306867001612406413934330551644570945506369473069350054145284256547419),
      (403847404772185146774457676971624406153690140753684819713737788884375461717839039137453589528162063310907851, 0),
      (62835491054134266715153886380935752498908416916995568744552532197344875015573471989199581128256593301773175, 0),
      (49859615682879640717444874758277703762694572322617625377266891152912784668097238569644486548322686587277974, 0),
      (624784096934360480837203858545176363168755166314061248177745311722802136440286109680211458449870045374814486, 258593506706778404540600603413795351790311553576639278270693386779324270624452553825460434076995093025922966),
      (210088283962164937423900782933012697873353122917108337806279861463150077996888595567915863909414381778115088, 0),
      (427221818667935227950409234367350581368335718775311274311134821326228070945871785972063767307321433702691082, 0),
      (580076434692826192880023387418300935933249562916843454248152869223344997382673025222813368527243938023693250, 498565484524109720882680832894513154067372377667082951240063745873691665792646769549619765361572805319742955),
      (696645239073433698455542333603293745429853854602490689256463674541381731305390885409558838462483074294090736, 0),
      (658088036665391931664161219218900818401516517878342288870390100597904227287794317575410823549247033272699467, 129874899719673753664810094103996547498095821105789551643964934615496347304164779023443478532425257006463694),
      (653420877113851685425429291265365777194379897726112206606451452806670722881003169821148197653809869663852307, 617671289550143579328607148255522124785596365174079494119895838753701417494199872608285298892660554769037737),
      (179868980331826935065779098785305553502308632848268669846721710379183147167475301307973852958864019807440830, 0),
      (705591907733087994572612053896332738508993921468960240401112404091990799353646460336021846959384996704266305, 0),
      (331860337103697914260576839661682087691852007377865991894680729951033445957324337819401934840652944195923245, 222637601542463017186807475553488321616416238759589080934129610178935306548583404940168344380136541754456410),
      (245760117560037294152436192792677944681875348481347220242004791443619278018966684399551988423342100263291933, 362739572343604455718806078572343937884814222873328178070280680008524844896469852744139187621916802188420316),
      (125105470090977251189779073818583484802407075411885688325235084890757619576657812838122338536551549094348100, 0),
      (81503748769078651313126574136567113708189149321959310859363338404492600667680722296380639401958750775692826, 0),
      (594633303292579670481660864988383922083593909887261076308798705519579480760748884687012121988781294837715665, 570510081590425429180065400678702481241482047271920902303108301359087336891110734783881371063528245636937433),
      (644708118535146360235219593360657585436451954226825800465990584398696851391422352261721271525901035122877804, 0),
      (213792777770874716238937232453758810545180786815278023943988229852402656333949862528126105594822070154645490, 583997280051710001442480048929399912761036345044095079012788201508918503977708557409132699540099205575997762),
      (564068339807957178705068666550428081235630101758335120306824988848603529926739134812370040236245749126231968, 0),
      (518664892648841195656604400108587258627967388091334399095742119366471806451914020715313035657586082362196041, 0),
      (483377618344053501547545002480942452036298900069973911198180953374393496956270209566957019863522556291679032, 254837988349158350059016479193891756350169445416263398133990511340320926882106389277482040076799536269197004),
      (624379558169013819154241676775427920278490217132073909139061172208842415041522840904853160887420347681065915, 0),
      (569430734805708069148412207692129707640810300099186463580698736799440833467436899481380615350739770060324404, 214771402624589022317417882621030201666223148909878578541501529090806915946606854303831318539294253088503828),
      (571745365441821098339176530449234920591586074706205875010064069595843972255569964896171217137908107061842138, 0),
      (243403426636290131265598729953855490755080745679737410701405756573855068431432357121046696325467020226084355, 18891397871819370469124770149951357087296182327197284518535959555674280240918813153543948961418264170845130),
      (67900780299734928225784992275243783883554599240232289660489697945328088589580777044394138471168883765974591, 0),
      (236575466707907983023301495182582661170052293618673573582353367983114521829636100847695041761864636577790150, 0),
      (47767184720580084237219963221993606711720546367297062677162131985941184456863892769120020579727306800365668, 370484686485944435193112049708686574609631727955239555679645129783236407570453453264801934764408717813724031),
      (477413084583689030794774679886010449514936710265399532138712418731064100942278375467337323892928522479375326, 539347489197100659695180844050676082223947750538352012670869850713162314833976268007838818483698943279199964),
      (413657692895979291560029898699256431630707683423331177893318028231108828138790782472318157156147568184249531, 0),
      (132983559499260037446170452231526403000158116539848651462043998962735867068165766498398771197510973300311491, 0),
      (61900700918929032284200649160128949280576547175538066132102100885074325595404976650482286307429714281949297, 0),
      (357825938300993770605869370049676461943091235173386748581055194302589058819463505596972454325960161233990047, 676988050390048384477822424776406929037878051795912015109166741929496612512929001711607303815189031950364835),
      (572182357016922012453185259394750955084123046600322071764887979933160652276840363836662606893574845766701853, 0),
      (298057368835598481204070127336505808050762486595114418484933347020081856328502692629064626162258407656246355, 0),
      (157608338700574563221748871310912829924248154068981268826227761646952077126718361099817693447346963633950458, 0),
      (50526179029858668584394098936200156162330474959560802731248111526985833429300206180533415329406408124675376, 0),
      (375219572927279153574024162506110875237424984676548969973025541214906578639367718900705345394007508105272409, 263424340778563107763819461194777096158817085981961616172683406972305407174662493720542883125168307635413520),
      (681453942571197850910828900092315197995478735284862693451698775972915475650376887107906509197728670985350048, 0),
      (371101364644661965839465108219321101234958138257236942475968748873617390569778265701245894506664024106235728, 0),
      (200193077557279718934327196898578379931015513345095144132794164433233034597626962225812671182870662536999469, 0),
      (568624421503265297015299679956530215105037103861938505476402011304386166296289137016112673330875687954761747, 632361950586087914105437586696996935429667131307948081150045803624897719106410088976882195347368037272514537),
      (619577407923512540492493021919367401339462130995302889150396601787053743968309120655529688770132188363093819, 295952066706713781121502348350119608693019846843972296219940468971415437218250309880442910622843038361647706),
      (218261718320398810114497046586875452247210074449583117745898806212827591318691540118063217638200518125179647, 430926636315054437593042834719442048215065191887516567626836977077929047885059141681766648756755731547843043),
      (564220848891532084803527963018226355880928262529743410918959926034954841907263272363713739200128710569159007, 0),
      (440175745125013323740233702072300163234105138219636212500243925689010867750156091678226148424128524658480515, 114514069087073184001535635026169747869986533711722770187128226938693661721540309149233348897256729885984943),
      (382517478428788679264144771011043177469604947195107449448640937808081514126927521479607822145860472980471325, 96870210019383241399223786834944745082928744798103727429386029115219861291761476090644174380660685838730209),
      (199435878325521217185003646733053532282099947558839858015054563003043601765928449428694870251432568639580369, 0),
      (185810902324202306502802456072493142884834154582862817387760949024252473760155394676789639087522705565338892, 0),
      (532365693938934442467854263534899015396875840629175164576725659259961474659324452289894558714773456535766502, 0),
      (552088695980877949958274576383866010223231706387959239764783341994208656808102691107275879540113857766827579, 427493616168285759261641601258441441746849282011470561677902289151463692193582438075228378316351390025756963),
      (599979589738655312531171879631139219976835387166705177707936844027181668986285748961870023108395279252855748, 144746255758830974904236755405719052254290429681432333010570574740961293300737497209243352147032255745251628),
      (417751983701187790081843407120148022775980858323206436033578342430763847616426953175279469614902602069627864, 279364937766119069312054600156768031316288976968880414190261413526523695719321561526321079737665603695323675),
      (235635867514178036073176765131450109828414454119817514791488149777059040681781125151942132197738367120805009, 259248169026382547100556737974751159043802139566881121362297161034007708683487491880791234814735697191905718),
      (20010425386751646438285461904914781296191888558716033048597244061135461978826589918949700879066900261634553, 344921198171689708875050891590934852954542845974152672974371358693065987137271687752717108612565571814174713),
      (119647650842346445885151858837108504413412498417619046977985748814048344227243859621820819513373225970973895, 0),
      (704684809835629035150340589991191058704240536888890182508789304249613199388203231008645108500890038818175770, 0),
      (519868483635037670894125153361534262779292505732063957723529291551967609997316531671429983722625923408072740, 0),
      (145865015398421891340914582583464500533290713926442072353296144833812859114769432255769526898537222689469124, 0),
      (29060762973048250550829465939208389239160090665517154082970150482443679655346800931616509238585334155762601, 610480662717825768728928963857382843258992646802725681136465994853112889385401472230833578470639910462850705),
      (358285054473137846133120008481661437133939488713510424999201607716530817995365445682899197232906940025424883, 0),
      (163355281717796376912781475631113688169101952397209623761819290824224792049849237422455357127998822042750391, 350738064640762532721527848640139488052851610660802735846950018260051469540557835020596694497129681185013356),
      (473781122689278209253240677866042017408750512257008879331512592865509855403513947094618170997993989004800666, 358666996889240430289540119418597527427116738940114703394909435654079521436228960369492517777961769401755708),
      (495203675175040121314752185276641007020993231479365476921870925841316227455455741248475757579916968821255616, 0),
      (167826164461505868087957858461261403948137841492078833180824686688179231757174948796816910588660874609202529, 570823373670571565972332737713513418431008906115964202085343395305075919919974068169499098310236664489439846),
      (550556418825893864543407159346270807503855345946472147170074579211753707222778172431546412649582855868850113, 0),
      (174310814443946693631466003557011911531321855992120210381250047971534777325484475051523590597059840052633680, 313325394375991413900735276604142361681162958390166195816021534929639499351207645980821604923677002404251358),
      (52388563033661222252608395169166309528413584722067425942828971079949110472208805371616183843160999847642074, 215919129600910484973245802087786197520883526969089973627086443973017382748829008731578213873724037054691890),
      (105632824542167181562949678401661676453090035199879334791810095133667522220091246553007390325448311625226380, 0),
      (317487485432220883124588311886789735004145867774667254528770660034035382767339796816989899177641126613523897, 0),
      (59077088602412186685591096501704531833976477656218777929624903131582419306661963426669393502090202992282104, 0),
      (456679229910989260291298262172750283969319777503832044344388430154698910614473529370668463432707810677433906, 401806448764753600214497432673193131405444272846361752613545959393891272893356131869464173324713717439139770),
      (429388081690083769729020306300329045222370086616274906363559192331125290357383759505605336613598372757280087, 0),
      (491230429743095309325122412468972870509632015359710121148952735531642345496446529119561521585515922251579501, 0),
      (615604981572849992436553752935386843939922028647658055463848321441065932624047793531736039394197484085566986, 471359913367630275183854312755034197893014941138541376376074945854248438810082822700769241583681984133507964),
      (628333185998076291410388556797406114624816568248982648678487921082067822749327399364675254837861985502464650, 0),
      (334290029240138466560116307790037812112915311158992435824118476110754792010017707975449449299848195528156781, 0),
      (286380273441943935636457541234338158579245184680730653446432343282289825805029535081324385615240401814254979, 0),
      (395666988129748335773757857895991382010183878992212592104680856504114584538827410360253512084715768605765558, 17902247833484796799605649995623332909565956588565808499967451205661330959950991501524661799238028367111499),
      (446602257883844015983762583490805168766737207097024111109043372316937389332433474674251118077021887832481011, 117497666049916548857471583837100885190949521843658387819461721669280634607898137787259080904282461344186966),
      (154870920508617430591226772558032058893456409622361751888449506122526248637583740244410751008237309447289728, 0),
      (601950627420189243389970871360439303720164905030383104560378377293203179931952677344023145804642338289616506, 136330291613117011338252181481435283436784505467355350889095664310244701785067288025072358926752250850370709),
      (341739090460559726337056048805317923695451551592405203720386282006121995845797657743594713708189086597237874, 698105879200368713857891743259512896894016552485483582084541409852961284442101157779464410477966700857106066),
      (666502493199343146204027224994658725374286093545493262989971520618428099907367745467211537056483878724175930, 81961761106473756165411566326239118860062415332052241533468972404466574968337369065796421402487644118399788),
      (475482956492228879312563821609587651713562718541854431979595012511739203241269537181790233434441927470792649, 0),
      (95183572186279167643105617805094203213469404957866893624255143068583074253918013096471297608630276961756559, 415470252768859315663256655153970917691368230876415292437436569820188884175928506371207130398892428257527103),
      (43917072129508649021872871119653004298652940534924591585295803107730656242809682906443572334291893541741647, 0),
      (121317131647361194489270659495386543802219396390354790205457476663030653799017815990004312682895394898903609, 0),
      (71817499228371957399696989905778492640397375595378118383553079881656992633068826335941581570925822988424695, 380373397591261754173735381845199767081122192348217015310845688761306440031380180213101223264485051851309198),
      (5983559610717363038673432368302628970726959464083833949653968158093492324705530422452402882835546913102468, 0),
      (61231520775430213840876335175934993691113876535710135162739044655166630780265855518435059466837889510200032, 0),
      (134876403186462370750141715723301674940785512473235892443508644503907949222259237315471001659144945869231026, 0),
      (460506452279517763030625858711058567399250249693561206783077871864479540148096333056531504423935600720056863, 0),
      (499421683576645438057016923956386532341796963992854708817286542128600158835980559091628340428829209183259012, 0),
      (528424350786239290805582086738474071149390910931829292218533360342933277708328648874619726902006301801472767, 662464083736518798622251146171079107680666641605416789817831103467953218733955042254723812368652139000902090),
      (682600735837950042655293946400292827200075430582187180745054000327423208750800122305067360030401777626832673, 451313988585568056094786177066456277953492024916014118517870591434348293635040032635313619386110937741872931),
      (9726935835761992371804655784543793720483145232685206235979804824066714468107699721987943411298657852278231, 0),
      (194338881670248155885857702767895615809567639069029881110052440359364965648774439334082433847509842799026453, 0),
      (434141812555120799328920192094414659656426770917684880172442983281098154483948004768021364334402497009599378, 298454902904702533632070998170717208412283915198583536646584096046601254115979723514278564365646617711465036),
      (514967730585890343807126491721123077617380255768054217000373487183858669763699766507379007568638490232063522, 622785179900405370272885456734237202855065467941712086130609515178817712370835795373630130518460100559437951),
      (21548931638376377430134910291159088238820378256002780365392271537770548463543538728959569271826585846302726, 0),
      (69840026384433410924328625458566881405700962630447425759929565717671482200619259229800398130083963541594395, 0),
      (243572639316909964898716637471362468590384687456681040067995135570255627116550769436659359363783583816512338, 556722036593692435408816790920544305078008099396979121725122343855736645023603351317887477834280718655262170),
      (474089101290995498617748081238457170498600972791459992636825950249088705029826006609976972375759970379614734, 135223475466939719887676224182674498908910864413046402594983518820542421596491053702966005638608697651504233),
      (114389243152447175912432992626010635585441079999198859580870982886235353701746876009819619872148720857170763, 0),
      (204371538829968777789503794647474523113690704464259025793474328724112315562669409535179588135612352028543658, 229461758130740563476641335966868352759990655084493582193477603039823480956661268183071484317606899918942956),
      (101321059573129165961149130852810472644086501418786553104573551690081318413782407951005010602445892144581945, 0),
      (107783432705312308151466413477413076761752264906736493962038881730841156741495957836454204877995013191563253, 41809594605350468348147843381471892480212820161506119498781142744365542646159700132089164501982974803824135),
      (179051421943280913239185577966089439718138671768893555768650994799888756532934404676900038935284867267992184, 179520045594145978855924946424825665039051370310339178752062062558834898562976018568861503766044720567638828),
      (680436711348819631303277864061218642329076613052040913609845545897912799853917347165867075614238646020304628, 599164478408859054889773026119340537102302480196268643596443938448929248224639106321931245915387294826910022),
      (272128264395390391527395090599778900699403295544016766632383769308402061016013808072326147621066868693072046, 0),
      (236749058856903225742671467060168629705359731488483681214667394435002175965967810549107080710322258387998155, 0),
      (154733506299185191779962183275736781834067142527046913909087836481217118166634408857006671432464771945398731, 0),
      (232522239695271115808239241121984823977260269882118085992880714834205416772508024797976471875920514604470436, 0),
      (5001249701613854604589053117223783697030206122655110707716207297583043996445400157524850061847985068540250, 0),
      (684588497866054180141665610913157823810922766356850104614248503039430143628270648104009470727663628459695740, 0),
      (346302970710025359331156259161196040400834794961544488493322575630566538927578220760038711207366987552220716, 0),
      (650876610596388744782890807544105287203862584801198421499325624002189055344963735972287684384302106943494083, 0),
      (615668206757725208175103584143323895608115810673454713715505752129148386631062869008621790729534173152722816, 0),
      (274252461292127386633084222358726328972945180430492944781706078908747621870308989503185693682759766974406911, 0),
      (257463021714632719795710091069935865682807953417728149278692021752433520385230057391325400701908672974135843, 452791301089900554947907211040370150950778530657113923924165405888805579152161691622841423007002210013238019),
      (199372555201952112634126762475990040471641062694311668483807390339751780485206995028073731124080550797477248, 545950067667797555442365605523709310780017859331231959766711224679425462678439596263133348337192410741081997),
      (577730969430991223835960007932012272407099727325732862928367923752266529952209491047800677935014437882119799, 53109264923816439127196203307864219834054516744950160138143914747441073061675177702251238351666510393225586),
      (102337852814582197670838397107523975509156030783854712624046183907671425161900349226302600570869979020345858, 654893691515896120472880042221464750667551436721305657822014810719179554019235417326312839296925052244645098),
      (361857088139530727910306650764637575439517859776540706468008474548758620082728058757194327489371740653277036, 0),
      (495943482903638151553539262624090193184406902842788012378723657781619742020998793226505511337906096019605878, 0),
      (409840617806867114319345085556007582452304766081695301090891755829837386500842645579722854430731614107403118, 720877676933019164577530014531035745945672792936424893686022790228156694217311973773426875695597186836884260),
      (398333887531864318107554502357172923285212476633501884430194383152078911406976471400986963985113191631967761, 306416565361389069397342432593077950840339358863751273470970297369664695986586630781555459492566533784438823),
      (13795316020839792231766028594797080623418136410438563203978931479460210798128935791676437094740655181854528, 263244612986707364852324542926966805298455004421868928950264491456533361696524290216147181059565232644536694),
      (560707931436531957700865205974186972394510402168712621182003762507921372538800975175282035380463459152631202, 0),
      (23678108562144533934506505211257761026138947893264575720879267640971893407604001137926201316354230868808485, 0),
      (172149129338511769328918208345247260770246089031681425966644177416009075771688075824357323821605307577991322, 0),
      (207704892201649612218005914417352979397352886730205865265310423555870797823757427573351140043059903355884480, 177673347638323471709048624654515991296791713614043315879523887952280446080721660521106926638041463363453760),
      (30935980881204917868018992481810934281514229343943787371264271511394215166171308187660563860419985306405697, 0),
      (481507346258666088336777330081777714149705478854912195074047818161545255486348550450103399372109303346577729, 0),
      (489438316623814243140498076422766908372992639519180199288097407146493830336166831833730559137661205163416081, 175751961783045151501965715581173521204750679109766529778289747257111715197395522950861191915869470399529148),
      (260841385341855098995185322516085547796520635859239307315982238368960107982808789069076176604799177458352387, 140146865618604453991964950354938177779844725671116204402784603975089715604669117672927923902402354283802405),
      (97231115788530169178455507611816484348009787074054126519805617588378447583837108536725374879498672808657665, 223483576575517138918187501512573256834871963216130713151535678651196734910732075023022137105175799667676335),
      (522131897984778954312321903766624410154524089838564929492527733904860693282963226368671400494446634040592853, 289106551259405619698872832901730793652488113790759024697869411817551750443661216208631902933453099150259166),
      (707212411975265355270486818281595562088894182474400676484896291099187773305091511774241822841262267773850605, 0),
      (392485275218447504208459592121990613367030445905759034258514784109426788871789691586195187816963784392959855, 0),
      (147941908691999779143428698689347792880691359062055024854478007844971477297652435132659631791468845192364004, 111253597357411232533468581695421522158337140309588734880646802033773622399653296039916136099998938620757987),
      (282584973741510418782132128030678101780110567612113731847304249082496556015900311346935885166463395771989033, 202587059752374908021326541905583362260072205189305106472928034400696667286063699307841911104962148080035041),
      (536314702209398430104871954258665914627292410443876481466702822604120732497013891571110874784384309811173208, 456199936198953601708177363349580951541816296964432790484969752553651433706167477174030518924877447407941711),
      (301229917038475234532773359711174614159919244434687361738660527867180126807508223914734126077199194069758298, 0),
      (587697540716856940686374186948436559447780527906016684913205202691605748631662870462328878285931469632719038, 576422323320134550203275973840047656524097146881362030230738367966969670005211802274424402752889540213837156),
      (401906517359903753475315912540806652553429872312943507469837425199802282090320773855906796944902042726888679, 197676399216515922239927052344862887894923390593526809244424791735789317512276573684363595829867292218095011),
      (393303345323423924116108505897372404856161898318685747286962488555674773608789956515499938854773768674090870, 0),
      (556801764817966616190952328020461151051037878644895783528936015147814813286652708417283175182738257702074727, 610703972878766592773208365740456756815865122288999595638177356455070258720221710562868305791737572452181832),
      (476558921855647531368335344325330892622011005498643782082318713240345511103523417224273828114191936219080576, 76299016943490602731312483716800563123677119700079009070654769098004029947543477182374890798646343673548766),
      (227393794573397390638056845011843507973618617638389993925816606374637180646643058403150241564219834203464361, 187071446221372557874716464864133606519418848023787257252738669143652528259823702816547842849935419905620704),
      (455027924605900290849303168662463100205591473461820104002888159563614514274065532332446718920831955610801301, 75530354508814264980740292407815863413527865222320821163398986001334468374183460202647935844171823890196636),
      (191147984517088190867223710509163725760574012576653181466997424024163826868587330831748683109101077251516101, 0),
      (678239139331622530084809203890097306126982161204665796023238889438278049474048474225227064691005616609775732, 408512041030963012943308153999160547704483928117920148428784286716126411936711082194014989803858197219108444),
      (397095231289039374789360173286656774227537552878723642024890382857863564314244970028721257352936283741059708, 329987505159097185630661116533818561501108125640789877599684049837816390773637890997182162600528089301112208),
      (75579076924082456712839167512773421275051407756901517576243271577323998032097687311263854381861255762256175, 0),
      (359096148318951427685199013695707743125207201967185229061678499667011228169301099351572620748557050945141857, 326404258355554309264944521236078256972828864192317026503028864062991359672385940421695572974845952096260803),
      (129812133149841529396226896305062083395800295119849104547604627170265241823634080181886771100402662038694134, 249214277204935549507090851943754926328092467762682208685615701793346745463510164519318120350654372779257128),
      (85518331878987148214260503281973596354240365067994338287920756692900669282270035179725354088578700963325019, 508335823368481344734252374258136886081314058867533738931701670439235679346092610689498237623556729070809739),
      (282858165994883719461369195945255896798126778803129322429594183609858342239008878046279157222360058217873951, 0),
      (209456739440594081508431025465367953145231277483737229003155167709002927287695684012355501332081640589687236, 0),
      (58819010970306222254723345511756963672580851558818768157073280644217581086372097326554398164809242098226000, 50839487947507515658038261788660399927741992103268064660387558242258273385061273222604432257439324941078049),
      (626648133312157720323835766992591541613668279791108374661296584093220640903610897767457046570647582552959544, 0),
      (311600514781721075931493444313502304561497970081286187842642273661784489166383856948983981975368579319659394, 493125107211280577018332907543391357448158602843461731850691560572584058665936863897300618832358412300990562),
      (237941946153307343326091588780489308850012353936839936832629976780773123954566596609321564730343628777146661, 0),
      (97313408111275530394849749842310783515436191043627983908776667752743634687169653209497912071467879398338444, 0),
      (242535258120119341115543392895495663800997586660201857999582458017608855208981890114626142259833314240240305, 341247164588679260605644861574632584133888874295066488368881692251046465108100876335595583363640293147535797),
      (479470752919582652134706550785392352864489219807330611341099878669338655873526587804049568261692474065447475, 39439187491398999528457445827087600457597547777661953626104143547889889868451011030176235709579894965098369),
      (361227107748343333047818237977154400766290914129958744742807054750468551210920430162119572353908993458509, 0),
      (641140647933051749732608898643993498460512311899287731664146849198455421053298332566805772458246781711131560, 342153435467750130208337095816235249329008385054752072251558254172114652264455509640792415560834253768174694),
      (454390269177170016274002186518969851283945901646977277741060940539812954824251707383814682883841476797501458, 0),
      (364746392357901215257469962802126961837970924912325083584036099759810537476908318870032759632019965256668990, 404119934098357242219617722647018678642772204439033424113803459176334312059162394096342969467467962710433023),
      (650280531457057141325719099587313932297305272363795748437432537976949639850512972542534059270720394224518489, 103790106353946124253482798496127477273526345205979415233059873997699637109814490584292854406868701089063284),
      (656938646792392081195995267129141638644961730310729928754503055522870492524095627624437827385334760533022783, 459078349836550090930008180664722457080335531487587895278183293205926494178692861902933957801827605848128503),
      (45817629240492907874106265170681646279004579976302313526121277065890671095612052644203422852347711454679625, 0),
      (93356912538992404131832599939553263073039157136117711004934273787500479173993122810818298039622341417481252, 0),
      (613644133741672431000458271976159487369451049591981388509367792083589723727239039566465411837718910540926012, 589033754877268356783334398919350435101644719753738434776427672611229852357433311469523221654123456475389418),
      (110670512329074761006421432153815228238333415043852798572161736668280499164055763006829624980368010455567842, 0),
      (125080523629555200991289637063935539824881295406256118729681750239436385022829488066574175025798597935369415, 129653509569647840591908934301532134398328569066649730196957044910017596637095137898085272444559756993424075),
      (310037213848602539608151816241747369136633912917306904021407957506910215991516367301085921141838410535974556, 0),
      (319939718674219183775007334021112052830634440274426106758082500232013877018779848139889649009919348083900415, 0),
      (71668586789168434318410605103505635683989223541007987549858715471532601225086002810656348061074646687218407, 0),
      (258286803880564455386774597894302775527210565316332175310633889039262979289968519152719336077617636049101604, 224610622244944930919897938163063018120601471271202824633559250540281992462902266584715970422930989461766374),
      (626069533269172386305204930275009447807312917333323710459839201452746526570026400879431990839208688164199670, 73494984881876151237321573435642513292469422470075794463084684948592415104726103824279880394357922424156272),
      (109226596774624856341634342266619315263820295888797609835250771942392529170056835698623254429015253760554481, 0),
      (125964775005893198918512333482658505765590297430494153757843584740249229150334846740949108062408847008550510, 644727227659277277579642684634668518228666679183348239876818466829397081368783674563570202554926882188962404),
      (672066609363295624707683672675694241040110027809874603582930585185460568445258030162029905756641728537085038, 72791355403836270329564393933812943871593912195802609265535908152635320212976740021189027207671153793790990),
      (216881459347995142517604817364841185132253317341893057900124221903269342496131814040311067273239815995081309, 706673381175056838262522123282635991908249071385505540146662603624207416678992940423806435291078542622691447),
      (409334034825157104314836579461940245574094862900391339416078596219617864999929088618625520282974239990967250, 0),
      (450405849462790322679348211004856760081836284535939960987306203466077224471672150429530579359701304247898533, 0),
      (334594145945311459246622678094633615956352213315455160894766981936414291530701052635012452142523742601474454, 47405119859157470282347718817548958169411327399370166018180604919912725514706208362612904928510474460194092),
      (489806677907633575336839255122139387978156149963608068729870851243634477450451780344053725557181463424360926, 170225690089306933074577934666167686081446084174948122189009118093553684336440165020154806242609335856644257),
      (450088687345359346919238433535099360939790934452405666156487745481132803038566547325974201794190589178263548, 0),
      (457119524386251873495151505265527129481938126745200328060692999699345193370802354453377458433092508742227484, 300428396800183897199765997717758358435303913390981433056064297374481278764431566493626894178040866491809684),
      (223640337875953613158789103183861581148457896883615944411283281043158551287771666704466430263507777109790392, 0),
      (523660433395152427864940520150965260523989908362592734657953216767789217599227391431218521772295148070198394, 0),
      (331825293505645425858391887824643014409066848318379489781692560532379244866092044645925132454027796820123571, 51188965184408055199568691538132365783772092422217082821867383002096622748710515604444961139147098539190720),
      (435557622445916420381547499684252916927260511257347131386529952906420372343994073609931235861645363756780717, 660876477152778726601660770965015121549168195208441042361210884861893737680064939496197843226947099885331435),
      (82052169605308394264118497599997325253960677374709809169513393241750955813607577281336120555895284414517744, 663104379458321396066644050456353102591026618703155005243705776949796242629468196664447107385476017675464611),
      (664925788433137923258994981443854906266709425360860177048750572107997292479666647132693341907408294861755399, 234698330583689388510378110072951530366727551911827330994256982245984619783176071611068766841372275973945654),
      (384620261701058742094090511604081270634012967627198061916211936422701618068809393294168759849225657486207896, 133200216689834593686631403279645028596925928544890535927998873871793406341068927335249406602669528239071551),
      (547148152822805993879704836350608291495213081340926509276547499609163491215716568592280144426537414042245975, 195637675529426452800420088431342446367318178826255294553105853109370584973502482324156599608578082314402352),
      (360705568353001938416154894941100090754353247977232120683650078827719798707148442332354806693127161620140271, 0),
      (295144882859161927628341854401533917137042500369675987259814770256476243921593632744951437779418796129628231, 555349968274628484092087108276891803922749787347103250535199425647572043208738251095697971565434961245807028),
      (672017119934307074380589645364288781768544197347502841618230388258800177077910773738190814779528748372728503, 0),
      (628356429392513093373677994052077125272762677890869858497133887786939273573837397194723572512192173954831156, 0),
      (414593035667940849429203416055646851269868233426279525254730785888723455934314875180729387447512106947310046, 659795270631804524524950602233538723457679190600661093587723392185304307168352979951872811582711168804768070),
      (311061697525160765741062288917746647160430511032640613690217412716548596104243366388787340030700588898111231, 0),
      (118085534135624187775678194763314251422736455514391854617532394116906128710616771733446812250920997342690388, 0),
      (480264567064446748866905474276142519246966948383722538489813229923633422839653383609956164002601339141128779, 0),
      (144609348770872514505600425037897372458436966976410219053846522516450467562589941219977845387616554788589499, 0),
      (184702714245882075571759750995095886683695251921957918813002708124910304125830757146645037024927109833246426, 0),
      (447180887982506188370499147096529295527954607874365416288394278663736917739812942454451871847916699523495383, 649874977603279418230336079467537911442903566859049902549213357355829386909169221581653084489765888046269706),
      (671063196004955048691592538012229674594058015822550762036481056051376646238243348740865542998740995645911934, 251175855789276776717274961102822534603409155040376900714711572119242285718090404929014169459040010716049509),
      (48142731581558012253989921209954107010248622257876021728409639661567954307983206173973509707668889215143778, 0),
      (457614530155448756712668063415993063789195510205056446708389508887355151310582958207675816994926345428461136, 21845235776582200082553733069767933063787109160841281012856338880531047784733016638826427809041912830548507),
      (673476363846566149809769058630284323185665349519059587520873459124228826383678626948434759639817111896644038, 161696424279512323397982423144062438003674933080215035179542755270110244899555012829904354647251294698658370),
      (573962101783040167482233843588275886267948468145494872588678215432368620150182280366412212664459113299105091, 0),
      (140108242753453491124032847833849057495540418657314710479905131624194924382360061450472916660097916864231942, 400699713560148897842106475114134671765855516966962144739993286523102834959046143098024323055477878120754960),
      (16401040480170750769870658534904313120313186999703259792627303036627405900169541116684637846694365572260994, 0),
      (179814484975015043989114932292486931233678208725813694256915121539412446704743869936984476327590193481642032, 0),
      (1681192031714717840395019084344938730530225754421076867427563578324327494955350273795163648940503244946443, 0),
      (262168858174025771195684405189935870568106337457135636978786760890601203112931671840547657443954216939194400, 487965793682455851196805584990951214697901946309893628447374177640457600650988438705503352639355333344376377),
      (207666515938864869728201633428833806221755340056220455220352638564733864656324211736500770934259229056093107, 0),
      (443761810982587119890727313873503553257100609416944359592784464656424602673500714875203751434285976601269055, 200914917952591833867702766174862560103372277145163171278172665818955899687774872210385174133907040722771721),
      (28794151431405356234878561971483124314725988439738071738722375557357683822563006376136157352999544289239158, 416794818885862748278596805340588404918880680358635992750073870997208495533754850873813011535442635104132615),
      (77463766566691942185541514380805832239462657971214694157881982585361292885944585674089888709244280208540640, 0),
      (362913824721538250167144987203888095014259369152101158053690813420362858635182084461103755217887305126965985, 0),
      (676443887617510641909748698110840067016976019739954473065491534980230468252327945585152540957753520917949008, 412155648089925861588454256334822986191112063768353164139773721325174126248487535119461337117139682112254868),
      (60215921094074297620135252910411781678097345089015767260770230870097268818677459003792176831846188566211856, 0),
      (328869650919386110987088878804001088831194439009776765453169231429562960500161791814103703393400407405640697, 360180655071189177844507288779069599655890749957122052391366145568925251982907133338891569399891555014019486),
      (125253009209438232724630749173738301352878411978285336055175866996209628772426100067275318922322307022211796, 189783402928635259152636036763665804345449254547914019829496436757650543243887711889706898944821900579813509),
      (585170062373698816774576245573188405384152266728885859594702136358399361404178357840823316375549997126410332, 112390773252138162686360415732059528840696638879192558595580657095537262281843323700137472782136879893160516),
      (63247013460226722352555481271717213790427473074311951357865130566972027005369966469323162185315164002622423, 0),
      (586013258647900367764127415289507989125125517352335384657779485579356148745555797501924439671612404312356854, 0),
      (261838459717403964673139435772174871992329512123182058504536045299375682034723829680736635162464231989185277, 249004857793995660025513423602269431211900486320599955376077793013282850458075679226092066695468061875366614),
      (616375473547883825540265423769327075773076561035882617277206514859245115660392609835173041206836630075924912, 0),
      (692748440758124007516836348561383914354440959615944984905502925308764881582550591141470009194805225108258965, 0),
      (245682304895787068930695907863396514438727279820988226188737673463991900311053208251897555739020110904903967, 0),
      (91623489422579512565290923451308980396617825980462608491940088947456636225048321269194344697288450297570386, 192151558771915579286185777014391075130921174218799704138185125589581025053072729945049603703708277433775548),
      (112713503484543584553003665446840139595512273205151111411421047856513616509846596615845932540346079448271504, 0),
      (710288263402557521855119833040433096650691695881858088201394965147475590857130901566780076736927351023414121, 114899997780589368554086972741590329789732305182537429781645671964392969186874751581611181166420537052130741),
      (686030547363041191344642052210263439653483266677696987065451868870184827735987755676438301130571615979715804, 92993798460142022524508105902568397422234793574102521359252426964303890595446993389294554946665405680561067),
      (66575057742329472598528913838561465555157903283909563087269563575826050456563972138255293593287045522242706, 587058395795895017918389725093063758938130159446002625931633880760951906756203886925020641447701255231913229),
      (380403269905739527305745504527444968689772299336167669848754183673110859267035002722328635403402574556396449, 382463226505478182142240046174581246437151083408733712504360958592447632473844943337395363103594950127072054),
      (690349316974116430837176377091982581308344184354410144599004785837488721141864748324439079298676106268562711, 592728413104505097382333889030300051723089039074701596850907824020179725052451989576265732432791431555924034),
      (283156747467268066866806715312953926830118270338961425608281936056031551464308099681744544464786788031220411, 0),
      (289002271146845049196104356622729614734972391177905374771546887258457029901185437459904633745788204026889337, 306040469763917129267034564577532627836656061699934746085896249849409441460662656468944891409302217971940590),
      (709999205459850774697067006170207054514201731607158130719685234747053193834454754317167860954056366306039458, 0),
      (505094067321276521853101931231648555485935820841769738417361218314399692247753490111597424683080828541309497, 45445526640887043309920151562353944475004714326847967902223098702765197523232690199979166296694808310116029),
      (291047896584912382577522215839768870199020129915917205613613319109181997845384255314880529328848815944398412, 0),
      (306707304798997616592010846897616513988538548978917258915051582584654048205937479152054380809140562254695219, 0),
      (108303197977714135899682570212750296685982118053071746053365317535194471726778104026570069421343108510075092, 0),
      (639229278069756935925315100594455755520667188484679669763869425624830476646748496778079302882445594158751843, 0),
      (257967790636434538354537290278023271074312944858839639317593391591161310722460114425655506269454422257038469, 0),
      (363288477771995518407899561126060818610549141528332682142957554775820654282127219138732523160256095174698714, 440902027036961428960569569343809163838561121292410434629871692068409726198090170671928025885447247370752583),
      (57785542771921950752619738161019659113004224219966822641767801405187852634288857726293276431735218289150417, 504266782027883038184848771234156808042470491830137792066020254408079724557550742780435202594320151693452725),
      (663156936773114763786541153981614196063245590449597013758296395737152076775199661960484128471547275815989026, 146052613288392667949795279500334052399178224508569493346555827187778911323790487694224316940351766445291864),
      (156058637538116630347899984640305446197986903491816805886627884613579284113360537259303666585501910239279652, 449774302224319517844762763397628106178070464493136913037260429213536145127330114598644782935517132316522061),
      (405416182260883895440752763848898292598574653168386351919365249831423319839536587418701022502080349060018151, 460579306179212660847148475100770125788862608590527904000076085876118666881575889097910489586481418322018348),
      (683110730524279911771431668977505862007776351594149946327848973122754486081550017311492409975150459465278480, 177267859848962025575755489204156696025776118283017999259240514880332611856546287588395303206429325155477338),
      (697733416153691981019710402698157902319112789687644075563296304629356895314864928425336263094327962357471993, 54099538164604308387604615641287041800541783280132497300061052485573692819395210414728358643963605577537002),
      (44307387668363343055788332950599375133456685652765733626051874015532749529348862111649410816316380690793541, 445402398177401781232880885435999080499169106648175933969947127082648286157470987381994791999291177918080117),
      (575063225390118239576529821142348443240052504031021975513222041520122029576746691307377437889167532038655123, 0),
      (76653279227156242646518238197151433684737935812620525836486956193779256059220082654548802617401097416126362, 356101881553158793784478379500450122460779349106695978030585142351589646190328104398466683207380903452532740),
      (233246988928030696136931084511850739762274035124448149183846778691777868818483269266362164206575431435702749, 0),
      (524332169314513139733486377263670098668960194877623287054437860782063943295014086175669375716154749734724619, 165965744789440233953253619540230084440213473061258114711991058471296112023786004026310473610945442528611079),
      (607529771115241224041833819307345217125076591314364078028563813854779760921341553804486144752912965753921056, 603653015541953610531871986871678716661892338158875760161152434386338574070386690158513120201835444179883046),
      (231396111320116620394088118124047627449282111937451306190104371809884794646802343255923400429864779889858448, 105563997805579078118095661259951044074959322917422763953749242000514172041869724974867499000408590424532227),
      (338862068135430238971380652615374811464411105890120216660891760042039491675091304553603975145614325005888920, 666668550882087914170530201875433079516299463216299579482496596131429685172535019277854815984837544397174652),
      (70447581737458576389240451380213565886238044801808268258520411262074087352518623043713886634314523718790169, 560861056331162608016862411442760443228205238320027911351251928351789998211875945186211273623600866768807214),
      (567245470379662741570095266832204074085822200515169118728435396758056745475579957359873966326191347822909691, 0),
      (551417495308150289357136941543138791004972812026741157563001808516315464996984045735516922556235840318138208, 0),
      (372651741034532502475817556879222595807312148864344694096494369516634037661355264141898493298128225965300883, 112691369091360648306120231399032154033080680527505846687544509546488644924537955374650361556993553544479277),
      (714140221082521692196082446826179460216283845503003819159071723303412810047130927965662911329498058848111975, 0),
      (38567878875136083163845203545098090633905934430585023391593356728359242550552005660166377073005347454822154, 0),
      (206202283374661055773284902288070343631431305479153370390089228461401077842476312054140854862360764719924857, 0),
      (429492241301101571907267460893618144666573709527853217232240467787864265007693732674379608720154684936172368, 549931685710449919701763307581943523510900953538531374266652766539418962361045080837805687787791054458784381),
      (131056079856178651208785508919572085599046135219022419252364259671232347680170260068695688219325602669628517, 0),
      (652561418370269392618923636840103746477494007853486291641883751750198945425158656033647605620725182812341292, 206710891800275052948579098681893931514319999649989795181637002389319154856186166119089556259006184457667996),
      (319412868577111014316050256085775925011236759703524018824535075992926475036248007155527147543513302213932065, 0),
      (635102405621958220315607226589702513335900590885027751343176605045678024285524828158170932978354672865951340, 683190562721880485037534036335586053857276971832002961218944498975398990169994139537771579015668516612195726),
      (142967061790412652429783598708682973504180398242763443860674100783441988048135162957995574575960893290955277, 333354255653777879578808672658032361351842836550153310527123718978121123776196244885823823473653299740446294),
      (553058060886653966665940916560335489585644095974543297010901159863098107309284561221026361675330211474542757, 554111199826919369651577735113352457069670053078351075529150489261183963812769261344459738425172516777150860),
      (618875156400960845814009725600391474153036400120977286847807721291027170885715429221383183783691601812237127, 0),
      (184400928977423308301347147965329280159267347983263385481548416588796144047938640126696394715929300096266797, 579667560169759326304502086570459227960751048324973955751600508386783964177058540277862844947917026754685933),
      (691076783706720372483589294797308608119008335924437276883652207294203733954049058219676632422105197233388676, 60841996604837238020150059555300021354051964165400325053156420531404577149287562041422982597317812322854907),
      (14490766876300064598543725572334156537536311426286171230414848015102187351927471652795574954232785814033517, 0),
      (392067583216045718432345332625101583267227890509841182192197156637369211739707509286908779918825685991978258, 84986942101434997256511769606737434867313952899513239001023623882224081147092270465990620577277347252541078),
      (348931750428434292611562285696088507282440857075914086249891022882863159717324969906735989512946524466931320, 162684227223549712106413283486043265807201466102603578288681131291549863339199260809487466449871213549977576),
      (496039470773592554266555870380856962577845318703491549444769091437311535840549748550781441260967200008984865, 163431161201833187491362816762478319072478747154866717957061818723983426804642420146789615299543774839712251),
      (204218027648672362607871828612213128061090145079963996967456315609470773277306132601975828148640380704417559, 179401554109271989051680925396770574330704431142279958445398034116413466230179571427855484669746438043811838),
      (534116329795555749368376979379405476012916887998761507122884766760879666668297110349966399463371252409894788, 0),
      (240503406866576405243939748767454181540361321780860606253622066145774497574159171631455771403509035330800381, 114293213856371342620509683543049813536239377514608698654808268856944801499116589023704610668393297090183709),
      (629848328935105653286759508505223061377841318153386886006395836884025014398767386046477463670155504067761046, 0),
      (142680319302159185471971243960613139912660811037497987922623043134988968709909515360454624383963554187473619, 597365248609753347108594697126943251378064143234339216650503690235849626319556254446973711819238273057842186),
      (687531569533100418623801887256635497405664908438169938170157705533340682228793912749091388911950108308768553, 0),
      (447776438999180231024120984149699464638336255259317934441095061063298195786124377964595158149318471181964943, 0),
      (198922128823106167192379838707886744108645243823903325381053885164821855451737822813160622215151337082996374, 0),
      (260135199948954322853410060758420772214639046157432792041438428070663594494291277647710873156518754901297555, 140694175396426064445642941464526211098928513946925993643328651942457340873450899890621240052587736021111565),
      (212584597848992632382107759466054219030776843396421459070821425588398122125056437573818627439291896336325499, 0),
      (456424501631680209550246006548922697630417255960088704976337509548879084100053091414351898374753753219376834, 103030208636344082983832472686281386824338188497631472752786014970280135180160768148106237986099768673119019),
      (367356178634407961146011629692072402326670719993162027051208123869099229213721110629641564675957319753446841, 380686078740464520024015495412316424827895633860672124768112991703005776050431746742182703322798805759838617),
      (150656018255389834123466563654732158468169584604137487303727651170593007018756090808838922704219955318562600, 426303381605708600178596381120017257209780876960142301601060570947415080282631735448409872636197417258109931),
      (577283748322423397737375480694989205716373366270902516372878857892641520635553537792281209019377628343413506, 536234149718515380386625224090305019416545069946017294810066506006682854935932361025731221413476597797567682),
      (679953101779374595009912018556141858470109611526488089341869625405514434389774513006203334371974438727393408, 0),
      (710482506413449507396958448290978224835504452937454640689125182353233103304993874858347395800891665295221734, 0),
      (580941774909786513578282112324976240179590838437084090861125731816502321389923789099617837701264055655341297, 703810472439971208041298049269936295023098418399176233494638906841872074129433702197653074008984965483358408),
      (601729703383979375579430257426434531809734824784269867189871663721920251199655464322546120727923166782173346, 436041770567438936470445528109693502638167197718982298619486130180076704302471444772028119647612838342542666),
      (338567822398562915315707741115733065429501763816157109752716450728210012000232696807918832458055677182714353, 0),
      (384180647258735018542783749356470811686758443583544210714918669836064414249522626743886938370556170974772749, 208063043372739587561259812199112359990235627266607469335083422398319475271726019595889746441039108636985540),
      (197817243868938266415202316504074806775562008772539847746046997435157132698784957651217426616863011133840614, 518984064862785712873216698210430848823187115870637892836050389369964836105459533690163294619759398894320495),
      (655053989815178906946638660092324834977788651691214618987099428906885447499333255733118466545018907115235269, 0),
      (149960454449476450106872837049878765142439245249961357656879370731829316604560359254482517927707365690410237, 184843848958965497345284330840226963571938696826454281381280116717558302485587731641817026881480500038316881),
      (85661290270150176656145224803290728521004496065032260137335672595819763567949445990002061787056731080577372, 0),
      (251364575780035085441333131830319288269640531496010256299083228673358652016497083157382600934979571127263202, 63729257055406036645427919799441798288578117949874694291414350102650315593197602256104864727592411453902451),
      (41999021015495233741250806645814506576301842029497739539495714644921833977288936952734871534446998208178352, 0),
      (577639697179947955813562144241785012327555018712521277052086090085815873998920529076212460070811238717520679, 0),
      (149817094100308680789609952731837345828475596259238993481903089459475874785281917473478948963292611953305652, 0),
      (97193118549646545834124685993946555347883428021189340847764946622688136789610829574601764337142379705475616, 143827374187561655457813649818354140210185012083675641947177871060838809316325342044357532679769550285164211),
      (684570006506572939471213213404245568535626940153955948791932691540380386420632333828758340836482665637709909, 0),
      (3091697185992150372580029323439760608047171457014496030080872881601165109307674367112297026361054569315249, 0),
      (133933569411023169846372061843632321678849179810069905346392859220544971526038565749876820752884251163629370, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def factors1086 : List PrimeFactor :=
  [⟨5, prime5⟩,
    ⟨13, prime13⟩,
    ⟨9413, prime9413⟩,
    ⟨23893, prime23893⟩,
    ⟨28739737348957, prime28739737348957⟩,
    ⟨178925762979037, prime178925762979037⟩,
    ⟨3830538323149121, prime3830538323149121⟩,
    ⟨95016376135553173181, prime95016376135553173181⟩,
    ⟨929731798601457857977, prime929731798601457857977⟩,
    ⟨151878932339656740319930861, prime151878932339656740319930861⟩,
    ⟨3940110259657736019867352093, prime3940110259657736019867352093⟩,
    ⟨706682198676491225695128331117, prime706682198676491225695128331117⟩,
    ⟨106646454159157789533685339377679881781493, prime106646454159157789533685339377679881781493⟩,
    ⟨722628487007333300889070952274522903788152000950317800951137249137593238625208293906895542820245972508757701, prime722628487007333300889070952274522903788152000950317800951137249137593238625208293906895542820245972508757701⟩]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- No prime pair above 73 at exponent 1086 produces an odd square plus four. -/
theorem no_divisor_search_pair_1086 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 1086 + 1) (hqd : q ∣ 2 ^ 1086 + 1)
    (hpbig : 73 < p) (hqbig : 73 < q) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  have product : (factorValues factors1086).prod = 2 ^ 1086 + 1 := by decide +kernel
  rw [← product] at hpd hqd
  have hpMem := prime_mem_factors hp factors1086 hpd
  have hqMem := prime_mem_factors hq factors1086 hqd
  have checked : ∀ a ∈ factorValues factors1086, ∀ b ∈ factorValues factors1086,
      73 < a → 73 < b → (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by
    decide +kernel
  intro he
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hno := checked p hpMem q hqMem hpbig hqbig h8
  rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
  exact hno rfl

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A candidate with least common exponent 1086 is excluded. -/
theorem no_divisor_search_pair_least_common_exponent_1086 {p q k n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1)
    (hd : leastCommonExponent p q = 1086) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  obtain ⟨_, _, hpd, hqd⟩ := leastCommonExponent_reduction (by omega : 2 < p) hpk hqk
  rw [hd] at hpd hqd
  exact no_divisor_search_pair_1086 hp hq hpd hqd hpbig (by omega) hn

end MO239499.At1086

private theorem boundOfFirst {m t d n : ℕ}
    (first : IsLeast {x : ℕ | m < x ∧ x % 4 = 2 ∧
      ∃ y : ℕ, y % 2 = 1 ∧ 2 * x ∣ y ^ 2 + 3} t)
    (lo : m < d) (hmod : d % 4 = 2) (hn : n % 2 = 1)
    (hdiv : 2 * d ∣ n ^ 2 + 3) : t ≤ d :=
  first.2 (show d ∈ {x : ℕ | m < x ∧ x % 4 = 2 ∧
    ∃ y : ℕ, y % 2 = 1 ∧ 2 * x ∣ y ^ 2 + 3} from ⟨lo, hmod, n, hn, hdiv⟩)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- Exclude all candidates in the finite exponent interval of this step. -/
theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1.H1 := by
  intro d lo hi hmod p q hp hq hpd hqd hpbig hpq hd n hn hdiv
  have h1046 := boundOfFirst MO239499.first_admissible_exponent_above_1022 lo hmod hn hdiv
  by_cases heq1046 : d = 1046
  · subst heq1046
    exact MO239499.At1046.no_divisor_search_pair_least_common_exponent_1046
      hp hq hpbig hpq hpd hqd hd.symm hn
  have h1082 := boundOfFirst MO239499.At1082.first_admissible_exponent_above_1046 (by omega : 1046 < d) hmod hn hdiv
  by_cases heq1082 : d = 1082
  · subst heq1082
    exact MO239499.At1082.no_divisor_search_pair_least_common_exponent_1082
      hp hq hpbig hpq hpd hqd hd.symm hn
  have h1086 := boundOfFirst MO239499.At1086.first_admissible_exponent_above_1082 (by omega : 1082 < d) hmod hn hdiv
  have heq : d = 1086 := by omega
  subst heq
  exact MO239499.At1086.no_divisor_search_pair_least_common_exponent_1086
    hp hq hpbig hpq hpd hqd hd.symm hn
