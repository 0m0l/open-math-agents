import OMAReductions.R_mo_239499_R2_H1_R1_H2_R2_H4_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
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
# MO 239499 divisor search at least common exponent 1094

The residue conditions give 1094 as the first admissible exponent above 1086.
A verified prime factorization of `2 ^ 1094 + 1` and a finite square check
exclude this exponent.
-/

namespace MO239499.At1094

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- 1094 is the first exponent above 1086 satisfying the residue conditions. -/
theorem first_admissible_exponent_above_1086 :
    IsLeast {d : ℕ | 1086 < d ∧ d % 4 = 2 ∧
      ∃ n : ℕ, n % 2 = 1 ∧ 2 * d ∣ n ^ 2 + 3} 1094 := by
  refine ⟨⟨by decide, by decide, 81, by decide, by decide⟩, ?_⟩
  rintro d ⟨hd, hfour, n, _, hdiv⟩
  by_contra h
  have h1090 : d = 1090 := by omega
  subst d
  obtain ⟨_, hprime⟩ := exponent_divisibility_constraints hdiv
  exact (by decide : (5 : ℕ) % 3 ≠ 1) (hprime 5 (by norm_num) (by decide) (by decide))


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
private theorem prime41 : Nat.Prime 41 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime53 : Nat.Prime 53 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime71 : Nat.Prime 71 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime83 : Nat.Prime 83 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime89 : Nat.Prime 89 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime101 : Nat.Prime 101 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime109 : Nat.Prime 109 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime137 : Nat.Prime 137 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime157 : Nat.Prime 157 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime167 : Nat.Prime 167 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime173 : Nat.Prime 173 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime179 : Nat.Prime 179 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime233 : Nat.Prime 233 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime263 : Nat.Prime 263 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime271 : Nat.Prime 271 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime283 : Nat.Prime 283 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime337 : Nat.Prime 337 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime367 : Nat.Prime 367 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime419 : Nat.Prime 419 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime547 : Nat.Prime 547 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime709 : Nat.Prime 709 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime769 : Nat.Prime 769 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1021 : Nat.Prime 1021 :=
  primeOfLucas 1021 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨17, prime17⟩]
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
private theorem prime1279 : Nat.Prime 1279 :=
  primeOfLucas 1279 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1699 : Nat.Prime 1699 :=
  primeOfLucas 1699 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨283, prime283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2399 : Nat.Prime 2399 :=
  primeOfLucas 2399 11
    [⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2551 : Nat.Prime 2551 :=
  primeOfLucas 2551 6
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3461 : Nat.Prime 3461 :=
  primeOfLucas 3461 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨173, prime173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3671 : Nat.Prime 3671 :=
  primeOfLucas 3671 13
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨367, prime367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3691 : Nat.Prime 3691 :=
  primeOfLucas 3691 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4337 : Nat.Prime 4337 :=
  primeOfLucas 4337 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨271, prime271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8867 : Nat.Prime 8867 :=
  primeOfLucas 8867 2
    [⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨13, prime13⟩,
    ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime15307 : Nat.Prime 15307 :=
  primeOfLucas 15307 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨2551, prime2551⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime15391 : Nat.Prime 15391 :=
  primeOfLucas 15391 12
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime16759 : Nat.Prime 16759 :=
  primeOfLucas 16759 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨7, prime7⟩,
    ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime52027 : Nat.Prime 52027 :=
  primeOfLucas 52027 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨23, prime23⟩,
    ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime70937 : Nat.Prime 70937 :=
  primeOfLucas 70937 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨8867, prime8867⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime154183 : Nat.Prime 154183 :=
  primeOfLucas 154183 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨3671, prime3671⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime349183 : Nat.Prime 349183 :=
  primeOfLucas 349183 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨19, prime19⟩,
    ⟨1021, prime1021⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime430949 : Nat.Prime 430949 :=
  primeOfLucas 430949 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨15391, prime15391⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime861899 : Nat.Prime 861899 :=
  primeOfLucas 861899 2
    [⟨2, prime2⟩,
    ⟨430949, prime430949⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1760431 : Nat.Prime 1760431 :=
  primeOfLucas 1760431 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨83, prime83⟩,
    ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2095099 : Nat.Prime 2095099 :=
  primeOfLucas 2095099 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨349183, prime349183⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2556011 : Nat.Prime 2556011 :=
  primeOfLucas 2556011 6
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨233, prime233⟩,
    ⟨1097, prime1097⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5514863 : Nat.Prime 5514863 :=
  primeOfLucas 5514863 5
    [⟨2, prime2⟩,
    ⟨53, prime53⟩,
    ⟨52027, prime52027⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime15336067 : Nat.Prime 15336067 :=
  primeOfLucas 15336067 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨2556011, prime2556011⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime60366763 : Nat.Prime 60366763 :=
  primeOfLucas 60366763 5
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨17, prime17⟩,
    ⟨19, prime19⟩,
    ⟨3461, prime3461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime67887077 : Nat.Prime 67887077 :=
  primeOfLucas 67887077 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨19, prime19⟩,
    ⟨23, prime23⟩,
    ⟨71, prime71⟩,
    ⟨547, prime547⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime231979351 : Nat.Prime 231979351 :=
  primeOfLucas 231979351 6
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨419, prime419⟩,
    ⟨3691, prime3691⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime242653973 : Nat.Prime 242653973 :=
  primeOfLucas 242653973 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨5514863, prime5514863⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime376280929 : Nat.Prime 376280929 :=
  primeOfLucas 376280929 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨769, prime769⟩,
    ⟨1699, prime1699⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime540893293 : Nat.Prime 540893293 :=
  primeOfLucas 540893293 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨19, prime19⟩,
    ⟨547, prime547⟩,
    ⟨4337, prime4337⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime771138721 : Nat.Prime 771138721 :=
  primeOfLucas 771138721 29
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨89, prime89⟩,
    ⟨547, prime547⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1455923839 : Nat.Prime 1455923839 :=
  primeOfLucas 1455923839 6
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨242653973, prime242653973⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1942255061 : Nat.Prime 1942255061 :=
  primeOfLucas 1942255061 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨37, prime37⟩,
    ⟨37, prime37⟩,
    ⟨70937, prime70937⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime9743132743 : Nat.Prime 9743132743 :=
  primeOfLucas 9743132743 5
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨231979351, prime231979351⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime457675016873 : Nat.Prime 457675016873 :=
  primeOfLucas 457675016873 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨17, prime17⟩,
    ⟨157, prime157⟩,
    ⟨1279, prime1279⟩,
    ⟨16759, prime16759⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1740260534657 : Nat.Prime 1740260534657 :=
  primeOfLucas 1740260534657 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨1942255061, prime1942255061⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5194626981871 : Nat.Prime 5194626981871 :=
  primeOfLucas 5194626981871 6
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨41, prime41⟩,
    ⟨2399, prime2399⟩,
    ⟨1760431, prime1760431⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime45232564075409 : Nat.Prime 45232564075409 :=
  primeOfLucas 45232564075409 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨337, prime337⟩,
    ⟨547, prime547⟩,
    ⟨15336067, prime15336067⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime16104287707046299 : Nat.Prime 16104287707046299 :=
  primeOfLucas 16104287707046299 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨19, prime19⟩,
    ⟨179, prime179⟩,
    ⟨9743132743, prime9743132743⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime7223455728595186219 : Nat.Prime 7223455728595186219 :=
  primeOfLucas 7223455728595186219 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨19, prime19⟩,
    ⟨167, prime167⟩,
    ⟨2095099, prime2095099⟩,
    ⟨60366763, prime60366763⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8545904309573203591 : Nat.Prime 8545904309573203591 :=
  primeOfLucas 8545904309573203591 12
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨47, prime47⟩,
    ⟨154183, prime154183⟩,
    ⟨1455923839, prime1455923839⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime54669044605171143533 : Nat.Prime 54669044605171143533 :=
  primeOfLucas 54669044605171143533 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨11, prime11⟩,
    ⟨547, prime547⟩,
    ⟨709, prime709⟩,
    ⟨457675016873, prime457675016873⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime609081436656950643973 : Nat.Prime 609081436656950643973 :=
  prime_of_curve_certificate_compact (q := 5194626981871)
    (by decide +kernel) prime5194626981871 (by decide +kernel)
    0 148498930177984112474
    102640582364630617159 277700341456062255410
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3883417714508934584380963 : Nat.Prime 3883417714508934584380963 :=
  prime_of_curve_certificate_compact (q := 16104287707046299)
    (by decide +kernel) prime16104287707046299 (by decide +kernel)
    0 887745094209716601742383
    796229453602788430175027 1415994994858018053816825
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime9759311859555568175790733 : Nat.Prime 9759311859555568175790733 :=
  prime_of_curve_certificate_compact (q := 609081436656950643973)
    (by decide +kernel) prime609081436656950643973 (by decide +kernel)
    0 8675718812741224271723949
    2901058862184389124192966 4224500266771035287958702
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime120771065575459932660474319 : Nat.Prime 120771065575459932660474319 :=
  prime_of_curve_certificate_compact (q := 7223455728595186219)
    (by decide +kernel) prime7223455728595186219 (by decide +kernel)
    0 120771065575459932660474318
    101776874041892234291682612 29834193827818622896677079
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime28559970413524206947384757373 : Nat.Prime 28559970413524206947384757373 :=
  prime_of_curve_certificate_compact (q := 8545904309573203591)
    (by decide +kernel) prime8545904309573203591 (by decide +kernel)
    0 1
    22947955735328983510610717202 17998907964615914773468709184
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime140689404515152039602691025440933 : Nat.Prime 140689404515152039602691025440933 :=
  prime_of_curve_certificate_compact (q := 3883417714508934584380963)
    (by decide +kernel) prime3883417714508934584380963 (by decide +kernel)
    0 57041956579040010625870639147320
    95837633573645328055344072639471 112685891141435118240524958918923
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4071295034412362342024626608206353 : Nat.Prime 4071295034412362342024626608206353 :=
  prime_of_curve_certificate_compact (q := 120771065575459932660474319)
    (by decide +kernel) prime120771065575459932660474319 (by decide +kernel)
    0 3097411912237518208426253185722481
    829893669520112623549095774469238 482172919437990724916317674449875
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime24453589307497282752103925633313499 : Nat.Prime 24453589307497282752103925633313499 :=
  prime_of_curve_certificate_compact (q := 28559970413524206947384757373)
    (by decide +kernel) prime28559970413524206947384757373 (by decide +kernel)
    0 18591379896335004077614470595780749
    22125088161949746841758781557103868 16370259386533989594689385782808698
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1187817218708635348110499289246553061 : Nat.Prime 1187817218708635348110499289246553061 :=
  prime_of_curve_certificate_compact (q := 9759311859555568175790733)
    (by decide +kernel) prime9759311859555568175790733 (by decide +kernel)
    0 992141837351063784106378757736121858
    77000898701865439094053270719976026 867163959551272251108341945032189127
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime29828214298795211736168057503181875257 : Nat.Prime 29828214298795211736168057503181875257 :=
  primeOfLucas 29828214298795211736168057503181875257 11
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨263, prime263⟩,
    ⟨547, prime547⟩,
    ⟨15307, prime15307⟩,
    ⟨861899, prime861899⟩,
    ⟨376280929, prime376280929⟩,
    ⟨1740260534657, prime1740260534657⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime339826925227365472301469886196096888989 : Nat.Prime 339826925227365472301469886196096888989 :=
  prime_of_curve_certificate_compact (q := 4071295034412362342024626608206353)
    (by decide +kernel) prime4071295034412362342024626608206353 (by decide +kernel)
    0 43256893844207764360808373179013390969
    146668233298900287580850287489108344249 226663284421830831122371815186054954264
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4169630419999976676714320391096231074677 : Nat.Prime 4169630419999976676714320391096231074677 :=
  prime_of_curve_certificate_compact (q := 24453589307497282752103925633313499)
    (by decide +kernel) prime24453589307497282752103925633313499 (by decide +kernel)
    0 1179922908009630875698885981011765324257
    1042230471991250460070035336443167736565 2557058282336041210521913490816825501481
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime86810433612101905780732708330814772448277 : Nat.Prime 86810433612101905780732708330814772448277 :=
  prime_of_curve_certificate_compact (q := 1187817218708635348110499289246553061)
    (by decide +kernel) prime1187817218708635348110499289246553061 (by decide +kernel)
    86810433612101905780732708330814720780402 86810433612101905780732708330638998337527
    28340486950206079477850278181125577428929 82645756112709728243028365850723858007540
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6225258217059965178338656236960208260291599 : Nat.Prime 6225258217059965178338656236960208260291599 :=
  prime_of_curve_certificate_compact (q := 4169630419999976676714320391096231074677)
    (by decide +kernel) prime4169630419999976676714320391096231074677 (by decide +kernel)
    6225258217059965178338656236957855400451087 1390483697106419712
    6011794823349215055618874644264935324159142 1048109724069396152460168235540395966734549
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1477492550263226680018568511307626381525383629 : Nat.Prime 1477492550263226680018568511307626381525383629 :=
  prime_of_curve_certificate_compact (q := 140689404515152039602691025440933)
    (by decide +kernel) prime140689404515152039602691025440933 (by decide +kernel)
    0 940401389169642541206417262709502340779641488
    661355649968568219896427806023901336738951075 63281919949350706423728282650418854081199765
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1562539812482051259762979327552424790736542469 : Nat.Prime 1562539812482051259762979327552424790736542469 :=
  prime_of_curve_certificate_compact (q := 6225258217059965178338656236960208260291599)
    (by decide +kernel) prime6225258217059965178338656236960208260291599 (by decide +kernel)
    513404811306152465944730211411702444698224381 635860392672580167310968556710185563644343046
    402907044651290693756611711594537421522774154 1497155178204201027526253047151345955367327837
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6250159249928205039051856197581647807719688397 : Nat.Prime 6250159249928205039051856197581647807719688397 :=
  prime_of_curve_certificate_compact (q := 1562539812482051259762979327552424790736542469)
    (by decide +kernel) prime1562539812482051259762979327552424790736542469 (by decide +kernel)
    1 0
    3428809087595874780217866619861789292372967314 2625375283461554957790955742421541507275753470
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6342350303827029126065349992944871799732086269 : Nat.Prime 6342350303827029126065349992944871799732086269 :=
  prime_of_curve_certificate_compact (q := 339826925227365472301469886196096888989)
    (by decide +kernel) prime339826925227365472301469886196096888989 (by decide +kernel)
    0 2978846945493763153685967158944911544672805302
    5560743686455329470770621932557745944352776953 230294323808099687379512456409127397315194080
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime192074031534219468402414638899947100386009517697 : Nat.Prime 192074031534219468402414638899947100386009517697 :=
  prime_of_curve_certificate_compact (q := 1477492550263226680018568511307626381525383629)
    (by decide +kernel) prime1477492550263226680018568511307626381525383629 (by decide +kernel)
    154413751433527451213223520550601453717139648344 0
    173825590908494006543960256124686774136104772247 104575730352636509925419046514428097892519769892
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime282360484471058779761468440154058171631108390449 : Nat.Prime 282360484471058779761468440154058171631108390449 :=
  prime_of_curve_certificate_compact (q := 86810433612101905780732708330814772448277)
    (by decide +kernel) prime86810433612101905780732708330814772448277 (by decide +kernel)
    247859282505568729696033561790189619992185113020 0
    109131296079634840879873411691747220856981172176 36972165656126100019319274634733041601896683375
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime57391927899330786561765341947634472071726676896341 : Nat.Prime 57391927899330786561765341947634472071726676896341 :=
  prime_of_curve_certificate_compact (q := 6342350303827029126065349992944871799732086269)
    (by decide +kernel) prime6342350303827029126065349992944871799732086269 (by decide +kernel)
    0 9116510874607151465637350035497786267069524853961
    37867627855551224488629811143513499281073832968182 2814870325944921623704477974182190264917188463610
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime950382308031317929655147627612859886386747112327073 : Nat.Prime 950382308031317929655147627612859886386747112327073 :=
  prime_of_curve_certificate_compact (q := 192074031534219468402414638899947100386009517697)
    (by decide +kernel) prime192074031534219468402414638899947100386009517697 (by decide +kernel)
    230805714860382511152809787824952758317028281482658 502052882826728061995059977266471166653223083538245
    95872917947726589319473317386980179686928074242950 803642821744442204561925702826803818796224968739980
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1900764616062635859310295270842876366114322092780097 : Nat.Prime 1900764616062635859310295270842876366114322092780097 :=
  prime_of_curve_certificate_compact (q := 950382308031317929655147627612859886386747112327073)
    (by decide +kernel) prime950382308031317929655147627612859886386747112327073 (by decide +kernel)
    381163174881775317760481698359848630083854137850436 0
    818011794617745015113595073061398607975064063133062 1049376564849294546985505398123206506967954095576818
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime347356466399540088017438688699723323834707106721781028329 : Nat.Prime 347356466399540088017438688699723323834707106721781028329 :=
  prime_of_curve_certificate_compact (q := 282360484471058779761468440154058171631108390449)
    (by decide +kernel) prime282360484471058779761468440154058171631108390449 (by decide +kernel)
    0 182495349657659673511911640424383029327771695960538746103
    3125605973382646294577974584914528222938053974296110006 156637414244752095627104481978082170716928969904484747314
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8586999205863030515879101823350638932487158164363206465172091 : Nat.Prime 8586999205863030515879101823350638932487158164363206465172091 :=
  prime_of_curve_certificate_compact (q := 347356466399540088017438688699723323834707106721781028329)
    (by decide +kernel) prime347356466399540088017438688699723323834707106721781028329 (by decide +kernel)
    8586999205863030515879101823350638932422156452381149370004091 6378745995050415640528904257536000
    5630689365853507003800945893949477755366229328866998952215180 8421413074652709307080639903784495992960047644468193594127136
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime29807383406768099186499485398942739714123694345274554418576122066947900173041797486057 : Nat.Prime 29807383406768099186499485398942739714123694345274554418576122066947900173041797486057 :=
  prime_of_curve_certificate_with_inverses (q := 8586999205863030515879101823350638932487158164363206465172091)
    (by decide +kernel) prime8586999205863030515879101823350638932487158164363206465172091 (by decide +kernel)
    29807383406768099186499485398942739714123694345274554418576122066947900173041646958057 629407744000
    16516756759937005941794647559906248112796783106266852910923230915776489340346736431668 15008544756228019633742600327679155333242222069693340781574484066394409309117747100302
    [
      (4234098974016733723997688204521157558946935337849292659866994931480351180893914930353, 0),
      (16201652407476716159918444909455342392583453662736047227746239274789950820559345499822, 15773517148505758143180808678357596127461177979323209386047408688018836455936108135718),
      (926919901385792188935069009616149366202522047003119102672761982511153486685110579549, 0),
      (19553904651080375368728690345139765800829266490411663568860144060671942086715356297220, 9392949488868674885473499246070947288608725045134855073940664436274088025945147531835),
      (11942553312965031768287962048694162297986047236195739529864527979202554344188658552532, 3534070539607712974592481858603870105205546312898736326578674336374713384844153931191),
      (14944121452062091083218616389888891491170714748611154546608586957104388247301189730463, 18755912546357493472125849559972605176793083373751493232146341518753713619092485527608),
      (5385990137040089743281296196077102458818658638134286835831411424614374770625493500297, 6797920396791214551892197860889053870223895159400539343618010347439801194947790098837),
      (10330813940780880201864138874341343052805324166480589433173079694889538395521043882627, 0),
      (13699054087243334158125973570706454543113239929484641890020599644664399805631443733094, 0),
      (22339134654658102291207600419128688913109978507574775770062710442413216039847381997888, 29562823406551338516048377419441537470799332980633406843341910985584884527783260456044),
      (26160899718197651825182939533252898502616670368543378653313085658526292536403145201566, 0),
      (13749741170439212024296688564023676643030998364972620122932175657431806238701608238020, 0),
      (18718154773671593157777796802848986002991926056505651536463653582127015939368088807285, 18156163649161967656445101343835052593841239008259611538276509824261428337988855094790),
      (27451765261617703416517380786118889892891474478419023122265459617755377269850792025279, 7033419200409042576373413362836036705004183972825359011408777892840496462657962640937),
      (29687537683350193560438940534646479333541012987574337654471773761145988021872189330406, 0),
      (10221626778692386550443736677257749765983546182721093501603289449773735378076346902912, 0),
      (1499875835242551708428410388199760773597586481964623794664888079913367752146652125569, 0),
      (25635236815595781542511253420969970220161837898670567700192218099587486344185091590146, 0),
      (25354349708187216575950142277433932112405112020196413775638410360671320726161408104528, 0),
      (27539127064912510392795723421399746673823286797183569484527484896006411401863422645056, 7433197697340816710927595472363638642213917673670891700364785538123280323827475874367),
      (6979875470045667258408052361830087964700782820850683872344069243653962728498004869854, 1474954836547331640607907262420420439347644207845848204546186196129126203193983042250),
      (24585201727173319170224220691099173457571133537289403756155970206129059616015305752617, 0),
      (2132932338757089005364311036584628910794988359308712994852594391480494618385601497859, 0),
      (14674638666397713522688440941329991186663759634860878768827999156461951711354209902862, 17113336216381818971036922419647667721607914129129649263695676333705743410914935183412),
      (16544128814871415950202565906680965164792005999474701846438644235561586803605222770063, 25081767815792878454608052574702913147499192861355871950164795799946749113415042259790),
      (2574994775416903667845994360953302137198811037764290725347301605605189474045145377154, 0),
      (593773765319989171584726979070786010952211734531663849567956664088608456923158532920, 20633426141357654050293162635311132147428217133688400616552791115883077671507765807801),
      (24363222357989055263435057485070527845862618380230759478452954226546945153542219185759, 14425000802890967451339289768075229579645516465671181591425293790323643879366666228139),
      (10463611441593600939588370922616595304421356664341539113950252975531736998642617640988, 0),
      (6081420921376940382013497718405536148427453578666306057745506459738596287375119078581, 0),
      (28433840328270400252256088890755936719749869749535075011349456459564164965271068312372, 16466101002838723422970062085991443950819450136029021577813430301886046824331388465880),
      (29303670862158426538158231122531089626385447064564616678480972975735307334260237742851, 6984312235533236227038048518883565927637496702483602795294371243276644384421355961614),
      (13969810873941051215296982356668952178829958766712751448473033786447902670003044668552, 0),
      (21706615755988260787374304790294246504942471839163851393175323702591846859210500456657, 0),
      (5107800013581846372105693742144102764009790957922299551471259949361196674300621421940, 15200718674972482279266321758069424727589018788736428070160310891180579299172623478131),
      (29278316422043520714821148566488867721886849043724105195172406673016750855292298701520, 0),
      (18539280297518017970574673077933619279153395931959871394773924427997159755564080541856, 0),
      (15828924017128866480642881339917286474590224116841294161607111346797980955556455956522, 21142588540827147366445727848192690744837701628446595116089331273330455950607970947699),
      (3603906592139557515995943112231860520803346312363610173800629171419642032807417042283, 10213189219758905882273617484334668326475518633847548804355174666194098920515013502625),
      (7821243493373034196434407988331493112909289814619299563045914992566478613618646161882, 12666993101940115417739711968530244339642579097892410159217794590895489301615765149289),
      (25254144029716578920571025094985031581345955752854800277753329290295075616275229459503, 0),
      (13617156302620823384738635210675264299007823999804690549699761510723027139171938438268, 0),
      (19167133987485225222658279971561535302692372802732625114738227903970127923957903559428, 0),
      (27447706466070149692935619435258346090584751806346301077207609036557095103418562989826, 0),
      (16305296392254011498468533107502029973035057379749412794608796444090140342438971224170, 24846285394600324097693449947074116553742075100478648735188330602402205531985840240249),
      (22923772611683234812243380734080333719817357991693239120627537374230004220462488990295, 0),
      (18144343949021780409440038411703752181831920784082216972452895969324644355169950344434, 0),
      (28870514747165853195698508849866712954152899158762340245730095480517192373219946336381, 0),
      (20970658067311414529614622079141806697067043193280536871657479304227572028817225090862, 0),
      (26455776066298009880017951205947425765786444522246192401587196989256198657764017060955, 20306809017579542147810703455492466447974414985796416848664676238446691443164513687788),
      (7328724575884298692476334428690994709328556883078600491307014129218597966065515092725, 0),
      (8625044566877543086755796874326137881646190339364452552444921622080680719879079112408, 0),
      (3945948094263696806526961665069873549962504387496236103615353144097784577308054173852, 23022347906266574540596513764614062884082538482541704834176568706956298949780426490198),
      (27215310951501454594408156914247790229267719521628171010103347809442283047567158775518, 16556371357996274774754281282459399545364808448186607676246626163804877526733963380252),
      (12816653798518866840568501692723037360268589865015058004695039285556219733749682255732, 13896540872381368476595407427674038132774153119992643533201522280741526903160037806965),
      (19200818703073237906389829600799874405736101464468286862224306668925869539348351310041, 0),
      (23812844002987106963659704228888468757729620645178233628574753822678781051732424385806, 24445950239749776456367550322642355880251628803888838066096936663078645242004487920354),
      (1985560191882944908763247945464293150211571526943063134640441140280831758368894018031, 22880163579573589340075753032434217769888812944296866852668678138194620237873898893740),
      (8041073316559392619481201247812660236421949168996716413803754076390216957930403668380, 21428477347519973669011820645233091117446681599986175766977722718768826070257934827894),
      (20353647406384006847184639036674709943603616812983092241123926428438511258746339720683, 20703846870749193397110901743296724909930555221446598918023890632402180259741338798345),
      (15082592469497134939230570528404306475116126806234051957115370465745494475835769835434, 0),
      (18166735313749158117351541971050793829380506132555018731343634264421369976032122886792, 0),
      (26389314076779625302122444675319035909046622481926965682454084641156911078528153188298, 0),
      (18340002996659946667004070347733708698720045645752088871923707944516309903218131860512, 722934558982957216231955101114702813367096398963121100375048416671832550373850093851),
      (25143708596565434102958152940304065361251493953846570595253633530666387586860486476053, 0),
      (13056202950442979598824322857389247629935797851945936072362553171777576555920757593058, 0),
      (20703597389833420494865666092483284108270624593203881083487705900385192727570784453064, 0),
      (23136424183459826497907832256365516125284675087824707436525899762713504532467414669169, 0),
      (8291812141943218636400318215081714822875592338505746657358137650820112458674815452243, 2390680554219668085850951832320179805878551456947348027812930538929556788376867099320),
      (15131594405818902603212993272228205909989609461847003588929271859875777986092111138934, 14050437539174027722468544817858301515512046584005188651811142101486155283576930308377),
      (23659178066226878710731595653300806556582155476798899787118220704966825123954362984809, 0),
      (25393286703735519283552299467448041679754018708996880757527844829459398496147651106372, 28008167665221906678412986150759371492160389197111751433974334231949422977883115692143),
      (29059937065607507953476381425750530220366290832157480159645338496531780204407427884545, 2969954776502076415599749213570108866034613039755917430650973614665289988120866692690),
      (981180768036438961811598769441310002516490180116561136326196072228091843810000853022, 0),
      (20358928144836761105150035055124079783080266394348727752092700193670829729465518830253, 0),
      (9786300314374285245302262055353588211509628446050717830686237916150323946332261758182, 3273268253976853770010084692620490827887805543707633971434136578968674819806705340252),
      (3806077611224030475269743167090451792541468910487765247112526358028299757848671030127, 7527574257006470985718098408212320471233460750894511218944384960276246372340171958680),
      (28560786254348726294950337501542152795408140610447492121795415027098180707623319110171, 0),
      (21227051515232111823903206731556430575011191439015373622705215678980056323258017382778, 11641977675967116122341491698113045837505426564931624079827639743264063378508707543648),
      (7942198216316136330647938383875171929281229609404736566977111245109390182444678815431, 0),
      (12111460537598164786268055117947151231697657659121667020129736945166051270451739403702, 0),
      (10818339202791055464812104593380538854460877008114441755243595997393837017040374355519, 13176727271191482744070610815406581839469413544014014089424910359656094408521298411596),
      (23040117610225750138837175456422637132755766601928867956352418631065799125336301002074, 7267022528213052897684280609734946294239193497908201968654486869825378088291652233770),
      (16687102906978396941942950224893071623748402858465390607115226070795425504548407793308, 4914989751515482441283374049674262799429758656176654512172683733148464900017319152009),
      (22354386731024357194185282800270321610658811983166508968566029436513639458276872296646, 8812780522960749009977254304229255666563847227005404344252831175866760727921132335003),
      (19471350768562434333046220642515461087772312400010309042948620173612079015196666337037, 0),
      (3203112967745489848585267467635781265660813880006639458463329609361764317009633956807, 134503395858393403539450710442894540135812827094462357888036388350706038712070830269),
      (5169374208125335757652400256322010371980446753395696446124252216048823544938704844602, 0),
      (27253200741598385293398089007651759176643187892988296612085244689163593807168131471766, 0),
      (10533225178546862534327425319702196928639249537521835990579247977243911843928959756961, 0),
      (25765021001865543888790343362207455296734024202234435955469922201926267671887463143892, 0),
      (27503941029804546888803011681734938704826589587845380198163742275627750540036589816481, 3923486739167092048537574969897122281778798358994974214933553746316906974009607235170),
      (19569552397413709073209120507929881066488872404169501053782370100866022470889583644427, 3835268702995931813214353906982933885181840639513498716382246690517522243908604413640),
      (27586491051693006723209536558263650109136502542713397585005447014398595852643991265024, 18887359919348524232157800927756600631808490400626220974136331417750802107668320151607),
      (24140226125797420344353531250977247265567679288174339795645853449289449775710103612663, 22019322114868533302533938640476804972385692148383876430879119239831038127593232926278),
      (7835263049136548519293698602856882197893599854548015085323805542565522590510009211891, 0),
      (25209498812501963590669498858168267997401068416451461186266609640176070434452569639263, 7149336474222669818414582583311141636979611803316243067281720341779179317964511762032),
      (19567431723824133790856217007924986171593547336288491616358945654341930151815545689911, 15433337035752687518579570935109242770211186125778366548489066192972014789170818335631),
      (28915689773019535524870220631245650980303614850021435282287794016007467154747169137201, 3743087025984212351542034489883336276081186439919074977809206077647425217776743858689),
      (17080955114790452804315695007160851504370103018855121212603783319327901168859444609907, 0),
      (25920775325757796160012430661831292652771571636572807719430289151862318291209569867613, 0),
      (22042517136526806552581761157677844342332660107627608680230662397231921979210319748884, 833911116299114923096506302459808107322392667275866147569589541809487828540259823509),
      (7405075662792056708436430308321153615235904464445797552168655210781158199600313942765, 0),
      (11032718008658087876127803263617967893808199491316643409187444605400959607582644861393, 0),
      (2824716899527859588129793343328995740408758275584353375434638667583615255812571329869, 18504494467012887902905184489856426821914262970434444445237834816033936937462142973080),
      (17422994236085217853264694618170306475891036638913524195677075933807582920644162564015, 0),
      (26191611030518001262395559462977451839684297940877166412690143501034924407326541617796, 0),
      (10106718235647576079497300195386815684110737093534294346721368941371318589310774120841, 0),
      (29373867352380342579284831267696705944273018900019432497377811040883369063964535495985, 11300086627226616327145091060246816976404419069308008778117823716280331541958321101663),
      (8942415073086332893286254776694717198969869117236383328429106606617804548661159408585, 12249029984651677778299596856656360766741795232684852526064281661535594587337951062318),
      (2632648898715668114623407091712321321710468184534157317369974368867177014194206065442, 0),
      (23617675980234956078363456040217462010773464797607092275719151385609624112164470154136, 6476832281548690576567608195740952976074489683460231088548790297488043162354177174458),
      (18940599470883352948659979505314978078904813637270870319838181856051197157307031822062, 8826429755383961897007836416392059495800520529305319159230473323115453748531303345893),
      (12318963053862260868816312399417931933551589703731216827025340797251428830516916109614, 0),
      (24005498321368426803445832266212583619969413556710990317630283660918138558309727340588, 0),
      (21021856381688179017225952109855782556982391692723039748998762973254069507215856970664, 0),
      (4135711458260310772720519263743101776520889211759844285172859031179256793710020011968, 18660535859330394639959682180283304843165378185507496441423463123384301247192110640612),
      (29191779135444729700155431129531848582036307805088914144783194621891760486664817779708, 0),
      (3212656351763031504406967225173637195648028741603234479837603647897197904743138135678, 19777947136789603857743288416425342769054101300764655932348988833429811474772208004715),
      (3738938622525478520254206258924063037812072708365688193106941966325879206075143802270, 0),
      (11465441978261758740478901128100863255225364002281403425021883086922047797202569007375, 0),
      (21624221824411117415098496175019803330717611380862772471854904504207392072985924748695, 0),
      (7941666316124378137428405560425295981333347845388878600143816481464056852951941516744, 0),
      (26797561858677815094073880471639072341087005052672894146624936367699443755375986718355, 0),
      (27977190252126672599729934024778051088599985879008196367747499779782845624704120822021, 0),
      (15143114332432397030499289339638170916312293541220361488479582353214792845505264613557, 0),
      (23891186336575929828121564082367131552367822823488750652363738578414167999936495141422, 6825604178944424887350337011420207867554613679209082946919575216192378383654923540565),
      (14356716509997460619596631207465136435343979457309980176159447610735156952900343224813, 0),
      (2688549829739135653605860610115334213430630542560344633466095834572247354921360900918, 0),
      (17025767939612182102918337179394162945084176095912739610707555610731552219260839807173, 11536518709912266112104992904823526228681117298454336381187004272870978064257338789179),
      (13009571721856095739785557320015740048938198223601187103109038113956645409501458901127, 25510448310482723798222786859259908925025327444217425374388654464201337291006161805769),
      (2164095270713344883103031934028234841172440464938903604521836856724729207468403904044, 25214377889658789881393128593271594090807355831587904282415172344892003755935526647376),
      (26487928555238597408275136372235646313877664280346525093461351635243059953696588565548, 0),
      (15578486590179581046044081989788061899839723527991342908189133423554223602726609747867, 0),
      (25397365006661267905758408215248980385650239722421873308905973401034577865977956000767, 0),
      (4565553843292761920968548251362754685667475025612016441305071039573398837780650487238, 0),
      (15734923495398004671621815711710852706172148182623072666354688049731886601571722338024, 19397231081510715222957329712326224223007333374795594073075930233043867654378978881701),
      (2729414314407400264768815395274684229741484029404225771794673145457758106849025807405, 0),
      (14183160935453843936415126529557269204039065339041765126036326041272127579985102865315, 5652159351375597388696125368938363371083127411570717561979227475722289542953145528341),
      (14293637690975976812538754611523344060496537252025667983786593387206177762645721615482, 9799970835709220793856561544361103018311922301920011604142961715162701488737401651485),
      (1149668383641832807443056066916643957651089540119940265426302117452916278492830124451, 2814539727696036950958697609827736196776448460164656189788285766358574700381316441251),
      (10157605017009050723964629635116432646896923719643027580485477447894478888089979846780, 0),
      (37860647543545327661413231560789918997441424390610453564809596499709522773215306117, 11018041606995144645625372949750127328661330699881603433305353421560780633139752100216),
      (13716397323441942920121606288891297430296995814941749267385044359076678628444285015777, 0),
      (12644186001350938098274111415300924816499875103744143000958306156621002581613222054457, 0),
      (10729304564404291674248674061174431977816955080011943405104387869995128189189775254444, 0),
      (1571820543937755318849420031745929183379980149561917068556440314827958919129974688092, 7982443548390630456794238349381562517542677704246750539350504758651773311813742473820),
      (9542011902914657673386387331852205644407344344116297372280358481774340775801382206393, 18663016683973131715793660336768157758372261989865673069449341177768903805172369248749),
      (12447713677212019356710586116889188891441079456512112800314489882123614775255441189429, 0),
      (9389600977784076845284963214489536416359061844855651569510212298460867764385509584769, 0),
      (18411947737896248826673729289319447284334453478855653367880226365341468412243476786451, 0),
      (15873259530069190160211204650396166000721031990945351040061167944108934104361876768787, 0),
      (11465713158194048194343397743575123314847641466704829606519258680166415976495531034109, 0),
      (2108692410379370349328400561012068712770826826036172840295979165233434640003897284693, 3057051536111260568970956774413167931302367775374049477425650631194032424782183226864),
      (8615699862930796123569060981547109155990053418688724755416180196295848609453074787630, 0),
      (25602347700379068769455083446581972459269321311052057789059335407952410769703609911620, 26702183421282090171467835368154029549435237200134945485898016240488837767300130442618),
      (6993436405609373870351166804713371786963189448872554680203668181066304932931701680937, 28920680991021057443439932477634693262016838183296402843987428987484489526708271241285),
      (12248525493832097362069282275764947825293783248945037430103882527525756649288889499094, 15952262276932970554054049288943130836906196488678036960160250912602267112668397227318),
      (27732027916599085291620448251088695041667842859378365168646271861024820418214488513845, 0),
      (22150192770687648156632460162117015839756132976336943427221595309941977114375315689687, 0),
      (19715738459121461189526015032133661866991136369538189459457015485712717005364588725860, 4042627997952674344489121535344617185437006836204582818948908002889955412231325806534),
      (23900237978369412054170472569857624422800353254000574081129652814968010618120933447094, 0),
      (27324153313675630709378726185094979505025639034364028991069592031521193663353919163872, 27426398984220697656400858895504524847078589067058579554579332151523739409398878308093),
      (27337250270893244792985099938236065889455811149415965924046095526908106723362680174300, 0),
      (23600130060992262721159955784340133174360845132145660692111900465545840368510259118969, 0),
      (7026843667325113267674547666343677378957830219115647409095089488213053140441628422462, 0),
      (14341972187202907205195222401004823703229175788228681075062504475482272514734587853406, 0),
      (12037969412288062077211763080375192636613251332055086344538018615389073534675015140188, 0),
      (29510551936252874801823081266185487449373369108188932730371656216608376387333598632583, 12309971955536093943111470733493262146836473923217290870210460732390905864148867670176),
      (19020160185019167066631270452651958667352569373025587115707157612408936526578594093710, 8919411225550631857797709669692926945315920955669452074642720537105249754623865860419),
      (9988359481020798570482395823270025897289056295880735640917593249021133838377571428728, 0),
      (27027018820163838569560919224810482832934889409310402232652329874339737261369321668782, 24091344499368292678437395454463456350025026039817848144476041724142247162110271114688),
      (15902798453877596939442987880587425081892469097443612660267219042474519720062320376333, 9458704623306784869602383427279998016242948333263666466682630693418763459702439716259),
      (11913790480878972760968915212009555148674527907860741206644620048754961130740438831180, 0),
      (16620841750840565213023027738014538056326826446593963149291234155793108041970054580742, 5434136697290790188422324147263865249341343548093105246182191970002141614255254117236),
      (11416049178091853091891880317075723466936260569799847861301978801148479376930093001931, 18725194845285807542069870059732318238811013106529940698863418898468350915697550916550),
      (4868136068429511945664642365749691421119490604174901907629373986769110974492112265176, 0),
      (10157999939392875145196493782507069449689225958904054942710405642778803987744766057421, 28634942978081768585731857066427677268013356418443037188178525305598932283788422891561),
      (2383193455477480637498407908021367443199689746679524615662149195301200241660226333717, 24157994132960591458645188737557922800497201282247982206730892923762052723865408017717),
      (16187206395490490438169801941801576886387650222211405922873482779266511181120866990482, 0),
      (13589054886134393130508150296197817764214543991220610302851034089181138991466606820779, 0),
      (20275557050137470733681840038864196682829793389448052148465675171869934184351682125965, 9353601979093998832684218711580501039288897378113265863778132512017622181394323449497),
      (15866928069226225154603779596329260457654633804382588003305997205634693687534329587767, 22564637025191073238007205005505257825427144360643934507077786147102553820115729465141),
      (28438370220052870252396966646662571011622620647353594001310278579119550453855521993507, 8632013547295150026691747416165518299337507739796501271040942394493156287125086189981),
      (20556467440263005026976640174219264934394988721723737313837293319194917513807195597088, 0),
      (26937047513715182520458202342081968940326673405795472278881241238776495425768805905420, 0),
      (1812453092715404464508103435626378459031714101048935790710808999833577131777614783005, 9751918008900366551167398329871078039070100492343907603771347761190598492251027881594),
      (11019685533262094837009834220530044300313533867279529995280789689433731711377437895879, 5734935606400207985632849436369183008987731998674887741036298984347814746671639729591),
      (24597797720481475426075770826897197344594345053078133389416622002574752481574079537993, 21675518262419830734617611399414189779683884285390932699539675214160403261483809973019),
      (9791803453659531295362903827751527608513964744988212931367763930622985210031946184489, 17409561136047832569776984794375754380701070774141911610431685910192637969444232072463),
      (18070836149859270459196387662054159227301461886701565466562994028766904925382528343622, 25228773937759128332682332640428204602997469349950959097180440319928759028813763337689),
      (26647729954896962791734248557870932545983809970476597040808564581450689385098067281952, 26604097630986164791313746616552130589434643230569043639942372384754984542525536682627),
      (23503959792148082698127115684545145792504366063518490628841104343004603961591684053108, 26844116929329443815871155410863345242639996125242437267120466428605547534956373944484),
      (28684574476376063082010159762821106407925508592127269595941491633163857035234073940688, 22270548631085088035822961319317371476032872588600688714606682930274917488470991866195),
      (214695596142890902614601339808827808519818403267357737664801836910395076026267185616, 18012126827266720021476056663726239996428125165991459415955190772674933757628763170917),
      (22954669803367090929504583089468628652279295858060843368408722041789851353398370208765, 0),
      (10482468717756279600870191579908348731683547123384801812564934965011868214613166437003, 262041252927000275563923784235474158516877509290431499203448323006383312915161083515),
      (16501250220373104206123885326819936493742936197772103314057133471625246926443712334553, 0),
      (14701550373475906601964343625763346289171075496140319474624707382347976657523918416983, 12614297528590742426232947935258878794681059727377524030218096579003847272854505380091),
      (8954500972748527684033719061054625932107291817928276228534234745449343064994206318494, 0),
      (17809375605178636411047854934165124048984342650955571956621077947155246947035291355123, 8819025082007235582648677474594493269768581542632606355768705349446787819876265652534),
      (25859049528229193512455030181971102858378077153138187259251911621105920833146319383307, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def factors1094 : List PrimeFactor :=
  [⟨5, prime5⟩,
    ⟨67887077, prime67887077⟩,
    ⟨540893293, prime540893293⟩,
    ⟨771138721, prime771138721⟩,
    ⟨45232564075409, prime45232564075409⟩,
    ⟨54669044605171143533, prime54669044605171143533⟩,
    ⟨29828214298795211736168057503181875257, prime29828214298795211736168057503181875257⟩,
    ⟨6250159249928205039051856197581647807719688397, prime6250159249928205039051856197581647807719688397⟩,
    ⟨57391927899330786561765341947634472071726676896341, prime57391927899330786561765341947634472071726676896341⟩,
    ⟨1900764616062635859310295270842876366114322092780097, prime1900764616062635859310295270842876366114322092780097⟩,
    ⟨29807383406768099186499485398942739714123694345274554418576122066947900173041797486057, prime29807383406768099186499485398942739714123694345274554418576122066947900173041797486057⟩]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- No prime pair above 73 at exponent 1094 produces an odd square plus four. -/
theorem no_divisor_search_pair_1094 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 1094 + 1) (hqd : q ∣ 2 ^ 1094 + 1)
    (hpbig : 73 < p) (hqbig : 73 < q) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  have product : (factorValues factors1094).prod = 2 ^ 1094 + 1 := by decide +kernel
  rw [← product] at hpd hqd
  have hpMem := prime_mem_factors hp factors1094 hpd
  have hqMem := prime_mem_factors hq factors1094 hqd
  have checked : ∀ a ∈ factorValues factors1094, ∀ b ∈ factorValues factors1094,
      73 < a → 73 < b → (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by
    decide +kernel
  intro he
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hno := checked p hpMem q hqMem hpbig hqbig h8
  rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
  exact hno rfl

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A candidate with least common exponent 1094 is excluded. -/
theorem no_divisor_search_pair_least_common_exponent_1094 {p q k n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1)
    (hd : leastCommonExponent p q = 1094) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  obtain ⟨_, _, hpd, hqd⟩ := leastCommonExponent_reduction (by omega : 2 < p) hpk hqk
  rw [hd] at hpd hqd
  exact no_divisor_search_pair_1094 hp hq hpd hqd hpbig (by omega) hn

end MO239499.At1094

/-!
# MO 239499 divisor search at least common exponent 1106

The residue conditions give 1106 as the first admissible exponent above 1094.
A verified prime factorization of `2 ^ 1106 + 1` and a finite square check
exclude this exponent.
-/

namespace MO239499.At1106

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- 1106 is the first exponent above 1094 satisfying the residue conditions. -/
theorem first_admissible_exponent_above_1094 :
    IsLeast {d : ℕ | 1094 < d ∧ d % 4 = 2 ∧
      ∃ n : ℕ, n % 2 = 1 ∧ 2 * d ∣ n ^ 2 + 3} 1106 := by
  refine ⟨⟨by decide, by decide, 47, by decide, by decide⟩, ?_⟩
  rintro d ⟨hd, hfour, n, _, hdiv⟩
  by_contra h
  have candidates : d = 1098 ∨ d = 1102 := by omega
  obtain ⟨hnine, hprime⟩ := exponent_divisibility_constraints hdiv
  rcases candidates with rfl | rfl
  · exact hnine (by decide)
  · exact (by decide : (29 : ℕ) % 3 ≠ 1) (hprime 29 (by norm_num) (by decide) (by decide))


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
private theorem prime43 : Nat.Prime 43 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime59 : Nat.Prime 59 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime79 : Nat.Prime 79 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime109 : Nat.Prime 109 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime113 : Nat.Prime 113 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime131 : Nat.Prime 131 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime197 : Nat.Prime 197 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime251 : Nat.Prime 251 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime271 : Nat.Prime 271 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime317 : Nat.Prime 317 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime389 : Nat.Prime 389 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime541 : Nat.Prime 541 := by norm_num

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
private theorem prime2213 : Nat.Prime 2213 :=
  primeOfLucas 2213 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2713 : Nat.Prime 2713 :=
  primeOfLucas 2713 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨113, prime113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5023 : Nat.Prime 5023 :=
  primeOfLucas 5023 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5233 : Nat.Prime 5233 :=
  primeOfLucas 5233 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8191 : Nat.Prime 8191 :=
  primeOfLucas 8191 17
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime12049 : Nat.Prime 12049 :=
  primeOfLucas 12049 13
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨251, prime251⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime12503 : Nat.Prime 12503 :=
  primeOfLucas 12503 5
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨19, prime19⟩,
    ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime19477 : Nat.Prime 19477 :=
  primeOfLucas 19477 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨541, prime541⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime21821 : Nat.Prime 21821 :=
  primeOfLucas 21821 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨1091, prime1091⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime86269 : Nat.Prime 86269 :=
  primeOfLucas 86269 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨13, prime13⟩,
    ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime121369 : Nat.Prime 121369 :=
  primeOfLucas 121369 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨389, prime389⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime381749 : Nat.Prime 381749 :=
  primeOfLucas 381749 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨19, prime19⟩,
    ⟨5023, prime5023⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1086251 : Nat.Prime 1086251 :=
  primeOfLucas 1086251 2
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime20468099 : Nat.Prime 20468099 :=
  primeOfLucas 20468099 2
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨67, prime67⟩,
    ⟨21821, prime21821⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime36558773 : Nat.Prime 36558773 :=
  primeOfLucas 36558773 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨17, prime17⟩,
    ⟨43, prime43⟩,
    ⟨12503, prime12503⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime39750661 : Nat.Prime 39750661 :=
  primeOfLucas 39750661 18
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨19, prime19⟩,
    ⟨59, prime59⟩,
    ⟨197, prime197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime57521927 : Nat.Prime 57521927 :=
  primeOfLucas 57521927 5
    [⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨11, prime11⟩,
    ⟨31, prime31⟩,
    ⟨12049, prime12049⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime900596357 : Nat.Prime 900596357 :=
  primeOfLucas 900596357 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨20468099, prime20468099⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime916978591 : Nat.Prime 916978591 :=
  primeOfLucas 916978591 11
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨59, prime59⟩,
    ⟨5233, prime5233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3298311361 : Nat.Prime 3298311361 :=
  primeOfLucas 3298311361 13
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨381749, prime381749⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2454574823653 : Nat.Prime 2454574823653 :=
  primeOfLucas 2454574823653 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨7, prime7⟩,
    ⟨79, prime79⟩,
    ⟨2713, prime2713⟩,
    ⟨19477, prime19477⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3984238283369 : Nat.Prime 3984238283369 :=
  primeOfLucas 3984238283369 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨79, prime79⟩,
    ⟨900596357, prime900596357⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime27737993550233 : Nat.Prime 27737993550233 :=
  primeOfLucas 27737993550233 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨79, prime79⟩,
    ⟨109, prime109⟩,
    ⟨57521927, prime57521927⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4215360658566997 : Nat.Prime 4215360658566997 :=
  primeOfLucas 4215360658566997 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨131, prime131⟩,
    ⟨271, prime271⟩,
    ⟨3298311361, prime3298311361⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime51037808799578803 : Nat.Prime 51037808799578803 :=
  primeOfLucas 51037808799578803 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨197, prime197⟩,
    ⟨1086251, prime1086251⟩,
    ⟨39750661, prime39750661⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime758764918542059461 : Nat.Prime 758764918542059461 :=
  primeOfLucas 758764918542059461 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨4215360658566997, prime4215360658566997⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime381364611866507317969 : Nat.Prime 381364611866507317969 :=
  primeOfLucas 381364611866507317969 11
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨79, prime79⟩,
    ⟨36558773, prime36558773⟩,
    ⟨916978591, prime916978591⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime604462909806215075725313 : Nat.Prime 604462909806215075725313 :=
  primeOfLucas 604462909806215075725313 3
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
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨79, prime79⟩,
    ⟨8191, prime8191⟩,
    ⟨121369, prime121369⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime21516934075551735045460207369 : Nat.Prime 21516934075551735045460207369 :=
  prime_of_curve_certificate_compact (q := 51037808799578803)
    (by decide +kernel) prime51037808799578803 (by decide +kernel)
    0 13663330472731012247717617908
    16051980495758188541656550141 20967539634242709268416797242
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime36180429006588205259329036009 : Nat.Prime 36180429006588205259329036009 :=
  prime_of_curve_certificate_compact (q := 758764918542059461)
    (by decide +kernel) prime758764918542059461 (by decide +kernel)
    0 35408458426912330227475840633
    4718623918651504035423603636 24386296065800963251132988049
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime35343578806597350581095462079236795999 : Nat.Prime 35343578806597350581095462079236795999 :=
  prime_of_curve_certificate_compact (q := 21516934075551735045460207369)
    (by decide +kernel) prime21516934075551735045460207369 (by decide +kernel)
    0 35343578806597350581095462079236795998
    24400141426404596057040513118547742452 21167726741378366211212451515070767869
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime108928238459122840551446406819322573830281 : Nat.Prime 108928238459122840551446406819322573830281 :=
  prime_of_curve_certificate_compact (q := 36180429006588205259329036009)
    (by decide +kernel) prime36180429006588205259329036009 (by decide +kernel)
    1 0
    87126980815778797618172183725223262322275 16439850009325435790222491401732829690945
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime150256274092865574269123347432499358884997609304944169 : Nat.Prime 150256274092865574269123347432499358884997609304944169 :=
  prime_of_curve_certificate_compact (q := 108928238459122840551446406819322573830281)
    (by decide +kernel) prime108928238459122840551446406819322573830281 (by decide +kernel)
    28667227797108051385805835499804642522545815824238203 0
    104062290387687961723470171436125551378574047912081496 57965801494484239866633209998898799871648911399789067
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1674476296472607229621384235719985957488487059069278224053 : Nat.Prime 1674476296472607229621384235719985957488487059069278224053 :=
  prime_of_curve_certificate_compact (q := 35343578806597350581095462079236795999)
    (by decide +kernel) prime35343578806597350581095462079236795999 (by decide +kernel)
    0 313690318403057731641047907904376287507148171021095751865
    1433170205407213625283108014972457433866000759356257581889 1100897193870814527556955273670860564983644349395867037245
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime7447001456590603591926291345278267276964494319738107517013 : Nat.Prime 7447001456590603591926291345278267276964494319738107517013 :=
  prime_of_curve_certificate_compact (q := 150256274092865574269123347432499358884997609304944169)
    (by decide +kernel) prime150256274092865574269123347432499358884997609304944169 (by decide +kernel)
    5319943156932287116751924044559782388674732771924760150756 0
    3601407575862193851776608267754967029776269496421293936608 1531538786470176618851064527976938101854223403943092831826
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime890777540212651317993054318214049885037339049558804917301749274531 : Nat.Prime 890777540212651317993054318214049885037339049558804917301749274531 :=
  prime_of_curve_certificate_compact (q := 1674476296472607229621384235719985957488487059069278224053)
    (by decide +kernel) prime1674476296472607229621384235719985957488487059069278224053 (by decide +kernel)
    0 151923025290707090838335695391256314047287840395146724623274294293
    799040098585754446154018951940522788505379785780867403794118813904 383627352477212076010214625081841587037602875099068590931792411557
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime22505484754919693209930019426080469997813929818226412216216999194973816547 : Nat.Prime 22505484754919693209930019426080469997813929818226412216216999194973816547 :=
  prime_of_curve_certificate_compact (q := 890777540212651317993054318214049885037339049558804917301749274531)
    (by decide +kernel) prime890777540212651317993054318214049885037339049558804917301749274531 (by decide +kernel)
    0 5607056921120274676280762930651445789724810114969498594905649847271574020
    21837510857719363549487352430150921352039402344599560261488367044458563142 439708923382387311136063540397330882190954430154867545143542716342836997
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime59077331148508453475383311265042917620451452577087484839870325379674138134637 : Nat.Prime 59077331148508453475383311265042917620451452577087484839870325379674138134637 :=
  prime_of_curve_certificate_compact (q := 7447001456590603591926291345278267276964494319738107517013)
    (by decide +kernel) prime7447001456590603591926291345278267276964494319738107517013 (by decide +kernel)
    35663156624651867797936381691510559152063050349427716892348345861993312215381 32453391618368150436976244814879928351202161628331961843134350255121508446985
    24455154124723254335425477316743224919231293925188849206432820850619367104696 51833783008976645143410684241603077797539332313088404475870206127128034399118
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2343243262674439298647603658016662284497655289599328061355584250456183246024254109 : Nat.Prime 2343243262674439298647603658016662284497655289599328061355584250456183246024254109 :=
  prime_of_curve_certificate_compact (q := 59077331148508453475383311265042917620451452577087484839870325379674138134637)
    (by decide +kernel) prime59077331148508453475383311265042917620451452577087484839870325379674138134637 (by decide +kernel)
    0 580550207525946077418697964089252848562394322773596309111259951544884325032204434
    2341471207719198987985571747424210343725264822065388643538518408157606003065544612 248095411153257738233776893438318942983875943691199438317074138359771097497425296
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8063100066862745626646404187235334920956436817952800553106746893740659563487440734043 : Nat.Prime 8063100066862745626646404187235334920956436817952800553106746893740659563487440734043 :=
  prime_of_curve_certificate_compact (q := 2343243262674439298647603658016662284497655289599328061355584250456183246024254109)
    (by decide +kernel) prime2343243262674439298647603658016662284497655289599328061355584250456183246024254109 (by decide +kernel)
    0 2235856440257840203722379634848884629944746619010363523498628281230895936125838543198
    5082998195464964300110862951844991618874691539051321280269032353684381569639355223022 1658349855545033741287442891426248076576574610711270594373870559779427919779911146020
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime341215655245385743340694689990944551233572745255265849264723544786085825146692415653829 : Nat.Prime 341215655245385743340694689990944551233572745255265849264723544786085825146692415653829 :=
  prime_of_curve_certificate_compact (q := 22505484754919693209930019426080469997813929818226412216216999194973816547)
    (by decide +kernel) prime22505484754919693209930019426080469997813929818226412216216999194973816547 (by decide +kernel)
    0 200365136906041236269578549016672234064001219216953288757239519272669847528139486761903
    47918736139373894344564234251747870270485798041153816951837582049177608425914171112169 97665929773383734951433193137721672543383225347774943546397287653280618870169144294635
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3019076117611173057078466617039877389314651650299326182806813456439468385707800639378307717 : Nat.Prime 3019076117611173057078466617039877389314651650299326182806813456439468385707800639378307717 :=
  prime_of_curve_certificate_compact (q := 341215655245385743340694689990944551233572745255265849264723544786085825146692415653829)
    (by decide +kernel) prime341215655245385743340694689990944551233572745255265849264723544786085825146692415653829 (by decide +kernel)
    0 2531096886931639659649620282695161843899006607701694039971783178452508792443644112274994013
    45581542777774847333120003583262044772246430062391686982088089467103499989363932578980245 728717189801885924685296110065088931806016189907105136393385161959560841264378916890217658
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6550552852979432016577347666790379809021175293333990869913536051127952202402438114956260097541451 : Nat.Prime 6550552852979432016577347666790379809021175293333990869913536051127952202402438114956260097541451 :=
  prime_of_curve_certificate_compact (q := 3019076117611173057078466617039877389314651650299326182806813456439468385707800639378307717)
    (by decide +kernel) prime3019076117611173057078466617039877389314651650299326182806813456439468385707800639378307717 (by decide +kernel)
    6550552852979432016577347666790379809021175293333990869913536051127952202402438114956256706446667 77986137112576
    951330797405292394695266877342067039715064603514194639421508942279539785868258460476700221716410 3458481656691101271904707101951346919292609232726652536666609424458231490386325288333337365068704
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime70315009259393011149863915343358384509375435855888582310529047716586885832772499625941221539546051 : Nat.Prime 70315009259393011149863915343358384509375435855888582310529047716586885832772499625941221539546051 :=
  prime_of_curve_certificate_compact (q := 8063100066862745626646404187235334920956436817952800553106746893740659563487440734043)
    (by decide +kernel) prime8063100066862745626646404187235334920956436817952800553106746893740659563487440734043 (by decide +kernel)
    24002702725812094139236618800128505731945735353773341672433267576892211732165983811951090456058725 12921378437091255282653358464486078404358287550744536638088838168790565481702314987935102123864552
    32158977128404249554923977988204592722310928517350766517745555264661529227389467067859625627302971 27808363425965193775610284776915267972452009383261028377782241370853660350741703440860425330673835
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime242370455560238984613361863671244052933783485853326525842384130355729052363294753058635509177055473 : Nat.Prime 242370455560238984613361863671244052933783485853326525842384130355729052363294753058635509177055473 :=
  prime_of_curve_certificate_compact (q := 6550552852979432016577347666790379809021175293333990869913536051127952202402438114956260097541451)
    (by decide +kernel) prime6550552852979432016577347666790379809021175293333990869913536051127952202402438114956260097541451 (by decide +kernel)
    0 219103708996598300395409817255407717161189525217738314288084169754399204290821561495802742810100013
    179682132850704596021361448397600826733784097126577979753477021514046730482858577115418261831465280 114026247948459123872928347598834955755760774510611402669796716219730316218464146414630148103643042
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime96705811768535354860731383604826377120579610855476676222018736461443164977187785120713219152813104417 : Nat.Prime 96705811768535354860731383604826377120579610855476676222018736461443164977187785120713219152813104417 :=
  prime_of_curve_certificate_compact (q := 242370455560238984613361863671244052933783485853326525842384130355729052363294753058635509177055473)
    (by decide +kernel) prime242370455560238984613361863671244052933783485853326525842384130355729052363294753058635509177055473 (by decide +kernel)
    0 25396127836416836984197832531902849154754514511381972927794413144200734420092536969073004220935016135
    39110677221881738703270062895607813478728905065467047657513670529988741152686088979326759507533043054 1412702678781925840644048060387140811211678149448395408917348542542583448406036256386937890623026442
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime745807044536187178677759846996208925848289513598039880579632454495118323502317135207066064107408368361717 : Nat.Prime 745807044536187178677759846996208925848289513598039880579632454495118323502317135207066064107408368361717 :=
  prime_of_curve_certificate_compact (q := 70315009259393011149863915343358384509375435855888582310529047716586885832772499625941221539546051)
    (by decide +kernel) prime70315009259393011149863915343358384509375435855888582310529047716586885832772499625941221539546051 (by decide +kernel)
    745807044536187178677759846996208925848289513598039880579632454495118323502317135207066064105055508521205 745807044536187178677759846996208925848289513598039880579632454495118323502317135207064673623711261942005
    325707613440870260160931951572750824060071457207710350264103009859107344254248090391838114335666453958246 232736844544184827908054180563891946461208257961220393330196192193153534567715667741379877433268825232456
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime69360055141865407617031665770647430103890924764617708367514561180590404062420777880486221813137933732858189 : Nat.Prime 69360055141865407617031665770647430103890924764617708367514561180590404062420777880486221813137933732858189 :=
  prime_of_curve_certificate_compact (q := 745807044536187178677759846996208925848289513598039880579632454495118323502317135207066064107408368361717)
    (by decide +kernel) prime745807044536187178677759846996208925848289513598039880579632454495118323502317135207066064107408368361717 (by decide +kernel)
    0 14310776103799507802484745508186854181346976634970806779561491341188187131731215026905062017578666807339468
    33486270121835439248997291148068598705638185164738986738814138187916568481659287679834128424825327013297186 23861869938063708427149522577906721219198298710107424148424933713356968801834314378481097948811420365254451
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime18328182514245310724929795980098423799470647628529736824439577767237842618841512699431531939177904358327792267 : Nat.Prime 18328182514245310724929795980098423799470647628529736824439577767237842618841512699431531939177904358327792267 :=
  prime_of_curve_certificate_with_inverses (q := 96705811768535354860731383604826377120579610855476676222018736461443164977187785120713219152813104417)
    (by decide +kernel) prime96705811768535354860731383604826377120579610855476676222018736461443164977187785120713219152813104417 (by decide +kernel)
    18328182514245310724929795980098423799470647628529736824439577767237842618841512699431531939177902005467951755 1390483697106419712
    17883610937218095608286430929685325657243561828784675586185956090560147630144238876908108078241485949971287007 1889955765022654456299635867829876346907713467807996775460239059225985027406487980127054825275185880259798262
    [
      (3413008059009854648695247326282377527451132375400210118186814933906569532077564024863876536542491013050438428, 0),
      (10931861040139036843228279718200993700327504596938158912436476059901124903119458218395894526563985744387154230, 0),
      (12698822485393582433959776240949467799670542010732052278620414261093784293043427702182762321007210724271439717, 0),
      (9837020973384772802781919932715691078853952140679394577825515545662283987506523913351326032649209171014006333, 0),
      (9641393576349804966712851674931113553735237199648466178549220224530030879699330244980204337113350716503771218, 0),
      (17949364911718412960373647549878931901236683184946783085109951520961669685655194075605174033069193590893989541, 2779715362716664174122942672218822560503815437436003032517033634857576744873586006848375663697163796247885789),
      (10707685940258237867423255947555573192680114190476627613271912145392106254703474323192022341060755044861438667, 0),
      (16147135264533839618176489126686796912322652975575059479590956434942806069588018594003193929005601130436703142, 0),
      (9616033018766982408871884466385332032783003099063275777166108572088688888856425310105442431193052850040962774, 12320730016253471368681709818103754656810035425398505097533449845231304764961358031450115397244699618635009199),
      (93932874168284549283962056970752254733029337039258289365523998416061108561445796659877469594516567503335025, 0),
      (15646344653792601881198131318736275541142109368482501915239662876051772664948369500168987941748004852899965813, 7069342223738366651247760002016871011840805555090571802202809855920920108065433911714372671855105642552861279),
      (16061966606582261719747147262843095062611050243673781289960689241301074612781928403485506549886849143318506687, 12263233672846784279434585450893818969072470130656189880803020476298281334551132992614439074767941034302370796),
      (1784988755949003778524832824436943895380800090369881871967057056687565716362584580618705093077330032084855350, 13061958064657991227231829750567961045758295258525688485553822570425667983386164448886501803767010813178617822),
      (17678494893854450136005672034500726252259342380661924613682153650361622760517427847830930427958987363582264986, 0),
      (1541542160177874847913165595303261540073312467088830515310961587356850450760321071719578236982552951723357287, 0),
      (7005205517636902689156950164235462146819675231786713275525550741549867894013277157964970759378959337591477426, 0),
      (11316764780804964556996101882452641083441856164517005785602385280229153158677374712456811901232438214781104144, 0),
      (12059064857291297175253341396581908400676423958662755983445499955398669074169153938006679994601990141270099914, 14613202501429756611576991677670901094784631598365201662304774921293585267606257443441469831538870768838432939),
      (640388947586193759683139523675639121189067742604570368029339189788982854769316734387914826995312051925501810, 17702267241714099336843395919465533579666382881617930256767072623006188285539842337511322900327235573182581769),
      (12378043486603714125837002799262769968959137123892412307160296741239931551019132968838102229511568129071796420, 2751533545898780188365694396162879358530799770514250038706440500352292951466514898593675477402797169021115678),
      (5022310488186032069131938227699418008871628927575092967504487451210573854822244798675708264465384234384464615, 0),
      (8087210266222700925329804112216700700497509378553009798245424884756078038569980801883877939003298892382634788, 4451039443397282044246128830723242215680738412852931829213624935226138922139945445203156725382171726079930887),
      (15395947156960305159128148624997837540479826190295843619178534485330851048753932002565775786780794758722640061, 5140883870574987370456626905717547238799872417874983545955698195748380566948413794486455312912638351103798410),
      (15027899210666236899490313985535245469922765939423546017115996843575929999153008801839362417045788005134006786, 9691603029146944856263902591034214845604482487673643673113108739913893938441357670511596289163655929715129411),
      (7875033069575327613193570560202245571922005383728483994758480696921470089749588477201621534638876857738348999, 0),
      (1960179892796633748944214511598010224008280290310406455029835499424326583317369664402403702171602407138100153, 0),
      (11913669197613298703012469305003500418699894601028420657869341289245542473019081910351396215419701521154937169, 11136317902685546152872094333531818367808984424922464912815255396895217308687547020150140727416831334159659465),
      (9797400870112401759226402175538712051411313205623448855646979522148563512344702752411450429369291263831147455, 17928469195820873371375051538403099773148037138279836912777083466038223593352185279061064485283704000092949809),
      (6664730409774070005458144556061077414352787463963134662102096809078083123717606110800042720282530000253575523, 0),
      (17875343582314079153256301426245565904509364063401163718925031278872014921282553505284316082687536035440104685, 0),
      (13578466236689441958080984511208632543229042250747598174946268388836440253223076401648012208143295699354808330, 0),
      (5890773725067716359811282122977009049836837789045357259783406998605326388880615941170709546066288287997196223, 13550920641106528161825675950452025766129753330278608930865620153231560084617427046959074139225257583911433151),
      (17760787649363855952399953991564636849734824876091944522820882977451902903971114562018009697444645539940687732, 4349776760213845405799477762805100732755917836638575926943601487972686752342725880918147827460695953608962003),
      (8682481518793952754348836369830356142998970230565799607016836800966309276736648462099717428466713385547142397, 0),
      (13410189495855354074386123098079685689640386734903195202566621420982736304051173183322879195197656873266813112, 16002847755581729717432565891770047851508621586222827304892649591657779275483212573522382704350965431758902017),
      (7387600446196720385071752695662766465724786071705587590549783571917463474795923287548591065013930467659264712, 0),
      (2641712376628971513752393168338429285966686040581379301265275378417371765532768608925962509333295169066896851, 15601666223187950705706120050065677448594037315266864980747447029478452895742332472334748891444787010001966129),
      (12488726808879791756685453795248091807238918021641883815046281855177680645202425937362895730737847828683870280, 13981747698715379776056401982234920312645285570844696978093589470202116561894521212947200445425089922989216832),
      (5677805501626606986468351789849590741817553765613042107391174267188153396577596783923976566880419057117405848, 0),
      (7729957023807644317371604157256609526882730008208874234078763583534642378157954938890218562315104924943969713, 0),
      (6792102298250503292423591545081305216852857489834016226067778159569838495982544687197645489691248955951950535, 551716266046883041424654068435395646503669939830254849366856509588447014932674098653400685288794604096519721),
      (4028596014174367705328119801563556960401478098402483670554233475046469616448326627772779951269968171561854577, 11705334184500131351497838298786954312958260572044864055570672765110654915751015979889889913010287562143428156),
      (1762812226837449999243228265048177951772832265116518259329845594260301699017126968434217921485076971926740077, 0),
      (1018190935197754040192036721484977799988670715344107174038322586714537704760039717988470674049733100341137593, 0),
      (17680726041224557285689614904523341951857535513052188720661409703866015407181633218039356645977400398606642127, 17278319261339877392045496716739367029448458695845134900220424957739316993079806893785855169698590142057694809),
      (16395541442564499199778481722441469585817124395390162989573399153067205482196189835747880642697435641396614905, 0),
      (8127704734322538430631173462320027929756474883139202360434784916146614397089674707835747521792703010044614808, 7384421068585246406795531656315561830945251227216876108544308271061427715218274849835732073345889272314722511),
      (3560002261375926693758091346376410180391298992645849683192465316483525769840095989650293622779920394401186883, 0),
      (3950407032644317667446739045699455952104806750254361930115848986370796601851886769108055662795669938832191549, 0),
      (16387716557181353368121190588867771396809207464795090562108345070979799074221237359176089694158451023434846153, 1147995817329903577221021466911736257500812781537397774930613432577391851405515874799019863135082981247489863),
      (8139870656258899963808028365503467549415483723682169904907866464750916838209379138779562607284211119730676370, 15782845469944002371657124465190039158185991252184275171603362394110119338168781833771442818747274030420426018),
      (12763198250948521103427051070766330488022786278750144629932380731461634550405048376462504116275371843597323817, 0),
      (8120766446130160046920327059456502757047645745833080146824756342632720309658371846015602399778115264434185002, 1478543221126289856330428271525160528548993191247790516668265886801649615552196154391660511430046624525569151),
      (6565272224913280062583614654852842476941176748347198423644274547034804792479833300265220846102455995693395999, 0),
      (10085447150614814423561249328482272383381610136557861251586420232110336000054004985204080348434225088569532687, 0),
      (4729667604164569576510205253692924100041880691141504182956774651745963734105874747547007208546640398755874680, 13178593535643154004258805714201476392400646822406603406714351487202286366391905757199701947167100217919161186),
      (6859245926278636404765525236386582588443985779834834938969462385539407271730883334969291034113751439608534792, 9220361386333003233729564192649565748724624161495732053880462110569278718351989621288571868592209651293924269),
      (1201636888870417876676518004558857204882383225744845179080475238613674680660442454870418414671030034412659058, 0),
      (7523533195443800726170646223594155447702964668805806514755884021081652278624087148301167787014638706155269622, 0),
      (2085514131855369565697929009261059598361603708958334924738290881716469186420941907997608187164242646702247932, 7354418654177891013819581075200693329072973350895784016041111927030846327915769424421666680410366811058329248),
      (16348516941627415806912146533257912075212541863914616874987215297061736310263139856537926758795211988433271930, 36203244935734181416590015817633439625393438903553628220724684907862210950236898697117787438175964342936752),
      (5088652959073478228644205941292915407805060292014824560975841396123534385720751178459981441072921709659896638, 0),
      (4251236921237527307358604439617495999630150873169096821696731733496388176526020099786398576074686751604144568, 0),
      (15112165621924103201928135478978106210652692785896717820837381226223845428225272525946998181779244929083150090, 0),
      (15927847412958858477685169974213346469737166771575994530660813201278588974839545588084000404057831805881912891, 11870077410612509319201086619694321732777976277045935295606018166417456995050298142923143436222420452955237034),
      (7007423392937253434956156024730507143259241243511875280874212630491974073807168015593189523486008174602065878, 2581095102191334674535650040265155430555668904398211392332476700381582800134445055896912511609007763150334271),
      (4666043145440758407294211014296076628824207011712129874620833461296168567018148435855728914156468451013175568, 4171953358803783347859857403842106718792919602461418377289678506031437627531562187588353100901881818790637844),
      (477558922883767335575400209944456751554938530748644347869439627853943028980261762413802978233167836321181074, 0),
      (14903471504743003936178428287585243690111970660096993669392982761501566990664392679642040082046181743216354788, 11240132492282515184498056601336781512948335030658576616282713982285758272692450917373521109252813991302207519),
      (10541334912229429830395010423587250192491340807019015660071766631789968040547427870369007547118676556479938565, 15447259993521843016648493383178297313180310300169886706253903381054730925977310020786927934820405071026086679),
      (9120035783063018187018474439717724307865640797721670717339526049031286860793241892758390363819825188716394963, 4289773068549628042532519618850058042220428566114361499457301427287415520888560696277198472535939731680310398),
      (17423931075308790343633638048477586752504427307260851605866163387146956315217569050544075101995311709321442184, 0),
      (9833734854525029298584181402378807703848670308541153679176612524798734324513991649360399674335454281828944128, 526390965542976071372245582103213414164462840102848959412726309647517895701737405748678827738291478594109206),
      (16251136375446783670571179667834744879635266680960237125078571602919467018964055356485362281304285269292993576, 957617881799836777252893787332446883559143910674430886991309541869178213874768930873367054641342108880260644),
      (2390973847627262756641257297916278057223413053758120835674100592952731126515668756088379969216625286628339964, 6760009802536078632044082969276227209218840505146583071345226255560810483070665109394314558528706875930661101),
      (15174497140231844044889550093696334558594174848214786658906653172471280883076557515461711032901109695396599298, 3515536709965656375569482265497111298699504960445257122978192368677344843173361746515336358394847886458317433),
      (2695570959928862221006686907696497118938264431804996437302064713852917813962428949169390110718816029160496381, 12354639403104502407440909076448575286078880735506373440005240222939656982192970410324833839474704610455139332),
      (17916464754557140680880354394466184560234936032572322377375663865168876824145458089696908540738691391006748813, 0),
      (1272465900688931584720277143322854353736202435365524823862703085594735904513242013195020187428259839609020093, 10202595872041566832989628533979812297050209949345833499784642277690768837908700133261401815966488100901574571),
      (8728694669746057249838757288812052451719342582861567223005677151045666926163873953887982393501051557293949773, 15481155564441408627138004782888475101410347880435112441158189850092586886053258088474204869643859510687929434),
      (9258700239725716921979897247945657715190490983959410168302189102163775317156456223134271786620179191489130807, 13178572549683372370650598261489267799672410115408075444078695790560858359339215714067352743587782325898386946),
      (10951063579184160561800822130797080456633948861718828651979652115731630600023784164210205166972179188253320994, 0),
      (17977294819937787126577383185679476863663742964105470294081746308474750366563591085244525248729171636246449062, 0),
      (9164829380605969333103729721077643626468856128836435542756123499157459776451124873352790493280300525271383651, 10462979749017747300900727712567619748037966971125202656241939352265963931008801213872423987894610670272066622),
      (1442390287328249486613578049571576835461657855271220655625466583226964529598675564299096786775852870976309693, 10004782492215229476494587744009533563729718151339900855910772104851020387526972294121355252726474424577545650),
      (2412569732765092625663265476343157981348300873081701164464061784280394777376905180008467870520597004182657138, 0),
      (5822158396332500896127751569699405384455766571955913972237163847822094172257002961304176235487474628337409342, 8121125591399866691543903355582681335361395912895637284398134091472917710556493716406930818065803834945120829),
      (15062071923367579975664697540116045081363247477122078735129022343011026718043529253945136724880498628381339551, 0),
      (11402777887983860012916561005552860357450718545384260869610115204199963844942261944874486678026851627928148869, 16165203203041554363383837839142400499750572305243473270000700307968915763222358588408210031393686783369326550),
      (11907750860031241105256004860318821110040674404346026781266296347529857808999157385316736309091191794600767584, 0),
      (16054945732680983587482089836178870982802353405097689711078374065686120588082176080878358856040496019656895720, 0),
      (1673061507567075075787429403875967486327085557798002960200975473301983653851039532484064513288899148668192125, 0),
      (2459710316789686029448044648245073581783025358984833584427460872536556533902139064090147865635925731642773697, 15057779422745293047888465950296036061180804291956382461269573591907314234068141993258126356211187174825949995),
      (5435640561154571372830346977408732364223064309136900353862014313969129986547144100846927538090627086457702338, 10066751907571864251788087910832122543548903109519084499039820637732137161822452421607274292724387844857685099),
      (10861565528173184135902286246698261243443860277507990629541955019914402291480324145596633888005521108439057376, 809718708802505664030656189215658792398285656638086938496322942815640440419949949104586446998419804474536872),
      (15915472650927524203124712016965406278994243736255110620067265011715360755234319565862945878568473908458332691, 11925380822237569972038641390369638708289949033737895035125652046487135176810293686542577994790360650262653562),
      (8748371595560312424797083529582847796226693925246116846466221178931371182721726744180701968073679037090069174, 0),
      (2045032909538702189149575143989581521542238944714937721241591642001783784355187095702454495271045070876200848, 0),
      (14284430425985363652628397921640748323068463153819836120406239776821764716469451089328918997487487985820442485, 6768601340459267227846172222541635434262940523754848083777740156426923974705486959081409884582282145816376777),
      (16051725134621735268514485762299882341057852243758392633689811479044334345280126673482455003918539299000864866, 0),
      (5306849159014931213467837365831920829656021401684662941479550185444771216089198324973259427450298828117490421, 0),
      (4028369459611256544558679834823431337429319232887632302677648616085287053138847154926762192684251996329667069, 8920354584811227855058638556008544283910184315750915989750496754444257517449625695816120963956855524764875710),
      (6868781414525351288877534473119800607780509022090471230768111598285011525597006528315427635176276278698896854, 959493871227192459876490996110072283901536184822396937370745085102016728333772002145108923257077933542060685),
      (12748396501560331935963310741008108870825820462113567368681254093224020431854949439505228050768828411090504782, 13256976965866432096644348142778097889337089543132721570314487366882954538647813686998831179215710337436046300),
      (10093777139527436733178682570096810258429921224434227983367477220762905270509470387613721184077953148914634691, 16618726662715114457995793420368890447340292018503926700506073425835743128407556135442745398210844310661439635),
      (11522025816097789500801663837015757337295988253330316435257600052474621265899387211577724289804456158918310315, 0),
      (15459241699563511161194101102385330148558880997014297298109903411399857217008049132398206298625700920415191121, 0),
      (15502531699293440466587375033467174163422298263665318165315071242611850805576397550503576202535759722255588231, 11315667386759466045776248659337584604630159454459259439758477173337998885128739324000092841825749587343375236),
      (13633324186952529563814676973542016106960183354105201566742334808779854470578025831384818635611797481725734330, 14363145559852805686461466448253987000782835964313413987958519959519610392694005362158286907002304999699904808),
      (9203929065244274961282559011276708254378347440213894178727250226882797447553578246337080118870225625996242964, 6496413755615845284961638899675216454096334318720669899277635234989470036198284287619419774751851363764200918),
      (2275651637731419793205181153234878689929383945677768349992344742648685675821713845198132593180882435685153819, 0),
      (10764001115024887111928012403729189039326101268648685214077052792733404676861398824699573633751989758294912112, 14399415323896712897561935881338772680901009306798177931019220807166970812612864577566947239759587654068665249),
      (15408479315245402572749995322947954582483365342752431051324011105896645934703945479446053015906229933567237423, 0),
      (9049820918920607779559743479344067958390919000863123185820179750549571840501985233014555201293789881193117555, 14359347531926496432249483824893778060668849963520408349200778030730801953077624243514186555979676746284205250),
      (16912363201951319281470344064473493204423835859972635142916732416057739343394988469361145992114227699884164878, 7414118648087699344600411633848493141533498355847923731007617222716228974424763977262600539766561226793780347),
      (4086049375861654022562866376438955827108506310643938783175532144832789464627235971986396198623294981496788422, 0),
      (10176316596210771267237917975365194080200859152009448427460855177889498344010204092147944510865398936713535330, 0),
      (12386637805702102008953371503591008047481422664157828773238163185139248810147985289157273783615104775013916017, 0),
      (8118479341791482598926596878415172921907700808021632601511629769133520873828157273129525579537688538552948261, 18226075469038999114464503792101594961825236657657665213217009069506465113121133936985187409088002274718778960),
      (6932990545578669503827842431541522602573908853916187078602478647362801823027261052190152040199209127369411723, 0),
      (12770510767187656689166787187096947556524478191641136480717096510073820349147071633979624856733564497103690100, 0),
      (3569225259858492532786643618420317837806591411336084212139829120511190178347352884741181329192919061933428980, 0),
      (11479685483643122685418285837934991257159884605968417259026344943458472491162262182251080109675830339407958943, 0),
      (10576191142395590024173807015975684921399716980187092691612114744131143000003417756372738944119061558417422835, 0),
      (2572282121534702079644535225767960515096371557082358286505755730073985410654809499387357703315247225426554805, 0),
      (12952867969360942938661785122566155535897287484271559699404092764538737175961370466319950518061573158676141934, 0),
      (16308950814835744954705701667057289213740814326775837770662888601609950274397348563627330577282919328075095592, 0),
      (1808397102813925272084985000120631852113886287689405353801123119537584319796034789417313171215335317258049701, 3343242369879720079279821469047557074425267942987402206829777837964042030779180496512853778245599549146082552),
      (6049146744163527089267716728961297974313037950229228391995563018273919202257133824514456211870744061268434196, 4343390679243937114242659237366504994989998628480637972200886297028436374564927174906853464220965904379217370),
      (13539354038413118509882604140711328014647554603213886795775221101715580125891966944651383648668803818711490773, 0),
      (16699235426272345092752360167459940432626805509766848841374424806529686223845149440115929151528966410343437388, 0),
      (12611289731078677991729975932502855499324375688614972394922153862439971626456769561969645069357724009489418063, 14788367509490592831003410260338311054211988387240054056633067334983742847363696466009928301645621193125192436),
      (1413421760017706496447412504948430386977015537146156755952643402542256430606307800146097790158893226168417179, 1913271510125420372526721110820314348004923663071642757660763010425727949129933163720553067686273983991290681),
      (3817748348568369673651699912561172134311611875162480831036454819564926163609636003954426035870011843839055187, 0),
      (8898621138597568996100744564551655585868010409645262983930168217601945642992463513255741944158437789468490455, 5304568920621984008996101602173426095827244257707483144092317031557051323115607463176436520387260839478828436),
      (616642938135070426037565658458496776371827058374134891728874985077409730910741462655607962161074309131837347, 16925732080665544820538447303156024583637115797555711233273616469855551739256121255699010156649082621263027628),
      (8493567338917187726980680004469822179038179645257680253852668305492307044827825303240842500769510186340791747, 13671547835444050845160437033832998264746870689999444428686487467781655445903167863227359833101273738999727792),
      (12825195483076420597675182034017963064831333659709701424012489653463537151118978853075970601739305349223568833, 5980288891471194725966770675309542786918895000272563448947031219816368967433421068914263140596801835572290323),
      (6146682042614291170206124303470533620420095338876721843609576234596465065309951315143316979205599294500986366, 6442451029797420661705857990630295318114169192361065741963891915305167351606869374680804443285344879103225508),
      (6848601392613209913830163744713634172717513434981954619582270837164945726512306290849853099492670433810811042, 0),
      (1099167896253996698261887660944906711354084998608340334429975541994166749382168706692734926140938067797510058, 0),
      (6761117710290189780242715714988867671996954197283754426208631600297281594551562826284895301330864815482080241, 16781542528273045431621964303829774823183336849148760120583101253379724664603443459783662278113557646889641111),
      (17249608313693964034145763212431881794181336881776505761260458604965553847394167925639361378844991158335578729, 14417681158258435843834874446919293085142748951827033075568026813938090199658775143556810279891303300994998117),
      (13003699311869339204653515484928831176151314917682518575222941031364918256784322884666993666905741323120084612, 157945817602790964086597815081808448185131863480397337977249186964081521566154186663745255317363374766819151),
      (11607204998405186875685875572726912733929258661149261870938841609813626012732917459613623082939741274443005394, 3211302489852924691759633618965191126871901443547447541980893963901615040033391160242156088831489435746718596),
      (13685510223834568464647914333290457368970951432737062948789460488774894130048689108665161477780767315390974210, 4906800935556820276938123934937455481932070780534340469770238657563080670869740863216427358208387822302962477),
      (3292535877807753770558546460151398626962759924939049178844076590548995025632429524977014976854777056465362835, 0),
      (17007277190836150554449948104198393148643813925228441775880954728240618149869290374794985854933189332535234378, 0),
      (3806523113545615181263599366843741137684338930880815834290963275683028067614470042323904206122011762146519757, 145465055590651435409943169528814317002506970691972799665904760591357641849728015106759738419227209548353542),
      (3800094422608396550185305701568626505042881267448567296673494000359136866718431955400243162277796950573730110, 17220083623491900180474499326140053167425088941517372016641543680294912030480782137243004696441570308765169761),
      (1414695156175302015211918411855928312382636425719093182060729068487274140596808114221272122172118089033310261, 5831653907906583045121345555819739768840365462157797492978117509042772599891284561197327428585058691851280082),
      (2386330363171219049280231956627483237355840421468655397750434901159365968262935046714052116643548784628077157, 0),
      (4930658495502621714714466288469734884551858880659241637891967520653059295148623736704935677468243595259500226, 3038192116906981534511239249740504605000655879504615972665383873920634338598092925215862854761368222242576162),
      (9927474356206173892865823638329489676931497163634935829242841812002949242096675551856015926029574901533056349, 0),
      (11476736832789342896483640662702662590193753668067828507145453212265923846574363643643642308291931394811528415, 16779479193107689226885679840122477216193525947237880912625403707970088984944940009261877299426306701341744133),
      (8034528277142862677720348074377791117620949064333250670776376060859164340604703907256219799131121347349784968, 11541384074487897635431584934048734522521168878486316184243009725155526277967942925580186076541591680563357236),
      (17922748436044980607080365409461520787434262307864040998202542876689944661907128224947074994472876429309218585, 16681538350012554244122308173131988146287305137665519480842156374609875368470540138663643716979311972241436088),
      (14078651655554226779067023065587862201596491804361075183959226547855127303871827210490129273358674804405616923, 0),
      (8346341886744245809138082238450798149432589246456374165975702519291060991379119654068955868386301578606053105, 0),
      (16133747389414782357415530642876702936549372995248439648271077030104488881737811559678990950290188806298973552, 5272767329534329335541606503180737791778535834521536128590645799687392281214943651057080500448436012562093846),
      (14030626879495544744259350460371197819551444797894996858961866703512876739615763539523226796846848731294204913, 16759224751852400953141414081383814612465615820812029920270517387906041318245798149036244233701932822130624437),
      (16268842595268347877149718826902402600830542415778713226587962332960016981818906538016241279423249339918159700, 12271212832642704200172251379458471324883798491963478951248607353913615611681702045683697410000198896770182114),
      (2358124367479010976376154999594056701407378815654692182706481720628076279194201089903725297398829645874177109, 12752181499210683281569887836169999336262166682990818760639394922082102358416140897272184430745061016364092387),
      (439087803500736043168974015883852373580588677542704011617670935744507829912849302370274561096978047859868879, 0),
      (441438754353572941330525906649768101835072534728615524544512822439266981844969137449477819700842348426275264, 3057466805377175022560406990947853574750073711901854678763985009146797722878721622266421782410615310181007787),
      (6388438177898222735803639071663420105739882369110605399142127988854542406635868108880534936987445377946100068, 0),
      (15817095349261226568898983204072870834942041889862220163300349686338036530598434764700806716214056642178480025, 0),
      (6487837645010284661084766634974933875240688110203323023007125272054894790299500421944919572404265086524674898, 16963246034926159703378344955843131158772969912338315323417999980699017980696447646852471153356860326437870345),
      (17835117729007890036791350990985257901760797987303212416166817537880895997504857962210380459518503034296428796, 0),
      (16483992491290699377983767529392608271987559216501197655220378952088711030498297128499191330402560080567146057, 7610749335481150994063443779936103749432186095450120311707233115209275997842087751940038338700523373775980755),
      (8819073491083172951824088649419335903100917506344669135665420833139004044350995677098427742574952916889672120, 0),
      (10452880939157025922189981936030755899119427789365323202368110963604036026291484282450966551599380601263102624, 14576006312410387616190032039848889467825675679038721631320569615273724998740894202381099127792623277565807946),
      (3174559043947387181254629638627690566965264265718224088617468920408220960393166826710877359523975203119938438, 0),
      (3062632215678499783521520926724193483263070019054089239905731148218818653699869783151337322407644688189779752, 10306770988610775817529813422092711374003493939288977965334082256301010930685433199586902307651563319872562521),
      (712842131635519368760678339461484074170462290660219163258107844654523695296571299211021113970845721528532559, 11336538456696070323013458491669507951210557422212613765268078209972955441416182982181544918754308525288545984),
      (762971516490596365314961028117650382174295733645130683370799639107120694482317506940595260774461424400638724, 0),
      (1071672333051450644864353953397865775796611510887278083376041268768438919397603792583439114059050515075166350, 15481139300871398782261260597982040310498375040458766049249591358791926323616197849393263147162402894589810102),
      (9618663270526983842545757589104157029763540026026636579123124004493872875203179310163601881269753807857275445, 15125245300114062864819326123406607231125123734072580965597742411348903124491148177883312803630318713961324901),
      (4573310063420807713518428083139073956564131373776480424600322470680445269159598219494673525050115559655542118, 0),
      (16979402622322969840971185204521005779124727611471096464618459991868001572946648707024146909952762839199761704, 4833258846780085834482838698005686701714156280457356611486462257038681867196667522892432469201353476887793977),
      (10917981323561053695041708489090891923741469512079310492123317367404215718419501126450827587092735627624002499, 6517154529983690675576527845186132062938644112078640446778605880824348734592664755771078412541767112631201422),
      (15635738772374853874466216151503254958523086345636008777485138825377522159544676590828115738736867985263376737, 0),
      (9971208981224057634320988768776727426289759516439388200190969432456881806177854803198236851529605439103992547, 0),
      (4290278365149466736570649193692675888997670916397867462153201676357409209508473493751463100625245251952271436, 7179952128650061913474937673727153773844999568777808360121203739202860811518308171404286437291100234447260399),
      (14729849734740955554930869708573824781822300038434500806576550293074129444509651126547004340758370275804781606, 0),
      (4916216983404067798771702915579637783642263026970798067705141462948050779543642591906083277992970754985409063, 0),
      (5748853555885052798709182191202498886201190972782925351398285792991161675280068439513567762599681438819109951, 11068325077246081829742610905023129401805397119128474015672358164975206033884719561902093677241560537971908505),
      (902456024595864203787342431365100754686363420203158935762908212905924306893465005030360098202690903100338904, 0),
      (13260025274677100776326067640154970639604340817060583329216421272372046058838247845579772049205525253415915161, 0),
      (10395285172004502179535467855296232774541979020764883904441298632987736447647467129112988579000240046419341740, 2648847765757610807405995528329274781509844000323018128622190852838812880015195041363476593789154343461629303),
      (7490893622835414781861881142191306358034140583549924134322725516404252836820052326601623344211254780534695278, 11842155565220396199733945621001480210267117076842695498030769655607847996974734879182896978351250869224482219),
      (1497906214959160019886353497125301046012891100413206408565436116844147982260906610671176481347200988589718230, 7927487837706965089672103834735681791708333652750841228901676479447639944676848482232620761459730815867545601),
      (8929503905419657175481192965374738427172762420733114254844812711887451057423422436104866776422656861820519435, 14307051767229058139047855818042810959068795331085819972520076837913274019330892169305246490067443020899496767),
      (3006940516284655239214023629131008457971472412545616458023652044271456869960674020684240377529129061281518468, 0),
      (8753425124002064073707565751323883563449584454364391172089222853988510116510007499171068485615789534871030261, 7992761159846327253820480088467775294022669028248332695919732477625876748977259859540475108984534904285767851),
      (14989197537140881460829356685060487271950271843965476614174778643714289393991284928086999445744257839268402418, 2078164253984573213253171277206656378654995201989030107324614728566574055648807764967856278935591774825437563),
      (364730677104710546838080695159666988288822461809965038062369019779612049731413627870856397870272884642798128, 1027050120729017775591957952452665094773455035231411784412242926365787428835471134362203154970996706038480908),
      (18155162985790956111829536675647470396425260258500961344812028684114459642889479188521615624828237318342585047, 5590178983218720021096062094920630170767889209711602152206598071567238306849887685060078714460695847551168330),
      (10405422707464470420917076465268045200484917696218289662544459247315555076207350944042110166411297653082578462, 5976693267391422669012519226014890382059514537657029771331288351672307938562780009978765222720602891869734700),
      (11258711187948139571293780847058675433068976059564762134876697305736618797212236265398489217560346413477870847, 0),
      (7105066844032394573188418044348039383544861740758440614046362852791311757441576768795534878374524257491138300, 0),
      (3682792399597972117825671507203168536030541593221388512005392401029135166047166043062198163830949060514033581, 0),
      (14808197894185433035881561692049629954465720004337884956611211493850868253524624392997280681689564836300996242, 16149805713270768530189724093602522013794678891002172019755636730119143407695264808683360357379954522464726925),
      (16498882960192334520480972720007638147946724169772977471659963211368835551026673640919857529037919507560276802, 0),
      (16490853239550979704597992354625887420676063064821032909392571262711530194781926672344227544319394522210541366, 9442499408764566698595273004141738168965233894358122766847227032817209229056616399883500025010286400663332145),
      (7178229507881810817281410527084110332078532243597113265685123286151655099708664221624866083242898559033834847, 0),
      (3472861701602945559703431245391998897906776168960606227462718590671629328827246495181670097869290189522162593, 14282362033467419266940513029831717256459162420043317012163952790523786693064916892981691022091433772280807032),
      (17594090541326871846839453278092647690435719349096737690825849725813237464293142991074046169281027472537830796, 6015286583046277432791915838436955424971941463007801754670351388232835399028312407853868205662280751422825710),
      (2266884313466236416799772411035571000262527415894522379240372933640284787451216959212650430520617639276174080, 0),
      (11587778470072381768208091834428327021362745407432365560080886211664291863667771889782283971650230896231938691, 0),
      (7705240652942570100942373853541278653581463379076969420493507538271682131276432288446031317795212459747401589, 0),
      (6039070171387590647038717805576816806233540421786740067446922823561686834944883589258253100439429293212482980, 11409990668698960936900404731247576546011725390217800016902716086360169383435719372065900065733087719791471058),
      (15016210530217308587132477171536081595239990929525255330163924077309924537488657435745616001417715217998201968, 18108156502074848301601202475610877841920862992790579123223406697414452181449659263074048158396286932267080640),
      (15862679334737043781734698141768382342538901452326976859350680839883930642423505765225424373234794378476034660, 0),
      (9340877295535933049160123269353061728185203133415484011160643997051389802341398778683970748893132647771299336, 0),
      (17559289517829684849586783119365615263367444319092218721390282476504309916314106749838562654787424215348523064, 13288170544444615633161400503660609131961309401027995002822418479248565374128167982920382231921828393681754171),
      (13843425904819383814238702459350553121678341256123363687197548090932480540853985185973504674397514866625283841, 0),
      (14024866574443999084803605395573362812689997451220971005052665512867778008003833294692979019150461527167742101, 4739773662139470050279234495291631977898639119711247349115447653478967446268113637168959957655109067945696898),
      (4414443267217145926804494578177522230566600035053576806130777338155398920823760219593743060353207338393864562, 12002753541255883222623683422312027222777496249258329230965481564621568230198243670766561279671769099130465195),
      (456782205889873067931792014448339385380420536551698497120902053098267096730271643061502014036813839779527778, 7060383155913566023717462699607891014599424868224922304801604955426893205606407016253262896929720962735598431),
      (13590182627255525115606345596705653472695850751496169399926627800510639018222164266094617892720731633148181189, 0),
      (17975942055416062769822540234904488505122505608040042434680790498632672015136454019717003424912527587598128644, 0),
      (8481764233634969003100559461563250793243555750817400070513844569561494184320602161382383498217041549545698435, 6642485917167583764480960231241148295377645640241393288927834720951106985328287398822989082686190090225922215),
      (12529844288981825782085086609066399281748126160029761838213903866017872490220063813174141850381775658722279426, 0),
      (18267100030187047377143686234892077826781315236229830252618775388028994133129449702516587005133225285143313299, 0),
      (822407392823659179295238498186767359261158215695091505084324297801827624744845554366406843689140359547055996, 0),
      (6164661337426257195932474903759022491065646123323153503948410126129335370773891416912624482212915821117156650, 13283078981152226716287848465016449411408624466258480412531669256827723574696339586696151342106115257833974220),
      (589678307197011354208936800152241628000921920119441448870685992896984055028861382766367390584241345862462326, 6187479927313708123547987892244027875280120773461261089750847549872917916432535099954689644707028720102961134),
      (14763009189400500008797297315551638255556935402081270627215601148999941817880898428639903399085080485372988230, 0),
      (15079929863449351702710005097402795950068355722900020298238854291485925361916690780820491372555586964929881312, 0),
      (631912458571947955754310768791835439835412161709848895702237999597633238580917970113015067720773434958658065, 9407778033071107946158512625813755679546851110345911914402912478538201848427434021676464835418624674228990945),
      (1907261536136723386598785462292194673880932952157363894757977027729154220678057795388739671062174791140504691, 0),
      (148325164693216616683303577498116105584624495131746713750283879564034446508203272196891680084215655348892420, 0),
      (8715861025482415352199115374120720749106122168380529200731926318600005332651492907736069429214277422970455444, 9969587236827920251325297799563814999200668275204618550049672850971462889802156858479615289601049358610971297),
      (13833574980352871152420525997437111355585945480491137779303351351823710993161072026915807061716736692947423506, 0),
      (8790530554810484502470032761720347261011529419609661403297739441702941247031705825552597977209848151387345077, 12130875616906917045414999052080926966212789836286231373662201742600344270835704537403839421301817842808313785),
      (6186197188392896350194162397321134095779457439368198551366814211523356679351389311479944338217559334350397126, 0),
      (9097489544317051076082156576171804112841611354336454524443269727778404380934683907021738021926714498337673744, 0),
      (325749587799831606301727500955694079524931735234731431388945611030324372823576485436594013641937455580674732, 569577922650460778607184726280734367342917542509233253139910327724697180113449015148603534066787134389934815),
      (5038326634145746638359687892310638325995825450517116949021771347869144481185805241959979132660344075524408664, 0),
      (13105917384782250143843141974476044677817372857658295532454215121684704562974693214249777369101870718967047596, 0),
      (2435469767138169576617825205496773209348478200838170041614166298291395892451382297414149546275539044790397136, 5566195230904063720607244283881718287092432263876593369523763599070014819093258016503685454994936698777052833),
      (15217992024956680295620037206873409486781024585178251791819605040080482159864668782247620705464780957710253853, 9690346675544072859390747513336698110945231053770858275486482409704287514141787769267966657690302347088973556),
      (12184810676055836349866586865618577368338666027605387555561504381363989148647712893017613491615782153827421300, 0),
      (18013961962376643571082784339566677794019680281335773790105734002731487477933399953288450706736943276117081750, 0),
      (15592947059312065337276101591263986958873960192779849662657566721705940823382877895074921360975029487339697441, 0),
      (14605067362117297877453121084505749385584960179321421901220881513178651676935287907327410507443596838970428470, 0),
      (12581301359851919534167388546966038239664857841728791825540843614737848802101119872587869405261719038317994702, 14402416895260730769031190319777254726010478879991811735984269744734411257577337644960959371632356126028631999),
      (5088088101920477483494952489061762303223599420014205936186561925777679438110452520985146764644279685325582762, 0),
      (4218589613973834874589203869255342095218972969542102720715436816446422292818280358883825926317739393802566015, 0),
      (8725158101872158946560653094623053277613093371377686704672379449067411182936563734228989324213063923548215873, 0),
      (1689155733071274243944482502223700458151018679947043303303900090805021550810647845114183927003355430014860639, 14712462107645162920299800637452564976166840938903770564657273342210440189146715807825394751392499873909146545),
      (14474800832438377578364806641937417096003275199351031741239051593981117584992212039161086672379984795998207859, 0),
      (10240992848773644851103684834310161990299917065410327477590078836354316205205166570211160656546593482973000623, 4111919269353461126808493437171833065067963831140939310406231164713727385998016449455175199831191020767487742),
      (13858882148677330393835735675718644845292496178632992645332006272833123038669352337265173203628686698739389869, 0),
      (12683967616648054088337103323185557671502883294090350336315691947148927141044990117681360428721820728968394118, 0),
      (16627091083811068594781420857790748505113927034776095739241010312486594234991937479992513745832032536323680084, 15063979100600079445144031591261709853863396988436782025291790595435451614816191219456985113901341751260698301),
      (10182011611644220619016434525877738999451025076226332268753789473850217734190751603887296611076005940759301169, 0),
      (11321856635460676230757208578086750120259756507967814375974450108318523799470121456630158394563909618158687029, 0),
      (15156108530865306707601223133530245283118758994057207797391242327036575053300053791929188957959346552328789620, 5284359258108314614382895568778386517783070208516081505601252649516654780013466222242270311614389537626031764),
      (1394627326100905150604725926368904094447340193763058261030658094171367777267464730391470878901785237352351531, 0),
      (10803578539125655418482694120991728957091285871386422627895807707235586009762062625915541101244546360868283666, 9382088918976816326103006740333645773678672021895412340696056394961769968165541526467916666848187382703251619),
      (11855615108268446775458470496980074053105816452239187811743449994627780358014815719920617851154101475605303180, 0),
      (175464113586611425245321632548429829818198693203748194432595974039951344380328641597824784861810946113071505, 12914050517357455812983635653590392513283135412162821576778300292906236881475553562881995677738987590164848959),
      (9300315050848706920309346628386081973599090625838573132833980329344451820970770335228382496719947459326492850, 0),
      (11197673549451374502418024278459616091159666742667874223038092933836050347659960194437080106657667137370493846, 0),
      (9651993938774882322432442312883255944149212397825845443793388168215235008604115284972852278696480044871334272, 0),
      (9337007273435865640716012440720223650072488234583254106510626982377103342199345614999567673562632985893504322, 11797412166196168390610058425782158337687212264291176559979986456385399285211101947028390009076735174705434640),
      (16177732345498487293570709129916297157854154014759671907745276484321951918687962958054684911208396550312443963, 7604707200329467013926332516020808903634702158345715850841550777067309255396548890700610428172888631223606147),
      (17332845547257640927963995278937071082378649965861087064936200672786982756770997839356481798833300496935044087, 6146073416062274376933240137261846171415253856309008032457438791641817013683406163461104525055973200785678691),
      (12695066541616492212774172967044485468964322045930025177118522206835756030526585149429587117259909300276949010, 2100877093926084382673414604003819119146485903671307632845669563553896965343359576944251009624671603790670888),
      (3476808844169097491400391108968492988598534850766689739198479865053947439774593085109209415002595296287090916, 1996249460234370094955711273313223709023475143529808384046206556195295019204851149448343456016391642659628916),
      (11297763299914053527644060359985993459818390448473914360653349425211526307284093090183868549182968581116780380, 0),
      (9989922906311680688736601615350805328557395876969515249858457723543267364581411475448993559060970267571376468, 0),
      (13218443774922109149274671539478181882580656868994695397671164628556790408120785238078896830891749801542806784, 0),
      (5269638511797109249489222251226029303322750314969217809404751895595168546488854731320853127369288529551559187, 0),
      (3770295176241533895457641605882703840626468266629282668789672998539016410431240977707619723625634100967249166, 0),
      (10091553595803976278211729495667270426861189940747296099454873774830567240023504901208000198598120969401629484, 12711515458450977066799038965784850998621770291395807478816096290129567742168071315691888370564299800291419326),
      (7360142711937477941299332015850096468549734256860403970571552213821138712626396398767588533109820061516166421, 5596919737207480869084180527322445827156713101400528711226375970761815503331173776682944504979446817712314242),
      (13594925948177212044253295937805594336447106507155645419397715288422688870785855330847996480144442924270354726, 0),
      (7231085680264820136174954792832365416226287248994847905742947370523517540623034334118619982116482375181672891, 13712845750733823859336179577952639599529153922091125553668725194166613532297662840899989269200999839936486721),
      (16594044419501062458908201651938146257644563968392210848331995093828672049533802628645070006098904110187825079, 18036951450036408841136068665001905452050893355251839813309286740456162354137980000237395367737097876267339767),
      (8614649000815664116642509601056522461347081948876180672392422006249845466007990126388250159152715477920847981, 14714463777564296501996432686907531206519305301043377862003139615070737185589478552209683462196459991220423004),
      (842780917962514215889270637352676554456745226633753800125590101821808999830274308341779703354796912326854949, 0),
      (6791246923130060065571753875589020703864586499017938197071222779649941162242159942234502084326778037142262314, 0),
      (945877125780669685658381869076276417113044057534924062100814045777822118688779125836401212213144567128581600, 4088040113154090658534480403054898800367813495425009772890538429772250321134389741114354874353836304597414795),
      (16491415911384684731514124715306701831722403595355150366422426013527599469648613805761915994177490036914080072, 0),
      (196779318907711021036933381850934149432455551284239999530672949093963429803850123886254086866659924587592058, 0),
      (14443968556421443971184016166927059032956655004072868595843114095776945587094697790435791768166001023081351001, 0),
      (3004877879840702717986610816343968037717137084131334067579824083936393936037697527291871197581594300864876826, 0),
      (4519846378171806864500603578351018439369805624940761986599557764640653057423599397344014380895595086448485779, 16484939182409002182777836174447217383018164522909708838704523688062854828882958250319708884169851927120418258),
      (4362243567353145091018833574812923459875560818525468633049193800770424650839841643293903073364367763128651556, 0),
      (15109609911413862211723943644726061611629879814197868099859944601465159987903613650119821000730069348293895857, 0),
      (12651770075065849621557928780783219874727794671293907958432711771649738725536974218875286132457840256777459244, 0),
      (6290695991808585075469569903057890662092130410766009080239440086285682550854722640375227491943165083558448362, 6034424514445742645788941290905355131582437473463218364984359867728271725730450736580821213713854409121741870),
      (6913548860657157452591669050766974381900861332108566978901837364683765489649625888966484248711818684111730283, 17460184834898138407419472538190059734651189650166468341656177102056788319428252507583183146348471369322927125),
      (5488165533506151267386002106225984991284096832198207544108983579488587313024029268744074317887972967077880220, 0),
      (8108205422925645020507205074215339681167913597253487430376397121380423209843831891346313814949856688533494455, 8179164523138765207950672603460325310949045167097796853242989421435812961786550733365487060676602215864715907),
      (7233565170651345900680172324097694000225221507444238163841594480389597561773395238198339739232331375264997233, 15217079967009156463229074089110877021850479650085618021837883882084703090067884272459892955514681172568783716),
      (14538864474005948001705152834132932979647611127142473318532246328627928540088600208631765360423156161531451649, 6915098662795784963035755623602795039925375358486230974983703938636846161093959006902642555554288645722886870),
      (13132509494951883218213186620495273473129477367030239134432665243530262982012735708597448239356240443514636892, 0),
      (18131059591712586080127417803783452392149683661982562845654381466701926451790631576139541835122327819713055111, 0),
      (11784151025788621585745224818566563780377604443780384784215096418894128647328381960758509923610175668262311129, 5951602069637715640636276346151780530049620343150740322047029371887205445292650952939734044318551745199945631),
      (14909066326172165139539336958917567585026489374648317731749436276692461907920738889070443332128060196120099782, 8720419857963461222816556360503161443286861580606651564405920779028277446989190535124278005116633362170228618),
      (239152673630939231897621058899452360532758736348794083010025265200059895685352222228927824223449945740041432, 0),
      (1017977507198865458383964134133998313368485417891178711425799315836661391960160270768175855249690011076855578, 17488560293821898593056368468596282952965432672261568606449147032100165407972634024149993200360634367140462646),
      (4013785342134357117784807322434239642243610633446898809563988210850146996797385720912928169304081335905892435, 11246363655442838192105147178203110092833569662494184070030456590518401427328084105359057629552997024444621762),
      (12833912333420843525638118068579486665882236952660466943185659899795865939119993846297135527569298503481916091, 5212943949931022432107966809456176989989720162748818502872136111251028933108008985506799609086311792023777084),
      (15866845493948716502093992081757030323653751128839702370125043193322979675130989571614497186421869336013783876, 10672859025181630562593924565155842041545249894163871108718744554977584807918937196809090437536215169872399821),
      (17678799191338119187448950554132467211991500460544412293879160878130787298862779814312215306315847917654774240, 5748830654187939077326759453397072392750757183660926795875512557098722991538929561593524783562483705621778016),
      (14143597545477832801354747926156635152453532132267170243137383918465757165107613618557268264568804984865810100, 1767622622801860579756173577314878174348859195164733522315523244304635391744837995483364071494168057252031186),
      (13970310035336541010101020141970827265182394864761011545164222997106159864331277734791218219057016858940641350, 6434381143266841506652390200633118824753796496510434581793780458130533696075740845240727853746928085280898123),
      (1651651761126512943119841582063983224557346623033047745711667042300937665825614464167259831198558443230521876, 11201673302176811857766526355749626896402533589530835352289572042534098342831343872656033137885717851181243049),
      (5415935156751472489750052646338036276360057280403461018841811943260940921752379840062974756206144018564250411, 4772300400228445720683283587729255660245988348526639835101896194746107245029816911119065550641707901641812174),
      (5055331505264995715710739041230497665170058178031420019698446380026684489765208072983365884173451237887533468, 15141769418000281883795192469784629938217124669596564488701073354489441652149434378260668592561804676806891439),
      (13326708702089926861582306417582004772352951841162278424760592802176618302405509172892773768709309689897404278, 0),
      (5219982138006705705318978454359364664076482241838585532740242228357304323018416996732604460369589290886492831, 0),
      (10844791778461376785003873928174440492628975420552634170003792197559634018774176848111134372906506676314071201, 0),
      (9590680046020188625329853964558669926374708487155462572403841376244118277399312357741090333669113779363108274, 0),
      (10810184213396594156801501891762321489300644962500824318815376921656470955221572841125909386956684563502460892, 1357605690084851966211769930849343047873894067562962551297305088324407421958558618168421050807766738204821440),
      (732084301084617253072279663884567984831913247356737978974641588844206996842265320640299040348987447893253428, 0),
      (2611370408646744911239381905353602940549021052834784623984450691430616906282940933384350828913053820573676039, 15067432400783480915149074417952428125278499608054145534421916075037766252540111406661561738962422740364842098),
      (2680397195136306924066990851718447864499379871732921428702562302437266579199989661361299951727095471397391453, 0),
      (15854355130507194270871663336098343982988207294561443343793807415900154308276106451165223436734351253430481101, 9458737051054000046962351315094410864094751408499714474360187480361949136374600701200053116674970831403833008),
      (11977564313305877267078962787256856133496261650740896065090814450532513622268321808125679270986539560238218229, 1680984343377721201403455507842389475203626279131556240677386627047871237483080818713343681563356568656130740),
      (8903078166610704630767963338894634760976603127461789024213387227717654404443557910714086117958174673338751828, 0),
      (8173310423440626355301110539517029003280830279343451562491623773215863713322309988902748080403100089989318662, 16250967327770638477817265242430149641967506996441207900797966260376574365313918240556215695962548009304407770),
      (9705982103666552443742659217678497471147028380551311177286421614608287740895709760893817880351141822086609174, 15755042261834534933204685386626686141755768815857455373216754689461373105080096331010564577272151679279101127),
      (348902007347188857489118413159080787064387165196290289866949669443407180924603793615992153279447578439364473, 0),
      (6153719323199889161106829358503146532792593658793722553815102821147107588397265307482748346431959643679013964, 0),
      (2455801522822713728888195421558090599277693750574986044227916548493004416731041969003201366965610165094011571, 0),
      (17198594967753753598107743068330214595245344390166455942728528837876113718427771676442457161640088505547732459, 0),
      (15526874622564534865478441192168508780219693161978540952550993786703494667298123844955172889449005374983768404, 7406981778384999880199697781848041866094701420011982109759607617327756521137169203003650929330552343456075360),
      (21152879728948124948280795719253414563091665314730933924907926527840207601706753540624310962760160877573485, 5015283029903003540497778267648060882500554411883703450927711348804425431403639946697155377236712335290318705),
      (13025463683856498065999731954565826214250669975849553381876421006339851990499300976036900139438423420554757936, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3244088305021419998312573888477421012506304630249763417936119119616373078332810899105299799062144861826280389441 : Nat.Prime 3244088305021419998312573888477421012506304630249763417936119119616373078332810899105299799062144861826280389441 :=
  prime_of_curve_certificate_with_inverses (q := 18328182514245310724929795980098423799470647628529736824439577767237842618841512699431531939177904358327792267)
    (by decide +kernel) prime18328182514245310724929795980098423799470647628529736824439577767237842618841512699431531939177904358327792267 (by decide +kernel)
    2548595859709689341309971077882526709122215989590284129233590383730612392455682952468116327094522228146707295983 731627086395378438112256402737800279171910453120447500760003851044612343603744002007899908582666700666957291506
    3187630983489780837392511628726626684239770746618970610098882429429835834928359732587207917095849306322466260656 1587971317641283248481268555163402888735799988934335103524588354699155052299497474466066436847289602723694537024
    [
      (3003039646245444940297714020645594706476777062637094994779884579269246996689206202012519195786578812074182968249, 0),
      (1113147476988584487755921486983187768455879330806611849121664207400195198391794777287730552663497707669706602936, 1670293018647817500948161426985858186554452509149666859948420191819197858951744502571751595207933377783585760390),
      (2687815163578560618652379128384697478552519066993309537987516678011115005723320026418121456405517887675327549647, 0),
      (1541547989594133284361841048817125601007544443935437768809474577567557883070150315237137867052501360085889368549, 993974737079462056788991197967403620356368533376028242735345715225322805785005101980771437980455219652060354960),
      (1378368966126147758089060584755536558741000038557333560268328688687780835732422765683885227834239100576806548022, 0),
      (23198893274604922104878197210499783864845525151823079674087394027457774845448015671278447732226932791535022508, 0),
      (1308969262621474155597102837116121950977680268570010006350118703797414617254353152909847999087000690743436370085, 0),
      (2414741970451197943760265153950746914733849196118448095107017956164821273835629974801480359899451080306034307323, 2844276972206015702320069274416201802014411773963509885459029134954567090344838703770911191163645213973303337363),
      (2279131826304815154285458035372212056570404996352874024557423989652897855052546473713381839977559550230003975508, 0),
      (529073187872456173937871620896806297190283140857240515583770177776319972752175243378511710514561378223844215073, 21100566868758368744049887722984231319576249668891469510301099058297224772308191674604656447321956408163789419),
      (625050274383330964222517424633727630413887912238750460675931068159853749567970386956763418665271926324510100913, 0),
      (2885298850279769224536669182861343945025843453736413906341416144961924850592905149744314457301695267105151258806, 0),
      (1685941737808526635847663608563355710447826047044706411209613738017577700424471713522146969154858236994251832984, 3164215791301925871496100784458926304732658256524283774452501964941000650618816929157129661079095724610297499297),
      (1572385649685261655937382431483985969093080389746739660372100876491184770505911433223568068635599683563700294490, 1610999668323977684596805752587573669580549881979184012369841176093569343970907149161877831763883029572377147579),
      (3042582545057366762393946495006687072442591836530617499728091128936080470404526311200003410110963935124737023739, 0),
      (2771903623792562964845271524926542195921930449090342460479573163853889232628888856180312729497721376335766337038, 0),
      (2122104111285528282019621419229444227294792689795556409763040708737372274821386297289552030223952539239333504408, 1618167883644505963888910641504836020875905562380268752570094672836517336742014626114085333966894425930655704136),
      (2223685371532081293788069221290525164144824341696641337478948168591059179058280774743913286678916727045192134308, 2982062507038904101675966539928747325960486195380580098758018320533801437680192030550356060118435960180249953821),
      (514002148234732552054351750768249655837008980274222127431991587272663294881175961373213176711946318887705971794, 0),
      (2527933232052368570111377226655103473565656086385548469894180836839836032828542286843523064628172566208535992493, 552522947060805158921546054533022817523395475391545872280821313607227908435860158080166148642646532246713906514),
      (938772289946417463035027965373485424832559122406524553371335228758560388086332432295680750905522735116043452708, 0),
      (1047299034604562924311839444207823107919074521620643518120887849196995906774477165043707564997174758218452172367, 0),
      (2807605823092932179829249906200921593920128729130770559675720270693188574468980186726292527546343580653462109743, 1663241659665907149482589420651198157296106554789368415617623067799686339000681823578412303598085429963730138256),
      (487979300699904386190911365636148937725704464946121124781341453771822647236421500730111737671753722992944765979, 502377387187157239195277627708372626818976668175550951979574778723249752955439829139446519494809467651250563716),
      (1481791399794720399263115368754226494013989367057779002323171778427235270526964219319964169629274950134570624101, 0),
      (1321173577375578811657396885877514691065664176143996990459106477253102472352325052241180665086346692326559751816, 1847697034854389112173609310385495450769666820851607688740675348512006201536063047043591149508939051893051765515),
      (9508759979349797799201190784679597081795089042699036707374123058290115674825403740986546894978928170272564568, 0),
      (1169113007633130547024604534691055551412071392407343831137426829101419408012690642547111852038826786152490537510, 2986798190184610437803655345715520220566008092730736909539155098880708337350799919498099872075676497533802445690),
      (2571760458386961649889348705921742934315800811120517810618992980378605693029531901370873866927566594167895350596, 0),
      (2234336438788351497277935322519804158602867407709385789985672607676224974244246894536665463555554929551376581777, 0),
      (1224590182501581269747257266453132387941937867067823148178117740457597860582396717522683725619301480216898379252, 0),
      (3176220050495188530396459290117559179085584163854108140604587250714249258033961086483662545834046447148653017039, 2960090737575987725515985937757876191864349436621376917580957130830018978958713546848321579938318782297248562692),
      (335548114910946067427955606461996757923455215271461969188339054553541888895797299664318607621771026924552259525, 1469491528146410452437660726739371711341597437652939595219254909134722004461809027393524241857602320387847734739),
      (1707714972475299020266117995816433664620415789116264165041149889440419394749621836447656433072035570170909070316, 1189041333125451290246888737762743324929572008591981109801501894053101721745860710986793548402700670595512977388),
      (2613131735116361910453287186559925320841355304949416535536418530179593698369316477096531319941901421557825235385, 1511231255984909394368874618048438835454134491865917509787799697053687614542642830432747101124566897363148363370),
      (1148231038418067822232436256466324442716501979142791090190947157343730178976879443242572779375928411293136900641, 2085145728289810181209514868906045539184455639083074475179908057265243344862352363862367862073540762407901666099),
      (2131168676295467423231589985887254796794716037692023119300319210378582644937039815264751009349638918323876060752, 0),
      (1560515071788523162412739580823241862790003971003399973082174236187649906127970684384963439780540209852985336201, 0),
      (2008480814976021236626979853290707074361859326058712666113026051408575908599484899803507483965232658257856283783, 1589363928501035784395913249187673120076720895965958590119197378077115659302483441720072402011345086842092420281),
      (2394045738019285379893515239685073224466302298557520694730768410440993150900763154110350163014503574569520832170, 1031407444819807513253294858296213951907732559496439183022799423987043131272130725455778980355197037634423295494),
      (1384190796728333229305846319497969640155464879769459244926578972157468015126600799250962974848669971315998755496, 289265248264923595473138647349396657815755802678591662818243975070040873038419615027199551084985449959776662635),
      (1328588667627903849731402682170679185593151123389955877998347227071687177024097431257633585832478681252903263298, 0),
      (2656396428286134241735860613694791006200538537218818810493837648660746719739317106647888159147284608409707303783, 650255330063922030581477778105318665642124063675413207835677862805237740614801308218574780709698379493073047175),
      (1013061013501705158045826977198824951510341852592660677585647404645647633357832421351042251566985316124879818574, 0),
      (238369079883876012618609840630347077223462692228154879372131754417083223023853064982696537654772783071749100310, 0),
      (2740243758991127421877477666873738669270823355817482151851320304388083307235511786317082529347154113607049073987, 2828519948305201035783705724162957804972106328315478412113339178284257288929677874181853734754437758587070909270),
      (3092011044699716053749036381489735389396227466118406468937828491952903035848087121081869133744870756807701218762, 0),
      (1522410970109927148162737813527672071571178485609937798040818101135392992613634097276091336729077122993316259314, 3140424974086500880962345450913407375404542450060923559068525567334345432112171372962855617123076806251695417110),
      (2157822858440839072790902124498300462538999454671356020188474843187023010136717499808309887027149295495975078268, 590837821726705640740892289194434249328713629155035862516791759168313629041696703271373038690244553758523095069),
      (3107166437949551032267159617988839392223340997210503726096411087387960285242875317183518289067168509681561458698, 0),
      (56346146250221027725722403437257437570352550419577332746673298411963443427978518406725971854970261889329629358, 1351848563248552837785921120744478478037310842136811562905509758144050064374478671869153090984729595956322542413),
      (115003792336012515933913611890699561081051887592695500275337814900855915911969821851876158031898307908073433753, 2860706179396673266496387913569260709986050921972257375015884049975248031080518660160310985560001022542784939877),
      (1896124982306593294502718367173179170636703567166497027086307544945782030403657675371352273804035993278668716037, 1443040353300939577328348082320398465488671204306857032039420461581743200447209495673970235201689145040694834078),
      (3125992376989083447260394764825518362825405518531582022097321352279611619323374698686686278320822688649920803816, 2285626949125462998792934708917192974509211827807548858752038812577103327464749028903294497119786759498549855442),
      (934025039220061473159776282025234575434797501466265414878655928333626669431609537175275666173310682257675495454, 0),
      (3008823316436902118193569675934787577601885423620520771005258035399440427907795487578238077829234260596948535797, 0),
      (2991691502536356617097925868879040588090348002858745334601292351995180906964329453626635253845247327110449989911, 2349709004673504030473809140911765379514808923125346682612649584874439720062544424153237933492338697333819897336),
      (2091881574679364642247330848229714509511368887102072969174729627203360081225085610467658952701824791901282596040, 0),
      (1198472696201788547814685448992088964518490549562973216323845868256004325533361079257540335725814810131124974684, 1146104102142401888108856610174072334015991152649606473871220675944341590883054322224384030917714351289442051496),
      (1986164640458080914484118949491792699826593107810376599213398816104793954451006598906762822985172689774724074755, 1745993395464631113413884150833731649595398344180012479887615694183469657305198459926872231755036782457963553594),
      (1719601921942109209963448074651345810431526309308345931389757427106194342193442462063334217127504361795413406402, 1911997869796987504046367981184817608373942661612914382432240166601233199328347198281307690979118266181780577427),
      (1480298152307556431295721685205233002028179382969857447023250232949340301174999496607684500961235572782358112802, 0),
      (1781632556184870683520948337181432799459382140471016780682651020396078788323389734585037692558471822211250338580, 0),
      (449941656649725044946166370943123476891483807127795472434571981771501646670307543738433472476375799224252321203, 2264200593827253892202242440353764018634623565757810094523259229762282067903105257789746509697497021737086208566),
      (121731906624231465145786404816496332990652924173087191923797776767002273087899202582825664472301314930888180908, 561717014411358160252347300963001695950439129867582009811239532419311086210766751659878165159254116640811607949),
      (3110400279542530180419931785403711965315793487807780579011932870712152038717745752293394468396350561183928517465, 1292285071822493237873836818543299046630021268210559901872173145287957918177893393235566544046300209461262193889),
      (339504889439796812105978955278192008883160875632387561565840295049789317399181550729300236444560745607927673451, 1048541395025148844777565337366644110231260501914544965900769116131671270842515214550142995652895036541732941033),
      (582868666822530302070916648151607821100995201628901797007499824426570531714529218204879471239150350718314901787, 0),
      (3217752813200397399183896012862341588777076467946530733733945638234605620838097663999685667941908574858664709065, 0),
      (344293789278010984999430366874083407790725541216785131513495577010806244997370225678971412108039091596948870003, 2854012340253242186343201370441685790554031837927201166877303403628431332874800435537401004328982048471716511845),
      (2747225235263232234473097162352972366476320216054827207414105464620119296723388282114163370515773332429890150827, 444142929110127931654166445479801836120815947214008020750469566867462240845451649666963495912611043224646429121),
      (869900104863946814979867564958599971470824399676497250959255224064949459219443691999985164418522256301562735572, 2933735617554458652163738865766888691215082999804608402178897680475575481236664888998347588108634676441085452975),
      (295519739050498233658975703791002834095460232394843123562903632755385125666322825806424716157560299688522736142, 2530147852602307368974118702890358156827527586884843206231547448105870917070048319773628836160371964444937913913),
      (2925801430671031454978523205642686535735180408613396018449283533718439823692295373286943433909981498610558318246, 0),
      (2514070944046682789359369153757506142171047571659628525742065815082900379779875792557452185813861570594473560249, 1409681394527629657754159482136786418595347752098840252279578336314411355525990361554402819079022708726974769251),
      (1762335677442657326763910232377560635798820235799331111890335193378212752736809921058225315828508369278610021322, 851825487157860422872159253935487428960059104403441649905511935302969653287190429310396934016099642053738470158),
      (1645281972914922485939358304218867690729486366280671021279978310592542252194458000898759104953351612504168002473, 1885370332470377676490596833988493484269544559221633315607800031214199207994128357355555219644485939293370197695),
      (1827393897437747510997443606519406402406750579434893192971118145036469229503704475472514380670497684700418785225, 2371681324183149589381180857766911100886671845109195010929176059442120835917519299799846649330917173170843577724),
      (3190470938069931363951236313706883527086447727941171128652025129155548932573887029161249755008487767780690448494, 717397610257032778256045435208079893575339766874695150867970033751678887304811296739426264606568077817731229380),
      (598378311466938498007147282024405030753982802153358314785926642738825239431083763470278125732288904789490479616, 0),
      (2427434453411402639100612177076151682097204131088566626421168788650863954425466934092641313491495040305943856579, 0),
      (118045545535065760243333963176221877178051044093029591340925654485542171143664429046106986139957599444014966265, 0),
      (1803237585144377082526438757636478693223770584112034402772800358608795296458211100001259602718170381192153259275, 0),
      (1185908810853050124401858308700515715430787852591365496969566944865878282085932991679724399284486421256536523728, 0),
      (725657828695658779831955902474472891577335354658489850926581971442049608556372824624747169391587711866730953530, 0),
      (521484323406524091078316490249625285772822660831158793620581690223422450368211657410947745487864711783775254197, 2418915782268405715253208495655897391738591430419952628072259719395308001143403909143299522906695354596572523069),
      (1387062532290623550485028022704653121447103845341772665961118416718525765979692328597074457992116347059882162551, 0),
      (1424691712596693992238474380222731088039418713199172786154969212187630400547921788787278986824492165450415850418, 1928525355214859177949058063516937036992843294448959836812497237184223214388085756009678002468736314034632235946),
      (2892758926312303104622102633474008177374569430061550917180242156617625764865547218388038749015306795490444782244, 2909716764065525761673907380912478663871963219975106020125311506835638976534403709335388811924905093005933366429),
      (82831209365495624899217402001709017213034238327137315705579069091621325689181945272294533481055493018526919688, 0),
      (508562079780898261723460412419799017135616385781294556629716751704390232421331517414332615176817970504859152437, 413614776063781697741488988236437799576680890945166556710277017787528908472144952695102876216827001246210740250),
      (700990141664168945411446964561461248933302738677910540830379311820502301225109458596405249265536250225477326709, 796989921263461266273157970844916759132391934754972538266979760884500969594262627183994696113283368429457741360),
      (252970672086354057563649730258459605983296301661173227097279006337282261120964809620519523711504572981180783102, 0),
      (55095610407017099424650690424522263808219374096677018676644430297838644087501154672633769829638874423166147320, 1703949156245749773725178173242493030732708217251564221720815284168132306250334055491591230250329268874254111882),
      (2401819201903969179468270078052255299604833400257625652837211093727413742821442211411159346514333012607555803554, 2240938285188978810365803318701344906411713252458573618880393694407523565586296139697576481897081294902467354110),
      (533009302273356955507301692189560115588269414122032893796177042861666412659123607842799779402803555085059027095, 0),
      (1924129658448721071909767962169311865208196449521926318689635177226839900448878168254498216814176885142583023657, 0),
      (3179664330873393080096739184918759632199642656337466363814475732340283924194807385139418245628919097051922083482, 0),
      (921823127738535749838491716329440395411635098986073478340959755042649969940435121646252807834107486912108794958, 1485691172603212086603653451315252013514543942469289080990132285452002510601765879005752781468938720726103775775),
      (1756071187367231558559085765811247035792324036671207700214130678609917624516827418647616228138577993528787959633, 523912893857938028388190916879788872382737747017166257761833650428476941784233402052906750932337116084579766181),
      (2416705070725799541909003361587720846319365521917692393377363753881950642512082835831915719380351378576759904386, 0),
      (1468741094877327063356838885994187316320234695531009461081509808827404490409253191140705954483915607765451181476, 1865967417814480120311196431885528944974238958043803454930495219460342322448900189642061109813342216923710354309),
      (2821560026795086933565450836596967545799940822180883269882508858099020366869638476081692108196786862895051992182, 1552671617194588251042946273794810256375177454572861703336662254913668625204575137497204904051225506729723508523),
      (298556199045710608623771323336751443018527006940498128217959946769483471756082171339589519123442271818613962452, 1029525036474397808205788467061738287282124511270344045855570015604231656410785103879807618740158263387588549477),
      (2363803939733845287307829478340484061495324484091549832835152317006899846028540588095436468219710469218155650855, 0),
      (2576943734745702396345860290645743797513396466763114977965640002203433445349004641413848572167052152882965869783, 0),
      (2412812327801434709109316633511750827870449296781747117999592949840195418901982577491284075247322476821377136521, 1138030623613488420580770514802149408671397258518944348144229956943680289134351879364554296348365509751041354083),
      (1721741117323191939700432953141061675344089988721605115675639454072423330631617602009474698681983158733507597836, 0),
      (1423150842821974216105690069550710085353237579400597305607079838720375175742840314592426297604808880173374201316, 0),
      (3107689623255854658201198977411437856466473173881127334472068514519532570745324007359992947813847785576310064631, 0),
      (1532876536893244874277529861132179080655201344389977561015178065212648471392970158205357469824931936923029249761, 291709050204142708752693790129786787783783760763171490009115798000716396912755571835632125897928744073541904554),
      (1797744360777944604540483110249878288685853256084803539636207462356388072742201653174165931933536327801474432405, 0),
      (1985723226859025639871093567605017243910169271738214591142251685307725872149305623887839767702167487440018581886, 0),
      (1753763595567498654158004746231462487740274669423441304184516944218924221220154717549539771242649794532823783670, 799489418582082780495141706132928509320894248118953185287707201871443497842703784892912451692266425197306884636),
      (63675319099099681557344901827149378776162061039344142920840194896540886890019843406202166592991082265740334962, 0),
      (1146352318098683961923135671917617862302767744361047413721439794743369859253731557857859206093908184712479682775, 0),
      (1693006457224335568037313869384166890309460759449168089257927685481012194782879498659996754498048974528542762101, 1167802352319808966914995632283999311255540033695494331975801457370154019213549686182607178331188061154562826760),
      (1053754109711480383389317275493419761754222565737557242731016537446569507372797327908199614045068688333070677306, 0),
      (826174680238559543512001600614636653488366578294124051766978940636753463588621641169476578302170256906234721474, 91123339734048921582045400473441208539557535644835036174728184630257151297404920271261411501724776005863470827),
      (3030599108913036678130231367476429457791984520371488864148626595746388107018723017884044643463516457600627540093, 0),
      (948332595113371261278965427839660833067730452570043296756555048813897628203365377295398545552269710253186313509, 1903312692747168598629939853426991672260879822280163440321826107051459605633181106475932879089437713176453065785),
      (3017401718049831809006462491878540033391704401872500768204475828244199892470921250647489852529475572521190496943, 2084542777827163160361252977356495335454984039518394713762357510922638540774189662251992725519760820101469860131),
      (2802673042855605801306418727474821856997026229169738560652373378838175402369732075334331025238190028614872556854, 0),
      (1317356707687060305431188962641632072182942024085465358308044843606443962790594736299182524183860998902206656791, 1957071676534149757019147708125331237090805014053320665593830946885473744147532964025240341966582859643243239228),
      (1406061123238201223082238698429222264993636122168597947011384749992730142926855970079050185926225332487910726440, 0),
      (2217102149847553284593943933413085835136339163552403694271699321589247739722242694376213783876338521437012118972, 356446456875237971600220087251955117616570008217083572431770606696831482395027262558863328665865893347734807506),
      (522557480753476531273481659979226002842136282623718665445498693329219802605605858944413136563469406706366836800, 552692710013874402700183010138975933793030602235363680002378910783295447849563495454810447428106874633391015384),
      (2779891592379123914699699330655763149800365814278390874503084019039521363504112218869773165683886800155947669680, 0),
      (1845252616490151544950024057841050807589210033007737535836717782097000734241125132232620600195272809447858757299, 1215871738138628756297287676556227917733400795634175460936933337987394055615069142431362144230009160922844741916),
      (760267007661379437635357587718289655608495300730312125932477267509371977945656242444429244837654446810281243322, 0),
      (346865030765376835271633291557708162266459373487527909677132363511065914045961715398139774373589945049388709629, 0),
      (1816057423728891987100216538299881420061150111231882381963122978911854175339150858295009017028512582014461502588, 0),
      (280723674945331262903927935541713984907285943193143594967800888288493209143202158897583413039963860011579884263, 3038789332556781791896382470030264597793593609531902069152480043550155372105109129357980569958616023185804459633),
      (2708865189127062230873286162763432469375396727248922558603387983192659472652136166497490224093906566434087187468, 0),
      (2826177431653766425581541346924210586695021723940249275312310126437996357366017596217078858439696917312994932496, 0),
      (2941895200628379196141171201282035725543361738545430386302079167195076420668146174507221894350145465171879938400, 1754349340756837721026678443543498117430962167846243951200630562414640436178360932425969846356199437572295199022),
      (938032966466184919315045480311543477660354805760608820495226218681492008455887152284141550843224623954543502173, 512427169187775043106388033358083594166517709385223807572201146638450677107078952402636876110586202252007730660),
      (2006914175420982366996318721259969997445749744885245987555218184199458202971317202262767265995728252086930447740, 0),
      (964225669562844180188517951174144655627553903528491377332832394597389428241220279490663747636755658192918931520, 0),
      (2110096904523707517593600982597031219744524654157925662837314811628723734045796920151466171518053753131674928424, 2940333818054670649451902023364419926664054562386676168545479097822512242448419490446197250070698057861224170324),
      (2052351937599146003497641178956096337895449846480181507421417333470589995539065002470953912600994708149814500251, 2723351208244296947683666077288570593396558947941734567795678659271212706777154543988498987331399741701893411209),
      (413339713048773321803144039938878664216746417741750692512109818035902183933274688683800456137560056684792059807, 0),
      (2487246849435838891520086920345868797029872444586609923566664383954547607551343019826823191057096660177237850846, 3163718346409648153204960042169988961785802371100530247216010427702874313907326555708299428446813578062665571893),
      (1365059189284236095589177212122653179869767639659903832011266617917771918694265157405322482102439306905013482365, 0),
      (3053508372197335903964926674525240934157053870997841743070218154082224910501595110213050271216846477772616297479, 0),
      (2863250092917312310877519176330962489286207984189803330753375450464691990364561502365398458272140978175109423628, 1199183413091560278022572510824544431102818980191323342456401877980792488162432821480153611281112816559144536906),
      (566655894218639667340032086055120376588408615965094076834968364740242854596792145748719223045697187570496927452, 1595027047961508505080353901096423516810964010666186892603591084196482052943364708132348713159690694544121912920),
      (1473393785622854870883321769605441880893364037380230762147469470174904650009958879530225452176482812711739636012, 0),
      (240452843246402454894758282905234109388909092471663232573349778451901190507222524508751710978178677045198181393, 0),
      (1297915333437170301374162395683370891729231019472363035646428555989118479836145219169958903230223789332126113195, 3109166785994462287539750318723635308523264965102908327477194642727245651076255497598219528389782328973661401014),
      (72808884545932293355228450051365369297207495637749853249631640615421140859706970663176730063939177463305469164, 0),
      (78180042138742313033324702838594415682511074739583775062313077284666039462953309213353742955244346747922156390, 0),
      (1316862567970925402636166418118810114569326080207104144178751915848488055931192633868776962766754954750384885320, 0),
      (36655233512499714074236613759941438897570204373564087157033114394946037867696794571968920759259010170460068940, 547307211126083594945667350739821741620627867257212127616193189926897191956930200791432112507113688744941511775),
      (2541551659364035495076779745352434029873885516427040301913738516011112452324497787657279882705018711333613966247, 0),
      (1710217468904521921448329680738662802473877458338323740954984936176991919277488233771359158619679491987806046782, 0),
      (989808962184268586638491384048999783203980515211631927676195501184155473709770219542965535780042303660631014722, 397256704672489463236619556368511154971589335725756317147729642626932038155899007612795632724883059070716043392),
      (2771254617092522962598780963836520280644078340424234169109022878457237875465925239357178407481364998347940233797, 2178837659673469078746487219884472852096915950885162037768486183226158856853922364229858461714979530238692116846),
      (2215286479887413569046499642057966483218013063804267292122297982060659389012337570124146617144436515288730492079, 0),
      (1694894935818722180038730450831749730316200527937053853591370844230748958089843564368278779433076366282215019255, 392618091512930967183085060282187588938077538465371382921067237234199711499864334058323274583278694445834826865),
      (1987473254667642984103849266666612830877065983505854109954582904466697419642360596589499475301669945572250537195, 0),
      (1549646431970237268167418677740688304938627937494544405711326571458851027812415570636240028565781112348469590597, 646435996718112409019513018316415101519057831522088831500278721246148858076049160119098113214213040714914311921),
      (1670215693786462802439691625789018305397736184064313423397387227364649950769538547522926734381256315683907604922, 161210563548998083624398440589163532559225285742855037709337442508730931066153432404530030592979154849388732962),
      (1017053201241697065330102609760576487129171029551822613904831848025791841251634454002580596617322164918765249358, 978090532093957656343718563742922988161561581401276055751353626239789526753530020890764810471284322966943708672),
      (1208841639321337591001670703822393198405344606735263929430948797094598864284501947430998643344523727313288673479, 68777224177218409146667171392540640284772657374818926255289572556513205579217230455582122373117024340563515619),
      (413412933018673700880446237823735887473637802879580884290329536260029618743059057759458476787204462252818943832, 2370391437719647705514794530826444423221424592367724908995060489027864402208063294799138261580794689471561432634),
      (867870223028533583825599938273110388637897940633418546172284277010948778127911468293361183159272748092854258194, 0),
      (2485296065470836939161664938518935862925393848159053847965258742563278184087130385085558356093951415289616766770, 0),
      (852142709228111708079809520869433026126770738106227042502779415780263385375573427127331221621829405585593895914, 0),
      (874020095452580301384693796848465252069725285395907577268072770482010864131284188215100202388553462013714248926, 0),
      (591623932220862423673011219491194846271684994065267495197467733398502315455927725325231741407736059919335288701, 1890001962967220524084457606045507162477884907138257940306488097184130101356465062087381654343489952504623898495),
      (2967968609003238785131220650384909783130127990779358639455995003364510401471534448414837946356023485541111011579, 0),
      (1025283567045930731138320041217607882431690975713351296850726930056951143083376563691721905325636877850095779847, 2239165170352046081696461723613742157893889707902750541353285997511785608560646626614137523640120747209584819398),
      (3016932398393150200844649678053930069395903358216885971397478038682358421442666608897089656152641482154794723864, 0),
      (2652950645266475913195720761287580442478052863069502563013650776128405564852032333950377193686757781519774084129, 1856222667104401534488987306255694516367485245482657853097323364693158054220634552469784721694262403331065552207),
      (477489635915977587462790515282987932120895599918850064938706745570850440809629412264965138942438583892691454297, 0),
      (890169273997453454498294033723944170918473988226369039907455914436277451464856527012607304745364285444011373712, 0),
      (2519560642085161362952826711453571073197790513715805338785265359000583467104830741046286188076209077729217396971, 800506824864298367415089807779815111380814761886677968330083253972879624542673902843922689999166857911074756157),
      (2504568849300147954025917910825625680622221319784024256090133425656553243148938888228818086774010471418511459986, 0),
      (2595162343505715885268371351813851625657428899786293865425517391976949285283087957445803069607317195011509422396, 2575296063559059627735741721725686594684917333265108741331110750249332963693752429863784666201499777609314941358),
      (996771835796115914699701162999199435773061022420859478854701491605153965910637552290860829070606726572937467675, 0),
      (886582818195473623968248626425422011277371454956193154057219179269918923751555257369202314924894405368740597894, 1252946866911689966454414622157047196447861305113502319153753683193086783444853396238003679332003417379157039519),
      (2139325244540474531908298508906489751961991358371438548309550117653009371570510457743794592605676415847944696563, 0),
      (562941483209947000481157534414697847035728844465537682650179904793692370331027059557619614798071301370670698092, 0),
      (2947508884868530068086445134415200920222928452728394433871475335566081399649501370944995615892551992755517426259, 0),
      (2761995172677058330350089447815992399492047048845786477594163621919425302953604671084900314715145440604987146549, 2522942365954819055972980538909756137275497482291606680932624196386557355393502451525834396636363049965154064944),
      (1894400568965759058222946326465779048899679995664645712968523704529493570738314224619198690738044512330773647040, 1722382641485108652046303684941383674439983705515281536786064920436287360144266199851927087876530713102829791083),
      (2188262647148328485961295738297511330000699756836093026816783258706431939930803886403027903579435121778030648667, 704690759490166969267352797443389556280495303335653019912710044229572682838364372681381729250409415471041290508),
      (66837170804592995961694158828757663861921102152038253773880645894406891939599487659658299552470169419445701732, 0),
      (1351499329664333757139998293044396504267071337467518525148312263104598036603936611878854686894328799929102036201, 7231911018048365249601246172313706718170482832213473588884181857544525754354843447059679381457751572004266826),
      (1158743766776673004398950916400224165568031510522449765036528525214886489644863387711343416692311433961725258051, 0),
      (3010464650512581118411964223001924305833154656619983052170374722534394889975152884672955037430772331875148053171, 0),
      (863914717130338590197532186536117767359966896645969484399407487204088397953764139211554179799548801660437349614, 0),
      (698180414238449941016792375165356476790296305640118670512520402708682237432907838337391698024824588452141126301, 0),
      (3146265132448096362423548774576044155287046918316651630821233327424180703291699854204863911990721109252789181570, 302348079055338310017004774851938021390769667666181639921146226419407725944632036954964962361327526439045689222),
      (1731217877231801871665771714076907758765272386861099100479506559032501046356859947816740991758124724105032923954, 0),
      (2784738331472846964332675108115385091023035879812817982343683635474306096274189187116844023687050321149018524345, 0),
      (1744968553594402001320236325119909233871647498754979731713335528976308708207318905423064769342583186830815585365, 1801948209708699575699389997085350108621745537792370378802157332266542927583919475289137676770229630606851895017),
      (684912824182072149526370635700852832419151030463723697593843509451434294590161041942928421287356713136319159449, 0),
      (2926141283315889740143355384120274224365939136113439905042364740554656129388996851404813800711280796502670460405, 1494063816062746071056971975655074206818944345735557074612527739686741173741635602343683849081767842259632044967),
      (1213217824238009231888395616812784005023402371762849133011576703860267055736640976002579992700956929769621423859, 0),
      (2330873847533005199708309156486885523681961370085353204296218141366121820933337068067633283559807184666878458248, 1337631260070774760997962364407919544116260360325474775494393702746057358568038386940024855795889014897252302165),
      (2567533413651824156799522796385473028292128911088044019729681590989625469751041529948226736019761376342237822131, 2625479977878537143215371852931544066315260939788656729689189021365210879921198556041085460515144822892511277426),
      (2874499514089778098664665164246294803508318902072458761312271927046368524956248101741199434924731622373735059491, 265665912538521241163265516557736018652163827167586395644706539813146614823200571588255472036237930931745812342),
      (394083654916832517293718330201875015266836125604956210714321291832000827123584772980643135711608815185871025990, 0),
      (2973719108937897105212771226401812767541718847801597403983590877562002535680133255628076036794278400903042224227, 0),
      (1742091704329857754775433601810534212857625839689163658904843262326969005166082941368448808512404467723478004441, 0),
      (2025270149157429551840615641637567045297698959556079123655381619216321630902393152915712230708706677187199318856, 2412899647268880249034422577091224054101123336753791475662232539718337027512544574295417668404029747099059728117),
      (2760628174955089202471809015097556236193094494494220574893061893593186978949606366912196133373618555501331115654, 1597004526485238382012059303539515580727686276048808950827720687869750190815382982429688494782659469234635103035),
      (1535144069535014716519520572294957589921887498641010583528877020893483723854886904916874155914197577648828828166, 2928879442721541854349780031213443811596394272215801743496086900962114989057657438569638603452825187240534328012),
      (1031161810297966136829199962292296033563494495538588262890037139525919817035461940625440869979570433402436184952, 0),
      (1531455062734624985133731483873726544863451355639920524991489921439897543135189345996618303800322033454272454353, 0),
      (1941845709395423582887816690458734450628955549173629819358037034212362022279058522116986230780056420617345881231, 3049411461815127364416408924879498448775738025576985960048066103150929238346975374279398416283941261362337957974),
      (2709044582334376577143428280569168358983904700178958318089717879778810891878712481985947610315507924818267808578, 785023313400432260015455329759962677276382746008202607792119700263765019688473933195854530772253796132595316330),
      (395906987403091942459336259053925182471985206078321099315121958589548920706165905127990023397280438939883401511, 508768129055485541229247480971175721121368588238697743193549790569686428354975281363702383854604844241189783779),
      (1087120135592463839699002080758854426959901574056972118699816444937791780810944856509562625185448544431759580909, 564853349717924005794323478881177569016426992162942764388438588365708080694188670569462674446435814246556265764),
      (263629667735242922169446934996874369092442349394303741106688638451159117466436859822627197498849836132251268905, 1791963031068116793067514081863972410041682806162738680913626629019885325733201159825444398450983143454593921834),
      (2300148415236594174786333388228286559362559388537644810649482323487322308244719806557808580340509970062557790820, 0),
      (2568811036712328927906366020114889970496367554164008123948605797395767501691538736513860187583866371380906650736, 992470775212480216859749644887714830930347749991314067017617768796740808019955705680700990757335080679297246479),
      (1262895484398609461044916743463008096397003000778545264712822900875387565533783508183496265724002270436217575272, 1560796656457337069427462007372953044915536187012485542460485747661744425569214744979266425168090074334462937115),
      (553381799991865887694030678965707753152798003199742551200187947908571237493276349615531946849265210305940465359, 1782083892335824891194829971523815990226814344022979546664242034346217636595320758571036362313253712366248036486),
      (1971598756795913470859535698815439422222018879332260846563912394022583050296322922719312612855229216174257583911, 1142567487272994639930117283769984065572885128662055281613364351625593093205073119469805039434782352265842906543),
      (1033058857337700606971600096387492796585470330589895897189745766299374732018117546734343025553861805543703261157, 1030756063674242457721268625941243413134989896840184979375082440658729876147649006080184452671878282282437676066),
      (597168133935055237886049368949621970962195548756622822970500509199562022633411052601520265807495374253626065465, 490023323938186404084411475117264902502432381746654014691923244848977167742001198639297358499231450601330742015),
      (1486113061016693703692189553711274119831016219156561672107263631282482755622521744989251310894623281653017041941, 3167427979646531300410121258359517480980595431514458217409577861518913493630518296211575229469283562000020142690),
      (2791066848766555480477607444914828564264760699786107246717311494467702698956188930825505331524721613228521010448, 0),
      (2975527931842041169055868027320762160188065819426918557178364906574013023340066806565838308201231449440702214838, 0),
      (439146017408891110144063496122648697117709565962775136371455641225539152002620764840612660608494792651848679350, 294343242735451161634560556409611013604598226504220653771573507749465274594438594810357744357785169503538073016),
      (2408838036363813532207114674118486619971899788386490369017915849829834002020245222571935626000579794527211482850, 2778244158779744638108599445792569480397933765713625880659618457181208808862013670255725688204753990459924083735),
      (606242468274712517582068324880258254237307690964657601303413095462509276529835660563864151110161021646628987290, 173950154139759253705056824353266800898568906793803289220017149087909810289232511612193661689188659540871188427),
      (1295092049485593797399822259284299939277932731757959732025385310106852224030885113928115677232005743179543962741, 2170782182552885721150908441366190895436725515501168110445039907888006832107406443406577896569369325954663005882),
      (2573059286540642878267163305391724866172337536026247845714166798901983376578221341894386009362620346036428417085, 0),
      (226395352393349311187262044201454105245985307162793883476553979227311007438740231984766646766535442310954926606, 0),
      (1669736941608269798034099768130895364115953983445795537702158981905758986867187311853535514401419021547469557704, 0),
      (1446556659464656461493504681523990943568881784503368291003881096241502715466304559723151787698156859583036208182, 356195724274259623919657821476069518985121666088180629135918246866444148299899453291051942791384111672027873634),
      (2052797387280083298445639223863694251266957596492308426507575661399564026385028008631855505089478012235228948408, 0),
      (1347628356711897659507397859960565901543291201746621787615096571892357214671814169375182511737595962174844132736, 0),
      (1068385922264873902632621639623838155188168745793011795179149785133983916360392873034856910440328075774775492376, 2407969366988545765384872160948369526226706314641939640493491202926378685741233850317884072771338707190345573721),
      (171583713157751189446332964856293959244970838331713522282454118061142986980899868187175337697013255107266180480, 403250196186465336675572077353985748610243145072653812696928081725722327835182309747230472997723188104414312501),
      (1207780221106265193977082534236788813188328770852639948142770092501285535502950096736156893674400802778213421233, 2193604384561356897752510058179317101549586011625989388875611486855973863418135268997108455774088806565717909742),
      (354617815261828205302124886068412736865224979815878713656920373442181830408973113092849521866421313242855800415, 0),
      (2704072556932904222512482965763505951630956008709511163062602049937156672219029329246403686933142236540503601344, 0),
      (3059927467029426586497660373275573068362332215591350378968342430339622471187944368549674629693622330687904040355, 925757656182414640113959267025945578312791287119056741438073228119411242333693007683004687243920423937625057497),
      (1783252695879962529585641748754856329698134866465161229285583545359255045926766834142632784369091467990889061458, 254297349963519670549237772474577682923993498789097563032955179334187622671080277417239869123823138531203938632),
      (2635265105714977614447368417938098206301668318938602699268235484916782533102734840710707494550835776361671117170, 1175672218474017680123941452531353343568821525138979549914073176365806847854720765708417086184383404559810071703),
      (49410937203143102079608229699786594566701245686007888800762802074083891761799791151593145385006237810255959106, 0),
      (2103150694154775366919801577392892531466364783236297048656820274248792978554790846699289619181272490819811360921, 1185391552629080794686663746102425480452886759658560877282772483466434884080767790957675874339665703149891971975),
      (1506164313087633544991187162667750577514600052568469252603323884201871522447087788623244095142851261721049333860, 1871973783025730534216059464311625690558559516826606591896925872531744316809274515511799404398415079362249545977),
      (287548867028690443584449861970920543720750729192151280749643503709063517361498383545487540459966620773115810568, 666080204156753239359197901771072439245950551815122436991636762648118972530592398449147963038378253113753302578),
      (1172577585434327850201377302753627802383378865843291621909932765076729618684147190254077111423183883791343095179, 0),
      (873427708602287887312596513042369546884370214763079250829109267193845943671326261402573091388689226020247733984, 2029001306086444654757023415949414235983167389456355689602487089301907665376261485755542919826689347126137372938),
      (3064652519319905715576299219575515409250942674680463079461765111264932298830663026778806091705748719739179548380, 0),
      (1411623899516982756625268708610404513621612812739780724745439507835991607510661392198978739040695560560240758274, 0),
      (227291717742635825468052101822914741928952743827280620924514699417130695365997981578367249137015058128675050550, 0),
      (1245550858642281734765512868693735502458755450871244737259804543855415273891182829182109423402721695114237553869, 2662644420202061883032798226048313336533013042160957489446920640937466321443394822396450247089988746294930232957),
      (2550646012635899627523425576078784231383813270020258188021799995581476976112967487044890697101896922744829789467, 0),
      (2227386193396660940205484497322383785698261119712238142412062624116735363025912714384281346148085537653196404681, 0),
      (978955383401869054631796484434812308852157587714639552190393742791724106935813575861650834649967761900543400619, 0),
      (2785441415744946097617097542150155704306732941287857656858214599912187641564577276377951622174816326926955581344, 0),
      (1704919296898369375769262393025780639851528454194686991859228345669313525953304421398838180548882758164456362197, 0),
      (2922797646453149777602989124528998061965596748210377625016115542987185930883682176064426621862821037647123958667, 1795224754131419083581968372412109356129792223545793165925410461723508888672218677940493255655070920184929898303),
      (1571968085544963525822501296020655292674226661767336847526208601659495906178939067242220599187368894195277163290, 3198554229175165276531854955770519423522054257612067844957752493963123724788242676575154748981547430654739195146),
      (2027743640261193381470498270550056515579340331798017672836624347109125335349908825834719830699192562472697566280, 0),
      (2813286850590723117917536784960918335918008500483297848321315053102150464825364507989092597456113632385468123513, 177885502570072481959040254757837455240851241123695084899562671654839172620890842577395250958032982587935289159),
      (2538279270042669401373684479218184988686443501076293492173424444402445848137360451602426825521511135126608156948, 2407422133401157348743218714444504983634204946234940155396041139235078702184983935306082666859883789277768247874),
      (467751386231286141352567110007399158743227157230126012643615297430401960781162325283870771416900813247325581898, 21419113983683593486785386015332010024440806605241526496025877644225218184352116870585324436518443552930848943),
      (99018848023124701867558392277842778980455133478047727181962128597168008182839970172105541775726797639921633023, 955057210298664159624766406604310258427318561738959568589014397568702084471090883619987783150182870226406043064),
      (1179327279018856610189438663129971605595638421511353351578272250463871896641210550156652227847322652654016652713, 0),
      (2543983046163613932963279725672902471386413199625939172546426587832604155081021786308982302311532198631764704434, 386642662172917607992811100007853927386886396689475328734914295705505589441454501711803044055707395704362164491),
      (1850729809857296696386609529796491338577492822086352618533461141709562761848590558870051199470076516901077578148, 0),
      (2643776500552294854849502453931081860118757301543326185974064343480431279447180351120375385416290343487377472305, 1256631384942750070961760157052974015509667660679309885205179641402475873149745895975663444019669472817114320977),
      (157539319164258618941183713399937474310628047522207534821114517068672462650197563907021915087398181373373736522, 0),
      (696590197589301828575435220676623658118062645412101363038868367049932821380402468302220049904359070724651388179, 0),
      (942464644523391539176735347126372187153326340541417500466246570920606283755130675898798509816887415487029578358, 0),
      (1732327830063532886882146606452656537174908836211363977321595002213042263130125127197562240018286613610301909717, 0),
      (2515094507644127267598884896956099279662985329276957157137101532434107525312752790472820041838890377901850978636, 137501408682207133417978870030183795595738853782359722672300265332439558246491202779170587434825479385580378218),
      (495232256234339775515837714710565312087423712978628990924922962691197356632827124615069684585953954213901848065, 2752763669740692136786175148958311557288318960982207580846422091093896831377406946134505846836373158795386480659),
      (3068047323832192588691342534171370290576479538219909472440534044269740135817623599449796283907522358918767333173, 0),
      (2492595433872127680462673312294369274215789156717044038739013752882274061900199012507176194430810414682927520955, 0),
      (910952170140850856833705433340968531743527140129079316062302791484353763502796550709956863820464908469218254260, 2770923681921299713178576610747457625988418788783592009878285009351550534735890538506793771372920828798486524935),
      (2019081111124579667885455771808528770136468593470554186465863875585761873951244109880525434700067768932209749798, 2500505687372742124203672216853251113968959111840484386623748920762343942786764621073218383072499193118297289570),
      (356041756999416481574721159185135448883135340163958062340836620782645143139736850052473665910631641949637697638, 1686112139681550004731896129987725554725649431381102442012819927160074756253417180171825348895966409690941506080),
      (1856022085808171859311025834991435067423922894359423404153730218944159085470519275188407295967563760130879207601, 2893580147784263977788361823865409743093507846224678264125356514187761557276247654900423842449773071365079765506),
      (1806241952560310790462945824882222516510562465859340385739956602506947311489782030078439256706409420778481857326, 0),
      (2958520109218699777090239337636768176398423799888046254596445151307224727618950787965545084216392034908837631988, 0),
      (1927357213542012892315667470228234322818653989995874504049741196719435299924275777844990691685521342439614442951, 0),
      (2561157450576069351547455142770696522938098154277288370341275710207976102139615190055205412513416280512189009634, 202102074092545668594921541496651419312940310419775827539742900089949542421435628959783722784419658477652780674),
      (936778350241206993054535687941686957881816818212300232928485787099728597206530073479975823106612220036981888497, 0),
      (3032494762515817194561733041320571137071733612445450920037042002218570534653122567785816728040922457136541242729, 0),
      (1813595787314393881039484562686931458534755118661032030656281829560614964640206564888073834581674755285889574814, 0),
      (850049784633209072695629318813184171563928660827501521242091449443647689725477053998280296328380860938700496721, 1748998732007221305501769333712832686935599032392385455556033155313424060600951769105137255083542367124892121950),
      (305231695063506743629013043408118663486199332865786573839066122355094198371347882228053230159623314001225395417, 1042162770251681260289830705420820848814355144267453280039764362633658009256552268980592977395474320274883041141),
      (3032688992143484748621150602714143647740054859908131874540949026653223032177881678788669073272623151300695284758, 0),
      (2726786952631069821472965757686394612215957903059336374888557305684898745877649995304894301959383454081542442422, 0),
      (3086668262833693860231165563494862578069650288592061505083936606414106791901729253723047531765919684703290867402, 1280381359996866929033294459635590640765160656422179198796120117087185439605975444586916331385949053295129551345),
      (2948300505686440812901605726978227783232560882543384764569719741068546835845843678030891203922869692754197164316, 1755246463552853712101034257037820552506065429693762557362905328550645633462559273971659041891027346524978181785),
      (1228908288594534822121741750600959202691161181253243744808806353400200533188031608770697207196183009249040060520, 838644687900589007885041773206236793449843695224498691437252389443843393684307920575541707468904477508834666993),
      (1498333163172815371296943813389982068620149307548251797232744945498453262523192932776237484714581689338221736089, 0),
      (501446090825860857941420677012438656110006462388613575722895599559718244496384920745528962313663170973023356823, 0),
      (707902215975337842688487320683573102655383132748734779670344608881685336250093812138395803700428914601173308527, 0),
      (1083857906905101855626958895050474658125830890063619061009330106813848627913688938583241041295668344402454242406, 733118261979713210509546551589558647428513427758118431179606644778844387908429328508759611465503553621890163517),
      (1447114045409284708329699489048809277671656303863729562760617148715123973283356258468046055675318706505588363427, 0),
      (2630916527703835062270372822464194609523137429630391979779489243597018805813218948805584048170216525772972937796, 0),
      (2484296523200265125153681995522781606437668344862693141085203429611505712685132065482203031160451701418767646219, 0),
      (544102464316604707577453305031345871680837409160333251221569466387876682365453960366278745351474114303231543330, 253385752902083214299679598397825586954242034983993753832642932205739711066235367941173785485624111927798990379),
      (1696343135725048849370447600480911490332894296294904790818199935806561655124134555617235689677150361590746417153, 0),
      (2622057505411737985147155409261282012598906344384246576945032398234959631305536111465694078339293358939391986591, 2889082277021005801344625507612300669325461389384062650550775557233934585148981483243509641715944554899806450556),
      (2637806396079772397912892359383352859792803589301160794757493911353712277547123632955340130258471665816309400617, 0),
      (1994517863746782705120102260037190905920448832325537953214190784532706564666736460601029799972370877426610231061, 800770436023471265171670939153095250031949860497335801343438515166783831159440386571521028166600288096712637031),
      (718544423381248614199051666056086722266798067365219616044924672703523119381448139822807931846315014591043527476, 0),
      (1142042020259095531843019388736784002925672460997851178848892755818805039908189106413982297198683870503413695816, 0),
      (1651205667383551404804044921264686718259190390344257436725923865813129722387112456967474947194187949562987674449, 0),
      (2726682026814512550316904733392261121111236051030772041725867833138639198351391409517604471077542921656531036593, 1094957109933291398088483804050752140491842316417531314492674430814817120875954534492661278712867728071616568103),
      (2559938197293434253421252912614082449871532104455053755848543484951803402022950946881970921144078501458502379105, 1096953408914887346265062596578841690201084957724505379921076077074454100890204694356160580204859935868852644115),
      (1271315596359937622418180667814984807456493142124366382610152982905364566402355795474699514886918475498386344432, 595346114029276499715136042070962200126132384349405672467584065116948656434163075496532295764300383297237400478),
      (3134274606436769279951259002476500998523199289264488778189213968934811705683413589006831533897336258755354183519, 0),
      (242028515580171019146891667567591395954779493336167082131613382121622013841539934580328902619325602993716630819, 0),
      (432444585012143863538658633969552908031348794228874392205091008989735025737872836444642589577526700240318364350, 0),
      (2855989823945088180041275836915029610727337879417298113472593447157827418517750124018080436344473804196786696669, 0),
      (496849655657178170926304316542753644019172752880142521666605038554040021061943323720554569034389715504709388114, 820077211158808440007497985724885550127227226433397753881478736179995678309970609800849823283496198462173728232),
      (760174006301829719881317895590974983003355543061329711498984387781488201040783915387051455256811441144376304734, 0),
      (2700067052408293367127751147502415422173865740237576751483727743217119524334835251675617917386817439714709688957, 2061220718502066195760290249531245805586316651518115592952397965123946554948728358698112052059538955081188704048),
      (788820356024193970628145120770358551933393422850408368886582137970893649439981471379904612344503644297916083522, 297419868617366740894374521163563421731194266092079911334600675282410685543456907297583850878820838093239817744),
      (2075761409101535304474962193836816024424185998349947048895559209679130738088746209806128613493642828216395669759, 358353120654991812460940438454769176563266473253163735565931537646580800068592393601251285097265861877831439057),
      (2312762051724187901699536293641581168900665685396979415200932109634728580644925000860597573185853641946284774232, 119634330719502164819790295402228273696743295987207640145201959477059637641360652083374158742610354955200122954),
      (2751649080852922592734757235124719630937158987482893490937037649072376575111784739597227738976681186931221644704, 339207852819534305311933404099875844042054842169332804724875894624463337300076580398993833998172132098321624115),
      (1589320618636237566401782163117120164866486952890272690700234346856207122085669556472080332231329310240336112882, 0),
      (2630122819586510345589824147905510242865148631331874627366637144838623668976530786735533565458413704745589021994, 0),
      (973593400361676392699709422308914304800794961766350134046729870957201401480155115285664314873546536951349157426, 0),
      (1572365073032551302366689987418727590261100152552564959782416879117140357398488718188419692672890550365791744548, 2381027593527099959610603773773743528418157670360895599530560777234264732715535413076634025706955848804216178344),
      (441663672011898834911053087877697813750239183384814346392488978018283210411195693336486499317879791356917246522, 1949254372241634295824397615926672622548493921470144113408636468780098398688067747288859248859927060274562333065),
      (103720789211748488756496835619934062583036525809039084722646371576645483234559244266322956209172736014419705023, 2387657982031691492427776080627028294244380777883084869566812283007295474624387739846097348910263324977695707076),
      (2228842770141884421405944502218894612301777491695007882590189236698637798355274827341784125591511337443141101657, 215750741806072984676303428437687661129826082011982533809432514105505141659338754193836588694953574086943570766),
      (1205388362772302897972150211055972704900262263348430518032339696451045312215351054567684161079170524137900283149, 92419254376330681227304155884727546830243766671426086979516770405889564070444156485286868338647244991131315171),
      (1504967090109572485835408005116364223715933691750575531630021958720656372499057122925910133719678287788951736005, 1497865401071151668475353819022988586440708647527357400686497107710031529605442764287717719978832633539926629121),
      (2153086631140444581558270396900982950349092929048901189756482978312766664743122047749767342820116046222655117745, 0),
      (203029038934986583367089902632388855897382340303128017602351912529645654385784241095670066787167093875399292360, 3112548943345203128387623951609578914189510548279143851478409412921530200630162841886690921900310839067424850946),
      (1162292463098049656993546336436598813561214420996145211603378963516211085781683492875275059188048298070830882979, 0),
      (3013897980195579284171398356391668233113952870448517829221559778679801575646181482780159037268007656064969480728, 1880669655899877024499253175146092987497216672142354028396260778066478235197291139745742727280036218070176559205),
      (1391469906081650575510927642270238195234727440283567128294834438139650924362769836666142608103101698358293562693, 908108627117266047261441409500133998535145685568615137837197833978159609368100194164645158132107571689120856156),
      (2224346400789460951069810672253785310949745041487842994007535649451403031421435811189504730353694487173905363784, 0),
      (2507172567961245901337073669997619990642603392773960992073450452516886385656766228521129221509781968524555741618, 0),
      (948109009165915848478061017628038626749904522556284827448392683728530030146501875448709938159008797453262128589, 1308477736897798654704859893609710727298754209132199070748316233972397197576252943660679002398614430305258136206),
      (2152476987080793257920059262843163381178240667269944233432851767738514235034080069400078092962564075234570808751, 0),
      (2989861726640641765290013296767499078014839272948379645994770168752870748769256356311413720239733936386502983847, 2935546659036313617859104519076225086981062663519184398876078474147904161973252594141638734980949224820139903580),
      (1590732016424413579265161052411036578231937598592919841972804698559142162560004071275055392275223858205898654372, 1979523639118017897054933828949726828955770172530914681877100207606001372650204163962189356582130408375318716008),
      (455113422508962496856888716065979525175889441639833503926741050632409625201128932175684412599003717628687415677, 2759748084364693054867743162392198549650697499668551906801799414349563092289982778888328905936532619886868849757),
      (2990608338013139609573349176232635338371900652883920625824023382491151551057506754997836403196902978369774177791, 0),
      (1684350894943066835169415867444539148290148983973834946067825556235489238210127384309560309832680981917798341619, 2203770235811250723060802269142283981993170639763808852280324518710169476914462254947896206010392084143040466724),
      (222204513014219189807897243529958505809641990210949796360502407032030375791212236207540295028415963238945332670, 0),
      (2454672562776086638036215716854237869487107339977562265113312793108455299783818262241708177704797866453156169637, 2284900666556864088697869799355835968414387025119262468046596163340141380556381825975822538518386817312394974973),
      (2780881387100829293273848176726618089225118483468580620907254320864576491374373838674307371995483307835224997185, 2655366887220795376950294177935768999302742233506907432582145343682687900269650914726543837637732042546725551529),
      (3203798443629094223491560937565982177592819280349738001051706342587671555459361129169146514986746403130428526764, 238300388863119635608394466336010671510148528757424658514707455678157705166137097915736319867083760631831758316),
      (1449475720165522389209370595372345089925693458553977517780068115063941786537253940944747017503112221613964735286, 0),
      (2371331555488299930187228355952886389502745301137430841043776039147208895436881827929205402075636153257927739164, 1803957465074109884044588080291380984899134263050346597697967857641476666643406854207001547561720481953889193914),
      (1027808061972793219919454281942649528458415134761180771596105040432212450582338839005356603059430936185934638735, 1251301129410569371911123195206898176826967121572706223282424596960581213251256393316627989199623393578711868397),
      (3206922127381554128072983230560662470681251577821162066399849207251099215244773589452078207644563781990971416267, 0),
      (3111811469932346787553289456864920866053968656462755207762605231170526730436671098467206442748088659365314874652, 0),
      (1573887328454822417574663980035294185922198688515714632899727284392556914067999206434718534093009757988166010732, 361056673840399130701344799154924834377038413638921193027623705085354432272921609121964381491836199870534257310),
      (2684182347958655162870467130680017617012970564121236897627708636109456273457837039199299574879729089980445473136, 1179188522269711949829134755220574521063763921971838272787737482435144956651924941909494534495106513659343406456),
      (3110130456770321965101503848052832731616855541977098545188535422629354768222227977816432627762314996818373547615, 2768637068104996515050243085427406146990895658272792593968807242560908234376255811130086323634093822830296177767),
      (691754893326327414812207319269121761192452911250854929351294502723189006649734856060725518837621236743459075369, 471851531470806359454658106005082491809335311533748289745506259997962789251525952415375591817904506871033680489),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime95966572294284977978925012760267784291743483504325061297525653733447196067486019538753890275125947803678451994981 : Nat.Prime 95966572294284977978925012760267784291743483504325061297525653733447196067486019538753890275125947803678451994981 :=
  prime_of_curve_certificate_with_inverses (q := 69360055141865407617031665770647430103890924764617708367514561180590404062420777880486221813137933732858189)
    (by decide +kernel) prime69360055141865407617031665770647430103890924764617708367514561180590404062420777880486221813137933732858189 (by decide +kernel)
    0 1
    72755011181094659584412600376490194728101049337989050940747631428902316933260368109638195778726323235308934265296 33939363617983656412312183933576944047821417876770213912033074454119583554115195997456240323369833310288955259650
    [
      (92542182713574554123477181769614043359413242467743700867176865913053433955798192091342497699107244047128459525072, 0),
      (60165217989673873486432122641423679671640916520362349864637707352120698755432262720045579266585454148215132654182, 0),
      (58500098691362529855761961327619584423507989455823130333067711502239811629983252677595882848013720464250028737922, 42084377495657834188003864102283899430149131727551724240902345861424176586392753133713324295554950159855873958732),
      (71569806172076231377038950157788800141781574191715505861720737564078688524021059050042415020573457093037884381578, 9833305843458069288133960872080637734089923395762262380054713572845815777143778147825749687164655449970144863795),
      (75347001305083834192283048443955754395612767447951287746182206443897862653151563902290307144738080580349941519311, 0),
      (28608411961278692511858313674922577381758945686060871964784861376532866403100261583857395189352451876653608807, 0),
      (87930032309311287775107142512561821811002331585540236889652765690161996348001534169155258339253464765189512095828, 88230669814737063836472393081235822961882310579891287752703491467104891796201477868548389282721847140342167839045),
      (8097002517255134087290778789576391707323829454317119143971095704084168655273035032323230844863830706352289282970, 0),
      (81169926776354822331358603404151923504095091450893969473732433302133473166141769686944205970745669348078459235133, 73122845533112300601978461106439946212739711316565746881735024109334244738594049563613316481175585184466905716095),
      (1305008441136610772983184891847859579204107602186792057019943628361663703965371340185404656780026408808503413525, 0),
      (68900619030909552986469074977461909283910699202718755788781186449371584232535584472982395344005136881350678644010, 0),
      (39390341459534054620304954919014840072576731337284397034779145547450475181468590080694262014038122902543407930688, 91367374596560981535508188244995371129322643962863774994938653150992958201450887963781779160606098309049389162464),
      (75596243372285703906100089559897488126733472455452657723918830080225904184320505722075390051535090732589458529373, 0),
      (36116366681931829947604715041503938490280348067518879652766638225939538075525421023739911252494379758025849208335, 0),
      (47339120162934097020602785044011653254544101654842380468943697666157126001564913209900711007562634582119878926236, 25662420082975335597685982080294297105742954065254535579771598959280028432769682536867513503407260628538299703402),
      (94792409031604436852249496008571884328493975072442310166280357271323750313686970577859071393600797513534275829884, 15072435419840521326378918325961424257352860439321328483616400570316005625707516265633077340189928892388389305055),
      (90858582348050890111061006652801084393936173454307155582190907919207600343571532312676286265197995148534609134939, 0),
      (94514572287498181578474125276866091682520002344010114190511531791187735507108858178931618760836600104643492094350, 70433114489579565263266264583042274943961830926970314011379314957186911343652882003863987614344184728714689619952),
      (2354429050440717882336497627666993132794654890408989607175430272912463797676854451017016272300164836050573260825, 5672073164918244703840142403154955795775060339480874422813231268591747570205609821128552126160244548564734698611),
      (22036708220169954520334682889959024616291886880014357421502945966185627765006728187610621433968640670640762302354, 12061349747338192666628295027362753884364212588777592379681755009924257519380527387795799881376927083025453346000),
      (21529892303716494185757285366410098645605258663296791222138751674216634344088028762925895409129309604512069321329, 10107058219570233528603597360181810577125706426688513297403806822072500602021991219969588734617681259256062439096),
      (57263806516627654541366205912657967313567279915046527013347727922025403604818980234653368073812953256353489146859, 0),
      (27822588236978132132549762029114219598632208596700409215302045505772508443434457107276139172238610474888018656449, 0),
      (22310054396074872745343206113905747048571412630986519835182195157797323480799182855158287962568906435643443280896, 63966641483245124661848979286501270715808570755838073169559835447532979050801253383399056917281269922949682389019),
      (22675089025393689232849743314240563482260505589548908971097996351780170014357482170768792056408791511708491734030, 0),
      (66060181931773554500491400099236103943085065930173611772201625999737263311337347116955705561927273401460998835921, 11825728353623490875658480742873885971494004557566260423173826378088767323873997916693301365970998093907687726575),
      (44412531170235782450811505696768499400049046517263806854871122341802226384475607320604016305508945830742551331600, 0),
      (53245450237271017571229520898223574408207775448036284672263955991764273227020286191812044872273650599109219757062, 36157184905764907633356741933581909028467371023762648113428940217664642877978294107025906136937242162001904269096),
      (82339861674417684634382473045121598857572295298971329347008307545564637641097004606656823432049438585526250142392, 40915877276986675435830056013046334284988329035096008669926184296235409025992756346608905853784517894119573955053),
      (92408572932311112338438459674708352013590486925534812365176910473995793472425321244217391608577922828367282285713, 18299570776469796944921515298554678712433656538518364122706619965488236398536229109377061915615866665662495849760),
      (43889277395844831994904194848358982343726325045510748765708640433876847991184167274696709639393870321713442553384, 0),
      (18443908765522341604401264467525312995305348725941661093407351476560795470054079218715998643591838748701571798210, 0),
      (66689047427089622180786503479334235334583269273986524791320827426924109465986174910769874166629608556441983235176, 32995054877608589068936028499056665224246552306716545922299496344994980406088672895175358912434930249294700748226),
      (73150351884393711775317744955109284846847124722163264868170249698625439079596807781131580881500708346033844173366, 94800147138579995603521321575343532605016625345294625830635031041804536705251390487854525654505319774346968674434),
      (58928061275679221709753057300231708927989266250136895799014292052856246731630889514776926933428869581480515093781, 0),
      (39341455926417897414875321979010008163887126929407588580882223547414683845692549456436871658852638606934128001500, 0),
      (22295381797322417210759197677646867516275841360717155461953941517068585021501837448048694148993646239387797869155, 4355670358110674417168661072037791895090147553142033761372926618829166916587285161485786914493135909075758171052),
      (10725798365846022727350429177967760620074552498228421066677508666938101969910992914258293646074292815827878888719, 0),
      (94618081662843605235861671856480995343674396266810344447530791037283486449441791738995790153603576098428350858687, 0),
      (55336076870906123725457940269669451988314970368061818555411237978577501918545379099938553774883497687491862774625, 0),
      (30281338283489214806892260126484425522626416189588660410530825014942165399755888241152568657895764612481489028091, 0),
      (66304653059859885211487793249040810419868646380939577718388763486179811197583381089806073045121749823291369137490, 81025239242895829437177811107752597283109406828086316866857493441639752410915055927391075611425651620185038717170),
      (26026511058969295379155509632774505548505033922886211186746244130951163453374148690766393398578982766554458761091, 0),
      (6114323417332456263972393140363101463154516569585549635308062549459488876313093382791791944515677189557123022111, 0),
      (21208240771678542331179179839797323423294933947673277305397042705054400874175625776958932943504051148680767840370, 43512374326074715828236689012474490799643660638485984549263622780344589812439784454827360485774361151288416114909),
      (44337381264688344492483078142312027757831855502416019938202334410436574838360122353639015271400991467203617667740, 0),
      (16891081794668590095331981120551938357191797041896488822935620202678252609917811617144550737160589301277597180729, 68424274960669576212067481274282829206425736421688360182101567685677087222482105538560825108966868446669373352300),
      (6183915906029673007308506095459502156268108481246435953193294076653400559545391563419005199429654547592129764438, 35496467992634009835705507875805645794986064809012914422800081033069824737830716189510786589106407051036822736476),
      (53282007219311733041803491216316186891276095611500785368650261889502087168359118935157006849563484892942732039754, 65674225908585122849982452454681242555720294756239066010111644475242270611601657853162049718450611230046605162114),
      (66899290987470070598620061757307044099380181927731233663031172088537066517358484720857671544504691194435301345305, 0),
      (31287912052849956483337582968207711758147437624115688693076571373465469373580763482227025428534824496148177031226, 0),
      (82519848055828956287125043645029340118629307435672258928461256017010694426892868244693761011295221739993096895238, 27931218139628742333282530742186163426335749416364045383976409836781269682438972883985261745430825782560367078343),
      (87707545325853538313022427653416790265638336081784323872876040681774298651094724901792614374237992823536098732288, 33369589446304350477897826834758924338509539841150584762799994898217455390569014222235074426181385523454394204958),
      (66575022021996977924323079018333291702390669988928752624943266652393117267725338319783706695331998135244883072923, 0),
      (80959256976791595331838280692412521987383044823067940569118666583765385637052431841142173993723513727568138854424, 0),
      (80080225399555386642795487895014045263786379574907890036930273037172283399188539448693247896907585345093201509855, 40147380107062456301506560756915693134468520841078386750275072334107070743792540548303579374717536160231207550685),
      (61285180845622351932461977977215436307407061447625976833139272795549212608238997339652118028771506668373278555355, 0),
      (41487644077871732431809787270615366804512985559475802359942955419910548854020029461588134524523980753497567235679, 90065010413388810810877864263831093430013538591503184765636196385044932673611821074648153109534587755128288513656),
      (20476393632842221858556031726902372310527168288655609137701620481814645037184696435228366993957748623899365251392, 88388364961624248054870229971796174726759130788345143061636324663347159300050230690915519227825818347340539614166),
      (89203827411257848536888075584886717095819532654957374685382833032076920067181525629632704870746603511852559136543, 0),
      (35582908349658198598195946112871372043345869140424072030497073406160186370530509874839580327937161034913390209412, 0),
      (66407584930684236846493499603041227717325580161087774379337601909522291553559573961257217975568725675388625794966, 0),
      (19492213085530010666224495198348290792205789574525921486079291979074762400423021295782635676344419313807242634148, 0),
      (28234735742711706063749857946721994880110329379824144069279173098268499925301196698567414475663487853898731070451, 0),
      (13145307001939613612229897731698644818801285429508661028247944668423472590723658452421196945912961928260426723154, 0),
      (26081497810862529696978330343489727896000551423382198423833730989201548648942208999783023309323213729862584358353, 0),
      (41210002115535781632402129074137304675532907223644150440030373114517045836566326466593619434349157490672335395537, 10562638653174498321895214671693421236420415285251769680552413497465877285745017836080081541987396573010054685682),
      (83679447714432076221617543986209401466435231746722247322794825514964993057968831012154538711084219599725240093686, 71242147683616899957131653140153358783288929235491420349397009638060682798873295970500236385748337392311437000607),
      (28947408237875583651764023053749913531315447186127097585108269846391974982719437563061802260965739834409023822524, 6168562345025874550950445840575526441981297176004842635367436401403028871814907958541677545662175567032511585444),
      (60057654522928001777035623041173278067859480034261615347010771392645052316287074395312976749353313017936479934581, 0),
      (76683443370362925210354305086689492259147271610513577880911699665599426160411281784719995602583438160252021320643, 0),
      (27153938840263752349563849937922719503403121789999558656284165244065092597519848463334184335159093070813932053634, 25769747159137619069532453941089671641491789443643313774234683005498841563672152906081628608737952091410919193688),
      (16867691662035637929844094681505672623373630759022192264349185011979385704007832913712516559071572242561026938978, 72123840465091595896748828634537244733504917777024910584888906806277860894040248701706076719558602894705303117714),
      (1943324241080284471237340634566933368659840222483627903618038987278536767803314075705907137006229877314109873738, 77570593967785219439590904778616173021610409022874460461356830465397948698983445840129439899886593026699052551450),
      (72157611242513465717880219736445889170872469120713421123858575587869561071514933483176355471714218239640517500599, 0),
      (13548691883686508415678386607210214465850065425306579066624116935026121860122951078562075365301049133644814452075, 0),
      (14252415394566815612592576719906542782668535395899331036493218141853663725015529338259269550187922484285851103760, 0),
      (46031714498628133388214103091579733764071158526484976211683278620917887190679656446542719270656958335603562220537, 34581534702533370025604658118723830991165479789215862719138102491316755906294037785081904162002434475856736544766),
      (78013088099613717999649299495943050822577253941615314054682817786828250705528315610218119371894503509677359605430, 12129394752194655768513462649024099179003465234040678513075564954249518929859724790511741357609522456194491543835),
      (66720592641122793416548655108137988016963535678800073211508480808988303055114694691704662448361674787006198351195, 0),
      (54041700704039856899458916016439387399435377424466258109384696212747630988624332698415657067953560122982063544999, 0),
      (8629627872142235334707095279515238893817397942976897141544197022250960090154119988828197694754713537479274298805, 0),
      (37279055068767654008945020209799135349109127908845225325838531181577272164086270064412323522336785081836662812810, 0),
      (27655817627280892256907981195913486789787466007778533769335724103285844103060407197444923768717689121246782056358, 1189154024684621145273268495482773042832585763351812540769388549308583725403628941526893487630235937013879143670),
      (59820321375089829583268389559920978944485913530310772645824359465616781292927809570345482025733388318266741133310, 31849246743011362734304097431757650984266418715461567650125003670380660432354526308869924900335296416546874511132),
      (32367664241650049548542681003389045119740634771701515397535701818801048346319122184250058257592027255405060511094, 0),
      (76438612328392235093300444314187353790393021287535665242305555256270189142605644876665717424238715030109106005488, 11373563752616179711041050691733728393140288506495861407199475375743831695515442500258040295099359301480009136362),
      (36310444201035021788265953035265047870190117129280414719095674696761546032718107727749325168121841423014951339703, 0),
      (51481459688503889519288900168097138676516757169354243880286027789143270535087962788789638827010923107863865841990, 0),
      (35589704346364927933163829063621312315099478580055345689581725632274752055197996749280621639345269923915021337224, 0),
      (26271734200887709102870931191712288403926100880677983621902652233083760199255112398678086307145327044694293350558, 0),
      (46062466407228965397499729565291211791756332883017435979943639090612034086642991294830256073761560532958827412039, 0),
      (12072201474792929312577593761802567862224251996264283239278427556144664743250216966472104755785389581441554266659, 13020388371425487278290689411155111375697721183211628628571986910657769407624709783589208741744547799486823405436),
      (18417847590630145313701190698830181212668507231121457894444847434143817754671541589900096867785942642723571723008, 0),
      (48696065969732882427422229927839385131997595852836766992538317603026699948332385280588103198300750264670759311089, 0),
      (37765287702569754576764271900199616694713150296495103867402635763085850942046699362061359331247360917446514298832, 72158583599185763844005554058707009369516084872383502661349984793618449406351492460720977207935796189861764983243),
      (59646684378664761771997953539033293054095608026297388416021916884923010590770214540098685587361302727528810199527, 0),
      (8001211914017016370052566807215391464344934186519785260202197745118217474079612996999553384933015261456942585388, 32174357989715552663575589058875472523825835916670296505024148160857620819989402566785879932762061628915302001040),
      (56668254993032390024096915244030508797468247484201739304402757795816563747217594138524100753430019184302189478788, 68333569869582276509903424233806174413148855216163681566916244376569261102889731885290825781132982589167168100631),
      (51887563527743105661882397894190892641066399354919894755814962279107258255829037841986176370631205263043191792343, 0),
      (46068177417795720591804631842578199723534046898349703035005406334115892006786236265812411818957101499362411861782, 0),
      (1962302302874078185829121770004091340567585764882120233698676671282396434545786222704929782347066933386399515059, 29721442738808470951308177457920522615814646013412759516464398573362268042333787856993857624696483802870384543160),
      (3699077295503122477686574891802959763578059564796259067007430932387657042211908774121672455967372725002343857493, 39147257266346271117513606514708548986711967505212142158465860670662484099178254232262005077057483675465642599847),
      (16875554372576408673808102980060754790978088450773349036357662919753211660883564986058740019186338405203206213250, 55023285709076221615437981470503789124783350551031710668088145999377675519364971181957174760450875406528160718786),
      (60231905760460915926222919732421775567774052993392300483447652747320755654138950196038837676227576407953322851449, 0),
      (21618619170744964915761591673143461114531288225817618318367108050936183269700040806846820925429983263612037442700, 0),
      (51175486062807167560577162885002868562352881253355016304909834709854742096763473295107269369693738265940187965251, 0),
      (60928802361095306510164356983174514896541971384271840745884012676899517090823364570497237686574153543638195549254, 0),
      (15652891676079102114986151881499659320421819505560503914955483304312315521817017106444954946238401374229585925272, 22718367311168396541744286787374984943579645403596666461556305938361454809268500920257756416855992039703307758425),
      (42013011001764892503235807565448445996115152347254099260133400032509749421841642237093527113601444513523853866196, 33020951402648383776860124235066920726510113119893660039483490758333972652413382504897497139924203910941136614264),
      (30294180165205346330705135086441225341671210980493448852313824071298187505797767919070627092513450548453554634927, 0),
      (63770011777877711672863321216136586079975363639350155824560983722212209463965964834858478555180403052386029940725, 36606159896987381485603265842663842078438118919531022383469250703516705929478906216106081555324361195657312581226),
      (58501539510062629662123899086005635641347473695346076751096755171495460037613386833722196962148300935021695878040, 7939908661989870779980161996055363620016935603071414652941566272015328040324245247299080543190565664346759198066),
      (77596157864176699942552835003937567707614823183952039884673180775267965084768266712017964214625115954207832988996, 64416854174996269727742573223786803302404844542097866943161245901211106055400181628904113786953744895839151854148),
      (90151183219977773605935565583235431464159828023916105609145932705366566423047325638630056132922323233946810036715, 89540314453368390926245058276758589204306826691268001904991263813477892183948755010405699830306155853818128080771),
      (20733915454305620735030511763890821865219938650346495718358574671856231026380405061861908922067718067422141127314, 0),
      (92760734496800586821635685501079130576242542903490577316405087055271241969553119158829360700477038184719202955202, 0),
      (12850821566179849182735709794047082195149207014343088316964612501443871276655946791532743495666137802980558935166, 21947734142465397501602767776338181603672432786481973034098400826910332969857363801076731256034258422017301731633),
      (36692459322096553561793969875914978846410770917670458924803729322998226662054105837318184702868457459137170307219, 53538515656341626778143361720802849516375395425149766981756386200168359571944357665609374193625888465210430212179),
      (69473142937706627501672932801863636651557349042404360994038266831943074993882651688899676643262751856275141328653, 0),
      (50467671980727295009399836950376799940434262946485261044727083965657600374406317051571612259627153848144217744039, 83575802439630181209822273272735253033456507226359299374185553323531255723981737400472629613651277194752340435215),
      (87010582437691759476974034770560114937490373376903608983999191418605385000291621366497939531611625787204992996360, 0),
      (74407863113001850711335399313872920251414840343587714086941091656449723748971843888309868579192325155664212789931, 10148429284844534061752245664856200012368336794297338750872361936944570868368511205323160430096744159583621447851),
      (89917167429391877275689844106861138378019096866141331398648241551296334080532698048411998259781360343931670817904, 0),
      (76895096891442321253102354957192564133846445836443779824169559404434923985755639868269029807551613512120847562424, 62422596504155160107112062572679106559619155164345563104057837883524812991331634302161965795494861421101763551802),
      (40233587766500758309603004868964760912486016284342759987330273396026929130896306279079084291026531253404404025662, 0),
      (55520914400013905451113680982792132363699877618435783482875957868642553810865448441130141993427991852063188973059, 64132705124905425340744657519387706453356749649336290740647023128498795211720896770808703541755753541186594615744),
      (10656119143226290582057400638221972159124683774222080154401076136105056420841197954577295804466250139111767804080, 40004221449820218487227401148836925610535491426664928433629997482081418110251485851788902451379891370319329945693),
      (31039801780901370690422402473626895000938234946920675524958484829031570352059224331174261675275998410086065845903, 58879865076842356058820760168464357757444318280783606671749083707638211679592896408231866220079987533497883008142),
      (10057739141073586729331350434909217674553215132613419880552601148703041104505207960782915863977518830452775896168, 0),
      (10526513882483001472926667188967390841946274358069563162267001015150575258581701728238713429000855787856137261407, 0),
      (31240085914612979833359094219417295793137805607018973619651548144921100308274026302043010681379818748977945774163, 0),
      (93815180809963902014528576394055500377135828444687357370104111227145550783614893580528820762566672022577170526367, 0),
      (18243281739101097065570709999994516314662108121268605373112773143534692687597683262683299106436044074991510580420, 44531253128083956869357455779814686153639731057566969033564740214520012049512373310842673273163076542673671422994),
      (90672244792739977095825022826413063229318282028165949991429012276521026882667301436685987142340259047199012202689, 0),
      (15774907994866683100478548747132988132747878909828958033337051448218211445652211284609467601958140774510935410257, 20880043333189529513141709113771630395214337647685725187776349861473791914473903051309207381214860822586849254993),
      (59837082086334619409323011659852043540448696523900748623627512260836670178698880834528519606796874917486683825592, 38999817507218873440754958889560756074218109224921085012530168818368528260036481411520126009767381910184995747911),
      (38347611660899173308841082966845996902498215170479788621324344820942020403835755275150052231617293796160370492547, 0),
      (94261842686470262200607808735087459946187553691246104945986302799505540956538175774669734820463996481263884471457, 0),
      (93049764956136801586255993511941355841205189098846731157092660423235781137797498369802724248977420056605259810695, 0),
      (63094510862292669140687388666911328682978537026422044664726672971405070831819411930222999171309234203303376121431, 54783092617202863870952995348510108016658161782642636355614530054831516655839970025798436099834470396721844411955),
      (34746403658815637810961040703256810640030762868576204943858365890078988394559309901988621559097742094116845495492, 37792494149382091745239046106404466105559455288319609591440961707776137642798817359655429439597199956366582405980),
      (68229654736503987624374129642323137458635937704055620262739894932949533483256989635071919508903545404379169960708, 0),
      (75156750669480502852291378987372524346827410892054140782484576364446692538909657785038693180227525027522502278802, 68182827818554824112171301154282630721799910781559757414055955306656228316199136030695551425490409884538056294719),
      (35099304560072559520614963608478963211450567901825386767081490981557922594505488199999466481981284349935051989345, 85411499803108684698974394036718690447186244378086324676672171387999587268324693006443866141356700621123099493433),
      (24814227313597725377184775591140012012724028693148815444885492465798990896415411988968921225148789959369419661465, 0),
      (12335918131669183514830143462047776285270705808703567002704879403304620792067935690410300199475302615339715736153, 0),
      (53162107201525905419945155036693192780792710184262839288367786017424806545575160091554984670803231786144150699438, 0),
      (2048003864014129727452629858836241225841698085813090845433036619857398085463081370413073219498390059852805343566, 0),
      (15057338465325794075508870422163172784133594695035678774983378312547227989970171199795499409018413598595930513146, 0),
      (85290410827584191503366474473392159798778842279892956333973439124298224953058812988759671183074288332082236578152, 44470614331445044628482003849264498148691055336197920497279333395486573186456721792878793232591268934615648499785),
      (85525393266639797000311662253940478499640903902681474402146521556905459970332673466975813208248552293350505379191, 0),
      (46985184296219616187601760360686311136018077131717943986882019653414885344399543078541772387820910722025105326806, 0),
      (64600674474973372029909953837515750189711694959132138931468321015199193741013493740807683156849303694819898714801, 39393911659344009352971716184335661024499811178888168342489593568639620617841031795926750048012366347058302545612),
      (66329748442835405826355475690100903275435440769770935245902845174824088665052346202051461246673991969611930268182, 23136567102818082929558372762128341477508977334597389739331105094645896440872511461393480914421859265974302919728),
      (47975214723973045250688626452093594284061012244201668460991860635945528733947649305087653837959001070957459541597, 0),
      (52610533638724384073254068916527192631160280567837103699800433217123608238692596005582048481256161365600764200269, 0),
      (11908169305640936972531615322046503721889616293334008048990094291649308676748097833283099681396727613690867613254, 56947679588433188598793665692529056927638901526922118887720378983664887071166344761003242224829382187198006302920),
      (95429557802940030797977315352222196498255421662878665160849963470972756245785172456702703083660639429423589812138, 0),
      (3977243871817473582835882758532345057726677313394175279242945780920702179925841948224152202764600518771911028357, 61248941017289529044407484566219129694621739165134612828493172089981627625970817435624539576424211745841492254433),
      (37929329297297108012899948685235830126829067485268492451377711882047472673805885701626514283504110489506999688722, 75369871895316732323382104569107671389160915200172951238796476954397825316111779939800433746233191209348881186058),
      (40150264378744112413221005317187753458054832221326053342576346575952261794995297846297285751829183963160435673202, 0),
      (48711096733742479484617801451676890952688728478195279829573351935099365373116884098909451961444407737342628531776, 38209837329542758486056756774437757145877837885370517656052031982535801245023913862021556908457486245880644208722),
      (56599757173444402839854480259998962136495818202249277566737193438560020154700148062097274412302098411197878774532, 16638644850408873571080401664923369904205560387162860936928567368801312592644138758942504882220514634142332690503),
      (28414440366305833008507146689329611162521229756384323549037879473215800749442740894799600418695414431758566776166, 72309649270774951833127724450802314104673549285560132312363580371923543766079421814578531856529761645554364036985),
      (47163488972123775044310206984023985313892713263574491340892834305133863931284975507528504623625128781128742687453, 0),
      (88777747001605175349614991391306135907663124226476189830836721061108412046724252703637747200295643255763132100907, 24958743435685563646080567460093244844677523073303349136479450142626778002014940809875376913527073604718086010599),
      (87637118485484083357386154861207154137486281608804742471276354638110821478005136051954137331072350145233600304594, 0),
      (15114343514845896366435525177592585440194864623689574382031284392693017020576071868885544334283585333444977645468, 0),
      (22891939862962551376391175903907844196240518081585415015384092953099112129397825950872890390796739850985803531388, 52733461520609604070247505639804393037782903716466928224950928305996652216335595684660315087070453428008800959955),
      (15396204405287512886896351724749631867818824208826979051114650788088190490779584070215605260229551641512200402733, 48371334613150937644266743960622692746405942272671855034759349236901444814973520945548998323262000350027136913649),
      (66668266523571162740738275422666994237975323704040450562412189537256490640882813818839244727221144164911086306037, 0),
      (7737407377620020923219746260017554840839758932150817989869132095335909668004593380192493681935278563440560142376, 4724916716818098250506763912876660490366329141281958897288634487406872625953868211098953708963619703586709027142),
      (40820940491423128730637390766378683243352296235655542770955995512228546166373698458468355566834282542094247590941, 0),
      (52916840555218919260416495533575408098714034196469708991746557308335874852684813098393098643552162812025480411284, 0),
      (3473021402624317801469857494196285516572225744980321547448833293193756821930335439693672583918275173534597405906, 85212001394833818964471987288497170523467146755391248917311372646860220920738539215864733988651989815146144856246),
      (14258922438908109493575864867660999510196247121979288551574131173241775510700051547105757092729651434809579760550, 0),
      (45873693592688870834299889088943900881901799193730953875443865486103301735093627504866060023058755577139077783604, 89981867248993862593419017137900922683521780800632911852645292775983138750290643554809144909161820964407398922691),
      (36798787280280616243959177203528863604054028281714456847084893178502859581630061233677163375714635644911884245487, 58063620798210240667075485957148829183576562005162379782769007255995623593127148016763575802520444222041103644530),
      (17051115097092257512367332129560302984604412446351745389633718657904483225388021343166613308879296858559958844204, 0),
      (47707257760025060085821627185608018247326865231848993962457044524485445171379309953233732547436818160015262277636, 0),
      (9458522342604235270084681187233118235069229690857451048588681038475879685609205138636840643881581806734123661659, 0),
      (87785595711462374448891549669157932905628454588399320793154475004783717811625086550365301397757929590852062138709, 60568983277794690523441293481024036988137087370850045888824639132897352635433790224635847166349812200322167469455),
      (27151668212141598286638477747051175780257141497423055737343256885623339922215745665342124218349025121573492423755, 6843837302371644970445802054933890053724163481640867868455235607880540795142631296731929245040082111429980876050),
      (41630492533113369013919149771703922704843763481435795025494310231800628380458803791010477899182120218238002527484, 81944618423892547101037819630457110335031952050735236731426424021800638856410954753677284431179836022320986937287),
      (66376986379984796306586201241173424296415274890930403090895643116155325941632685931035443478012547295831317963308, 0),
      (45221817760450439156283505494024786582012647923277790634137272154864794995260116050948623475762554274185734935661, 63986131460512735005438429696993894805659940536337001947147214934637221579405918094922661052495601425836388648058),
      (15744864544810296778248674759764346233259503229964424750895335243196999431996870555815456390164769514109102014369, 0),
      (93386140792884367236717835398270341082028767063253170005937498590871315299220076655593658741785221699944149843472, 72541995929106883904507019827144829199796700934270680640908795260851541846478703247682317103496211696329816590422),
      (43508886404709418011091751527562947646475331517188234788886191595300316242447507848330287659405406851993542344191, 0),
      (24491506397704113058850637448173689661424062044339520463091625858380264949159958346650063856793384306938087952117, 33442596962885721743705309328067729548404094522718302811667146108085376131845583476806577116020291067329243917989),
      (47541975187387168585109517376177629277746350495026224978647253071583197530798121349423757451099752111536406014602, 75168886317282382874032111513097422009466249658600572246256688219106199581459226263674625254286127269113305152736),
      (2757785306775908853586869450627999102256090792785263969639302876894306325632667691877593585557835635975595719961, 0),
      (27044671993086927998992132249663345080518313673100518795526341091349742469405596885048945277600789526934371225535, 0),
      (30532876980321449770465050129601835185870282032135991784427187408353382592076630517323820963971068659093128671546, 0),
      (61465201120181292534132690017157615370435808237590634059365943685951771339571854179131140922913711705984301124854, 63975007890075287364323416707803624190816436243189304661342465286846058881177398482912713029922600223653848467117),
      (26092298786908464172783638059973159887061205334756263983597132315459955560314090504564498676573118969680152797494, 0),
      (40963414311796041512001460385149762582252257197275583894392695150366360359586335284470262024336897534699095094820, 51450527692465092872145925959822632840435181735032983484051270653039616197433244375833398476015549917454552850376),
      (39528185637533316062528319841074599040528638507551051025546110994631696700336873652212008339238941691927540843283, 0),
      (24203400822555615176423867408672503946200670877903498192258706992728121016468148511811650211947419940939000239310, 5525726562613363017813019297765376752073427188299545478711870587055699953272842803659108744851831969471967214568),
      (79246876482703965820102878995000282205107331745930691662542958674883196312452373608646189725913945848416945322761, 49830406997987148566071665112548766980623822319732457539918740628564728016942856737439958912309540327898491378758),
      (85163147729925928672775063955569917758967095974417839314036796728904519058784519979623396234458723820042094091470, 44646722822567992401180289486009913922546327597974115271209095638546527609628058668598499617693518650723180211041),
      (81213726167285395813122451737410504010052851387170668032992515772762208673992218481913405047570859118946487312133, 0),
      (40917586500337245180613133816609028849707794657741362445642306202222988701153923146222938656197388674556869473220, 63506178040788228925413947933956093164458917282733178987859521656840025078132760103289239001260087596705803890409),
      (79676547966351727661260308412055598298943095507203670849998327622621810361201651298841785571668720118165523181812, 0),
      (87777964252436273473181782651217705101015440814859541038902547964367467509229402905438094620602837409308008539000, 0),
      (45403718474582467864204173516098971815955459173601511888664109820015674174524016803034309490963385789345679763699, 2620101041179504143183843263647538113649557604198402451026419409011739421630899109337116413346999261577746977677),
      (53802568034386023430557401596220092179196641296456611372725069565463575803179408269165568549163730124241370762429, 7117610924006179697350959001108726444604273411116943201872445790680854758426376426724037753345357352634338391083),
      (31317581421481537936147034717371475509804070977612646198166960327194415034398325583332294651379927805474926666075, 33066659046915948128325378247047359833573252742224032046113890306007134335408753945676233326002458829467168175650),
      (80223722182120755400445540780330754510128423798680546139056411820317292442281061897159916582573211406092911674626, 0),
      (46192395694379038429297581759923944782388047002934196521257490569195067357214437506468929477067956351337147534416, 69111820044392231562113228277531333711155320099629907645420923818845759155258301118147674652450893673128095354477),
      (53694508285302915790869571460390216142342261406224709238887036878189563728794104596254895721941835833959552899, 0),
      (44167778798586565428319538803583451379249554913637081213921134134005784762177976005379045975147218872371910734246, 0),
      (27684645295664565561820209227543854188430886457138205278012666890660233765363591999999595041620884378409801021506, 0),
      (21342278276580147110740911102016477697685403807984535111068682774223304890019837136898816467690511001159642157744, 92170885328829822864240549161953053226074510983185045325978606790407341822843538791199783066520633407306764394017),
      (24413206254644212322479864038100415413257159052492548408503426604010725544581520445300412208823806850545024843454, 0),
      (88424197652678808556172018677388383255621457234423070423379959030738441736223692705610643248900147756799804003418, 51388131711407041139833680463348457606727674020900009596384606776233442825038314735083636830479843956945339760184),
      (42114759722029212727955039398114278013045335052892488432183738979243531595854814932719375293444406939761759599825, 14345214360961977818682760492490919389891746305871165175458429503947829006712123380844805954337440447273665037394),
      (73927162264887112656597938946703398054761046144939030822135675748487927596572987468698222148532475753026255939613, 22280161742021377354067937427337490734017888391961176840646212755053963758287305062688176663374106431220951754404),
      (48040744535993395954766814898846431374771294403470812870631961772252235560734129974305117611400929901808206360184, 0),
      (44741925563036298838314705102124668590516800180855064300335476045192228164731993644304033871572162717031889186757, 71937376115650094968087997134354151314073736862978658256177589710534286728426674734202752388622201498107562642107),
      (72707099386785738712461457361806628300139728153307236010704792263964805488805407140685465711832946671977907028087, 67223321955882071730132560815698107024396935237455187856198171794580706597400785937403481426829442050035491784301),
      (59831159024589892066643316996056715356173296231834891916812591254245225879155818921639537503665677364190589215914, 0),
      (59838443593498331754379107149060997097926616565568250082016729675345994676840285108866932363077611296331982321901, 0),
      (30140195883910543671981172138727674066072821193496992277311090491808763268274380857726320528682993285673023260132, 62306300283797965436195944604563026537159788691261557032876651954872515400977734898862509825385424348384783344465),
      (35751623439645930838355173213131267573284764210927728465519663527883283170093369129255196807912814110930070004532, 0),
      (25159772947267136500026733440422250106294801388308438759044959796839414286319818298978064711846223195291559187942, 0),
      (23148955453013602593256121807492292146878082319405775212296098377414748435108317363241799437577598817658628354060, 65236839789965760378425976701630184055858163891369308697992234189445737495570323976740986185766651241041965903949),
      (75539524887502208457812668054019824309125360649223747151473630552151573198272543636067282540864599443862483321489, 41780784656941393649750282770518269918707387446891061540061558412877000234174432621080015091607095736591967251738),
      (44742560269825092018054187359702140109524954735692018696363338747793795261334175424318085525785126055773939540495, 0),
      (36192389710638722919293127265476267464166948302234910857694523603111342673710122960847340327328495908274525165000, 0),
      (52950749384410388412860526502090666366616128994790903339015695450301767403383368695981498606117999427213606763992, 0),
      (14413116661886584748218454065791720164820422833183854431763512671363312085120552582865976911481809658888890409738, 4368159619584353271698488261194031399981844820394010281320257034948006192268250840123882119209943065140089341112),
      (34660895667898783557661703231967687670246967508425096199233827862583435559794158646831469943691723741767030636882, 34330230401121567846858424580422312512016362491346856174784875902099596653928781899244254001600062722339979224112),
      (63225892996521234822489307312352855697228868724824504689605192338877071906392447016699857860215934097353222120753, 0),
      (50749140063314898635641078306315087076285296147430452935890420161516881055903515013065193122172583626420514259762, 74545388592063924481558906063407002983570927358322374246723370131753368170633601224433379019091763117722940629507),
      (1038906618814385074181007827131899109781435944481163749547275838227873607436118295240660658542214336310314725726, 45973172786380353733083004423601714797557747227073736442347988396150721347953130629025848526663988173119982085671),
      (55426683319432718951538055927044370057099181554804965640556189606411152998170242093377424266311441421286544055945, 0),
      (4783222104130282830084060273214900960425163004232050909941914850013130394285425879977747789465984531107335479089, 0),
      (58731549271656887796514580411019443717566593909197963275153633433247806707199063559637145774313403643150992798778, 0),
      (68731851338839144292960683496262112897981110901450267891761187245158397535258322195378265966484272057205300744407, 0),
      (43424629701275541538179693665377638292058725382692915291433117639868759360108040868727677370228005889233045794119, 0),
      (2865162961588523452144432775357383622843719221330669833033689363857955032535662294341898191918701417110509880284, 63406971719401674246785987784099337612157303573589092471683374885131922525830343087233505976781277194473557554565),
      (648639891048842484880349491996754703926581705284946050514953859062264052246590058115362855847221756471340631321, 0),
      (93462248504102489262091292471219511783361498388885815201398403273024486061305391328815592885373428585835770715294, 57747011054021839417204506189786442541488822140413447879087976191770577149624513276968282321476237743309974669978),
      (51010249120273525139700482629858021825919427329416738480902367725084977869765837933099640972576752728047286428088, 0),
      (87637719084338360120019626254946074384631411306065685326075817581728865018961581343713552397471005975899850480803, 0),
      (28692444995637357785756398403309885660353315247958815711269289215204521977890554979039612943302116499212747023976, 62767604958046796863271905381475429461635311671211379040693074026031623174881121138668454458545142265600085036501),
      (92221442344552594026408456108740772382213968015798519406531392171915338199889137791286397015960205493591704944537, 0),
      (82470663569673472382504421322065729056936963951029436501332346511992408668378841022800831141825375572414124956301, 0),
      (93041646860050126276999307380177120845533512970320298907348421612834659104686056410203785123136138392989003608818, 0),
      (25896321389041576025101506929786343226901656229406995120627635265977565207183537415315866192806072746373674437433, 86884827473849051470027788293063473109143591509691491603847034529011692993354303103350305053830990932883025173393),
      (50500241361858182834553714473239688004095726358779628747236916988804541526848071546865488660360789000258130358705, 47587444063497104553146124334336256210288116523462295547781090216745896127644722059093905425199769791807777129718),
      (69348877445670610758745405612784275831156156789277033071753127366048138780348989732734368946187076479967097476517, 0),
      (66366099473949841100303044496032069206970916870852856598014511474610957798478952208396208356806575019782276685516, 0),
      (93919120434767383471150335922714037395423718368555924673625265042522173529454963565197045435573894017902517628818, 22835142666499035395294076938910084989105655732183935010346586402294088538834105272403695086094351519357407818702),
      (66520455909340022246459439684376343695585660844000969476833410480574209650837023480026968072047630334148912125605, 0),
      (58387015022335971094702636399072073625347288804526381424097159055044187666289084222120805125084409224583313377241, 15001173271219793723640139191193990693065920478011809762592114612788698314827833056116429854981518375246910603385),
      (88208616636654259306829833559743799807391708850784601910881242481040070308524186435919079591141058465118182461759, 0),
      (30200836395994211298282940151273312914483372763823621374738089039124689782981729877552742987597128130733970721852, 24815139486281188943141219818209028122029898247450024103289470001165770668645644430807775559360736591116531033893),
      (4869320214295127905900051845729582690467345030893698591793355485511597549098726024549388319418580887303995649761, 0),
      (80218301737263274345916330251968631384714524509867841239599675366474692731237919781815956287960176920978338921796, 15616102763959711874986488288184456913021876462488186267051539856753465716067231120849738973523342665773172490573),
      (69278987830343877038329976907221917683811042556185431445304631988721261407817267393472523324045547844142470201090, 0),
      (45933670220178262918735676942537139134643142871737723092451014713134070823709474489348614469405726772682833221119, 66689902726969625259631511970670774704817068545313772041323242298602185963085108624840549642804741907240330009692),
      (58335870056479591487400455857123444081819284440486498253308630435654760921671686551366439075771648089613385809718, 0),
      (49915531967713693968736763613791339784464638949696912902152703632098940807445052928584604198620480448421451981142, 0),
      (44001284967083406754614724570847803898917580386390203566367035158511432767182177265702031660488333287400715238135, 0),
      (18409628215500376864264363616991152802249809846073776581084883800729313619604052842084215689968279483221668549583, 0),
      (14088389872023334161277916125141491000267988862698983168579349144304492316729417301599018525199350298453899738843, 14655673579970413133640545882777739052438105542701293819593067314582789655465614734687447589473382605841251797494),
      (13357823149181572514110400462959006020935193628876075949138130692781090719616919872973827490439100766821879292919, 0),
      (42282190370133767077558782167739908273616589422038245591968173327472087976963560776968871202679850899768173487417, 92166429444542210441261933399647924650058521851159348327456725110042553300014884031157476695222274208660197601255),
      (920375623648336455316570282891740423541101504461120259623177479532294099666863025387865938769166130827154742228, 0),
      (16617199234563968443083375631162068049645605233449978084353403942535145825376449510063372485935367627387890916045, 0),
      (4010502329040888129616695805534701815901564356472962569808821396089878601619093175307812047790080264041595902270, 28052291845156789732385934422533407777965106140006745867681822324526797785687658005525019621128250466824904336227),
      (71947536626555911549847581984435516733466948797823047280716484898801046142547839451856919531690301691862161399193, 0),
      (455901764015163096805124932650671398531402133199699476266712523372985464843604143817953457255907414551291520815, 0),
      (16427977128169928027880923928906401701418484873613625477141604345805689644957398006836053508609333775147754019862, 0),
      (7751806896590792573798507530065219196936747479391669548459021883930212724990352583483604602304990923752422900177, 0),
      (58677782121070850095730294217406662632891876922036174010521121221192917038264997015551561689010703196665751832119, 0),
      (91977353057502422593808534374305232441408456632898744252559559575087580824572691520599574854181753884133661467569, 72466756831258161571461304926604611144995398944885457959583963908472939613133113886535438516924820880257152233913),
      (10225713936559326855123404211223687769707504676535021150369568704941232616532874419568433774216356892676418103434, 35362807369454187605344468130636483337069839752963083097401501861306346116611893688723848297044097643147801916228),
      (19019272146180722574136891994882892444353491746249133805112103796284893019786759624602752990528382314064065264260, 0),
      (40838348817516846539021050964218948094933553447899276505239297691604386528117863742586813965453554225220659124548, 4949221872944130082641263063562735570325440160681342636668323501274718320468419962882913940171100254615726054686),
      (69192890815404545477760864490620158654487641368486607815206228862396676121935776334071620021126947343847274355704, 60306503877160025778864833570038311040204391554310177520483330568828096872804438824036595181549592721579764075233),
      (78412415831751937688559136668540388115879651844499879510253881828165660313486510864264826791528482242755425307007, 59431547759266887983324612832838975180379914198130927856784882699424092055154477597780728317426123158195268398846),
      (60723157297231079226053773354293001561737830358393795128456224378295139010434402245859152801630699592495134799115, 69228100239070569033766395716924750508489527684804291748537858816753661876897382468325846889589495260593005783746),
      (29125692201997542454522758413515533918668722774782732908489873202077397684062389437890700617053055375760384635961, 662093924074847482702266743550254512241187401611447219715939192170518486724348805472841524305898492186804451332),
      (76944354945732281528646391057957685028457571821921965017457773456887633863011719601504851860185086624796674171913, 0),
      (71761784406343763820468723847424488909401991008807619726753892169044646912140037350088902946537191827045705953240, 0),
      (49787352249743615390062865464917825362279968441619524072948506022958124278445278443955448667376277805709191656696, 21548391099822288505939521964950564038729028560507739633720346670665816168002304149421706251425762879731580575886),
      (47550336961973762273236000210712711759117030220537891280524401088191991574965654113529447317736725808530371592205, 52732195536235898508817273170172633023560649356910143154487034519651187496284466683714248653703272659015311383801),
      (65882829225659795617980575155301306940991414919419591080228599988485837245060323842830104669282467213443122648170, 63113766933134241324745294807285229179509205514058790956562456809393547403012857769000227672732356901324864082951),
      (23955718098453343424536593595979093528352777838908566595248018692677565682486191026444103302912998742687103800403, 0),
      (6860349790714614198172690997627905929806571738368961963110391346975909517317297474384345390172967442814013034293, 64125107135144043454483128654706151710810898998472281851839154201816793662151522350532367356624621867413130322175),
      (18885572678153348307499893894933938267849614472500725852250447966159864786364067017309597196557946069474850008401, 46779700588286420833443038699477804641315973168535049319660324054621412169543332564078631956366338522752984114415),
      (45082077780349238019098360656942586122348158827044610404248619240360910156373120564377062725193337406402008917429, 88648204640291691951096503124667702903448385674098860602146070676638841863150572048626504312978621085422271974934),
      (3764790982824208066542676118757101893419102876400063367438603940576243527812527260078102438076225813021646194661, 0),
      (24751672944488695011499071663365789493623920230883385025064335140342318012528412314350916241149061849563650173359, 0),
      (12486716727184591534281994071957674051066046955527666525048911223484481551664811045811913912798599380631290792729, 0),
      (65191200827528188003659300723426913885534110354747014403318922586919243385829645072459837561379122969822827649364, 0),
      (60079877742921452111068089918153308312993987522326011734442076833652448382362900951653294722227068513840511580056, 85960587272431788062373740451112361134348098887362250774705698118879790058733820883051524806751071567844819696228),
      (76663180601174912093325792006487560071966315032368015294782587854508509600028624240029248823653194161526180353598, 0),
      (29309694484180368538965387052000506428734046998119592843797137774529673687492262431412453224357680789033519851155, 0),
      (10731147819226061261870949169467667306419718188392795200676900923881850251771679880568969503169302023544700344589, 0),
      (47843242533045732586025493950682429996453816707182112544698634289515496947074007463101385726608278751160572027955, 0),
      (87243776323666297516324275911738515402975355641683499338940797035116736485993280403957994573142934103360338599089, 35762598676577115320715101015044503215421214420717505944359184836226739556818309967726154121146594439066268179508),
      (12055920063269011043759236292384134443644716430331325745000749740644394243205351092825234325982188693548833080063, 46826038654407974230298437288537852443125360563315169531675006557327599644104937487651405117500774965514214564852),
      (83320951301139077300611624942635690223819899128281269500599116785084669999170231932182755007159575244658898340829, 0),
      (572620757960659866399933303324577014421576091172001829591681130241779755610713636590891887538130036545919773244, 0),
      (3805680337687601276591097165970742722022334357439000976701502777213829314000252717787602716420119111909050330261, 44238323629150087755900610498807776200012006328269878639771447748714484405462705498767246558431037207719906221066),
      (93656621582643897334522380654311848271537916790531541056959169191737263672845247331841551921776303468278508753701, 0),
      (8271683377024084447686729843630203561912556801425543370959148815238842051619905677632948323698874371024236482034, 0),
      (90542738741418196347147818104394847300998436978826345020870392195316522072149888110836089156557527108820685963999, 0),
      (61451133138761705564513929050908603709377006084452294733487221246375886204960908823247542075695162776641447043837, 0),
      (88198627918440947820025798660147304949663870551518208814395059956748590118154004190252892276892490581543141273799, 0),
      (49103141589201107401056014737717066674615209448878405167893225672426593462649049348632800378982289823757043017800, 80012044949664366941298321511525466848552353920861614204569037359417850706200965249534266372042601742647030079595),
      (86418058593313457229595426318439550627862449764908824326178197822053296732849488732673090609729893503489195810759, 0),
      (79716567394347099359375084835401548650980499317654137159716894115361111785466765536826302813708222851263147347189, 0),
      (6237494773897413890047874562257114848108586675206869853316992954782702121288679298735453809907896252613301176379, 41874348406665287638067853062824401681370380479162826457520853748658823431723195169328960788120463004117573674157),
      (2537915593341758150556613401362435127409367482222476227297478684501651287165336333461957619645167297478506195629, 15110441628580846978968884243449581265338047776794291232373263272332287246923506636009767611758828337837874497221),
      (52571664487220872886626824601599996084727318642106229922932650776440775234288525391311719993017790332513132598852, 44602829514511291782511808518741312755948219562446334463041323030320603089921030668805471391091768066414036958514),
      (11740479724985235281746125807235773795277839122674765790607661379638200023483330533231536166297838122026647961968, 27365866320734887270866252679929959526889517763006597713826211339913779981777840469880667542680725909513088774869),
      (92522937417655800705946844780700892331480622338161953518390293560787013556824847870427122806777716434178611307096, 0),
      (42186485191420701775461743542637042800862748808319855680025312842661953879005689848736688627400447639822458467210, 0),
      (10385470518635910753658237215912570409732435603477470934754569229822294098945589220446402350721571530238245845047, 94954187930376038942150365258781757209644904271681209311317651695374199349726555940641892895176888936236144243255),
      (71785980640293508374247778643521612523159759071107676347321319949618936739210040332464063693516145597580740257143, 0),
      (66635381900386950110616572653006654588561365679891144930703917486396500068852829262953198461370811546350881822448, 0),
      (15977759045828694259228975946672915333514150434951053289000121885216551090429208767900430075920240588827040030992, 85079909325963806834435415749530821850957628982238800466399536396352897171367803810230942450790157228094232410680),
      (85386976916656660006313088161946238703058974686985950418937490368959875278522626629544451817798211081655239534004, 84152941890356010473183902005737381714655194121736623366730462044211658819484079437488895804571453241812734484056),
      (9696607645000628741092938917531651459641742133632762897261879630431206173568033383226089094783829157497781916928, 0),
      (5332244906698403131756569791526079360717713177128211920380094574636999603365166198786708937659001990241077004596, 50803725077825797224216453662689489366678815605735849480525371505681626561358012243107171342944706521265805859102),
      (34369877152775824949311240208887195789034063451697502661440389276656537568383511716260512697248218095209003368051, 89834089899277870573587135338138641592160343732065498812942858688822989635607373997571860540412919962322724547550),
      (20548187648230384963231654689170689813107905264266390649383492068527466994693022551629865028185979614163825419360, 0),
      (65815980856931869582732820204734851302032674937048693750650873666265281419581277263819216523125993291416302649564, 33128340772354498594012801592087494468718158486907920983923748683778381365089042026981392991247890724583208305370),
      (90960283241716435673776219272749485020459270455018264279362497925809237427279294736361479028359378580809896267102, 50985324289661027245289117253046197634825826156136554948659314833651479726683834458455214723483816945747271626987),
      (88274817793954971964551442583559478381590184721775635738568225326809958896780812756254077639588248712988293258605, 0),
      (85185787551895671935275120806788733577286520004554828229224853545982269760444481077194406065386380008413750463, 86860059460907837486447446106173309332186394271051340772827277466121762028208905996135617109749237483417809968624),
      (42085488176592921114530951931639660213715813417690136185276838038447532776694307426263324112751971395520642998418, 0),
      (63998508132389346102982399323664451631363370995157687262831360642577177096241114831240443235851959473435514359234, 54429765735288800302806380743069732066447169928046180542571991214123711216367015508639481785695299775718984963358),
      (84740279732555052261699837887573439208231447659096176442746276822504409009684662738430955732308516461807048974739, 26202821533431754807195912585921077011527920163233243022891309189866731758760998998101081079618880614223362388979),
      (70840670907300489513289837184692830171380348820795511128515376643254134087491722910590938280407031520680853346038, 43427580705946337343699189673638603026450668164280830724619352946109986355527441986753200838563050366888335986389),
      (89705856161053601687840350459934066072224441642370129256913034632779519797812423765894822128403252512091399879133, 11119726111985068444975701565837577255245736279170579626457916795347847304036724915498236051501475856802486247626),
      (94755002806861551796457278286405705906027688716330694185355980128094603363891057669647688483848590544839698226624, 9223019713517927591918938729957507578942978107359250054065450192035623191914187007824055862498035860323907671083),
      (35069046134668913580398411187177909587047292402221188862841748022976208247781858733347016830900229812991782717819, 0),
      (25086825264832550918379934963754006036139953759825800399011096891755541544620598616774269991599590363970842183439, 84156354804990429256234415855381529753657152358516304005273047971364724328976024557617612028823771375308606192480),
      (89989002838451958653055917578996941378285244679258810253767745599555945219444439318788159671320606706637159643642, 55456082779925650558009492739495271199992995740394239076477963754237801943956552640881405870705955792262912403645),
      (50775596498443958500978659770825899893289540161443414064258091993458705755864626358059118028324820075189157994080, 57559890167795286947283034481838186734363202486220376938788920208212849309308415356281328044235372809140650764140),
      (22947845194864539192610163306403915357443525921149183599857768639716792471358783177402217474072602209296190919594, 75620392158087819949597535319734713211454791265882833297618891555936676957867443424788402140345093122456363365257),
      (92576675066468295336011101423453301993369859627407840391392430670015478023637365632407346446591458678982719092016, 0),
      (6907105822267900848279404831463427671813356039020120071335717638017877100582831457363067476070416306289989641264, 0),
      (17070479680253109093371053054131405181933890541180525494669254085056994023262003991104119534494203635639409742275, 0),
      (31848746927761474310908627242063921389794396930943772396875203067541202575122755615269771606943809484630708684980, 74373892437738053245100742200142947558270539596376031277755757656169746299965998028830285938637305356197253358858),
      (19391936823852193190330779499618105901961552230371967625161122325596226078242560427094464573970671532402421169565, 70040892385379575677824444896138801385112682731802059639206829493372392655323540704483813234877784095154819541052),
      (90235579956989503042566705304153720491585420151580085454932204560220002671184426242106287968031931758365305145762, 10437812957437989687392433850940269353676529641555685231281384218668991539023351214941357690268295214312537441115),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3905882319245789677968338961726814899057590774820715155192889264170639572458833909055070113577826696814298234936017 : Nat.Prime 3905882319245789677968338961726814899057590774820715155192889264170639572458833909055070113577826696814298234936017 :=
  prime_of_curve_certificate_with_inverses (q := 3244088305021419998312573888477421012506304630249763417936119119616373078332810899105299799062144861826280389441)
    (by decide +kernel) prime3244088305021419998312573888477421012506304630249763417936119119616373078332810899105299799062144861826280389441 (by decide +kernel)
    1382586583360011418472175768871359227045713545544155686109013563996887412871144650249696736221667494615878043347423 3172070017239978293566549317990062817676376109383962146114832941901904010943859122062866135766823710261371133661188
    423962933529469693249500622512959758543189870506858773385182533784134119418200343882970728879034092373750761432015 1972052690543462781595621880667358121399021614802260417707133873483547272411038163256931310666565916490503390936029
    [
      (3760562920614808398609039573473896044527899474184119785211931818449728163470695059033332012443765276142673494967381, 0),
      (971801297973917677116134762171460239794521244034663055656102254389879617401792759947560275084993260809878229829209, 0),
      (3085977407595950471488243605205710676879871845766746602151742836259008393644461135094544146419141897320684925057887, 0),
      (3869561167290109710523003211320637925806342279714231575874929434984707103027094151712844368553761287456305214971204, 0),
      (1179043070697198537489421763198522680346315695095889704886868664056232619271479177552474233141378733181196628553706, 0),
      (1476092550901663091743013618954870626210605770931857929412041862603039782133556088826060513810907882135538756680646, 0),
      (98273079990946922700357595356899528255936440410886428961528612267974029541688019138245871330760057232461850017497, 1248402033302666563863573033648242609735815470133452032861649725599233816292868092262176391642683876596547485888399),
      (2993198963437777121098836898722563580865627067185913836102984607370945416310957099287778664420561965247664554962048, 0),
      (2876933530040477256085489790565374364214760425155836320519022038049973837350731767805616196008756496521026518899885, 1323456365910687364361945690288964502920175205538310549972191817519581513490949916810339436237228432276624423527462),
      (3770581356327250262309601463965815231460400603589719128505960680145703680275132190082581512666088207087050655009798, 643047924478355416137152636120157901492021060608864856681255919979786383970585106635172536674936890529933267329188),
      (1149332837970397758129315411449586756145276450738104606975096026910226550990333877223555248385828698591903681413680, 0),
      (2811057014130726632912765485914690985767401515075054757502784219786805464550477949836531749580511855094132730433600, 1909646314502903146034688913429875535759084995966834368561941020762104130661186537726313852769698329532309966235831),
      (2224638960331258237753233937031375440150749518735747922844983257715925639371230461158383154752774688975955572752016, 2880358240039032648482275019441708173791596248323778647788644720811321074326065925771058786773339626064813977915810),
      (652324707016729200440746959815546576945423504839281818682141365019949609525843010304464613776428766619047691315686, 3174502642210329245173642320222404984657613745248350282785137325379086203005107274892809143296148148474650911980454),
      (3244894278528990880852258584581703766231027071316738212738691443367884944287199667647405127756738617514067583509487, 2613028342275635741528883698317785560981995592240336191865581422503381694860987024658614798866715305332656824910271),
      (1709967664193281390248782320969399363695437875032937522455271712113673201053316831173952098182250131526125446019475, 3470768548983977921462529660147623213892735772222910281842807618447533693226307749686991935288703358528868980870237),
      (613326119240910398653506499386883808591311876828207624437834267960383457328198050920016046996714040862721816993233, 0),
      (3762974702061192696080361158304118341334928144087737309750711469556312681774514770819567522199047717628654664610398, 0),
      (2840868390797856345542299570947356266992113752652195958004122928321502315382627511040655468386818833809327280841469, 1463873573915321916589946896299795485168004334330691776309742068790338538950181730974949354059143977006252747468099),
      (894251075372810016288959493594539411315724727343342377420639661681613781692449900214772111350427998100113226866207, 981108280264634077813286327446408760959291646259942573200759272099137963736580884159977582826586917434905151701677),
      (2748773777320991180892971891604476275413109722804163307591189698507419246604474453930197165393298035094698430781886, 0),
      (2430935171435769345403301167957548559866699831905041668851308381454374304114242949785900000633383219114769975321186, 0),
      (1159353874338734000864672386568896745865457579141399423527875939791166135617465501218501680662713993252062661468398, 0),
      (2404919411911524491971724180177955391696855613980006295453658173933648882777144327554056607615263924154482770966071, 472228991952069132390279964071581842335438744625036814796174431594059555358919526472348438331281969240415406759813),
      (3864009406080312331570009096209186857079639837807199458864096270109941669014492151137993068479132530331907747017065, 280625702409686197848285633432077883633369592554276335665881636258198076554076394570526714733855018462175680718313),
      (3234636927741773080996966112668174043789706266188207596494610792849412559318927047996669365358085413927216158944737, 1252254846155155748559162027221803442475749886941550923539191240434082307175765009356134966083266494795153780653246),
      (721215179498195331303427608218558633979016822804317551903468692889280400871681519162867288763105153882734764441578, 0),
      (1142220763659476513268207664645425494760472473623842017514319633658059954401676946877047112577157505142651175952713, 0),
      (315607222837662121162823010327659609782836140018039314973842429332430025896062262433143995059784566395376422171908, 3401459739635363716349425464713820638004822329181238596693342219599603611649844972344313522219324667137848725560319),
      (709883694790175291248422688904172798621210703094938703924111231148856566285910504873583398124102235758187817565331, 0),
      (2397720446169460341859401815114029697726163209061805273899938339329398565756517306303783333491759827250612671431063, 0),
      (3905136257990696012253611304078945441517133030171641417902080994872128930383030872589332496324608267772572794939280, 3259466478028995550097137788821503564094997720191348922228330129117610350568696472811607827945083246964288586578356),
      (1542921734692274228491153697224159929023938108765516177467427213202140039516616340838937196678185188517019452104070, 2428694876886578778743287838791020542665885113381368068556614501012102699251210282061518362064569420163163588416732),
      (2978315826525573312089255083061689429411887258803134301363560284346202721616803913384108602438067886589972153335999, 0),
      (859764856476990656341094996093598150131695317567962664705058457888456222867400314704090330613012427986437470554758, 2867269202144943795312674315008129372753509946839260804042202536073925009431037723601118801214106004352744468055298),
      (3374219742739005187030479425629142483629371705210133584742080967033854450834468980950175973239564022827065921620975, 3151489814272003375157060512650570200583839117619483311111635068804534398685221241390436935975291635650268445758756),
      (2688092699780256865279008114714528494752464890006314708430586194417281928333857617360543864020631897566013330979165, 0),
      (1718520195443480021807535593140046484441192367215830892644980969113587375292802142980822660617267295032569449694909, 1127256350437194396977687484800970670372999670591344536327294258666714181912430557343853701737783954331354949051464),
      (3315955009981934868850307541378158899366540448806762623259699334921809139947074436138024011750377265049185999671865, 0),
      (119207322188746749052557939964559257058469346858637736707699345908073068619539922299256987949352284451984195808421, 1142239172336860304898349451691985100958255872175541994714555087251163657491111416887858709206666667851985426308729),
      (710834996732601954447614195008974518716699220088933390010458504422092821409942333661204661050323889875448029040834, 0),
      (1734786860662565441532503627424707712186576272034948980680926790234605545546066309539132572862006575935231590323691, 0),
      (3505886350231502338842796780340291075277346332340239048550808509034277746184054753748773848693064347047188208598587, 0),
      (2414727012451803913924844822280564897564140520752826754595791825898214937057113460058421157472954700344667720278856, 1198880185486462432340685389112572331884671877498586914324901583982979089025293869706126143680254260039302444075986),
      (3680288445652189117007713507302693861979242846549481642052271895461945750092329428735237446314529997966294216203641, 2234606770276001984291000593273318646679367746990642510231506556226681351299684923464994466254338434670940714019499),
      (3431204570345185651453884282954725304424512480593996602844414133456053767682489549580968741812331117803592955092903, 0),
      (1914965161040052960702684834975688606272420597459698192782463412565205945242402699503768950494322564607547664107334, 0),
      (2332605963861115209301346895193065807787435413939082248119121393830648576216541099512892373086719988513804938480329, 950436254582246003669247607886839884317335653367751564165116434001059483842654759925773430580994970593632804384143),
      (1488800787118691064404915437836400893967540879573286377561844490812646347336215820456745619517168233202740431221064, 3285374765715965039255384879296541495769542326366235933746621484325155197331456462594344196706827485733787036634017),
      (2576050192487052276559641494828980376610214803874116011075460662339752149354933558078552174068975901586680698763976, 2948723835008324349277152179773545110685465477088575497683255816180355262811494013724105713424392135423341526121258),
      (2667720206792961337325849746999260586700949945935058663127388854273754240561301220727469052377981371393290996123195, 933500352371657532222687093945040555269444304616777595151728545324499650601300699894439916755305663413194936502735),
      (2816228116602967371606935152603888284364507685009906445030359840199752982488531375753344947237820497254992120902567, 0),
      (150498411563772549991014128501755390922482958788339324875615772229577735386843801538197298511633859829776272049219, 0),
      (2295531863583610315678456320981232298732284361596722277389332983003581261565699716926541407263828905535651797918410, 456544259475871653650470209641428471817244200751155661336503630250165130862651062988473770150579195145415464185162),
      (3176896246625241833557021286522547895694214607103783014046625485700355167030725716584896593056925569376838263945429, 0),
      (922856073306259446695845018597571081651451120864247798572288384665288870438621259199325291696157644933509295423816, 0),
      (394808154405987275354792425170399198340557118680129962332429955038753628720606285580108319342955304625735104463219, 3374406699224328484879496895646685396034180336255635982813902071660205595864312928881046610232079979986061670794839),
      (3009332212089511289965001718759810788047900046576127256208400474469548411455809338311084730892152744616809915154469, 993886186828923480410473174222260139733375116867787789364867087884422096133991776234782991277054684703343154832199),
      (1434613095832261354097874100188844946696293680971550380763370792395359992698237528127869013030613106893921644448145, 3120466647893048652170455582798178991035299804926473786797545443699750058689278228140048796217458819325935698690836),
      (2133887101439249929926015233244909253264147535979421970799684348310826979753453972005565652552007871415639236017471, 3652477253830867827455508670130024800462363241335439242867158476742113428543754498812531641202708144311472659144005),
      (898506389361469492492275230291443075843533563338746478418940035152284187441025299137106945784553418472718682429522, 0),
      (2082529783863312632434872583474157524362843146843589904943299799601486311950377939125596524707351938539164299904660, 676773751366247317373206311765854013320537947981130166153329259392193613807136104501297179293655693797215165470786),
      (1657868275569544916903922110910157753198082683764776994089305559570813548540548005277753997053149868763476746557942, 0),
      (3902075402652128061203008571158282131706406187300405875035448007554288282891761562851593105859148675169058287699284, 0),
      (2681471577183430243238609766374765850350306735893210663778632741176759959852155189774655940168286740637511887566914, 0),
      (1605076884523648067038958537533917948774996309924722979430003336274546444552773478983481784794563309051900029417226, 3839680874801172978716031529467601633259807495785297980665026387060210535044207267564956840030155794734375720289556),
      (2753551036739534030089716540339021766774235593747647355145357495042609498033109694599248100751255526408141276438524, 0),
      (589130195886955319549271719729273590045668484876002427181410925952909951700176119828753034235161196097885900922645, 0),
      (1083175637431844153144369008796399924537998160897723656052111543310664845465595281735640067494228004188625982756872, 3521141798830536429519404923502600891449990084160195246847404231768061651747518701004034547769956394793183364666242),
      (1812322073721642207332814126230360225427955783530394488742377307040636556700084401152530397752408355318768788403812, 1782597548666364196749677134423328358124873473036237515953208657737779255681930578830370746517388846123453128592680),
      (2904954729315044559395246222300586114497631408349079865941802375245355455748352504479143220529142145441155087659751, 461858686128369196940186805825429365980576469215057953533907079811869732337300943936457123140303718394033381873746),
      (1534444287757281777683694728991627514422819707247796959081725540462152416441932653496096245595132625345239023630548, 1718777657661466341602457671502232047079353373245055198872965364436464299576336892491011743120455353028238009737064),
      (2010743503819179741539792402961058153928655537198351365684400090572052139778928581679696731129697156583574951363771, 0),
      (2930107168172643177898486952913684060368689737524958679816723389208498344957859607145232958453648157145167066597353, 2639225266522412633315333381423403629937405858430024248415682461533333071709288461686635437964757615144001389681477),
      (2027575877767215048308390148194128716944517328497383821037835302211370405861344778862240632221030589187755153746191, 0),
      (54716043836406129224081834301710013808721590379737180226514776821326137762828571113811559794198493951635827470925, 0),
      (3765161561214759197894072406441302940260116868946105581456461937669605155106511805485727279423460437871365408116212, 2130713269242305528699967761910434491789845253238907832356891322867033619359863975748583772486205932308704000425349),
      (901643982064208498603801060624698536253121853113469660607112631604839830361167036378653894611948679117545387782085, 0),
      (820085265650624730687861856463505933232042449289014994999895163661984559499999508064790411893518328611606271578961, 0),
      (1868620303798698480205076080933656496885144188024135422674868467330661497290550307510500682951131729635934033765851, 184405331960438164673990337312405143875211710502795430950433347595085528452716193198409261394578634413881142155101),
      (45066850056399054939798154822445506751431589283747896880071185317426709063206147834752767936269361878658299753384, 49537120411318228113984071882717143201737519479763500499999187329830736804404524119439977040657085435049656468050),
      (3028925116566281059224246600328091622157832366408165268864198151229527029502701578318421888799214722371781896707515, 291234474851529134759063798334030616556702681332788868284516264966075229693203042209746838695202336111882765486455),
      (3803927649028667760986608988269372647987033612392140228048327310974278615683324464763868779516878345013119158116017, 0),
      (495370746472129929017215177731456959065091830419828110450594568579186971240303438173797139823447744921288812544547, 1496668348761642708963485416669178041561681227025961923694678000155129402183167950165667160798799060192451222228910),
      (1283134362945308677978826436193740648951349781075056806764238379833872638784945844909839941855047468313479236441103, 406073852451758881307031343036480098160227916029981891012824607778208013027644103244972924221721325789490779304296),
      (2686362796115607424084405838648377043343902962401817566291757272301126213790015143955545310534003327884486166228428, 0),
      (946543479066486669700176755335869505637829238617233741624354040901395580392723166570257797692351349856567143933679, 0),
      (2867603306332171179792543612973945851375208330791425430413422244459314546711229889290721626649379835059013191255067, 0),
      (3109080173624200406619437417016068122693815468864902217262007025141545417372454144934692979528805497152892262476542, 3634568841754413385350499863397887049039105563870587044742360893343809226084870069578893318549010727188809853399762),
      (3628457175559024653486836351591884567994802098922023708855585464675295389787090217478618910342793005544941383879724, 996640196700727477610002837968697265589474401863222068560554089511535936462941102241793242709729497998069459179350),
      (3479780148811079978756683148384153295065719465804661328790783013345833287062552882904496192647396427843071472526565, 0),
      (1557487957973401224935690714084724701600537764991282940108251377482166659410735172235988505626732235115239117775198, 0),
      (819513705646362044798918040499517936350932918200993156231185196976457260599348533729625501710814217349547249433865, 0),
      (1010450181575327919776765841396935206193380815862749124522562613655000061853140100498801752863487464338587245011000, 1079241102654182427257634507661893819111042846289948577773156785155841653950979811294191603747493725772373503872536),
      (3735744438534611759737535760800506306432700107804106048001932250509409117095813288913848690196006130113703921900049, 1644381285362887899079346042275569832551991046004645671786471303114122478869350308610417710624520730440560350825142),
      (3871135641740138653689625084504591681998841511936669119826913197555951659033854856810514337341527081230319528768793, 0),
      (2323477394080780075083597435833560706243362116423697455535490814811941151728944576918228217722818791308727015404123, 0),
      (1419892537485627389732012177732308236423343101240389561909459104869638288415576335443317482278573794871032517706466, 3401923497857880692903920380707654047693587669027848403417981811968252415023681066857208009431840018883115639747661),
      (2078856933535626277525756782529918347103069583641271275467931577751001184667434341250939728391998346678314611977359, 0),
      (1824013541803654586382432252468410108216818998754749495449695177252029701016575128326893262394137601533408645433362, 1558466107312011343469398411663798410431687495916962993826931023250737050217519415427542526636509329381484561246022),
      (3798030273443210176445498298069000589721654249015141386730013319792480157399225290888909485969782259037215969610777, 0),
      (1164577355374250319831051052198936797297925078555148809994896492720410417830119547182628366646653042515320529268512, 0),
      (2106591324883204732996546659653281576646325094851547355602322659976188737077666571467716314233083967724451234351518, 0),
      (1430266490397530635451450684509821838923682719182327988069871009417761826506952228293161040378903847911428571824199, 0),
      (2893047054846048816846483818555784017924749265239867699185665783709737663728111498838618470166698201881996160069084, 0),
      (3131048542528276222229949637088256370412449479987146677820175985516798712021121971815649159577279215539227312996229, 1206198465346339336438453020706743386672114788989181567497271029370720829781379027742911880187353943785916866367732),
      (3616559377464529127927817388322287532068283789352401333295003499334888619366039512703473978113525104054525376969641, 0),
      (3526254557422370208346311760867594748814634256666514328780452487511016590194813882676238346313244266659058948079999, 1470251063995302699786332621660435076858705919061912230219479858304417290763230808577599539852673328002794228946570),
      (2557300562911495342112103432448041379304431781411905704901965170102573308646006967918934239526072161367257419948632, 3769500733879414131656248177000364000685725478794837701357347132405679057764075351490697297305890070465344430073004),
      (2077419222017945215810474523171790938085971363251878408062316938287656664852172389429619941835228325708851494227049, 2532682411782077486637421788299960553458838625677735482999911745232382949368931035109235873363648738644585069314410),
      (1178717169919130971884580444934475361873517392440133344610431123700314530547150152787687161449819094295018808203619, 0),
      (1878304376894486415511718996724640677045018114108353144793088973189365584010075529103399979256625149419191964196487, 3104288038004597852862887091994678674041397227164427569920067894464818305972519033143812450530547143439628017306823),
      (2689656390466839133763910360865043470294659863505942793766854088899463531600913367478335414486739504337554886316168, 3093217256039654430802147453206007053912997309661316863892483520848636581533336130695272402398417548386614856944329),
      (2715377989381601206658855883213159001743972621231109790559288080165863346620115510955809152754578103985630652536048, 2809503038820964060022707248996828766700528775171336771181393178894248668681608587910364409581595861021889475287653),
      (278543607413742253017023007577873956814910233198349259002281999623503971244084841676739435003540660673957401327126, 0),
      (1117909855056001672928068464223284382474214128816619976648614343039651610548604820757017190987554176353668649095965, 0),
      (1908342629794310468269068807555964875322738843614831155257040935074445166021406517505105332913717528298346193433385, 1739459150280880003159008953789060569444856510474674838052823524279712760866972538848302200922163117758040341115182),
      (455389397620283538691545126147516894384472177674726798134743323812721481431176338094985753222248555677102103582258, 2915050797127043002875072291236086906697030293391607108607259888262051651604990132101192874039898517544731442563414),
      (2118790020571201777207714640886039601941051128440852181411124315359241642142257142724752810834019256887800180358803, 957447431977876242070395563791580758903219327758188300423948058056917835458687047069000132300852781498064952173956),
      (715565064590512053864212148091989720747945986102530364159490825108648263765853884777416476731360489166858474886702, 2482225867199148980605237423679597117298948220997342026203339043674564792330058813455816898437389454002634198013810),
      (1849573883169520436961098157846236108775092428535485181269671398983527312297392283656796052141219988326733172070359, 185349899620840259078906918638810785746530701777640655258339446606885341241442734897659356067690070697750640911056),
      (3829874268231932289062216529483968425539670961765126646387843474618096931978385497362400452152183808655201539780627, 2577739847949291848846555704928023507059753246182829429020915948653308399694330090258769159861960933413553090098622),
      (1334789591979660209660503100569646415907917653192889420021966015753258253148599399642809273722440249264140771444563, 0),
      (2073189124600799848230764806528490700490508204690563622888425039958502017671950272395488195370839835111968061716971, 0),
      (2745662456383917583266504793959482266872470878990518844750974531310011206435675489798814274851941672695757926507267, 0),
      (2602446300038841365145427844596144130114510320329409112625650328435797233549002570562448321774260250019777860306643, 0),
      (1366850706932903096676244142305715340201366401088719378984926570362101346577728493391975710937449837393461073395851, 0),
      (158599109330853566529123567704115689182637067931909877925686148181212387241444603948164031144051816408844839743152, 0),
      (5683880458319663163600496299737306116693781982696997039531981917956365626209658311508848895102529750835645990697, 1231787044293289322030308535745764114116835416358136118654952984641541446857440591528174977212310781911073639939238),
      (2409122779431112985840612224583452139988764599056686531419729939681162353773320562831998791533486055759428960271653, 0),
      (3404960955695496505683123491633709096932351545886612371444145922316728371313583006583004112284061844676111721634459, 0),
      (1351810834669939958018173506564861490539822377523911776351945956325256106620518153339669682586651843929219151519284, 3093133162248760854028220999576708495607923676730984953695300010609410520640567800315792301629147136510165198739464),
      (2779513723070162857974587476900709480832044442733828544637787495388196214838603485464726055238840490615012763298097, 1527681941159478940800758322710753985668041263765314154938714318860992749020473724562183017979186795150783163842115),
      (434225900284747019007364961976946365399108408936376457466167736331547347484000319683787982420685094998253063318262, 0),
      (1194624705549811770748042923685190694368362030248473218526065080965779905239492094468551241349461495882904610839254, 0),
      (3697615955498134186401402955218947976485735696079585625817714237812397124692119607268872194642306219929088637163091, 0),
      (647521451376664525241467261203504479328614185074350856892366683573938097842412896479639583614202396824175681274068, 0),
      (464020746080342869255949325482707226304662114705026569727634029907971287165388886346485157859686605714678655010945, 0),
      (2651851617763297054197039124448987633361235510145764381108887348987952458235375666485785601547587473337213967492753, 1716513701476039632807325516116581406663308601419558888369635171131639203080581786685878123569194577877941992325539),
      (1362604560003321421703094211697042198399946181224444396297326410175946923288982514935674423229723094356727407730552, 3386231952341745043191768166611135857603472218723647810495574921313077035548282199407855142968503209683029880858240),
      (2031012459524884188053949889083467595744381464115001599605025147787817218018290470582402345814742624360853833211115, 0),
      (473637254862322014781424593606807306500457533754673523485838368141775365545537928296808467296531215667108083047790, 1376042927248389348867551219573556437617720208897833325327047153225393889378637884008134613671606651020928679733834),
      (1659443720542138580670870286622727126282954402429516261486740970628362448146612813606047197315228159496142852591937, 0),
      (2498207538497542345823889734773075881718745292991196141439626641486184171212040760771962965380224724296112856426878, 0),
      (1701085376803514831632389911426389905999153711665696666004101809140284264894613964798425840257000890152416511042820, 228811823152505222895560064650316796453920656636445312619681191597600660215451968996678415881594327010621070077599),
      (2914542867104161255548981234877749634143720673886210229270628998683637434040798620609806500015235385364324536192797, 0),
      (2686364737775139332939720315843289048456249303822242084714540452220463776436981361029891021436256554871464209358137, 0),
      (3361041921764899170750721472507201179333610343498366532148562857717451076684813148647320744072701603065973561960299, 0),
      (2296048193378615688874755280531100518246213977474923955500119687739425326766552107192958753844942023997293654150402, 0),
      (878966981179128048531198400945334359931378751298826104388292126292373611125549411092844757729479437169451829884815, 0),
      (385512332071812490090577423105284205233622258750350587056280155159621812482565075013787450626339819152014400571301, 3391657637141152743488668548973232710063104940319493557754897332415726100880173277337601074300689496924135726674366),
      (1125922756044738543032865999423589481492049711693873793996111788906335531160039804632850258520444484439440792732799, 3037208645874491576259950189913130200289142123699945719754704966079354836292309333187750702599658357494475713970209),
      (1254375498296248687075918281790349981756697267924368003175038619417027318634125951742503409271527496327197145690264, 0),
      (308919520367049534766436896914597587031912890559340673570592409913471205486963017656132058124678876016746387288127, 292624630067240248336066814523080990570126714046992234401003440429754408425306332062467651341079676266193846848946),
      (3739798877574174780614209958939880550622391909464390031119089721428521374457179081728471695689132370717789343598629, 0),
      (292362189661600611000375743102908646684407364943205907167984867912055634922956928635054566961105865446337719375224, 0),
      (2568126263139355962176429640902366531767090543794792138771403293662296837831028895378517504662643301160334491123846, 0),
      (2044358893530948602922916969847027665326439641741112587048284541358653831706060662522982122945057937711730019722828, 0),
      (1842084967961025611150023932731709700089664801997579114549172952497636516082889216610728529412815018760443941534938, 0),
      (2686508514302137723082527943175757625679566811185721451066642146171091036634161076273263544986404009183302761144783, 0),
      (368002753259540588009896990987305680665374242281618625991143542941924679319602585250199121711006661348000825198686, 43155761786099216736024596754010005497018710787120058995295789471302928526798496602796888462990990000560493301585),
      (1756419254906914233218479023585671360808886208395856170116603066013751576127515082728136201714419119261899723097339, 3446493296138038558543710770668267727895228588600293085459966673398963713810244983231622092192269428557276372516374),
      (588039607884821218026463060475230912993222256035119749092769756709780920722361630342066698907039286750611253648366, 0),
      (1063748631486771351273765834454199377699950545011008045717015482854677691589507404829780724181107546080505652540364, 3181993486745404065430458211594017224422260263664970932765439743649724239125866747134328607642934566906765396542623),
      (3858846941277572992336895825569337212139844935684338136352250238144891737727548906518152133063340260271977086705095, 947468206341565260821912479494362305714786935151038548515806891022440657709789184642659238359425989555909411122609),
      (3253071312021545863193587697680853934226019533581237194647703741377665815409050899081361229851691956871864122178173, 0),
      (55352307184872121823694635800887186851607645242945104570038876038001485265461312125342778579858078161209166492452, 2930468389218057297425539273120994655103095607231949338788156137243576484571302541248599137032192160657780864720845),
      (887356088942250016084237611375455447721768473450088245365729781837652748505261957653414180823371588335750189997546, 2443849885935472862495710933534402123809436635457958446567482167625546069691898191702197155671995317780671981691574),
      (370852298187606906901177362063151216060584532650153372966358524685337789808561081938623424109262808254027163920321, 509763351036577166703963691791605596186597364515454634642912523783057157428008196892994163506410614073329861589066),
      (3748757958024067063979035863703731252093751062668711318856548724160844738479595034829750633734696564525019575094145, 0),
      (1725508940132644245640987148005295808181015864017627182954727467070884931356549628112454234100041464055786097560877, 2845072397993388404280072567851499296926541241514164000851894989589963625976540656319352269249667692919252678948009),
      (2079895507446640377004442429044255920675182878841003494670876059846802481949400789396291803409080469246765228186133, 3508364003366126059985319022867034260538606736161602019644803805515652071439339797807452476637925439229741473081347),
      (3201030728019738678782330275596117876075098328023816253328711885948569924915130911231085142018478172611152394313315, 0),
      (271294286260705058729174177096375061953223506018087309885031918194518182525967355276369604446522378419893913441541, 3555295205935655820455301834515634825165161857493049275552657082432190146756038972753692721825878267738386580113246),
      (3716499859034370625937045032524841429894176819325865695606352593714657256709026101329944336551096988280760367530827, 2100452666490418927766868446117192264175651039457377706918392537800882788051133917531955029264840295722260714410681),
      (2362766821456191760553173673061345266059977293088553322546641008489881126738444710990609593565667177466030123841108, 3081336507249906427968210783689363947962672759374437985225028596562474941252313997130218213695062750982341859850437),
      (3041270043066189006294786413939056873063592021480006990349152057580410411815404151377189609953433640569386262575845, 1019916744740500199874373523150736257038562968301995395993329999039936055018402618356996877307360717676628181925354),
      (3391252957572007231565438984846464258899219388433655948093227486392298626662055147917110855951747308311844690543300, 2328732140435912771956557018445714267362152403255890879940791734075931749823891849770632145491215588502658402955375),
      (3825760318932493666168735498764077335167374822475823972454620340669851176688989405946330566917119322829258646369095, 3436126925332165410292633984962667558679819981221407936824470598007351767513691054324297508838718417228931692017481),
      (1711966604910136163364796173080172346501690408335370199712580117351008448741164984545132242191107572458628172427728, 1187508383452954701241550071438604496066294803516979526420327795146593969064336624806673062608763957990171243368687),
      (1723424667082735212005089060174937653697515604252243195549820277684103242582105620517964493666938404700863586481973, 0),
      (30618275982046023667338746362675555858031744745387636540190074040984624971836878891109044376148421203775035224788, 2173267864023759841265157312115276008691600728371128322812085169251567176473358861451765121998936016920825881049688),
      (2656383694288615436157005922752367299825697751621206096014531356264635379863583631498091187703754992127800624968338, 0),
      (3150480476252554237982097591661191118369085528168201697047749098578981272898885841563340309416822887773369793918702, 539489861431181397916059777143617105471626563969181500005619640716201146357586932014039170574156520099539070230426),
      (980607100753186446976686789643264996049539404860073926652146532030261585599303820685410149602099004981058253000039, 3443048317009569212188329010147038870354672751949561185096241704480270280724690796457352390557512767895047755264826),
      (2221903275772907805296391238846820902560541226699169455622613120195829088202652551184793305917329794322215589364935, 803054458615938952540591188174798068223449524822913292172152764439299242893408068828265659391948883589904030688694),
      (1562511718550898922568221612814109512135585487848823041917284243947436027292491970621773554590137210651047275270268, 0),
      (3291768472029359459527951171628090953028923237595310901121860581592441373022365633763662650425300671604987422558608, 3434226667136007010772189439564732970499106550526653712814423555662885785193324402219530564544057154434669540071496),
      (3412993654037621085239929536532958207334321856971645251937231042024930852795822290281936411095406218387439743267205, 0),
      (3747175254507225262915143852925919688764221872692787518933487598050889560795258258026797503059336210808768108970435, 530504359510600996986885894739118092264228603043384381383796197999828416240546885703418640568872544206692671603619),
      (2561178328330770038086827264923916461542301561938008264525163649916248316989892543613603730195309660172889510100449, 2636826938624145479625750049383493745864043605913877836937990865476383286784334167106948893081833427034429138264769),
      (500255586827660724000992246374248144340802986303383917129956626859312838018426791005482737804309090420680908653493, 1575074633025308367984062255503402486342015529703374038202290425318120452255787326026851935343186789456799391696291),
      (971753925905890289993235920351650920941298581304339852382584936235562996458312748342722872284257900267276872923119, 3028826477365134793757660788224257887580419415692336336141410735837375979828188560095076167487333711092256717578543),
      (54609434283250417589334326598817945228320094717776422979430053058912087395012503117328441358693258612019740823752, 1328186878724699737308446235400405094818373556176037393180189881718900994662774770576374440346704970733018334774434),
      (3478382686326361478012588149514290508563197885008924800095538858891431997229142877638032682495214887122908212754612, 0),
      (284173334538017727318854149061658091833702744429359676072270007043537509352123072084857529694996159801833748758047, 0),
      (1582180359622695820611121544671927406800560105861435305014406089856192364789869364634225271724624415292229648675540, 0),
      (3902515119943046019706849101739641517447716831250369161548966397028791299465414385956126295758490841860813108028186, 0),
      (358910821869413032209466155615632073652132297619318778370212948382809407116637849686549379248096473382316328442919, 0),
      (3557762919795549071434542802558277442189738461961651942859914330710119673618855503181997670134266652023818729840903, 3579196697324157883351296189577745168706176734495067403975195057869116452576031357265843037447410530103907097209471),
      (2106857446208108587060814051409225225170713940487405274467159889554243180834139316170702066104701104598752923722715, 1817766787563105092272921185744141825158869816965234854503862634516980565725214034456971465961300815746266071019799),
      (268037291732069954958773762511244241029406322634187574332688057576136408146740334923520319137261466059119811602148, 2229154788079539127976889229275403542642534223127212974474554599007052976710827181892691222006651478197304833373133),
      (1732008282918094204000111380900231912404320787385187852196048565294437302913058787428447543457580955072102171605174, 507485823745138739194201206525844344546472258174598508893391060580590688748082497456721015297026127475668409245844),
      (333716715597919645086942495961157385797322640097887173858345323583809150967183543470441009945950252155866627876929, 3401848514312492816215918997134508493895831581758020657270699350362177294171665097909063990398886303097716815649733),
      (2438575236358511556194654962010239322737374143424879787740897439710459681146766916430608369807546681715957959854116, 1408932830875741670701854581324640044896173374648220523212309554231186868912254505204532779506013025813028413597219),
      (422604699565485812721072314840342900915090933604579610878795539217745721350506757943628083015369202948101141248003, 0),
      (2953755597303421664041319037765502771763520970080969449688575239855844042730689629623668283754013353119264837494267, 0),
      (634640632194439190799054367045446929916967911379424338429268846222073379345587237294964672356150208435924511435413, 1661684544053243528405162803522107288679409048010757059462557847993145712099612248617772256133800962632618484721711),
      (1473454345373481268852059270633201978208762672754355860849573404056326596130519787796955773526141721587945005643351, 1341475486059484876627618626964863826377429709026162706455128731618630017103099607547661758048901942728708214767275),
      (3393473560738872589690394635382132794897129864786907221567824741276945625358023814717958936660246765113191578111065, 0),
      (2724852942318357452644567008324126805491997642161814049123801644657874449741783722434387194221009314717916187443072, 1593658673577123741432026329444446789219748663666092805909974241842833617806563349973633114862706233203773031324119),
      (246505599417239774044587446215913672372007264621377253352691378164777757560954643261591855233105913487656549468797, 0),
      (3200869247506737364953360105288214769006745819908623095869030847018342585125852424403855357297231212644407204510615, 0),
      (3272246408939032655571059057580217021640340547317367192168363729609879766882132946213137899642006390770910925012934, 2006444224567135332566379156361531012468416090197917794459405495528096801319889633035141325725961166241100766827928),
      (555128611258949948089759516047747137107748809981745328498180667552040211481894462190329593565293618558485725886098, 1502868916386203659211785134897233777638760807108536079889687256071293708209500853895134564224636293279603357103733),
      (1456649786430501401290138917461136135847431263605799885936156160313830581011731428908010631535093404328026636176316, 0),
      (1515142510459367120405128682669828120698104078045596249677896016982942198711845059372490713516977845999882927118874, 49164589542045066291675278793870436105345696996642843739180603548139117392019478937569771063370243829673290940581),
      (493434409668207127557276504076045081219351122335968295821921154788616271399251523425755893109825960200522622509586, 0),
      (765761488470528821247818209942366339386099676959017715463297712989312607018921598075947382275628435483401410944540, 3311981524110721759037181761469380290828313984240052340303105219825580265905814608318497885929343534549285721175624),
      (2984874385282274424487210975083964654320040405080077831555395390854201128382705227165072492633522983746989529826981, 0),
      (3651517819074948476152847283141848094808861000318551223686664304769365734292931331581293286457633343230858424544927, 1029541711992723788128152077498340006167262083630536793927076040447437604543855966963849527906231284870828961260887),
      (2885603282672369220655192908059506956197299485486685386433656244442907499112635065709467724141135138291032134733576, 0),
      (1464051454849286681362098003505447178851746686517512828364698286482072711515624764258328304644895621856113528488056, 0),
      (2822940377848830898133048847380334260981281641288860292683909393508940602990754382382529487813393212777506330341607, 1394117410367490417078821023800193209344723341038191946794117240773919671121039407831973839362005690491763415431388),
      (1791864250482013986664643740087727565657059554998741861300904842647173869615516653967627388106939285109286331992740, 0),
      (3312123186849751416006785273329247485965387563211561563848857139236412194847778659612261143707091050940974402525470, 0),
      (2916674017891585756535517018251830780967261592251218990433908524056210492234132809057788595605257470896300321842938, 0),
      (3833687930721089053978163333687264903839869698173343717084895012577706841178292881758162202276732053182084742073904, 1099395270900363986665251322229266731848964026248243893763861757651030437809252460198852698132626249721321872841126),
      (2955955788902453887293724912411244954991465449294085127834772479621388391158356303429546799060245261871565042366211, 2024401949866202935383211556520768885602184963957920246498008406204086334014794042287289480632898836392407149519947),
      (1484713815520231851229220282868555239368924961013676042233272661888525515225881599850739244651316950837290959910529, 0),
      (3545532115953662710870498537715568250669802137098536756246279848488933600092313378779519733168242637924312333406638, 2292754173284882144941238212380674459211275112398192246032529451993756490671729475284353535824137579220698231618053),
      (1746308422788857838537419082407754501243120435637735415543572604590230724021124576603003853692979269489763863249453, 0),
      (3732253230664202332795325114282454784566741631626674371455133848355945357988080277283983484107211857452624576786183, 0),
      (2014258415286346975559400612699488918805528056373165651557168016532649108884696075033191974729356463347001911448060, 0),
      (446151521659973362873755406625196237228769547941059693093160979796959750126217198595759813445234878226093063657915, 0),
      (2795399301288244283530208205843136039051770738754227625429564308310623763911244581925387155845715217342931371390585, 410034365785945014761475273891263001034120896634236602159011765130932567634619513013134694802108266926796091887574),
      (2360101512596740881942690876495218361052481593979907176340853806941735012793096444270768023022695999534730048680315, 877907522575107272585597267136033477021734460492411477537813510200911430761102997951517802724868799758987159887000),
      (1306309414197682433738553769563414107475392191918813106951312415123605127922781887756380431085554901388187527916662, 423230994073186224131714503757888790650743947555319988665007756521584839629227452076315613131377700649980447124905),
      (1668271367462859274091959838496226448271734328000085126130188981658556798411088370206303792310630335079612262163808, 1502370407838756817416547347158599981503433028452017188477660776617985440283179472220839944378252228935209449010533),
      (415240759574963452168864316138977738186662570444793832525750993040414335401724121364582152215430499773638547228990, 2031352931875784995178544364615898094917401597957307806856360841373607100187664351986824097494160860636867982805209),
      (666162257824464481579095999237028319416080497469560868384722376520324174000243146351090757186331167816610842489439, 2216940458927201024987960205814943072096297564797929835955562950613905492452181216389175217211794167004043501965945),
      (3254504240630361314023281961660308700303428441277254135013120937394261152442562840560255141339073150686658372428173, 0),
      (2672529646026434018287350384444990952984488998740847199027231494933154974501856647674875011234624377230527304245028, 0),
      (1498742132266477127747372392540760439694904994751905257478338784610659459431696494236881738977114136042827772721678, 832550912373529935615888477232178940242651752008632211828139660124299307562612473986764664254107437242893350350823),
      (3442739786839100688466932926744810313333256215136400183583521838319750280380677249785547681619760947838824792330657, 2008306517800765063067435911428189770883826343918327683127097006627969934633395954550861381803800230511417966784710),
      (1654604039458911232958332462224895442851354600299980898689279342095535095574475784571845012920668096701691263923679, 963173241652897653254011447267573479023998730543588574263288545739988411059014802532448215976423221156893456607836),
      (383934509332913574522547631168590460779950091578434729013660002110764348410195514674187268995089931449590498138523, 0),
      (671859627994296787215236692697762355047797924356041946151613909807395537591435401453058410608265342624945509149492, 1374117194332791192403267529176145482543143762244198465219347507381558421809080003970419642024313451276657973990186),
      (3337323778785958813834628300000236908320023867678539453076717316312178468532637697246564900465541083748732052033546, 3463813235034468191725109156837188474975732225834358618078106195738385886106825413618436968676233764723349418278987),
      (3371947412656502915842662827023331724154433350221356145305642551464739615909375314779188783139481459461862163293518, 0),
      (1961327338793164855616799555994272092144577417425350685120321753737311196352578838030251717356561479706131161679076, 2320538804574090864069962891147245909333451855882321019213275037315429167856148045490290361077999344088066793064982),
      (177942210709019133434856498596794660846713840152522499643948064165454480409138759348478822109886936104573156212022, 1774634306908932520810095036741700823877756754064314951702862346127727608385801853200498934130256314486338448139644),
      (2905423359907601263782456255389970072186315488740448566724589230818466614485152734106946946207069836463903653365018, 0),
      (2833623915443910735260278242745800601452099550237131598088889665330338689328489017275970678184332597456933983874895, 0),
      (3409567931549772376150478799319102510874025122350842876662931673570774185797765678590860056841570337715293106570905, 1592942012848520686369534201291245648347845463634938869614114009909168969402798651533475781652816834650221726047840),
      (1409378105527770013658443980030756736324803934092162043073786603357732610258925948343413837132395237188406819382204, 0),
      (1337744811944332085281449498015509721138854265803833091605183405776453561975093576529132884924755577280263496358782, 0),
      (1209709735464017116446745082235269815491978256814160408596294189094899580682422469489247330290976532507530274429833, 0),
      (3697501267336719905502132754554685212697220754671226164170654390940828799122634411691767054929901368356739211288928, 0),
      (2355879681851445080362093735591668138136196014461599247082631412529497123041119172410089782770570670777440945836734, 0),
      (1705739103653421657286533194088357959517046163709775047600478163425475716245828183502682389724009283715802941623358, 0),
      (2626574396267785187695166183817813278270061797329506528684527196807118848320820512131489565736831372401059567213685, 1919256707840363622101741948781754587714808099547528718677169415248961625393601434101753949607062303508790079957669),
      (1173218605050625222944540701092474660401789288626694615756046806955560139822990405304483531040019304973015445355920, 1102904421869006449220814615079251525515849449777858460173431385370643751443545296016608523344744823319689046460622),
      (1886137572350809454309418238639614690255106235186603980921424618787500228763715172790932101246706212700353137211012, 3354997163719602737859885280016166361427635891316876163283127140085333488625269920211191467662875777259067438723824),
      (1829506368699801063354754661977578068135545467514654196694386080977850638235647445245352667021627373447874985169729, 0),
      (2320715479569426303056686398934341761186240801554065818068435379103245720626337046456777211111693166453934230622112, 0),
      (3643927843327080940039371194287937501698050354012217552531860095914624213984640817796583849511007965272687104416869, 0),
      (1977601535420905151382352240259954732436473074301583760179306081349248901302421125330352079659327019285421707270307, 0),
      (3891145122109783753331549752352740409531167366087719977541631952556817711383732689817849014657913567848395221032154, 0),
      (2715337399692510847698715829019944648434920115330733443819711045034730611634629840319862045929636087760459971825525, 3590338818754566651076284726178664030421020096973815734452172591076351111062454531849807449488681648112622967653171),
      (421912074845748936223876449811757152230131016990684591969028486251852743338547451640058936121622543988557914745708, 0),
      (2908757071540704365094875413938704477442071720522423731132823282918465999453138896650132938526200036572602633645115, 2831310279420890526936697275785080064132048673613995154720182948965845960355528302321679145693891623229928239210815),
      (2641308389807723572555766903089822325909296359277202513449659558636750680705587269164837592583179284883970549664046, 0),
      (2942408976837879780902348213784614250679017272291166537999203272959520310438250150969783318030553416583895067471127, 0),
      (2293545744362276038993781384473932162948460071610334346736760903172718272706431819414564062448163627129637733194191, 347367254359411887672799366466317537411635423759415659018636186024414682106188548650334422817820091506569713830193),
      (3780421142378593167761898725760160330213088783412667317300855068901483973227003833323416268990457908767089294992529, 0),
      (69389142514205886057709311886879711098346036328836377565264609789818185887389835936607668523172150304553670673809, 217329023367700212545434221279495709942307163240335714108576601222459790207836027680633845623503745522752098966148),
      (630391800189532207896368414131221395400682572848376336885756558958405930926455939410424362977216306881362442205160, 0),
      (2589381007016982258929494064251283063476129728678671035889135331705752779687646669641782116428138426003672074063668, 1705028672412562196090786779460553232031514086761886732084935269830693670002156437927360866820757106865576812613944),
      (3009335619240144600704148412402626911861431622839513155997404723753516939797729205967016948184812400576604153546263, 0),
      (4730946356397535474104806975138841092610490033839022575237004760904261812664140858739596894544428600179085616587, 0),
      (2083085971287900166239933305229433312311642404281662426350233586021405384916436938670796782661274721597742101648619, 0),
      (339079798548803225947971838322325483289574511033705239629320322052004012547092813558547963317062952092249350723253, 0),
      (82158671565596712804414943670154391080768755587600448216539795148476438862337346761727043676335340952369274933046, 0),
      (1967269740051584932916208170990775621640297685359011244213288606119874024594061218975801078287470716578389737108011, 0),
      (2516574194602759805970952996863681818420479534878067424744459061170254211649280902029802279472604953753750388968935, 0),
      (1836201743922543921469647097165917056802334818973309162232015153250920027419145179765781687397125801133925040652938, 0),
      (1199233967977696958955233458796664886428929927755161687049623805083832668216829257642563341877182544937825521663474, 35722982644233908844019796019264577836678792914567648930403457728594287361510002968040915232683964761896230126380),
      (3329856912145562812452356233043571739499437628543798672270053574324288949128010814044577147991097734400209253491011, 3019725170408094251225259415602284550706539781120426327513843383013592923519543395726130846490709687236686707615690),
      (1411920557290954964205161312662102889211492829553314392907615693964901586788070275685815776125075084203377281151142, 0),
      (3268906952145115154227039140443948431136162963746823032650315518326222546321456849030521686671567545282467495144875, 95119030968866299336669354012826876266443956844324555652364448414338513587856879120048981582173689188726182434559),
      (3067054278660929258243108700335743250599588339455012177208777898272799187030569229842581623322087356242077075283829, 330446034262137621359768562158626036334004329784241499299829575717970496918162428560325307191370631870379442326391),
      (606132696544796851696002892667994131382203818293628946074156843936750308809742106389292697317518145641418036468612, 3783001981179623754399959723294848371108909785730153302361055189389020652585386615109471146840101162253670286998790),
      (2214756261762402872906132752047957379829602704633234699315113841542666177872656544158689540160873035296673440401500, 580923300872085201917560640547528407647694261329785176232199209448870241405368729916481607697809896202672008846610),
      (1154781414049455757521312622045840509450350482721196121375529753154525177860601812663836943018906624255624741718020, 0),
      (2130765416305434654527765204708361913337657663096640063102409955053902975529221969106869632460842852935003396477326, 0),
      (3904723083796197209089825555052920682545657428072731641570727378141088578383154725314248303785721004445463198832081, 0),
      (2163540116727010404450460061490031271559626197386898894015996263853998252758822397451326325042236559647563315337290, 1786425215201676949068201788284956847888841505222903278836759284174977436890906240106593935448939362119391423807592),
      (266057927981567153006338749453664300172836130523204677151095929019212000307489475705106450300217484595507137765505, 942014619665060204182656065932898235570938229514119066881891685176241415481682144471572927165591291864292948616336),
      (1545115515458074780619426250993165736549496930182112378742708919027997151815470985012002855753736563503660964725522, 2927863663501946389740462326326068562512339585304999114825361075348025792528780130374930834886923280798757732158733),
      (1711881422671766818484064410345868705358252409069145994886585930149321897048240578670894192729399062489860933056423, 0),
      (3417734658860428703928239367750870680202280932668943014240605797823040979603007215296779577983320168084351900486069, 0),
      (348627620342148836542421380380620628813327116486687842166491895437527164546562467136335811623421314004649477642047, 2523597815037865033153013079355119817792877020721099168975400051423472939879026170378085123554425190518729210294600),
      (2900523175955649725383978960011571780827157365202170600251850493046273981965890748834217727895528663741579502212798, 0),
      (268005870472390705343397265930492468659153562653434588827999483729089993946102357967321358001322854806227427908924, 204219115148597497570783282192252288741657032793916299205989256919050002957357269629025208815145851833705112875473),
      (3338468135320537283374629082673917139459948687487027981585675249733434903188642604180353615235109254100451244371274, 0),
      (1798401056135404951712045558449532050634320941473073264518530059362476677497634129774337411748417327818411854990201, 0),
      (2663418443116913902530158400636470282229970730355836399615085566977742634745214498390338946809552171274488348565305, 0),
      (3301247794833738508402469807044267327437893439423225747867750724534871391852220663840068987347771638283738117498385, 2836448929034014483002392227291310857201149997868707741512811282213088864701906022171194466480394579116484824401105),
      (3817937915636017524071018594769650065381324420452081714732690251900690825155246942254726262912164550901587838013913, 0),
      (143825545609460316282756376000804169804974903460158379978713404613208729964179611879185706370005926938099714338158, 0),
      (2094848826225949545358776297495246296808582037815560755138854004473858843552623409146179821029486497524649326473694, 1495384616197420183499926977510728669635977347877313062532798040476619246940008429304068367185127376097745973731972),
      (1817896372493846692966532789474874521103549059584508811346737696788152149708346594691827155321025292257851158473469, 476856118274543908234198445369612922898390168231522714209829784428691069539047209159726459465093872762450018955437),
      (3858737590065377426044082109998823173123192374744876163221634585489249943144755873751661342242723124508472632384858, 0),
      (89304834125347659730320167705419912155382614842313922407279143599000059294451945430387165595004904325725867856130, 2014654753314151672843549084317178946510424658766992612427698978180961125938124609117343518377403706680122881506291),
      (127989239480274583663825818496752293043981542297037413571020356288600166168468609608173645698711361756782439079279, 0),
      (1687207416276245648808165768159216346734632948688533419780757204879002121715188444002012020497394876734011842003090, 0),
      (1796397439445059283236778945631647011666301674349938284514198510901485285161872328686052854761008971040458127522254, 676414609657018684039014168980098448972385794197782960225334267944155345999150404446473855714537317481746976455307),
      (1349859034148132240954142436822670405374242535992677259251881613024677300202211029465018840639135615119409352308947, 1480748391083729307357568522617014830576574564300682178026181881170003488523025765140465334485089436986060003216853),
      (3396187300487104117439085371455449328590959263667273999324715067435285224642896530557062708923613815169183780223452, 0),
      (76361555366224679388451034739239486729966965136494918229114541374085763872607286562627521002975076286348048258983, 3819179887658858196320330559874356928155965412967907642205770987423768333827047003676098186975946672530884314069415),
      (1432464899360870095662017272449698766585733906563318562235965073776157802947247455779530144579617945672305602982066, 1465210683662605685310501412978344141275859705700460832016515228322420337434893896019094021440409791196147164610060),
      (2601472368574115416356377095722241989598787002743150039664324103238072510050716119726053931647715499687202743070632, 0),
      (3312161356969292411538805449392097278005047193656168515692478456798399206734940693949477557614653639183695831105354, 3234899533613018504957495770867723652377167938492078578185911282025144577772470079093742118851069542195100811506579),
      (2130408991657723467232444205428518887628438464340441474323792940777748785266433561099696217235740775396142657262849, 1795127237806915100416938681290375009471299379597105925956142016904851375144639351376880245240076565765154205754399),
      (868456535984049622533396841935389913380208791152437021660187502632407377024011248809608065454859755112851443752058, 3098828891975280102999841310903745216654651890651372399487275304976495849708222239558259296419440860172711439175224),
      (474399427177487898817965345181290047088789995341694867736549380542149438669038598986196620738021938779177225784191, 0),
      (1923950515994028271512735647108260041165146071267940087935487255075858770997445254884142167506633181678058711851777, 0),
      (3076819635323998904662986003231847876842168981833573309560363459932471782139642202588086750351441551059061974047158, 320361271559693195592203852048461604421415923786045285561650808647943014531098653930528846476677676733434257002032),
      (327929770854634239235235448445307587754822492977922444828247867281789807208073902937946308017527468507268212701038, 0),
      (1883263848112389208830199439540069655099718836632667157571073278956015514486835034645974825287541540363088538225892, 0),
      (1937575801332240362650160447110714140312952718984934404179349462264380126527033039903020547407416585919137851706015, 1308304940308800087226286724291167676737476772475717642240039953607764095829642725688250850047587274950228153662567),
      (2763300006822648900972695022839683530509511580565354904876517725841863031348766805916108627546907558291863013495012, 0),
      (3541637680230856185338665148533575764031673050121844555329684519383814559647896696558181452115978701675847147579290, 0),
      (438142203348325278894579911337290768402776832343047696774357502359626871870575749567673194022525574716560880333149, 3098763658882570672576132644151306601424022413343349999642738412761267740172488671096716565668332901226130656089261),
      (1804136351976643780277565967981152224440562075732331161516970172069922171732668132230307109817606347133924647018778, 0),
      (1450091612293989183166276892486559201839049283946840575102078069314629085249647187800794636555958548079899011741033, 0),
      (3173087539439123795230721946648670198577285089308653671420505993036276659428975931621977930509283976088736623119968, 0),
      (661916205829223161182293168384242384150415423736329512768593246938073687372984970401994989788115987617606407064293, 2888319573764866982963895376996827226532751506131470448301621958231946744784831694976606400603625435218505657640047),
      (3420667139106424549915538869382537283169909841018486156895037160718629455591457476381403613377588344989485447145841, 0),
      (2954959509297876595230818866786739743068429785394855731958936136547070604799979298944446546879207406504020592413771, 2673040237383692928213199088910922986699261600082912650879478868595659193696568626112991626488396844334567823311613),
      (433787195277160163823233607987325349557796382882282337408607351047980621633215397302913033709647296589697511483851, 0),
      (2514621457404393374467235552015266458583789197613263833833083738162685987396189497171469019231313304267959208962193, 0),
      (1753036798466369048504761811190758016543591650407801575123533990879405867200726574778007908474944363420149177201023, 3131302461917522676189307094576301408933864740973749876134219408570496758835935261773654173945641261249780298475538),
      (2256104317504322687789582861542085555654748346148080126491314981689746596668900861295808236557364089880292628483046, 0),
      (2431018191125778550203547259211807818771411762603894048949039670073793306007010997634354950942309760144034060019521, 0),
      (3411916638451693526630247791423590179007716866786947203977629916242819295627850831365180426573331179323115674086588, 2144621477558972934630376630693009938684914316441772111870115112407703185825031711002353580914512551269529473048879),
      (94289698222034418349116786666500560297896233805822074291504537919157810265624482776918133375521849495599762275217, 1715509457857535634896911070720031864564459690809668927058315106299160301384742611220498122668078930821803316028258),
      (314779890535616903642590303312641211374264660034952694777580684007323031019982430666218709819970164591226123537776, 3084211785981126792526060233973779244818164171497279168985897069451437713032096619138772985198705615057086285287817),
      (1836833431004565555024490557049585084224202810736059519997711748163885853582818740094464620627403659752874665063640, 0),
      (509047932607377955532211553898749981140384941430914350932657677290347913239987058873488562581892093237589171094657, 2136278788450003702458221554948899335735362270630232960548486257142080630173474892210565304680520780942916589606733),
      (855465960399523070151885866752493621125962998118501429466115273543701878524277781303662214408653901858809052665916, 3240422355762501135294080002450932565177025888160466089503593678715445392445342767901532895270575781100289577974580),
      (3329177987714973657595044942780737916208253701906235257931320345779988433417577188561983687442565384820732169985958, 1449817046805807340854290091910460195397110266340962065877452109014703142165072425109027873836857465169045959837091),
      (2656983581621667898510026662804446949376908596986374875290212612307214426028798777508648152430560901840034284808888, 0),
      (2616201837466528982304825803045344700216954284330012874387276040157162688003652555482990155996263483102085841672190, 0),
      (1537225484991058019435156136351229822505006484137879952521359762058166252403140253827402583393743694967811785401084, 0),
      (198093027857437548385698452363110624154077574462246133416976083949460508912713782546403772788622458409338951859099, 1012769822654573428931030526632012879735616790063713615158489414844192893757408253091952402686066574457542753229801),
      (3660978255184008187399260563374847908643415230211781569904219072571727692489626693027481928230151266338023640570579, 0),
      (3667297514536625343365059354155849316499861581339903298849386888187772232912372969108100722962309268011709590416605, 2640724529402267885967083989918709229297632846914118426415600467855889099965791622982653039487253153439384979113531),
      (3892528995958898044401348312670600705766689644678661026011768826718445818665937153357385474055438378098029088807928, 0),
      (3011170967276825144492585715322731313954962275454191737039613590630994438858699166554165891246820108189522927069803, 3183666041124114809935342926495294385024381569136485945224422564504962380756338351775462522881668289670091942465314),
      (697407861035633614588622419958456833958375009308604067812957236208494227311332511765159619383264799100856086331024, 0),
      (92074786601142092838512841429191761597828807232170283109618678870899210706662885330207692223531422196422073115505, 3804684672190525954399683403366922977995368466800447619534418423472582048880215921063552806188291075751127162149331),
      (2074494312839899385489006602534868345796025164873149955565763741119531906395531642484403225080317482444264026091364, 0),
      (2544733999790924816254042820550381353217513325465097615633879633974124302148411703882877343824754413181775111057122, 0),
      (3404804854851981887052814638006636431642496278659115217989521605944425602786911253871674314278260731639973186164655, 320264588446347020817410416800639097177675385431477283235601858330955774722730700183485340548628393528201285294720),
      (3860640159464894731415201950817556616436835474643241321405844781242272580978282508105239114693038105296927907081083, 228857406263583990143271656774929421471027553181775048045188039729140398545330097449538063370214043352855023814703),
      (2672492416920644877613366366033394325158067279120274823599969342612494292218132253853919995413423103496613566961132, 0),
      (1505076449416979577175087553611542279534842356679510567804609741732070701591847801771408954513227983498054246942238, 3238414426375804997654849051971342375210131991129750829112627780685832859473645339735407154523086055701409345423341),
      (3304167660620881121011894697822068219332087204931286281043437385773986003485022529337580117008764102927480216480926, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3589281278010301346831626604501496699375685971634158217861440183129388930817982442382454620779876408285132972483851240449 : Nat.Prime 3589281278010301346831626604501496699375685971634158217861440183129388930817982442382454620779876408285132972483851240449 :=
  prime_of_curve_certificate_with_inverses (q := 95966572294284977978925012760267784291743483504325061297525653733447196067486019538753890275125947803678451994981)
    (by decide +kernel) prime95966572294284977978925012760267784291743483504325061297525653733447196067486019538753890275125947803678451994981 (by decide +kernel)
    3553227420222145162904587129457904746386711147447389293569027767194171433335335271002583251559562302465640284145769059551 0
    1995307442770054695929427568303660973367228599782371089698978353795503270922582597954479395865264057910813107357186102540 731391312270007860467686935773581169211991671710188224317348175890942220546535805613767912590892627679228096166245296100
    [
      (1115567110089490083013880079638667188952853295859513081150645825326484545193181333120544108508323300910791310412247145050, 0),
      (1779737879687244343928157963682339569063175504073173902938268777339249817639775097066624855740747771846710136520575691696, 0),
      (1125532923871372276673626937276037977723134566203864653356099268776796425459361490993382190389566592826392571767705645655, 411582965533425146740528197121950976957552862924529579257753404382988178481250377968339446642643889098296224182229474067),
      (2672373260743311499884052796912621773776896591106566653971715469881371930310033811335413294011178479407165864602772322353, 0),
      (1487443855922121855462368551518529081665235552028164363372231450168731622745589712985797004824826286149958941844649522993, 0),
      (156886845594291684818909565104818012084352210809660868379151009494619643519408451370239613986083741214852049274915454091, 1770354555056859900030715323826255492353490781327464071460344188411078423502691718657631907001879805163189391314694177064),
      (450255354651456070376903292521525644530535061762690684034324614234702241493587271843235650506374590879558206303069434374, 1646347496600285077174325660833526710229618922191754015953597233644220366902840976708576860010977411513276489489221838599),
      (3453532288868728953847375799844649365260973680681794096722223078883881378246063517404521887073035916601395286387677566414, 0),
      (3242066639421005967917986337866884183754222516154205019523516878759748746841080075709288401948931371664915741856622205658, 1010662258479717061451844281957154901265088444464239827264749400279882199204991919677476476665830008725040190593749713449),
      (2700896855236049091540272680032978456568491286110889659976123630238572385240730126701749996100550706261042558153148007317, 0),
      (2289001270573548936767649071875785035340729596867675471414255712365373333427556369291917218805877433874024178178400265793, 0),
      (1937746519856233008206414831075259942553453961023298049152184265006007852023967527292313686088167894319310246244993614094, 0),
      (791828874448895414646996493248605851846988889006555739146514411787695407550064196773683307293971489581857742041535582911, 1046981867378345477054189109797857397322550430818674564686841403900125761480090398138982613292151204447364259089542823633),
      (333639524247481082133522474890269614973723764899619633652965453339050064061113928781720374157555275842702631473965947592, 0),
      (1998385259944397112008105775459449856470840351652872869712111529184325719024344047100419222092057420048014885294203846859, 0),
      (621899809419982911245528271353586495697639453507370940689694302664657548969775800285961350131050847147825989378364313893, 1381429405093484021936937682462904309068365102739895202742996296873447702378915642614098510799646799312953850017262879991),
      (785565201537682479843199161493508839097826488205654562698093316935904261992323470952982046536666728109095558495066200287, 0),
      (1190252642281697960858495779218555883375596409402329752002936617406177132914816289086978241665367328300235315560789029230, 0),
      (1195355350963200618365978639482964162025566056005715285434313717419713415225585059402834434714086036355940284836259211361, 2086405252933139747499317325699089431159666685483824097106601015770627609440195699721129277388406593642499269609354209055),
      (830886371883421156048607592949053973511705464815530223570994483618840970956293900024942264778621806870036993582783179784, 0),
      (2619157607133350326764216057025379033135922683259151748473340298229398868458630045838894093326866206203442519970692219251, 0),
      (2759004305125800235695607676202248762760549767100618151487899274553510489358008592603673939624047927413792189581715616062, 2567374737476111285216399326069158312497219865515524935204211536702167544073105452505834035057433419211587118008183049073),
      (946909557781928091782067739169161560435560238130805430552368258971885716058906356106459776227688869388603923837124659741, 0),
      (3310960812242264406035501216418231174130775801924008950460314861938512004540147260435502025431239845321719277964550457787, 23234280198118163855258867033146839606168832453811588393984073703983543759417693755807999815025765549273645308215882624),
      (940710756105471317831950705902438809898125242828709318969642408596926877184980433056989833419218446593376075407615930360, 0),
      (1207165956991110743904417963578016587718188595130455116902640906918589438992311350127737369467253136247189321573935717702, 3036962888996329632480670249657894071138975195975490967175608378090379313926171746488432886496970576359152672011429173121),
      (1876678698262257793759611183283235780947348319058549731912924336545459441270176802725137077573441781644163639197446981510, 1310791653692763303904133464645475942104261578115460261760112977192065622628893876572029128787166236774915011488636907497),
      (425765002700475340778186492914150092094565508391091755200110426265838959004398377639377222035676738260466889301606656195, 0),
      (782336058242584682221587992457030154766625582529289748223385792624796345719663429694487023303143267955687240769566954932, 0),
      (3217640508975930708242465964975270684676938560532331865517925843474619978300296757194140605821481990856905183748607132033, 0),
      (1380181261700634541466325218930024646901672146747144770501818951352877895553414954410519854678616767946450353371364209190, 0),
      (24954254139938853857710271100914118201062192722769972864102349565475105017246825678533340841593655646478275982581164542, 0),
      (3226927594342221349298358995797291608679672658744353684345646888174194776108835839680320252732250404473807325467130038657, 0),
      (456524303092121058835493716204413614322303355730892303677012580600619482258629742735642780105311719981006847779945131392, 0),
      (3308056038718711515179713244671872399872802054582275592779004338585672780689555900732112276110641833446804747624135632208, 2040388642895916458540103756061054370748495350079213957147582175169121761364569229701162935406569602771973400419677462516),
      (1058524027909053114839423829915038235164356804303075367518329049331088681416148522809756492796184002052495782927757339956, 0),
      (3528453472381730518843515471078198197330843791303882329932400641961408605061736205228007848431360275445221746540739027086, 0),
      (495752311482864069088887374332981632389135725865810065211452015921002480814507714051319118816750830017761495232377234820, 1225264346058579426359244364021754021282506114531969492982056476546518700628312734820885735393757046543122016125984953345),
      (1167077770936571374627350351460782837932151548792421904221250138470995704311235245943787268664598390157729954410149850485, 3179889053744750153461915733742678516982406423200566966158405462684996405248205352552345366149875839307309560881255780646),
      (1483543321016448854079736366365060952920035870639843562862118496846147736636323173730775035632833678140631100603738274747, 3413596524123535014531948918539862213552499060701043705652000270700190940015712410775367726301563807063301012370239524312),
      (1334471818583154718724125518779879783130838577779426988876834062149857436184067755169464049870235770146700928814744599393, 0),
      (2428532754514636635668458836606902552938651933214813057884405844759087836464367365877468089277039365851003979155004814083, 0),
      (2354413265642949703635644679256261365202205531292870529096140954955232503376926156324350941716217260437884139157445092019, 0),
      (147648932671712392126545741278607094344971568637858523943503087372633958675878844439879429175851399540549313843229751343, 1720067344574858498766633085760365808687235577545750884251761396383735241308435998934022852678842371350904641162115718422),
      (1449669824296359372679558128540387753065045050649991909610377752730494738555915332280222077198419213607103563706929906081, 2071059154911570466059878259508056537672415372892032301322935375748372855421617893107731638378777145343121868918056710641),
      (1376411954740594608024391721654132201804591254283375555059004171357599688735417123771021497471751964834661232557833379268, 0),
      (264105854059548530565050122780430023397897448763456222162681983570087647713027272025067550096061753421224628059206490977, 0),
      (1440360161591126521769487502937575739294751755558480254323597134993478016925651580720415483601489662369324888411373909261, 0),
      (1936000120531381371380919130145026934529216667003812446754954684371280815936079121190600978404874240557603334164405471201, 0),
      (2851062956217491137541440919770746710114461450898736739317806262240124588690708073926878914028730679785376117654257289687, 0),
      (2435664663978314777350356360041434303360416979705363290148698462493212582204944871216421281508960720197289838336616788450, 829332394825190734993000599238335423688316375451943001354214054116744181072523189610308172991736059085583139684980239150),
      (1574891533298675576966143812329221467160517897075960700601485042363128544108763812033419265440575049203157396198936426620, 2610359318612035387222858208460469880224959698871740002883259462508480822202458954875770093763523009231788343025387409360),
      (1966596716245226076396536655973216158233413930687230907173524666385795223098211897772374768590183603966961507783315662184, 3112015096072066680378501527057855319213354090834096167004325379291147443903977925550203637473465964596742459134830412420),
      (1586736101019626678210834461050339001769138903866332834220672862404029709579362825321003117111674029739661355573323468606, 0),
      (1800525201575709808060979341998387792586616748434590287859192267917432014358302460822613208920276436846547431474988037398, 1434045961862637042319400536218022971754703025160618535732604729924658839001906090690354661524592960143030524205315059295),
      (3578967359003663753351134387929901770580754514093036780371320941777361757023672807594725341834285700853574648731488575004, 0),
      (3269534806916784262081192288905806235914590739428938926310743117759343458251223933658907518442068626873331080687895482045, 2282985396156666850345939447289538907384822905993689053446247949831921906624476520371117972242232261345613436000775415158),
      (1348953084964510042594311989511560704668326481717497398103407672707460921387563972490965503892288035923728380465902567541, 1010578588092257704610278466410925995613262545898467454781144960283274540918280111749373276953030488729078114678779393610),
      (2672173285545053862695874092916864861663469300059141087001648690152184278155307715837073523637151366011514602749031392666, 3149655023935331357381864002222090725763235044795355097496954601901479709017017694938587441491487052569203698875178820410),
      (3202084548993244655609928698554780672202912359960460293268312329560999898965372510234561404744380553300348790718836541699, 0),
      (174769830085609357082509875798489705909830304870893947003078137685730278623644772928791568015702652043046113557383612367, 1455059727785062626917990283910851497530216319599573987930247383890716164566231711536119875422211624995785705003602789482),
      (1441169656900728175675126631403537592806981861475516785870818426767014744729379437205633193879660695599220864597761583700, 3027092058377758699100480526409215860086750732015037135886688796499408360983397686422516494855208687572702117142977949697),
      (3561604873189136006000163778877510107508688758683304220435691831270543970296706649227227085838645951279747630477674343147, 0),
      (2689289401264992425192949576069528318909218627802620760844253234570248479533205935806914801222114861058075602871049388332, 0),
      (2893445677151248965388596627723852260037835803220537112299111800580116752737295273083103853205592698023074471248255779894, 0),
      (1484759524870367866306925158065598097869373847049941326065968446354503638517580337360727953557525580653536131793548521196, 1848237661042783986103245797948306441053344946114520877347281468355950804786619730592114498926455903812728347887506677676),
      (685305910222463975572420542180791606888191257500126043416682492863739391750278078704522590505636448325617002128693840517, 0),
      (1460616314437254648314563194039665272983850409076667845114227003226695984712611451739222034304808880622451661578070085475, 241709882139444926657673106201574915944403812506882165466145798906583177517337037841045395955299718862286993354552509314),
      (1571777424198894806229260620156367429175797111557476663059376383104784548288259245139355916175235643291897762352974112897, 0),
      (1189874194891644171798067206843698523935511956999586166190088725706396154793782363138719917240145765749155578581394099127, 169825431816676912218331323064282317201198706677357241311842082462770776964013616152940925905383814491952444397439139367),
      (3197247641081893222188153070735351226714904808294198225352670715182222693356870401809061563935488674625074712480484100978, 1943559802132522813204073369659345356844491641205950579149765319792070762166270184624271320584080738846900510689690569152),
      (3374909406851739143252256158886833834786176556898287724295893667292599174090999072135810341037680450279577767363600123706, 53574527936413009779145093495950919349951862465720968809486202557744102622115421311200953405484388466663745756870025573),
      (997329660874311255456564866485710920581545749072184112785297795082551232231397043421304630376773878431856847901192735255, 0),
      (2253368998837788866922351437997309808472487095948596212602357221486050389113851243167400126695857733113419102687664291428, 184230422505687254189604910150546762121379387776631073844951225593025815541156187927464186384523940027301855443352883283),
      (1033723709271011606927548926446934235814070760720755862007538096690756530623055778235310523099786672769914425885763061626, 0),
      (3530266403812832454021203867103557027013120048124745149457531007136090072245972988660220748266615766769355064598820711583, 0),
      (2378155738051222020548935326404618854473311801706321359436194377246558549887511314357325928897214710939708010071301748121, 805959025474311484130012549167948674455257729069684251530669155688016937362333114480413670448252964654705606306394825808),
      (525070119215645084958734195932454573045053249826925950650035981651438216909247868060039224219321204511970455858329151130, 0),
      (457124616710661138475895460257244501306672656686094329350427081823710431581478814050008792386419695012698658086416740302, 853931257930370238226652684650209180861704078878348992823971179891974528439994667078072558609349716502377487828989981460),
      (1161619561951243722950135833209155660770203938884878913023584478155008870514589984448125740505689028149511643333402043412, 90717868676486930584253076664382912028692075822136950254114480728236333028617350917343205256566663772892773978922157006),
      (2005232594536097508879877912315726684508705613777456150125390608457745998028522955182249238489333252797688372150039573861, 0),
      (307754956879720258813364618798716937434915765350310644492861240731319949870137349326277474018510961262119043020611804990, 0),
      (3307661208231032129023014353176729064963210354517037151631811325080950980396845144342797575668093101785824855742476374304, 91871409361878636652829617198852834514838215393705063397097401338707866420695355476567971837880916065957017002652733792),
      (2272986139509234943964688378692755134133548114607584194962163464499714412757072329107023854681277788420505128999095920754, 0),
      (1981343759257893922958443282892908954037248715158462325555037554000978159273835420223830894601846014959495494100139160043, 0),
      (3506613972978236108387327325353761372092385724181449157161367364164906686025444672159858612852031908755094361619912240379, 0),
      (1618586893239462487110794833367510067428089042811775847870154534718175731166867964239163650084269689989129349941599242138, 495311536767325447221439546727193000528483775898955300114770610711451169737335879519367970147465899498971843986568387807),
      (301600361059996924123475084698309269787377335540422125864930178827976575083202541198602043315878571898078419203388286031, 0),
      (1628691102979510380906844935398467743448517587119680826913610624235011677740684746121228260028364577862445255093473935244, 0),
      (980424786521078665972832625710302726691816307359474851408609126846124232286883409982133851047995577099216055508371493335, 0),
      (2797805359676547670154279552678087103309709482501263082874870701099185169610106370669595901502429968736310008495985773630, 0),
      (1747941472139045259663852746047872958295339163496657820688912751577299998529861358530117532939613133129678407860693877122, 0),
      (3291941946493530213083539965581404216372794506021028973034497054433812765293721753089553304259553303074947335982369936747, 1584466066447493895968017465338605992080943087138270423801077248552932066588381478737100747645392907767845086326679995684),
      (1162182818345778352104546139104332718653703334288949923983626569350331360912479605602383544403452452460886235765015660444, 0),
      (2534636756741975291630932433798224242060657699675104721319979395823981999878505741761587654990537573334578998041513318006, 0),
      (1480866887429037554667782065773103149502252304612783132571999492134534742153782462403133708085539077779861451495716316392, 0),
      (3260485857764671752630849331520094614338896649761416843560834788551300246714933826604135409182538684179173363838095070553, 1210030428085960375785978059577649811301995897516590850616202349361803984919527640804804108746840208483514456091082586157),
      (2967894682407408227988454813595899437764869341996957754421392155594696095514224958171768549783135920820104003348671293642, 0),
      (185701741727278810174784623030116823435733869891458441717315555835409732076789738313683145037639167192110918377945362892, 273081629935003501458243796310143687200011154301147839229018851713471749153202728629083309365468436256928181538584279313),
      (1758772994648363854779663621240967359126789152031146922752168883384896687649610347066261082061983813353664534015369172774, 1990992843247052343080538764643549317065840401274104360501299833456654657772636851780306442771262302997210302254802906396),
      (3093712632824511690283634512118419038137527266734796385175400994148073447834525626737520105825761290345993113935650855422, 0),
      (826274193952331675391771510176490672669528790965148277482131905264509042622539197563747231403158506439340080148292718081, 0),
      (452480544604450109868888580095494822495599695145219661468262144893960954671173791803477537054601090763045843418939292269, 1344985381757243031946194318817640453060760351719029048496920871424008837338896722702391717527732429534806156913185979760),
      (2870611737409561979287756935751625119432065820328249539050559773648736130717522027075041355828761374599673359564536245224, 0),
      (2809529934792876774741508809971773973352454726182353727179446858599576963918949335769440094779458174643916510998962341929, 0),
      (1482723702431291100367051375144571392116957872262027471042181519020843218393315012988055946189801646922921863402006632235, 0),
      (149402589947962422195984005640908590221445158827794277663105392200215016656940603310701362427420959769751061905242977670, 2032627467849145935236864976636639115932560274103563786996813280782570777564528599392131597293348820944567018618296561559),
      (2655642943293582379816721498352982544815722631074962749593028668163326975291114705582601259219916004442052460655419969567, 0),
      (2362518707001014102930609530834261069810921755846079570047872066632723465790319192298710053457621576489175967772897737743, 51692242343650328223904826884058758654905501526136784069131371228278313915797399664414153590918450200009704517571565682),
      (1395626047526641995471806849211528047138259470859005279571566985286178171964194845019118092202636631287115610900655679805, 3033728173659417353540122987142545738052826871589129962775048810326371360734615659217198935639118576776076950897827753468),
      (2794232221017042508153027520858977322112740646704888685936588034020098832515607516845438932531140284198797348954541134048, 0),
      (1387353079994338795328335737097192243037343183712910397989357824361613680612413857066956090166246738673875981268736903192, 0),
      (2601921737388177325410185246996922852929563477380790562337872153756339461878997782520915008231565437025017020546237753809, 0),
      (2568895024404617724536918100590538752482466399240751790433506580113214905600171252985492311413882007633010792803068787898, 1757809148803360500155413795769093449227474896581044797922513577397981099816754370206045466303745635357381553816193929782),
      (3287087955985778885123743496782324465914086380105430647127766724385426233048703831472492884546724463094879369002380818642, 0),
      (2631695815840673525066805080324315103199186889821857316607391683970130747801203992791117431333444359011248970639091690076, 0),
      (547043705426840249432694990700709900240515989430817115695338372259182438155593961305355809689477918486519929845220059963, 0),
      (864080594599529929053963395157017794697576500279807958296832162176215074139326028927063980932859385173460676467954291111, 1698755702104841256003395647427351874907350125528892876313415557859655530378272664671783656711968416771233603307595642455),
      (861681231950724391981958609323392381392464204354101625061893038035576690406751099433461043852149414124638107867487945790, 0),
      (2313107398749338058485589937870305073428204613108291449370175916521295636362608946926951058051088329423459345922341135057, 965330626166074125477829363813236803089882959170171871637328269358283804635699750461509803736836683099107865595583098372),
      (3201998824875694980137526235637937784043233862185284398419217915500074861695590190664554648750446044433739965356781426859, 2239320120986618185888516377209938273851674594079158074178590086143754908664758556771031030909901344141676001830719068954),
      (1728850989291996249710704635874706776379402758743136156333256701310817915523111194350345507069955673899261878930313472113, 1496600593911571293492099290553020829523318144780183068196333607801955981721466496735274842781943687916657251362048436419),
      (1732698812158424006692145023804578103333503624527272558677841490910673558093403041897638288030188248248946082510326947619, 2899971803186605119170924880351349795467398199197613568675182894935202847675788075415083197577098989446735151930796365519),
      (3402201118751611038014367715535611554767640071494236845052615626027345212422987265373506462330038282566282955890844185149, 2439398548203264544699905886982779905413621647826439831514181140262567685165109444887443436145407293499814081118702314928),
      (2740433980691512557121677992857045267242820396237689083614877120443169324792454162067760900539591514426185340084193657631, 0),
      (195588229824866113893068815563717984468212488600084207954957537949963251310955051779799561568869719757103083810335631569, 2477991095100182325491169263051141787035454951334421296016584346642571450760685770012819833483165388626685486325480606166),
      (3358649757086297543522146809311655579141673209342753660953760648042428971823445307623044529678269445222659348405594245005, 2078297047408692359372106174661368255177649216798799441567518887632441454213645253153181087152307527763697669614213221339),
      (422660754620298906661375352589058459268415668943744952038912058197119926182414239956838847102719923303203428998697703526, 0),
      (772248646860069066493655040914271078959700254885019703474824862907092079485161549634128826640870377766109566159117929504, 234671706626677343480377877841784348159762602750828486438491955145697985697644123024279466616720017206704617346318087922),
      (2755551338895398966109408454445484309474875576703176699442130314714549153188203045935243161264536562368497963015245807682, 3100981465995556551856673017256383965147226051053536744461794461930004333723973719878050707240743019924600625186384443751),
      (2509763546223854030222293324573549108367050001852691332141589872511736993322301246291073205070124583017679542167982666458, 0),
      (2583554490228424545615070285680835143119795354326374122872551618248856801270803945178783673554077089472288575852557901450, 1423491989860250694084613994145980295368595694709754567248233771908338493887775864118929932145214299888530155027084063012),
      (2887413752295382573415654610823438856160797514895551940607754596947618808186570956146231617744086733062626624921984092343, 0),
      (2846904811273325284539133870538722191466156557617372516687225423586298597805052349034686521752121910836765994425752054569, 2031878426527929430865125425163068231487980682649236054645026525829398701003498430403732530682507587631750227514441734726),
      (2727966880909052927677852867174026149970976254664016548371032371183904895352416941132947024773375739659317585262741635165, 1781099320611070853422212164926151440508622156556615786173010153122749202881290793276089508377561033100082527211466270820),
      (230106617050538016228749933039396209751930645785335224364137163965982172201097763209294111804915770347797872491567675233, 2229664017668865071570129503879730432381228175018893384730121193920074634901317107006352649834535648967126532116002869796),
      (3346551072611173812999343838224824881745002698000587992056027037576201420262082572693954120543920334392995750413180658103, 0),
      (570329194541534248627077769048816748484443998609667072044017068502257911206055704664059678348054095299308102766035140759, 2780971488857090528253116140314092274787986798768205463877895952097739218783496889685572601940834659467309494410088026348),
      (380157852940455321902761725540233994675350613620337384646781879717604196241778337748548740272060318198779064348460269121, 3584168609872670410555078054644941561950014331588272042935796297727809606287164216905916839505104167667092143980264006043),
      (376050521404796296989069317869825228373557406382905849385015439969041639248031923647328785016049759519688408431562113305, 0),
      (1056200965630724115202702488301487305832191705038985567534818681956253226622038157504461392318433556481983190942286516805, 355540987135980930361881848003841051000213849677083234093525020419332005813886272458867340807221077895219233947357101170),
      (564301168102157124203609781909053970262270316284805812134257539099905981342917498780667831846927150173597534578009508301, 2617900746654748660903870065124472661256248401333551557968649139319250188434232905456697823068944371329667157033735265782),
      (459027956003514561047060964940112858380180709321007711100200887881598078541786337239464962465330345643450145041858309556, 323993162600587769188864882166035374599102057958623002476473146843920350711095195278291561898355606822021022989684990271),
      (1289982007548001916350735870627189991233095691948262533019478409269418295809789645340420776857512045252438321229663210454, 786183716560268159800142116051097548140891461272259798216338589160027424562819578255046525328850046933978676424077411043),
      (2963789500824488997502234791538971642705873472232420726237512905963527929030808974554338908540993024852884106943874204653, 1993454174178034428077505851856342240142427913260164715252785063016549209988444964818020916743833828287039757893940936073),
      (1184356453597149307277306424681724466969910854402758385969246278553511432572421622514736635131692143816652676374336486826, 0),
      (925228580763820518237444716084871514521654198506859650827777549134784408507017191235362903726881806218812689645196484974, 0),
      (157481163217036683762345395214947801973230615541073208480659996776053288244256229512189442171874125665084622075940060943, 1297059187361310344853340754613415767346228427146543366201935154521863084185611585591156569029434435322734538002442222784),
      (2078418484480471461649914129373369205626370785869156391657695825692847101726795487380522512950991887301533287753334275638, 0),
      (2041396358010099358826299545265721452756965332552655408174068043623266838303032797363457522811722631153402630430944565457, 0),
      (2358184175487434341938850900994566943634290228544609819941565411078840816344747346494332406522631490432516696334794874794, 0),
      (1308544076656523076734351770159980066315012180981369254165467158616802147668712082109900669932005371317948406515700755291, 2903242807857309766400122619051456229634201859758164801571701560580335121832038111023667787867307682508724193786037895606),
      (935605261515407586921924741144478257017305812645170055042252964864897497764761132755585389578379576687172389451567758806, 0),
      (2607431128386225069150073418513321234355264977988392238906347868956458726069387964508161862961109552447907771764445399022, 0),
      (3088701915974804409357799425084080667637162640185666389640428456645343911115923871306014461012557280021920611792686376457, 0),
      (1058873335600848948833036256708818479772748693510921859364231309803521372832411614073407189095065285255181881124795328828, 0),
      (1251260506377188470716926675045742590660994829064220267583389963788025945422174245918241002333666636011084031229335854388, 1095238536177905575722944856492037542605998003127669371892070444784798647888800275969757626772066644565103041113480660700),
      (2855423357289362472082227995104704061260389698440493736742338964304931229936926005761188001579723646927414182482927841504, 0),
      (426851078610597473892111510352536441617983625340471223214070379374871924806987964904253550991811909825270734681369995302, 2115935277380667204606146375429479272655290443341015392447905429933725015250444266896013609167549994936840415381102863467),
      (209090362390410080994249612036197280244316985055183569778636056691312983216736299595785862286455416769051473026629499108, 1587508014639367120533139916176028404032814876821457657665511336214159952438155751041105152940407052987785532402924594138),
      (2231376495127587018920111715375227949855586289109410898355598565604019368744031879403844861341183930577041624580087086642, 0),
      (3217540442381568748503770567444510528954554437706977843712736882137014427813391491653533450053370656877632842640768547526, 368897735748367311668628699383015869064227421680862147263799800744712101909088851877432384597735783797954882178248749511),
      (1864153927912996463348846923154976595738575988827618908542440965606194437177610275937017232346903395264241687781789156697, 314441755030802026704066708980912737256295773464353969910235653100022938869899629766395385645550666246746317575971766207),
      (487250663731937139862086174742546832743225308351159869655776549379860980514347285843999349718766667417414528966539424860, 0),
      (2036633014688995515956994328829377862697450726265044235871788433355938860264446065947089513253404924511442523114638022809, 0),
      (3538105738545435026640875165573604124953801020831329898968056457470448040012822492380483044179490710116912466353923439247, 1884027069366240259170686508788838834948534105796693013072225712272211037809941667078423293284808180081756631750063390546),
      (138049311745707383232738935087469698603841426670700671093588630725431652741062772711518236086620909083781045385979564521, 0),
      (3506860639498066293707652070957734881858509507248483464655909821831689892822263335141861219821766548012150135506266027066, 0),
      (2216118904256305403735662683596326071135425659828750501371617468402747392986224821032697948097277969733478817140669235417, 0),
      (2269348778648139225271327725460235732329213841934677472021681419620237807193493139727174818196183903653619575100642156183, 2997109389654872399352968786710751587594989864873064894673752113155302825757616009428092753412058861882179270669866423873),
      (3075379513541486212924478564756939984078571433745976921767979008476124905386200638816597294334860066282593672192859436560, 1578110364561243078245685254803123584648172420278614888758613489923454741179307357558026326572920274486058461954900268264),
      (2221876096511824771253990786094163231790710780500361936711706500957781625399061186094076115182914483771884790686357786329, 3160168536346980158210916290366174490210277676661799545717663355044979769491491336599111430942301465288723713382642786586),
      (2852478125698583412597927834753008698320827729405080668778089759303122863352649231741631023640139125271263221068148895170, 1446110991326040383628534254577910477712271850420827120443838594785745942176849361189287749860746926325992828863551231332),
      (2618173188191258476478104082979365373188473494058453615518232874989434169207158384359499711739805966525554479397309534109, 64641003964540492479591244931388374625849422216259305939819113237352184172962676069710077869531782982649259220407898893),
      (2362083349504326138917868558961948078900622255893051955656257553473561042546583131129802692464939201125780939210507320054, 0),
      (2832000555475979044733910980945336306214840514329111220557758350250599645575883887237896482717987729592443087904656024499, 1278360262255834527911400905746447977655782154464804352396527767491043945856575711229205352305927017521283448544188798315),
      (1550287060329240201513517192912509850241484485109365039542556245633175671783976213415746108492090612199955825517207329481, 86873139402630666802583614864625394541426813983571861385944981836187837212698677430767082391226728941571863295864379903),
      (181757885873797677422917300160945665145501014543277119826414833884382135141558670830907218663411693642390632003295257188, 995485811981871921495089033454789866378823909404978660905661360118743958591758539842820525701970651242484389961443330991),
      (1942956313757239812015589088961913959516038253879783724440789060034860761001537983157928005206460769541897682337247311281, 0),
      (1686924066014883668233778605892403389816951623578705764982933347979806771093883276539882107833082900421655812079882294770, 0),
      (2369975139632679567107115243519463656952797535374811627627799839910623608127552142852159247652801824968066474782137681342, 0),
      (2906993971251418691068813486197722916099568153269365616175317053133544115143617530959962134872999616235694580708701935227, 1571210529171972464201506644572854065813933893359181031125079248203832084191299329909412813874532515947142737713031445599),
      (2513869905305613053570751369072336740331350883206512728510442187861499768170083237605470561049390720130411587575471011378, 0),
      (1123350547607826877394515427327499533423934965469219156153812080015006127774234707475616842104893749767032610031569278284, 0),
      (1185752913758621746933089878870732070664518282431573800678922730402993471825358186707129655545457935156235301337858462075, 0),
      (1140887029617652378833509132010536394525806115379246812492691696900924957257806480886770238006962522680061966169738583056, 0),
      (841416608840099999431309172411262624307799747252801031099426429046350975435721550253331097421649028106377673457380959348, 0),
      (1752800249020964568406659026127379348219518619493775986388959157470908111382196974444116431986743457178897453254851964353, 0),
      (1874779746665470395691479606635964927063888473498024333552788631480607296825683935417670101878272366798289277048450034950, 1789099822553947278218492830678939224116203613008660974494233027150850010796011457884152755799118280846956585332285876646),
      (1157446590194778293358692023085585042048495130939472446624687933871556652500097988807762063421692887911850548872570365869, 0),
      (2570346740242547919931131295280747407038099010511080369804473346866641042698704490167829456123657549299949935976323557639, 0),
      (3372715352712740784786656675637975648188237931648478121204051527976496813511475888755228944639290247743987476218062609690, 0),
      (3482916128766983849716397234043183882149748284247896737017005936599108062257179768351371109162329687169793908515356984048, 1269590995456960987006008793592974974354301889954227109095511922839339826763054919922527937160718631180603952337068517547),
      (3545481457588695823634325171318095804237424300083176953083666972646315477505260214450691295053274950153772848649125694200, 3360011863993441058785844073826594974440832099158403316082191348574048071876596403426710981409249790614600383951882540924),
      (158984118362304944765406496852795978387145386381100793097260179512676055175601763691897997118398152327436802789273955955, 3414811310405432812749067941056919293069850770269620842380037080255654511512372467729983841728382590425644565437074915244),
      (2402586719108168193679171418813461625219313021047761384246103074864362479081275709367252241400569121249994047431291641794, 1028188849762148869446793694146509774641639548325237037227440120363787056074183109119703299682210447679649058004926828748),
      (2302754352009832488401749475302507337047028758816903394447341222294472932304216876350844266753231247086953665846421663276, 2774240216456426934918214095724495151139692019310987094581106632732330844613985166021301348066720589850823880265746700771),
      (1275815440833162135141421762816867084444397236313856411793634436008034498163652594778939397893778615639996906992649139265, 717312210504271652473882133236675115596264146501479647751649576476245152075770523190207580126054780328638260676923226373),
      (1373968450789460306332470128950228985363346886975071289735575185801739951607105846479317528729770466025254893217287329402, 0),
      (1862736453660710503679430954787303194653474856554033454654808421192950479049940867129506894928426742471473942137036110004, 2434952407453778910331927242739971409536161338257823260739350291190167297623835657340052101336754419562111505715852882062),
      (1469116742141711667612366264697546482944208101501488434919272663670119135378842497413235775797591876806793733459213804454, 0),
      (3262735499147997535155966111718341668936565847958208068106250152015423832960125678928865694094791808834532090060172922051, 0),
      (2295309491772453957253323243627812232446657474715909615798011389863055408936270698773668695398459776761468296751152334474, 3514377608461718364398444959255441653601987253733722767699884740195172748022376606285472501133853682041115476174371351208),
      (779584168591948575093246411610935707328994010490889472093672286560870119891418007404246255854084870641873245665700125723, 0),
      (2198025010349334312421170561477220631037715943769270083441929554129628959345543459593468273630617461569718339293018496910, 0),
      (1556059781398777074342926463162245819548502871707062267418505075168083102513791820399881132153759354654293963279685996982, 0),
      (1571157818105041832021406072739373780076005923983820238792614978714154340114325068086226868477444860154438311045998190264, 0),
      (3460944086977543220502446104568859344810534759000658696734147404271310447833760158558553056959542138091066945724035479293, 0),
      (511768267152635112613291125587915764708257394934618327545754147825783745173925059566775082021969862195084623446882766605, 0),
      (807593856785332796520959982224463441213185806411193328804824635752242763860335024924386222125343191987780451873582699932, 0),
      (2371009812886897491858918736987675750433445026970980209512547430382643404643170093736369107336690636878493112273214559446, 3502028239803827241307573194454147955468501854001575701985775662222108437438365852244122084086110800811398465680055847892),
      (2332081803661455287207585698442532741228116033643457769380916101307322050095693989949229820827153772843717617229141272400, 1281206069284886130028268708548405198331950072358398044023686716025969823755928417296033281164630704333363152787517476689),
      (394593523422097474631876911398752607942106438726708631295981550284254493393814030459394860774264286849002733709160010598, 2287482240247539507600532837023773542856541344132959166502213664927153094679657201040693061013185769077786541866470752066),
      (2837400649220365472685595427445051617979226310657272111464885605672586864872877177486047264862212159192289437469039981082, 0),
      (1028015989668535186670615643556521634989603301439286648913914898085321672348773505293314691320515706047205697805876190273, 0),
      (580088569432872774648689428208727358388394026850439422347359923163804375363524359673416427310538203472698982129913587088, 0),
      (2917919329670293374031979183826943234997070080746464566768675784175999353852806449396133167446166024677272159679621021498, 833041669800023469645590427252201010271359301606957320321895266045843276839349205035463492407478769215228624977243932482),
      (3395728099265356665157876895914975457092101776051106875122532851339061848799840332957329061433259115307254913669381966578, 2594647312642595523488046490476515549851594488112213617198306074559560351220867275109920989845178607727039149969105876716),
      (38015631298457544944419267034044199651144669130194663607686844850353902683596369944437293776545962289691408291610666967, 779781889428743685779392172870543498712603918150789199481438665827629495291966135103621896821702365449773770356199342657),
      (1555391147612326391628700778788958328826680145405300074269737856992592057174765688733228634531577183593007817232058368572, 0),
      (3430612982369037935670725978894960643042062059651353781623357359917204562931506457769898551196090676822296476518729332992, 573050870184362825182174907073661289335957879698785964549094489735372495482854385498487976291765407683405888214538073040),
      (1694664094382036806437821055558652003370168561962256050150862988552864380846073450995047981139279177430505289432331297106, 0),
      (1166568310337559363989027754447492817694110223520680292418280221074135567778729727926574623609523836195039811561431752296, 1220216980993746025169650470184323103877533796210829536779266356535166097712595324980838281807910505855146690343709507966),
      (3478487166505248133091118006679082049158312738630586398422178995075573750338677906939572498133472233936223117190351282701, 0),
      (3042619960223606965914158984044018541359783044042475547226271436769039329336686854639256660479667117742643650926174991360, 1305254214423481109314779391485159562180875604300810144007420482733092515171361726981307863567197996804808984394874986336),
      (2018108018054447860882227486966226056166394180301812379462605145108278094962217376843391304096951517106928017875173992949, 3264653915805861583747592359200011001721308267232977395919649744490049938232875113432914218192974214881002698921218256043),
      (269847390014431476882707990453606150687639725825648741326927226414059425559761376265075210452327956584860220122316801139, 0),
      (3147987539862584137556169427336170895511618492671632185633748103890203694424089001447917809167774226350456665936832903861, 3516389698335109711561481526475047309720441624652721470056241538874419771332419652627264465278470967814847889402485240934),
      (885908806643505530773900263585607569093011218293354453204096119495090481771469627673561163207501743291865875300210419084, 2098731586558223195670674419979461111147469788298184902999554064371309198841336768320221246260745363517289377015378483866),
      (1713513185319861803172520355308708352678869492911540658039381522675877034205896781772531640563651271651898304913251219828, 0),
      (1791088833043146080967261024667398884211068664440923057576381751742002322414290738623264900832758688853838084140743125306, 0),
      (2056737578715499513827062844244067555376162174729209941395094656239626819399712686147827231909074103913015891679540797435, 0),
      (3298497762058919716141199968768460170812671628705743807519949654735216242334606811181844987460017315039775491813553947107, 0),
      (668224799261415048197298393272681571454315745190446459645364117966308161694670122981033393335879520166672566720895942732, 0),
      (1863092766087057916701272808773984359530706462896969559034747823734351337830545545588801859014593893211100842091996076985, 1790731045889336425440780821436809121896959047569320822511885579197276053890866215874976399407051142757089751633066403969),
      (1025462322778738157744412181179303678562401254677218982547758570477249204454498583738800696753588466442180579873107348008, 1554405063169753361874586153686099475974468565845684947589407944528444106425627832891548226937091266929040719291011867399),
      (2793798938877708239045684771520134216631288933860829117711420632739909957533031230337692640985254702901026089499670013291, 0),
      (21599752032549487946328178200113295238953488693863142575555681549507782782733960023183526428361320824541385219626501282, 2018341714877550958984480559903412190276792890953563347257597693423475177350830112842285054335381335410589829673267733558),
      (584206634148201257459358298843400874365074789133312826169245335868935864993199837785714904983988055549911810459715132135, 986064294604314907343459541043967647299463647169527988394723412469324715877012424152774774467762083942932153606907459295),
      (1769304930506965940544742880566908981781965891611929165030484779488537145204846564582975804059150225272788456868109197452, 310001867977359270794139233831231681126754416439933292812651708096541720178302413292280659792099708470096395988280886355),
      (428920978045303506340665738908269057466135934933875751232832971943784017699341596424200374887840809332687536932278399398, 0),
      (23919754879532557592495336822476278286160485345054181445854998036836266734854237910793401102832429398440516614063804043, 1199581474857735102847429865915173726803418326445330789568854921707824431275228078518878943382146884997922357963807815378),
      (713221793982429885218059884615493654354723197961516745648948681882133642809595093685210799723841270556213132349893840573, 0),
      (2906498537282025166891821566094162348445020710142961572308157646543232372827861172737265926017721113609273316398268850555, 1702269188351928449400121763277206147167016501257942010174529360788005896439274622317583126742153843370870538750014804824),
      (2718297969829304542667925400939973150591029751258946033360737972777344447308572601890155661035872748436847539075998485124, 1352503360704673824207059092941413056590584236967558471997551993904172267150753431256173556100096482697270865500527695996),
      (1097212015479961420676003070185657557308653800684321448929191009936872888671793969146241556632497559001713765374912175535, 0),
      (1018316041319502692456802123180099832865455522077892341187707467081518846909385940514991077059503862745172146266041004338, 2610213840897203754912129594762257295765243615692155992991394309458793617054944486373118477939137527097663723390569844941),
      (516783587548203477737179697853099868587861045728467837594432422300766749518809479365630266226226924283460477842881013660, 3236814589021865128933604867665910450226816029553447402873260425456843302964706951040887297238973063890172229736555821551),
      (25968942458953987417861966238792433800345259357756068267509400870720836825741114839306420190296780356260616775737207677, 2058724589807920182611754360653759320349954516955548674002459967472537932752570624572473492965090175249878594435207954985),
      (2508644795137594502179802120948469312816768162099759405049084943783126116895169198152257188329101956041637685496676920006, 0),
      (2588242985062173797501982220794207230110942347925496878787234144849518727037661583462133616573896679664027951431277811827, 0),
      (3137038628170307240767813599882377794109593430388979679522037604908469634971091549079617519598922607708091498312180905216, 0),
      (2011523846870893937856403387513812981397503721637730796269732027015778124242511401623024852227809771549126700037395265532, 2088392397964592177001327182532723465333274455075763650682782018344956093503198060578699794237135587859113058672477316833),
      (2490794902673194404490621463239373961370826613658063210203081916833372255638499713284294191363725622642906353998076817549, 0),
      (1662763143212979183968317886179565669278402576110384709335482163681027787767122406748932633019940220754274140434295055030, 394981119633220887608968176265774970069709145608536939979218038660500086468073273461062644420883656224967744346909716263),
      (3119685778320797639398344074253693100584481672941494779964931632890018763627439232757622221423984467482568709758303513167, 0),
      (154857952704857320585948785081827436338435749832260474296168487244779265538640542404200494936873794158325116072999788222, 310976899976071538116591639590396993180771547194969730987822930736582997772879022691467890070049825862174033259848814138),
      (1527978742299054012559123427063845221673039796223908603772872069272500117801524350794829301690387701082992778662990918742, 2109916368566006175762296287192590687491967704691394409743168008429246869721413540086526162995325384948392922141738239527),
      (2458611595024940681384032123289716908661229451980276737664886535888539836590804778528442855046426304936747229874751831475, 2165503874583260795205061576623164319275140883855980528115818124229602345299507125755777953788454975003379074960083645122),
      (114092384765834003301361867973908110790267256060467932089562264405709433391186915074610151134905028463152980391200364789, 1692709894196673815092263153709835949918740513666050077337220796134391964901424148956477044956722747245786377490215542435),
      (786504765443778627168271941457956123735107686646533969843871207907052923224357863564011666331040385368593907540445102807, 370027317412146946188512238798464932971288699652597122050212239893645704655900199132773756693031494375038389358368370781),
      (2048948571975159621109309419571646908527892919253785233062091724054818661285408008826899428650913084510097277381439215347, 0),
      (3090642611890737861874373095247451683133288723170863547345150278988502859647537255244737791315040425751167093853564910122, 0),
      (192613388492268217970462141117054770034055670289324413245056327777024325979855703483309449408521350928914526392022400036, 0),
      (2376613697942841408189677024847391295135028636582007641382756750447729959870933414921428938764802220201231535934315045420, 0),
      (2227475953447873681603150294557544861828586790809946699732964939226690701535495707686126336405728389168822783499823008219, 1431997963386896962224781238715537528134755679824440635457119713272062177233181857892236143486959317249748881214125741135),
      (1196492711642849449154144053598953968838157102277579371801993775271910126078494424131378465920109773969025228151002228126, 0),
      (3106730327409013568512572148396321104578397857591016344884153804000006433142931295617569412109365321529099134251296773765, 0),
      (62165996208129377583841788530321176005023568194614170882108918258516363286777056039142743351441885267781195873979973510, 0),
      (601298829987288421760345553164570680730157082747153920969775115072107277802349256493866802018441144113743764807886237542, 2487794553169350383662307319953497879965498735009831191167869209944415180545104402454829437787409337963933450543641284438),
      (2452466793165345822382423752474420787793354568791717347151125832224054068130395182424418865834918646899209189198289297142, 0),
      (152744827528365394545811639018005373466582149954168750276930904986326183804475214250118162040276243995309754371365586334, 3399151599175340020658302191608584368020357047393244674483879960968024543474104671748056082670112984245790170092578170487),
      (2341106288650844249982076488263605074655197892672030111961825290175095841312128360718486734142816257789255311351175234976, 0),
      (2978950195192235387903130920245347695801312407215674569628960978005882762713253683146585437065863113420603565562641764655, 0),
      (3179907306505626141899751518550903517817561103807397348178431499020511006536024818075457549258301799491005355498510230912, 0),
      (448826158917454104855896188005020271914381048885838801969193890214833502264537282092501944889167170739776931953727709640, 615654313491734290933196796462284004493076088766392876993712778673095104843165035721117669180072958169174514218576002794),
      (3187645271828881178997153203057550130603076179430559457315055216682073782301611800462221239924970165572424220461336807435, 0),
      (2909735586163460961353470655857770971914943345942604224088457783956418098826260549655229249464813270985934895171821436045, 1364273964296976797656670696007107749240428576659321048792937873490503459134946975378476814613400445805474185351376992755),
      (1491012657514381463255173500681636575290697023951299404552980928870935399676767715823037096305261565092740496909230963366, 2568463192755915301471532024490966870541008126194702910778233833592020424355506473479281638239820151536054125669496206260),
      (612751287528738614975975303367989795037327946198443057419857828103954086083138465925729651719758719665123416672063704270, 0),
      (588444426921045163031693697453943708606986898006630299947294995003917865140337213697775119058030262102318180308750692238, 0),
      (261863746409799569890853900755732044607822177676913613234333224791227106236937782367811187592263498016784848300340471017, 0),
      (771245575655948574783357695358517707805976072230274026701815799842110231476263171649892440329018706622211777660937114573, 0),
      (2107219899027458500605384046507571902638837320283822505608859688344838529849514506365766835827635627427692364550407750957, 1223163691363023367386719489206265914898690074371606532655249000615414314642292233160723790794048291359906597773673436568),
      (3290118755050414672818973073155848913489617170428196870501881931295034582178787965514298006133876028079652993269813031424, 0),
      (704904847422581615562325438958495948224199493728266235106510190377590486705324356522272878506547265707110181510614580618, 1171953593659078486081627846954431946904996252483812031024628324677273432308108251756272924702580589728557673752861501088),
      (722226522045142620478005033257080597802878064965561013192093680554968195722577971038915182722588493438341702183811707406, 0),
      (2862570610982045860505699538931381397316678155523940333156233964548398990107586746626453228205024164596586840453466377777, 0),
      (1613451362257783497071687059669012793599452784615436525283797559141969356884717204950103292817465277303898082539388293591, 2270199787839261520647552400647912498038170489163810936808874792511552810186724657864120188834232097573215666605499778475),
      (922784232912263994231890248359521438280080910985185391762100904322335602835179113219494518132499828979529827380527716983, 0),
      (2331772159802255442411847983451473768084219473872764346569693181510259071879380427194054111729021658779932394397568318875, 0),
      (685353582570074395406520801776805507701906739250053792470359983710491926202247634796997989394062795067041933824625280631, 0),
      (3131670634701496340897327053843240633504475345227137110296779446633240740161811167189586465220606722499976568381856464457, 0),
      (2180870135687852108666730116799725542817062005585624834894506312080300772981877353973467588792693563872154154989427963050, 1212700435822601014316201562021822931617985962781679946260641448354675415077402301804908260883302841178229880413099743878),
      (2926430671506608781820708630908784107502795374978758231538688674337780746386088620324318090637382817087665907631059196016, 2342061168857789308204891851764057427727330791426978064574811987517595942773590506633855034766528990999026218856038314954),
      (1326441937892550848605220175729076655577448378657081857425540877401700261527292915061319213012358090006711451408565314684, 0),
      (1711776544527173221021876005281118802736259474648719829462362610305164925953236058180539496498135919448836426461571119809, 1999304815796956265834097592330270578258743747169361542448551391637992854492413634902399282095426440751394202493470696137),
      (1891235994304390298105317316366779550219417429021119972457540796875018555649429659816209465615727091535664910750830818963, 0),
      (2531642426066552188560050740129009503720199105426559943804818603673095539417251061565403304638462329258874367848073044914, 2012366150334664213950184969767094435653728298435218027743304467018439156268920710972013680631301472306465346591480314249),
      (1784015808950116810881884841450405738777519190547211175961964125292151619001853523045264589126405871457083588096955275112, 0),
      (1942284501410679807238166300391289817549697388874659065835275923266803108524901410919783106479472294551252559661000856491, 0),
      (3063970650734035614321635172840766085522656823314937244298368835201626339403229297716440712714841371761792346145759342661, 0),
      (1317575823471340501935105356752446971131270241937628043911795231203787005809739854537283100546672056901794527070930764469, 0),
      (2826761440237760447865850779285579842153459689408935811215976101483263920138717757715076568781790402330973860974095765375, 0),
      (1014427739720004388088499613219527681943050192393926028017474061310778086571064320536232534469481304914835808595983692912, 0),
      (3264661225267129481956589344882519032016546368529109917320244801613199954723460036533305517459518902107229701443934855222, 184188583787473029959305853530998190015370111058064127890280156563084616578337332253269337069823897243154436702850807829),
      (1044877864057524663852127554331606929798354655412396832823849933892382131582574803332543707800989851478353987476219145844, 2047039094884991670079649741977048262276309425838633092049738872544568984242448589113040640113208811150820631968052294201),
      (379972504911512715426684340843434910774685414001822865190544395858548196664822691991331963878735810445271407440705185509, 0),
      (1359364803451455999351001416232419154907976379092978038076689828162394602577259898201236366361139710803307526716575969890, 140164079373030387483570299211688479492352338786395990982996534670867930614159149337898882719660225071545692614570654044),
      (2386678104328113049546431897981016083706628004200916149205860932938792212471352871141779337509742943954945540686531333245, 0),
      (2237320340726918703873640820591918149557579523180599495843268562416554117715265698614877112866384182646202476414350790320, 0),
      (97732137105583390273023531213978439904040423635711182290946730340117930937933167442566879077973257406902553190148296876, 650871432198135295652625329979393481000591093584603567787995405417176013186930709346503369352418542025025422122164286258),
      (2502673465226069657421311806956258865427494963329867202594198376091733390211955615932103204335332497829096152051167589079, 2450067465013994379405016138066344937810316691111334577884540900791732913753398800264699214850092933689324445401560549607),
      (1871205308561526487338441808805568771347862735108969201740376763138898403483741524752874806619022678585309127344708342039, 3152898624224059257789942017623857831845727446985316913459779243428765718977186890617183791543574375640280298291048370813),
      (69790284520360744205971018513728581027808662663603143938291864252080633850664857102757159624117574557008672446392941051, 1686687090410283515313187974771293377103199912553152997496767886714535063933166852087540134278185026682804592376150499854),
      (483847900584645051940366784274590688166388834125148941315910483816144324826689197797992436581358368609904746032036627098, 0),
      (1887500467522334757017064136198110007268894089651418785673516521841209000438459356981978196577975016615605171911083800301, 0),
      (3242347013272440918297320433696553983703999991367279869720349289118044140248862887234671361914879035436345004511370181397, 151938270491207100464238606051389659797771195230536126859173201593471151538883299087650575444570031505201968667242631471),
      (1436699704414902607826069183075577999243897160743374118735689910344878053517781166646897032556763711050253456079833033942, 0),
      (643298812204360404339561646182813285081361277418753786859547652946755678902055738695818853246902715745195319691528822628, 0),
      (1272355475928169864974890742357540360463556150093681330684175873336635977679144738243645283986615782953624053888880481982, 1736038620915602578565101251828511852859352771097381591731316990743859246262283037899959185535929463174104340985879886527),
      (717937577763344469365822265034225763676336999352649157599276174605589404589390418094528414253262456473304243990517811051, 0),
      (995391406757059334510367066014133190715869286055835736284617413485700845987209897508866471711372976236621980019914081647, 775877764558465652709492259966258270571697048404866827316666453550580711235405869592844272512652404190837775361647102201),
      (1632724694303607991677972598443110842382637456565441339623740061937024765635793503863254657682191566080392815590541793068, 1383582217091311121891311649854962027071994791309961124852371244931984331358382636640930105473685302638854919534023243422),
      (790545913885843838592486542516731448434087673868745368288154373031644279370196325273838365505428483703689779354465834838, 556568071655700761125228854284723426453730353513920447643335820589964146652127357777303575927984456923426686279539402147),
      (1320418147178494804757616211458591203346514724936341366934807453179727189114081396679828282063651529859482927298456037453, 0),
      (1127305948309251788055808920696645965039419466422369053834693265550024341626638274801195575755078672298797186301229978692, 0),
      (2159464366342615673836384371393500127369351334394637796501199398398076551494525271767839553559204058324886168830386638221, 2629959011839499444565902874844461064276564009298140738911141671782290624280265205389422091892367017519496981482332832665),
      (3072047149890487254826888684988714460906628908339701798848075641044278786500725532734225930149205255704486909179601578112, 0),
      (2566623328689458829930542101675296301760826450127606459107086258861826256466998538627271307889338722292785021626598142868, 139171021120675986336807583091427896347365541489958006080960547367815792111574216776170443468407385363431454159594812700),
      (1539565120365565693893087379625267935226160159291655169781885259371509776986786739631958596024529471463530673379984141121, 0),
      (2894843840060969992204731050628614226514723554521519653664138884430454870791072563128729869508031355863463205177694147015, 2922375132418052191672485445944546270378915066888949795909168420594321679371714796404643651912129441570874504575073044394),
      (1875603872303816057941758723649080581696325302099259549167006597327055126618382534631642086428917162105643614670795683695, 0),
      (3446033733183438774028606375644397818481579656377519014636514509429286546225741812883534258745079427320519216315190791990, 980787011001894298210790763819673569198691935559297923592285470773603221021407460063331618242572761159634115275162453640),
      (203546702460781701215261340839176925470370068065529702106793869471700147436874696280331308616487195320236064795279637871, 2912757637430649953462037545174340275971739563357014544629791490086017953499577447093396020360804098035083379599100083269),
      (1725697705846122922285297441128225303982850067109764533183093525055049512148061575555303113265838210823407951607640348068, 2888298317433165997875605168389994885246818263259919307882361308138839669439622955970809363158244453870261398352219255808),
      (3066780468999264942441448463816441800696933852068697994434836350142272897795641154922975643333671499133073774131039836142, 0),
      (2884597104929845649913939415314340891691474130090387589412727184436572719917081273506408005369815393223407438213958703709, 511695571372145268134016016054973113295870532477567316794816030040881770908075805059850756090235552423861043047470803879),
      (3565866517616905781241817245330012416386389716470354091296477589431754911660036851901978412275337056483131652527043820709, 14891128857769706549723918766145706886517180120206567815189368301687249775774313995182131104676127071645141258098776724),
      (2295226183767524725016551752672716396852437916217069708491584357518985457119844781580438855982650952572700721271457600654, 0),
      (1238602902204119985690008631021774371309534913342091071171348488226085412948952187859120293890314449742448589286791667133, 1720573529078681935748888177475860600141429178994578146983650058933616559281460690792190666690842360661404798220991134731),
      (1486235084005723516398554490381965260504188020368800071288627067280930540192420070341936093266583801430453081094481134983, 0),
      (2820195726975906504312421454978702040924942709346016575966256432269385990061666024079330969738781348790032566760305396290, 3491284792281351433844784459709609890570450795029246686997752276660390371367290015866781782960601726505279967552774465536),
      (246681107835798030178231438860724781973197809054550308498344565665360479694089201847996692916421738534580859769172130279, 0),
      (2721307427986753632844924874893595037415956351887288841872310027186112524065159211146886027776039026519483015792983437609, 826397854591669340142809971975396304564951223421828743282396978567890759790252247127076415342293628004266387638495665029),
      (1737412418373989099672984412242929843855104584601775801397808039216907127901403756217888968001282258080533444336208487298, 848658220535382567110486577573588479890978746817704899777392556173409020128187471705975637325120624329580261270801729904),
      (2499069614910865503954779571015037033488067698278197816566207833201360855988266234928797181593222774395570719405480936897, 0),
      (3481262553548637937740625531546991687501695057971837989841070914853496400153368339216765326457775038030556126341828351031, 3234621001405861314657036700970978553138544721788120820989081427931886802402662426415755976589382888393205962806207209589),
      (3072479172738850382489228132527226397202262320267822286499638171702839480603953684241554060819579116936127224580797515867, 1752824317936297085402593713650648405247368506553080001261826633653117949750860330521422951094906226692564489368701866931),
      (131093770446951026026105856283300559793782033644262700178044177304211381926664370257029520984413251540265426559229351278, 0),
      (3314469504808995473360001353516074749974784983030893102236259604111072710461073268663696423594041656427760395301808913488, 2006837347766074242459404659151379309436548744304149385651442623084153522418749808759252188982991554886214140547077176265),
      (420044743977785133723329476550345029532046054438882395295713606590551690510830130889943598784895512842956019208904514008, 0),
      (727393582249154039009406535116202085321466536869682445669147658531206620453579754207880588187419967519260391723479240566, 0),
      (2025593973180274536214754936065116441660009212031848621464721841233457415666009801409720643419367978455046973849569939417, 3245318258402518881315367699096500541197234785408133437751152052537720565870791676157468324200951996807910181253636250553),
      (281789417523711270566734186665042038997020533246555490773100710990397930313055601326603076395395561409262723074374956118, 415105434001516553806990867082630878571501448619150751791058118094375950456566935301659163314113752760973793285961620498),
      (3029774998395070095457686129675810748537643915846327905865259885885568872561409909785279116930299659682513297025788383040, 3253753324579761670616666310280031918490908130726387611439690720257039665612894100237957785396125785827069341037588333356),
      (624980550844298497695910573946209240578009932217213928914812713500662924771925939944896518657340513312705311775696773541, 0),
      (463861946690214324247198124088451320832821440391336747870061658492654331784108628667664341098748449433249562808664629685, 527091863901052010797453372233640366228474676281097430092185356318366104070079610622089167238414493265234739592990318452),
      (1546405956568791938403020535355219409418272558273258998741928001018691873368823205546762098431233041987032612242744113301, 0),
      (2118363278390986848808277619555921291209816214347232660606347631493829678882968340319827126123916749885353056842352615464, 0),
      (2342769170197207943100889597721568820039413490638704736462435557733668946378227504461490247221598678669154610947539116851, 0),
      (1839728773107768837052111431084869542594474633269807459461332283237623251208670730606652828097649643656215891856258507528, 790131686372788520853212244563754819652352234256338876924841238851216155437703188305368673205407203735918277737681261977),
      (964890418867785722647435410572312127363023301534356377583372584184188802678659324303381250170862072899466785009119481037, 659193013076691290545848913395403882041567080616598557815144939090437102944561779731384723659357205878326049564940585349),
      (2086410297611304346813863447749513998303425065008370570237068554473789233255190489039409810504261789296440609961576763441, 754658692928597392361835277041131448632316239800368734740104475437668200173469648767144047202631431263694760715146641734),
      (678101975634881398020464639219274610054833378569274416775126426234149705504133027441947701676367243463403842642795087281, 3059504456243646237642865559338449362463830381031652166700592653719558776807305794357538758895062067410926459637815679496),
      (717727402310733449517141539079979819614439113947886033514353408835356200346952186479614464923749517439719469914102032387, 0),
      (3194205079668222261334847439660280528805617931437969614097161810555083548689082581686927106736862490275492302972406194750, 0),
      (2122551287453124081625858546779093877774386266493343818015941551228270837752499999958901628245166840809357731174468365962, 2791063479753712273891253985896770427799658830479180977101039638603907637517725312009616908272406400329370779562171179062),
      (2555229806890733972562694286270516165648030693692877885070034618542952285259793494578985528194574813571194221847273743527, 728290309013995317084521495791959871802067458438722155262590342866151925899145006597008540839890193377001592708507369972),
      (961001608311934365121271329324501672651186239320029186754232416587800445493925673306255386084611441114667893586994032140, 3347877641678952346967937341776124559437320851373229991667570607607760299362183731040016492991405033987917247190510936914),
      (440549477445104969705317062115392762668230382901486079084226012491063707588513852759660370745992301251381051696640769133, 838359151518253418601372228077460565599511317358006286567274641857971454623790340385320602284040084692049764821211980967),
      (3224919481975375985661757300277923568082575403980552332356502063484749082363629569220638080370779294674559369498609931796, 1221263315135662116298707966524521771709421939062170344665898333081704883451156152845819072302430294117440092618105248009),
      (2789327744328890373151880559724552345322495502165445494776484674858895442512694384277616763531588558997497353675816645567, 721132072252238352377933705060936274406651321633944174378776318157423477153934246037477168494598384229100999612186837881),
      (1401302971025565250520842680166476244107381662363596896850295257127491602444725188066234691756044072793586956847360794296, 0),
      (1178163178723284555378860119300592360512830109016706514056467738337588485845010711909458939414421504318008507478025763767, 0),
      (0, 0)
    ]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def factors1106 : List PrimeFactor :=
  [⟨5, prime5⟩,
    ⟨29, prime29⟩,
    ⟨113, prime113⟩,
    ⟨317, prime317⟩,
    ⟨2213, prime2213⟩,
    ⟨86269, prime86269⟩,
    ⟨2454574823653, prime2454574823653⟩,
    ⟨3984238283369, prime3984238283369⟩,
    ⟨27737993550233, prime27737993550233⟩,
    ⟨381364611866507317969, prime381364611866507317969⟩,
    ⟨604462909806215075725313, prime604462909806215075725313⟩,
    ⟨3905882319245789677968338961726814899057590774820715155192889264170639572458833909055070113577826696814298234936017, prime3905882319245789677968338961726814899057590774820715155192889264170639572458833909055070113577826696814298234936017⟩,
    ⟨3589281278010301346831626604501496699375685971634158217861440183129388930817982442382454620779876408285132972483851240449, prime3589281278010301346831626604501496699375685971634158217861440183129388930817982442382454620779876408285132972483851240449⟩]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- No prime pair above 73 at exponent 1106 produces an odd square plus four. -/
theorem no_divisor_search_pair_1106 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 1106 + 1) (hqd : q ∣ 2 ^ 1106 + 1)
    (hpbig : 73 < p) (hqbig : 73 < q) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  have product : (factorValues factors1106).prod = 2 ^ 1106 + 1 := by decide +kernel
  rw [← product] at hpd hqd
  have hpMem := prime_mem_factors hp factors1106 hpd
  have hqMem := prime_mem_factors hq factors1106 hqd
  have checked : ∀ a ∈ factorValues factors1106, ∀ b ∈ factorValues factors1106,
      73 < a → 73 < b → (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by
    decide +kernel
  intro he
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hno := checked p hpMem q hqMem hpbig hqbig h8
  rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
  exact hno rfl

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A candidate with least common exponent 1106 is excluded. -/
theorem no_divisor_search_pair_least_common_exponent_1106 {p q k n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1)
    (hd : leastCommonExponent p q = 1106) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  obtain ⟨_, _, hpd, hqd⟩ := leastCommonExponent_reduction (by omega : 2 < p) hpk hqk
  rw [hd] at hpd hqd
  exact no_divisor_search_pair_1106 hp hq hpd hqd hpbig (by omega) hn

end MO239499.At1106

/-!
# MO 239499 divisor search at least common exponent 1118

The residue conditions give 1118 as the first admissible exponent above 1106.
A verified prime factorization of `2 ^ 1118 + 1` and a finite square check
exclude this exponent.
-/

namespace MO239499.At1118

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- 1118 is the first exponent above 1106 satisfying the residue conditions. -/
theorem first_admissible_exponent_above_1106 :
    IsLeast {d : ℕ | 1106 < d ∧ d % 4 = 2 ∧
      ∃ n : ℕ, n % 2 = 1 ∧ 2 * d ∣ n ^ 2 + 3} 1118 := by
  refine ⟨⟨by decide, by decide, 331, by decide, by decide⟩, ?_⟩
  rintro d ⟨hd, hfour, n, _, hdiv⟩
  by_contra h
  have candidates : d = 1110 ∨ d = 1114 := by omega
  obtain ⟨_, hprime⟩ := exponent_divisibility_constraints hdiv
  rcases candidates with rfl | rfl
  · exact (by decide : (5 : ℕ) % 3 ≠ 1) (hprime 5 (by norm_num) (by decide) (by decide))
  · exact (by decide : (557 : ℕ) % 3 ≠ 1) (hprime 557 (by norm_num) (by decide) (by decide))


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
private theorem prime41 : Nat.Prime 41 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime43 : Nat.Prime 43 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime53 : Nat.Prime 53 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime73 : Nat.Prime 73 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime83 : Nat.Prime 83 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime101 : Nat.Prime 101 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime103 : Nat.Prime 103 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime127 : Nat.Prime 127 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime157 : Nat.Prime 157 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime173 : Nat.Prime 173 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime179 : Nat.Prime 179 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime193 : Nat.Prime 193 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime197 : Nat.Prime 197 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime233 : Nat.Prime 233 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime251 : Nat.Prime 251 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime337 : Nat.Prime 337 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime443 : Nat.Prime 443 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime467 : Nat.Prime 467 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime571 : Nat.Prime 571 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime619 : Nat.Prime 619 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime683 : Nat.Prime 683 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime709 : Nat.Prime 709 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime727 : Nat.Prime 727 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime829 : Nat.Prime 829 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime863 : Nat.Prime 863 := by norm_num

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1021 : Nat.Prime 1021 :=
  primeOfLucas 1021 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1061 : Nat.Prime 1061 :=
  primeOfLucas 1061 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1613 : Nat.Prime 1613 :=
  primeOfLucas 1613 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1693 : Nat.Prime 1693 :=
  primeOfLucas 1693 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2237 : Nat.Prime 2237 :=
  primeOfLucas 2237 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2333 : Nat.Prime 2333 :=
  primeOfLucas 2333 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2539 : Nat.Prime 2539 :=
  primeOfLucas 2539 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2659 : Nat.Prime 2659 :=
  primeOfLucas 2659 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨443, prime443⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2663 : Nat.Prime 2663 :=
  primeOfLucas 2663 5
    [⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨11, prime11⟩,
    ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime3691 : Nat.Prime 3691 :=
  primeOfLucas 3691 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4021 : Nat.Prime 4021 :=
  primeOfLucas 4021 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4729 : Nat.Prime 4729 :=
  primeOfLucas 4729 17
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨197, prime197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5179 : Nat.Prime 5179 :=
  primeOfLucas 5179 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨863, prime863⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5419 : Nat.Prime 5419 :=
  primeOfLucas 5419 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨7, prime7⟩,
    ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime6367 : Nat.Prime 6367 :=
  primeOfLucas 6367 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨1061, prime1061⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime9091 : Nat.Prime 9091 :=
  primeOfLucas 9091 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime9539 : Nat.Prime 9539 :=
  primeOfLucas 9539 2
    [⟨2, prime2⟩,
    ⟨19, prime19⟩,
    ⟨251, prime251⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime10211 : Nat.Prime 10211 :=
  primeOfLucas 10211 6
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨1021, prime1021⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime11621 : Nat.Prime 11621 :=
  primeOfLucas 11621 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨83, prime83⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime20441 : Nat.Prime 20441 :=
  primeOfLucas 20441 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime26591 : Nat.Prime 26591 :=
  primeOfLucas 26591 22
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨2659, prime2659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime31069 : Nat.Prime 31069 :=
  primeOfLucas 31069 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨863, prime863⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime31147 : Nat.Prime 31147 :=
  primeOfLucas 31147 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨29, prime29⟩,
    ⟨179, prime179⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime41113 : Nat.Prime 41113 :=
  primeOfLucas 41113 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨571, prime571⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime81689 : Nat.Prime 81689 :=
  primeOfLucas 81689 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨10211, prime10211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime101653 : Nat.Prime 101653 :=
  primeOfLucas 101653 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨43, prime43⟩,
    ⟨197, prime197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime124277 : Nat.Prime 124277 :=
  primeOfLucas 124277 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨31069, prime31069⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime206249 : Nat.Prime 206249 :=
  primeOfLucas 206249 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨29, prime29⟩,
    ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime283741 : Nat.Prime 283741 :=
  primeOfLucas 283741 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨4729, prime4729⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime483709 : Nat.Prime 483709 :=
  primeOfLucas 483709 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨173, prime173⟩,
    ⟨233, prime233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime490993 : Nat.Prime 490993 :=
  primeOfLucas 490993 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨53, prime53⟩,
    ⟨193, prime193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime500177 : Nat.Prime 500177 :=
  primeOfLucas 500177 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨43, prime43⟩,
    ⟨727, prime727⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime667487 : Nat.Prime 667487 :=
  primeOfLucas 667487 5
    [⟨2, prime2⟩,
    ⟨83, prime83⟩,
    ⟨4021, prime4021⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime751301 : Nat.Prime 751301 :=
  primeOfLucas 751301 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨683, prime683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime923869 : Nat.Prime 923869 :=
  primeOfLucas 923869 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨2333, prime2333⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1005643 : Nat.Prime 1005643 :=
  primeOfLucas 1005643 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨11, prime11⟩,
    ⟨1693, prime1693⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1008937 : Nat.Prime 1008937 :=
  primeOfLucas 1008937 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨173, prime173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2945959 : Nat.Prime 2945959 :=
  primeOfLucas 2945959 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨490993, prime490993⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime20024611 : Nat.Prime 20024611 :=
  primeOfLucas 20024611 12
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨667487, prime667487⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime37565051 : Nat.Prime 37565051 :=
  primeOfLucas 37565051 2
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨751301, prime751301⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime101130983 : Nat.Prime 101130983 :=
  primeOfLucas 101130983 5
    [⟨2, prime2⟩,
    ⟨619, prime619⟩,
    ⟨81689, prime81689⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime374950561 : Nat.Prime 374950561 :=
  primeOfLucas 374950561 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨19, prime19⟩,
    ⟨41113, prime41113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime830182081 : Nat.Prime 830182081 :=
  primeOfLucas 830182081 19
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨13, prime13⟩,
    ⟨13, prime13⟩,
    ⟨17, prime17⟩,
    ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime5999208977 : Nat.Prime 5999208977 :=
  primeOfLucas 5999208977 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨374950561, prime374950561⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime25996014307 : Nat.Prime 25996014307 :=
  primeOfLucas 25996014307 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨11621, prime11621⟩,
    ⟨124277, prime124277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime99788384837 : Nat.Prime 99788384837 :=
  primeOfLucas 99788384837 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨31, prime31⟩,
    ⟨3691, prime3691⟩,
    ⟨31147, prime31147⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1384249393661 : Nat.Prime 1384249393661 :=
  primeOfLucas 1384249393661 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨20441, prime20441⟩,
    ⟨483709, prime483709⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1759217765581 : Nat.Prime 1759217765581 :=
  primeOfLucas 1759217765581 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨11, prime11⟩,
    ⟨31, prime31⟩,
    ⟨41, prime41⟩,
    ⟨43, prime43⟩,
    ⟨5419, prime5419⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime2768498787323 : Nat.Prime 2768498787323 :=
  primeOfLucas 2768498787323 2
    [⟨2, prime2⟩,
    ⟨1384249393661, prime1384249393661⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime4601643617399 : Nat.Prime 4601643617399 :=
  primeOfLucas 4601643617399 11
    [⟨2, prime2⟩,
    ⟨23, prime23⟩,
    ⟨2663, prime2663⟩,
    ⟨37565051, prime37565051⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime331510438796651 : Nat.Prime 331510438796651 :=
  primeOfLucas 331510438796651 2
    [⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨467, prime467⟩,
    ⟨709, prime709⟩,
    ⟨20024611, prime20024611⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime164138357610720001 : Nat.Prime 164138357610720001 :=
  primeOfLucas 164138357610720001 7
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨19, prime19⟩,
    ⟨5999208977, prime5999208977⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime56895628984182809549 : Nat.Prime 56895628984182809549 :=
  primeOfLucas 56895628984182809549 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨7, prime7⟩,
    ⟨13, prime13⟩,
    ⟨13, prime13⟩,
    ⟨43, prime43⟩,
    ⟨101, prime101⟩,
    ⟨2768498787323, prime2768498787323⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime649987590897077280821 : Nat.Prime 649987590897077280821 :=
  primeOfLucas 649987590897077280821 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨1008937, prime1008937⟩,
    ⟨4601643617399, prime4601643617399⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1845559741626179594263 : Nat.Prime 1845559741626179594263 :=
  primeOfLucas 1845559741626179594263 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨101130983, prime101130983⟩,
    ⟨25996014307, prime25996014307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime14158756473293001559237 : Nat.Prime 14158756473293001559237 :=
  primeOfLucas 14158756473293001559237 6
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨13, prime13⟩,
    ⟨43, prime43⟩,
    ⟨6367, prime6367⟩,
    ⟨331510438796651, prime331510438796651⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime19496924057170673954415143 : Nat.Prime 19496924057170673954415143 :=
  primeOfLucas 19496924057170673954415143 5
    [⟨2, prime2⟩,
    ⟨19, prime19⟩,
    ⟨337, prime337⟩,
    ⟨5179, prime5179⟩,
    ⟨2945959, prime2945959⟩,
    ⟨99788384837, prime99788384837⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime922997094523433895093910819 : Nat.Prime 922997094523433895093910819 :=
  prime_of_curve_certificate_compact (q := 164138357610720001)
    (by decide +kernel) prime164138357610720001 (by decide +kernel)
    0 1
    343626642896706612537739374 462198821188198155851769880
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime55246311476533253912643113309 : Nat.Prime 55246311476533253912643113309 :=
  primeOfLucas 55246311476533253912643113309 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨23, prime23⟩,
    ⟨923869, prime923869⟩,
    ⟨649987590897077280821, prime649987590897077280821⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime12489611695374553606753458421183 : Nat.Prime 12489611695374553606753458421183 :=
  prime_of_curve_certificate_compact (q := 1845559741626179594263)
    (by decide +kernel) prime1845559741626179594263 (by decide +kernel)
    0 1
    5593096045107169175950328576343 11557796203174423901942602498905
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime106892022621906605190319437370127 : Nat.Prime 106892022621906605190319437370127 :=
  prime_of_curve_certificate_compact (q := 19496924057170673954415143)
    (by decide +kernel) prime19496924057170673954415143 (by decide +kernel)
    106892022621906605187966577529615 1390483697106419712
    5791574207179211175679360988858 73851745210291290194716411782804
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime325329708903769304306977182183361 : Nat.Prime 325329708903769304306977182183361 :=
  prime_of_curve_certificate_compact (q := 922997094523433895093910819)
    (by decide +kernel) prime922997094523433895093910819 (by decide +kernel)
    0 274735188383203331571457961208574
    316244582095779943329741463773644 53134279242459500664553691679776
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime19085280270060224830153864637500523 : Nat.Prime 19085280270060224830153864637500523 :=
  primeOfLucas 19085280270060224830153864637500523 2
    [⟨2, prime2⟩,
    ⟨19, prime19⟩,
    ⟨9091, prime9091⟩,
    ⟨55246311476533253912643113309, prime55246311476533253912643113309⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime80169016966429953892739578027595251 : Nat.Prime 80169016966429953892739578027595251 :=
  primeOfLucas 80169016966429953892739578027595251 2
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨5, prime5⟩,
    ⟨106892022621906605190319437370127, prime106892022621906605190319437370127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime15745279881678605243977617710479381472909 : Nat.Prime 15745279881678605243977617710479381472909 :=
  primeOfLucas 15745279881678605243977617710479381472909 2
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨206249, prime206249⟩,
    ⟨19085280270060224830153864637500523, prime19085280270060224830153864637500523⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime381040611894864712232637483029155550489603 : Nat.Prime 381040611894864712232637483029155550489603 :=
  prime_of_curve_certificate_compact (q := 80169016966429953892739578027595251)
    (by decide +kernel) prime80169016966429953892739578027595251 (by decide +kernel)
    381040611894864712232637483029155399961603 629407744000
    222945113744043348924820391647081835035514 238113953325939057770468725883610936606767
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime574834143264904905790070036016148694273021 : Nat.Prime 574834143264904905790070036016148694273021 :=
  prime_of_curve_certificate_compact (q := 325329708903769304306977182183361)
    (by decide +kernel) prime325329708903769304306977182183361 (by decide +kernel)
    574834143264904905790070036016148694273020 0
    116979136804899651030579575153905469652148 18738843697893166233312636805862102966262
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime1524162447579458848931388462097868691977819 : Nat.Prime 1524162447579458848931388462097868691977819 :=
  prime_of_curve_certificate_compact (q := 381040611894864712232637483029155550489603)
    (by decide +kernel) prime381040611894864712232637483029155550489603 (by decide +kernel)
    481500859808859731394841679916834322624472 729759975683671523373821825831019055610458
    915875489631201910754024051839899561541285 56124881022208262294469600215010084072852
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime25234751765888934255874627634191076645220073 : Nat.Prime 25234751765888934255874627634191076645220073 :=
  primeOfLucas 25234751765888934255874627634191076645220073 5
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨19, prime19⟩,
    ⟨67, prime67⟩,
    ⟨829, prime829⟩,
    ⟨26591, prime26591⟩,
    ⟨12489611695374553606753458421183, prime12489611695374553606753458421183⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime8395225780112215530036425987050501407540349711 : Nat.Prime 8395225780112215530036425987050501407540349711 :=
  primeOfLucas 8395225780112215530036425987050501407540349711 13
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨5, prime5⟩,
    ⟨7, prime7⟩,
    ⟨2539, prime2539⟩,
    ⟨15745279881678605243977617710479381472909, prime15745279881678605243977617710479381472909⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime7784412786695578198583539685234004489548610135823 : Nat.Prime 7784412786695578198583539685234004489548610135823 :=
  primeOfLucas 7784412786695578198583539685234004489548610135823 3
    [⟨2, prime2⟩,
    ⟨3, prime3⟩,
    ⟨3, prime3⟩,
    ⟨283741, prime283741⟩,
    ⟨1524162447579458848931388462097868691977819, prime1524162447579458848931388462097868691977819⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime15352923913373891157011149381207469507770970228801 : Nat.Prime 15352923913373891157011149381207469507770970228801 :=
  prime_of_curve_certificate_compact (q := 25234751765888934255874627634191076645220073)
    (by decide +kernel) prime25234751765888934255874627634191076645220073 (by decide +kernel)
    1489844838942616207327244294331235764951201380237 0
    8962482444376372548489627953599329610442029635342 10745452851005982932205808532560560596604419720065
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime21491777997087271756893250526849283603303295260161 : Nat.Prime 21491777997087271756893250526849283603303295260161 :=
  primeOfLucas 21491777997087271756893250526849283603303295260161 3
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
    ⟨8395225780112215530036425987050501407540349711, prime8395225780112215530036425987050501407540349711⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime23353238360086734595750624852683807846633320487103 : Nat.Prime 23353238360086734595750624852683807846633320487103 :=
  prime_of_curve_certificate_compact (q := 7784412786695578198583539685234004489548610135823)
    (by decide +kernel) prime7784412786695578198583539685234004489548610135823 (by decide +kernel)
    0 19098949523408004195480566779923776896024279776902
    21487332860113511527503848640822106117349138227012 14384560613472991594355475635527445833642395112447
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime154652766105719612924981569723791457696288381889353657181 : Nat.Prime 154652766105719612924981569723791457696288381889353657181 :=
  primeOfLucas 154652766105719612924981569723791457696288381889353657181 10
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨5, prime5⟩,
    ⟨13, prime13⟩,
    ⟨17, prime17⟩,
    ⟨43, prime43⟩,
    ⟨53, prime53⟩,
    ⟨15352923913373891157011149381207469507770970228801, prime15352923913373891157011149381207469507770970228801⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime305316893384918360255075343154091820056354637075415422611911 : Nat.Prime 305316893384918360255075343154091820056354637075415422611911 :=
  prime_of_curve_certificate_compact (q := 21491777997087271756893250526849283603303295260161)
    (by decide +kernel) prime21491777997087271756893250526849283603303295260161 (by decide +kernel)
    305316893384918360255075343154091819991352925093358327443911 6378745995050415640528904257536000
    111512598492295647738584203794387267834092790715798558175819 135949187689742072025203288017222027220499508118829152020904
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime216854856712336399226211740473153834350557399608790619355473209 : Nat.Prime 216854856712336399226211740473153834350557399608790619355473209 :=
  primeOfLucas 216854856712336399226211740473153834350557399608790619355473209 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨11, prime11⟩,
    ⟨11, prime11⟩,
    ⟨9539, prime9539⟩,
    ⟨1005643, prime1005643⟩,
    ⟨23353238360086734595750624852683807846633320487103, prime23353238360086734595750624852683807846633320487103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime226239817998224504949010829277204756500259855784191956308188679 : Nat.Prime 226239817998224504949010829277204756500259855784191956308188679 :=
  prime_of_curve_certificate_compact (q := 305316893384918360255075343154091820056354637075415422611911)
    (by decide +kernel) prime305316893384918360255075343154091820056354637075415422611911 (by decide +kernel)
    0 219467228603446439199420634195665406651964204264847960116596373
    99028870484897700367316731474832241468245511460184921484582661 111812449614214835602174937660992842324346572160886263358179176
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime70406700038507683409572618202899818333727027487546832610546927298609 : Nat.Prime 70406700038507683409572618202899818333727027487546832610546927298609 :=
  prime_of_curve_certificate_compact (q := 216854856712336399226211740473153834350557399608790619355473209)
    (by decide +kernel) prime216854856712336399226211740473153834350557399608790619355473209 (by decide +kernel)
    69678038408694573327441898401601280271300836053570645604904451749987 54753531839018930155278936734435539928656853059914037201655361147158
    3233198112419223500473259091317451554028955234946301194289511166880 24924773486411106155079400993898275099634663915775351038551523155362
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime470966144004719930646415231436308431811246572552335222506037420504269 : Nat.Prime 470966144004719930646415231436308431811246572552335222506037420504269 :=
  prime_of_curve_certificate_compact (q := 226239817998224504949010829277204756500259855784191956308188679)
    (by decide +kernel) prime226239817998224504949010829277204756500259855784191956308188679 (by decide +kernel)
    0 1
    345700766654334749448637056208965918674992418350245998704617540149985 299825149283143146441975722631761126038728610278749807191849148538706
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime433869082773756151149258396486533289254338302525532881699681864965988739409 : Nat.Prime 433869082773756151149258396486533289254338302525532881699681864965988739409 :=
  primeOfLucas 433869082773756151149258396486533289254338302525532881699681864965988739409 3
    [⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨2, prime2⟩,
    ⟨13, prime13⟩,
    ⟨43, prime43⟩,
    ⟨103, prime103⟩,
    ⟨470966144004719930646415231436308431811246572552335222506037420504269, prime470966144004719930646415231436308431811246572552335222506037420504269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem prime59421461573850504006982847948661818814805487210212023402297579182507736713009 : Nat.Prime 59421461573850504006982847948661818814805487210212023402297579182507736713009 :=
  prime_of_curve_certificate_compact (q := 70406700038507683409572618202899818333727027487546832610546927298609)
    (by decide +kernel) prime70406700038507683409572618202899818333727027487546832610546927298609 (by decide +kernel)
    222477894120136898687216354184399589779834307395852539766355563145172492442 0
    55315975775549246756015834267210970469180957984859484443344520692408969770479 43798814801367460827337463821039532431304539447941219351356878622236989027936
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def factors1118 : List PrimeFactor :=
  [⟨5, prime5⟩,
    ⟨53, prime53⟩,
    ⟨157, prime157⟩,
    ⟨173, prime173⟩,
    ⟨1613, prime1613⟩,
    ⟨2237, prime2237⟩,
    ⟨101653, prime101653⟩,
    ⟨500177, prime500177⟩,
    ⟨830182081, prime830182081⟩,
    ⟨1759217765581, prime1759217765581⟩,
    ⟨56895628984182809549, prime56895628984182809549⟩,
    ⟨14158756473293001559237, prime14158756473293001559237⟩,
    ⟨574834143264904905790070036016148694273021, prime574834143264904905790070036016148694273021⟩,
    ⟨154652766105719612924981569723791457696288381889353657181, prime154652766105719612924981569723791457696288381889353657181⟩,
    ⟨433869082773756151149258396486533289254338302525532881699681864965988739409, prime433869082773756151149258396486533289254338302525532881699681864965988739409⟩,
    ⟨59421461573850504006982847948661818814805487210212023402297579182507736713009, prime59421461573850504006982847948661818814805487210212023402297579182507736713009⟩]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- No prime pair above 73 at exponent 1118 produces an odd square plus four. -/
theorem no_divisor_search_pair_1118 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 1118 + 1) (hqd : q ∣ 2 ^ 1118 + 1)
    (hpbig : 73 < p) (hqbig : 73 < q) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  have product : (factorValues factors1118).prod = 2 ^ 1118 + 1 := by decide +kernel
  rw [← product] at hpd hqd
  have hpMem := prime_mem_factors hp factors1118 hpd
  have hqMem := prime_mem_factors hq factors1118 hqd
  have checked : ∀ a ∈ factorValues factors1118, ∀ b ∈ factorValues factors1118,
      73 < a → 73 < b → (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by
    decide +kernel
  intro he
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hno := checked p hpMem q hqMem hpbig hqbig h8
  rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
  exact hno rfl

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A candidate with least common exponent 1118 is excluded. -/
theorem no_divisor_search_pair_least_common_exponent_1118 {p q k n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1)
    (hd : leastCommonExponent p q = 1118) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  obtain ⟨_, _, hpd, hqd⟩ := leastCommonExponent_reduction (by omega : 2 < p) hpk hqk
  rw [hd] at hpd hqd
  exact no_divisor_search_pair_1118 hp hq hpd hqd hpbig (by omega) hn

end MO239499.At1118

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
theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1_H2_R2_H4_R1.H2 := by
  intro d lo hi hmod p q hp hq hpd hqd hpbig hpq hd n hn hdiv
  have h1094 := boundOfFirst MO239499.At1094.first_admissible_exponent_above_1086 lo hmod hn hdiv
  by_cases heq1094 : d = 1094
  · subst heq1094
    exact MO239499.At1094.no_divisor_search_pair_least_common_exponent_1094
      hp hq hpbig hpq hpd hqd hd.symm hn
  have h1106 := boundOfFirst MO239499.At1106.first_admissible_exponent_above_1094 (by omega : 1094 < d) hmod hn hdiv
  by_cases heq1106 : d = 1106
  · subst heq1106
    exact MO239499.At1106.no_divisor_search_pair_least_common_exponent_1106
      hp hq hpbig hpq hpd hqd hd.symm hn
  have h1118 := boundOfFirst MO239499.At1118.first_admissible_exponent_above_1106 (by omega : 1106 < d) hmod hn hdiv
  have heq : d = 1118 := by omega
  subst heq
  exact MO239499.At1118.no_divisor_search_pair_least_common_exponent_1118
    hp hq hpbig hpq hpd hqd hd.symm hn
