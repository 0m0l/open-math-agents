import OMAReductions.R_mo_503833_R2_H2_R1
import Mathlib

open Polynomial

namespace SunFinite

abbrev Coeffs := List ℕ

private noncomputable def poly (p : ℕ) : Coeffs → (ZMod p)[X]
  | [] => 0
  | c :: cs => C (c : ZMod p) + X * poly p cs

private def add (p : ℕ) : Coeffs → Coeffs → Coeffs
  | [], b => b
  | a, [] => a
  | c :: cs, d :: ds => (c + d) % p :: add p cs ds

private def scale (p c : ℕ) (a : Coeffs) : Coeffs := a.map fun x => (c * x) % p

private def mul (p : ℕ) (a b : Coeffs) : Coeffs :=
  a.foldr (fun c acc => add p (scale p c b) (0 :: acc)) []

/-- Remove all high zero coefficients so list length measures degree. -/
private def trim : Coeffs → Coeffs
  | [] => []
  | c :: cs =>
    let tail := trim cs
    if tail.isEmpty && c == 0 then [] else c :: tail

private theorem poly_add (p : ℕ) (a b : Coeffs) :
    poly p (add p a b) = poly p a + poly p b := by
  induction a generalizing b with
  | nil => simp [add, poly]
  | cons c a ih =>
    cases b with
    | nil => simp [add, poly]
    | cons d b =>
      simp [add, poly, ZMod.natCast_mod, Nat.cast_add, ih, mul_add, add_assoc, add_left_comm]

private theorem poly_scale (p c : ℕ) (a : Coeffs) :
    poly p (scale p c a) = C (c : ZMod p) * poly p a := by
  induction a with
  | nil => simp [scale, poly]
  | cons x xs ih =>
    simp only [scale, List.map_cons, poly, ZMod.natCast_mod, Nat.cast_mul, map_mul] at ih ⊢
    rw [ih]
    ring

private theorem poly_trim (p : ℕ) (a : Coeffs) : poly p (trim a) = poly p a := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    change poly p (if (trim cs).isEmpty && c == 0 then [] else c :: trim cs) = _
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rcases h with ⟨ht, rfl⟩
      rw [ht, poly] at ih
      simp [poly, ← ih]
    · rw [poly, ih, poly]

private theorem poly_shift (p e : ℕ) (a : Coeffs) :
    poly p (List.replicate e 0 ++ a) = X ^ e * poly p a := by
  induction e with
  | zero => simp
  | succ e ih => simp [List.replicate_succ, poly, ih, pow_succ', mul_assoc]

private theorem ofDigits_add {R : Type*} [Semiring R] (x : R) (a b : Coeffs) :
    Nat.ofDigits x (add 0 a b) = Nat.ofDigits x a + Nat.ofDigits x b := by
  induction a generalizing b with
  | nil => simp [add, Nat.ofDigits]
  | cons c a ih =>
    cases b with
    | nil => simp [add, Nat.ofDigits]
    | cons d b =>
      simp [add, Nat.ofDigits, Nat.cast_add, ih, mul_add, add_assoc, add_left_comm]

private theorem ofDigits_scale {R : Type*} [CommSemiring R] (x : R) (c : ℕ) (a : Coeffs) :
    Nat.ofDigits x (scale 0 c a) = (c : R) * Nat.ofDigits x a := by
  induction a with
  | nil => simp [scale, Nat.ofDigits]
  | cons d a ih =>
    simp only [scale, List.map_cons, Nat.mod_zero, Nat.ofDigits, Nat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem ofDigits_mul {R : Type*} [CommSemiring R] (x : R) (a b : Coeffs) :
    Nat.ofDigits x (mul 0 a b) = Nat.ofDigits x a * Nat.ofDigits x b := by
  induction a with
  | nil => simp [mul, Nat.ofDigits]
  | cons c a ih =>
    simp only [mul, List.foldr_cons] at ih ⊢
    rw [ofDigits_add, ofDigits_scale, Nat.ofDigits, Nat.cast_zero, zero_add, ih, Nat.ofDigits]
    ring

private theorem poly_ofDigits (p : ℕ) (a : Coeffs) : poly p a = Nat.ofDigits (X : (ZMod p)[X]) a := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [poly, Nat.ofDigits, ih]

private theorem poly_add_raw (p : ℕ) (a b : Coeffs) :
    poly p (add 0 a b) = poly p a + poly p b := by
  simp [poly_ofDigits, ofDigits_add]

private theorem poly_scale_raw (p c : ℕ) (a : Coeffs) :
    poly p (scale 0 c a) = C (c : ZMod p) * poly p a := by
  rw [poly_ofDigits, ofDigits_scale, ← poly_ofDigits]
  simp

private theorem poly_append_zeroes (p : ℕ) (a : Coeffs) (k : ℕ) :
    poly p (a ++ List.replicate k 0) = poly p a := by
  induction a with
  | nil => simpa [poly] using (poly_shift p k [])
  | cons c a ih => simp [poly, ih]

/-- A base-`base` encoding determines the polynomial of its digits, even with high zeroes. -/
private theorem poly_eq_of_encoding (p : ℕ) {base : ℕ} (hb : 1 < base) {a b : Coeffs}
    (ha : ∀ x ∈ a, x < base) (hc : ∀ x ∈ b, x < base)
    (heq : Nat.ofDigits base a = Nat.ofDigits base b) : poly p a = poly p b := by
  let size := max a.length b.length
  let aa := a ++ List.replicate (size - a.length) 0
  let bb := b ++ List.replicate (size - b.length) 0
  have hlen : aa.length = bb.length := by
    simp only [aa, bb, List.length_append, List.length_replicate]
    dsimp [size]
    omega
  have hdigits : Nat.ofDigits base aa = Nat.ofDigits base bb := by
    simpa [aa, bb, Nat.ofDigits_append, Nat.ofDigits_replicate_zero] using heq
  have hbound (l : Coeffs) (k : ℕ) (hl : ∀ x ∈ l, x < base) :
      ∀ x ∈ l ++ List.replicate k 0, x < base := by
    intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · exact hl x hm
    · have he : x = 0 := List.eq_of_mem_replicate hm
      omega
  have h := Nat.ofDigits_inj_of_len_eq hb hlen (hbound _ _ ha) (hbound _ _ hc) hdigits
  simpa [aa, bb, poly_append_zeroes] using congrArg (poly p) h

/-- Multiply coefficient lists by packing them into a base larger than the resulting coefficients. -/
private def packedMul (p : ℕ) (a b : Coeffs) : Coeffs :=
  let base := a.sum * b.sum + 2
  (Nat.digits base (Nat.ofDigits base a * Nat.ofDigits base b)).map (· % p)

private theorem poly_modCoeffs (p : ℕ) (a : Coeffs) :
    poly p (a.map (· % p)) = poly p a := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [poly, ZMod.natCast_mod, ih]

private theorem packedMul_sound (p : ℕ) (a b : Coeffs) :
    poly p (packedMul p a b) = poly p a * poly p b := by
  let base := a.sum * b.sum + 2
  have hb : 1 < base := by dsimp [base]; omega
  have hsum : (mul 0 a b).sum = a.sum * b.sum := by
    simp only [← Nat.ofDigits_one, ofDigits_mul]
  rw [packedMul, poly_modCoeffs]
  change poly p (Nat.digits base (Nat.ofDigits base a * Nat.ofDigits base b)) = _
  calc
    _ = poly p (mul 0 a b) := poly_eq_of_encoding p hb
      (fun _ hx => Nat.digits_lt_base hb hx)
      (fun x hx => by
        have hle := List.le_sum_of_mem hx
        dsimp [base]
        omega)
      (by rw [Nat.ofDigits_digits, ofDigits_mul])
    _ = _ := by simp [poly_ofDigits, ofDigits_mul]

private def combination : Coeffs → List Coeffs → Coeffs
  | c :: cs, b :: bs => add 0 (scale 0 c b) (combination cs bs)
  | _, _ => []

private def packedCombinationValue (base : ℕ) (a : Coeffs) (basis : List Coeffs) : ℕ :=
  (List.zipWith (fun c b => c * Nat.ofDigits base b) a basis).sum

private theorem ofDigits_combination (base : ℕ) (a : Coeffs) (basis : List Coeffs) :
    Nat.ofDigits base (combination a basis) = packedCombinationValue base a basis := by
  induction a generalizing basis with
  | nil => simp [combination, packedCombinationValue]
  | cons c cs ih =>
    cases basis with
    | nil => simp [combination, packedCombinationValue]
    | cons b bs => simp [combination, packedCombinationValue, ih, ofDigits_add, ofDigits_scale]

/-- Certificate coefficients are stored as digits in base 4096, least significant first. -/
private def decode (packed : ℕ) : Coeffs := Nat.digits 4096 packed

private theorem poly_one (p : ℕ) : poly p [1] = 1 := by simp [poly]

private theorem poly_X (p : ℕ) : poly p [0, 1] = X := by simp [poly]

/-- Reuse the integer encodings of the basis throughout the Frobenius orbit. -/
private def encodeBasis (basis : List Coeffs) : ℕ × List ℕ :=
  let base := 4096 * (basis.map List.sum).sum + 2
  (base, basis.map (Nat.ofDigits base))

private def applyPackedBasis (p : ℕ) (a : Coeffs) (basis : ℕ × List ℕ) : Coeffs :=
  (Nat.digits basis.1 ((List.zipWith (· * ·) a basis.2).sum)).map (· % p)

private theorem packed_weight_le (a : Coeffs) (basis : List Coeffs)
    (h : ∀ c ∈ a, c < 4096) :
    packedCombinationValue 1 a basis ≤ 4096 * (basis.map List.sum).sum := by
  induction a generalizing basis with
  | nil => simp [packedCombinationValue]
  | cons c cs ih =>
    cases basis with
    | nil => simp [packedCombinationValue]
    | cons b bs =>
      have hc : c ≤ 4096 := (h c List.mem_cons_self).le
      have ht := ih bs (fun d hd => h d (List.mem_cons_of_mem _ hd))
      simp only [packedCombinationValue, List.zipWith_cons_cons, List.sum_cons, List.map_cons,
        Nat.ofDigits_one] at ht ⊢
      rw [mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right b.sum hc) ht

private theorem packed_zip_sum (base : ℕ) (a : Coeffs) (basis : List Coeffs) :
    (List.zipWith (· * ·) a (basis.map (Nat.ofDigits base))).sum =
      packedCombinationValue base a basis := by
  induction a generalizing basis with
  | nil => simp [packedCombinationValue]
  | cons c cs ih => cases basis <;> simp [packedCombinationValue, ih]

private theorem applyPackedBasis_sound (p : ℕ) (a : Coeffs) (basis : List Coeffs)
    (h : ∀ c ∈ a, c < 4096) :
    poly p (applyPackedBasis p a (encodeBasis basis)) = poly p (combination a basis) := by
  let base := 4096 * (basis.map List.sum).sum + 2
  have hb : 1 < base := by dsimp [base]; omega
  have hsum : (combination a basis).sum ≤ 4096 * (basis.map List.sum).sum := by
    rw [← Nat.ofDigits_one, ofDigits_combination]
    exact packed_weight_le a basis h
  simp only [applyPackedBasis, encodeBasis, poly_modCoeffs, packed_zip_sum]
  exact poly_eq_of_encoding p hb (fun _ hx => Nat.digits_lt_base hb hx)
    (fun x hx => by
      have hle := List.le_sum_of_mem hx
      dsimp [base]
      omega)
    (by rw [Nat.ofDigits_digits, ofDigits_combination])

private def checkBezout (p : ℕ) (f a : Coeffs) (w : ℕ × ℕ) : Bool :=
  trim (add p (packedMul p (decode w.1) f) (packedMul p (decode w.2) a)) == [1]

private theorem bezout_sound {p : ℕ} {f a : Coeffs} {w : ℕ × ℕ}
    (h : checkBezout p f a w = true) : IsCoprime (poly p f) (poly p a) := by
  refine ⟨poly p (decode w.1), poly p (decode w.2), ?_⟩
  have e := congrArg (poly p) (beq_iff_eq.mp h)
  rwa [poly_trim, poly_add, packedMul_sound, packedMul_sound, poly_one] at e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean (via LTS Wiki)
private theorem coprime_of_remainder {p : ℕ} {f a r : (ZMod p)[X]}
    (hm : AdjoinRoot.mk f a = AdjoinRoot.mk f r) (hc : IsCoprime f r) :
    IsCoprime f a := by
  have hd : f ∣ a - r := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, hm, sub_self])
  obtain ⟨q, hq⟩ := hd
  obtain ⟨u, v, hv⟩ := hc
  refine ⟨u - v * q, v, ?_⟩
  linear_combination hv + v * hq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean (via LTS Wiki)
private theorem frobenius_transport {p : ℕ} [Fact p.Prime] {f a b : (ZMod p)[X]}
    (h : AdjoinRoot.mk f (X ^ p) = AdjoinRoot.mk f b) :
    (AdjoinRoot.mk f a) ^ p = aeval (AdjoinRoot.mk f b) a := by
  rw [← map_pow, ← ZMod.expand_card, Polynomial.expand_eq_comp_X_pow, ← AdjoinRoot.aeval_eq,
    Polynomial.aeval_comp, AdjoinRoot.aeval_eq, h]

private theorem poly_negX {p : ℕ} [Fact p.Prime] : poly p [0, p - 1] = -X := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  simp [poly, Nat.cast_sub hp]

/-- Cancels the high coefficient when `inverse` inverts the leading coefficient of `b`.
Soundness only needs the fact that the step adds a multiple of `b`. -/
private def subtractLead (p : ℕ) (b : Coeffs) (inverse : ℕ) (a : Coeffs) : Coeffs :=
  let coefficient := p - a.getLastD 0 * inverse % p
  trim (add p a (List.replicate (a.length - b.length) 0 ++ scale p coefficient b))

private def reduce (p : ℕ) (b : Coeffs) (inverse : ℕ) : ℕ → Coeffs → Coeffs
  | 0, a => a
  | fuel + 1, a =>
    if a.length < b.length then a else
      reduce p b inverse fuel (subtractLead p b inverse a)

private def rem (p : ℕ) (b : Coeffs) (inverse : ℕ) (a : Coeffs) : Coeffs :=
  reduce p b inverse a.length (trim a)

private theorem reduce_sound (p : ℕ) (b : Coeffs) (inverse fuel : ℕ) (a : Coeffs) :
    AdjoinRoot.mk (poly p b) (poly p (reduce p b inverse fuel a)) =
      AdjoinRoot.mk (poly p b) (poly p a) := by
  induction fuel generalizing a with
  | zero => rfl
  | succ fuel ih =>
    unfold reduce
    split
    · rfl
    · rw [ih]
      simp [subtractLead, poly_trim, poly_add, poly_scale, poly_shift,
        AdjoinRoot.mk_self]

private theorem rem_sound (p : ℕ) (b : Coeffs) (inverse : ℕ) (a : Coeffs) :
    AdjoinRoot.mk (poly p b) (poly p (rem p b inverse a)) =
      AdjoinRoot.mk (poly p b) (poly p a) := by
  rw [rem, reduce_sound, poly_trim]


private def iterBasis (next : Coeffs → Coeffs) : ℕ → Coeffs → List Coeffs
  | 0, _ => []
  | n + 1, a => a :: iterBasis next n (next a)

@[simp] private theorem iterBasis_length (next : Coeffs → Coeffs) (n : ℕ) (a : Coeffs) :
    (iterBasis next n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [iterBasis, ih]

private theorem iterBasis_sound (p : ℕ) (f a c x : Coeffs) (next : Coeffs → Coeffs) (n : ℕ)
    (hnext : ∀ v, AdjoinRoot.mk (poly p f) (poly p (next v)) =
      AdjoinRoot.mk (poly p f) (poly p v) * AdjoinRoot.mk (poly p f) (poly p x))
    (hn : a.length ≤ n) :
    AdjoinRoot.mk (poly p f) (poly p (combination a (iterBasis next n c))) =
      AdjoinRoot.mk (poly p f) (poly p c) *
      aeval (AdjoinRoot.mk (poly p f) (poly p x)) (poly p a) := by
  induction a generalizing c n with
  | nil => simp [poly, combination]
  | cons d ds ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [iterBasis, combination, poly_add_raw, poly_scale_raw, poly, map_add, map_mul,
        aeval_C, aeval_X]
      rw [ih _ _ (by simpa using hn), hnext]
      simp only [map_natCast]
      ring

private def reductionBasis (p n : ℕ) (f : Coeffs) : List Coeffs :=
  iterBasis (fun a => rem p f 1 (0 :: a)) (2 * n + 1) [1]

private def multiplyMod (p n : ℕ) (f : Coeffs) (basis : ℕ × List ℕ) (a b : Coeffs) : Coeffs :=
  let product := packedMul p a b
  if product.length ≤ 2 * n + 1 then trim (applyPackedBasis p product basis)
  else rem p f 1 product

private theorem map_modCoeffs_small {p : ℕ} (hp : 0 < p) (hpbound : p ≤ 4096) (a : Coeffs) :
    ∀ c ∈ a.map (· % p), c < 4096 := by
  intro c hc
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hc
  exact (Nat.mod_lt d hp).trans_le hpbound

private theorem multiplyMod_sound {p n : ℕ} (hp : 0 < p) (hpbound : p ≤ 4096) (f a b : Coeffs) :
    AdjoinRoot.mk (poly p f)
        (poly p (multiplyMod p n f (encodeBasis (reductionBasis p n f)) a b)) =
      AdjoinRoot.mk (poly p f) (poly p a) * AdjoinRoot.mk (poly p f) (poly p b) := by
  unfold multiplyMod
  dsimp only
  split
  · rename_i hlen
    have hstep (v : Coeffs) : AdjoinRoot.mk (poly p f) (poly p (rem p f 1 (0 :: v))) =
        AdjoinRoot.mk (poly p f) (poly p v) * AdjoinRoot.mk (poly p f) (poly p [0, 1]) := by
      rw [rem_sound, poly, Nat.cast_zero, map_zero, zero_add, poly_X, map_mul, mul_comm]
    have hsmall : ∀ c ∈ packedMul p a b, c < 4096 := by
      intro c hc
      unfold packedMul at hc
      exact map_modCoeffs_small hp hpbound _ c hc
    rw [poly_trim, applyPackedBasis_sound _ _ _ hsmall,
      reductionBasis, iterBasis_sound p f _ [1] [0, 1] _ _ hstep hlen,
      poly_one, map_one, one_mul, poly_X]
    change aeval (AdjoinRoot.root (poly p f)) (poly p (packedMul p a b)) = _
    rw [AdjoinRoot.aeval_eq, packedMul_sound, map_mul]
  · rw [rem_sound, packedMul_sound, map_mul]

private def powMod (p n : ℕ) (f : Coeffs) (basis : ℕ × List ℕ) (a : Coeffs) : ℕ → Coeffs :=
  Nat.binaryRec [1] fun b _ r =>
    let square := multiplyMod p n f basis r r
    if b then multiplyMod p n f basis square a else square

private theorem powMod_sound (p n : ℕ) (hp : 0 < p) (hpbound : p ≤ 4096) (f a : Coeffs) (e : ℕ) :
    AdjoinRoot.mk (poly p f)
        (poly p (powMod p n f (encodeBasis (reductionBasis p n f)) a e)) =
      (AdjoinRoot.mk (poly p f) (poly p a)) ^ e := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod, poly_one]
  | bit b e hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b e (Or.inr hb)]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [multiplyMod_sound hp hpbound, ih, mul_comm 2 e, pow_mul, pow_two]
    · simp only [Nat.bit_true, if_true]
      rw [multiplyMod_sound hp hpbound, multiplyMod_sound hp hpbound, ih,
        mul_comm 2 e, pow_succ, pow_mul, pow_two]

private def frobeniusBasis (p n : ℕ) (f x : Coeffs) : List Coeffs :=
  let basis := encodeBasis (reductionBasis p n f)
  iterBasis (fun a => multiplyMod p n f basis a x) n [1]

private theorem fast_frobenius_sound {p n : ℕ} [Fact p.Prime] (hpbound : p ≤ 4096)
    (f x a : Coeffs) (hlen : a.length ≤ n) (hsmall : ∀ c ∈ a, c < 4096)
    (hx : AdjoinRoot.mk (poly p f) (X ^ p) = AdjoinRoot.mk (poly p f) (poly p x)) :
    AdjoinRoot.mk (poly p f) (poly p (applyPackedBasis p a (encodeBasis (frobeniusBasis p n f x)))) =
      (AdjoinRoot.mk (poly p f) (poly p a)) ^ p := by
  rw [applyPackedBasis_sound _ _ _ hsmall, frobeniusBasis,
    iterBasis_sound p f a [1] x _ _ (fun a => multiplyMod_sound (Fact.out : p.Prime).pos hpbound f a x) hlen,
    poly_one, map_one, one_mul, frobenius_transport hx]

private def testAt (p n d : ℕ) (f a : Coeffs) (w : List (ℕ × ℕ × ℕ)) : Bool :=
  if d ∣ n ∧ (n / d).Prime then
    match w.find? (fun entry => entry.1 == d) with
    | none => false
    | some (_, u, v) => checkBezout p f (add p a [0, p - 1]) (u, v)
  else true

private theorem testAt_sound {p n d : ℕ} [Fact p.Prime] {f a : Coeffs} {w : List (ℕ × ℕ × ℕ)}
    (h : testAt p n d f a w = true) (hd : d ∣ n) (hq : (n / d).Prime) :
    IsCoprime (poly p f) (poly p a - X) := by
  rw [testAt, if_pos ⟨hd, hq⟩] at h
  cases hfind : w.find? (fun entry => entry.1 == d) with
  | none => simp [hfind] at h
  | some entry =>
    rcases entry with ⟨j, u, v⟩
    rw [hfind] at h
    simpa [poly_add, poly_negX, sub_eq_add_neg] using bezout_sound h

private def checkOrbit (p n : ℕ) (f : Coeffs) (basis : ℕ × List ℕ) (w : List (ℕ × ℕ × ℕ)) :
    ℕ → ℕ → Coeffs → Bool
  | 0, _, a => trim a == [0, 1]
  | fuel + 1, k, a =>
    let next := applyPackedBasis p a basis
    decide (a.length ≤ n) && testAt p n (k + 1) f next w &&
      checkOrbit p n f basis w fuel (k + 1) next

private theorem checkOrbit_sound {p n k fuel : ℕ} [Fact p.Prime] {f x a : Coeffs}
    {w : List (ℕ × ℕ × ℕ)} (hpbound : p ≤ 4096)
    (hx : AdjoinRoot.mk (poly p f) (X ^ p) = AdjoinRoot.mk (poly p f) (poly p x))
    (ha : AdjoinRoot.mk (poly p f) (X ^ (p ^ k)) = AdjoinRoot.mk (poly p f) (poly p a))
    (hsmall : ∀ c ∈ a, c < 4096)
    (h : checkOrbit p n f (encodeBasis (frobeniusBasis p n f x)) w fuel k a = true) :
    AdjoinRoot.mk (poly p f) (X ^ (p ^ (k + fuel))) = AdjoinRoot.mk (poly p f) X ∧
    ∀ d : ℕ, k < d → d ≤ k + fuel → d ∣ n → (n / d).Prime →
      IsCoprime (poly p f) (X ^ (p ^ d) - X) := by
  induction fuel generalizing k a with
  | zero =>
    have e : trim a = [0, 1] := by simpa [checkOrbit] using h
    have he : poly p a = X := by simpa [poly_trim, poly_X] using congrArg (poly p) e
    exact ⟨by simpa [he] using ha, fun _ hlt hle => (not_lt_of_ge hle hlt).elim⟩
  | succ fuel ih =>
    simp only [checkOrbit, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlen, htest⟩, hnext⟩ := h
    let r := applyPackedBasis p a (encodeBasis (frobeniusBasis p n f x))
    have hr : AdjoinRoot.mk (poly p f) (X ^ (p ^ (k + 1))) =
        AdjoinRoot.mk (poly p f) (poly p r) := by
      rw [pow_succ, pow_mul, map_pow, ha, ← fast_frobenius_sound hpbound f x a hlen hsmall hx]
    have hsmall' : ∀ c ∈ r, c < 4096 := map_modCoeffs_small (Fact.out : p.Prime).pos hpbound _
    obtain ⟨hfinish, hlater⟩ := ih hr hsmall' hnext
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfinish, ?_⟩
    intro d hlt hle hd hp
    by_cases hfirst : d = k + 1
    · subst d
      apply coprime_of_remainder _ (testAt_sound htest hd hp)
      rw [map_sub, map_sub, hr]
    · exact hlater d (by omega) (by omega) hd hp

private abbrev Certificate := List (ℕ × ℕ × ℕ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean (via LTS Wiki)
-- This version checks only the exponents n/q for prime factors q of n.
private theorem irreducible_of_frobenius {p n : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} (hf : f.Monic) (hdeg : f.natDegree = n) (hn : 0 < n)
    (hall : f ∣ X ^ (p ^ n) - X)
    (hcheck : ∀ d : ℕ, 0 < d → d ≤ n → d ∣ n → (n / d).Prime →
      IsCoprime f (X ^ (p ^ d) - X)) : Irreducible f := by
  have hf1 : f ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hdeg
    omega
  apply (hf.irreducible_iff_degree_lt hf1).2
  intro q hq hqd
  by_contra hnu
  have hq0 : q ≠ 0 := by
    intro he
    subst q
    exact hf.ne_zero (zero_dvd_iff.mp hqd)
  have hqPos : 0 < q.degree := degree_pos_of_not_isUnit_of_dvd_monic hf hnu hqd
  obtain ⟨g, hg, hgd⟩ := exists_irreducible_of_degree_pos hqPos
  have hqBound : q.natDegree ≤ n / 2 := by
    rw [← hdeg]
    exact natDegree_le_iff_degree_le.mpr hq
  have hgBound := (natDegree_le_of_dvd hgd hq0).trans hqBound
  have hgPos := hg.natDegree_pos
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hdiv : g.natDegree ∣ n :=
    hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr (by
      simpa only [Nat.card_zmod] using (hgd.trans hqd).trans hall)
  obtain ⟨c, hc⟩ := hdiv
  have hc' : 1 < c := by
    by_contra! hbad
    have hsmall := Nat.mul_le_mul_left g.natDegree hbad
    omega
  let ell := c.minFac
  have hell : ell.Prime := Nat.minFac_prime (by omega : c ≠ 1)
  obtain ⟨v, hv⟩ := Nat.minFac_dvd c
  let d := g.natDegree * v
  have hnd : n = d * ell := by rw [hc, hv]; simp only [d, ell]; ring
  have hd : 0 < d := by
    by_contra! hzero
    have hd0 : d = 0 := by omega
    rw [hd0, zero_mul] at hnd
    omega
  have hdn : d ∣ n := ⟨ell, hnd⟩
  have hprime : (n / d).Prime := by rw [hnd, Nat.mul_div_cancel_left _ hd]; exact hell
  have hFrob : g ∣ (X ^ (p ^ d) - X : (ZMod p)[X]) := by
    have e := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (show g.natDegree ∣ d from ⟨v, rfl⟩)
    simpa only [Nat.card_zmod] using e
  exact hg.not_isUnit
    ((hcheck d hd (Nat.le_of_dvd hn hdn) hdn hprime).isUnit_of_dvd' (hgd.trans hqd) hFrob)


private def certificate (f : Coeffs) (n p : ℕ) (c : Certificate) : Bool :=
  let x := powMod p n f (encodeBasis (reductionBasis p n f)) [0, 1] p
  checkOrbit p n f (encodeBasis (frobeniusBasis p n f x)) c n 0 [0, 1]

private theorem certificate_sound {p n : ℕ} [Fact p.Prime] {f : Coeffs} {c : Certificate}
    (hn : 0 < n) (hpbound : p ≤ 4096) (hm : (poly p f).Monic)
    (hdeg : (poly p f).natDegree = n)
    (h : certificate f n p c = true) : Irreducible (poly p f) := by
  let basis := encodeBasis (reductionBasis p n f)
  let x := powMod p n f basis [0, 1] p
  have hx : AdjoinRoot.mk (poly p f) (X ^ p) = AdjoinRoot.mk (poly p f) (poly p x) := by
    simp [x, basis, powMod_sound p n (Fact.out : p.Prime).pos hpbound, poly_X]
  have ⟨hfinish, htests⟩ := checkOrbit_sound (k := 0) (fuel := n) hpbound hx
    (a := [0, 1]) (by simp [poly_X]) (by simp) h
  apply irreducible_of_frobenius hm hdeg hn
  · apply AdjoinRoot.mk_eq_zero.mp
    simp only [Nat.zero_add] at hfinish
    rw [map_sub, hfinish, sub_self]
  · simpa using htests

private theorem poly_coeff (p : ℕ) (a : Coeffs) (i : ℕ) :
    (poly p a).coeff i = (a.getD i 0 : ZMod p) := by
  induction a generalizing i with
  | nil => simp [poly]
  | cons c cs ih => cases i <;> simp [poly, coeff_X_mul, ih]

end SunFinite

namespace G5

open SunFinite

private def gc : List ℤ :=
  [1, 0, -30, 0, 387, 0, -2848, 0, 13365, 0, -42321, 0, 93288, 0, -145548, 0, 161868, 0,
   -128283, 0, 71922, 0, -28065, 0, 7395, 0, -1245, 0, 120, 0, -5]

private def a (k : ℕ) : ℤ := gc.getD k 0

private theorem expansion_coeff {R : Type*} [CommRing R] (N : ℕ) (b : ℕ → R) (i : ℕ) :
    (∑ k ∈ Finset.range (N + 1), C (b k) * X ^ k).coeff i = if i ≤ N then b i else 0 := by
  classical
  simp [finsetSum_coeff, coeff_C_mul_X_pow, Finset.mem_range, Nat.lt_succ_iff]

private noncomputable def Rz : ℤ[X] := ∑ k ∈ Finset.range 31, C (a (30 - k)) * X ^ k

private theorem Rz_natDegree : Rz.natDegree = 30 :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [Rz, expansion_coeff 30, if_neg hi.not_ge])
    (by rw [Rz, expansion_coeff 30]; decide)

private theorem Rz_monic : Rz.Monic := by
  rw [Monic, leadingCoeff, Rz_natDegree, Rz, expansion_coeff 30]; decide

private def fl : Coeffs := (List.range 31).map fun k => ((a (30 - k)) % 17).toNat

private theorem cast_toNat_mod (x : ℤ) : ((((x % 17).toNat : ℕ)) : ZMod 17) = (x : ZMod 17) := by
  have h0 : 0 ≤ x % 17 := Int.emod_nonneg x (by norm_num)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  exact_mod_cast ZMod.intCast_mod x 17

private theorem map_Rz : Rz.map (Int.castRingHom (ZMod 17)) = poly 17 fl := by
  ext i
  rw [coeff_map, Rz, expansion_coeff 30, poly_coeff]
  by_cases hi : i ≤ 30
  · have hlt : i < 31 := by omega
    simp only [if_pos hi, fl, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hlt, Option.map_some, Option.getD_some, eq_intCast, cast_toNat_mod]
  · have hlt : ¬ i < 31 := by omega
    simp [if_neg hi, fl, List.getD_eq_getElem?_getD, hlt]

private def data : Certificate :=
  [(6, 0xc00000400000300000900000700000500000400000c00000100000b00000600000300000800000600000a, 0x1000000000000400001000000300000a00000a00000500000600000300000d00000100000f00000300000f000),
   (10, 0x900000600000c00000600000c00000e00000800000900000400000400000c00000000000800000f00000a, 0xf00000900001000000500000a00000600000f00000900000c00000b00000100000000000600000100000b000),
   (15, 0xa, 0x500000300000e00000600000f00000b00000b00000d00000400000c00000900000a00000000000e000005000)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem checked : certificate fl 30 17 data = true := by decide +kernel

private theorem Rz_irreducible : Irreducible Rz := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  refine Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 17)) _ Rz_monic ?_
  rw [map_Rz]
  have hm : (poly 17 fl).Monic := by rw [← map_Rz]; exact Rz_monic.map _
  have hd : (poly 17 fl).natDegree = 30 := by
    rw [← map_Rz, Rz_monic.natDegree_map, Rz_natDegree]
  exact certificate_sound (by norm_num) (by norm_num) hm hd checked

private noncomputable def P : ℚ[X] := ∑ k ∈ Finset.range 31, C ((a k : ℤ) : ℚ) * X ^ k

private theorem P_coeff (i : ℕ) : P.coeff i = if i ≤ 30 then ((a i : ℤ) : ℚ) else 0 :=
  expansion_coeff 30 (fun k => ((a k : ℤ) : ℚ)) i

private theorem P_natDegree : P.natDegree = 30 :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by simp [P_coeff, hi.not_ge])
    (by rw [P_coeff]; norm_num [a, gc])

private theorem P_irreducible : Irreducible P := by
  have hQ : Irreducible (Rz.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast Rz_monic.isPrimitive).mp Rz_irreducible
  have ht : P.natTrailingDegree = 0 := Nat.le_zero.mp <|
    natTrailingDegree_le_of_ne_zero (by rw [P_coeff]; norm_num [a, gc] : P.coeff 0 ≠ 0)
  have href : P.mirror = Rz.map (Int.castRingHom ℚ) := by
    ext i
    rw [coeff_map, Rz, expansion_coeff 30]
    by_cases hi : i ≤ 30
    · rw [coeff_mirror, P_natDegree, ht, add_zero, revAt_le hi, P_coeff, if_pos (Nat.sub_le 30 i),
        if_pos hi]
      simp
    · have hlt : P.mirror.natDegree < i := by rw [mirror_natDegree, P_natDegree]; omega
      rw [coeff_eq_zero_of_natDegree_lt hlt, if_neg hi]
      simp
  let e : ℚ[X] ≃* ℚ[X] :=
    { toFun := Polynomial.mirror, invFun := Polynomial.mirror,
      left_inv := Polynomial.mirror_mirror, right_inv := Polynomial.mirror_mirror,
      map_mul' := fun x y => Polynomial.mirror_mul_of_domain x y }
  apply (MulEquiv.irreducible_iff e (x := P)).mp
  simpa only [show e P = P.mirror from rfl, href] using hQ

private theorem g5_eq : OMA.S_mo_503833.g 5 = P := by
  have h1 : OMA.S_mo_503833.g 5 = 1 - 30 * X ^ 2 + 387 * X ^ 4 - 2848 * X ^ 6 + 13365 * X ^ 8
      - 42321 * X ^ 10 + 93288 * X ^ 12 - 145548 * X ^ 14 + 161868 * X ^ 16 - 128283 * X ^ 18
      + 71922 * X ^ 20 - 28065 * X ^ 22 + 7395 * X ^ 24 - 1245 * X ^ 26 + 120 * X ^ 28
      - 5 * X ^ 30 := by
    simp only [OMA.S_mo_503833.g, OMA.S_mo_503833.iter, Function.iterate_succ_apply',
      Function.iterate_zero_apply]
    ring
  rw [h1, P]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, a, gc]
  simp [map_ofNat]
  ring

end G5

private theorem h1_proof : 0 < (OMA.S_mo_503833.g 5).natDegree ∧
    ∀ q : ℚ[X], q.Monic → 0 < q.natDegree →
      q.natDegree ≤ (OMA.S_mo_503833.g 5).natDegree / 2 → ¬ q ∣ OMA.S_mo_503833.g 5 := by
  rw [G5.g5_eq, G5.P_natDegree]
  refine ⟨by norm_num, ?_⟩
  intro q _ hpos hle hdvd
  obtain ⟨r, hr⟩ := hdvd
  have hP0 : G5.P ≠ 0 := by
    intro h; have := G5.P_natDegree; rw [h, natDegree_zero] at this; omega
  rcases G5.P_irreducible.isUnit_or_isUnit hr with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu; omega
  · have hq0 : q ≠ 0 := by rintro rfl; simp at hr; exact hP0 hr
    have hr0 : r ≠ 0 := hu.ne_zero
    have hd := congrArg natDegree hr
    rw [natDegree_mul hq0 hr0, natDegree_eq_zero_of_isUnit hu, G5.P_natDegree] at hd
    omega

theorem OMA.solution : OMA.R_mo_503833_R2_H2_R1.H1 := h1_proof
