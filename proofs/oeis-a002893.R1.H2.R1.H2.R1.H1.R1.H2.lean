import OMAReductions.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# A simultaneous local factor-degree sieve for the Barrucand polynomials

Let H_n = X^n g_n(1/X). A proper factorization gives a monic integral
factor A of degree at most n/2. We track an upper bound d for its degree.

For primes p > d, the sieve tests H_n = (X+2)^p H_{n-p} modulo p and
p² ∤ H_n(-2). The evaluation excludes a common factor X+2 of the two
reductions. All p copies must therefore divide the larger factor. Thus
A modulo p divides H_{n-p}, and often n-p is very small.

In F_p[X] every polynomial of degree at most d divides the product of
X^(p^i)-X over i = 1,...,d, even with repeated factors. A Euclidean
remainder computation against this product decreases d, possibly to zero.
The two sweeps permit earlier primes to use the improved degree bound.
A final direct test on H_n is available for the exceptional degree 171.

All primes, residues and polynomial remainders are computed in Lean.
The scalar encoding in mult is justified by a bound on coefficient sums.
Independent kernel checks keep the memory for each degree local.

The list polynomial operations and reciprocal-polynomial lemmas are adapted
from SunFinite in the credited proof for degrees at most 100. The sieve,
its block divisibility lemma and the simultaneous packed reduction are new here.
-/

open Polynomial
namespace Barrucand

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d3a42a40e66eded98a44d8032ff5d1453effb27/proofs/oeis-a002893.R1.H2.R1.H1.lean (via LTS Wiki)

abbrev Coeffs := List ℕ

noncomputable def poly (p : ℕ) : Coeffs → (ZMod p)[X]
  | [] => 0
  | c :: cs => C (c : ZMod p) + X * poly p cs

def add (p : ℕ) : Coeffs → Coeffs → Coeffs
  | [], b => b
  | a, [] => a
  | c :: cs, d :: ds => (c + d) % p :: add p cs ds

def scale (p c : ℕ) (a : Coeffs) : Coeffs := a.map fun x => (c * x) % p

def mul (p : ℕ) (a b : Coeffs) : Coeffs :=
  a.foldr (fun c acc => add p (scale p c b) (0 :: acc)) []

/-- Remove all high zero coefficients so list length measures degree. -/
def trim : Coeffs → Coeffs
  | [] => []
  | c :: cs =>
    let tail := trim cs
    if tail.isEmpty && c == 0 then [] else c :: tail
/-- Cancels the high coefficient when `inverse` inverts the leading coefficient of `b`.
Soundness only needs the fact that the step adds a multiple of `b`. -/
def subtractLead (p : ℕ) (b : Coeffs) (inverse : ℕ) (a : Coeffs) : Coeffs :=
  let coefficient := p - a.getLastD 0 * inverse % p
  trim (add p a (List.replicate (a.length - b.length) 0 ++ scale p coefficient b))

def reduce (p : ℕ) (b : Coeffs) (inverse : ℕ) : ℕ → Coeffs → Coeffs
  | 0, a => a
  | fuel + 1, a =>
    if a.length < b.length then a else
      reduce p b inverse fuel (subtractLead p b inverse a)

def rem (p : ℕ) (b : Coeffs) (inverse : ℕ) (a : Coeffs) : Coeffs :=
  reduce p b inverse a.length (trim a)
def sunCoefficients (n p : ℕ) : Coeffs :=
  (List.range (n + 1)).map fun i =>
    (Nat.fast_choose n (n - i) ^ 2 * Nat.fast_choose (2 * (n - i)) (n - i)) % p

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
private theorem poly_modCoeffs (p : ℕ) (a : Coeffs) :
    poly p (a.map (· % p)) = poly p a := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [poly, ZMod.natCast_mod, ih]

private theorem poly_one (p : ℕ) : poly p [1] = 1 := by simp [poly]

private theorem poly_X (p : ℕ) : poly p [0, 1] = X := by simp [poly]

private theorem poly_negX {p : ℕ} [Fact p.Prime] : poly p [0, p - 1] = -X := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  simp [poly, Nat.cast_sub hp]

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

private theorem poly_coeff (p : ℕ) (a : Coeffs) (i : ℕ) :
    (poly p a).coeff i = (a.getD i 0 : ZMod p) := by
  induction a generalizing i with
  | nil => simp [poly]
  | cons c cs ih => cases i <;> simp [poly, coeff_X_mul, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a002893.R2.H3.R1.H2.R1.lean (via LTS Wiki)
private def coefficient (n k : ℕ) : ℕ := (n.choose k) ^ 2 * (2 * k).choose k

private noncomputable def reversePolynomial (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (coefficient n (n - k) : ℤ) * X ^ k

private theorem reverse_coeff (n i : ℕ) :
    (reversePolynomial n).coeff i = if i ≤ n then (coefficient n (n - i) : ℤ) else 0 := by
  classical
  simp [reversePolynomial, finsetSum_coeff, coeff_X_pow, Finset.mem_range]

private theorem reverse_degree (n : ℕ) : (reversePolynomial n).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_) ?_
  · simp [reverse_coeff, hi.not_ge]
  · simp [reverse_coeff, coefficient]

private theorem reverse_monic (n : ℕ) : (reversePolynomial n).Monic := by
  simp [Monic, leadingCoeff, reverse_degree, reverse_coeff, coefficient]

private theorem map_reverse (n p : ℕ) :
    (reversePolynomial n).map (Int.castRingHom (ZMod p)) = poly p (sunCoefficients n p) := by
  ext i
  rw [coeff_map, reverse_coeff, poly_coeff]
  by_cases hi : i ≤ n
  · simp [sunCoefficients, List.getD_eq_getElem?_getD, hi,
      ZMod.natCast_mod, coefficient, Nat.choose_eq_fast_choose]
  · have hlt : ¬ i < n + 1 := by omega
    simp [sunCoefficients, List.getD_eq_getElem?_getD, hlt, hi]

private theorem irreducible_of_reverse (n : ℕ) (hZ : Irreducible (reversePolynomial n)) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  have hQ : Irreducible ((reversePolynomial n).map (Int.castRingHom Rat)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (reverse_monic n).isPrimitive).mp hZ
  change Irreducible (∑ k ∈ Finset.range (n + 1), C (coefficient n k : Rat) * X ^ k)
  apply OMA.R_oeis_a002893_R1.PrimePower.irreducible_of_reciprocal n (coefficient n)
  · simp [coefficient]
  · have hpos : 0 < (2 * n).choose n := Nat.choose_pos (by omega)
    simpa [coefficient] using hpos.ne'
  · have h :
        (∑ k ∈ Finset.range (n + 1), C (coefficient n k : Rat) * X ^ (n - k)) =
         ∑ k ∈ Finset.range (n + 1), C (coefficient n (n - k) : Rat) * X ^ k := by
      rw [← Finset.sum_range_reflect (fun k => C (coefficient n k : Rat) * X ^ (n - k)) (n + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      congr 2
      omega
    rw [h]
    simpa [reversePolynomial, Polynomial.map_sum] using hQ

open Finset

/-- A degree-d divisor over a finite prime field divides every block of d
consecutive Frobenius differences. The interval may start anywhere.
This works even for inseparable factors with multiplicity. -/
theorem block_dvd (p : ℕ) [Fact p.Prime] (d : ℕ) (f : (ZMod p)[X]) (hne : f ≠ 0)
    (h : f.natDegree ≤ d) (a : ℕ) :
    f ∣ ∏ i ∈ range d, (X ^ (p ^ (a+i+1)) - X) := by
  induction d using Nat.strong_induction_on generalizing f a with
  | h d ih =>
    by_cases hu : IsUnit f
    · exact hu.dvd
    have pos : 0 < f.degree := degree_pos_of_ne_zero_of_nonunit hne hu
    obtain ⟨g,hg,r,hfr⟩ := exists_irreducible_of_degree_pos pos
    have hr : r ≠ 0 := right_ne_zero_of_mul (hfr ▸ hne : g*r ≠ 0)
    have he := hg.natDegree_pos
    have hd := natDegree_mul hg.ne_zero hr
    rw [hfr,hd] at h
    have hl : g.natDegree ≤ d := by omega
    have hdiv : g ∣ ∏ i ∈ range g.natDegree, (X ^ (p ^ (a+i+1)) - X) := by
      let i := g.natDegree - 1 - a % g.natDegree
      have hm := Nat.mod_lt a he
      apply dvd_trans _ (dvd_prod_of_mem (fun i => (X : (ZMod p)[X]) ^ (p ^ (a+i+1)) - X)
        (mem_range.mpr (show i < g.natDegree by dsimp [i]; omega)))
      let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      have hd' : g.natDegree ∣ a+i+1 := by
        refine ⟨a / g.natDegree + 1, ?_⟩
        rw [Nat.mul_add,Nat.mul_one]
        have := Nat.mod_add_div a g.natDegree
        unfold i
        omega
      simpa only [Nat.card_zmod] using hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd'
    have hright := ih (d-g.natDegree) (by omega) r hr (by omega) (a+g.natDegree)
    rw [hfr, ← Nat.add_sub_of_le hl, Finset.prod_range_add]
    exact mul_dvd_mul hdiv (by simpa only [add_assoc] using hright)

/-- The high digits of the packed product determine the multiples of f
to add. Soundness uses only the coefficient mass bound on this quotient. -/
def qdigits (p b f r x : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 =>
    let q := qdigits p b f r x k
    let place := b^(r-1-k)
    let a := (x + f*q) / (place*(b^r)) % b
    q + place * (p - a % p)

def unpack (b p : ℕ) : ℕ → ℕ → Coeffs
  | 0, x => if x == 0 then [] else (Nat.digits b x).map (· % p)
  | k+1, x => if x == 0 then [] else (x % b % p) :: unpack b p k (x / b)

def mult (p : ℕ) (f a c : Coeffs) : Coeffs :=
  let r := f.length - 1
  let b := a.sum * c.sum + f.sum * (r*p) + 2
  let v := Nat.ofDigits b f
  let x := Nat.ofDigits b a * Nat.ofDigits b c
  let q := qdigits p b v r x r
  trim (unpack b p (2*r+2) (x + v*q))

def powerAux (p : ℕ) (f a : Coeffs) : ℕ → ℕ → Coeffs
  | 0, _ => [1]
  | k+1, n =>
    if n == 0 then [1] else if n == 1 then a else
    let h := powerAux p f a k (n/2)
    let s := mult p f h h
    if n%2=0 then s else mult p f s a
def power (p : ℕ) (f a : Coeffs) (n : ℕ) := powerAux p f a n n
/-- Any common divisor divides every returned remainder. No primality
or factorization certificate is required for this Euclidean pass. -/
def bez (p : ℕ) : ℕ → Coeffs → Coeffs → Coeffs
  | 0, a, _ => a
  | k+1, a, b => if b.isEmpty then a else
      bez p k b (rem p b (b.getLastD 0 ^ (p-2) % p) a)

def prodfrob (p : ℕ) (f : Coeffs) : ℕ → Coeffs × Coeffs
  | 0 => ([0,1],[1])
  | d+1 =>
    let (y,b) := prodfrob p f d
    let z := power p f y p
    (z,mult p f b (add p z [0,p-1]))

def test (p r d : ℕ) :=
  let f := sunCoefficients r p
  let g := (prodfrob p f d).2
  let a := bez p (r+2) f g
  if a.any (fun u => u % p != 0) then min d (a.length-1) else d

lemma unpack_eq {b : ℕ} (p : ℕ) (hb : 1 < b) (k x : ℕ) :
    unpack b p k x = (Nat.digits b x).map (· % p) := by
  induction k generalizing x with
  | zero =>
    by_cases hx : x = 0 <;> simp [unpack, hx]
  | succ k ih =>
    by_cases hx : x = 0
    · simp [hx,unpack]
    rw [Nat.digits_def' hb (by omega : 0 < x)]
    simp [unpack,hx,ih]

lemma quotient_bound (p b f r x k : ℕ) :
    ∃ q : Coeffs, Nat.ofDigits b q = qdigits p b f r x k ∧ q.sum ≤ k*p := by
  induction k with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ k ih =>
    obtain ⟨q,hq,le⟩ := ih
    let u := p - (x + f*qdigits p b f r x k) / (b^(r-1-k)*(b^r)) % b % p
    let v := List.replicate (r-1-k) 0 ++ [u]
    refine ⟨add 0 q v,?_,?_⟩
    · rw [ofDigits_add,hq,qdigits]
      simp [v,u,Nat.ofDigits_append,Nat.ofDigits_replicate_zero,Nat.ofDigits]
    · rw [← Nat.ofDigits_one, ofDigits_add, Nat.ofDigits_one,Nat.ofDigits_one]
      have vs : v.sum = u := by simp [v]
      rw [vs,Nat.succ_mul]
      exact Nat.add_le_add le (Nat.sub_le _ _)

lemma mult_sound (p : ℕ) (f a c : Coeffs) :
    AdjoinRoot.mk (poly p f) (poly p (mult p f a c)) =
    AdjoinRoot.mk (poly p f) (poly p a * poly p c) := by
  let r := f.length - 1
  let b := a.sum * c.sum + f.sum * (r*p) + 2
  have hb : 1 < b := by dsimp [b]; omega
  obtain ⟨q,hq,hbq⟩ := quotient_bound p b (Nat.ofDigits b f) r
    (Nat.ofDigits b a * Nat.ofDigits b c) r
  let l := add 0 (mul 0 a c) (mul 0 f q)
  have hs : l.sum < b := by
    have hs' : l.sum = a.sum*c.sum + f.sum*q.sum := by
      simp only [l,← Nat.ofDigits_one,ofDigits_add,ofDigits_mul]
    have := Nat.mul_le_mul_left f.sum hbq
    dsimp only [b]
    omega
  have hv : poly p (mult p f a c) = poly p l := by
    unfold mult
    dsimp only
    rw [poly_trim, unpack_eq p hb, poly_modCoeffs]
    apply poly_eq_of_encoding p hb (fun _ hx => Nat.digits_lt_base hb hx)
      (fun _ hx => lt_of_le_of_lt (List.le_sum_of_mem hx) hs)
    rw [Nat.ofDigits_digits]
    simp only [l, ofDigits_add, ofDigits_mul, hq, b, r]
  rw [hv]
  simp only [l,poly_ofDigits,ofDigits_add,ofDigits_mul]
  rw [map_add,map_mul _ (Nat.ofDigits _ f),← poly_ofDigits p f,AdjoinRoot.mk_self,zero_mul,add_zero]

lemma power_aux (p : ℕ) (f a : Coeffs) (k n : ℕ) (h : n ≤ k) :
    AdjoinRoot.mk (poly p f) (poly p (powerAux p f a k n)) =
      AdjoinRoot.mk (poly p f) (poly p a) ^ n := by
  induction k generalizing n with
  | zero =>
    obtain rfl := show n = 0 by omega
    simp [powerAux,poly_one]
  | succ k ih =>
    rw [powerAux]
    by_cases hn : n = 0
    · subst n; simp [poly_one]
    by_cases hn' : n = 1
    · subst n; simp
    simp only [beq_iff_eq, hn, hn', ↓reduceIte]
    split
    · rename_i he
      rw [mult_sound,map_mul, ih (n/2) (by omega), ← pow_add, show n/2+n/2=n by omega]
    · rename_i ho
      rw [mult_sound, map_mul, mult_sound, map_mul, ih (n/2) (by omega), ← pow_add,
        ← pow_succ, show n/2+n/2+1=n by omega]

lemma bez_dvd {p : ℕ} {A : (ZMod p)[X]} (k : ℕ) (a b : Coeffs)
    (ha : A ∣ poly p a) (hb : A ∣ poly p b) :
    A ∣ poly p (bez p k a b) := by
  induction k generalizing a b with
  | zero => exact ha
  | succ k ih =>
    rw [bez]
    split
    · exact ha
    · apply ih _ _ hb
      have sub := hb.trans (AdjoinRoot.mk_eq_mk.mp
        (rem_sound p b (b.getLastD 0 ^ (p-2) % p) a))
      exact (dvd_sub_left ha).mp sub

theorem orbit (p : ℕ) [Fact p.Prime] (f : Coeffs) (d : ℕ) :
    AdjoinRoot.mk (poly p f) (poly p (prodfrob p f d).1) = AdjoinRoot.mk (poly p f) X ^ (p ^ d) ∧
    AdjoinRoot.mk (poly p f) (poly p (prodfrob p f d).2) =
      AdjoinRoot.mk (poly p f) (∏ i ∈ range d, (X ^ (p ^ (0+i+1)) - X)) := by
  induction d with
  | zero => simp [prodfrob,poly_X,poly_one]
  | succ d ih =>
    obtain ⟨h₁,h₂⟩ := ih
    have h : AdjoinRoot.mk (poly p f) (poly p (power p f (prodfrob p f d).1 p)) =
        AdjoinRoot.mk (poly p f) X ^ (p ^ (d+1)) := by
      rw [power, power_aux _ _ _ _ _ le_rfl, h₁, ← pow_mul, pow_succ p d]
    rw [prodfrob]
    refine ⟨h, ?_⟩
    dsimp only
    rw [mult_sound, map_mul, h₂, poly_add, map_add, h, poly_negX, map_neg,
      Finset.prod_range_succ, map_mul, map_sub, map_pow, zero_add, sub_eq_add_neg]

theorem poly_size {p : ℕ} (a : Coeffs) : (poly p a).natDegree ≤ a.length-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [poly_coeff]
  have hl : a.length ≤ i := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hl]

theorem poly_nonzero {p : ℕ} (a : Coeffs) (h : a.any (fun u => u % p != 0) = true) :
    poly p a ≠ 0 := by
  obtain ⟨u,hu,hh⟩ := List.any_eq_true.mp h
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hu
  intro hz
  have zero := congrArg (fun q : (ZMod p)[X] => q.coeff i) hz
  simp only [poly_coeff, List.getD_eq_getElem _ _ hi,coeff_zero, ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_mod_eq_zero] at zero
  simp [zero] at hh

/-- For every possible factor, replace a priori degree d by a bound
determined by a common divisor computation on the short polynomial. -/
theorem test_sound (p r d : ℕ) [Fact p.Prime] {A : (ZMod p)[X]} (ha : A ≠ 0)
    (hA : A ∣ poly p (sunCoefficients r p)) (hd : A.natDegree ≤ d) :
    A.natDegree ≤ test p r d := by
  let f := sunCoefficients r p
  let g := (prodfrob p f d).2
  let b := bez p (r+2) f g
  have hg : A ∣ poly p g := by
    have h₁ := hA.trans (AdjoinRoot.mk_eq_mk.mp (orbit p f d).2)
    exact (dvd_sub_left (block_dvd p d A ha hd 0)).mp h₁
  have hb : A ∣ poly p b := bez_dvd _ _ _ hA hg
  change A.natDegree ≤ if b.any (fun u => u % p != 0) then min d (b.length - 1) else d
  split
  · rename_i ok
    exact le_min hd ((natDegree_le_of_dvd hb (poly_nonzero b ok)).trans (poly_size _))
  · exact hd

def valNeg (b : ℕ) : Coeffs → ℕ
  | [] => 0
  | a :: t => (a + (b-2)*valNeg b t) % b

/-- Both conditions are evaluated directly, so no assumption on the
factorization of n or on a Fermat quotient enters this test. -/
def pin (n p : ℕ) : Bool :=
  let f := sunCoefficients (n-p) p
  sunCoefficients n p == add p (List.replicate p 0 ++ f) (scale p 2 f) &&
    valNeg (p*p) (sunCoefficients n (p*p)) != 0

def narrow (n d r : ℕ) : ℕ :=
  let p := n-r
  if d == 0 then 0 else
  if p ≤ d then d else
  if p.Prime then
    if pin n p then
      if r < d then r else test p r d
    else d
  else d

def sweep (n d : ℕ) : ℕ :=
  (List.range 75).foldl (narrow n) d

def sieve (n : ℕ) : ℕ :=
  let d := sweep n (n/2)
  if d == 0 then 0 else sweep n d


lemma eval_neg_two (b : ℕ) (hb : 2 ≤ b) (a : Coeffs) :
    (valNeg b a : ZMod b) = (poly b a).eval (-2) := by
  induction a with
  | nil => simp [poly,valNeg]
  | cons c t ih => simp [poly, valNeg, ZMod.natCast_mod, Nat.cast_sub hb, ih]

lemma valNeg_lt (b : ℕ) (hb : 0 < b) (a : Coeffs) : valNeg b a < b := by
  cases a with
  | nil => exact hb
  | cons => exact Nat.mod_lt _ hb

lemma pin_lift {n p : ℕ} (hp : p.Prime) (hpin : pin n p = true) :
    ¬ ((p:ℤ) * p) ∣ (reversePolynomial n).eval (-2) := by
  have hb : 2 ≤ p*p := by nlinarith [hp.two_le]
  have h := eval_neg_two _ hb (sunCoefficients n (p*p))
  rw [← map_reverse] at h
  have e : ((reversePolynomial n).map (Int.castRingHom (ZMod (p*p)))).eval (-2) =
      (((reversePolynomial n).eval (-2) : ℤ) : ZMod (p*p)) := by
    rw [eval_map]
    simpa using (eval₂_at_apply (p := reversePolynomial n) (Int.castRingHom (ZMod (p*p))) (-2))
  rw [e] at h
  intro hd
  have hz : (((reversePolynomial n).eval (-2) : ℤ) : ZMod (p*p)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [Int.natCast_mul]; exact hd)
  rw [hz,ZMod.natCast_eq_zero_iff] at h
  have hv := Nat.eq_zero_of_dvd_of_lt h (valNeg_lt _ (by omega) _)
  simp [pin,hv] at hpin

lemma pin_eq {n p : ℕ} [Fact p.Prime] (hpin : pin n p = true) :
    (reversePolynomial n).map (Int.castRingHom (ZMod p)) =
      (X - C (-2 : ZMod p)) ^ p * poly p (sunCoefficients (n-p) p) := by
  have h := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hpin).1
  have e : (X - C (-2 : ZMod p)) ^ p = X ^ p + C 2 := by
    rw [map_neg, sub_neg_eq_add, add_pow_char, ← map_pow, ZMod.pow_card]
  rw [map_reverse, h, poly_add, poly_shift, poly_scale, e, add_mul]
  norm_num

lemma root_dvd {p : ℕ} {f : ℤ[X]}
    (ha : X - C (-2:ZMod p) ∣ f.map (Int.castRingHom (ZMod p))) :
    (p:ℤ) ∣ f.eval (-2) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have he := dvd_iff_isRoot.mp ha
  rw [Polynomial.IsRoot, eval_map] at he
  have e := eval₂_at_apply (p := f) (Int.castRingHom (ZMod p)) (-2)
  rw [show (Int.castRingHom (ZMod p)) (-2) = -2 by simp, he] at e
  exact e.symm

/-- Ramification sieve. Since p² does not divide H_n(-2), the p copies of
X+2 in the special fibre must all belong to the same integral factor. -/
theorem complementary {n p : ℕ} [Fact p.Prime] (hpin : pin n p = true)
    {a b : ℤ[X]} (ha : a.Monic) (he : a*b = reversePolynomial n)
    (hsmall : a.natDegree < p) :
    a.map (Int.castRingHom (ZMod p)) ∣ poly p (sunCoefficients (n-p) p) := by
  let F := Int.castRingHom (ZMod p)
  let z := X - C (-2 : ZMod p)
  have hz : Prime z := prime_X_sub_C _
  have eq : a.map F * b.map F = z ^ p * poly p (sunCoefficients (n-p) p) := by
    rw [← Polynomial.map_mul, he]
    exact pin_eq hpin
  have hd : z ^ p ∣ a.map F * b.map F := ⟨_,eq⟩
  have hzb : z ∣ b.map F := by
    by_contra hn
    have hh := hz.pow_dvd_of_dvd_mul_left p hn (by rw [mul_comm]; exact hd :
      z ^ p ∣ b.map F * a.map F)
    have hdeg := natDegree_le_of_dvd hh (ha.map F).ne_zero
    rw [natDegree_pow, show z.natDegree = 1 from natDegree_X_sub_C _, mul_one,
      ha.natDegree_map F] at hdeg
    exact hsmall.not_ge hdeg
  have hza : ¬z ∣ a.map F := by
    intro hz'
    apply pin_lift (Fact.out : p.Prime) hpin
    rw [← he, eval_mul]
    exact mul_dvd_mul (root_dvd hz') (root_dvd hzb)
  obtain ⟨c,hc⟩ := hz.pow_dvd_of_dvd_mul_left p hza hd
  refine ⟨c, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero p hz.ne_zero)
  rw [← eq, hc]
  ring

theorem narrow_sound {n : ℕ} {a b : ℤ[X]} (ha : a.Monic)
    (he : a*b = reversePolynomial n) (d r : ℕ) (hd : a.natDegree ≤ d) :
    a.natDegree ≤ narrow n d r := by
  unfold narrow
  dsimp only
  split
  · rename_i heq; simp only [beq_iff_eq] at heq; omega
  split
  · exact hd
  rename_i lt
  split
  · rename_i hp
    let : Fact (n-r).Prime := ⟨hp⟩
    split
    · rename_i hpin
      have h := complementary hpin ha he (by omega)
      have hl := hp.two_le
      rw [show n-(n-r)=r by omega] at h
      let F := Int.castRingHom (ZMod (n-r))
      rw [← ha.natDegree_map F] at hd ⊢
      split
      · rw [← map_reverse] at h
        have hl' := natDegree_le_of_dvd h ((reverse_monic r).map F).ne_zero
        rw [(reverse_monic r).natDegree_map,reverse_degree] at hl'
        exact hl'
      · exact test_sound _ _ _ (ha.map F).ne_zero h hd
    · exact hd
  · exact hd

theorem sieve_sound {n : ℕ} {a b : ℤ[X]} (ha : a.Monic) (he : a*b = reversePolynomial n)
    (hd : a.natDegree ≤ n/2) : a.natDegree ≤ sieve n := by
  have run (d : ℕ) (h : a.natDegree ≤ d) : a.natDegree ≤ sweep n d := by
    unfold sweep
    generalize List.range 75 = l
    induction l generalizing d with
    | nil => exact h
    | cons r l ih => exact ih _ (narrow_sound ha he d r h)
  have h := run _ hd
  unfold sieve
  dsimp only
  split
  · rename_i heq; simp only [beq_iff_eq] at heq; omega
  · exact run _ h

/-- Specialize the given exclusions at the least prime factors of n
and floor(n/2). This is only a necessary condition for the hypotheses. -/
def admissible (n : ℕ) : Prop :=
  let p := n.minFac
  let q := (n/2).minFac
  n ∉ [111,123,201,213,219,237] ∧
  (p.Prime → n ≠ p ^ (Nat.log p n - 1 + 1)) ∧
  (q.Prime → 5 ≤ q → (∀ x : Fin q, x.val^2 % q ≠ 10 % q) →
      ¬ 6 ^ (q - 1) ≡ 1 [MOD q ^ 2] → n ≠ 2 * q ^ (Nat.log q (n/2) - 1 + 1))

instance (n : ℕ) : Decidable (admissible n) := by unfold admissible; infer_instance

/-- A reduction at a prime above 2n can also be used without the repeated root. -/
def finish (n d : ℕ) : ℕ :=
  if d == 0 then 0 else
  let p := 2*n+11
  if p.Prime then test p n d else d

def verify (n : ℕ) : Prop := admissible n → finish n (sieve n) = 0

instance (n : ℕ) : Decidable (verify n) := by unfold verify; infer_instance

lemma finish_sound {n : ℕ} {a b : ℤ[X]} (ha : a.Monic)
    (he : a*b = reversePolynomial n) (d : ℕ) (hd : a.natDegree ≤ d) :
    a.natDegree ≤ finish n d := by
  unfold finish
  dsimp only
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    omega
  split
  · rename_i hp
    let : Fact (2*n+11).Prime := ⟨hp⟩
    let F := Int.castRingHom (ZMod (2*n+11))
    rw [← ha.natDegree_map F] at hd ⊢
    apply test_sound _ _ _ (ha.map F).ne_zero _ hd
    rw [← map_reverse,← he, Polynomial.map_mul]
    exact dvd_mul_right _ _
  · exact hd

lemma checked {n : ℕ} (hn : 150 < n) (had : admissible n) (ok : verify n) :
    Irreducible (OMA.S_oeis_a002893.g n) := by
  have hu : reversePolynomial n ≠ 1 := by
    intro h
    have e := reverse_degree n
    rw [h,natDegree_one] at e
    omega
  have small (a b : ℤ[X]) (ha : a.Monic) (he : a*b = reversePolynomial n)
      (hd : a.natDegree ≤ n/2) : a.natDegree = 0 := by
    have hb := finish_sound ha he _ (sieve_sound ha he hd)
    rw [ok had] at hb
    exact Nat.eq_zero_of_le_zero hb
  apply irreducible_of_reverse
  refine (reverse_monic n).irreducible_iff_natDegree.mpr ⟨hu,?_⟩
  intro a b ha hb he
  have hd := reverse_degree n
  rw [← he, natDegree_mul ha.ne_zero hb.ne_zero] at hd
  by_cases c : a.natDegree ≤ n/2
  · exact Or.inl (small a b ha he c)
  · exact Or.inr (small b a hb ((mul_comm b a).trans he) (by omega))

lemma assumptions (n : ℕ)
    (hp : ∀ p r : ℕ, p.Prime → n ≠ p^(r+1))
    (h2 : ∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) →
      ¬ 6^(p-1) ≡ 1 [MOD p^2] → n ≠ 2*p^(r+1))
    (he : n ∉ [111,123,201,213,219,237]) : admissible n := by
  let q := (n/2).minFac
  refine ⟨he,hp _ _,?_⟩
  intro hq h5 nosq hn
  apply h2 q _ hq h5 _ hn
  let : NeZero q := ⟨hq.ne_zero⟩
  rintro ⟨u, hu⟩
  refine nosq ⟨u.val, u.val_lt⟩ ?_
  have hh : ((u.val^2 : ℕ) : ZMod q) = ((10:ℕ) : ZMod q) := by
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, pow_two, ← hu]
    norm_num
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hh

end Barrucand

namespace Barrucand
set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree151 : verify 151 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree152 : verify 152 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree153 : verify 153 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree154 : verify 154 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree155 : verify 155 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree156 : verify 156 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree157 : verify 157 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree158 : verify 158 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree159 : verify 159 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree160 : verify 160 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree161 : verify 161 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree162 : verify 162 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree163 : verify 163 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree164 : verify 164 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree165 : verify 165 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree166 : verify 166 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree167 : verify 167 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree168 : verify 168 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree169 : verify 169 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree170 : verify 170 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree171 : verify 171 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree172 : verify 172 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree173 : verify 173 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree174 : verify 174 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree175 : verify 175 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree176 : verify 176 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree177 : verify 177 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree178 : verify 178 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree179 : verify 179 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree180 : verify 180 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree181 : verify 181 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree182 : verify 182 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree183 : verify 183 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree184 : verify 184 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree185 : verify 185 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree186 : verify 186 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree187 : verify 187 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree188 : verify 188 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree189 : verify 189 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree190 : verify 190 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree191 : verify 191 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree192 : verify 192 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree193 : verify 193 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree194 : verify 194 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree195 : verify 195 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree196 : verify 196 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree197 : verify 197 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree198 : verify 198 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree199 : verify 199 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree200 : verify 200 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree201 : verify 201 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree202 : verify 202 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree203 : verify 203 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree204 : verify 204 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree205 : verify 205 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree206 : verify 206 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree207 : verify 207 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree208 : verify 208 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree209 : verify 209 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree210 : verify 210 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree211 : verify 211 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree212 : verify 212 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree213 : verify 213 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree214 : verify 214 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree215 : verify 215 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree216 : verify 216 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree217 : verify 217 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree218 : verify 218 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree219 : verify 219 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree220 : verify 220 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree221 : verify 221 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree222 : verify 222 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree223 : verify 223 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree224 : verify 224 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree225 : verify 225 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree226 : verify 226 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree227 : verify 227 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree228 : verify 228 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree229 : verify 229 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree230 : verify 230 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree231 : verify 231 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree232 : verify 232 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree233 : verify 233 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree234 : verify 234 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree235 : verify 235 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree236 : verify 236 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree237 : verify 237 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree238 : verify 238 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree239 : verify 239 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree240 : verify 240 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree241 : verify 241 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree242 : verify 242 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree243 : verify 243 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree244 : verify 244 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree245 : verify 245 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree246 : verify 246 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree247 : verify 247 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree248 : verify 248 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree249 : verify 249 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree250 : verify 250 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree251 : verify 251 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree252 : verify 252 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree253 : verify 253 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree254 : verify 254 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree255 : verify 255 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree256 : verify 256 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree257 : verify 257 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree258 : verify 258 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree259 : verify 259 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree260 : verify 260 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree261 : verify 261 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree262 : verify 262 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree263 : verify 263 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree264 : verify 264 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree265 : verify 265 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree266 : verify 266 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree267 : verify 267 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree268 : verify 268 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree269 : verify 269 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree270 : verify 270 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree271 : verify 271 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree272 : verify 272 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree273 : verify 273 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree274 : verify 274 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree275 : verify 275 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree276 : verify 276 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree277 : verify 277 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree278 : verify 278 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree279 : verify 279 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree280 : verify 280 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree281 : verify 281 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree282 : verify 282 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree283 : verify 283 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree284 : verify 284 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree285 : verify 285 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree286 : verify 286 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree287 : verify 287 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree288 : verify 288 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree289 : verify 289 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree290 : verify 290 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree291 : verify 291 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree292 : verify 292 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree293 : verify 293 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree294 : verify 294 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree295 : verify 295 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree296 : verify 296 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree297 : verify 297 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree298 : verify 298 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree299 : verify 299 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
private theorem degree300 : verify 300 := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem interval (n : ℕ) (hlo : 150 < n) (hhi : n ≤ 300) : verify n := by
  interval_cases n
  · exact degree151
  · exact degree152
  · exact degree153
  · exact degree154
  · exact degree155
  · exact degree156
  · exact degree157
  · exact degree158
  · exact degree159
  · exact degree160
  · exact degree161
  · exact degree162
  · exact degree163
  · exact degree164
  · exact degree165
  · exact degree166
  · exact degree167
  · exact degree168
  · exact degree169
  · exact degree170
  · exact degree171
  · exact degree172
  · exact degree173
  · exact degree174
  · exact degree175
  · exact degree176
  · exact degree177
  · exact degree178
  · exact degree179
  · exact degree180
  · exact degree181
  · exact degree182
  · exact degree183
  · exact degree184
  · exact degree185
  · exact degree186
  · exact degree187
  · exact degree188
  · exact degree189
  · exact degree190
  · exact degree191
  · exact degree192
  · exact degree193
  · exact degree194
  · exact degree195
  · exact degree196
  · exact degree197
  · exact degree198
  · exact degree199
  · exact degree200
  · exact degree201
  · exact degree202
  · exact degree203
  · exact degree204
  · exact degree205
  · exact degree206
  · exact degree207
  · exact degree208
  · exact degree209
  · exact degree210
  · exact degree211
  · exact degree212
  · exact degree213
  · exact degree214
  · exact degree215
  · exact degree216
  · exact degree217
  · exact degree218
  · exact degree219
  · exact degree220
  · exact degree221
  · exact degree222
  · exact degree223
  · exact degree224
  · exact degree225
  · exact degree226
  · exact degree227
  · exact degree228
  · exact degree229
  · exact degree230
  · exact degree231
  · exact degree232
  · exact degree233
  · exact degree234
  · exact degree235
  · exact degree236
  · exact degree237
  · exact degree238
  · exact degree239
  · exact degree240
  · exact degree241
  · exact degree242
  · exact degree243
  · exact degree244
  · exact degree245
  · exact degree246
  · exact degree247
  · exact degree248
  · exact degree249
  · exact degree250
  · exact degree251
  · exact degree252
  · exact degree253
  · exact degree254
  · exact degree255
  · exact degree256
  · exact degree257
  · exact degree258
  · exact degree259
  · exact degree260
  · exact degree261
  · exact degree262
  · exact degree263
  · exact degree264
  · exact degree265
  · exact degree266
  · exact degree267
  · exact degree268
  · exact degree269
  · exact degree270
  · exact degree271
  · exact degree272
  · exact degree273
  · exact degree274
  · exact degree275
  · exact degree276
  · exact degree277
  · exact degree278
  · exact degree279
  · exact degree280
  · exact degree281
  · exact degree282
  · exact degree283
  · exact degree284
  · exact degree285
  · exact degree286
  · exact degree287
  · exact degree288
  · exact degree289
  · exact degree290
  · exact degree291
  · exact degree292
  · exact degree293
  · exact degree294
  · exact degree295
  · exact degree296
  · exact degree297
  · exact degree298
  · exact degree299
  · exact degree300

end Barrucand

-- Step oeis-a002893.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a002893.R1.H2.R1.H2.R1.H1.R1
-- Credit: @istamenkovic
-- H2 := ∀ n : ℕ, 150 < n → n ≤ 300 → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →     (∀ p r : ℕ, p.Prime → 5 ≤ p → ¬ IsSquare (10 : ZMod p) → ¬ 6 ^ (p - 1) ≡ 1 [MOD p ^ 2] →       n ≠ 2 * p ^ (r + 1)) →     n ∉ [111, 123, 201, 213, 219, 237] →     Irreducible (g n)

theorem OMA.solution : OMA.R_oeis_a002893_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n hn hu hp hq he
  exact Barrucand.checked hn (Barrucand.assumptions n hp hq he) (Barrucand.interval n hn hu)
