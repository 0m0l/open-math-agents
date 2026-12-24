import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# The case with exact factors `3²` and `5` and no factor `7`

The abundancy and subset-sum interval certificates from the reduction apply to the
ordered prime factors after `3` and `5`. The first two of these primes have bounded
ranges, and a certificate for each pair covers both remaining primes and all exponents.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1.Seven

open private Box Box.mk Box.slots Box.next Box.remaining Box.minimum Box.upperNum Box.upperDen
  Box.Matches Box.Closed Slot.mk Slot.prime Slot.exponent Slot.fixed Slot.Fits
  Certificate Certificate.upper Certificate.size Certificate.nondeficient Certificate.bulk
  Certificate.jump Certificate.exponentSplit Certificate.compositeSkip Certificate.primeSplit
  certOk certOk_closes number divisorSum tailNum subsetMask checkBitsRange allSmallCovered
  from OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1

private def h1Box (p q : ℕ) : Box :=
  Box.mk [Slot.mk 3 2 true, Slot.mk 5 1 true, Slot.mk p 1 false, Slot.mk q 1 false] (q + 2) 2

private def mergeDivisors : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, a :: as, b :: bs =>
    if a ≤ b then a :: mergeDivisors fuel as (b :: bs)
    else b :: mergeDivisors fuel (a :: as) bs

private def mergeNat (xs ys : List ℕ) : List ℕ := mergeDivisors (xs.length + ys.length) xs ys

/-- Merge a scaled divisor list for each possible exponent of the next prime. -/
private def sortedDivs : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: xs =>
    let tail := sortedDivs xs
    (List.range (e + 1)).foldr (fun i acc => mergeNat (tail.map (p ^ i * ·)) acc) []

/-- The first nine divisors provide the initial subset sums. The other divisors
extend the covered interval by overlapping it with its translates. -/
private def intervalCertificate (b : Box) : Option Certificate :=
  let coordinates := Box.minimum b
  let m := number coordinates
  let sum := divisorSum coordinates
  let deficiency := 2 * m - sum
  let remaining := Box.remaining b
  if remaining = 2 ∧ deficiency * Box.next b < 2 * m then none
  else
    let total := sum - m
    let seed := ((List.range' 1 60).filter fun d => m % d == 0).take 9
    let bits := subsetMask seed
    [8, 12, 23, 27, 36].findSome? fun c =>
      if 2 * m * remaining * c ≤ deficiency * (total - 2 * c) ∧ 2 * c ≤ seed.sum then
        if checkBitsRange bits c (seed.sum - c) &&
            allSmallCovered seed 9 c (Nat.gcd (2 * m) sum) then
          some (Certificate.bulk (sortedDivs coordinates).dropLast 9 c)
        else none
      else none

/-- Split exponents into equality and a larger lower bound, or test whether the
next odd candidate is the next prime factor. A range can be skipped when taking
any prime in it would give a nondeficient proper divisor. -/
private def searchCertificate : ℕ → Box → Option Certificate
  | 0, _ => none
  | fuel + 1, b =>
    let slots := Box.slots b
    let next := Box.next b
    let remaining := Box.remaining b
    let m := number (Box.minimum b)
    let sum := divisorSum (Box.minimum b)
    if Box.upperNum b ≤ 2 * Box.upperDen b then some Certificate.upper
    else if 10 ^ 21 ≤ m * tailNum next remaining then some Certificate.size
    else if 0 < remaining ∧ 2 * m ≤ sum then some Certificate.nondeficient
    else
      let free := slots.findIdx? fun s => !Slot.fixed s
      let interval := if free.isNone then intervalCertificate b else none
      match interval with
      | some cert => some cert
      | none =>
        let stop := 2 * ((sum / (2 * m - sum) + 1) / 2) + 1
        if 2 ≤ remaining ∧ next + 4 < stop then
          Certificate.jump stop 0 [] [] <$> searchCertificate fuel (Box.mk slots stop remaining)
        else
          match free with
          | some i => do
            let s ← slots[i]?
            let fixed := Slot.mk (Slot.prime s) (Slot.exponent s) true
            let larger := Slot.mk (Slot.prime s) (Slot.exponent s + 1) false
            let equalCase ← searchCertificate fuel (Box.mk (slots.set i fixed) next remaining)
            let largerCase ← searchCertificate fuel (Box.mk (slots.set i larger) next remaining)
            pure (Certificate.exponentSplit i equalCase largerCase)
          | none =>
            match remaining with
            | 0 => none
            | r + 1 =>
              let skip := Box.mk slots (next + 2) (r + 1)
              let d := next.minFac
              if d < next then
                Certificate.compositeSkip d <$> searchCertificate fuel skip
              else do
                let takePrime ← searchCertificate fuel
                  (Box.mk (slots ++ [Slot.mk next 1 false]) (next + 2) r)
                let skipPrime ← searchCertificate fuel skip
                pure (Certificate.primeSplit takePrime skipPrime)

private def checkedPair (p q : ℕ) : Bool :=
  let b := h1Box p q
  match searchCertificate 32 b with
  | none => false
  | some cert => certOk cert b

private theorem checkedPair_closed {p q : ℕ} (hqodd : Odd q)
    (h : checkedPair p q = true) : Box.Closed (h1Box p q) := by
  cases hcert : searchCertificate 32 (h1Box p q) with
  | none => simp [checkedPair, hcert] at h
  | some cert =>
    refine certOk_closes (c := cert) (by change 1 < q + 2; omega) ?_ ?_
    · change Odd (q + 2)
      obtain ⟨k, hk⟩ := hqodd
      exact ⟨k + 1, by omega⟩
    · simpa [checkedPair, hcert] using h

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem pairsChecked {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpmin : 11 ≤ p) (hpmax : p ≤ 19) (hqmax : q ≤ 59) :
    checkedPair p q = true := by
  interval_cases p <;> norm_num at hp
  all_goals
    interval_cases q <;> norm_num at hq
    all_goals decide +kernel

open private PrimeCoordinates primeCoordinates primeCoordinates_prime_pos primeCoordinates_odd
  primeCoordinates_pairwise primeCoordinates_prod primeCoordinates_right TailFits tailFits_of_sorted
  from OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1

private theorem h1Case : H1 := by
  intro n p q r s hsize hodd hab hprimitive _hseven hsort hthree hfive hpmin hpmax hqmax
  by_contra hnps
  let ep := n.factorization p
  let eq := n.factorization q
  let xs : List (ℕ × ℕ) := [(3, 2), (5, 1), (p, ep), (q, eq)]
  let ys : List (ℕ × ℕ) := [(r, n.factorization r), (s, n.factorization s)]
  have hcoords : primeCoordinates n = xs ++ ys := by
    simp [primeCoordinates, hsort, hthree, hfive, xs, ys, ep, eq]
  have hvalid : PrimeCoordinates (xs ++ ys) := by
    rw [← hcoords]
    exact ⟨fun _ h => (primeCoordinates_prime_pos h).1, primeCoordinates_pairwise n⟩
  have hlocal (x : ℕ × ℕ) (hx : x ∈ xs ++ ys) : x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 := by
    have hm : x ∈ primeCoordinates n := hcoords.symm ▸ hx
    have hp := primeCoordinates_prime_pos hm
    exact ⟨hp.1, primeCoordinates_odd hodd hm, hp.2⟩
  have hp := hlocal (p, ep) (by simp [xs])
  have hq := hlocal (q, eq) (by simp [xs])
  have hpq : p < q := by
    have hs := n.primeFactors.sortedLT_sort.pairwise
    rw [hsort] at hs
    have hpqr := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2
    exact (List.pairwise_cons.mp hpqr).1 q (by simp)
  have hchecked := pairsChecked hp.1 hq.1 hpq hpmin hpmax hqmax
  have hfit : List.Forall₂ Slot.Fits (Box.slots (h1Box p q)) xs :=
    .cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
      (.cons ⟨by decide, rfl, le_rfl, fun _ => rfl⟩
        (.cons ⟨hp.1, rfl, hp.2.2, by simp⟩
          (.cons ⟨hq.1, rfl, hq.2.2, by simp⟩ .nil)))
  have htail : TailFits (q + 2) ys := by
    have hqmin := hq.1.two_le
    refine tailFits_of_sorted (by omega) ?_ (fun y hy => hlocal y (List.mem_append_right xs hy))
      (primeCoordinates_right hvalid).2
    intro y hy
    have hlt : q < y.1 :=
      (List.pairwise_append.mp hvalid.2).2.2 (q, eq) (by simp [xs]) y hy
    obtain ⟨i, hi⟩ := hq.2.1
    obtain ⟨j, hj⟩ := (hlocal y (List.mem_append_right xs hy)).2.1
    omega
  have hm : Box.Matches (h1Box p q) xs ys := ⟨hfit, htail, rfl⟩
  have hn : number (xs ++ ys) = n := by
    rw [← hcoords]
    exact primeCoordinates_prod hab.pos.ne'
  have hw : n.Weird := ⟨hab, hnps⟩
  rw [← hn] at hw hprimitive hsize
  exact checkedPair_closed hq.2.1 hchecked xs ys hm hvalid hw hprimitive hsize

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1.Seven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1.H1 := by
  exact OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H2_R1.Seven.h1Case
