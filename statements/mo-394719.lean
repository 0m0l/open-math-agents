import Mathlib

/-!
# Replacing the period-28 prefix of an angled internal address

Source: https://mathoverflow.net/questions/394719

For each of the 256 binary periodic angles formed by concatenating eight choices of
`011` or `100` followed by `0111`, take the angled internal address of its period-28
island. Append the specified suffix, starting with the edge from 28 to 56 of angle
1/2 and ending at period 1378. Every resulting address is realizable in the Mandelbrot set.

We use the equivalent external-ray description of finite addresses in Schleicher,
https://arxiv.org/abs/math/9411238 (published version, Theorem 2.1, Definition 2.4,
Proposition 3.5 and the discussion of hyperbolic components). A finite internal
address is realized exactly when a periodic external angle has its associated
star-periodic kneading word. Lemma 4.2 gives the angle denominators. On every new
edge the positive remainder is 1, 28 or the current period. Each is already in
the address, so the orbit clause in Lemma 4.2 gives the quotient plus one.
Theorem 4.3 lets us use the original prefix numerators and the prescribed new
numerators (all 1), since the denominators are fixed by their address entries.

Kneading positions and periods are one-based. The binary part of a kneading word
is stored with position 1 at the least significant bit. Its terminal star is implicit.
-/

namespace OMA.S_mo_394719

/-- Numerator of the external angle with denominator 2^28 − 1. -/
def rayNumerator (choice : Fin 256) : ℕ :=
  16 * ((List.range 8).foldl (fun n k =>
    8 * n + (if (choice.val / 2 ^ (7 - k)) % 2 = 0 then 3 else 4)) 0) + 7

/-- Symbol at position i+1 in the doubling itinerary. The symbol 2 represents a star. -/
def raySymbol (numerator i : ℕ) : ℕ :=
  let modulus := 2 ^ 28 - 1
  let doubled := 2 * ((2 ^ i * numerator) % modulus)
  if doubled = numerator ∨ doubled = numerator + modulus then 2
  else if numerator < doubled ∧ doubled < numerator + modulus then 1 else 0

def exactRayPeriod (numerator : ℕ) : Bool :=
  (List.range 27).all (fun i => raySymbol numerator i != 2) &&
    (raySymbol numerator 27 == 2)

/-- Read the first 27 symbols and their internal address from the ray itinerary.
The address is stored in reverse order, so its head is the current period. -/
def rayPrefix (numerator : ℕ) : ℕ × List ℕ :=
  (List.range 26).foldl (fun (bits, periods) k =>
    let i := k + 1
    let period := periods.headD 1
    let symbol := raySymbol numerator i
    let nextPeriods :=
      if symbol = (bits / 2 ^ (i % period)) % 2 then periods else (i + 1) :: periods
    (bits + symbol * 2 ^ i, nextPeriods)) (1, [1])

/-- Target period and angle denominator for each new edge, in order. -/
def suffix : List (ℕ × ℕ) :=
  [(56, 2), (57, 2), (58, 2), (144, 3), (145, 2), (146, 2),
   (320, 3), (321, 2), (322, 2), (672, 3), (673, 2), (674, 2),
   (1376, 3), (1377, 2), (1378, 2)]

/-- A power of two, computed in blocks of 32 bits. -/
def powTwo (n : ℕ) : ℕ := 4294967296 ^ (n / 32) * 2 ^ (n % 32)

/-- Extend the periodic binary prefix to target, flipping the last symbol to make
target the first difference from the previous periodic continuation. -/
def appendPeriod (bits period target : ℕ) : ℕ :=
  let repeated := bits * ((powTwo (period * ((target - 1) / period + 1)) - 1) / (powTwo period - 1))
  let lastPlace := powTwo (target - 1)
  repeated % lastPlace + (1 - (repeated / lastPlace) % 2) * lastPlace

/-- Convert the prescribed address back to a kneading word. Replace the star at
28 by the bit that makes 28 an address entry, then extend through the suffix.
Only positions before 1378 are read as binary symbols. The last symbol is a star. -/
def replacementWord (numerator : ℕ) : ℕ × List ℕ :=
  let (prefixBits, prefixPeriods) := rayPrefix numerator
  let period := prefixPeriods.headD 1
  let at28 := prefixBits + (1 - (prefixBits / 2 ^ (27 % period)) % 2) * 2 ^ 27
  suffix.foldl (fun (bits, periods) (target, _) =>
    (appendPeriod bits (periods.headD 28) target, target :: periods))
    (at28, 28 :: prefixPeriods)

/-- Check the suffix denominators using the orbit of the earlier address entry
r. At each edge, r may also be the current period itself. -/
def suffixDenominators : Bool :=
  (suffix.foldl (fun (ok, periods) (target, q) =>
    let s := periods.headD 28
    let r := (target - 1) % s + 1
    (ok && periods.contains r && ((target - r) / s + 1 == q), target :: periods))
    (true, [28, 1])).1

/-- Test one symbol of a periodic ray's kneading word. -/
def symbolMatches (numerator modulus bits i : ℕ) : Bool :=
  let doubled := 2 * ((powTwo i * numerator) % modulus)
  let otherBoundary := numerator + modulus
  if bits / powTwo i % 2 = 1 then
    (numerator + 1).ble doubled && (doubled + 1).ble otherBoundary
  else
    (doubled + 1).ble numerator || (otherBoundary + 1).ble doubled

/-- Test the predicate on the interval starting at offset, of length 2^depth. -/
def checkBlock (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, offset => test offset
  | depth + 1, offset =>
    checkBlock test depth offset && checkBlock test depth (offset + powTwo depth)

def matchesKneading (numerator modulus bits : ℕ) : Bool :=
  let lastDoubled := 2 * ((powTwo 1377 * numerator) % modulus)
  ((lastDoubled == numerator) || (lastDoubled == numerator + modulus)) &&
    checkBlock (fun i => (1377 : ℕ).ble i || symbolMatches numerator modulus bits i) 11 0

def extendsPrefix (prefixNumerator witnessNumerator : ℕ) : Bool :=
  let modulus := powTwo 1378 - 1
  ((1 : ℕ).ble witnessNumerator && (witnessNumerator + 1).ble modulus) &&
    matchesKneading witnessNumerator modulus (replacementWord prefixNumerator).1

theorem main :
    suffixDenominators = true ∧
    (∀ choice : Fin 256, exactRayPeriod (rayNumerator choice) = true ∧
      ∃ witnessNumerator : ℕ, extendsPrefix (rayNumerator choice) witnessNumerator = true) := by
  sorry

end OMA.S_mo_394719
