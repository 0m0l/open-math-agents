import OMAReductions.R_oeis_a085044_R2

/-!
Strengthening of step H2 of `oeis-a085044.R2`.

First, layer `e = 0` (odd inputs) is already vacuous in `R2.H2` and is
eliminated outright. The remaining 21 dyadic layers are split and sharpened:
* `H1` covers all 11 odd exponents `e = 2*v + 1` (`v : Fin 11`) with three
  infinite prime-tuple obstructions (`1 + p = 2^(v+1) q` covering both
  `p ∤ m` and `p ∥ m`, `1 + 2^(v+1) p = q r`, and `2^(v+1) + p = q r`).
* `H2` isolates the densest even layer `e = 2` (`4 * m`), proving `3 ∣ m`,
  `5 ∣ m ∨ 13 ∣ m`, the infinite Pell family `1 + p^2 = 2 q^2` (covering
  `p ∤ m` and `p^2 ∥ m`), the family `4 + p^2 = q r^2`, and three new
  pairwise-disjoint hitting sets.
* `H3` covers `e ∈ {4, 6, 8, 10}` with 11 new disjoint hitting sets plus
  `16 + p^2 = q r s` at `e = 4` and `64 + p^2 = q r^2` at `e = 8`.
* `H4` covers `e ∈ {12, 14, 16, 18, 20}` with 13 new disjoint hitting sets
  plus `4096 + p^2 = q r s t` at `e = 12`, `1024 + p^2 = q r^2` at `e = 14`,
  and `16384 + p^2 = q r^2` at `e = 20`.
-/

namespace OMA.R_oeis_a085044_R2_H2_R1
open Finset

/-- Odd dyadic exponents `e = 2 * v + 1` (`v : Fin 11`), sharpened with three
infinite prime-tuple obstructions. -/
def H1 : Prop :=
  let rows : List (List (Finset ℕ)) := [
    [{77491, 154981}, {77377, 154753}],
    [{9677, 38707}, {9521, 38083}],
    [{1039, 8311}, {1033, 8263}],
    [{149, 2383}, {191, 199, 37993}, {163, 233, 37963}],
    [{113, 167, 18839}, {107, 179, 19121}, {101, 191, 19259}],
    [{89, 103, 9103}, {79, 113, 8863}, {67, 131, 8713}],
    [{61, 79, 4691}, {53, 83, 4271}],
    [{43, 59, 2281}, {37, 71, 2371}],
    [{31, 43, 821}, {29, 41, 677}],
    [{31, 47, 433}],
    [{17, 137, 281}]]
  ∀ (v : Fin 11) (m : ℕ), Odd m →
    (∀ S ∈ rows[v.val]!, ∃ p ∈ S, p ∣ m) →
    (∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q →
      1 + p = 2 ^ (v.val + 1) * q → q ∣ m ∨ p ^ 2 ∣ m) →
    (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → q ≠ r →
      1 + 2 ^ (v.val + 1) * p = q * r → p ∣ m ∨ q ∣ m ∨ r ∣ m) →
    (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → q ≠ r →
      2 ^ (v.val + 1) + p = q * r → p ∣ m ∨ q ∣ m ∨ r ∣ m) →
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ (2 * v.val + 1) * m).divisors.card + k.divisors.card =
      (2 ^ (2 * v.val + 1) * m + k).divisors.card

/-- Layer `e = 2` (`4 * m`): requires `3 ∣ m`, `5 ∣ m ∨ 13 ∣ m`, Pell and
`4 + p^2 = q r^2` obstructions, and six disjoint hitting sets. -/
def H2 : Prop :=
  let rows : List (Finset ℕ) := [
    {1973, 1993, 44263},
    {937, 2333, 2557, 18691},
    {677, 1493, 5897, 19301},
    {1229, 1433, 5021, 23509},
    {877, 1609, 6029, 23059},
    {929, 1297, 8929, 25931}]
  ∀ m : ℕ, Odd m → 3 ∣ m → (5 ∣ m ∨ 13 ∣ m) →
    (∀ S ∈ rows, ∃ p ∈ S, p ∣ m) →
    (∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → 1 + p ^ 2 = 2 * q ^ 2 →
      q ∣ m ∨ (p ∣ m ∧ ¬ p ^ 2 ∣ m) ∨ p ^ 3 ∣ m) →
    (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → q ≠ r →
      4 + p ^ 2 = q * r ^ 2 → p ∣ m ∨ q ∣ m ∨ r ∣ m) →
    ∃ k : ℕ, 1 ≤ k ∧ (4 * m).divisors.card + k.divisors.card = (4 * m + k).divisors.card

/-- Even dyadic exponents `e ∈ {4, 6, 8, 10}`, sharpened with 11 new disjoint
seed sets and infinite families at `e = 4` and `e = 8`. -/
def H3 : Prop :=
  let rows : List (List (Finset ℕ)) := [
    [{2081, 2861, 4517, 163991}, {1993, 3373, 3533, 154111}, {613, 641, 709, 16691}, {313, 881, 2089, 24001}, {277, 1493, 1777, 27109}],
    [{137, 313, 367, 479, 577, 1249}, {113, 373, 383, 433, 439, 1549}, {89, 139, 277, 557, 1237, 2153}, {349, 673, 733, 809, 1171, 3001}, {293, 569, 761, 1087, 1657, 2477}, {241, 257, 883, 919, 1709, 6221}],
    [{349, 17393, 46027}, {229, 11393, 24443}, {53, 23663, 199337}, {41, 24877, 368153}, {37, 8647, 54617}],
    [{17, 23, 37, 5309, 5569}, {5, 143551, 1318841}, {3, 48821, 439357, 439421}, {13, 43, 1129, 5897, 10141}, {29, 103, 57709, 100517, 621871}]]
  ∀ (v : Fin 4) (m : ℕ), Odd m →
    (∀ S ∈ rows[v.val]!, ∃ p ∈ S, p ∣ m) →
    (v.val = 0 → ∀ p q r s : ℕ, p.Prime → q.Prime → r.Prime → s.Prime →
      Odd p → Odd q → Odd r → Odd s → q ≠ r → q ≠ s → r ≠ s →
      16 + p ^ 2 = q * r * s → p ∣ m ∨ q ∣ m ∨ r ∣ m ∨ s ∣ m) →
    (v.val = 2 → ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      Odd p → Odd q → Odd r → q ≠ r →
      64 + p ^ 2 = q * r ^ 2 → p ∣ m ∨ q ∣ m ∨ r ∣ m) →
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ (2 * (v.val + 2)) * m).divisors.card + k.divisors.card =
      (2 ^ (2 * (v.val + 2)) * m + k).divisors.card

/-- Even dyadic exponents `e ∈ {12, 14, 16, 18, 20}`, sharpened with 13 new
disjoint seed sets and infinite families at `e = 12`, `e = 14`, and `e = 20`. -/
def H4 : Prop :=
  let rows : List (List (Finset ℕ)) := [
    [{173, 373, 617, 809, 179471}, {241, 269, 389, 857, 147011}, {53, 101, 149, 661, 22961}, {41, 109, 293, 521, 26119}, {37, 97, 137, 709, 18671}],
    [{1033, 2213, 3373, 87811}, {569, 701, 1013, 20101}, {397, 613, 1097, 16339}, {181, 4673, 12373}],
    [{17, 37, 61, 73, 109, 251, 293}, {5, 4337, 4441, 109717}, {3, 16249, 438467, 438979}, {53, 101, 149, 461, 653, 661, 761}, {29, 43, 229, 269, 389, 601, 1777}],
    [{5, 1609, 2879, 5209, 327881}, {3, 439, 887, 4801, 388369}, {17, 37, 617, 16488541, 24991321}, {13, 43, 3137, 1665841, 3693479}],
    [{41, 3727, 8273}, {53, 137, 607}, {29, 21227, 535793}, {17, 10453, 378137}]]
  ∀ (v : Fin 5) (m : ℕ), Odd m →
    (∀ S ∈ rows[v.val]!, ∃ p ∈ S, p ∣ m) →
    (v.val = 0 → ∀ p q r s t : ℕ, p.Prime → q.Prime → r.Prime → s.Prime → t.Prime →
      Odd p → Odd q → Odd r → Odd s → Odd t →
      q ≠ r → q ≠ s → q ≠ t → r ≠ s → r ≠ t → s ≠ t →
      4096 + p ^ 2 = q * r * s * t → p ∣ m ∨ q ∣ m ∨ r ∣ m ∨ s ∣ m ∨ t ∣ m) →
    (v.val = 1 → ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → q ≠ r →
      1024 + p ^ 2 = q * r ^ 2 → p ∣ m ∨ q ∣ m ∨ r ∣ m) →
    (v.val = 4 → ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → Odd p → Odd q → Odd r → q ≠ r →
      16384 + p ^ 2 = q * r ^ 2 → p ∣ m ∨ q ∣ m ∨ r ∣ m) →
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ (2 * (v.val + 6)) * m).divisors.card + k.divisors.card =
      (2 ^ (2 * (v.val + 6)) * m + k).divisors.card

section Helpers

private lemma primePowerCard {p k : ℕ} (hp : p.Prime) :
    (p ^ k).divisors.card = k + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private lemma primeCard {p : ℕ} (hp : p.Prime) : p.divisors.card = 2 := by
  simpa only [pow_one] using primePowerCard hp (k := 1)

private lemma dyadicCard (e : ℕ) {m : ℕ} (hm : Odd m) :
    (2 ^ e * m).divisors.card = (e + 1) * m.divisors.card := by
  have c2 : Nat.Coprime (2 ^ e) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat).pow_left e
  rw [c2.card_divisors_mul, primePowerCard Nat.prime_two]

private lemma oddPos {m : ℕ} (hm : Odd m) : 0 < m := by
  obtain ⟨j, hj⟩ := hm
  omega

private lemma factoredCard (L : List (ℕ × ℕ))
    (primes : ∀ x ∈ L, x.1.Prime)
    (cop : L.Pairwise (fun x y => Nat.Coprime x.1 y.1)) :
    ((L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod).divisors.card =
      (L.map (fun (x : ℕ × ℕ) => x.2 + 1)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hp := primes a (by simp)
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp cop
    have hcop : Nat.Coprime (a.1 ^ a.2) (L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro v hv
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
      exact (head b hb).pow_left _ |>.pow_right _
    simp only [List.map_cons, List.prod_cons]
    rw [hcop.card_divisors_mul, primePowerCard hp, ih (fun b hb => primes b (by simp [hb])) tail]

private lemma certSeed {e c m : ℕ} (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ e * m).divisors.card + k.divisors.card =
      (2 ^ e * m + k).divisors.card)
    (P : Finset ℕ) (A B : List (ℕ × ℕ))
    (hc : 0 < c)
    (pa : ∀ x ∈ A, Nat.Prime x.1) (ca : A.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (pb : ∀ x ∈ B, Nat.Prime x.1) (cb : B.Pairwise (fun x y => Nat.Coprime x.1 y.1))
    (va : (A.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod = c)
    (vb : (B.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod = 2 ^ e + c)
    (counts : e + 1 + (A.map (fun (x : ℕ × ℕ) => x.2 + 1)).prod =
      (B.map (fun (x : ℕ × ℕ) => x.2 + 1)).prod)
    (sa : ∀ x ∈ A, x.1 = 2 ∨ x.1 ∈ P)
    (sb : ∀ x ∈ B, x.1 = 2 ∨ x.1 ∈ P) :
    ∃ p ∈ P, p ∣ m := by
  by_contra! miss
  have two : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  have copList : ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, Nat.Prime x.1) →
      (∀ x ∈ L, x.1 = 2 ∨ x.1 ∈ P) →
      Nat.Coprime (L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod m := by
    intro L hL hs
    apply Nat.coprime_list_prod_left_iff.mpr
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    rcases hs x hx with h2 | hxP
    · rw [h2]; exact two.pow_left x.2
    · exact ((hL x hx).coprime_iff_not_dvd.mpr (miss x.1 hxP)).pow_left x.2
  have h1 : Nat.Coprime c m := va ▸ copList A pa sa
  have h2 : Nat.Coprime (2 ^ e + c) m := vb ▸ copList B pb sb
  apply bad
  refine ⟨c * m, Nat.mul_pos hc (oddPos hm), ?_⟩
  rw [← add_mul, (two.pow_left e).card_divisors_mul, h1.card_divisors_mul,
    h2.card_divisors_mul, ← add_mul, primePowerCard Nat.prime_two]
  have a := factoredCard A pa ca
  have b := factoredCard B pb cb
  rw [va] at a
  rw [vb] at b
  rw [a, b, counts]

private lemma prime_mem_product {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (pr : ∀ q ∈ L, q.Prime) (dv : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.not_dvd_one dv).elim
  | cons a L ih =>
    rw [List.prod_cons] at dv
    rcases hp.dvd_mul.mp dv with left | right
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp (pr a (by simp))).mp left))
    · exact List.mem_cons.mpr (.inr (ih (fun q hq => pr q (by simp [hq])) right))

private lemma checked_lucas (n : ℕ) (g : ZMod n) (L : List ℕ)
    (fact : n - 1 = L.prod) (pr : ∀ q ∈ L, Nat.Prime q)
    (one : g ^ (n - 1) = 1) (rest : ∀ q ∈ L, g ^ ((n - 1) / q) ≠ 1) : n.Prime := by
  apply lucas_primality n g one
  intro q hq dv
  exact rest q (prime_mem_product hq L pr (fact ▸ dv))

private lemma cert2 : Nat.Prime 2 := by norm_num1
private lemma cert3 : Nat.Prime 3 := by norm_num1
private lemma cert5 : Nat.Prime 5 := by norm_num1
private lemma cert11 : Nat.Prime 11 := by norm_num1
private lemma cert13 : Nat.Prime 13 := by norm_num1
private lemma cert17 : Nat.Prime 17 := by norm_num1
private lemma cert19 : Nat.Prime 19 := by norm_num1
private lemma cert23 : Nat.Prime 23 := by norm_num1
private lemma cert29 : Nat.Prime 29 := by norm_num1
private lemma cert37 : Nat.Prime 37 := by norm_num1
private lemma cert41 : Nat.Prime 41 := by norm_num1
private lemma cert43 : Nat.Prime 43 := by norm_num1
private lemma cert47 : Nat.Prime 47 := by norm_num1
private lemma cert53 : Nat.Prime 53 := by norm_num1
private lemma cert89 : Nat.Prime 89 := by norm_num1
private lemma cert97 : Nat.Prime 97 := by norm_num1
private lemma cert101 : Nat.Prime 101 := by norm_num1
private lemma cert103 : Nat.Prime 103 := by norm_num1
private lemma cert109 : Nat.Prime 109 := by norm_num1
private lemma cert137 : Nat.Prime 137 := by norm_num1
private lemma cert149 : Nat.Prime 149 := by norm_num1
private lemma cert181 : Nat.Prime 181 := by norm_num1
private lemma cert229 : Nat.Prime 229 := by norm_num1
private lemma cert241 : Nat.Prime 241 := by norm_num1
private lemma cert257 : Nat.Prime 257 := by norm_num1
private lemma cert269 : Nat.Prime 269 := by norm_num1
private lemma cert277 : Nat.Prime 277 := by norm_num1
private lemma cert293 : Nat.Prime 293 := by norm_num1
private lemma cert313 : Nat.Prime 313 := by norm_num1
private lemma cert349 : Nat.Prime 349 := by norm_num1
private lemma cert389 : Nat.Prime 389 := by norm_num1
private lemma cert397 : Nat.Prime 397 := by norm_num1
private lemma cert461 : Nat.Prime 461 := by norm_num1
private lemma cert521 : Nat.Prime 521 := by norm_num1
private lemma cert569 : Nat.Prime 569 := by norm_num1
private lemma cert601 : Nat.Prime 601 := by norm_num1
private lemma cert607 : Nat.Prime 607 := by norm_num1
private lemma cert613 : Nat.Prime 613 := by norm_num1
private lemma cert617 : Nat.Prime 617 := by norm_num1
private lemma cert631 : Nat.Prime 631 := by norm_num1
private lemma cert641 : Nat.Prime 641 := by norm_num1
private lemma cert653 : Nat.Prime 653 := by norm_num1
private lemma cert661 : Nat.Prime 661 := by norm_num1
private lemma cert673 : Nat.Prime 673 := by norm_num1
private lemma cert701 : Nat.Prime 701 := by norm_num1
private lemma cert709 : Nat.Prime 709 := by norm_num1
private lemma cert733 : Nat.Prime 733 := by norm_num1
private lemma cert761 : Nat.Prime 761 := by norm_num1
private lemma cert809 : Nat.Prime 809 := by norm_num1
private lemma cert877 : Nat.Prime 877 := by norm_num1
private lemma cert881 : Nat.Prime 881 := by norm_num1
private lemma cert883 : Nat.Prime 883 := by norm_num1
private lemma cert919 : Nat.Prime 919 := by norm_num1
private lemma cert929 : Nat.Prime 929 := by norm_num1
private lemma cert1013 : Nat.Prime 1013 := by norm_num1
private lemma cert1087 : Nat.Prime 1087 := by norm_num1
private lemma cert1091 : Nat.Prime 1091 := by norm_num1
private lemma cert1097 : Nat.Prime 1097 := by norm_num1
private lemma cert1129 : Nat.Prime 1129 := by norm_num1
private lemma cert1171 : Nat.Prime 1171 := by norm_num1
private lemma cert1229 : Nat.Prime 1229 := by norm_num1
private lemma cert1297 : Nat.Prime 1297 := by norm_num1
private lemma cert1433 : Nat.Prime 1433 := by norm_num1
private lemma cert1493 : Nat.Prime 1493 := by norm_num1
private lemma cert1609 : Nat.Prime 1609 := by norm_num1
private lemma cert1657 : Nat.Prime 1657 := by norm_num1
private lemma cert1709 : Nat.Prime 1709 := by norm_num1
private lemma cert1777 : Nat.Prime 1777 := by norm_num1
private lemma cert1933 : Nat.Prime 1933 := by norm_num1
private lemma cert1949 : Nat.Prime 1949 := by norm_num1
private lemma cert2089 : Nat.Prime 2089 := by norm_num1
private lemma cert2477 : Nat.Prime 2477 := by norm_num1
private lemma cert2707 : Nat.Prime 2707 := by norm_num1
private lemma cert3001 : Nat.Prime 3001 := by norm_num1
private lemma cert3137 : Nat.Prime 3137 := by norm_num1
private lemma cert3491 : Nat.Prime 3491 := by norm_num1
private lemma cert4297 : Nat.Prime 4297 := by norm_num1
private lemma cert4673 : Nat.Prime 4673 := by norm_num1
private lemma cert5021 : Nat.Prime 5021 := by norm_num1
private lemma cert5897 : Nat.Prime 5897 := by norm_num1
private lemma cert6029 : Nat.Prime 6029 := by norm_num1
private lemma cert6221 : Nat.Prime 6221 := by norm_num1
private lemma cert8647 : Nat.Prime 8647 := by norm_num1
private lemma cert8929 : Nat.Prime 8929 := by norm_num1
private lemma cert10141 : Nat.Prime 10141 := by norm_num1
private lemma cert10453 : Nat.Prime 10453 := by norm_num1
private lemma cert12373 : Nat.Prime 12373 := by norm_num1
private lemma cert16339 : Nat.Prime 16339 := by norm_num1
private lemma cert16691 : Nat.Prime 16691 := by norm_num1
private lemma cert18671 : Nat.Prime 18671 := by norm_num1
private lemma cert20101 : Nat.Prime 20101 := by norm_num1
private lemma cert21227 : Nat.Prime 21227 := by norm_num1
private lemma cert22961 : Nat.Prime 22961 := by norm_num1
private lemma cert23059 : Nat.Prime 23059 := by norm_num1
private lemma cert23509 : Nat.Prime 23509 := by norm_num1
private lemma cert23663 : Nat.Prime 23663 := by norm_num1
private lemma cert24001 : Nat.Prime 24001 := by norm_num1
private lemma cert24877 : Nat.Prime 24877 := by norm_num1
private lemma cert24917 : Nat.Prime 24917 := by norm_num1
private lemma cert25931 : Nat.Prime 25931 := by norm_num1
private lemma cert26119 : Nat.Prime 26119 := by norm_num1
private lemma cert27109 : Nat.Prime 27109 := by norm_num1
private lemma cert33487 : Nat.Prime 33487 := by norm_num1
private lemma cert54617 : Nat.Prime 54617 := by norm_num1
private lemma cert57709 : Nat.Prime 57709 := by norm_num1

private lemma cert100517 : Nat.Prime 100517 := by
  apply checked_lucas 100517 2 [2, 2, 13, 1933]
  · decide +kernel
  · simp [cert2, cert13, cert1933]
  · change (2 : ZMod 100517) ^ 100516 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert199337 : Nat.Prime 199337 := by
  apply checked_lucas 199337 3 [2, 2, 2, 24917]
  · decide +kernel
  · simp [cert2, cert24917]
  · change (3 : ZMod 199337) ^ 199336 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert368153 : Nat.Prime 368153 := by
  apply checked_lucas 368153 3 [2, 2, 2, 17, 2707]
  · decide +kernel
  · simp [cert2, cert17, cert2707]
  · change (3 : ZMod 368153) ^ 368152 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert378137 : Nat.Prime 378137 := by
  apply checked_lucas 378137 3 [2, 2, 2, 11, 4297]
  · decide +kernel
  · simp [cert2, cert11, cert4297]
  · change (3 : ZMod 378137) ^ 378136 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert535793 : Nat.Prime 535793 := by
  apply checked_lucas 535793 3 [2, 2, 2, 2, 33487]
  · decide +kernel
  · simp [cert2, cert33487]
  · change (3 : ZMod 535793) ^ 535792 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert621871 : Nat.Prime 621871 := by
  apply checked_lucas 621871 15 [2, 3, 5, 19, 1091]
  · decide +kernel
  · simp [cert2, cert3, cert5, cert19, cert1091]
  · change (15 : ZMod 621871) ^ 621870 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert1665841 : Nat.Prime 1665841 := by
  apply checked_lucas 1665841 13 [2, 2, 2, 2, 3, 5, 11, 631]
  · decide +kernel
  · simp [cert2, cert3, cert5, cert11, cert631]
  · change (13 : ZMod 1665841) ^ 1665840 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert3693479 : Nat.Prime 3693479 := by
  apply checked_lucas 3693479 11 [2, 23, 23, 3491]
  · decide +kernel
  · simp [cert2, cert23, cert3491]
  · change (11 : ZMod 3693479) ^ 3693478 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert16488541 : Nat.Prime 16488541 := by
  apply checked_lucas 16488541 6 [2, 2, 3, 3, 5, 47, 1949]
  · decide +kernel
  · simp [cert2, cert3, cert5, cert47, cert1949]
  · change (6 : ZMod 16488541) ^ 16488540 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert208261 : Nat.Prime 208261 := by
  apply checked_lucas 208261 2 [2, 2, 3, 3, 5, 13, 89]
  · decide +kernel
  · simp [cert2, cert3, cert5, cert13, cert89]
  · change (2 : ZMod 208261) ^ 208260 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma cert24991321 : Nat.Prime 24991321 := by
  apply checked_lucas 24991321 14 [2, 2, 2, 3, 5, 208261]
  · decide +kernel
  · simp [cert2, cert3, cert5, cert208261]
  · change (14 : ZMod 24991321) ^ 24991320 = 1
    reduce_mod_char
  · intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel

private lemma oddPairWitness {v m p q : ℕ} (hm : Odd m)
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (rel : 1 + p = 2 ^ (v + 1) * q) (hqm : ¬ q ∣ m) (hp2 : ¬ p ^ 2 ∣ m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ (2 * v + 1) * m).divisors.card + k.divisors.card =
      (2 ^ (2 * v + 1) * m + k).divisors.card := by
  by_cases hpm : p ∣ m
  · obtain ⟨u, rfl⟩ := hpm
    obtain ⟨_, hu⟩ := Nat.odd_mul.mp hm
    have hpu : ¬ p ∣ u := fun h => hp2 (by rw [sq]; exact mul_dvd_mul_left p h)
    have hqu : ¬ q ∣ u := fun h => hqm (dvd_mul_of_dvd_right h p)
    have cp : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hpu
    have cq : Nat.Coprime q u := hq.coprime_iff_not_dvd.mpr hqu
    refine ⟨2 ^ (2 * v + 1) * u, Nat.mul_pos (by positivity) (oddPos hu), ?_⟩
    have sum : 2 ^ (2 * v + 1) * (p * u) + 2 ^ (2 * v + 1) * u =
        2 ^ (3 * v + 2) * (q * u) := by
      calc
        _ = 2 ^ (2 * v + 1) * ((1 + p) * u) := by ring
        _ = 2 ^ (2 * v + 1) * (2 ^ (v + 1) * q * u) := by rw [rel]
        _ = (2 ^ (2 * v + 1) * 2 ^ (v + 1)) * (q * u) := by ring
        _ = _ := by rw [← pow_add]; ring_nf
    rw [sum, dyadicCard _ hm, dyadicCard _ hu, dyadicCard _ (oq.mul hu),
      cp.card_divisors_mul, cq.card_divisors_mul, primeCard hp, primeCard hq]
    ring
  · have cp : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
    have cq : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hqm
    refine ⟨2 ^ (2 * v + 1) * (p * m),
      Nat.mul_pos (by positivity) (Nat.mul_pos hp.pos (oddPos hm)), ?_⟩
    have sum : 2 ^ (2 * v + 1) * m + 2 ^ (2 * v + 1) * (p * m) =
        2 ^ (3 * v + 2) * (q * m) := by
      calc
        _ = 2 ^ (2 * v + 1) * ((1 + p) * m) := by ring
        _ = 2 ^ (2 * v + 1) * (2 ^ (v + 1) * q * m) := by rw [rel]
        _ = (2 ^ (2 * v + 1) * 2 ^ (v + 1)) * (q * m) := by ring
        _ = _ := by rw [← pow_add]; ring_nf
    rw [sum, dyadicCard _ hm, dyadicCard _ (op.mul hm), dyadicCard _ (oq.mul hm),
      cp.card_divisors_mul, cq.card_divisors_mul, primeCard hp, primeCard hq]
    ring

private lemma oddTripleMulWitness {v m p q r : ℕ} (hm : Odd m)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hqr : q ≠ r) (rel : 1 + 2 ^ (v + 1) * p = q * r)
    (hpm : ¬ p ∣ m) (hqm : ¬ q ∣ m) (hrm : ¬ r ∣ m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ (2 * v + 1) * m).divisors.card + k.divisors.card =
      (2 ^ (2 * v + 1) * m + k).divisors.card := by
  have cp : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
  have cq : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hqm
  have cr : Nat.Coprime r m := hr.coprime_iff_not_dvd.mpr hrm
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  refine ⟨2 ^ (3 * v + 2) * (p * m),
    Nat.mul_pos (by positivity) (Nat.mul_pos hp.pos (oddPos hm)), ?_⟩
  have sum : 2 ^ (2 * v + 1) * m + 2 ^ (3 * v + 2) * (p * m) =
      2 ^ (2 * v + 1) * (q * (r * m)) := by
    have pe : (2 : ℕ) ^ (3 * v + 2) = 2 ^ (2 * v + 1) * 2 ^ (v + 1) := by
      rw [← pow_add]; ring_nf
    calc
      _ = 2 ^ (2 * v + 1) * ((1 + 2 ^ (v + 1) * p) * m) := by rw [pe]; ring
      _ = _ := by rw [rel]; ring
  rw [sum, dyadicCard _ hm, dyadicCard _ (op.mul hm), dyadicCard _ (oq.mul (orr.mul hm)),
    cp.card_divisors_mul, (cqr.mul_right cq).card_divisors_mul, cr.card_divisors_mul,
    primeCard hp, primeCard hq, primeCard hr]
  ring

private lemma oddTripleAddWitness {v m p q r : ℕ} (hm : Odd m)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hqr : q ≠ r) (rel : 2 ^ (v + 1) + p = q * r)
    (hpm : ¬ p ∣ m) (hqm : ¬ q ∣ m) (hrm : ¬ r ∣ m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ (2 * v + 1) * m).divisors.card + k.divisors.card =
      (2 ^ (2 * v + 1) * m + k).divisors.card := by
  have cp : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
  have cq : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hqm
  have cr : Nat.Coprime r m := hr.coprime_iff_not_dvd.mpr hrm
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  refine ⟨2 ^ v * (p * m),
    Nat.mul_pos (by positivity) (Nat.mul_pos hp.pos (oddPos hm)), ?_⟩
  have sum : 2 ^ (2 * v + 1) * m + 2 ^ v * (p * m) =
      2 ^ v * (q * (r * m)) := by
    have pe : (2 : ℕ) ^ (2 * v + 1) = 2 ^ v * 2 ^ (v + 1) := by
      rw [← pow_add]; ring_nf
    calc
      _ = 2 ^ v * ((2 ^ (v + 1) + p) * m) := by rw [pe]; ring
      _ = _ := by rw [rel]; ring
  rw [sum, dyadicCard _ hm, dyadicCard _ (op.mul hm), dyadicCard _ (oq.mul (orr.mul hm)),
    cp.card_divisors_mul, (cqr.mul_right cq).card_divisors_mul, cr.card_divisors_mul,
    primeCard hp, primeCard hq, primeCard hr]
  ring

private lemma even6j2Witness (j : ℕ) {m p q r : ℕ} (hm : Odd m)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q) (orr : Odd r)
    (hqr : q ≠ r) (rel : 2 ^ (4 * j + 2) + p ^ 2 = q * r ^ 2)
    (hpm : ¬ p ∣ m) (hqm : ¬ q ∣ m) (hrm : ¬ r ∣ m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ (6 * j + 2) * m).divisors.card + k.divisors.card =
      (2 ^ (6 * j + 2) * m + k).divisors.card := by
  have cp : Nat.Coprime (p ^ 2) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left 2
  have cq : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hqm
  have cr : Nat.Coprime (r ^ 2) m := (hr.coprime_iff_not_dvd.mpr hrm).pow_left 2
  have cqr : Nat.Coprime q (r ^ 2) := ((Nat.coprime_primes hq hr).mpr hqr).pow_right 2
  refine ⟨2 ^ (2 * j) * (p ^ 2 * m),
    Nat.mul_pos (by positivity) (Nat.mul_pos (pow_pos hp.pos 2) (oddPos hm)), ?_⟩
  have sum : 2 ^ (6 * j + 2) * m + 2 ^ (2 * j) * (p ^ 2 * m) =
      2 ^ (2 * j) * (q * (r ^ 2 * m)) := by
    have pe : (2 : ℕ) ^ (6 * j + 2) = 2 ^ (2 * j) * 2 ^ (4 * j + 2) := by
      rw [← pow_add]; ring_nf
    calc
      _ = 2 ^ (2 * j) * ((2 ^ (4 * j + 2) + p ^ 2) * m) := by rw [pe]; ring
      _ = _ := by rw [rel]; ring
  rw [sum, dyadicCard _ hm, dyadicCard _ (op.pow.mul hm),
    dyadicCard _ (oq.mul (orr.pow.mul hm)),
    cp.card_divisors_mul, (cqr.mul_right cq).card_divisors_mul, cr.card_divisors_mul,
    primePowerCard hp, primeCard hq, primePowerCard hr]
  ring

private lemma even2PellWitness {m p q : ℕ} (hm : Odd m)
    (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (rel : 1 + p ^ 2 = 2 * q ^ 2) (hqm : ¬ q ∣ m)
    (not_mid : p ∣ m → p ^ 2 ∣ m) (hp3 : ¬ p ^ 3 ∣ m) :
    ∃ k : ℕ, 1 ≤ k ∧ (4 * m).divisors.card + k.divisors.card = (4 * m + k).divisors.card := by
  have h2m : (4 : ℕ) * m = 2 ^ 2 * m := by norm_num
  have h2u : ∀ z : ℕ, 4 * z = 2 ^ 2 * z := fun z => by norm_num
  by_cases hp2 : p ^ 2 ∣ m
  · obtain ⟨u, rfl⟩ := hp2
    obtain ⟨_, hu⟩ := Nat.odd_mul.mp hm
    have hpu : ¬ p ∣ u := fun h => hp3 (by rw [pow_succ]; exact mul_dvd_mul_left (p ^ 2) h)
    have hqu : ¬ q ∣ u := fun h => hqm (dvd_mul_of_dvd_right h (p ^ 2))
    have cp : Nat.Coprime (p ^ 2) u := (hp.coprime_iff_not_dvd.mpr hpu).pow_left 2
    have cq : Nat.Coprime (q ^ 2) u := (hq.coprime_iff_not_dvd.mpr hqu).pow_left 2
    refine ⟨4 * u, Nat.mul_pos (by decide) (oddPos hu), ?_⟩
    have sum : 4 * (p ^ 2 * u) + 4 * u = 2 ^ 3 * (q ^ 2 * u) := by
      calc
        _ = 4 * ((1 + p ^ 2) * u) := by ring
        _ = 4 * (2 * q ^ 2 * u) := by rw [rel]
        _ = _ := by ring
    rw [sum, h2u (p ^ 2 * u), h2u u, dyadicCard _ hm, dyadicCard _ hu, dyadicCard _ (oq.pow.mul hu),
      cp.card_divisors_mul, cq.card_divisors_mul, primePowerCard hp, primePowerCard hq]
    ring
  · have hpm : ¬ p ∣ m := fun h => hp2 (not_mid h)
    have cp : Nat.Coprime (p ^ 2) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left 2
    have cq : Nat.Coprime (q ^ 2) m := (hq.coprime_iff_not_dvd.mpr hqm).pow_left 2
    refine ⟨4 * (p ^ 2 * m),
      Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos hp.pos 2) (oddPos hm)), ?_⟩
    have sum : 4 * m + 4 * (p ^ 2 * m) = 2 ^ 3 * (q ^ 2 * m) := by
      calc
        _ = 4 * ((1 + p ^ 2) * m) := by ring
        _ = 4 * (2 * q ^ 2 * m) := by rw [rel]
        _ = _ := by ring
    rw [sum, h2m, h2u (p ^ 2 * m), dyadicCard _ hm, dyadicCard _ (op.pow.mul hm), dyadicCard _ (oq.pow.mul hm),
      cp.card_divisors_mul, cq.card_divisors_mul, primePowerCard hp, primePowerCard hq]
    ring

private lemma even4TripleWitness {m p q r s : ℕ} (hm : Odd m)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (_op : Odd p) (_oq : Odd q) (_orr : Odd r) (_os : Odd s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s) (rel : 16 + p ^ 2 = q * r * s)
    (hpm : ¬ p ∣ m) (hqm : ¬ q ∣ m) (hrm : ¬ r ∣ m) (hsm : ¬ s ∣ m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 4 * m).divisors.card + k.divisors.card =
      (2 ^ 4 * m + k).divisors.card := by
  have cp : Nat.Coprime (p ^ 2) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left 2
  have cq : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hqm
  have cr : Nat.Coprime r m := hr.coprime_iff_not_dvd.mpr hrm
  have cs : Nat.Coprime s m := hs.coprime_iff_not_dvd.mpr hsm
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have cqs : Nat.Coprime q s := (Nat.coprime_primes hq hs).mpr hqs
  have crs : Nat.Coprime r s := (Nat.coprime_primes hr hs).mpr hrs
  refine ⟨p ^ 2 * m, Nat.mul_pos (pow_pos hp.pos 2) (oddPos hm), ?_⟩
  have sum : 2 ^ 4 * m + p ^ 2 * m = q * (r * (s * m)) := by
    calc
      _ = (16 + p ^ 2) * m := by ring
      _ = _ := by rw [rel]; ring
  rw [sum, dyadicCard _ hm, cp.card_divisors_mul,
    (cqr.mul_right (cqs.mul_right cq)).card_divisors_mul,
    (crs.mul_right cr).card_divisors_mul, cs.card_divisors_mul,
    primePowerCard hp, primeCard hq, primeCard hr, primeCard hs]
  ring

private lemma even12QuadWitness {m p q r s t : ℕ} (hm : Odd m)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (_op : Odd p) (_oq : Odd q) (_orr : Odd r) (_os : Odd s) (_ot : Odd t)
    (hqr : q ≠ r) (hqs : q ≠ s) (hqt : q ≠ t) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (rel : 4096 + p ^ 2 = q * r * s * t)
    (hpm : ¬ p ∣ m) (hqm : ¬ q ∣ m) (hrm : ¬ r ∣ m) (hsm : ¬ s ∣ m) (htm : ¬ t ∣ m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 12 * m).divisors.card + k.divisors.card =
      (2 ^ 12 * m + k).divisors.card := by
  have cp : Nat.Coprime (p ^ 2) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left 2
  have cq : Nat.Coprime q m := hq.coprime_iff_not_dvd.mpr hqm
  have cr : Nat.Coprime r m := hr.coprime_iff_not_dvd.mpr hrm
  have cs : Nat.Coprime s m := hs.coprime_iff_not_dvd.mpr hsm
  have ct : Nat.Coprime t m := ht.coprime_iff_not_dvd.mpr htm
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr hqr
  have cqs : Nat.Coprime q s := (Nat.coprime_primes hq hs).mpr hqs
  have cqt : Nat.Coprime q t := (Nat.coprime_primes hq ht).mpr hqt
  have crs : Nat.Coprime r s := (Nat.coprime_primes hr hs).mpr hrs
  have crt : Nat.Coprime r t := (Nat.coprime_primes hr ht).mpr hrt
  have cst : Nat.Coprime s t := (Nat.coprime_primes hs ht).mpr hst
  refine ⟨p ^ 2 * m, Nat.mul_pos (pow_pos hp.pos 2) (oddPos hm), ?_⟩
  have sum : 2 ^ 12 * m + p ^ 2 * m = q * (r * (s * (t * m))) := by
    calc
      _ = (4096 + p ^ 2) * m := by ring
      _ = _ := by rw [rel]; ring
  rw [sum, dyadicCard _ hm, cp.card_divisors_mul,
    (cqr.mul_right (cqs.mul_right (cqt.mul_right cq))).card_divisors_mul,
    (crs.mul_right (crt.mul_right cr)).card_divisors_mul,
    (cst.mul_right cs).card_divisors_mul, ct.card_divisors_mul,
    primePowerCard hp, primeCard hq, primeCard hr, primeCard hs, primeCard ht]
  ring

private lemma seed_e2_3 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 2 * m).divisors.card + k.divisors.card =
      (2 ^ 2 * m + k).divisors.card) :
    ∃ p ∈ ({3} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 2) (c := 32) hm bad ({3}) [(2, 5)] [(2, 2), (3, 2)]
    (by decide +kernel) (by simp [cert2]) (by decide +kernel)
    (by simp [cert2, cert3]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e2_5_13 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 2 * m).divisors.card + k.divisors.card =
      (2 ^ 2 * m + k).divisors.card) :
    ∃ p ∈ ({5, 13} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 2) (c := 256) hm bad ({5, 13}) [(2, 8)] [(2, 2), (5, 1), (13, 1)]
    (by decide +kernel) (by simp [cert2]) (by decide +kernel)
    (by simp [cert2, cert5, cert13]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e2_0 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 2 * m).divisors.card + k.divisors.card =
      (2 ^ 2 * m + k).divisors.card) :
    ∃ p ∈ ({1229, 1433, 5021, 23509} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 2) (c := 35371077184) hm bad ({1229, 1433, 5021, 23509}) [(2, 6), (23509, 2)] [(2, 2), (1229, 1), (1433, 1), (5021, 1)]
    (by decide +kernel) (by simp [cert2, cert23509]) (by decide +kernel)
    (by simp [cert2, cert1229, cert1433, cert5021]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e2_1 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 2 * m).divisors.card + k.divisors.card =
      (2 ^ 2 * m + k).divisors.card) :
    ∃ p ∈ ({877, 1609, 6029, 23059} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 2) (c := 34029918784) hm bad ({877, 1609, 6029, 23059}) [(2, 6), (23059, 2)] [(2, 2), (877, 1), (1609, 1), (6029, 1)]
    (by decide +kernel) (by simp [cert2, cert23059]) (by decide +kernel)
    (by simp [cert2, cert877, cert1609, cert6029]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e2_2 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 2 * m).divisors.card + k.divisors.card =
      (2 ^ 2 * m + k).divisors.card) :
    ∃ p ∈ ({929, 1297, 8929, 25931} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 2) (c := 43034672704) hm bad ({929, 1297, 8929, 25931}) [(2, 6), (25931, 2)] [(2, 2), (929, 1), (1297, 1), (8929, 1)]
    (by decide +kernel) (by simp [cert2, cert25931]) (by decide +kernel)
    (by simp [cert2, cert929, cert1297, cert8929]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e4_0 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 4 * m).divisors.card + k.divisors.card =
      (2 ^ 4 * m + k).divisors.card) :
    ∃ p ∈ ({613, 641, 709, 16691} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 4) (c := 278589481) hm bad ({613, 641, 709, 16691}) [(16691, 2)] [(613, 1), (641, 1), (709, 1)]
    (by decide +kernel) (by simp [cert16691]) (by decide +kernel)
    (by simp [cert613, cert641, cert709]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e4_1 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 4 * m).divisors.card + k.divisors.card =
      (2 ^ 4 * m + k).divisors.card) :
    ∃ p ∈ ({313, 881, 2089, 24001} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 4) (c := 576048001) hm bad ({313, 881, 2089, 24001}) [(24001, 2)] [(313, 1), (881, 1), (2089, 1)]
    (by decide +kernel) (by simp [cert24001]) (by decide +kernel)
    (by simp [cert313, cert881, cert2089]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e4_2 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 4 * m).divisors.card + k.divisors.card =
      (2 ^ 4 * m + k).divisors.card) :
    ∃ p ∈ ({277, 1493, 1777, 27109} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 4) (c := 734897881) hm bad ({277, 1493, 1777, 27109}) [(27109, 2)] [(277, 1), (1493, 1), (1777, 1)]
    (by decide +kernel) (by simp [cert27109]) (by decide +kernel)
    (by simp [cert277, cert1493, cert1777]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e6_0 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 6 * m).divisors.card + k.divisors.card =
      (2 ^ 6 * m + k).divisors.card) :
    ∃ p ∈ ({349, 673, 733, 809, 1171, 3001} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 6) (c := 621074814889) hm bad ({349, 673, 733, 809, 1171, 3001}) [(673, 2), (1171, 2)] [(349, 1), (733, 1), (809, 1), (3001, 1)]
    (by decide +kernel) (by simp [cert673, cert1171]) (by decide +kernel)
    (by simp [cert349, cert733, cert809, cert3001]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e6_1 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 6 * m).divisors.card + k.divisors.card =
      (2 ^ 6 * m + k).divisors.card) :
    ∃ p ∈ ({293, 569, 761, 1087, 1657, 2477} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 6) (c := 684271420849) hm bad ({293, 569, 761, 1087, 1657, 2477}) [(761, 2), (1087, 2)] [(293, 1), (569, 1), (1657, 1), (2477, 1)]
    (by decide +kernel) (by simp [cert761, cert1087]) (by decide +kernel)
    (by simp [cert293, cert569, cert1657, cert2477]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e6_2 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 6 * m).divisors.card + k.divisors.card =
      (2 ^ 6 * m + k).divisors.card) :
    ∃ p ∈ ({241, 257, 883, 919, 1709, 6221} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 6) (c := 658494921529) hm bad ({241, 257, 883, 919, 1709, 6221}) [(883, 2), (919, 2)] [(241, 1), (257, 1), (1709, 1), (6221, 1)]
    (by decide +kernel) (by simp [cert883, cert919]) (by decide +kernel)
    (by simp [cert241, cert257, cert1709, cert6221]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e8_0 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 8 * m).divisors.card + k.divisors.card =
      (2 ^ 8 * m + k).divisors.card) :
    ∃ p ∈ ({53, 23663, 199337} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 8) (c := 2239750276) hm bad ({53, 23663, 199337}) [(2, 2), (23663, 2)] [(2, 2), (53, 2), (199337, 1)]
    (by decide +kernel) (by simp [cert2, cert23663]) (by decide +kernel)
    (by simp [cert2, cert53, cert199337]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e8_1 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 8 * m).divisors.card + k.divisors.card =
      (2 ^ 8 * m + k).divisors.card) :
    ∃ p ∈ ({41, 24877, 368153} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 8) (c := 2475460516) hm bad ({41, 24877, 368153}) [(2, 2), (24877, 2)] [(2, 2), (41, 2), (368153, 1)]
    (by decide +kernel) (by simp [cert2, cert24877]) (by decide +kernel)
    (by simp [cert2, cert41, cert368153]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e8_2 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 8 * m).divisors.card + k.divisors.card =
      (2 ^ 8 * m + k).divisors.card) :
    ∃ p ∈ ({37, 8647, 54617} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 8) (c := 299082436) hm bad ({37, 8647, 54617}) [(2, 2), (8647, 2)] [(2, 2), (37, 2), (54617, 1)]
    (by decide +kernel) (by simp [cert2, cert8647]) (by decide +kernel)
    (by simp [cert2, cert37, cert54617]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e10_0 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 10 * m).divisors.card + k.divisors.card =
      (2 ^ 10 * m + k).divisors.card) :
    ∃ p ∈ ({13, 43, 1129, 5897, 10141} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 10) (c := 190150939969) hm bad ({13, 43, 1129, 5897, 10141}) [(43, 2), (10141, 2)] [(13, 4), (1129, 1), (5897, 1)]
    (by decide +kernel) (by simp [cert43, cert10141]) (by decide +kernel)
    (by simp [cert13, cert1129, cert5897]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e10_1 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 10 * m).divisors.card + k.divisors.card =
      (2 ^ 10 * m + k).divisors.card) :
    ∃ p ∈ ({29, 103, 57709, 100517, 621871} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 10) (c := 4102750042660369) hm bad ({29, 103, 57709, 100517, 621871}) [(103, 2), (621871, 2)] [(29, 4), (57709, 1), (100517, 1)]
    (by decide +kernel) (by simp [cert103, cert621871]) (by decide +kernel)
    (by simp [cert29, cert57709, cert100517]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e12_0 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 12 * m).divisors.card + k.divisors.card =
      (2 ^ 12 * m + k).divisors.card) :
    ∃ p ∈ ({53, 101, 149, 661, 22961} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 12) (c := 527207521) hm bad ({53, 101, 149, 661, 22961}) [(22961, 2)] [(53, 1), (101, 1), (149, 1), (661, 1)]
    (by decide +kernel) (by simp [cert22961]) (by decide +kernel)
    (by simp [cert53, cert101, cert149, cert661]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e12_1 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 12 * m).divisors.card + k.divisors.card =
      (2 ^ 12 * m + k).divisors.card) :
    ∃ p ∈ ({41, 109, 293, 521, 26119} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 12) (c := 682202161) hm bad ({41, 109, 293, 521, 26119}) [(26119, 2)] [(41, 1), (109, 1), (293, 1), (521, 1)]
    (by decide +kernel) (by simp [cert26119]) (by decide +kernel)
    (by simp [cert41, cert109, cert293, cert521]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e12_2 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 12 * m).divisors.card + k.divisors.card =
      (2 ^ 12 * m + k).divisors.card) :
    ∃ p ∈ ({37, 97, 137, 709, 18671} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 12) (c := 348606241) hm bad ({37, 97, 137, 709, 18671}) [(18671, 2)] [(37, 1), (97, 1), (137, 1), (709, 1)]
    (by decide +kernel) (by simp [cert18671]) (by decide +kernel)
    (by simp [cert37, cert97, cert137, cert709]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e14_0 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 14 * m).divisors.card + k.divisors.card =
      (2 ^ 14 * m + k).divisors.card) :
    ∃ p ∈ ({569, 701, 1013, 20101} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 14) (c := 1616200804) hm bad ({569, 701, 1013, 20101}) [(2, 2), (20101, 2)] [(2, 2), (569, 1), (701, 1), (1013, 1)]
    (by decide +kernel) (by simp [cert2, cert20101]) (by decide +kernel)
    (by simp [cert2, cert569, cert701, cert1013]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e14_1 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 14 * m).divisors.card + k.divisors.card =
      (2 ^ 14 * m + k).divisors.card) :
    ∃ p ∈ ({397, 613, 1097, 16339} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 14) (c := 1067851684) hm bad ({397, 613, 1097, 16339}) [(2, 2), (16339, 2)] [(2, 2), (397, 1), (613, 1), (1097, 1)]
    (by decide +kernel) (by simp [cert2, cert16339]) (by decide +kernel)
    (by simp [cert2, cert397, cert613, cert1097]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e14_2 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 14 * m).divisors.card + k.divisors.card =
      (2 ^ 14 * m + k).divisors.card) :
    ∃ p ∈ ({181, 4673, 12373} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 14) (c := 2449458064) hm bad ({181, 4673, 12373}) [(2, 4), (12373, 2)] [(2, 4), (181, 2), (4673, 1)]
    (by decide +kernel) (by simp [cert2, cert12373]) (by decide +kernel)
    (by simp [cert2, cert181, cert4673]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e16_0 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 16 * m).divisors.card + k.divisors.card =
      (2 ^ 16 * m + k).divisors.card) :
    ∃ p ∈ ({53, 101, 149, 461, 653, 661, 761} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 16) (c := 3447516849001) hm bad ({53, 101, 149, 461, 653, 661, 761}) [(53, 4), (661, 2)] [(101, 1), (149, 1), (461, 1), (653, 1), (761, 1)]
    (by decide +kernel) (by simp [cert53, cert661]) (by decide +kernel)
    (by simp [cert101, cert149, cert461, cert653, cert761]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e16_1 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 16 * m).divisors.card + k.divisors.card =
      (2 ^ 16 * m + k).divisors.card) :
    ∃ p ∈ ({29, 43, 229, 269, 389, 601, 1777} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 16) (c := 1234874340001) hm bad ({29, 43, 229, 269, 389, 601, 1777}) [(43, 4), (601, 2)] [(29, 1), (229, 1), (269, 1), (389, 1), (1777, 1)]
    (by decide +kernel) (by simp [cert43, cert601]) (by decide +kernel)
    (by simp [cert29, cert229, cert269, cert389, cert1777]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e18_0 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 18 * m).divisors.card + k.divisors.card =
      (2 ^ 18 * m + k).divisors.card) :
    ∃ p ∈ ({17, 37, 617, 16488541, 24991321} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 18) (c := 372192746518584289) hm bad ({17, 37, 617, 16488541, 24991321}) [(37, 2), (16488541, 2)] [(17, 6), (617, 1), (24991321, 1)]
    (by decide +kernel) (by simp [cert37, cert16488541]) (by decide +kernel)
    (by simp [cert17, cert617, cert24991321]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e18_1 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 18 * m).divisors.card + k.divisors.card =
      (2 ^ 18 * m + k).divisors.card) :
    ∃ p ∈ ({13, 43, 3137, 1665841, 3693479} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 18) (c := 25223664391242409) hm bad ({13, 43, 3137, 1665841, 3693479}) [(43, 2), (3693479, 2)] [(13, 6), (3137, 1), (1665841, 1)]
    (by decide +kernel) (by simp [cert43, cert3693479]) (by decide +kernel)
    (by simp [cert13, cert3137, cert1665841]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e20_0 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 20 * m).divisors.card + k.divisors.card =
      (2 ^ 20 * m + k).divisors.card) :
    ∃ p ∈ ({53, 137, 607} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 20) (c := 23580736) hm bad ({53, 137, 607}) [(2, 6), (607, 2)] [(2, 6), (53, 2), (137, 1)]
    (by decide +kernel) (by simp [cert2, cert607]) (by decide +kernel)
    (by simp [cert2, cert53, cert137]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e20_1 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 20 * m).divisors.card + k.divisors.card =
      (2 ^ 20 * m + k).divisors.card) :
    ∃ p ∈ ({29, 21227, 535793} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 20) (c := 28837473856) hm bad ({29, 21227, 535793}) [(2, 6), (21227, 2)] [(2, 6), (29, 2), (535793, 1)]
    (by decide +kernel) (by simp [cert2, cert21227]) (by decide +kernel)
    (by simp [cert2, cert29, cert535793]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma seed_e20_2 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 ^ 20 * m).divisors.card + k.divisors.card =
      (2 ^ 20 * m + k).divisors.card) :
    ∃ p ∈ ({17, 10453, 378137} : Finset ℕ), p ∣ m := by
  exact certSeed (e := 20) (c := 6992973376) hm bad ({17, 10453, 378137}) [(2, 6), (10453, 2)] [(2, 6), (17, 2), (378137, 1)]
    (by decide +kernel) (by simp [cert2, cert10453]) (by decide +kernel)
    (by simp [cert2, cert17, cert378137]) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085044_R2.H2 := by
  intro hOdd hTwo hLow hHigh e m hm hrows
  by_contra bad
  rcases e with ⟨ev, hev⟩
  interval_cases ev <;> dsimp only at hrows bad <;>
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hrows
  · obtain ⟨p, hp, _⟩ := hrows ∅ rfl
    simp at hp
  · apply bad
    refine hOdd ⟨0, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (rfl))
    · intro p q hp hq op oq rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddPairWitness (v := 0) hm hp hq op oq rel hmiss.1 hmiss.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleMulWitness (v := 0) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleAddWitness (v := 0) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
  · apply bad
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
    refine hTwo m hm ?_ ?_ ?_ ?_ ?_
    · obtain ⟨p, hp, hpm⟩ := seed_e2_3 m hm bad
      simp only [Finset.mem_singleton] at hp
      rwa [← hp]
    · obtain ⟨p, hp, hpm⟩ := seed_e2_5_13 m hm bad
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Or.inl hpm
      · exact Or.inr hpm
    · intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (Or.inl rfl))
      · exact hrows _ (Or.inr (Or.inr (rfl)))
      · exact seed_e2_0 m hm bad
      · exact seed_e2_1 m hm bad
      · exact seed_e2_2 m hm bad
    · intro p q hp hq op oq rel
      by_contra! hmiss
      exact bad (by
        have w := even2PellWitness hm hp hq op oq rel hmiss.1 hmiss.2.1 hmiss.2.2
        rwa [show (4 : ℕ) * m = 2 ^ 2 * m by norm_num] at w)
    · intro p q r hp hq hr op oq orr hqr rel
      by_contra! hmiss
      exact bad (by
        have w := even6j2Witness 0 hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2
        rwa [show (2 : ℕ) ^ (6 * 0 + 2) = 2 ^ 2 by norm_num] at w)
  · apply bad
    refine hOdd ⟨1, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (rfl))
    · intro p q hp hq op oq rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddPairWitness (v := 1) hm hp hq op oq rel hmiss.1 hmiss.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleMulWitness (v := 1) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleAddWitness (v := 1) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
  · apply bad
    refine hLow ⟨0, by decide⟩ m hm ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (rfl))
      · exact seed_e4_0 m hm bad
      · exact seed_e4_1 m hm bad
      · exact seed_e4_2 m hm bad
    · intro _ p q r s hp hq hr hs op oq orr os hqr hqs hrs rel
      by_contra! hmiss
      exact bad (even4TripleWitness hm hp hq hr hs op oq orr os hqr hqs hrs rel
        hmiss.1 hmiss.2.1 hmiss.2.2.1 hmiss.2.2.2)
    · intro h2; simp at h2
  · apply bad
    refine hOdd ⟨2, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (rfl))
    · intro p q hp hq op oq rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddPairWitness (v := 2) hm hp hq op oq rel hmiss.1 hmiss.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleMulWitness (v := 2) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleAddWitness (v := 2) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
  · apply bad
    refine hLow ⟨1, by decide⟩ m hm ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (Or.inl rfl))
      · exact hrows _ (Or.inr (Or.inr (rfl)))
      · exact seed_e6_0 m hm bad
      · exact seed_e6_1 m hm bad
      · exact seed_e6_2 m hm bad
    · intro h0; simp at h0
    · intro h2; simp at h2
  · apply bad
    refine hOdd ⟨3, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (Or.inl rfl))
      · exact hrows _ (Or.inr (Or.inr (rfl)))
    · intro p q hp hq op oq rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddPairWitness (v := 3) hm hp hq op oq rel hmiss.1 hmiss.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleMulWitness (v := 3) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleAddWitness (v := 3) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
  · apply bad
    refine hLow ⟨2, by decide⟩ m hm ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (rfl))
      · exact seed_e8_0 m hm bad
      · exact seed_e8_1 m hm bad
      · exact seed_e8_2 m hm bad
    · intro h0; simp at h0
    · intro _ p q r hp hq hr op oq orr hqr rel
      by_contra! hmiss
      exact bad (by
        have w := even6j2Witness 1 hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2
        rwa [show (2 : ℕ) ^ (6 * 1 + 2) = 2 ^ 8 by norm_num] at w)
  · apply bad
    refine hOdd ⟨4, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (Or.inl rfl))
      · exact hrows _ (Or.inr (Or.inr (rfl)))
    · intro p q hp hq op oq rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddPairWitness (v := 4) hm hp hq op oq rel hmiss.1 hmiss.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleMulWitness (v := 4) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleAddWitness (v := 4) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
  · apply bad
    refine hLow ⟨3, by decide⟩ m hm ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (Or.inl rfl))
      · exact hrows _ (Or.inr (Or.inr (rfl)))
      · exact seed_e10_0 m hm bad
      · exact seed_e10_1 m hm bad
    · intro h0; simp at h0
    · intro h2; simp at h2
  · apply bad
    refine hOdd ⟨5, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (Or.inl rfl))
      · exact hrows _ (Or.inr (Or.inr (rfl)))
    · intro p q hp hq op oq rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddPairWitness (v := 5) hm hp hq op oq rel hmiss.1 hmiss.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleMulWitness (v := 5) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleAddWitness (v := 5) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
  · apply bad
    refine hHigh ⟨0, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (rfl))
      · exact seed_e12_0 m hm bad
      · exact seed_e12_1 m hm bad
      · exact seed_e12_2 m hm bad
    · intro _ p q r s t hp hq hr hs ht op oq orr os ot hqr hqs hqt hrs hrt hst rel
      by_contra! hmiss
      exact bad (even12QuadWitness hm hp hq hr hs ht op oq orr os ot hqr hqs hqt hrs hrt hst rel
        hmiss.1 hmiss.2.1 hmiss.2.2.1 hmiss.2.2.2.1 hmiss.2.2.2.2)
    · intro h1; simp at h1
    · intro h4; simp at h4
  · apply bad
    refine hOdd ⟨6, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (rfl))
    · intro p q hp hq op oq rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddPairWitness (v := 6) hm hp hq op oq rel hmiss.1 hmiss.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleMulWitness (v := 6) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleAddWitness (v := 6) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
  · apply bad
    refine hHigh ⟨1, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl
      · exact hrows _ (rfl)
      · exact seed_e14_0 m hm bad
      · exact seed_e14_1 m hm bad
      · exact seed_e14_2 m hm bad
    · intro h0; simp at h0
    · intro _ p q r hp hq hr op oq orr hqr rel
      by_contra! hmiss
      exact bad (by
        have w := even6j2Witness 2 hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2
        rwa [show (2 : ℕ) ^ (6 * 2 + 2) = 2 ^ 14 by norm_num] at w)
    · intro h4; simp at h4
  · apply bad
    refine hOdd ⟨7, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (rfl))
    · intro p q hp hq op oq rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddPairWitness (v := 7) hm hp hq op oq rel hmiss.1 hmiss.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleMulWitness (v := 7) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleAddWitness (v := 7) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
  · apply bad
    refine hHigh ⟨2, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (Or.inl rfl))
      · exact hrows _ (Or.inr (Or.inr (rfl)))
      · exact seed_e16_0 m hm bad
      · exact seed_e16_1 m hm bad
    · intro h0; simp at h0
    · intro h1; simp at h1
    · intro h4; simp at h4
  · apply bad
    refine hOdd ⟨8, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (rfl))
    · intro p q hp hq op oq rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddPairWitness (v := 8) hm hp hq op oq rel hmiss.1 hmiss.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleMulWitness (v := 8) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleAddWitness (v := 8) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
  · apply bad
    refine hHigh ⟨3, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl
      · exact hrows _ (Or.inl rfl)
      · exact hrows _ (Or.inr (rfl))
      · exact seed_e18_0 m hm bad
      · exact seed_e18_1 m hm bad
    · intro h0; simp at h0
    · intro h1; simp at h1
    · intro h4; simp at h4
  · apply bad
    refine hOdd ⟨9, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl
      · exact hrows _ (rfl)
    · intro p q hp hq op oq rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddPairWitness (v := 9) hm hp hq op oq rel hmiss.1 hmiss.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleMulWitness (v := 9) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleAddWitness (v := 9) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
  · apply bad
    refine hHigh ⟨4, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl | rfl | rfl
      · exact hrows _ (rfl)
      · exact seed_e20_0 m hm bad
      · exact seed_e20_1 m hm bad
      · exact seed_e20_2 m hm bad
    · intro h0; simp at h0
    · intro h1; simp at h1
    · intro _ p q r hp hq hr op oq orr hqr rel
      by_contra! hmiss
      exact bad (by
        have w := even6j2Witness 3 hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2
        rwa [show (2 : ℕ) ^ (6 * 3 + 2) = 2 ^ 20 by norm_num] at w)
  · apply bad
    refine hOdd ⟨10, by decide⟩ m hm ?_ ?_ ?_ ?_
    · intro S hS
      dsimp only at hS
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl
      · exact hrows _ (rfl)
    · intro p q hp hq op oq rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddPairWitness (v := 10) hm hp hq op oq rel hmiss.1 hmiss.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleMulWitness (v := 10) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)
    · intro p q r hp hq hr op oq orr hqr rel
      dsimp only at rel
      by_contra! hmiss
      exact bad (oddTripleAddWitness (v := 10) hm hp hq hr op oq orr hqr rel hmiss.1 hmiss.2.1 hmiss.2.2)

end OMA.R_oeis_a085044_R2_H2_R1
