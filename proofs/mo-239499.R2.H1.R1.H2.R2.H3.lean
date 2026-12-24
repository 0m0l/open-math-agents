import OMAReductions.R_mo_239499_R2_H1_R1_H2_R2
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Range3.Ordinary

private abbrev PrimeFactor := {p : ℕ // p.Prime}

private def factorValues (factors : List PrimeFactor) : List ℕ :=
  factors.map Subtype.val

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

private theorem binaryPower_eq {m : ℕ} (z : ZMod m) (e : ℕ) : npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem primeOfLucas (m base : ℕ) (factors : List PrimeFactor)
    (complete : (factorValues factors).prod = m - 1)
    (fermat : npowBinRec (m - 1) (base : ZMod m) = 1)
    (order : ∀ p ∈ factorValues factors,
      npowBinRec ((m - 1) / p) (base : ZMod m) ≠ 1) : m.Prime := by
  refine lucas_primality m (base : ZMod m) (by simpa only [binaryPower_eq] using fermat) ?_
  intro p hp hd
  rw [← complete] at hd
  simpa only [binaryPower_eq] using order p (prime_mem_factors hp factors hd)

private def candidatesPassSquareTest (k p q : ℕ) : Prop :=
  73 < p → p ≤ q → k ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2) → (p * q) % 8 = 5 →
    (p * q - 4).sqrt ^ 2 ≠ p * q - 4

private instance (k p q : ℕ) : Decidable (candidatesPassSquareTest k p q) := by
  unfold candidatesPassSquareTest
  infer_instance

private theorem excludeFromFactorList {k p q n : ℕ} (factors : List PrimeFactor)
    (complete : (factorValues factors).prod = 2 ^ k + 1)
    (checked : ∀ p ∈ factorValues factors, ∀ q ∈ factorValues factors,
      candidatesPassSquareTest k p q)
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : k ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2))
    (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 := by
  intro h
  rw [← complete] at hpk hqk
  have noSq := checked p (prime_mem_factors hp factors hpk)
    q (prime_mem_factors hq factors hqk) hpbig hpq hg hmod
  have square : p * q - 4 = n ^ 2 := by omega
  rw [square, Nat.sqrt_eq'] at noSq
  exact noSq rfl

private theorem prime2 : Nat.Prime 2 := by decide +kernel

private theorem prime3 : Nat.Prime 3 := by decide +kernel

private theorem prime5 : Nat.Prime 5 := by decide +kernel

private theorem prime7 : Nat.Prime 7 := by decide +kernel

private theorem prime11 : Nat.Prime 11 := by decide +kernel

private theorem prime13 : Nat.Prime 13 := by decide +kernel

private theorem prime17 : Nat.Prime 17 := by decide +kernel

private theorem prime19 : Nat.Prime 19 := by decide +kernel

private theorem prime23 : Nat.Prime 23 := by decide +kernel

private theorem prime29 : Nat.Prime 29 := by decide +kernel

private theorem prime31 : Nat.Prime 31 := by decide +kernel

private theorem prime37 : Nat.Prime 37 := by decide +kernel

private theorem prime41 : Nat.Prime 41 := by decide +kernel

private theorem prime43 : Nat.Prime 43 := by decide +kernel

private theorem prime47 : Nat.Prime 47 := by decide +kernel

private theorem prime53 : Nat.Prime 53 := by decide +kernel

private theorem prime59 : Nat.Prime 59 := by decide +kernel

private theorem prime61 : Nat.Prime 61 := by decide +kernel

private theorem prime67 : Nat.Prime 67 := by decide +kernel

private theorem prime71 : Nat.Prime 71 := by decide +kernel

private theorem prime73 : Nat.Prime 73 := by decide +kernel

private theorem prime79 : Nat.Prime 79 := by decide +kernel

private theorem prime83 : Nat.Prime 83 := by decide +kernel

private theorem prime89 : Nat.Prime 89 := by decide +kernel

private theorem prime97 : Nat.Prime 97 := by decide +kernel

private theorem prime101 : Nat.Prime 101 := by decide +kernel

private theorem prime103 : Nat.Prime 103 := by decide +kernel

private theorem prime107 : Nat.Prime 107 := by decide +kernel

private theorem prime109 : Nat.Prime 109 := by decide +kernel

private theorem prime113 : Nat.Prime 113 := by decide +kernel

private theorem prime131 : Nat.Prime 131 := by decide +kernel

private theorem prime137 : Nat.Prime 137 := by decide +kernel

private theorem prime139 : Nat.Prime 139 := by decide +kernel

private theorem prime151 : Nat.Prime 151 := by decide +kernel

private theorem prime157 : Nat.Prime 157 := by decide +kernel

private theorem prime163 : Nat.Prime 163 := by decide +kernel

private theorem prime167 : Nat.Prime 167 := by decide +kernel

private theorem prime173 : Nat.Prime 173 := by decide +kernel

private theorem prime179 : Nat.Prime 179 := by decide +kernel

private theorem prime181 : Nat.Prime 181 := by decide +kernel

private theorem prime191 : Nat.Prime 191 := by decide +kernel

private theorem prime193 : Nat.Prime 193 := by decide +kernel

private theorem prime197 : Nat.Prime 197 := by decide +kernel

private theorem prime199 : Nat.Prime 199 := by decide +kernel

private theorem prime223 : Nat.Prime 223 := by decide +kernel

private theorem prime227 : Nat.Prime 227 := by decide +kernel

private theorem prime229 : Nat.Prime 229 := by decide +kernel

private theorem prime233 : Nat.Prime 233 := by decide +kernel

private theorem prime241 : Nat.Prime 241 := by decide +kernel

private theorem prime251 : Nat.Prime 251 := by decide +kernel

private theorem prime263 : Nat.Prime 263 := by decide +kernel

private theorem prime283 : Nat.Prime 283 := by decide +kernel

private theorem prime307 : Nat.Prime 307 := by decide +kernel

private theorem prime311 : Nat.Prime 311 := by decide +kernel

private theorem prime313 : Nat.Prime 313 := by decide +kernel

private theorem prime331 : Nat.Prime 331 := by decide +kernel

private theorem prime349 : Nat.Prime 349 := by decide +kernel

private theorem prime367 : Nat.Prime 367 := by decide +kernel

private theorem prime373 : Nat.Prime 373 := by decide +kernel

private theorem prime379 : Nat.Prime 379 := by decide +kernel

private theorem prime383 : Nat.Prime 383 := by decide +kernel

private theorem prime409 : Nat.Prime 409 := by decide +kernel

private theorem prime419 : Nat.Prime 419 := by decide +kernel

private theorem prime433 : Nat.Prime 433 := by decide +kernel

private theorem prime439 : Nat.Prime 439 := by decide +kernel

private theorem prime443 : Nat.Prime 443 := by decide +kernel

private theorem prime463 : Nat.Prime 463 := by decide +kernel

private theorem prime499 : Nat.Prime 499 := by decide +kernel

private theorem prime571 : Nat.Prime 571 := by decide +kernel

private theorem prime577 : Nat.Prime 577 := by decide +kernel

private theorem prime593 : Nat.Prime 593 := by decide +kernel

private theorem prime601 : Nat.Prime 601 := by decide +kernel

private theorem prime617 : Nat.Prime 617 := by decide +kernel

private theorem prime641 : Nat.Prime 641 := by decide +kernel

private theorem prime653 : Nat.Prime 653 := by decide +kernel

private theorem prime659 : Nat.Prime 659 := by decide +kernel

private theorem prime677 : Nat.Prime 677 := by decide +kernel

private theorem prime691 : Nat.Prime 691 := by decide +kernel

private theorem prime719 : Nat.Prime 719 := by decide +kernel

private theorem prime733 : Nat.Prime 733 := by decide +kernel

private theorem prime751 : Nat.Prime 751 := by decide +kernel

private theorem prime761 : Nat.Prime 761 := by decide +kernel

private theorem prime797 : Nat.Prime 797 := by decide +kernel

private theorem prime809 : Nat.Prime 809 := by decide +kernel

private theorem prime821 : Nat.Prime 821 := by decide +kernel

private theorem prime823 : Nat.Prime 823 := by decide +kernel

private theorem prime829 : Nat.Prime 829 := by decide +kernel

private theorem prime863 : Nat.Prime 863 := by decide +kernel

private theorem prime881 : Nat.Prime 881 := by decide +kernel

private theorem prime887 : Nat.Prime 887 := by decide +kernel

private theorem prime911 : Nat.Prime 911 := by decide +kernel

private theorem prime929 : Nat.Prime 929 := by decide +kernel

private theorem prime937 : Nat.Prime 937 := by decide +kernel

private theorem prime977 : Nat.Prime 977 := by decide +kernel

private theorem prime1009 : Nat.Prime 1009 :=
  primeOfLucas 1009 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1039 : Nat.Prime 1039 :=
  primeOfLucas 1039 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨173, prime173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1087 : Nat.Prime 1087 :=
  primeOfLucas 1087 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1093 : Nat.Prime 1093 :=
  primeOfLucas 1093 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1097 : Nat.Prime 1097 :=
  primeOfLucas 1097 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1103 : Nat.Prime 1103 :=
  primeOfLucas 1103 5
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1129 : Nat.Prime 1129 :=
  primeOfLucas 1129 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1187 : Nat.Prime 1187 :=
  primeOfLucas 1187 2
    [⟨2, prime2⟩, ⟨593, prime593⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1231 : Nat.Prime 1231 :=
  primeOfLucas 1231 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1249 : Nat.Prime 1249 :=
  primeOfLucas 1249 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1283 : Nat.Prime 1283 :=
  primeOfLucas 1283 2
    [⟨2, prime2⟩, ⟨641, prime641⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1319 : Nat.Prime 1319 :=
  primeOfLucas 1319 13
    [⟨2, prime2⟩, ⟨659, prime659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1361 : Nat.Prime 1361 :=
  primeOfLucas 1361 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1399 : Nat.Prime 1399 :=
  primeOfLucas 1399 13
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨233, prime233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1423 : Nat.Prime 1423 :=
  primeOfLucas 1423 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1447 : Nat.Prime 1447 :=
  primeOfLucas 1447 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1567 : Nat.Prime 1567 :=
  primeOfLucas 1567 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1613 : Nat.Prime 1613 :=
  primeOfLucas 1613 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1621 : Nat.Prime 1621 :=
  primeOfLucas 1621 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1693 : Nat.Prime 1693 :=
  primeOfLucas 1693 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1699 : Nat.Prime 1699 :=
  primeOfLucas 1699 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨283, prime283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1733 : Nat.Prime 1733 :=
  primeOfLucas 1733 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨433, prime433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1777 : Nat.Prime 1777 :=
  primeOfLucas 1777 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1801 : Nat.Prime 1801 :=
  primeOfLucas 1801 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1933 : Nat.Prime 1933 :=
  primeOfLucas 1933 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1997 : Nat.Prime 1997 :=
  primeOfLucas 1997 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨499, prime499⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2029 : Nat.Prime 2029 :=
  primeOfLucas 2029 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2309 : Nat.Prime 2309 :=
  primeOfLucas 2309 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨577, prime577⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2333 : Nat.Prime 2333 :=
  primeOfLucas 2333 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2609 : Nat.Prime 2609 :=
  primeOfLucas 2609 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2621 : Nat.Prime 2621 :=
  primeOfLucas 2621 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2699 : Nat.Prime 2699 :=
  primeOfLucas 2699 2
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2801 : Nat.Prime 2801 :=
  primeOfLucas 2801 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2861 : Nat.Prime 2861 :=
  primeOfLucas 2861 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3121 : Nat.Prime 3121 :=
  primeOfLucas 3121 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3191 : Nat.Prime 3191 :=
  primeOfLucas 3191 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3467 : Nat.Prime 3467 :=
  primeOfLucas 3467 2
    [⟨2, prime2⟩, ⟨1733, prime1733⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3491 : Nat.Prime 3491 :=
  primeOfLucas 3491 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨349, prime349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3583 : Nat.Prime 3583 :=
  primeOfLucas 3583 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨199, prime199⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3691 : Nat.Prime 3691 :=
  primeOfLucas 3691 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3769 : Nat.Prime 3769 :=
  primeOfLucas 3769 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨157, prime157⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4001 : Nat.Prime 4001 :=
  primeOfLucas 4001 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4153 : Nat.Prime 4153 :=
  primeOfLucas 4153 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨173, prime173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4373 : Nat.Prime 4373 :=
  primeOfLucas 4373 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1093, prime1093⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4507 : Nat.Prime 4507 :=
  primeOfLucas 4507 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨751, prime751⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4517 : Nat.Prime 4517 :=
  primeOfLucas 4517 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1129, prime1129⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4549 : Nat.Prime 4549 :=
  primeOfLucas 4549 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨379, prime379⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5179 : Nat.Prime 5179 :=
  primeOfLucas 5179 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨863, prime863⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5437 : Nat.Prime 5437 :=
  primeOfLucas 5437 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5441 : Nat.Prime 5441 :=
  primeOfLucas 5441 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5557 : Nat.Prime 5557 :=
  primeOfLucas 5557 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨463, prime463⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5563 : Nat.Prime 5563 :=
  primeOfLucas 5563 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5653 : Nat.Prime 5653 :=
  primeOfLucas 5653 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨157, prime157⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6113 : Nat.Prime 6113 :=
  primeOfLucas 6113 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨191, prime191⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6917 : Nat.Prime 6917 :=
  primeOfLucas 6917 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7019 : Nat.Prime 7019 :=
  primeOfLucas 7019 2
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7349 : Nat.Prime 7349 :=
  primeOfLucas 7349 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨167, prime167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7489 : Nat.Prime 7489 :=
  primeOfLucas 7489 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7817 : Nat.Prime 7817 :=
  primeOfLucas 7817 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨977, prime977⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7877 : Nat.Prime 7877 :=
  primeOfLucas 7877 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨179, prime179⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8293 : Nat.Prime 8293 :=
  primeOfLucas 8293 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨691, prime691⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8629 : Nat.Prime 8629 :=
  primeOfLucas 8629 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨719, prime719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9391 : Nat.Prime 9391 :=
  primeOfLucas 9391 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨313, prime313⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9521 : Nat.Prime 9521 :=
  primeOfLucas 9521 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9679 : Nat.Prime 9679 :=
  primeOfLucas 9679 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1613, prime1613⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9859 : Nat.Prime 9859 :=
  primeOfLucas 9859 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9931 : Nat.Prime 9931 :=
  primeOfLucas 9931 10
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨331, prime331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10091 : Nat.Prime 10091 :=
  primeOfLucas 10091 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1009, prime1009⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10883 : Nat.Prime 10883 :=
  primeOfLucas 10883 2
    [⟨2, prime2⟩, ⟨5441, prime5441⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10891 : Nat.Prime 10891 :=
  primeOfLucas 10891 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11059 : Nat.Prime 11059 :=
  primeOfLucas 11059 10
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12227 : Nat.Prime 12227 :=
  primeOfLucas 12227 2
    [⟨2, prime2⟩, ⟨6113, prime6113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14699 : Nat.Prime 14699 :=
  primeOfLucas 14699 2
    [⟨2, prime2⟩, ⟨7349, prime7349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17539 : Nat.Prime 17539 :=
  primeOfLucas 17539 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17791 : Nat.Prime 17791 :=
  primeOfLucas 17791 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨593, prime593⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18503 : Nat.Prime 18503 :=
  primeOfLucas 18503 5
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨29, prime29⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime20143 : Nat.Prime 20143 :=
  primeOfLucas 20143 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨373, prime373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime21499 : Nat.Prime 21499 :=
  primeOfLucas 21499 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3583, prime3583⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime21841 : Nat.Prime 21841 :=
  primeOfLucas 21841 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime23557 : Nat.Prime 23557 :=
  primeOfLucas 23557 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime24571 : Nat.Prime 24571 :=
  primeOfLucas 24571 7
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25621 : Nat.Prime 25621 :=
  primeOfLucas 25621 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26237 : Nat.Prime 26237 :=
  primeOfLucas 26237 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨937, prime937⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime27043 : Nat.Prime 27043 :=
  primeOfLucas 27043 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨4507, prime4507⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30133 : Nat.Prime 30133 :=
  primeOfLucas 30133 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30187 : Nat.Prime 30187 :=
  primeOfLucas 30187 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30553 : Nat.Prime 30553 :=
  primeOfLucas 30553 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime31393 : Nat.Prime 31393 :=
  primeOfLucas 31393 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime34841 : Nat.Prime 34841 :=
  primeOfLucas 34841 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime36137 : Nat.Prime 36137 :=
  primeOfLucas 36137 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨4517, prime4517⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime39019 : Nat.Prime 39019 :=
  primeOfLucas 39019 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨929, prime929⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime41183 : Nat.Prime 41183 :=
  primeOfLucas 41183 5
    [⟨2, prime2⟩, ⟨59, prime59⟩, ⟨349, prime349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime43913 : Nat.Prime 43913 :=
  primeOfLucas 43913 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨499, prime499⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime52757 : Nat.Prime 52757 :=
  primeOfLucas 52757 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime60029 : Nat.Prime 60029 :=
  primeOfLucas 60029 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨43, prime43⟩, ⟨349, prime349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime66449 : Nat.Prime 66449 :=
  primeOfLucas 66449 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨4153, prime4153⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime100801 : Nat.Prime 100801 :=
  primeOfLucas 100801 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime106747 : Nat.Prime 106747 :=
  primeOfLucas 106747 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17791, prime17791⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime121291 : Nat.Prime 121291 :=
  primeOfLucas 121291 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨311, prime311⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime136277 : Nat.Prime 136277 :=
  primeOfLucas 136277 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨157, prime157⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime139571 : Nat.Prime 139571 :=
  primeOfLucas 139571 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨821, prime821⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime152641 : Nat.Prime 152641 :=
  primeOfLucas 152641 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime167677 : Nat.Prime 167677 :=
  primeOfLucas 167677 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨89, prime89⟩, ⟨157, prime157⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime174571 : Nat.Prime 174571 :=
  primeOfLucas 174571 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨23, prime23⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime180799 : Nat.Prime 180799 :=
  primeOfLucas 180799 21
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨30133, prime30133⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime181061 : Nat.Prime 181061 :=
  primeOfLucas 181061 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨823, prime823⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime194309 : Nat.Prime 194309 :=
  primeOfLucas 194309 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨1567, prime1567⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime198463 : Nat.Prime 198463 :=
  primeOfLucas 198463 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨31, prime31⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime203809 : Nat.Prime 203809 :=
  primeOfLucas 203809 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨193, prime193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime230567 : Nat.Prime 230567 :=
  primeOfLucas 230567 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨43, prime43⟩, ⟨383, prime383⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime231271 : Nat.Prime 231271 :=
  primeOfLucas 231271 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨593, prime593⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime238801 : Nat.Prime 238801 :=
  primeOfLucas 238801 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨199, prime199⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime271841 : Nat.Prime 271841 :=
  primeOfLucas 271841 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1699, prime1699⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime327023 : Nat.Prime 327023 :=
  primeOfLucas 327023 5
    [⟨2, prime2⟩, ⟨113, prime113⟩, ⟨1447, prime1447⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime362953 : Nat.Prime 362953 :=
  primeOfLucas 362953 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨71, prime71⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime372121 : Nat.Prime 372121 :=
  primeOfLucas 372121 22
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨443, prime443⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime385859 : Nat.Prime 385859 :=
  primeOfLucas 385859 2
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨17539, prime17539⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime390191 : Nat.Prime 390191 :=
  primeOfLucas 390191 14
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨39019, prime39019⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime411823 : Nat.Prime 411823 :=
  primeOfLucas 411823 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨137, prime137⟩, ⟨167, prime167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime427877 : Nat.Prime 427877 :=
  primeOfLucas 427877 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨41, prime41⟩, ⟨2609, prime2609⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime459611 : Nat.Prime 459611 :=
  primeOfLucas 459611 6
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨41, prime41⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime580339 : Nat.Prime 580339 :=
  primeOfLucas 580339 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨977, prime977⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime627859 : Nat.Prime 627859 :=
  primeOfLucas 627859 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime654047 : Nat.Prime 654047 :=
  primeOfLucas 654047 5
    [⟨2, prime2⟩, ⟨327023, prime327023⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime724639 : Nat.Prime 724639 :=
  primeOfLucas 724639 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨59, prime59⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime780383 : Nat.Prime 780383 :=
  primeOfLucas 780383 5
    [⟨2, prime2⟩, ⟨390191, prime390191⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1038803 : Nat.Prime 1038803 :=
  primeOfLucas 1038803 2
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨30553, prime30553⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1040101 : Nat.Prime 1040101 :=
  primeOfLucas 1040101 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨3467, prime3467⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1090217 : Nat.Prime 1090217 :=
  primeOfLucas 1090217 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨136277, prime136277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1116569 : Nat.Prime 1116569 :=
  primeOfLucas 1116569 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨139571, prime139571⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1120549 : Nat.Prime 1120549 :=
  primeOfLucas 1120549 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨653, prime653⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1179637 : Nat.Prime 1179637 :=
  primeOfLucas 1179637 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨197, prime197⟩, ⟨499, prime499⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1263341 : Nat.Prime 1263341 :=
  primeOfLucas 1263341 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨43, prime43⟩, ⟨113, prime113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1277093 : Nat.Prime 1277093 :=
  primeOfLucas 1277093 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨37, prime37⟩, ⟨8629, prime8629⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1637641 : Nat.Prime 1637641 :=
  primeOfLucas 1637641 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨4549, prime4549⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2072617 : Nat.Prime 2072617 :=
  primeOfLucas 2072617 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2129279 : Nat.Prime 2129279 :=
  primeOfLucas 2129279 11
    [⟨2, prime2⟩, ⟨761, prime761⟩, ⟨1399, prime1399⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2172733 : Nat.Prime 2172733 :=
  primeOfLucas 2172733 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨181061, prime181061⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2321357 : Nat.Prime 2321357 :=
  primeOfLucas 2321357 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨580339, prime580339⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2554187 : Nat.Prime 2554187 :=
  primeOfLucas 2554187 2
    [⟨2, prime2⟩, ⟨1277093, prime1277093⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3157303 : Nat.Prime 3157303 :=
  primeOfLucas 3157303 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨137, prime137⟩, ⟨167, prime167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3618809 : Nat.Prime 3618809 :=
  primeOfLucas 3618809 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨463, prime463⟩, ⟨977, prime977⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4298419 : Nat.Prime 4298419 :=
  primeOfLucas 4298419 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨238801, prime238801⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4366477 : Nat.Prime 4366477 :=
  primeOfLucas 4366477 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨121291, prime121291⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4523719 : Nat.Prime 4523719 :=
  primeOfLucas 4523719 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨109, prime109⟩, ⟨6917, prime6917⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4703681 : Nat.Prime 4703681 :=
  primeOfLucas 4703681 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨14699, prime14699⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4899263 : Nat.Prime 4899263 :=
  primeOfLucas 4899263 5
    [⟨2, prime2⟩, ⟨349, prime349⟩, ⟨7019, prime7019⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5270773 : Nat.Prime 5270773 :=
  primeOfLucas 5270773 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨23, prime23⟩, ⟨113, prime113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6030677 : Nat.Prime 6030677 :=
  primeOfLucas 6030677 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨73, prime73⟩, ⟨1087, prime1087⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8223737 : Nat.Prime 8223737 :=
  primeOfLucas 8223737 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨367, prime367⟩, ⟨2801, prime2801⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8275159 : Nat.Prime 8275159 :=
  primeOfLucas 8275159 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨27043, prime27043⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9050563 : Nat.Prime 9050563 :=
  primeOfLucas 9050563 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨9859, prime9859⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10567201 : Nat.Prime 10567201 :=
  primeOfLucas 10567201 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11699531 : Nat.Prime 11699531 :=
  primeOfLucas 11699531 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨887, prime887⟩, ⟨1319, prime1319⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12629213 : Nat.Prime 12629213 :=
  primeOfLucas 12629213 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3157303, prime3157303⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13523063 : Nat.Prime 13523063 :=
  primeOfLucas 13523063 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨79, prime79⟩, ⟨12227, prime12227⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22107427 : Nat.Prime 22107427 :=
  primeOfLucas 22107427 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨37, prime37⟩, ⟨823, prime823⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25258427 : Nat.Prime 25258427 :=
  primeOfLucas 25258427 2
    [⟨2, prime2⟩, ⟨12629213, prime12629213⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime27046127 : Nat.Prime 27046127 :=
  primeOfLucas 27046127 5
    [⟨2, prime2⟩, ⟨13523063, prime13523063⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime33100637 : Nat.Prime 33100637 :=
  primeOfLucas 33100637 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨8275159, prime8275159⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime36477751 : Nat.Prime 36477751 :=
  primeOfLucas 36477751 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨2861, prime2861⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime40318669 : Nat.Prime 40318669 :=
  primeOfLucas 40318669 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨47, prime47⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime44691071 : Nat.Prime 44691071 :=
  primeOfLucas 44691071 23
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨23, prime23⟩, ⟨194309, prime194309⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime55229381 : Nat.Prime 55229381 :=
  primeOfLucas 55229381 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1361, prime1361⟩, ⟨2029, prime2029⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime60301777 : Nat.Prime 60301777 :=
  primeOfLucas 60301777 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨59, prime59⟩, ⟨107, prime107⟩, ⟨199, prime199⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime66471901 : Nat.Prime 66471901 :=
  primeOfLucas 66471901 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨20143, prime20143⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime88429709 : Nat.Prime 88429709 :=
  primeOfLucas 88429709 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨22107427, prime22107427⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime94073621 : Nat.Prime 94073621 :=
  primeOfLucas 94073621 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨4703681, prime4703681⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime94143649 : Nat.Prime 94143649 :=
  primeOfLucas 94143649 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨103, prime103⟩, ⟨9521, prime9521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime101017249 : Nat.Prime 101017249 :=
  primeOfLucas 101017249 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨263, prime263⟩, ⟨4001, prime4001⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime101145449 : Nat.Prime 101145449 :=
  primeOfLucas 101145449 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨307, prime307⟩, ⟨41183, prime41183⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime114981067 : Nat.Prime 114981067 :=
  primeOfLucas 114981067 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨2129279, prime2129279⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime152699341 : Nat.Prime 152699341 :=
  primeOfLucas 152699341 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨97, prime97⟩, ⟨26237, prime26237⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime180201997 : Nat.Prime 180201997 :=
  primeOfLucas 180201997 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨1097, prime1097⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime210341617 : Nat.Prime 210341617 :=
  primeOfLucas 210341617 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨73, prime73⟩, ⟨60029, prime60029⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime214381249 : Nat.Prime 214381249 :=
  primeOfLucas 214381249 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1116569, prime1116569⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime214551709 : Nat.Prime 214551709 :=
  primeOfLucas 214551709 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨2554187, prime2554187⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime222953803 : Nat.Prime 222953803 :=
  primeOfLucas 222953803 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨59, prime59⟩, ⟨571, prime571⟩, ⟨1103, prime1103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime286709629 : Nat.Prime 286709629 :=
  primeOfLucas 286709629 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨1038803, prime1038803⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime404068997 : Nat.Prime 404068997 :=
  primeOfLucas 404068997 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨101017249, prime101017249⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime548186629 : Nat.Prime 548186629 :=
  primeOfLucas 548186629 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨223, prime223⟩, ⟨1693, prime1693⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime570768859 : Nat.Prime 570768859 :=
  primeOfLucas 570768859 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨71, prime71⟩, ⟨3691, prime3691⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime642284603 : Nat.Prime 642284603 :=
  primeOfLucas 642284603 2
    [⟨2, prime2⟩, ⟨71, prime71⟩, ⟨409, prime409⟩, ⟨11059, prime11059⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime707437673 : Nat.Prime 707437673 :=
  primeOfLucas 707437673 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨88429709, prime88429709⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime747516527 : Nat.Prime 747516527 :=
  primeOfLucas 747516527 5
    [⟨2, prime2⟩, ⟨103, prime103⟩, ⟨653, prime653⟩, ⟨5557, prime5557⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1049454611 : Nat.Prime 1049454611 :=
  primeOfLucas 1049454611 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨29, prime29⟩, ⟨3618809, prime3618809⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1398353017 : Nat.Prime 1398353017 :=
  primeOfLucas 1398353017 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨151, prime151⟩, ⟨385859, prime385859⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1414875347 : Nat.Prime 1414875347 :=
  primeOfLucas 1414875347 2
    [⟨2, prime2⟩, ⟨707437673, prime707437673⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1445711081 : Nat.Prime 1445711081 :=
  primeOfLucas 1445711081 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨1423, prime1423⟩, ⟨2309, prime2309⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2071160279 : Nat.Prime 2071160279 :=
  primeOfLucas 2071160279 11
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨94143649, prime94143649⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2143812491 : Nat.Prime 2143812491 :=
  primeOfLucas 2143812491 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨214381249, prime214381249⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2187950803 : Nat.Prime 2187950803 :=
  primeOfLucas 2187950803 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨10091, prime10091⟩, ⟨36137, prime36137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2790467761 : Nat.Prime 2790467761 :=
  primeOfLucas 2790467761 41
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨103, prime103⟩, ⟨157, prime157⟩, ⟨719, prime719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5306556377 : Nat.Prime 5306556377 :=
  primeOfLucas 5306556377 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨60301777, prime60301777⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5307967367 : Nat.Prime 5307967367 :=
  primeOfLucas 5307967367 5
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨751, prime751⟩, ⟨271841, prime271841⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11319002777 : Nat.Prime 11319002777 :=
  primeOfLucas 11319002777 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1414875347, prime1414875347⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12602882023 : Nat.Prime 12602882023 :=
  primeOfLucas 12602882023 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨47, prime47⟩, ⟨44691071, prime44691071⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12606615239 : Nat.Prime 12606615239 :=
  primeOfLucas 12606615239 11
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨23, prime23⟩, ⟨107, prime107⟩, ⟨167, prime167⟩, ⟨313, prime313⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17142571871 : Nat.Prime 17142571871 :=
  primeOfLucas 17142571871 17
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨2621, prime2621⟩, ⟨654047, prime654047⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime21540339941 : Nat.Prime 21540339941 :=
  primeOfLucas 21540339941 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨9050563, prime9050563⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22850839129 : Nat.Prime 22850839129 :=
  primeOfLucas 22850839129 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨2333, prime2333⟩, ⟨31393, prime31393⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26306324281 : Nat.Prime 26306324281 :=
  primeOfLucas 26306324281 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨4298419, prime4298419⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime50327967229 : Nat.Prime 50327967229 :=
  primeOfLucas 50327967229 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨1039, prime1039⟩, ⟨7489, prime7489⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime54994615633 : Nat.Prime 54994615633 :=
  primeOfLucas 54994615633 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨157, prime157⟩, ⟨24571, prime24571⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime71908654063 : Nat.Prime 71908654063 :=
  primeOfLucas 71908654063 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨55229381, prime55229381⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime90552022217 : Nat.Prime 90552022217 :=
  primeOfLucas 90552022217 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11319002777, prime11319002777⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime221700064319 : Nat.Prime 221700064319 :=
  primeOfLucas 221700064319 13
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨31, prime31⟩, ⟨210341617, prime210341617⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime309754302659 : Nat.Prime 309754302659 :=
  primeOfLucas 309754302659 2
    [⟨2, prime2⟩, ⟨198463, prime198463⟩, ⟨780383, prime780383⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime360941780957 : Nat.Prime 360941780957 :=
  primeOfLucas 360941780957 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨5307967367, prime5307967367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime391960891339 : Nat.Prime 391960891339 :=
  primeOfLucas 391960891339 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨43, prime43⟩, ⟨733, prime733⟩, ⟨2072617, prime2072617⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime392331884933 : Nat.Prime 392331884933 :=
  primeOfLucas 392331884933 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨43, prime43⟩, ⟨761, prime761⟩, ⟨230567, prime230567⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1259036730797 : Nat.Prime 1259036730797 :=
  primeOfLucas 1259036730797 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨43, prime43⟩, ⟨821, prime821⟩, ⟨52757, prime52757⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1542530589829 : Nat.Prime 1542530589829 :=
  primeOfLucas 1542530589829 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨157, prime157⟩, ⟨751, prime751⟩, ⟨1090217, prime1090217⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1811040444341 : Nat.Prime 1811040444341 :=
  primeOfLucas 1811040444341 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨90552022217, prime90552022217⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2110953314219 : Nat.Prime 2110953314219 :=
  primeOfLucas 2110953314219 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨21540339941, prime21540339941⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2321986099021 : Nat.Prime 2321986099021 :=
  primeOfLucas 2321986099021 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨179, prime179⟩, ⟨3191, prime3191⟩, ⟨9679, prime9679⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3768143933833 : Nat.Prime 3768143933833 :=
  primeOfLucas 3768143933833 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨83, prime83⟩, ⟨157, prime157⟩, ⟨1283, prime1283⟩, ⟨9391, prime9391⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11217750033829 : Nat.Prime 11217750033829 :=
  primeOfLucas 11217750033829 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨71908654063, prime71908654063⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16833708379991 : Nat.Prime 16833708379991 :=
  primeOfLucas 16833708379991 19
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨372121, prime372121⟩, ⟨4523719, prime4523719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22061306071789 : Nat.Prime 22061306071789 :=
  primeOfLucas 22061306071789 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨101, prime101⟩, ⟨499, prime499⟩, ⟨36477751, prime36477751⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime23219860990211 : Nat.Prime 23219860990211 :=
  primeOfLucas 23219860990211 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨2321986099021, prime2321986099021⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime42366847121749 : Nat.Prime 42366847121749 :=
  primeOfLucas 42366847121749 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨89, prime89⟩, ⟨2699, prime2699⟩, ⟨4899263, prime4899263⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime47087051552867 : Nat.Prime 47087051552867 :=
  primeOfLucas 47087051552867 2
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨1811040444341, prime1811040444341⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime101002250279947 : Nat.Prime 101002250279947 :=
  primeOfLucas 101002250279947 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨16833708379991, prime16833708379991⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime110758371371929 : Nat.Prime 110758371371929 :=
  primeOfLucas 110758371371929 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨499, prime499⟩, ⟨1621, prime1621⟩, ⟨30187, prime30187⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime118492804002553 : Nat.Prime 118492804002553 :=
  primeOfLucas 118492804002553 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨47, prime47⟩, ⟨2143812491, prime2143812491⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime194207704908149 : Nat.Prime 194207704908149 :=
  primeOfLucas 194207704908149 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨23, prime23⟩, ⟨2110953314219, prime2110953314219⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime200468804374073 : Nat.Prime 200468804374073 :=
  primeOfLucas 200468804374073 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨881, prime881⟩, ⟨2187950803, prime2187950803⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime615946323850313 : Nat.Prime 615946323850313 :=
  primeOfLucas 615946323850313 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨227, prime227⟩, ⟨286709629, prime286709629⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime775013239693699 : Nat.Prime 775013239693699 :=
  primeOfLucas 775013239693699 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1187, prime1187⟩, ⟨66449, prime66449⟩, ⟨1637641, prime1637641⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1049450347964387 : Nat.Prime 1049450347964387 :=
  primeOfLucas 1049450347964387 2
    [⟨2, prime2⟩, ⟨362953, prime362953⟩, ⟨1445711081, prime1445711081⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3100052958774797 : Nat.Prime 3100052958774797 :=
  primeOfLucas 3100052958774797 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨775013239693699, prime775013239693699⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5941035366826969 : Nat.Prime 5941035366826969 :=
  primeOfLucas 5941035366826969 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨157, prime157⟩, ⟨22850839129, prime22850839129⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8237279052304889 : Nat.Prime 8237279052304889 :=
  primeOfLucas 8237279052304889 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨41, prime41⟩, ⟨499, prime499⟩, ⟨50327967229, prime50327967229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15686529800391221 : Nat.Prime 15686529800391221 :=
  primeOfLucas 15686529800391221 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨41, prime41⟩, ⟨53, prime53⟩, ⟨360941780957, prime360941780957⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime65908223878652851 : Nat.Prime 65908223878652851 :=
  primeOfLucas 65908223878652851 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨59, prime59⟩, ⟨391960891339, prime391960891339⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime85596630163086389 : Nat.Prime 85596630163086389 :=
  primeOfLucas 85596630163086389 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨8293, prime8293⟩, ⟨427877, prime427877⟩, ⟨6030677, prime6030677⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime190635058729632311 : Nat.Prime 190635058729632311 :=
  primeOfLucas 190635058729632311 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨821, prime821⟩, ⟨23219860990211, prime23219860990211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime395449343271917107 : Nat.Prime 395449343271917107 :=
  primeOfLucas 395449343271917107 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨65908223878652851, prime65908223878652851⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime591933423144466301 : Nat.Prime 591933423144466301 :=
  primeOfLucas 591933423144466301 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨31, prime31⟩, ⟨109, prime109⟩, ⟨139, prime139⟩, ⟨12602882023, prime12602882023⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime611095419792177937 : Nat.Prime 611095419792177937 :=
  primeOfLucas 611095419792177937 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨89, prime89⟩, ⟨107, prime107⟩, ⟨151, prime151⟩, ⟨114981067, prime114981067⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1624326345912437411 : Nat.Prime 1624326345912437411 :=
  primeOfLucas 1624326345912437411 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨241, prime241⟩, ⟨25621, prime25621⟩, ⟨26306324281, prime26306324281⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1659020904838638433 : Nat.Prime 1659020904838638433 :=
  primeOfLucas 1659020904838638433 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨617, prime617⟩, ⟨10891, prime10891⟩, ⟨724639, prime724639⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2113743073320225713 : Nat.Prime 2113743073320225713 :=
  primeOfLucas 2113743073320225713 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨659, prime659⟩, ⟨200468804374073, prime200468804374073⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3373984616864040953 : Nat.Prime 3373984616864040953 :=
  primeOfLucas 3373984616864040953 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨23, prime23⟩, ⟨251, prime251⟩, ⟨180799, prime180799⟩, ⟨404068997, prime404068997⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6277087850398146157 : Nat.Prime 6277087850398146157 :=
  primeOfLucas 6277087850398146157 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5179, prime5179⟩, ⟨101002250279947, prime101002250279947⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12362200271802392887 : Nat.Prime 12362200271802392887 :=
  primeOfLucas 12362200271802392887 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨911, prime911⟩, ⟨9931, prime9931⟩, ⟨570768859, prime570768859⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15042163575955772647 : Nat.Prime 15042163575955772647 :=
  primeOfLucas 15042163575955772647 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨331, prime331⟩, ⟨194207704908149, prime194207704908149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime120189980112705480511 : Nat.Prime 120189980112705480511 :=
  primeOfLucas 120189980112705480511 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨23, prime23⟩, ⟨459611, prime459611⟩, ⟨747516527, prime747516527⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime122266088853210297733 : Nat.Prime 122266088853210297733 :=
  primeOfLucas 122266088853210297733 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨7817, prime7817⟩, ⟨118492804002553, prime118492804002553⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime147350640513623971909 : Nat.Prime 147350640513623971909 :=
  primeOfLucas 147350640513623971909 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨151, prime151⟩, ⟨157, prime157⟩, ⟨47087051552867, prime47087051552867⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime210088918066318165169 : Nat.Prime 210088918066318165169 :=
  primeOfLucas 210088918066318165169 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨94073621, prime94073621⟩, ⟨1049454611, prime1049454611⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2203942033439148343973 : Nat.Prime 2203942033439148343973 :=
  primeOfLucas 2203942033439148343973 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨41, prime41⟩, ⟨157, prime157⟩, ⟨85596630163086389, prime85596630163086389⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4373689270176379261201 : Nat.Prime 4373689270176379261201 :=
  primeOfLucas 4373689270176379261201 31
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨23, prime23⟩, ⟨151, prime151⟩, ⟨1049450347964387, prime1049450347964387⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9669189180536942834881 : Nat.Prime 9669189180536942834881 :=
  primeOfLucas 9669189180536942834881 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨3100052958774797, prime3100052958774797⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10168502577346102309373 : Nat.Prime 10168502577346102309373 :=
  primeOfLucas 10168502577346102309373 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨15042163575955772647, prime15042163575955772647⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime56869540815296708543813 : Nat.Prime 56869540815296708543813 :=
  primeOfLucas 56869540815296708543813 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨34841, prime34841⟩, ⟨1040101, prime1040101⟩, ⟨392331884933, prime392331884933⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime80054765051966899141081 : Nat.Prime 80054765051966899141081 :=
  primeOfLucas 80054765051966899141081 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨241, prime241⟩, ⟨395449343271917107, prime395449343271917107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime130530323901899210670077 : Nat.Prime 130530323901899210670077 :=
  primeOfLucas 130530323901899210670077 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨151, prime151⟩, ⟨12606615239, prime12606615239⟩, ⟨17142571871, prime17142571871⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime286434392889194071146181 : Nat.Prime 286434392889194071146181 :=
  primeOfLucas 286434392889194071146181 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨31, prime31⟩, ⟨199, prime199⟩, ⟨349, prime349⟩, ⟨411823, prime411823⟩, ⟨66471901, prime66471901⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime408946876729703992293841657 : Nat.Prime 408946876729703992293841657 :=
  primeOfLucas 408946876729703992293841657 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨31, prime31⟩, ⟨47, prime47⟩, ⟨190635058729632311, prime190635058729632311⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime717643575578408485673447777 : Nat.Prime 717643575578408485673447777 :=
  primeOfLucas 717643575578408485673447777 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨106747, prime106747⟩, ⟨210088918066318165169, prime210088918066318165169⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime50289699923254872650576271773 : Nat.Prime 50289699923254872650576271773 :=
  primeOfLucas 50289699923254872650576271773 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨43, prime43⟩, ⟨131, prime131⟩, ⟨5563, prime5563⟩, ⟨1624326345912437411, prime1624326345912437411⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime215656329382891550920192462661 : Nat.Prime 215656329382891550920192462661 :=
  primeOfLucas 215656329382891550920192462661 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨797, prime797⟩, ⟨80054765051966899141081, prime80054765051966899141081⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime497442758627359008183994483801 : Nat.Prime 497442758627359008183994483801 :=
  primeOfLucas 497442758627359008183994483801 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨137, prime137⟩, ⟨157, prime157⟩, ⟨227, prime227⟩, ⟨548186629, prime548186629⟩, ⟨309754302659, prime309754302659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime793075498893923446306659551766893 : Nat.Prime 793075498893923446306659551766893 :=
  primeOfLucas 793075498893923446306659551766893 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2172733, prime2172733⟩, ⟨27046127, prime27046127⟩, ⟨3373984616864040953, prime3373984616864040953⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime234792229428292356442949209158283361 : Nat.Prime 234792229428292356442949209158283361 :=
  primeOfLucas 234792229428292356442949209158283361 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨151, prime151⟩, ⟨499, prime499⟩, ⟨1933, prime1933⟩, ⟨642284603, prime642284603⟩, ⟨15686529800391221, prime15686529800391221⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30874719044533281067873937972473185763 : Nat.Prime 30874719044533281067873937972473185763 :=
  primeOfLucas 30874719044533281067873937972473185763 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨79, prime79⟩, ⟨1120549, prime1120549⟩, ⟨717643575578408485673447777, prime717643575578408485673447777⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime77133802234387546993180090263183819257 : Nat.Prime 77133802234387546993180090263183819257 :=
  primeOfLucas 77133802234387546993180090263183819257 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨829, prime829⟩, ⟨231271, prime231271⟩, ⟨50289699923254872650576271773, prime50289699923254872650576271773⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime85889205063583263453093703421453745953 : Nat.Prime 85889205063583263453093703421453745953 :=
  primeOfLucas 85889205063583263453093703421453745953 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨263, prime263⟩, ⟨383, prime383⟩, ⟨221700064319, prime221700064319⟩, ⟨120189980112705480511, prime120189980112705480511⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime795557710108345785144834946059455614837 : Nat.Prime 795557710108345785144834946059455614837 :=
  primeOfLucas 795557710108345785144834946059455614837 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨107, prime107⟩, ⟨42366847121749, prime42366847121749⟩, ⟨12362200271802392887, prime12362200271802392887⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6928498785519640940142433265609126086259 : Nat.Prime 6928498785519640940142433265609126086259 :=
  primeOfLucas 6928498785519640940142433265609126086259 2
    [⟨2, prime2⟩, ⟨1777, prime1777⟩, ⟨152641, prime152641⟩, ⟨214551709, prime214551709⟩, ⟨5306556377, prime5306556377⟩, ⟨11217750033829, prime11217750033829⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime54346923783128822033385022689299652510789697 : Nat.Prime 54346923783128822033385022689299652510789697 :=
  primeOfLucas 54346923783128822033385022689299652510789697 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨151, prime151⟩, ⟨233, prime233⟩, ⟨419, prime419⟩, ⟨439, prime439⟩, ⟨152699341, prime152699341⟩, ⟨286434392889194071146181, prime286434392889194071146181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2854495385411919762116496381035264358442074113 : Nat.Prime 2854495385411919762116496381035264358442074113 :=
  primeOfLucas 2854495385411919762116496381035264358442074113 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨151, prime151⟩, ⟨601, prime601⟩, ⟨1801, prime1801⟩, ⟨100801, prime100801⟩, ⟨10567201, prime10567201⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime82603632330422656489804747146588072976635680269 : Nat.Prime 82603632330422656489804747146588072976635680269 :=
  primeOfLucas 82603632330422656489804747146588072976635680269 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨222953803, prime222953803⟩, ⟨30874719044533281067873937972473185763, prime30874719044533281067873937972473185763⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime182687704666362864775461208552445184771578920961 : Nat.Prime 182687704666362864775461208552445184771578920961 :=
  primeOfLucas 182687704666362864775461208552445184771578920961 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨53, prime53⟩, ⟨157, prime157⟩, ⟨313, prime313⟩, ⟨1249, prime1249⟩, ⟨1613, prime1613⟩, ⟨3121, prime3121⟩, ⟨21841, prime21841⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11540260242834787882865066735032698943809785214781 : Nat.Prime 11540260242834787882865066735032698943809785214781 :=
  primeOfLucas 11540260242834787882865066735032698943809785214781 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨157, prime157⟩, ⟨18503, prime18503⟩, ⟨591933423144466301, prime591933423144466301⟩, ⟨10168502577346102309373, prime10168502577346102309373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime403875924830102666591657532936430302473103394672309 : Nat.Prime 403875924830102666591657532936430302473103394672309 :=
  primeOfLucas 403875924830102666591657532936430302473103394672309 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨1231, prime1231⟩, ⟨627859, prime627859⟩, ⟨85889205063583263453093703421453745953, prime85889205063583263453093703421453745953⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3439738850795765771516570480852546399856871128095479423 : Nat.Prime 3439738850795765771516570480852546399856871128095479423 :=
  primeOfLucas 3439738850795765771516570480852546399856871128095479423 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨229, prime229⟩, ⟨10883, prime10883⟩, ⟨1263341, prime1263341⟩, ⟨6277087850398146157, prime6277087850398146157⟩, ⟨9669189180536942834881, prime9669189180536942834881⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9424378100280679642492512595407253389178938079908232331 : Nat.Prime 9424378100280679642492512595407253389178938079908232331 :=
  primeOfLucas 9424378100280679642492512595407253389178938079908232331 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨2609, prime2609⟩, ⟨4373, prime4373⟩, ⟨82603632330422656489804747146588072976635680269, prime82603632330422656489804747146588072976635680269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime244183123385470659918325963191097361968865674703683301171 : Nat.Prime 244183123385470659918325963191097361968865674703683301171 :=
  primeOfLucas 244183123385470659918325963191097361968865674703683301171 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨179, prime179⟩, ⟨379, prime379⟩, ⟨7877, prime7877⟩, ⟨25258427, prime25258427⟩, ⟨2113743073320225713, prime2113743073320225713⟩, ⟨122266088853210297733, prime122266088853210297733⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3059661223654430842732230922240494974904950356054091133804913 : Nat.Prime 3059661223654430842732230922240494974904950356054091133804913 :=
  primeOfLucas 3059661223654430842732230922240494974904950356054091133804913 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨181, prime181⟩, ⟨499, prime499⟩, ⟨8223737, prime8223737⟩, ⟨101145449, prime101145449⟩, ⟨77133802234387546993180090263183819257, prime77133802234387546993180090263183819257⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13069986864076131112511481053390016640271992301459565850340749 : Nat.Prime 13069986864076131112511481053390016640271992301459565850340749 :=
  primeOfLucas 13069986864076131112511481053390016640271992301459565850340749 18
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨107, prime107⟩, ⟨157, prime157⟩, ⟨809, prime809⟩, ⟨21499, prime21499⟩, ⟨174571, prime174571⟩, ⟨2071160279, prime2071160279⟩, ⟨793075498893923446306659551766893, prime793075498893923446306659551766893⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime23299139900642135368682920483464340090358513723577291781278961 : Nat.Prime 23299139900642135368682920483464340090358513723577291781278961 :=
  primeOfLucas 23299139900642135368682920483464340090358513723577291781278961 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨167, prime167⟩, ⟨3439738850795765771516570480852546399856871128095479423, prime3439738850795765771516570480852546399856871128095479423⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime250725910414554898705232362551606870630472122336467342388374089 : Nat.Prime 250725910414554898705232362551606870630472122336467342388374089 :=
  primeOfLucas 250725910414554898705232362551606870630472122336467342388374089 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨499, prime499⟩, ⟨3491, prime3491⟩, ⟨203809, prime203809⟩, ⟨11699531, prime11699531⟩, ⟨6928498785519640940142433265609126086259, prime6928498785519640940142433265609126086259⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5826957718315520568633040017293555450660222118573613540472014058220207820032015817 : Nat.Prime 5826957718315520568633040017293555450660222118573613540472014058220207820032015817 :=
  primeOfLucas 5826957718315520568633040017293555450660222118573613540472014058220207820032015817 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨151, prime151⟩, ⟨56869540815296708543813, prime56869540815296708543813⟩, ⟨9424378100280679642492512595407253389178938079908232331, prime9424378100280679642492512595407253389178938079908232331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1428559293393735256965188900052265967749952304190739987723074460314784496073673981569 : Nat.Prime 1428559293393735256965188900052265967749952304190739987723074460314784496073673981569 :=
  primeOfLucas 1428559293393735256965188900052265967749952304190739987723074460314784496073673981569 31
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨499, prime499⟩, ⟨2321357, prime2321357⟩, ⟨4366477, prime4366477⟩, ⟨33100637, prime33100637⟩, ⟨244183123385470659918325963191097361968865674703683301171, prime244183123385470659918325963191097361968865674703683301171⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def factors906 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨5437, prime5437⟩, ⟨23557, prime23557⟩, ⟨1398353017, prime1398353017⟩, ⟨611095419792177937, prime611095419792177937⟩, ⟨147350640513623971909, prime147350640513623971909⟩, ⟨4373689270176379261201, prime4373689270176379261201⟩, ⟨130530323901899210670077, prime130530323901899210670077⟩, ⟨54346923783128822033385022689299652510789697, prime54346923783128822033385022689299652510789697⟩, ⟨2854495385411919762116496381035264358442074113, prime2854495385411919762116496381035264358442074113⟩, ⟨5826957718315520568633040017293555450660222118573613540472014058220207820032015817, prime5826957718315520568633040017293555450660222118573613540472014058220207820032015817⟩]

theorem exclude906 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 906 + 1) (hqd : q ∣ 2 ^ 906 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 906 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors906 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors942 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨3769, prime3769⟩, ⟨5653, prime5653⟩, ⟨167677, prime167677⟩, ⟨2790467761, prime2790467761⟩, ⟨54994615633, prime54994615633⟩, ⟨1542530589829, prime1542530589829⟩, ⟨3768143933833, prime3768143933833⟩, ⟨5941035366826969, prime5941035366826969⟩, ⟨2203942033439148343973, prime2203942033439148343973⟩, ⟨497442758627359008183994483801, prime497442758627359008183994483801⟩, ⟨182687704666362864775461208552445184771578920961, prime182687704666362864775461208552445184771578920961⟩, ⟨11540260242834787882865066735032698943809785214781, prime11540260242834787882865066735032698943809785214781⟩, ⟨13069986864076131112511481053390016640271992301459565850340749, prime13069986864076131112511481053390016640271992301459565850340749⟩]

theorem exclude942 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 942 + 1) (hqd : q ∣ 2 ^ 942 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 942 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors942 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors998 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨1997, prime1997⟩, ⟨43913, prime43913⟩, ⟨1179637, prime1179637⟩, ⟨22061306071789, prime22061306071789⟩, ⟨110758371371929, prime110758371371929⟩, ⟨8237279052304889, prime8237279052304889⟩, ⟨234792229428292356442949209158283361, prime234792229428292356442949209158283361⟩, ⟨3059661223654430842732230922240494974904950356054091133804913, prime3059661223654430842732230922240494974904950356054091133804913⟩, ⟨250725910414554898705232362551606870630472122336467342388374089, prime250725910414554898705232362551606870630472122336467342388374089⟩, ⟨1428559293393735256965188900052265967749952304190739987723074460314784496073673981569, prime1428559293393735256965188900052265967749952304190739987723074460314784496073673981569⟩]

theorem exclude998 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 998 + 1) (hqd : q ∣ 2 ^ 998 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 998 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors998 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors1014 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨53, prime53⟩, ⟨157, prime157⟩, ⟨313, prime313⟩, ⟨677, prime677⟩, ⟨1249, prime1249⟩, ⟨1613, prime1613⟩, ⟨2029, prime2029⟩, ⟨3121, prime3121⟩, ⟨21841, prime21841⟩, ⟨5270773, prime5270773⟩, ⟨40318669, prime40318669⟩, ⟨180201997, prime180201997⟩, ⟨1259036730797, prime1259036730797⟩, ⟨615946323850313, prime615946323850313⟩, ⟨1659020904838638433, prime1659020904838638433⟩, ⟨408946876729703992293841657, prime408946876729703992293841657⟩, ⟨215656329382891550920192462661, prime215656329382891550920192462661⟩, ⟨795557710108345785144834946059455614837, prime795557710108345785144834946059455614837⟩, ⟨403875924830102666591657532936430302473103394672309, prime403875924830102666591657532936430302473103394672309⟩, ⟨23299139900642135368682920483464340090358513723577291781278961, prime23299139900642135368682920483464340090358513723577291781278961⟩]

theorem exclude1014 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 1014 + 1) (hqd : q ∣ 2 ^ 1014 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 1014 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors1014 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

end Range3.Ordinary

namespace Range3.At866

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem oddSquareAddFour (n : ℕ) (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hn
  interval_cases hrem : n % 8 <;> simp_all

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeModFour {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ 4 + n ^ 2) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have twoNe : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hdiv)
  have hzero := (ZMod.natCast_eq_zero_iff (4 + n ^ 2) p).mpr hd
  push_cast at hzero
  have hneg : (n : ZMod p) ^ 2 = -(2 : ZMod p) ^ 2 := by linear_combination hzero
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' twoNe hneg
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Modular restrictions shared by the cofactor bound and the finite divisor check. -/
private theorem divisor_search_constraints {k p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) :
    k % 4 = 2 ∧ 2 * k ∣ n ^ 2 + 3 := by
  have hqp4 := primeModFour hp (by omega) (he ▸ dvd_mul_right p q)
  have hqq4 := primeModFour hq (by omega) (he ▸ dvd_mul_left q p)
  have prod8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hpd : k ∣ (p - 1) / 2 := hg ▸ Nat.gcd_dvd_left _ _
  have hqd : k ∣ (q - 1) / 2 := hg ▸ Nat.gcd_dvd_right _ _
  have hkEven : 2 ∣ k := hg ▸ Nat.dvd_gcd (by omega) (by omega)
  have hkNotFour : ¬ 4 ∣ k := by
    intro h
    have hpdiv := h.trans hpd
    have hqdiv := h.trans hqd
    have hpOne : p % 8 = 1 := by omega
    have hqOne : q % 8 = 1 := by omega
    have hab : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hpOne, hqOne]
    omega
  have hkp : 2 * k ∣ p - 1 := by
    obtain ⟨w, hw⟩ := hpd
    refine ⟨w, ?_⟩
    have hexact : p - 1 = 2 * ((p - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hkq : 2 * k ∣ q - 1 := by
    obtain ⟨w, hw⟩ := hqd
    refine ⟨w, ?_⟩
    have hexact : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hpmod : 1 ≡ p [MOD 2 * k] := (Nat.modEq_iff_dvd' hp.pos).2 hkp
  have hqmod : 1 ≡ q [MOD 2 * k] := (Nat.modEq_iff_dvd' hq.pos).2 hkq
  have hmod : 1 ≡ 4 + n ^ 2 [MOD 2 * k] := by
    simpa only [one_mul, he] using hpmod.mul hqmod
  have hdiv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4 + n ^ 2)).1 hmod
  exact ⟨by omega, by simpa only [show 4 + n ^ 2 - 1 = n ^ 2 + 3 by omega] using hdiv⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private abbrev PrimeFactor := {p : ℕ // p.Prime}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def factorValues (factors : List PrimeFactor) : List ℕ :=
  factors.map Subtype.val

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def eulerRejects (r s : ℕ) : Prop :=
  let residue := npowBinRec ((r - 1) / 2) (s : ZMod r)
  residue ≠ 0 ∧ residue ≠ 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (r s : ℕ) : Decidable (eulerRejects r s) := by
  unfold eulerRejects
  infer_instance

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem incompatibleResidue {r k n : ℕ} (hr : 0 < r)
    (hdiv : r ∣ 2 * k) (hn : 2 * k ∣ n ^ 2 + 3)
    (hno : ∀ a : Fin r, (a.val ^ 2 + 3) % r ≠ 0) : False := by
  have heq : ((n % r) ^ 2 + 3) % r = (n ^ 2 + 3) % r :=
    ((Nat.mod_modEq n r).pow 2).add_right 3
  exact hno ⟨n % r, Nat.mod_lt _ hr⟩ (heq.trans (Nat.mod_eq_zero_of_dvd (hdiv.trans hn)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem castNeZeroOfCoprime {N p a : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (ha : Nat.Coprime a N) : (a : ZMod p) ≠ 0 := by
  intro h
  have hdiv := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).1 h) hpN
  rw [ha.gcd_eq_one] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def mapQuadratic {R S : Type*} [CommRing R] [CommRing S] {d : R} {d' : S}
    (f : R →+* S) (h : f d = d') :
    QuadraticAlgebra R d 0 →+* QuadraticAlgebra S d' 0 where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero]
  map_zero' := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        map_add, map_mul, h, zero_mul, add_zero]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadraticReduce {N p d : ℕ} (h : p ∣ N) :
    QuadraticAlgebra (ZMod N) (d : ZMod N) 0 →+*
      QuadraticAlgebra (ZMod p) (d : ZMod p) 0 :=
  mapQuadratic (ZMod.castHom h (ZMod p)) (map_natCast _ d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdPred {p r : ℕ} (hp : 1 ≤ p) (hr : r ∣ p - 1) :
    p ≡ 1 [MOD r] :=
  ((Nat.modEq_iff_dvd' hp).2 hr).symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdSucc {p r : ℕ} (hr : 1 ≤ r) (hd : r ∣ p + 1) :
    p ≡ r - 1 [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hr]
  simp [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareResidue {r p q n z : ℕ} (he : p * q = 4 + n ^ 2)
    (h : p * q ≡ z + 4 [MOD r]) : n ^ 2 ≡ z [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 4
  simpa only [Nat.add_comm (n ^ 2) 4, ← he] using h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem zmodReduce_val {N p : ℕ} [NeZero N] (h : p ∣ N) (x : ZMod N) :
    ZMod.castHom h (ZMod p) x = (x.val : ZMod p) := by
  rw [← map_natCast (ZMod.castHom h (ZMod p)) x.val, ZMod.natCast_zmod_val]

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadraticConjugate {R : Type*} [CommRing R] {d : R}
    (z : QuadraticAlgebra R d 0) : QuadraticAlgebra R d 0 := ⟨z.re, -z.im⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticReduce_conjugate {N p d : ℕ} (h : p ∣ N)
    (z : QuadraticAlgebra (ZMod N) (d : ZMod N) 0) :
    quadraticReduce h (quadraticConjugate z) = quadraticConjugate (quadraticReduce h z) := by
  apply QuadraticAlgebra.ext
  · rfl
  · exact map_neg (ZMod.castHom h (ZMod p)) z.im

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Frobenius either fixes the quadratic algebra or acts by conjugation. -/
private theorem quadraticFrobeniusSigns {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hodd : p % 2 = 1) (hd : d ≠ 0) (z : QuadraticAlgebra (ZMod p) d 0) :
    z ^ p = z ∨ z ^ p = quadraticConjugate z := by
  let Q := QuadraticAlgebra (ZMod p) d 0
  let : CharP Q p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let i : Q := ⟨0, 1⟩
  have hi : i ^ 2 = (QuadraticAlgebra.C d : Q) := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, pow_two, QuadraticAlgebra.C]
  let e := (p - 1) / 2
  have hHalf : e * 2 = p - 1 := by dsimp [e]; omega
  have hExp : p = 2 * e + 1 := by dsimp [e]; omega
  have hCoeff : (d ^ e) ^ 2 = 1 := by
    rw [← pow_mul, hHalf, ZMod.pow_card_sub_one_eq_one hd]
  have hiFrob : i ^ p = (QuadraticAlgebra.C (d ^ e) : Q) * i := calc
    i ^ p = i ^ (2 * e + 1) := congrArg (fun t : ℕ => i ^ t) hExp
    _ = _ := by rw [pow_succ, pow_mul, hi, ← QuadraticAlgebra.C_pow]
  have hz : z = (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, QuadraticAlgebra.C]
  have hf : z ^ p = (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i ^ p := calc
    _ = ((QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i) ^ p :=
      congrArg (fun u : Q => u ^ p) hz
    _ = _ := by
      rw [add_pow_char, mul_pow, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow,
        ZMod.pow_card, ZMod.pow_card]
  rcases sq_eq_one_iff.mp hCoeff with h | h
  · left
    rw [hf, hiFrob, h, QuadraticAlgebra.C_one, one_mul, ← hz]
  · right
    have hiNeg : i ^ p = -i := by
      rw [hiFrob, h, QuadraticAlgebra.C_neg, QuadraticAlgebra.C_one, neg_mul, one_mul]
    rw [hf, hiNeg]
    apply QuadraticAlgebra.ext <;> simp [Q, i, quadraticConjugate, QuadraticAlgebra.C]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- A common norm-one witness puts its entire order on one side of p. -/
private theorem quadraticOrderSigns {N p d m : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hp : p.Prime) (hpN : p ∣ N) (hpodd : p % 2 = 1)
    (hd : Nat.Coprime d N) (hm : 0 < m)
    (factors : List PrimeFactor) (hfac : (factorValues factors).prod = m)
    (hnorm : x * quadraticConjugate x = 1) (hall : npowBinRec m x = 1)
    (hcop : ∀ r ∈ factorValues factors, Nat.Coprime (npowBinRec (m / r) x).im.val N) :
    m ∣ p - 1 ∨ m ∣ p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := quadraticReduce (d := d) hpN
  let y := f x
  have hy : y ^ m = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one, y] using congrArg f hall
  have hprod : y * quadraticConjugate y = 1 := by
    simpa only [map_mul, map_one, f, y, quadraticReduce_conjugate] using congrArg f hnorm
  have horder : orderOf y = m := by
    apply orderOf_eq_of_pow_and_pow_div_prime hm hy
    intro r hr hdiv hz
    have hmem := prime_mem_factors hr factors (hfac.symm ▸ hdiv)
    apply castNeZeroOfCoprime hp hpN (hcop r hmem)
    have hcoord : (f (npowBinRec (m / r) x)).im =
        ((npowBinRec (m / r) x).im.val : ZMod p) :=
      zmodReduce_val hpN _
    rw [← hcoord, binaryPower_eq, map_pow, show f x = y from rfl, hz, QuadraticAlgebra.im_one]
  rw [← horder]
  rcases quadraticFrobeniusSigns hpodd (castNeZeroOfCoprime hp hpN hd) y with hf | hf
  · left
    apply orderOf_dvd_of_pow_eq_one
    calc
      y ^ (p - 1) = y ^ (p - 1) * (y * quadraticConjugate y) := by rw [hprod, mul_one]
      _ = y ^ p * quadraticConjugate y := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos]
      _ = 1 := by rw [hf, hprod]
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, hf, mul_comm, hprod]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2 : Nat.Prime 2 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3 : Nat.Prime 3 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7 : Nat.Prime 7 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime151 : Nat.Prime 151 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime271 : Nat.Prime 271 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime401 : Nat.Prime 401 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime433 : Nat.Prime 433 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime523 : Nat.Prime 523 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1277 : Nat.Prime 1277 :=
  primeOfLucas 1277 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1733 : Nat.Prime 1733 :=
  primeOfLucas 1733 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨433, prime433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2711 : Nat.Prime 2711 :=
  primeOfLucas 2711 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨271, prime271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4813 : Nat.Prime 4813 :=
  primeOfLucas 4813 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨401, prime401⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5197 : Nat.Prime 5197 :=
  primeOfLucas 5197 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨433, prime433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime31177 : Nat.Prime 31177 :=
  primeOfLucas 31177 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨433, prime433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime64793 : Nat.Prime 64793 :=
  primeOfLucas 64793 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime161873 : Nat.Prime 161873 :=
  primeOfLucas 161873 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨67, prime67⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime239017 : Nat.Prime 239017 :=
  primeOfLucas 239017 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨433, prime433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime186945139 : Nat.Prime 186945139 :=
  primeOfLucas 186945139 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨1277, prime1277⟩, ⟨2711, prime2711⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime262063468403105021 : Nat.Prime 262063468403105021 :=
  primeOfLucas 262063468403105021 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨433, prime433⟩, ⟨161873, prime161873⟩, ⟨186945139, prime186945139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def known866 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨1733, prime1733⟩, ⟨5197, prime5197⟩, ⟨31177, prime31177⟩, ⟨239017, prime239017⟩, ⟨262063468403105021, prime262063468403105021⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactorA866 : ℕ :=
  2271687140040362425129315704815311729266645866088365032310978935286770440549801619604590786566296492897

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactorB866 : ℕ :=
  2462843654525988669239501269502065212007715024348408715241952545162751012208749156397095709314494853176239820644242950333121

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def scalarA866 : ZMod cofactorA866 :=
  252658269842516096306123311209304659859828358209284467266233536724344414226670571241379320268815342745

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def scalarB866 : ZMod cofactorB866 :=
  1971210561670573178280958868356771371461705763880054208419585694127604265238710006800367699461807166356280223702685558142121

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadraticA866 : QuadraticAlgebra (ZMod cofactorA866) 3 0 :=
  ⟨2007606118204796627542773715142672699014301438558958537756405201713216410238938524694819162465325155993,
   967178495515517566745047976527748429387023086975374356378814932958750938399662936117100448072324583674⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Use the nonsquare residue of a product with a known multiplier. -/
private theorem rejectProductResidue {r s a p q n : ℕ} (hr : r.Prime) (hodd : r % 2 = 1)
    (hmod : p ≡ a [MOD r]) (hres : a * q ≡ s + 4 [MOD r])
    (hreject : eulerRejects r s) (he : p * q = 4 + n ^ 2) : False :=
  nonSquareFromEuler hr hodd hreject
    (squareResidue he ((hmod.mul (Nat.ModEq.refl q)).trans hres))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactorA866_modEight {p : ℕ} (hp : p.Prime) (h : p ∣ cofactorA866) :
    p % 8 = 1 := by
  have hd : 8 ∣ p - 1 :=
    scalarOrderDivides scalarA866 (by decide +kernel) hp h (by decide)
      [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩] (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  have hpos := hp.pos
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactorB866_order {p : ℕ} (hp : p.Prime) (h : p ∣ cofactorB866) :
    6760 ∣ p - 1 :=
  scalarOrderDivides scalarB866 (by decide +kernel) hp h (by decide)
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactorA866_order {p : ℕ} (hp : p.Prime) (h : p ∣ cofactorA866) :
    163096874807 ∣ p - 1 ∨ 163096874807 ∣ p + 1 := by
  have h8 := cofactorA866_modEight hp h
  exact quadraticOrderSigns (d := 3) quadraticA866
    (by decide +kernel) hp h (by omega) (by decide +kernel) (by decide)
    [⟨523, prime523⟩, ⟨4813, prime4813⟩, ⟨64793, prime64793⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactor866_modEight {p : ℕ} (hp : p.Prime)
    (h : p ∣ cofactorA866 ∨ p ∣ cofactorB866) : p % 8 = 1 := by
  rcases h with h | h
  · exact cofactorA866_modEight hp h
  · have hd : 8 ∣ p - 1 := (by decide : 8 ∣ 6760).trans (cofactorB866_order hp h)
    have hpos := hp.pos
    omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem excludeCofactorA866 {p q n : ℕ} (hp : p.Prime) (h : p ∣ cofactorA866)
    (hq : q = 1733 ∨ q = 5197 ∨ q = 262063468403105021)
    (he : p * q = 4 + n ^ 2) : False := by
  rcases cofactorA866_order hp h with hminus | hplus
  · rcases hq with rfl | rfl | rfl
    · exact rejectProductResidue (s := 1729) prime64793 (by decide)
        (modEqOfDvdPred hp.pos ((by decide : 64793 ∣ 163096874807).trans hminus))
        (by decide) (by decide +kernel) he
    · exact rejectProductResidue (s := 380) prime4813 (by decide)
        (modEqOfDvdPred hp.pos ((by decide : 4813 ∣ 163096874807).trans hminus))
        (by decide) (by decide +kernel) he
    · exact rejectProductResidue (s := 232) prime523 (by decide)
        (modEqOfDvdPred hp.pos ((by decide : 523 ∣ 163096874807).trans hminus))
        (by decide) (by decide +kernel) he
  · rcases hq with rfl | rfl | rfl
    · exact rejectProductResidue (s := 355) prime523 (by decide)
        (modEqOfDvdSucc (by decide) ((by decide : 523 ∣ 163096874807).trans hplus))
        (by decide) (by decide +kernel) he
    · exact rejectProductResidue (s := 4425) prime4813 (by decide)
        (modEqOfDvdSucc (by decide) ((by decide : 4813 ∣ 163096874807).trans hplus))
        (by decide) (by decide +kernel) he
    · exact rejectProductResidue (s := 283) prime523 (by decide)
        (modEqOfDvdSucc (by decide) ((by decide : 523 ∣ 163096874807).trans hplus))
        (by decide) (by decide +kernel) he

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem excludeCofactorB866 {p q n : ℕ} (hp : p.Prime) (h : p ∣ cofactorB866)
    (hq : q = 1733 ∨ q = 5197 ∨ q = 262063468403105021)
    (he : p * q = 4 + n ^ 2) : False := by
  have hord := cofactorB866_order hp h
  rcases hq with rfl | rfl | rfl
  · have hp169 := modEqOfDvdPred hp.pos ((by decide : 169 ∣ 6760).trans hord)
    have hres := hp169.mul (Nat.ModEq.refl 1733)
    rw [he, one_mul] at hres
    have hn : 4 + (n % 169) ^ 2 ≡ 4 + n ^ 2 [MOD 169] :=
      (Nat.ModEq.refl 4).add ((Nat.mod_modEq n 169).pow 2)
    have reject : ∀ v : Fin 169, ¬ (4 + v.val ^ 2 ≡ 1733 [MOD 169]) := by decide +kernel
    exact reject ⟨n % 169, Nat.mod_lt _ (by decide)⟩ (hn.trans hres)
  · exact rejectProductResidue (s := 3) prime5 (by decide)
      (modEqOfDvdPred hp.pos ((by decide : 5 ∣ 6760).trans hord))
      (by decide) (by decide +kernel) he
  · exact rejectProductResidue (s := 2) prime5 (by decide)
      (modEqOfDvdPred hp.pos ((by decide : 5 ∣ 6760).trans hord))
      (by decide) (by decide +kernel) he

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem classify866 {p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 866 + 1) :
    p ∈ factorValues known866 ∨ (p ∣ cofactorA866 ∨ p ∣ cofactorB866) := by
  have hfac : 2 ^ 866 + 1 = (factorValues known866).prod * (cofactorA866 * cofactorB866) := by
    decide +kernel
  rw [hfac, hp.dvd_mul, hp.dvd_mul] at h
  exact h.imp (prime_mem_factors hp known866) id

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem excludeMixed866 {p q n : ℕ} (hp : p.Prime)
    (hd : p ∣ cofactorA866 ∨ p ∣ cofactorB866)
    (hqbig : 73 < q) (hq : q ∈ factorValues known866) (hn : n % 2 = 1)
    (he : p * q = 4 + n ^ 2) : False := by
  have hp8 := cofactor866_modEight hp hd
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rw [Nat.mul_mod, hp8, one_mul, Nat.mod_mod] at h8
  have checked : ∀ t ∈ factorValues known866, 73 < t → t % 8 = 5 →
      t = 1733 ∨ t = 5197 ∨ t = 262063468403105021 := by decide +kernel
  have partner := checked q hq hqbig h8
  rcases hd with ha | hb
  · exact excludeCofactorA866 hp ha partner he
  · exact excludeCofactorB866 hp hb partner he

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The half-gcd divisor case at 866 is excluded by modular orders and square tests. -/
theorem no_divisor_search_pair_866 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ 866 + 1) (hqk : q ∣ 2 ^ 866 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 866 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have hqbig : 73 < q := by omega
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rcases classify866 hp hpk with ha | ha <;> rcases classify866 hq hqk with hb | hb
  · have checked : ∀ a ∈ factorValues known866, ∀ b ∈ factorValues known866,
        73 < a → a ≤ b → 866 ∣ Nat.gcd ((a - 1) / 2) ((b - 1) / 2) →
          (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by decide +kernel
    have hno := checked p ha q hb hpbig hpq hg h8
    rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
    exact hno rfl
  · exact excludeMixed866 hq hb hpbig ha hn (by simpa only [Nat.mul_comm] using he)
  · exact excludeMixed866 hp ha hqbig hb hn he
  · rw [Nat.mul_mod, cofactor866_modEight hp ha, cofactor866_modEight hq hb] at h8
    omega

end Range3.At866

namespace Range3.At878

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem oddSquareAddFour (n : ℕ) (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hn
  interval_cases hrem : n % 8 <;> simp_all

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeModFour {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ 4 + n ^ 2) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have twoNe : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hdiv)
  have hzero := (ZMod.natCast_eq_zero_iff (4 + n ^ 2) p).mpr hd
  push_cast at hzero
  have hneg : (n : ZMod p) ^ 2 = -(2 : ZMod p) ^ 2 := by linear_combination hzero
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' twoNe hneg
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Modular restrictions shared by the cofactor bound and the finite divisor check. -/
private theorem divisor_search_constraints {k p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) :
    k % 4 = 2 ∧ 2 * k ∣ n ^ 2 + 3 := by
  have hqp4 := primeModFour hp (by omega) (he ▸ dvd_mul_right p q)
  have hqq4 := primeModFour hq (by omega) (he ▸ dvd_mul_left q p)
  have prod8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hpd : k ∣ (p - 1) / 2 := hg ▸ Nat.gcd_dvd_left _ _
  have hqd : k ∣ (q - 1) / 2 := hg ▸ Nat.gcd_dvd_right _ _
  have hkEven : 2 ∣ k := hg ▸ Nat.dvd_gcd (by omega) (by omega)
  have hkNotFour : ¬ 4 ∣ k := by
    intro h
    have hpdiv := h.trans hpd
    have hqdiv := h.trans hqd
    have hpOne : p % 8 = 1 := by omega
    have hqOne : q % 8 = 1 := by omega
    have hab : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hpOne, hqOne]
    omega
  have hkp : 2 * k ∣ p - 1 := by
    obtain ⟨w, hw⟩ := hpd
    refine ⟨w, ?_⟩
    have hexact : p - 1 = 2 * ((p - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hkq : 2 * k ∣ q - 1 := by
    obtain ⟨w, hw⟩ := hqd
    refine ⟨w, ?_⟩
    have hexact : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hpmod : 1 ≡ p [MOD 2 * k] := (Nat.modEq_iff_dvd' hp.pos).2 hkp
  have hqmod : 1 ≡ q [MOD 2 * k] := (Nat.modEq_iff_dvd' hq.pos).2 hkq
  have hmod : 1 ≡ 4 + n ^ 2 [MOD 2 * k] := by
    simpa only [one_mul, he] using hpmod.mul hqmod
  have hdiv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4 + n ^ 2)).1 hmod
  exact ⟨by omega, by simpa only [show 4 + n ^ 2 - 1 = n ^ 2 + 3 by omega] using hdiv⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private abbrev PrimeFactor := {p : ℕ // p.Prime}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def factorValues (factors : List PrimeFactor) : List ℕ :=
  factors.map Subtype.val

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def eulerRejects (r s : ℕ) : Prop :=
  let residue := npowBinRec ((r - 1) / 2) (s : ZMod r)
  residue ≠ 0 ∧ residue ≠ 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (r s : ℕ) : Decidable (eulerRejects r s) := by
  unfold eulerRejects
  infer_instance

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem incompatibleResidue {r k n : ℕ} (hr : 0 < r)
    (hdiv : r ∣ 2 * k) (hn : 2 * k ∣ n ^ 2 + 3)
    (hno : ∀ a : Fin r, (a.val ^ 2 + 3) % r ≠ 0) : False := by
  have heq : ((n % r) ^ 2 + 3) % r = (n ^ 2 + 3) % r :=
    ((Nat.mod_modEq n r).pow 2).add_right 3
  exact hno ⟨n % r, Nat.mod_lt _ hr⟩ (heq.trans (Nat.mod_eq_zero_of_dvd (hdiv.trans hn)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem castNeZeroOfCoprime {N p a : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (ha : Nat.Coprime a N) : (a : ZMod p) ≠ 0 := by
  intro h
  have hdiv := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).1 h) hpN
  rw [ha.gcd_eq_one] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def mapQuadratic {R S : Type*} [CommRing R] [CommRing S] {d : R} {d' : S}
    (f : R →+* S) (h : f d = d') :
    QuadraticAlgebra R d 0 →+* QuadraticAlgebra S d' 0 where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero]
  map_zero' := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        map_add, map_mul, h, zero_mul, add_zero]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadraticReduce {N p d : ℕ} (h : p ∣ N) :
    QuadraticAlgebra (ZMod N) (d : ZMod N) 0 →+*
      QuadraticAlgebra (ZMod p) (d : ZMod p) 0 :=
  mapQuadratic (ZMod.castHom h (ZMod p)) (map_natCast _ d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdPred {p r : ℕ} (hp : 1 ≤ p) (hr : r ∣ p - 1) :
    p ≡ 1 [MOD r] :=
  ((Nat.modEq_iff_dvd' hp).2 hr).symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdSucc {p r : ℕ} (hr : 1 ≤ r) (hd : r ∣ p + 1) :
    p ≡ r - 1 [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hr]
  simp [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareResidue {r p q n z : ℕ} (he : p * q = 4 + n ^ 2)
    (h : p * q ≡ z + 4 [MOD r]) : n ^ 2 ≡ z [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 4
  simpa only [Nat.add_comm (n ^ 2) 4, ← he] using h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem zmodReduce_val {N p : ℕ} [NeZero N] (h : p ∣ N) (x : ZMod N) :
    ZMod.castHom h (ZMod p) x = (x.val : ZMod p) := by
  rw [← map_natCast (ZMod.castHom h (ZMod p)) x.val, ZMod.natCast_zmod_val]

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem gcdObstruction {k p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q)
    (hg : Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k)
    (hpd : r ∣ p - 1) (hqd : r ∣ q - 1) (hr : ¬ r ∣ 2 * k) : False := by
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
  have hgp : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hgq : q - 1 = 2 * ((q - 1) / 2) := by omega
  have hd := Nat.dvd_gcd hpd hqd
  rw [hgp, hgq, Nat.gcd_mul_left, hg] at hd
  exact hr hd

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticFrobeniusFixed {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hodd : p % 2 = 1) (hcoeff : d ^ ((p - 1) / 2) = 1)
    (z : QuadraticAlgebra (ZMod p) d 0) : z ^ p = z := by
  let Q := QuadraticAlgebra (ZMod p) d 0
  let : CharP Q p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let i : Q := ⟨0, 1⟩
  have hi : i ^ 2 = (QuadraticAlgebra.C d : Q) := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, pow_two, QuadraticAlgebra.C]
  have hExp : p = 2 * ((p - 1) / 2) + 1 := by omega
  have hiFrob : i ^ p = i := calc
    _ = i ^ (2 * ((p - 1) / 2) + 1) := congrArg (fun t : ℕ => i ^ t) hExp
    _ = _ := by
      rw [pow_succ, pow_mul, hi, ← QuadraticAlgebra.C_pow, hcoeff,
        QuadraticAlgebra.C_one, one_mul]
  have hz : z = (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, QuadraticAlgebra.C]
  calc
    _ = ((QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i) ^ p :=
      congrArg (fun u : Q => u ^ p) hz
    _ = _ := by
      rw [add_pow_char, mul_pow, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow,
        ZMod.pow_card, ZMod.pow_card, hiFrob, ← hz]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticPrimeOrderDividesPred {N p d r : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hp : p.Prime) (hpN : p ∣ N) (hodd : p % 2 = 1) (hr : r.Prime)
    (hcoeff : (d : ZMod p) ^ ((p - 1) / 2) = 1)
    (hall : npowBinRec r x = 1) (hc : Nat.Coprime x.im.val N) : r ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := quadraticReduce (d := d) hpN
  let y := f x
  have hy : y ^ r = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one, y] using congrArg f hall
  have hne : y ≠ 1 := by
    intro h
    apply castNeZeroOfCoprime hp hpN hc
    have hcoord : y.im = (x.im.val : ZMod p) := zmodReduce_val hpN _
    rw [← hcoord, h, QuadraticAlgebra.im_one]
  have hord : orderOf y = r := by
    apply orderOf_eq_of_pow_and_pow_div_prime hr.pos hy
    intro s hs hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq hs hr).1 hdiv
    simpa only [heq, Nat.div_self hr.pos, pow_one] using hne
  have hf := quadraticFrobeniusFixed hodd hcoeff y
  have hinv : y * y ^ (r - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hr.pos, hy]
  rw [← hord]
  apply orderOf_dvd_of_pow_eq_one
  calc
    y ^ (p - 1) = y ^ (p - 1) * (y * y ^ (r - 1)) := by rw [hinv, mul_one]
    _ = y ^ p * y ^ (r - 1) := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos]
    _ = 1 := by rw [hf, hinv]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2 : Nat.Prime 2 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3 : Nat.Prime 3 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7 : Nat.Prime 7 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime37 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime47 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime79 : Nat.Prime 79 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime101 : Nat.Prime 101 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime103 : Nat.Prime 103 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime127 : Nat.Prime 127 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime157 : Nat.Prime 157 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime173 : Nat.Prime 173 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime181 : Nat.Prime 181 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime197 : Nat.Prime 197 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime251 : Nat.Prime 251 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime271 : Nat.Prime 271 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime331 : Nat.Prime 331 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime373 : Nat.Prime 373 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime389 : Nat.Prime 389 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime439 : Nat.Prime 439 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime443 : Nat.Prime 443 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime587 : Nat.Prime 587 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime617 : Nat.Prime 617 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime653 : Nat.Prime 653 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime757 : Nat.Prime 757 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime941 : Nat.Prime 941 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1291 : Nat.Prime 1291 :=
  primeOfLucas 1291 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1307 : Nat.Prime 1307 :=
  primeOfLucas 1307 2
    [⟨2, prime2⟩, ⟨653, prime653⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1621 : Nat.Prime 1621 :=
  primeOfLucas 1621 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1987 : Nat.Prime 1987 :=
  primeOfLucas 1987 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨331, prime331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2843 : Nat.Prime 2843 :=
  primeOfLucas 2843 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3037 : Nat.Prime 3037 :=
  primeOfLucas 3037 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3137 : Nat.Prime 3137 :=
  primeOfLucas 3137 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3221 : Nat.Prime 3221 :=
  primeOfLucas 3221 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3259 : Nat.Prime 3259 :=
  primeOfLucas 3259 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4937 : Nat.Prime 4937 :=
  primeOfLucas 4937 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨617, prime617⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5021 : Nat.Prime 5021 :=
  primeOfLucas 5021 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨251, prime251⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5647 : Nat.Prime 5647 :=
  primeOfLucas 5647 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨941, prime941⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11939 : Nat.Prime 11939 :=
  primeOfLucas 11939 2
    [⟨2, prime2⟩, ⟨47, prime47⟩, ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13037 : Nat.Prime 13037 :=
  primeOfLucas 13037 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3259, prime3259⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime18169 : Nat.Prime 18169 :=
  primeOfLucas 18169 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨757, prime757⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime18223 : Nat.Prime 18223 :=
  primeOfLucas 18223 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3037, prime3037⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime24809 : Nat.Prime 24809 :=
  primeOfLucas 24809 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨443, prime443⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime41549 : Nat.Prime 41549 :=
  primeOfLucas 41549 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨17, prime17⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime72893 : Nat.Prime 72893 :=
  primeOfLucas 72893 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨18223, prime18223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime90353 : Nat.Prime 90353 :=
  primeOfLucas 90353 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5647, prime5647⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime92383 : Nat.Prime 92383 :=
  primeOfLucas 92383 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨89, prime89⟩, ⟨173, prime173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime94111 : Nat.Prime 94111 :=
  primeOfLucas 94111 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨3137, prime3137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime112403 : Nat.Prime 112403 :=
  primeOfLucas 112403 2
    [⟨2, prime2⟩, ⟨43, prime43⟩, ⟨1307, prime1307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime122323 : Nat.Prime 122323 :=
  primeOfLucas 122323 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨29, prime29⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime182519 : Nat.Prime 182519 :=
  primeOfLucas 182519 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨13037, prime13037⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime279131 : Nat.Prime 279131 :=
  primeOfLucas 279131 6
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨103, prime103⟩, ⟨271, prime271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime382271 : Nat.Prime 382271 :=
  primeOfLucas 382271 13
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨43, prime43⟩, ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime695377 : Nat.Prime 695377 :=
  primeOfLucas 695377 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨439, prime439⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3700843 : Nat.Prime 3700843 :=
  primeOfLucas 3700843 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨101, prime101⟩, ⟨197, prime197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9702247 : Nat.Prime 9702247 :=
  primeOfLucas 9702247 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨89, prime89⟩, ⟨18169, prime18169⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime155235953 : Nat.Prime 155235953 :=
  primeOfLucas 155235953 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨9702247, prime9702247⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime480391601 : Nat.Prime 480391601 :=
  primeOfLucas 480391601 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨92383, prime92383⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1359454451 : Nat.Prime 1359454451 :=
  primeOfLucas 1359454451 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨373, prime373⟩, ⟨72893, prime72893⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3596696359 : Nat.Prime 3596696359 :=
  primeOfLucas 3596696359 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨79, prime79⟩, ⟨157, prime157⟩, ⟨2843, prime2843⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime8388938279 : Nat.Prime 8388938279 :=
  primeOfLucas 8388938279 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨67, prime67⟩, ⟨182519, prime182519⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10156418549 : Nat.Prime 10156418549 :=
  primeOfLucas 10156418549 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨157, prime157⟩, ⟨3221, prime3221⟩, ⟨5021, prime5021⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime36162348491 : Nat.Prime 36162348491 :=
  primeOfLucas 36162348491 6
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨37, prime37⟩, ⟨47, prime47⟩, ⟨122323, prime122323⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime150554282629 : Nat.Prime 150554282629 :=
  primeOfLucas 150554282629 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨439, prime439⟩, ⟨757, prime757⟩, ⟨1987, prime1987⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2025091515497 : Nat.Prime 2025091515497 :=
  primeOfLucas 2025091515497 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨36162348491, prime36162348491⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime44210591644829 : Nat.Prime 44210591644829 :=
  primeOfLucas 44210591644829 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨439, prime439⟩, ⟨3596696359, prime3596696359⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime949348518725809 : Nat.Prime 949348518725809 :=
  primeOfLucas 949348518725809 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨1621, prime1621⟩, ⟨4937, prime4937⟩, ⟨11939, prime11939⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime51029482788016543 : Nat.Prime 51029482788016543 :=
  primeOfLucas 51029482788016543 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨279131, prime279131⟩, ⟨10156418549, prime10156418549⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime893491554811898017 : Nat.Prime 893491554811898017 :=
  primeOfLucas 893491554811898017 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨37, prime37⟩, ⟨41549, prime41549⟩, ⟨155235953, prime155235953⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime184819450638039675781 : Nat.Prime 184819450638039675781 :=
  primeOfLucas 184819450638039675781 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨29, prime29⟩, ⟨59, prime59⟩, ⟨127, prime127⟩, ⟨2025091515497, prime2025091515497⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1568971170249692917853 : Nat.Prime 1568971170249692917853 :=
  primeOfLucas 1568971170249692917853 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨439, prime439⟩, ⟨893491554811898017, prime893491554811898017⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3629778570814574724017301853 : Nat.Prime 3629778570814574724017301853 :=
  primeOfLucas 3629778570814574724017301853 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨439, prime439⟩, ⟨587, prime587⟩, ⟨112403, prime112403⟩, ⟨949348518725809, prime949348518725809⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime667939420704366317264748218998817585191 : Nat.Prime 667939420704366317264748218998817585191 :=
  primeOfLucas 667939420704366317264748218998817585191 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨389, prime389⟩, ⟨24809, prime24809⟩, ⟨94111, prime94111⟩, ⟨480391601, prime480391601⟩, ⟨51029482788016543, prime51029482788016543⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime27187150285995102227753931297087386696228777572312655423097754219006539355466577665441 : Nat.Prime 27187150285995102227753931297087386696228777572312655423097754219006539355466577665441 :=
  primeOfLucas 27187150285995102227753931297087386696228777572312655423097754219006539355466577665441 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨439, prime439⟩, ⟨1291, prime1291⟩, ⟨90353, prime90353⟩, ⟨382271, prime382271⟩, ⟨3700843, prime3700843⟩, ⟨184819450638039675781, prime184819450638039675781⟩, ⟨667939420704366317264748218998817585191, prime667939420704366317264748218998817585191⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def known878 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨695377, prime695377⟩, ⟨150554282629, prime150554282629⟩, ⟨44210591644829, prime44210591644829⟩, ⟨1568971170249692917853, prime1568971170249692917853⟩, ⟨3629778570814574724017301853, prime3629778570814574724017301853⟩, ⟨27187150285995102227753931297087386696228777572312655423097754219006539355466577665441, prime27187150285995102227753931297087386696228777572312655423097754219006539355466577665441⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactor878 : ℕ :=
  562428917603422426410519249158018509055198515761927106454643936887015984608067863534177571963311973

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def scalar878 : ZMod cofactor878 :=
  101209530441156936368132039596117921531324169103537210669299708709433286266233766937857581405617458

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadratic878 : QuadraticAlgebra (ZMod cofactor878) 2 0 :=
  ⟨313710391269062399173906253449706403564729351809793542288305177642853065150451777879988787197114292,
   497588488076841946457732875598274542380550396888098554000985636428621159756431929412719182634175580⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactorOrder878 {p : ℕ} (hp : p.Prime) (hpD : p ∣ cofactor878) :
    58722567953 ∣ p - 1 :=
  scalarOrderDivides scalar878 (by decide +kernel) hp hpD (by decide)
    [⟨7, prime7⟩, ⟨8388938279, prime8388938279⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactorQuadraticOrder878 {p : ℕ} (hp : p.Prime) (hpD : p ∣ cofactor878)
    (hp8 : p % 8 = 1) : 1359454451 ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by omega
  have hne : (2 : ZMod p) ≠ 0 :=
    castNeZeroOfCoprime (a := 2) hp hpD (by decide +kernel)
  have hsq := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).2 (Or.inl hp8)
  have hcoeff : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [show (p - 1) / 2 = p / 2 by omega]
    exact (ZMod.euler_criterion p hne).1 hsq
  exact quadraticPrimeOrderDividesPred (d := 2) quadratic878 (by decide +kernel)
    hp hpD hodd prime1359454451 hcoeff (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rejectMixed878 {p q n : ℕ} (hp : p.Prime) (hpD : p ∣ cofactor878)
    (hqbig : 73 < q) (hq : q ∈ factorValues known878) (hn : n % 2 = 1)
    (he : p * q = 4 + n ^ 2) : False := by
  have horder := cofactorOrder878 hp hpD
  have hres (r : ℕ) (hr : r ∣ p - 1) : n ^ 2 ≡ q - 4 [MOD r] := by
    apply squareResidue he
    simpa only [one_mul, Nat.sub_add_cancel (by omega : 4 ≤ q)] using
      (modEqOfDvdPred hp.pos hr).mul (Nat.ModEq.refl q)
  have checked : ∀ t ∈ factorValues known878, 73 < t →
      eulerRejects 7 (t - 4) ∨ eulerRejects 8388938279 (t - 4) ∨
      t = 1568971170249692917853 := by decide +kernel
  rcases checked q hq hqbig with h7 | h8388 | rfl
  · exact nonSquareFromEuler prime7 (by decide) h7
      (hres 7 ((by decide : 7 ∣ 58722567953).trans horder))
  · exact nonSquareFromEuler prime8388938279 (by decide) h8388
      (hres 8388938279 ((by decide : 8388938279 ∣ 58722567953).trans horder))
  · have h8 : (p * 1568971170249692917853) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
    rw [Nat.mul_mod, show (1568971170249692917853 : ℕ) % 8 = 5 by decide] at h8
    have hlt := Nat.mod_lt p (by decide : 0 < 8)
    have hp8 : p % 8 = 1 := by omega
    exact nonSquareFromEuler prime1359454451 (by decide) (by decide +kernel)
      (hres 1359454451 (cofactorQuadraticOrder878 hp hpD hp8))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem classify878 {p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 878 + 1) :
    p ∈ factorValues known878 ∨ p ∣ cofactor878 := by
  have hfac : 2 ^ 878 + 1 = (factorValues known878).prod * cofactor878 := by decide +kernel
  rw [hfac, hp.dvd_mul] at h
  exact h.imp (prime_mem_factors hp known878) id

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The MO 239499 half-gcd divisor case cannot occur at 878. -/
theorem no_divisor_search_pair_878 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ 878 + 1) (hqk : q ∣ 2 ^ 878 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 878 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have hqbig : 73 < q := by omega
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rcases classify878 hp hpk with ha | ha <;> rcases classify878 hq hqk with hb | hb
  · have checked : ∀ a ∈ factorValues known878, ∀ b ∈ factorValues known878,
        73 < a → a ≤ b → 878 ∣ Nat.gcd ((a - 1) / 2) ((b - 1) / 2) →
          (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by decide +kernel
    have hno := checked p ha q hb hpbig hpq hg h8
    rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
    exact hno rfl
  · exact rejectMixed878 hq hb hpbig ha hn (by simpa only [Nat.mul_comm] using he)
  · exact rejectMixed878 hp ha hqbig hb hn he
  · have hr : 8388938279 ∣ 58722567953 := by decide +kernel
    have hpR := modEqOfDvdPred hp.pos (hr.trans (cofactorOrder878 hp ha))
    have hqR := modEqOfDvdPred hq.pos (hr.trans (cofactorOrder878 hq hb))
    have hres : p * q ≡ 8388938276 + 4 [MOD 8388938279] :=
      (hpR.mul hqR).trans (by decide +kernel)
    exact nonSquareFromEuler prime8388938279 (by decide) (by decide +kernel)
      (squareResidue he hres)

end Range3.At878

namespace Range3.At914

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem oddSquareAddFour (n : ℕ) (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hn
  interval_cases hrem : n % 8 <;> simp_all

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeModFour {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ 4 + n ^ 2) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have twoNe : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hdiv)
  have hzero := (ZMod.natCast_eq_zero_iff (4 + n ^ 2) p).mpr hd
  push_cast at hzero
  have hneg : (n : ZMod p) ^ 2 = -(2 : ZMod p) ^ 2 := by linear_combination hzero
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' twoNe hneg
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Modular restrictions shared by the cofactor bound and the finite divisor check. -/
private theorem divisor_search_constraints {k p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) :
    k % 4 = 2 ∧ 2 * k ∣ n ^ 2 + 3 := by
  have hqp4 := primeModFour hp (by omega) (he ▸ dvd_mul_right p q)
  have hqq4 := primeModFour hq (by omega) (he ▸ dvd_mul_left q p)
  have prod8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hpd : k ∣ (p - 1) / 2 := hg ▸ Nat.gcd_dvd_left _ _
  have hqd : k ∣ (q - 1) / 2 := hg ▸ Nat.gcd_dvd_right _ _
  have hkEven : 2 ∣ k := hg ▸ Nat.dvd_gcd (by omega) (by omega)
  have hkNotFour : ¬ 4 ∣ k := by
    intro h
    have hpdiv := h.trans hpd
    have hqdiv := h.trans hqd
    have hpOne : p % 8 = 1 := by omega
    have hqOne : q % 8 = 1 := by omega
    have hab : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hpOne, hqOne]
    omega
  have hkp : 2 * k ∣ p - 1 := by
    obtain ⟨w, hw⟩ := hpd
    refine ⟨w, ?_⟩
    have hexact : p - 1 = 2 * ((p - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hkq : 2 * k ∣ q - 1 := by
    obtain ⟨w, hw⟩ := hqd
    refine ⟨w, ?_⟩
    have hexact : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hpmod : 1 ≡ p [MOD 2 * k] := (Nat.modEq_iff_dvd' hp.pos).2 hkp
  have hqmod : 1 ≡ q [MOD 2 * k] := (Nat.modEq_iff_dvd' hq.pos).2 hkq
  have hmod : 1 ≡ 4 + n ^ 2 [MOD 2 * k] := by
    simpa only [one_mul, he] using hpmod.mul hqmod
  have hdiv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4 + n ^ 2)).1 hmod
  exact ⟨by omega, by simpa only [show 4 + n ^ 2 - 1 = n ^ 2 + 3 by omega] using hdiv⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private abbrev PrimeFactor := {p : ℕ // p.Prime}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def factorValues (factors : List PrimeFactor) : List ℕ :=
  factors.map Subtype.val

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def eulerRejects (r s : ℕ) : Prop :=
  let residue := npowBinRec ((r - 1) / 2) (s : ZMod r)
  residue ≠ 0 ∧ residue ≠ 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (r s : ℕ) : Decidable (eulerRejects r s) := by
  unfold eulerRejects
  infer_instance

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem incompatibleResidue {r k n : ℕ} (hr : 0 < r)
    (hdiv : r ∣ 2 * k) (hn : 2 * k ∣ n ^ 2 + 3)
    (hno : ∀ a : Fin r, (a.val ^ 2 + 3) % r ≠ 0) : False := by
  have heq : ((n % r) ^ 2 + 3) % r = (n ^ 2 + 3) % r :=
    ((Nat.mod_modEq n r).pow 2).add_right 3
  exact hno ⟨n % r, Nat.mod_lt _ hr⟩ (heq.trans (Nat.mod_eq_zero_of_dvd (hdiv.trans hn)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeOfLargeDivisors {N B : ℕ} (hN : 1 < N) (hsize : N < B ^ 2)
    (hbound : ∀ p, p.Prime → p ∣ N → B ≤ p) : N.Prime := by
  by_contra hn
  have hmin := Nat.minFac_sq_le_self (by omega : 0 < N) hn
  have hle := hbound N.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd N)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hle 2).trans hmin)) hsize

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeOfLargeTwoPower {N j e a : ℕ}
    (hN : 1 < N) (hodd : N % 2 = 1) (hsize : N < (2 ^ (j + 1)) ^ 2)
    (hhalf : npowBinRec (e * 2 ^ j) (a : ZMod N) = -1) : N.Prime := by
  apply primeOfLargeDivisors hN hsize
  intro p hp hpN
  have hpTwo : 2 ≤ p := hp.two_le
  let : Fact p.Prime := ⟨hp⟩
  let y : ZMod p := (a : ZMod p) ^ e
  have hyHalf : y ^ (2 ^ j) = -1 := by
    simpa only [y, ← pow_mul, binaryPower_eq, map_pow, map_natCast, map_neg, map_one] using
      congrArg (ZMod.castHom hpN (ZMod p)) hhalf
  have hyFull : y ^ (2 ^ (j + 1)) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, hyHalf, neg_one_sq]
  have hneg : (-1 : ZMod p) ≠ 1 := by
    intro h
    have htwo : (2 : ZMod p) = 0 := calc
      _ = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := congrArg (fun t : ZMod p => t + 1) h.symm
      _ = 0 := neg_add_cancel 1
    have hpDvdTwo : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 htwo
    have heq : p = 2 := by
      have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hpDvdTwo
      omega
    have hNeven := Nat.mod_eq_zero_of_dvd (heq ▸ hpN)
    omega
  have horder : orderOf y = 2 ^ (j + 1) := by
    obtain ⟨i, hi, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
      (orderOf_dvd_of_pow_eq_one hyFull)
    have hir : ¬ i ≤ j := by
      intro hij
      have hDiv : orderOf y ∣ 2 ^ j := heq ▸ pow_dvd_pow 2 hij
      exact hneg (hyHalf.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hDiv))
    have : i = j + 1 := by omega
    simpa only [this] using heq
  have hnonzero : y ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))] at hyFull
    exact zero_ne_one hyFull
  have hdiv : 2 ^ (j + 1) ∣ p - 1 :=
    horder ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnonzero)
  have hle := Nat.le_of_dvd (by omega : 0 < p - 1) hdiv
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem castNeZeroOfCoprime {N p a : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (ha : Nat.Coprime a N) : (a : ZMod p) ≠ 0 := by
  intro h
  have hdiv := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).1 h) hpN
  rw [ha.gcd_eq_one] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdPred {p r : ℕ} (hp : 1 ≤ p) (hr : r ∣ p - 1) :
    p ≡ 1 [MOD r] :=
  ((Nat.modEq_iff_dvd' hp).2 hr).symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareResidue {r p q n z : ℕ} (he : p * q = 4 + n ^ 2)
    (h : p * q ≡ z + 4 [MOD r]) : n ^ 2 ≡ z [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 4
  simpa only [Nat.add_comm (n ^ 2) 4, ← he] using h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem zmodReduce_val {N p : ℕ} [NeZero N] (h : p ∣ N) (x : ZMod N) :
    ZMod.castHom h (ZMod p) x = (x.val : ZMod p) := by
  rw [← map_natCast (ZMod.castHom h (ZMod p)) x.val, ZMod.natCast_zmod_val]

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def rejectedPair (k : ℕ) (moduli : List ℕ) (p q : ℕ) : Prop :=
  73 < p → p ≤ q → k ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2) →
    (p * q) % 8 = 5 → ∃ r ∈ moduli, eulerRejects r (p * q - 4)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (k : ℕ) (moduli : List ℕ) (p q : ℕ) :
    Decidable (rejectedPair k moduli p q) := by
  unfold rejectedPair
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem excludeUsingEuler {k p q n : ℕ} (factors : List PrimeFactor) (moduli : List ℕ)
    (complete : (factorValues factors).prod = 2 ^ k + 1)
    (primeModuli : ∀ r ∈ moduli, r.Prime ∧ r % 2 = 1)
    (checked : ∀ p ∈ factorValues factors, ∀ q ∈ factorValues factors,
      rejectedPair k moduli p q)
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : k ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2))
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) : False := by
  rw [← complete] at hpk hqk
  have hpMem := prime_mem_factors hp factors hpk
  have hqMem := prime_mem_factors hq factors hqk
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  obtain ⟨r, hr, hreject⟩ := checked p hpMem q hqMem hpbig hpq hg h8
  obtain ⟨hprime, hodd⟩ := primeModuli r hr
  exact nonSquareFromEuler hprime hodd hreject (by
    rw [show p * q - 4 = n ^ 2 by omega])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2 : Nat.Prime 2 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3 : Nat.Prime 3 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7 : Nat.Prime 7 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime37 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime47 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime53 : Nat.Prime 53 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime61 : Nat.Prime 61 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime79 : Nat.Prime 79 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime97 : Nat.Prime 97 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime101 : Nat.Prime 101 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime103 : Nat.Prime 103 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime107 : Nat.Prime 107 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime109 : Nat.Prime 109 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime127 : Nat.Prime 127 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime131 : Nat.Prime 131 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime137 : Nat.Prime 137 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime149 : Nat.Prime 149 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime151 : Nat.Prime 151 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime199 : Nat.Prime 199 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime239 : Nat.Prime 239 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime271 : Nat.Prime 271 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime293 : Nat.Prime 293 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime307 : Nat.Prime 307 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime337 : Nat.Prime 337 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime373 : Nat.Prime 373 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime409 : Nat.Prime 409 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime449 : Nat.Prime 449 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime457 : Nat.Prime 457 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime463 : Nat.Prime 463 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime569 : Nat.Prime 569 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime577 : Nat.Prime 577 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime607 : Nat.Prime 607 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime743 : Nat.Prime 743 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime877 : Nat.Prime 877 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime883 : Nat.Prime 883 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1061 : Nat.Prime 1061 :=
  primeOfLucas 1061 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1091 : Nat.Prime 1091 :=
  primeOfLucas 1091 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1103 : Nat.Prime 1103 :=
  primeOfLucas 1103 5
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1229 : Nat.Prime 1229 :=
  primeOfLucas 1229 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨307, prime307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1231 : Nat.Prime 1231 :=
  primeOfLucas 1231 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1373 : Nat.Prime 1373 :=
  primeOfLucas 1373 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1747 : Nat.Prime 1747 :=
  primeOfLucas 1747 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1789 : Nat.Prime 1789 :=
  primeOfLucas 1789 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨149, prime149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1877 : Nat.Prime 1877 :=
  primeOfLucas 1877 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2239 : Nat.Prime 2239 :=
  primeOfLucas 2239 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨373, prime373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2441 : Nat.Prime 2441 :=
  primeOfLucas 2441 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2689 : Nat.Prime 2689 :=
  primeOfLucas 2689 19
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2719 : Nat.Prime 2719 :=
  primeOfLucas 2719 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3067 : Nat.Prime 3067 :=
  primeOfLucas 3067 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3299 : Nat.Prime 3299 :=
  primeOfLucas 3299 2
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3329 : Nat.Prime 3329 :=
  primeOfLucas 3329 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3571 : Nat.Prime 3571 :=
  primeOfLucas 3571 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3643 : Nat.Prime 3643 :=
  primeOfLucas 3643 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨607, prime607⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5657 : Nat.Prime 5657 :=
  primeOfLucas 5657 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6067 : Nat.Prime 6067 :=
  primeOfLucas 6067 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨337, prime337⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6451 : Nat.Prime 6451 :=
  primeOfLucas 6451 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7673 : Nat.Prime 7673 :=
  primeOfLucas 7673 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9109 : Nat.Prime 9109 :=
  primeOfLucas 9109 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9631 : Nat.Prime 9631 :=
  primeOfLucas 9631 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11093 : Nat.Prime 11093 :=
  primeOfLucas 11093 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨47, prime47⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime25439 : Nat.Prime 25439 :=
  primeOfLucas 25439 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨23, prime23⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime43853 : Nat.Prime 43853 :=
  primeOfLucas 43853 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨577, prime577⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime65287 : Nat.Prime 65287 :=
  primeOfLucas 65287 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime71293 : Nat.Prime 71293 :=
  primeOfLucas 71293 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨457, prime457⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime75109 : Nat.Prime 75109 :=
  primeOfLucas 75109 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨569, prime569⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime92077 : Nat.Prime 92077 :=
  primeOfLucas 92077 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7673, prime7673⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime106019 : Nat.Prime 106019 :=
  primeOfLucas 106019 2
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨61, prime61⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime111653 : Nat.Prime 111653 :=
  primeOfLucas 111653 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨103, prime103⟩, ⟨271, prime271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime165833 : Nat.Prime 165833 :=
  primeOfLucas 165833 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨1091, prime1091⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime214967 : Nat.Prime 214967 :=
  primeOfLucas 214967 5
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨5657, prime5657⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime222041 : Nat.Prime 222041 :=
  primeOfLucas 222041 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime362863 : Nat.Prime 362863 :=
  primeOfLucas 362863 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨1061, prime1061⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime450727 : Nat.Prime 450727 :=
  primeOfLucas 450727 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨43, prime43⟩, ⟨1747, prime1747⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime510683 : Nat.Prime 510683 :=
  primeOfLucas 510683 2
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨89, prime89⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime738977 : Nat.Prime 738977 :=
  primeOfLucas 738977 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨3299, prime3299⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1419679 : Nat.Prime 1419679 :=
  primeOfLucas 1419679 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨6067, prime6067⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1802909 : Nat.Prime 1802909 :=
  primeOfLucas 1802909 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨450727, prime450727⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6661231 : Nat.Prime 6661231 :=
  primeOfLucas 6661231 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨222041, prime222041⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7369099 : Nat.Prime 7369099 :=
  primeOfLucas 7369099 19
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨111653, prime111653⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7931137 : Nat.Prime 7931137 :=
  primeOfLucas 7931137 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨449, prime449⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime8627447 : Nat.Prime 8627447 :=
  primeOfLucas 8627447 5
    [⟨2, prime2⟩, ⟨53, prime53⟩, ⟨199, prime199⟩, ⟨409, prime409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime18384589 : Nat.Prime 18384589 :=
  primeOfLucas 18384589 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨510683, prime510683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23563237 : Nat.Prime 23563237 :=
  primeOfLucas 23563237 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨877, prime877⟩, ⟨2239, prime2239⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime42362629 : Nat.Prime 42362629 :=
  primeOfLucas 42362629 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime46475941 : Nat.Prime 46475941 :=
  primeOfLucas 46475941 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨239, prime239⟩, ⟨463, prime463⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime57046553 : Nat.Prime 57046553 :=
  primeOfLucas 57046553 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨43, prime43⟩, ⟨165833, prime165833⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime57461741 : Nat.Prime 57461741 :=
  primeOfLucas 57461741 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨37, prime37⟩, ⟨11093, prime11093⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime114923483 : Nat.Prime 114923483 :=
  primeOfLucas 114923483 2
    [⟨2, prime2⟩, ⟨57461741, prime57461741⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime160850603 : Nat.Prime 160850603 :=
  primeOfLucas 160850603 2
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨2689, prime2689⟩, ⟨2719, prime2719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1016703097 : Nat.Prime 1016703097 :=
  primeOfLucas 1016703097 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨42362629, prime42362629⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1348559743 : Nat.Prime 1348559743 :=
  primeOfLucas 1348559743 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2441, prime2441⟩, ⟨92077, prime92077⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime16694937341 : Nat.Prime 16694937341 :=
  primeOfLucas 16694937341 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨463, prime463⟩, ⟨1802909, prime1802909⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23292608657 : Nat.Prime 23292608657 :=
  primeOfLucas 23292608657 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨89, prime89⟩, ⟨373, prime373⟩, ⟨43853, prime43853⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime421345840459 : Nat.Prime 421345840459 :=
  primeOfLucas 421345840459 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1231, prime1231⟩, ⟨57046553, prime57046553⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime426491518463 : Nat.Prime 426491518463 :=
  primeOfLucas 426491518463 5
    [⟨2, prime2⟩, ⟨103, prime103⟩, ⟨9631, prime9631⟩, ⟨214967, prime214967⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime536573574587 : Nat.Prime 536573574587 :=
  primeOfLucas 536573574587 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨743, prime743⟩, ⟨7369099, prime7369099⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime549110904253 : Nat.Prime 549110904253 :=
  primeOfLucas 549110904253 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨131, prime131⟩, ⟨18384589, prime18384589⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10547461581281 : Nat.Prime 10547461581281 :=
  primeOfLucas 10547461581281 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨463, prime463⟩, ⟨3067, prime3067⟩, ⟨3571, prime3571⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime14502570731911 : Nat.Prime 14502570731911 :=
  primeOfLucas 14502570731911 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨127, prime127⟩, ⟨1877, prime1877⟩, ⟨75109, prime75109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime20328123935071 : Nat.Prime 20328123935071 :=
  primeOfLucas 20328123935071 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨1373, prime1373⟩, ⟨3643, prime3643⟩, ⟨6451, prime6451⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime27059992801861 : Nat.Prime 27059992801861 :=
  primeOfLucas 27059992801861 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨67, prime67⟩, ⟨9109, prime9109⟩, ⟨738977, prime738977⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime92273133899101 : Nat.Prime 92273133899101 :=
  primeOfLucas 92273133899101 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨463, prime463⟩, ⟨8627447, prime8627447⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime629785552867967 : Nat.Prime 629785552867967 :=
  primeOfLucas 629785552867967 5
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨1229, prime1229⟩, ⟨23292608657, prime23292608657⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3263089108439141 : Nat.Prime 3263089108439141 :=
  primeOfLucas 3263089108439141 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1419679, prime1419679⟩, ⟨114923483, prime114923483⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime169571626806830167 : Nat.Prime 169571626806830167 :=
  primeOfLucas 169571626806830167 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨107, prime107⟩, ⟨65287, prime65287⟩, ⟨1348559743, prime1348559743⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime180994500674494909151 : Nat.Prime 180994500674494909151 :=
  primeOfLucas 180994500674494909151 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨25439, prime25439⟩, ⟨20328123935071, prime20328123935071⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1768159966788716818367 : Nat.Prime 1768159966788716818367 :=
  primeOfLucas 1768159966788716818367 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨29, prime29⟩, ⟨7931137, prime7931137⟩, ⟨549110904253, prime549110904253⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime242119958550901823461310734391 : Nat.Prime 242119958550901823461310734391 :=
  primeOfLucas 242119958550901823461310734391 13
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨3329, prime3329⟩, ⟨106019, prime106019⟩, ⟨160850603, prime160850603⟩, ⟨426491518463, prime426491518463⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime165647507579206439029113385183729 : Nat.Prime 165647507579206439029113385183729 :=
  primeOfLucas 165647507579206439029113385183729 26
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨293, prime293⟩, ⟨6661231, prime6661231⟩, ⟨1768159966788716818367, prime1768159966788716818367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6196333979234679466021864314534473 : Nat.Prime 6196333979234679466021864314534473 :=
  primeOfLucas 6196333979234679466021864314534473 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨457, prime457⟩, ⟨242119958550901823461310734391, prime242119958550901823461310734391⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3844815826238691055385197298596714515071097181 : Nat.Prime 3844815826238691055385197298596714515071097181 :=
  primeOfLucas 3844815826238691055385197298596714515071097181 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨463, prime463⟩, ⟨883, prime883⟩, ⟨362863, prime362863⟩, ⟨23563237, prime23563237⟩, ⟨421345840459, prime421345840459⟩, ⟨14502570731911, prime14502570731911⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5845296257595668545524969937697507923682374822769 : Nat.Prime 5845296257595668545524969937697507923682374822769 :=
  primeOfLucas 5845296257595668545524969937697507923682374822769 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨29, prime29⟩, ⟨457, prime457⟩, ⟨1016703097, prime1016703097⟩, ⟨3263089108439141, prime3263089108439141⟩, ⟨169571626806830167, prime169571626806830167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime28823703291241135239378075616078003806433692452377 : Nat.Prime 28823703291241135239378075616078003806433692452377 :=
  primeOfLucas 28823703291241135239378075616078003806433692452377 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨457, prime457⟩, ⟨536573574587, prime536573574587⟩, ⟨27059992801861, prime27059992801861⟩, ⟨180994500674494909151, prime180994500674494909151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime381245244168307683916110189448251815510606591683179198413 : Nat.Prime 381245244168307683916110189448251815510606591683179198413 :=
  primeOfLucas 381245244168307683916110189448251815510606591683179198413 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨463, prime463⟩, ⟨1103, prime1103⟩, ⟨1789, prime1789⟩, ⟨629785552867967, prime629785552867967⟩, ⟨165647507579206439029113385183729, prime165647507579206439029113385183729⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime372141426839350727961253789638658321589064376671906846864122981980486452795766387922536388620964160938928854673786761803650320718322728961 : Nat.Prime 372141426839350727961253789638658321589064376671906846864122981980486452795766387922536388620964160938928854673786761803650320718322728961 :=
  primeOfLargeTwoPower (j := 228) (e := 2 ^ 228 - 1) (a := 11)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def known926 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨46475941, prime46475941⟩, ⟨16694937341, prime16694937341⟩, ⟨10547461581281, prime10547461581281⟩, ⟨92273133899101, prime92273133899101⟩, ⟨3844815826238691055385197298596714515071097181, prime3844815826238691055385197298596714515071097181⟩, ⟨381245244168307683916110189448251815510606591683179198413, prime381245244168307683916110189448251815510606591683179198413⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactor926 : ℕ :=
  102491959518230934106402461165333403713978034815914919073091476928896157668528626207337752599971958796145811266535097326647423830281

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def witness926 : ZMod cofactor926 :=
  39959166936147589133558124086994128950590196069554993434756372930676377209384288259204611310124156667112162226595964550683510625753

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def factors914 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨71293, prime71293⟩, ⟨6196333979234679466021864314534473, prime6196333979234679466021864314534473⟩, ⟨5845296257595668545524969937697507923682374822769, prime5845296257595668545524969937697507923682374822769⟩,
   ⟨28823703291241135239378075616078003806433692452377, prime28823703291241135239378075616078003806433692452377⟩, ⟨372141426839350727961253789638658321589064376671906846864122981980486452795766387922536388620964160938928854673786761803650320718322728961, prime372141426839350727961253789638658321589064376671906846864122981980486452795766387922536388620964160938928854673786761803650320718322728961⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem order926 {p : ℕ} (hp : p.Prime) (hpD : p ∣ cofactor926) :
    3880 ∣ p - 1 :=
  scalarOrderDivides witness926 (by decide +kernel) hp hpD (by decide)
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactor926_modEight {p : ℕ} (hp : p.Prime) (hpD : p ∣ cofactor926) :
    p % 8 = 1 := by
  have h8 := (by decide : 8 ∣ 3880).trans (order926 hp hpD)
  have hpos := hp.pos
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem classify926 {p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 926 + 1) :
    p ∈ factorValues known926 ∨ p ∣ cofactor926 := by
  have hfac : 2 ^ 926 + 1 = (factorValues known926).prod * cofactor926 := by decide +kernel
  rw [hfac, hp.dvd_mul] at h
  exact h.imp (prime_mem_factors hp known926) id

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem excludeMixed926 {p q n : ℕ} (hp : p.Prime) (hpD : p ∣ cofactor926)
    (hqbig : 73 < q) (hq : q ∈ factorValues known926) (hn : n % 2 = 1)
    (he : p * q = 4 + n ^ 2) : False := by
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rw [Nat.mul_mod, cofactor926_modEight hp hpD, one_mul, Nat.mod_mod] at h8
  have checked : ∀ t ∈ factorValues known926, 73 < t → t % 8 = 5 →
      eulerRejects 5 (t - 4) ∨ eulerRejects 97 (t - 4) := by decide +kernel
  have hnres (r : ℕ) (hr : r ∣ 3880) : n ^ 2 ≡ q - 4 [MOD r] := by
    apply squareResidue he
    simpa only [one_mul, Nat.sub_add_cancel (by omega : 4 ≤ q)] using
      (modEqOfDvdPred hp.pos (hr.trans (order926 hp hpD))).mul (Nat.ModEq.refl q)
  rcases checked q hq hqbig h8 with h5 | h97
  · exact nonSquareFromEuler prime5 (by decide) h5 (hnres 5 (by decide))
  · exact nonSquareFromEuler prime97 (by decide) h97 (hnres 97 (by decide))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The divisor-search case at 926 follows from the exact order witness for its cofactor. -/
theorem no_divisor_search_pair_926 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ 926 + 1) (hqk : q ∣ 2 ^ 926 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 926 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have hqbig : 73 < q := by omega
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rcases classify926 hp hpk with ha | ha <;> rcases classify926 hq hqk with hb | hb
  · have checked : ∀ a ∈ factorValues known926, ∀ b ∈ factorValues known926,
        73 < a → a ≤ b → 926 ∣ Nat.gcd ((a - 1) / 2) ((b - 1) / 2) →
          (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by decide +kernel
    have hno := checked p ha q hb hpbig hpq hg h8
    rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
    exact hno rfl
  · exact excludeMixed926 hq hb hpbig ha hn (by simpa only [Nat.mul_comm] using he)
  · exact excludeMixed926 hp ha hqbig hb hn he
  · rw [Nat.mul_mod, cofactor926_modEight hp ha, cofactor926_modEight hq hb] at h8
    omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem exclude914 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ 914 + 1) (hqk : q ∣ 2 ^ 914 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 914 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 :=
  by
    intro he
    have hf : (factorValues factors914).prod = 2 ^ 914 + 1 := by decide +kernel
    rw [← hf] at hpk hqk
    have ha := prime_mem_factors hp factors914 hpk
    have hb := prime_mem_factors hq factors914 hqk
    have checks : ∀ a ∈ factorValues factors914, ∀ b ∈ factorValues factors914,
        73 < a → a ≤ b → 914 ∣ Nat.gcd ((a - 1) / 2) ((b - 1) / 2) →
        (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by decide +kernel
    have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
    have hno := checks p ha q hb hpbig hpq hg h8
    rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
    exact hno rfl

end Range3.At914

namespace Range3.At938

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem oddSquareAddFour (n : ℕ) (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hn
  interval_cases hrem : n % 8 <;> simp_all

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeModFour {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ 4 + n ^ 2) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have twoNe : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hdiv)
  have hzero := (ZMod.natCast_eq_zero_iff (4 + n ^ 2) p).mpr hd
  push_cast at hzero
  have hneg : (n : ZMod p) ^ 2 = -(2 : ZMod p) ^ 2 := by linear_combination hzero
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' twoNe hneg
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Modular restrictions shared by the cofactor bound and the finite divisor check. -/
private theorem divisor_search_constraints {k p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) :
    k % 4 = 2 ∧ 2 * k ∣ n ^ 2 + 3 := by
  have hqp4 := primeModFour hp (by omega) (he ▸ dvd_mul_right p q)
  have hqq4 := primeModFour hq (by omega) (he ▸ dvd_mul_left q p)
  have prod8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hpd : k ∣ (p - 1) / 2 := hg ▸ Nat.gcd_dvd_left _ _
  have hqd : k ∣ (q - 1) / 2 := hg ▸ Nat.gcd_dvd_right _ _
  have hkEven : 2 ∣ k := hg ▸ Nat.dvd_gcd (by omega) (by omega)
  have hkNotFour : ¬ 4 ∣ k := by
    intro h
    have hpdiv := h.trans hpd
    have hqdiv := h.trans hqd
    have hpOne : p % 8 = 1 := by omega
    have hqOne : q % 8 = 1 := by omega
    have hab : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hpOne, hqOne]
    omega
  have hkp : 2 * k ∣ p - 1 := by
    obtain ⟨w, hw⟩ := hpd
    refine ⟨w, ?_⟩
    have hexact : p - 1 = 2 * ((p - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hkq : 2 * k ∣ q - 1 := by
    obtain ⟨w, hw⟩ := hqd
    refine ⟨w, ?_⟩
    have hexact : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hpmod : 1 ≡ p [MOD 2 * k] := (Nat.modEq_iff_dvd' hp.pos).2 hkp
  have hqmod : 1 ≡ q [MOD 2 * k] := (Nat.modEq_iff_dvd' hq.pos).2 hkq
  have hmod : 1 ≡ 4 + n ^ 2 [MOD 2 * k] := by
    simpa only [one_mul, he] using hpmod.mul hqmod
  have hdiv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4 + n ^ 2)).1 hmod
  exact ⟨by omega, by simpa only [show 4 + n ^ 2 - 1 = n ^ 2 + 3 by omega] using hdiv⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private abbrev PrimeFactor := {p : ℕ // p.Prime}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def factorValues (factors : List PrimeFactor) : List ℕ :=
  factors.map Subtype.val

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def eulerRejects (r s : ℕ) : Prop :=
  let residue := npowBinRec ((r - 1) / 2) (s : ZMod r)
  residue ≠ 0 ∧ residue ≠ 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (r s : ℕ) : Decidable (eulerRejects r s) := by
  unfold eulerRejects
  infer_instance

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem incompatibleResidue {r k n : ℕ} (hr : 0 < r)
    (hdiv : r ∣ 2 * k) (hn : 2 * k ∣ n ^ 2 + 3)
    (hno : ∀ a : Fin r, (a.val ^ 2 + 3) % r ≠ 0) : False := by
  have heq : ((n % r) ^ 2 + 3) % r = (n ^ 2 + 3) % r :=
    ((Nat.mod_modEq n r).pow 2).add_right 3
  exact hno ⟨n % r, Nat.mod_lt _ hr⟩ (heq.trans (Nat.mod_eq_zero_of_dvd (hdiv.trans hn)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem castNeZeroOfCoprime {N p a : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (ha : Nat.Coprime a N) : (a : ZMod p) ≠ 0 := by
  intro h
  have hdiv := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).1 h) hpN
  rw [ha.gcd_eq_one] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def mapQuadratic {R S : Type*} [CommRing R] [CommRing S] {d : R} {d' : S}
    (f : R →+* S) (h : f d = d') :
    QuadraticAlgebra R d 0 →+* QuadraticAlgebra S d' 0 where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero]
  map_zero' := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        map_add, map_mul, h, zero_mul, add_zero]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadraticReduce {N p d : ℕ} (h : p ∣ N) :
    QuadraticAlgebra (ZMod N) (d : ZMod N) 0 →+*
      QuadraticAlgebra (ZMod p) (d : ZMod p) 0 :=
  mapQuadratic (ZMod.castHom h (ZMod p)) (map_natCast _ d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdPred {p r : ℕ} (hp : 1 ≤ p) (hr : r ∣ p - 1) :
    p ≡ 1 [MOD r] :=
  ((Nat.modEq_iff_dvd' hp).2 hr).symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdSucc {p r : ℕ} (hr : 1 ≤ r) (hd : r ∣ p + 1) :
    p ≡ r - 1 [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hr]
  simp [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareResidue {r p q n z : ℕ} (he : p * q = 4 + n ^ 2)
    (h : p * q ≡ z + 4 [MOD r]) : n ^ 2 ≡ z [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 4
  simpa only [Nat.add_comm (n ^ 2) 4, ← he] using h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem zmodReduce_val {N p : ℕ} [NeZero N] (h : p ∣ N) (x : ZMod N) :
    ZMod.castHom h (ZMod p) x = (x.val : ZMod p) := by
  rw [← map_natCast (ZMod.castHom h (ZMod p)) x.val, ZMod.natCast_zmod_val]

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadraticConjugate {R : Type*} [CommRing R] {d : R}
    (z : QuadraticAlgebra R d 0) : QuadraticAlgebra R d 0 := ⟨z.re, -z.im⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticReduce_conjugate {N p d : ℕ} (h : p ∣ N)
    (z : QuadraticAlgebra (ZMod N) (d : ZMod N) 0) :
    quadraticReduce h (quadraticConjugate z) = quadraticConjugate (quadraticReduce h z) := by
  apply QuadraticAlgebra.ext
  · rfl
  · exact map_neg (ZMod.castHom h (ZMod p)) z.im

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Frobenius either fixes the quadratic algebra or acts by conjugation. -/
private theorem quadraticFrobeniusSigns {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hodd : p % 2 = 1) (hd : d ≠ 0) (z : QuadraticAlgebra (ZMod p) d 0) :
    z ^ p = z ∨ z ^ p = quadraticConjugate z := by
  let Q := QuadraticAlgebra (ZMod p) d 0
  let : CharP Q p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let i : Q := ⟨0, 1⟩
  have hi : i ^ 2 = (QuadraticAlgebra.C d : Q) := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, pow_two, QuadraticAlgebra.C]
  let e := (p - 1) / 2
  have hHalf : e * 2 = p - 1 := by dsimp [e]; omega
  have hExp : p = 2 * e + 1 := by dsimp [e]; omega
  have hCoeff : (d ^ e) ^ 2 = 1 := by
    rw [← pow_mul, hHalf, ZMod.pow_card_sub_one_eq_one hd]
  have hiFrob : i ^ p = (QuadraticAlgebra.C (d ^ e) : Q) * i := calc
    i ^ p = i ^ (2 * e + 1) := congrArg (fun t : ℕ => i ^ t) hExp
    _ = _ := by rw [pow_succ, pow_mul, hi, ← QuadraticAlgebra.C_pow]
  have hz : z = (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, QuadraticAlgebra.C]
  have hf : z ^ p = (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i ^ p := calc
    _ = ((QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i) ^ p :=
      congrArg (fun u : Q => u ^ p) hz
    _ = _ := by
      rw [add_pow_char, mul_pow, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow,
        ZMod.pow_card, ZMod.pow_card]
  rcases sq_eq_one_iff.mp hCoeff with h | h
  · left
    rw [hf, hiFrob, h, QuadraticAlgebra.C_one, one_mul, ← hz]
  · right
    have hiNeg : i ^ p = -i := by
      rw [hiFrob, h, QuadraticAlgebra.C_neg, QuadraticAlgebra.C_one, neg_mul, one_mul]
    rw [hf, hiNeg]
    apply QuadraticAlgebra.ext <;> simp [Q, i, quadraticConjugate, QuadraticAlgebra.C]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- A common norm-one witness puts its entire order on one side of p. -/
private theorem quadraticOrderSigns {N p d m : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hp : p.Prime) (hpN : p ∣ N) (hpodd : p % 2 = 1)
    (hd : Nat.Coprime d N) (hm : 0 < m)
    (factors : List PrimeFactor) (hfac : (factorValues factors).prod = m)
    (hnorm : x * quadraticConjugate x = 1) (hall : npowBinRec m x = 1)
    (hcop : ∀ r ∈ factorValues factors, Nat.Coprime (npowBinRec (m / r) x).im.val N) :
    m ∣ p - 1 ∨ m ∣ p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := quadraticReduce (d := d) hpN
  let y := f x
  have hy : y ^ m = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one, y] using congrArg f hall
  have hprod : y * quadraticConjugate y = 1 := by
    simpa only [map_mul, map_one, f, y, quadraticReduce_conjugate] using congrArg f hnorm
  have horder : orderOf y = m := by
    apply orderOf_eq_of_pow_and_pow_div_prime hm hy
    intro r hr hdiv hz
    have hmem := prime_mem_factors hr factors (hfac.symm ▸ hdiv)
    apply castNeZeroOfCoprime hp hpN (hcop r hmem)
    have hcoord : (f (npowBinRec (m / r) x)).im =
        ((npowBinRec (m / r) x).im.val : ZMod p) :=
      zmodReduce_val hpN _
    rw [← hcoord, binaryPower_eq, map_pow, show f x = y from rfl, hz, QuadraticAlgebra.im_one]
  rw [← horder]
  rcases quadraticFrobeniusSigns hpodd (castNeZeroOfCoprime hp hpN hd) y with hf | hf
  · left
    apply orderOf_dvd_of_pow_eq_one
    calc
      y ^ (p - 1) = y ^ (p - 1) * (y * quadraticConjugate y) := by rw [hprod, mul_one]
      _ = y ^ p * quadraticConjugate y := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos]
      _ = 1 := by rw [hf, hprod]
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, hf, mul_comm, hprod]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareSplit {p : ℕ} (hp : 0 < p) :
    p ^ 2 = (p - 1) * (p + 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticFrobenius {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hodd : p % 2 = 1) (hd : d ≠ 0) (z : QuadraticAlgebra (ZMod p) d 0) :
    z ^ (p ^ 2) = z := by
  let Q := QuadraticAlgebra (ZMod p) d 0
  let : CharP Q p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let i : Q := ⟨0, 1⟩
  have hi : i ^ 2 = (QuadraticAlgebra.C d : Q) := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, pow_two, QuadraticAlgebra.C]
  have hhalf : 2 * ((p + 1) / 2) = p + 1 := by omega
  have hexp : p ^ 2 = 2 * ((p - 1) * ((p + 1) / 2)) + 1 := by
    calc
      p ^ 2 = (p - 1) * (p + 1) + 1 := squareSplit (Fact.out : p.Prime).pos
      _ = (p - 1) * (2 * ((p + 1) / 2)) + 1 :=
        congrArg (fun t => (p - 1) * t + 1) hhalf.symm
      _ = 2 * ((p - 1) * ((p + 1) / 2)) + 1 := by ac_rfl
  have hipow : i ^ (p ^ 2) = i := by
    rw [hexp, pow_succ, pow_mul, hi, ← QuadraticAlgebra.C_pow, pow_mul,
      ZMod.pow_card_sub_one_eq_one hd, one_pow, QuadraticAlgebra.C_one, one_mul]
  have hz : z = (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, QuadraticAlgebra.C]
  calc
    z ^ (p ^ 2) = ((QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i) ^ (p ^ 2) :=
      congrArg (fun w : Q => w ^ (p ^ 2)) hz
    _ = z := by
      rw [add_pow_char_pow, mul_pow, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow,
        ZMod.pow_card_pow, ZMod.pow_card_pow, hipow, ← hz]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeDvdOrder {M : Type*} [Monoid M] {r e : ℕ} {z : M}
    (hr : r.Prime) (hall : z ^ (e * r) = 1) (hdrop : z ^ e ≠ 1) : r ∣ orderOf z := by
  by_contra hrnot
  have hco := hr.coprime_iff_not_dvd.2 hrnot
  obtain ⟨t, ht⟩ := hco.symm.dvd_of_dvd_mul_right (orderOf_dvd_of_pow_eq_one hall)
  exact hdrop (by rw [ht, pow_mul, pow_orderOf_eq_one, one_pow])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private abbrev QuarticAlgebra (R : Type*) [CommRing R] (d : R) :=
  QuadraticAlgebra (QuadraticAlgebra R d 0) ⟨0, 1⟩ 0

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quarticConjugate {R : Type*} [CommRing R] {d : R} (x : QuarticAlgebra R d) :
    QuarticAlgebra R d := ⟨x.re, -x.im⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quarticReduce {N p d : ℕ} (h : p ∣ N) :
    QuarticAlgebra (ZMod N) (d : ZMod N) →+* QuarticAlgebra (ZMod p) (d : ZMod p) :=
  mapQuadratic (quadraticReduce (d := d) h) (by
    apply QuadraticAlgebra.ext
    · exact map_zero (ZMod.castHom h (ZMod p))
    · exact map_one (ZMod.castHom h (ZMod p)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quarticReduce_conjugate {N p d : ℕ} (h : p ∣ N)
    (x : QuarticAlgebra (ZMod N) (d : ZMod N)) :
    quarticReduce h (quarticConjugate x) = quarticConjugate (quarticReduce h x) := by
  apply QuadraticAlgebra.ext
  · rfl
  · exact map_neg (quadraticReduce (d := d) h) x.im

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Over the field of p elements, the square of Frobenius either fixes the fourth root
or changes its sign. The coefficients in the intermediate quadratic algebra are fixed. -/
private theorem quarticFrobeniusTagged {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hp4 : p % 4 = 1) (hd : d ≠ 0) (z : QuarticAlgebra (ZMod p) d) :
    (d ^ ((p - 1) / 2) = 1 ∧ z ^ (p ^ 2) = z) ∨
      (d ^ ((p - 1) / 2) = -1 ∧ z ^ (p ^ 2) = quarticConjugate z) := by
  let A := QuadraticAlgebra (ZMod p) d 0
  let i : A := ⟨0, 1⟩
  let Q := QuadraticAlgebra A i 0
  let : CharP A p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let : CharP Q p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let j : Q := ⟨0, 1⟩
  have hi : i ^ 2 = (QuadraticAlgebra.C d : A) := by
    apply QuadraticAlgebra.ext <;> simp [A, i, pow_two, QuadraticAlgebra.C]
  have hj : j ^ 2 = (QuadraticAlgebra.C i : Q) := by
    apply QuadraticAlgebra.ext <;> simp [Q, j, pow_two, QuadraticAlgebra.C]
  have hj4 : j ^ 4 = (QuadraticAlgebra.C (QuadraticAlgebra.C d) : Q) := by
    change j ^ (2 * 2) = _
    rw [pow_mul, hj, ← QuadraticAlgebra.C_pow, hi]
  let e := ((p - 1) / 2) * ((p + 1) / 2)
  have hodd : p % 2 = 1 := by omega
  have hlow : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hhigh : 2 * ((p + 1) / 2) = p + 1 := by omega
  have hExp : p ^ 2 = 4 * e + 1 := calc
    _ = (p - 1) * (p + 1) + 1 := squareSplit (Fact.out : p.Prime).pos
    _ = (2 * ((p - 1) / 2)) * (2 * ((p + 1) / 2)) + 1 :=
      congrArg₂ (fun a b : ℕ => a * b + 1) hlow.symm hhigh.symm
    _ = 4 * e + 1 := by dsimp [e]; ring
  have hCoeff : (d ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm ((p - 1) / 2) 2, hlow, ZMod.pow_card_sub_one_eq_one hd]
  have hjFrob : j ^ (p ^ 2) =
      (QuadraticAlgebra.C (QuadraticAlgebra.C ((d ^ ((p - 1) / 2)) ^ ((p + 1) / 2))) : Q) * j := by
    rw [hExp, pow_succ, pow_mul, hj4, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow]
    rw [show e = ((p - 1) / 2) * ((p + 1) / 2) from rfl, pow_mul]
  have hz : z = (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * j := by
    apply QuadraticAlgebra.ext <;> simp [Q, j, QuadraticAlgebra.C]
  have hzf : z ^ (p ^ 2) =
      (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * j ^ (p ^ 2) := calc
    _ = ((QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * j) ^ (p ^ 2) :=
      congrArg (fun u : Q => u ^ (p ^ 2)) hz
    _ = _ := by
      rw [add_pow_char_pow, mul_pow, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow,
        quadraticFrobenius hodd hd z.re, quadraticFrobenius hodd hd z.im]
  rcases sq_eq_one_iff.mp hCoeff with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [hzf, hjFrob, h, one_pow, QuadraticAlgebra.C_one, QuadraticAlgebra.C_one, one_mul, ← hz]
  · refine Or.inr ⟨h, ?_⟩
    have halfOdd : (p + 1) / 2 = 2 * ((p + 1) / 4) + 1 := by omega
    have hjNeg : j ^ (p ^ 2) = -j := by
      rw [hjFrob, h, halfOdd, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
        QuadraticAlgebra.C_neg, QuadraticAlgebra.C_neg,
        QuadraticAlgebra.C_one, QuadraticAlgebra.C_one, neg_mul, one_mul]
    rw [hzf, hjNeg]
    apply QuadraticAlgebra.ext <;> simp [Q, j, quarticConjugate, QuadraticAlgebra.C]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quarticOrderCasesTagged {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hp4 : p % 4 = 1) (hd : d ≠ 0) (z : QuarticAlgebra (ZMod p) d)
    (hnorm : z * quarticConjugate z = 1) :
    (d ^ ((p - 1) / 2) = 1 ∧ orderOf z ∣ p ^ 2 - 1) ∨
      (d ^ ((p - 1) / 2) = -1 ∧ orderOf z ∣ p ^ 2 + 1) := by
  rcases quarticFrobeniusTagged hp4 hd z with ⟨hc, hf⟩ | ⟨hc, hf⟩
  · refine Or.inl ⟨hc, ?_⟩
    apply orderOf_dvd_of_pow_eq_one
    have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (Fact.out : p.Prime).pos
    calc
      z ^ (p ^ 2 - 1) = z ^ (p ^ 2 - 1) * (z * quarticConjugate z) := by rw [hnorm, mul_one]
      _ = z ^ (p ^ 2) * quarticConjugate z := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]
      _ = 1 := by rw [hf, hnorm]
  · refine Or.inr ⟨hc, ?_⟩
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, hf, mul_comm, hnorm]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quarticPowerWitness {N p d r e : ℕ}
    (x : QuarticAlgebra (ZMod N) (d : ZMod N))
    (hN : 1 < N) (hp : p.Prime) (hpN : p ∣ N) (hr : r.Prime)
    (hall : npowBinRec (e * r) x = 1)
    (hc : Nat.Coprime (npowBinRec e x).im.re.val N) :
    r ∣ orderOf (quarticReduce hpN x) := by
  let : NeZero N := ⟨by omega⟩
  let f := quarticReduce (d := d) hpN
  have hy : (f x) ^ (e * r) = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one] using congrArg f hall
  apply primeDvdOrder hr hy
  intro h
  apply castNeZeroOfCoprime hp hpN hc
  have hcoord : (f (npowBinRec e x)).im.re = ((npowBinRec e x).im.re.val : ZMod p) := by
    change ZMod.castHom hpN (ZMod p) _ = _
    rw [← map_natCast (ZMod.castHom hpN (ZMod p)) (npowBinRec e x).im.re.val,
      ZMod.natCast_zmod_val]
  rw [← hcoord, binaryPower_eq, map_pow, h, QuadraticAlgebra.im_one, QuadraticAlgebra.re_zero]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2 : Nat.Prime 2 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3 : Nat.Prime 3 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7 : Nat.Prime 7 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime37 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime47 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime71 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime79 : Nat.Prime 79 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime113 : Nat.Prime 113 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime137 : Nat.Prime 137 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime151 : Nat.Prime 151 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime173 : Nat.Prime 173 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime193 : Nat.Prime 193 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime197 : Nat.Prime 197 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime227 : Nat.Prime 227 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime229 : Nat.Prime 229 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime239 : Nat.Prime 239 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime241 : Nat.Prime 241 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime269 : Nat.Prime 269 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime271 : Nat.Prime 271 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime277 : Nat.Prime 277 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime331 : Nat.Prime 331 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime349 : Nat.Prime 349 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime353 : Nat.Prime 353 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime409 : Nat.Prime 409 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime431 : Nat.Prime 431 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime461 : Nat.Prime 461 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime631 : Nat.Prime 631 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime683 : Nat.Prime 683 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1171 : Nat.Prime 1171 :=
  primeOfLucas 1171 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1877 : Nat.Prime 1877 :=
  primeOfLucas 1877 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1951 : Nat.Prime 1951 :=
  primeOfLucas 1951 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2371 : Nat.Prime 2371 :=
  primeOfLucas 2371 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2417 : Nat.Prime 2417 :=
  primeOfLucas 2417 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2731 : Nat.Prime 2731 :=
  primeOfLucas 2731 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2749 : Nat.Prime 2749 :=
  primeOfLucas 2749 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨229, prime229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2767 : Nat.Prime 2767 :=
  primeOfLucas 2767 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨461, prime461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2861 : Nat.Prime 2861 :=
  primeOfLucas 2861 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3253 : Nat.Prime 3253 :=
  primeOfLucas 3253 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨271, prime271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4001 : Nat.Prime 4001 :=
  primeOfLucas 4001 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4091 : Nat.Prime 4091 :=
  primeOfLucas 4091 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨409, prime409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5303 : Nat.Prime 5303 :=
  primeOfLucas 5303 5
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5743 : Nat.Prime 5743 :=
  primeOfLucas 5743 10
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5981 : Nat.Prime 5981 :=
  primeOfLucas 5981 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime8807 : Nat.Prime 8807 :=
  primeOfLucas 8807 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10607 : Nat.Prime 10607 :=
  primeOfLucas 10607 5
    [⟨2, prime2⟩, ⟨5303, prime5303⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime14503 : Nat.Prime 14503 :=
  primeOfLucas 14503 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2417, prime2417⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime17167 : Nat.Prime 17167 :=
  primeOfLucas 17167 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2861, prime2861⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime20771 : Nat.Prime 20771 :=
  primeOfLucas 20771 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨31, prime31⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime83761 : Nat.Prime 83761 :=
  primeOfLucas 83761 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨349, prime349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime173309 : Nat.Prime 173309 :=
  primeOfLucas 173309 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨37, prime37⟩, ⟨1171, prime1171⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime237011 : Nat.Prime 237011 :=
  primeOfLucas 237011 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨137, prime137⟩, ⟨173, prime173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime305783 : Nat.Prime 305783 :=
  primeOfLucas 305783 5
    [⟨2, prime2⟩, ⟨47, prime47⟩, ⟨3253, prime3253⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime353453 : Nat.Prime 353453 :=
  primeOfLucas 353453 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨29, prime29⟩, ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime444793 : Nat.Prime 444793 :=
  primeOfLucas 444793 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨43, prime43⟩, ⟨431, prime431⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1449601 : Nat.Prime 1449601 :=
  primeOfLucas 1449601 19
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2606873 : Nat.Prime 2606873 :=
  primeOfLucas 2606873 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨37, prime37⟩, ⟨8807, prime8807⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2870683 : Nat.Prime 2870683 :=
  primeOfLucas 2870683 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨67, prime67⟩, ⟨193, prime193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime8465183 : Nat.Prime 8465183 :=
  primeOfLucas 8465183 5
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨67, prime67⟩, ⟨5743, prime5743⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime15152453 : Nat.Prime 15152453 :=
  primeOfLucas 15152453 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨41, prime41⟩, ⟨67, prime67⟩, ⟨197, prime197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime15642727 : Nat.Prime 15642727 :=
  primeOfLucas 15642727 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨237011, prime237011⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime24109901 : Nat.Prime 24109901 :=
  primeOfLucas 24109901 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨353, prime353⟩, ⟨683, prime683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime42875177 : Nat.Prime 42875177 :=
  primeOfLucas 42875177 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨41, prime41⟩, ⟨67, prime67⟩, ⟨1951, prime1951⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime78639007 : Nat.Prime 78639007 :=
  primeOfLucas 78639007 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨631, prime631⟩, ⟨20771, prime20771⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime250283633 : Nat.Prime 250283633 :=
  primeOfLucas 250283633 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨15642727, prime15642727⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime390412889 : Nat.Prime 390412889 :=
  primeOfLucas 390412889 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨2870683, prime2870683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2559066073 : Nat.Prime 2559066073 :=
  primeOfLucas 2559066073 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨67, prime67⟩, ⟨83761, prime83761⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3639296327 : Nat.Prime 3639296327 :=
  primeOfLucas 3639296327 5
    [⟨2, prime2⟩, ⟨4091, prime4091⟩, ⟨444793, prime444793⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7508508991 : Nat.Prime 7508508991 :=
  primeOfLucas 7508508991 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨250283633, prime250283633⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime8158354429 : Nat.Prime 8158354429 :=
  primeOfLucas 8158354429 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨67, prime67⟩, ⟨1449601, prime1449601⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime79707332707 : Nat.Prime 79707332707 :=
  primeOfLucas 79707332707 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨29, prime29⟩, ⟨24109901, prime24109901⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime149123563093 : Nat.Prime 149123563093 :=
  primeOfLucas 149123563093 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨227, prime227⟩, ⟨2606873, prime2606873⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime206430494819 : Nat.Prime 206430494819 :=
  primeOfLucas 206430494819 2
    [⟨2, prime2⟩, ⟨71, prime71⟩, ⟨89, prime89⟩, ⟨2731, prime2731⟩, ⟨5981, prime5981⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime810918971029 : Nat.Prime 810918971029 :=
  primeOfLucas 810918971029 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7508508991, prime7508508991⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9739278030221 : Nat.Prime 9739278030221 :=
  primeOfLucas 9739278030221 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨17, prime17⟩, ⟨67, prime67⟩, ⟨2371, prime2371⟩, ⟨10607, prime10607⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime22705731188813 : Nat.Prime 22705731188813 :=
  primeOfLucas 22705731188813 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨810918971029, prime810918971029⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime199056574824988687 : Nat.Prime 199056574824988687 :=
  primeOfLucas 199056574824988687 23
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨29, prime29⟩, ⟨14503, prime14503⟩, ⟨17167, prime17167⟩, ⟨353453, prime353453⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime297829119706021674037 : Nat.Prime 297829119706021674037 :=
  primeOfLucas 297829119706021674037 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨23, prime23⟩, ⟨67, prime67⟩, ⟨137, prime137⟩, ⟨239, prime239⟩, ⟨2767, prime2767⟩, ⟨8465183, prime8465183⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3619626540444848854813583 : Nat.Prime 3619626540444848854813583 :=
  primeOfLucas 3619626540444848854813583 5
    [⟨2, prime2⟩, ⟨79707332707, prime79707332707⟩, ⟨22705731188813, prime22705731188813⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2050706655742110008392345075817 : Nat.Prime 2050706655742110008392345075817 :=
  primeOfLucas 2050706655742110008392345075817 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨67, prime67⟩, ⟨151, prime151⟩, ⟨3619626540444848854813583, prime3619626540444848854813583⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime624995112502598857880537626458594386886925770211 : Nat.Prime 624995112502598857880537626458594386886925770211 :=
  primeOfLucas 624995112502598857880537626458594386886925770211 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨29, prime29⟩, ⟨173309, prime173309⟩, ⟨305783, prime305783⟩, ⟨3639296327, prime3639296327⟩, ⟨149123563093, prime149123563093⟩, ⟨206430494819, prime206430494819⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime71480402861675621827588464800435686040398437348131862678029 : Nat.Prime 71480402861675621827588464800435686040398437348131862678029 :=
  primeOfLucas 71480402861675621827588464800435686040398437348131862678029 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨67, prime67⟩, ⟨67, prime67⟩, ⟨331, prime331⟩, ⟨2749, prime2749⟩, ⟨624995112502598857880537626458594386886925770211, prime624995112502598857880537626458594386886925770211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def known938 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨269, prime269⟩,
   ⟨1877, prime1877⟩, ⟨15152453, prime15152453⟩, ⟨42875177, prime42875177⟩, ⟨2559066073, prime2559066073⟩,
   ⟨8158354429, prime8158354429⟩, ⟨9739278030221, prime9739278030221⟩, ⟨297829119706021674037, prime297829119706021674037⟩, ⟨2050706655742110008392345075817, prime2050706655742110008392345075817⟩,
   ⟨71480402861675621827588464800435686040398437348131862678029, prime71480402861675621827588464800435686040398437348131862678029⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactor938 : ℕ :=
  48698495109146965626345307653078909639002778865591617374775202559293242639821112066517085850802399245624362755906637

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def scalar938 : ZMod cofactor938 :=
  25514431564086468756202887510459441427822847551287684184195457554863514279875151552990339541790357689022979724879053

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadratic938 : QuadraticAlgebra (ZMod cofactor938) 2 0 :=
  ⟨153895395153366469417121764563060427349976465887222792735922594939141753090657594416479488807824585277267396528090,
   12225983467141865836622510455447299655396502180077720107188767379429383856630363033666570358738367232631598750002267⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem scalarOrder938 {p : ℕ} (hp : p.Prime) (h : p ∣ cofactor938) :
    199056574824988687 ∣ p - 1 :=
  scalarOrderDivides scalar938 (by decide +kernel) hp h (by decide)
    [⟨199056574824988687, prime199056574824988687⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The two quadratic order factors divide the same one of p - 1 and p + 1. -/
private theorem quadraticOrder938 {p : ℕ} (hp : p.Prime) (hpbig : 73 < p)
    (h : p ∣ cofactor938) :
    314634667007 ∣ p - 1 ∨ 314634667007 ∣ p + 1 := by
  have hodd := (hp.mod_two_eq_one_iff_ne_two).2 (by omega)
  exact quadraticOrderSigns (d := 2) quadratic938
    (by decide +kernel) hp h hodd (by decide +kernel) (by decide)
    [⟨4001, prime4001⟩, ⟨78639007, prime78639007⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rejectFromResidue938 {r a p q n : ℕ} (hr : r.Prime) (odd : r % 2 = 1)
    (hp : p ≡ a [MOD r]) (hsize : 4 ≤ a * q)
    (hno : eulerRejects r (a * q - 4)) (he : p * q = 4 + n ^ 2) : False :=
  nonSquareFromEuler hr odd hno (squareResidue he (by
    rw [Nat.sub_add_cancel hsize]
    exact hp.mul (Nat.ModEq.refl q)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rejectMixed938 {p q n : ℕ} (hp : p.Prime) (hpbig : 73 < p)
    (hpD : p ∣ cofactor938) (hqbig : 73 < q) (hq : q ∈ factorValues known938)
    (hqD : 1876 ∣ q - 1) (he : p * q = 4 + n ^ 2) : False := by
  have checked : ∀ t ∈ factorValues known938, 73 < t → 1876 ∣ t - 1 →
      eulerRejects 199056574824988687 (t - 4) ∨
        ((eulerRejects 4001 (t - 4) ∨ eulerRejects 78639007 (t - 4)) ∧
          (eulerRejects 4001 (4000 * t - 4) ∨ eulerRejects 78639007 (78639006 * t - 4))) := by
    decide +kernel
  rcases checked q hq hqbig hqD with hc | ⟨hm, hp'⟩
  · exact rejectFromResidue938 prime199056574824988687 (by decide)
      (modEqOfDvdPred hp.pos (scalarOrder938 hp hpD))
      (by omega) (by simpa only [one_mul] using hc) he
  · rcases quadraticOrder938 hp hpbig hpD with hlo | hhi
    · rcases hm with h | h
      · exact rejectFromResidue938 prime4001 (by decide)
          (modEqOfDvdPred hp.pos ((by decide : 4001 ∣ 314634667007).trans hlo))
          (by omega) (by simpa only [one_mul] using h) he
      · exact rejectFromResidue938 prime78639007 (by decide)
          (modEqOfDvdPred hp.pos ((by decide : 78639007 ∣ 314634667007).trans hlo))
          (by omega) (by simpa only [one_mul] using h) he
    · rcases hp' with h | h
      · exact rejectFromResidue938 prime4001 (by decide)
          (modEqOfDvdSucc (by decide) ((by decide : 4001 ∣ 314634667007).trans hhi))
          (by omega) h he
      · exact rejectFromResidue938 prime78639007 (by decide)
          (modEqOfDvdSucc (by decide) ((by decide : 78639007 ∣ 314634667007).trans hhi))
          (by omega) h he
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quartic938 : QuarticAlgebra (ZMod cofactor938) 2 :=
  ⟨⟨45659813576924955853365360958754510788711283551425152128126303763063634331775442222509622713769014985748290126877364,
    34629829350546219395998650143324446409270873297290468093112969019799952138695431625950041213809398498539090827086125⟩,
   ⟨13965254855892814781155100119841360550014513632573775572810670907331454823350454684758971082054435981019354389204828,
    39126643503209365250791900439915404232517370829763683868763292240464336269429129613479474130006648501113703037289024⟩⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quarticOrder938 {p : ℕ} (hp : p.Prime) (hpbig : 73 < p)
    (hp4 : p % 4 = 1) (h : p ∣ cofactor938) :
    (p % 8 = 1 ∧ 390412889 ∣ p ^ 2 - 1) ∨ (p % 8 = 5 ∧ 390412889 ∣ p ^ 2 + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨by omega⟩
  let f := quarticReduce (d := 2) h
  let z := f quartic938
  have hnorm : quartic938 * quarticConjugate quartic938 = 1 := by decide +kernel
  have hn : z * quarticConjugate z = 1 := by
    simpa only [f, z, map_mul, map_one, quarticReduce_conjugate] using congrArg f hnorm
  have hr := quarticPowerWitness (d := 2) (e := 1) quartic938 (by decide +kernel)
    hp h prime390412889 (by decide +kernel) (by decide +kernel)
  have hd : (2 : ZMod p) ≠ 0 :=
    castNeZeroOfCoprime (a := 2) hp h (by decide +kernel)
  have hcrit : (2 : ZMod p) ^ ((p - 1) / 2) = 1 ↔ p % 8 = 1 := by
    rw [show (p - 1) / 2 = p / 2 by omega, ← ZMod.euler_criterion p hd,
      ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
    omega
  rcases quarticOrderCasesTagged hp4 hd z hn with ⟨hc, ho⟩ | ⟨hc, ho⟩
  · exact Or.inl ⟨hcrit.mp hc, hr.trans ho⟩
  · have hnot : p % 8 ≠ 1 := by
      intro h8
      rw [hcrit.mpr h8] at hc
      exact (CharP.neg_one_ne_one (R := ZMod p) p) hc.symm
    exact Or.inr ⟨by omega, hr.trans ho⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rejectBoth938 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpbig : 73 < p) (hqbig : 73 < q) (hpD : p ∣ cofactor938) (hqD : q ∣ cofactor938)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) : False := by
  have hp4 := primeModFour hp (by omega) (he ▸ dvd_mul_right p q)
  have hq4 := primeModFour hq (by omega) (he ▸ dvd_mul_left q p)
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hneg : (p * q) ^ 2 ≡ 390412889 - 1 [MOD 390412889] := by
    rcases quarticOrder938 hp hpbig hp4 hpD with ⟨hpa, hpL⟩ | ⟨hpa, hpR⟩ <;>
      rcases quarticOrder938 hq hqbig hq4 hqD with ⟨hqa, hqL⟩ | ⟨hqa, hqR⟩
    · rw [Nat.mul_mod, hpa, hqa] at h8
      omega
    · simpa only [mul_pow, one_mul] using
        (modEqOfDvdPred (Nat.one_le_pow 2 p hp.pos) hpL).mul
          (modEqOfDvdSucc (by decide) hqR)
    · simpa only [mul_pow, mul_one] using
        (modEqOfDvdSucc (by decide) hpR).mul
          (modEqOfDvdPred (Nat.one_le_pow 2 q hq.pos) hqL)
    · rw [Nat.mul_mod, hpa, hqa] at h8
      omega
  let : Fact (Nat.Prime 390412889) := ⟨prime390412889⟩
  have hsquare : (p * q : ZMod 390412889) ^ 2 = ((122458564 : ℕ) : ZMod 390412889) ^ 2 := by
    have hj : 390412889 - 1 ≡ 122458564 ^ 2 [MOD 390412889] := by decide +kernel
    have heq := (ZMod.natCast_eq_natCast_iff _ _ _).2 (hneg.trans hj)
    simpa only [Nat.cast_mul, Nat.cast_pow] using heq
  have hcomm : Commute (p * q : ZMod 390412889) ((122458564 : ℕ) : ZMod 390412889) := mul_comm _ _
  rcases hcomm.sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with h | h
  · have hd : p * q ≡ 122458564 [MOD 390412889] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa only [Nat.cast_mul] using h)
    exact nonSquareFromEuler (s := 122458560) prime390412889 (by decide)
      (by decide +kernel) (squareResidue he hd)
  · have hcast : -((122458564 : ℕ) : ZMod 390412889) = ((267954325 : ℕ) : ZMod 390412889) := by
      decide +kernel
    have hd : p * q ≡ 267954325 [MOD 390412889] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa only [Nat.cast_mul] using h.trans hcast)
    exact nonSquareFromEuler (s := 267954321) prime390412889 (by decide)
      (by decide +kernel) (squareResidue he hd)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem classify938 {p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 938 + 1) :
    p ∈ factorValues known938 ∨ p ∣ cofactor938 := by
  have hfac : 2 ^ 938 + 1 = (factorValues known938).prod * cofactor938 := by decide +kernel
  rw [hfac, hp.dvd_mul] at h
  exact h.imp (prime_mem_factors hp known938) id

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem doubleHalfDivisor938 {p : ℕ} (hp : p.Prime) (hpbig : 73 < p)
    (h : 938 ∣ (p - 1) / 2) : 1876 ∣ p - 1 := by
  have hodd := (hp.mod_two_eq_one_iff_ne_two).2 (by omega)
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  calc
    p - 1 = 2 * ((p - 1) / 2) := by omega
    _ = 1876 * a := by rw [ha, ← Nat.mul_assoc]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The MO 239499 half-gcd divisor case at 938 is excluded by order witnesses. -/
theorem no_divisor_search_pair_938 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ 938 + 1) (hqk : q ∣ 2 ^ 938 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 938 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have hqbig : 73 < q := by omega
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rcases classify938 hp hpk with ha | ha <;> rcases classify938 hq hqk with hb | hb
  · have checked : ∀ a ∈ factorValues known938, ∀ b ∈ factorValues known938,
        73 < a → a ≤ b → 938 ∣ Nat.gcd ((a - 1) / 2) ((b - 1) / 2) →
          (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by decide +kernel
    have hno := checked p ha q hb hpbig hpq hg h8
    rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
    exact hno rfl
  · have hd := doubleHalfDivisor938 hp hpbig (hg.trans (Nat.gcd_dvd_left _ _))
    exact rejectMixed938 hq hqbig hb hpbig ha hd (by simpa only [Nat.mul_comm] using he)
  · have hd := doubleHalfDivisor938 hq hqbig (hg.trans (Nat.gcd_dvd_right _ _))
    exact rejectMixed938 hp hpbig ha hqbig hb hd he
  · exact rejectBoth938 hp hq hpbig hqbig ha hb hn he

end Range3.At938

namespace Range3.At962

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem oddSquareAddFour (n : ℕ) (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hn
  interval_cases hrem : n % 8 <;> simp_all

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeModFour {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ 4 + n ^ 2) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have twoNe : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hdiv)
  have hzero := (ZMod.natCast_eq_zero_iff (4 + n ^ 2) p).mpr hd
  push_cast at hzero
  have hneg : (n : ZMod p) ^ 2 = -(2 : ZMod p) ^ 2 := by linear_combination hzero
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' twoNe hneg
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Modular restrictions shared by the cofactor bound and the finite divisor check. -/
private theorem divisor_search_constraints {k p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) :
    k % 4 = 2 ∧ 2 * k ∣ n ^ 2 + 3 := by
  have hqp4 := primeModFour hp (by omega) (he ▸ dvd_mul_right p q)
  have hqq4 := primeModFour hq (by omega) (he ▸ dvd_mul_left q p)
  have prod8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hpd : k ∣ (p - 1) / 2 := hg ▸ Nat.gcd_dvd_left _ _
  have hqd : k ∣ (q - 1) / 2 := hg ▸ Nat.gcd_dvd_right _ _
  have hkEven : 2 ∣ k := hg ▸ Nat.dvd_gcd (by omega) (by omega)
  have hkNotFour : ¬ 4 ∣ k := by
    intro h
    have hpdiv := h.trans hpd
    have hqdiv := h.trans hqd
    have hpOne : p % 8 = 1 := by omega
    have hqOne : q % 8 = 1 := by omega
    have hab : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hpOne, hqOne]
    omega
  have hkp : 2 * k ∣ p - 1 := by
    obtain ⟨w, hw⟩ := hpd
    refine ⟨w, ?_⟩
    have hexact : p - 1 = 2 * ((p - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hkq : 2 * k ∣ q - 1 := by
    obtain ⟨w, hw⟩ := hqd
    refine ⟨w, ?_⟩
    have hexact : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hpmod : 1 ≡ p [MOD 2 * k] := (Nat.modEq_iff_dvd' hp.pos).2 hkp
  have hqmod : 1 ≡ q [MOD 2 * k] := (Nat.modEq_iff_dvd' hq.pos).2 hkq
  have hmod : 1 ≡ 4 + n ^ 2 [MOD 2 * k] := by
    simpa only [one_mul, he] using hpmod.mul hqmod
  have hdiv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4 + n ^ 2)).1 hmod
  exact ⟨by omega, by simpa only [show 4 + n ^ 2 - 1 = n ^ 2 + 3 by omega] using hdiv⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private abbrev PrimeFactor := {p : ℕ // p.Prime}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def factorValues (factors : List PrimeFactor) : List ℕ :=
  factors.map Subtype.val

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def eulerRejects (r s : ℕ) : Prop :=
  let residue := npowBinRec ((r - 1) / 2) (s : ZMod r)
  residue ≠ 0 ∧ residue ≠ 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (r s : ℕ) : Decidable (eulerRejects r s) := by
  unfold eulerRejects
  infer_instance

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem incompatibleResidue {r k n : ℕ} (hr : 0 < r)
    (hdiv : r ∣ 2 * k) (hn : 2 * k ∣ n ^ 2 + 3)
    (hno : ∀ a : Fin r, (a.val ^ 2 + 3) % r ≠ 0) : False := by
  have heq : ((n % r) ^ 2 + 3) % r = (n ^ 2 + 3) % r :=
    ((Nat.mod_modEq n r).pow 2).add_right 3
  exact hno ⟨n % r, Nat.mod_lt _ hr⟩ (heq.trans (Nat.mod_eq_zero_of_dvd (hdiv.trans hn)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem castNeZeroOfCoprime {N p a : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (ha : Nat.Coprime a N) : (a : ZMod p) ≠ 0 := by
  intro h
  have hdiv := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).1 h) hpN
  rw [ha.gcd_eq_one] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def mapQuadratic {R S : Type*} [CommRing R] [CommRing S] {d : R} {d' : S}
    (f : R →+* S) (h : f d = d') :
    QuadraticAlgebra R d 0 →+* QuadraticAlgebra S d' 0 where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero]
  map_zero' := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        map_add, map_mul, h, zero_mul, add_zero]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadraticReduce {N p d : ℕ} (h : p ∣ N) :
    QuadraticAlgebra (ZMod N) (d : ZMod N) 0 →+*
      QuadraticAlgebra (ZMod p) (d : ZMod p) 0 :=
  mapQuadratic (ZMod.castHom h (ZMod p)) (map_natCast _ d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdPred {p r : ℕ} (hp : 1 ≤ p) (hr : r ∣ p - 1) :
    p ≡ 1 [MOD r] :=
  ((Nat.modEq_iff_dvd' hp).2 hr).symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdSucc {p r : ℕ} (hr : 1 ≤ r) (hd : r ∣ p + 1) :
    p ≡ r - 1 [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hr]
  simp [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareResidue {r p q n z : ℕ} (he : p * q = 4 + n ^ 2)
    (h : p * q ≡ z + 4 [MOD r]) : n ^ 2 ≡ z [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 4
  simpa only [Nat.add_comm (n ^ 2) 4, ← he] using h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem zmodReduce_val {N p : ℕ} [NeZero N] (h : p ∣ N) (x : ZMod N) :
    ZMod.castHom h (ZMod p) x = (x.val : ZMod p) := by
  rw [← map_natCast (ZMod.castHom h (ZMod p)) x.val, ZMod.natCast_zmod_val]

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem gcdObstruction {k p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q)
    (hg : Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k)
    (hpd : r ∣ p - 1) (hqd : r ∣ q - 1) (hr : ¬ r ∣ 2 * k) : False := by
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hq.odd_of_ne_two (by omega)
  have hgp : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hgq : q - 1 = 2 * ((q - 1) / 2) := by omega
  have hd := Nat.dvd_gcd hpd hqd
  rw [hgp, hgq, Nat.gcd_mul_left, hg] at hd
  exact hr hd

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticFrobeniusFixed {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hodd : p % 2 = 1) (hcoeff : d ^ ((p - 1) / 2) = 1)
    (z : QuadraticAlgebra (ZMod p) d 0) : z ^ p = z := by
  let Q := QuadraticAlgebra (ZMod p) d 0
  let : CharP Q p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let i : Q := ⟨0, 1⟩
  have hi : i ^ 2 = (QuadraticAlgebra.C d : Q) := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, pow_two, QuadraticAlgebra.C]
  have hExp : p = 2 * ((p - 1) / 2) + 1 := by omega
  have hiFrob : i ^ p = i := calc
    _ = i ^ (2 * ((p - 1) / 2) + 1) := congrArg (fun t : ℕ => i ^ t) hExp
    _ = _ := by
      rw [pow_succ, pow_mul, hi, ← QuadraticAlgebra.C_pow, hcoeff,
        QuadraticAlgebra.C_one, one_mul]
  have hz : z = (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, QuadraticAlgebra.C]
  calc
    _ = ((QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i) ^ p :=
      congrArg (fun u : Q => u ^ p) hz
    _ = _ := by
      rw [add_pow_char, mul_pow, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow,
        ZMod.pow_card, ZMod.pow_card, hiFrob, ← hz]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticOrderNineDividesPred {N p d : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hp : p.Prime) (hpN : p ∣ N) (hodd : p % 2 = 1)
    (hcoeff : (d : ZMod p) ^ ((p - 1) / 2) = 1)
    (hall : npowBinRec 9 x = 1) (hc : Nat.Coprime (npowBinRec 3 x).im.val N) : 9 ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := quadraticReduce (d := d) hpN
  let y := f x
  have hy : y ^ 9 = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one, y] using congrArg f hall
  have hne : y ^ 3 ≠ 1 := by
    intro h
    apply castNeZeroOfCoprime hp hpN hc
    have hcoord : (f (npowBinRec 3 x)).im = ((npowBinRec 3 x).im.val : ZMod p) :=
      zmodReduce_val hpN _
    rw [← hcoord, binaryPower_eq, map_pow, show f x = y from rfl, h,
      QuadraticAlgebra.im_one]
  have hord : orderOf y = 9 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) hy
    intro s hs hdiv
    have heq : s = 3 := by
      have hdiv' : s ∣ 3 * 3 := hdiv
      exact (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 3)).1
        ((hs.dvd_mul.mp hdiv').elim id id)
    subst s
    exact hne
  have hf := quadraticFrobeniusFixed hodd hcoeff y
  have hinv : y * y ^ (9 - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (by decide : 1 ≤ (9 : ℕ)), hy]
  rw [← hord]
  apply orderOf_dvd_of_pow_eq_one
  calc
    y ^ (p - 1) = y ^ (p - 1) * (y * y ^ (9 - 1)) := by rw [hinv, mul_one]
    _ = y ^ p * y ^ (9 - 1) := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos]
    _ = 1 := by rw [hf, hinv]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem doubleHalfDivisor962 {p : ℕ} (hp : p.Prime) (hpbig : 73 < p)
    (h : 962 ∣ (p - 1) / 2) : 1924 ∣ p - 1 := by
  have hodd := (hp.mod_two_eq_one_iff_ne_two).2 (by omega)
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  calc
    p - 1 = 2 * ((p - 1) / 2) := by omega
    _ = 1924 * a := by rw [ha, ← Nat.mul_assoc]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2 : Nat.Prime 2 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3 : Nat.Prime 3 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7 : Nat.Prime 7 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime37 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime47 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime53 : Nat.Prime 53 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime61 : Nat.Prime 61 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime83 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime103 : Nat.Prime 103 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime109 : Nat.Prime 109 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime131 : Nat.Prime 131 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime139 : Nat.Prime 139 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime149 : Nat.Prime 149 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime151 : Nat.Prime 151 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime157 : Nat.Prime 157 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime181 : Nat.Prime 181 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime227 : Nat.Prime 227 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime257 : Nat.Prime 257 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime331 : Nat.Prime 331 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime367 : Nat.Prime 367 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime419 : Nat.Prime 419 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime449 : Nat.Prime 449 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime487 : Nat.Prime 487 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime523 : Nat.Prime 523 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime563 : Nat.Prime 563 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime571 : Nat.Prime 571 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime593 : Nat.Prime 593 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime661 : Nat.Prime 661 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime719 : Nat.Prime 719 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime821 : Nat.Prime 821 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1153 : Nat.Prime 1153 :=
  primeOfLucas 1153 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1613 : Nat.Prime 1613 :=
  primeOfLucas 1613 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1979 : Nat.Prime 1979 :=
  primeOfLucas 1979 2
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2243 : Nat.Prime 2243 :=
  primeOfLucas 2243 2
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2503 : Nat.Prime 2503 :=
  primeOfLucas 2503 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨139, prime139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4217 : Nat.Prime 4217 :=
  primeOfLucas 4217 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6323 : Nat.Prime 6323 :=
  primeOfLucas 6323 2
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6977 : Nat.Prime 6977 :=
  primeOfLucas 6977 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9137 : Nat.Prime 9137 :=
  primeOfLucas 9137 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨571, prime571⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10193 : Nat.Prime 10193 :=
  primeOfLucas 10193 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11617 : Nat.Prime 11617 :=
  primeOfLucas 11617 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11689 : Nat.Prime 11689 :=
  primeOfLucas 11689 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨487, prime487⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime25633 : Nat.Prime 25633 :=
  primeOfLucas 25633 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime102533 : Nat.Prime 102533 :=
  primeOfLucas 102533 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨25633, prime25633⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime193013 : Nat.Prime 193013 :=
  primeOfLucas 193013 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨73, prime73⟩, ⟨661, prime661⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime408631 : Nat.Prime 408631 :=
  primeOfLucas 408631 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨53, prime53⟩, ⟨257, prime257⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime413267 : Nat.Prime 413267 :=
  primeOfLucas 413267 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨4217, prime4217⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime481001 : Nat.Prime 481001 :=
  primeOfLucas 481001 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime818231 : Nat.Prime 818231 :=
  primeOfLucas 818231 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11689, prime11689⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime959183 : Nat.Prime 959183 :=
  primeOfLucas 959183 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨131, prime131⟩, ⟨523, prime523⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1137167 : Nat.Prime 1137167 :=
  primeOfLucas 1137167 5
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨59, prime59⟩, ⟨419, prime419⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2582009 : Nat.Prime 2582009 :=
  primeOfLucas 2582009 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨37, prime37⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3024649 : Nat.Prime 3024649 :=
  primeOfLucas 3024649 14
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4425181 : Nat.Prime 4425181 :=
  primeOfLucas 4425181 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨131, prime131⟩, ⟨563, prime563⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9962779 : Nat.Prime 9962779 :=
  primeOfLucas 9962779 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨47, prime47⟩, ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime42940343 : Nat.Prime 42940343 :=
  primeOfLucas 42940343 5
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨571, prime571⟩, ⟨1979, prime1979⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime114389497 : Nat.Prime 114389497 :=
  primeOfLucas 114389497 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨37, prime37⟩, ⟨367, prime367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime184481113 : Nat.Prime 184481113 :=
  primeOfLucas 184481113 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨83, prime83⟩, ⟨2503, prime2503⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime228901369 : Nat.Prime 228901369 :=
  primeOfLucas 228901369 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨821, prime821⟩, ⟨11617, prime11617⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime231351193 : Nat.Prime 231351193 :=
  primeOfLucas 231351193 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨41, prime41⟩, ⟨109, prime109⟩, ⟨719, prime719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime231769777 : Nat.Prime 231769777 :=
  primeOfLucas 231769777 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨37, prime37⟩, ⟨103, prime103⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4602803899 : Nat.Prime 4602803899 :=
  primeOfLucas 4602803899 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨9962779, prime9962779⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime55233646789 : Nat.Prime 55233646789 :=
  primeOfLucas 55233646789 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨4602803899, prime4602803899⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime755374517701 : Nat.Prime 755374517701 :=
  primeOfLucas 755374517701 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨228901369, prime228901369⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime16441275231629 : Nat.Prime 16441275231629 :=
  primeOfLucas 16441275231629 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨37, prime37⟩, ⟨59, prime59⟩, ⟨151, prime151⟩, ⟨959183, prime959183⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime20445817002139 : Nat.Prime 20445817002139 :=
  primeOfLucas 20445817002139 7
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨449, prime449⟩, ⟨2243, prime2243⟩, ⟨102533, prime102533⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime25712426212339 : Nat.Prime 25712426212339 :=
  primeOfLucas 25712426212339 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨139, prime139⟩, ⟨10193, prime10193⟩, ⟨3024649, prime3024649⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime102849704849357 : Nat.Prime 102849704849357 :=
  primeOfLucas 102849704849357 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨25712426212339, prime25712426212339⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime86681431496124435953 : Nat.Prime 86681431496124435953 :=
  primeOfLucas 86681431496124435953 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨29, prime29⟩, ⟨9137, prime9137⟩, ⟨20445817002139, prime20445817002139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime56689656198465381113263 : Nat.Prime 56689656198465381113263 :=
  primeOfLucas 56689656198465381113263 13
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨109, prime109⟩, ⟨86681431496124435953, prime86681431496124435953⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1090341383052250560462389 : Nat.Prime 1090341383052250560462389 :=
  primeOfLucas 1090341383052250560462389 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨6977, prime6977⟩, ⟨408631, prime408631⟩, ⟨413267, prime413267⟩, ⟨231351193, prime231351193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1141504562110594365761526141437 : Nat.Prime 1141504562110594365761526141437 :=
  primeOfLucas 1141504562110594365761526141437 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨227, prime227⟩, ⟨1153, prime1153⟩, ⟨1090341383052250560462389, prime1090341383052250560462389⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime258190389365279446113985999067417377 : Nat.Prime 258190389365279446113985999067417377 :=
  primeOfLucas 258190389365279446113985999067417377 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨37, prime37⟩, ⟨821, prime821⟩, ⟨6323, prime6323⟩, ⟨56689656198465381113263, prime56689656198465381113263⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime37893029927807262180467058770445642408510705803 : Nat.Prime 37893029927807262180467058770445642408510705803 :=
  primeOfLucas 37893029927807262180467058770445642408510705803 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨43, prime43⟩, ⟨73, prime73⟩, ⟨755374517701, prime755374517701⟩, ⟨1141504562110594365761526141437, prime1141504562110594365761526141437⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime58387494976689811946050543144059712425518768137696747285724137 : Nat.Prime 58387494976689811946050543144059712425518768137696747285724137 :=
  primeOfLucas 58387494976689811946050543144059712425518768137696747285724137 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨818231, prime818231⟩, ⟨1137167, prime1137167⟩, ⟨37893029927807262180467058770445642408510705803, prime37893029927807262180467058770445642408510705803⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949 : Nat.Prime 690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949 :=
  primeOfLucas 690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨37, prime37⟩, ⟨331, prime331⟩, ⟨4425181, prime4425181⟩, ⟨42940343, prime42940343⟩, ⟨55233646789, prime55233646789⟩, ⟨102849704849357, prime102849704849357⟩, ⟨58387494976689811946050543144059712425518768137696747285724137, prime58387494976689811946050543144059712425518768137696747285724137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def known962 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨53, prime53⟩, ⟨149, prime149⟩, ⟨157, prime157⟩,
   ⟨593, prime593⟩, ⟨1613, prime1613⟩, ⟨481001, prime481001⟩, ⟨2582009, prime2582009⟩,
   ⟨114389497, prime114389497⟩, ⟨184481113, prime184481113⟩, ⟨231769777, prime231769777⟩, ⟨16441275231629, prime16441275231629⟩,
   ⟨258190389365279446113985999067417377, prime258190389365279446113985999067417377⟩, ⟨690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949, prime690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactor962 : ℕ :=
  369318777768986567474423605441467763425794698617365769175220216931933959983220981

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def scalar962 : ZMod cofactor962 :=
  7212124022960407145190954819635955657590506072474184540273067403631380957650858

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadratic962 : QuadraticAlgebra (ZMod cofactor962) 2 0 :=
  ⟨184659388884493283737211802720733881712897349308682884587610108465966979991610490,
   64304456845485762667416518406405951247271947364106147058378693292144813276403209⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem scalarOrder962 {p : ℕ} (hp : p.Prime) (h : p ∣ cofactor962) :
    27986885 ∣ p - 1 :=
  scalarOrderDivides scalar962 (by decide +kernel) hp h (by decide)
    [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨193013, prime193013⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadraticNine962 : QuadraticAlgebra (ZMod cofactor962) 2 0 :=
  npowBinRec ((cofactor962 + 1) / 9)
    ⟨289032086949641661501722821649844336594100198917938428050172343685861359986868595,
      353261439605117586279883448683143078059455798677480300950210642282719439983950504⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem orderNine962 {p : ℕ} (hp : p.Prime) (h : p ∣ cofactor962)
    (hp8 : p % 8 = 1) : 9 ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by omega
  have hne : (2 : ZMod p) ≠ 0 :=
    castNeZeroOfCoprime (a := 2) hp h (by decide +kernel)
  have hsq := (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).2 (Or.inl hp8)
  have hcoeff : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [show (p - 1) / 2 = p / 2 by omega]
    exact (ZMod.euler_criterion p hne).1 hsq
  exact quadraticOrderNineDividesPred (d := 2) quadraticNine962 (by decide +kernel)
    hp h hodd hcoeff (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rejectMixed962 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpD : p ∣ cofactor962)
    (hpbig : 73 < p) (hqbig : 73 < q) (hqMem : q ∈ factorValues known962)
    (hqD : 1924 ∣ q - 1) (hg : 962 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2))
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) : False := by
  have horder := scalarOrder962 hp hpD
  have hres (r : ℕ) (hr : r ∣ 27986885) : n ^ 2 ≡ q - 4 [MOD r] := by
    apply squareResidue he
    simpa only [one_mul, Nat.sub_add_cancel (by omega : 4 ≤ q)] using
      (modEqOfDvdPred hp.pos (hr.trans horder)).mul (Nat.ModEq.refl q)
  have checked : ∀ t ∈ factorValues known962, 73 < t → 1924 ∣ t - 1 →
      eulerRejects 5 (t - 4) ∨ eulerRejects 29 (t - 4) ∨ eulerRejects 193013 (t - 4) ∨
      t = 690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949 := by decide +kernel
  rcases checked q hqMem hqbig hqD with h5 | h29 | h193013 | rfl
  · exact nonSquareFromEuler prime5 (by decide) h5 (hres 5 (by decide))
  · exact nonSquareFromEuler prime29 (by decide) h29 (hres 29 (by decide))
  · exact nonSquareFromEuler prime193013 (by decide) h193013 (hres 193013 (by decide))
  · have h8 : (p * 690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
    rw [Nat.mul_mod, show (690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949 : ℕ) % 8 = 5 by decide] at h8
    have hlt := Nat.mod_lt p (by decide : 0 < 8)
    have hp8 : p % 8 = 1 := by omega
    have hp9 := modEqOfDvdPred hp.pos (orderNine962 hp hpD hp8)
    have hq9 : 690334244203667768780188232261447302669446513889511437469473686404677228258113619758096230361214201159016493949 ≡ 1 [MOD 9] := by decide +kernel
    have he9 := (hp9.mul hq9)
    rw [he] at he9
    have hs := (Nat.mod_modEq n 9).pow 2
    have hf : ∀ t : Fin 9, (4 + t.val ^ 2) % 9 ≠ 1 := by decide +kernel
    exact hf ⟨n % 9, Nat.mod_lt _ (by decide)⟩
      (((Nat.ModEq.refl 4).add hs).trans he9)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem classify962 {p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 962 + 1) :
    p ∈ factorValues known962 ∨ p ∣ cofactor962 := by
  have hfac : 2 ^ 962 + 1 = (factorValues known962).prod * cofactor962 := by decide +kernel
  rw [hfac, hp.dvd_mul] at h
  exact h.imp (prime_mem_factors hp known962) id

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The MO 239499 half-gcd divisor case at 962 is excluded by order witnesses. -/
theorem no_divisor_search_pair_962 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ 962 + 1) (hqk : q ∣ 2 ^ 962 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 962 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have hqbig : 73 < q := by omega
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rcases classify962 hp hpk with ha | ha <;> rcases classify962 hq hqk with hb | hb
  · have checked : ∀ a ∈ factorValues known962, ∀ b ∈ factorValues known962,
        73 < a → a ≤ b → 962 ∣ Nat.gcd ((a - 1) / 2) ((b - 1) / 2) →
          (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by decide +kernel
    have hno := checked p ha q hb hpbig hpq hg h8
    rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
    exact hno rfl
  · have hd := doubleHalfDivisor962 hp hpbig (hg.trans (Nat.gcd_dvd_left _ _))
    exact rejectMixed962 hq hp hb hqbig hpbig ha hd
      (by simpa only [Nat.gcd_comm] using hg) hn (by simpa only [Nat.mul_comm] using he)
  · have hd := doubleHalfDivisor962 hq hqbig (hg.trans (Nat.gcd_dvd_right _ _))
    exact rejectMixed962 hp hq ha hpbig hqbig hb hd hg hn he
  · have hp5 := modEqOfDvdPred hp.pos ((by decide : 5 ∣ 27986885).trans (scalarOrder962 hp ha))
    have hq5 := modEqOfDvdPred hq.pos ((by decide : 5 ∣ 27986885).trans (scalarOrder962 hq hb))
    have hs : p * q ≡ 2 + 4 [MOD 5] := (hp5.mul hq5).trans (by decide)
    exact nonSquareFromEuler prime5 (by decide) (by decide +kernel) (squareResidue he hs)

end Range3.At962

namespace Range3.At974

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem oddSquareAddFour (n : ℕ) (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hn
  interval_cases hrem : n % 8 <;> simp_all

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeModFour {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ 4 + n ^ 2) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have twoNe : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hdiv)
  have hzero := (ZMod.natCast_eq_zero_iff (4 + n ^ 2) p).mpr hd
  push_cast at hzero
  have hneg : (n : ZMod p) ^ 2 = -(2 : ZMod p) ^ 2 := by linear_combination hzero
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' twoNe hneg
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Modular restrictions shared by the cofactor bound and the finite divisor check. -/
private theorem divisor_search_constraints {k p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) :
    k % 4 = 2 ∧ 2 * k ∣ n ^ 2 + 3 := by
  have hqp4 := primeModFour hp (by omega) (he ▸ dvd_mul_right p q)
  have hqq4 := primeModFour hq (by omega) (he ▸ dvd_mul_left q p)
  have prod8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hpd : k ∣ (p - 1) / 2 := hg ▸ Nat.gcd_dvd_left _ _
  have hqd : k ∣ (q - 1) / 2 := hg ▸ Nat.gcd_dvd_right _ _
  have hkEven : 2 ∣ k := hg ▸ Nat.dvd_gcd (by omega) (by omega)
  have hkNotFour : ¬ 4 ∣ k := by
    intro h
    have hpdiv := h.trans hpd
    have hqdiv := h.trans hqd
    have hpOne : p % 8 = 1 := by omega
    have hqOne : q % 8 = 1 := by omega
    have hab : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hpOne, hqOne]
    omega
  have hkp : 2 * k ∣ p - 1 := by
    obtain ⟨w, hw⟩ := hpd
    refine ⟨w, ?_⟩
    have hexact : p - 1 = 2 * ((p - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hkq : 2 * k ∣ q - 1 := by
    obtain ⟨w, hw⟩ := hqd
    refine ⟨w, ?_⟩
    have hexact : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hpmod : 1 ≡ p [MOD 2 * k] := (Nat.modEq_iff_dvd' hp.pos).2 hkp
  have hqmod : 1 ≡ q [MOD 2 * k] := (Nat.modEq_iff_dvd' hq.pos).2 hkq
  have hmod : 1 ≡ 4 + n ^ 2 [MOD 2 * k] := by
    simpa only [one_mul, he] using hpmod.mul hqmod
  have hdiv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4 + n ^ 2)).1 hmod
  exact ⟨by omega, by simpa only [show 4 + n ^ 2 - 1 = n ^ 2 + 3 by omega] using hdiv⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private abbrev PrimeFactor := {p : ℕ // p.Prime}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def factorValues (factors : List PrimeFactor) : List ℕ :=
  factors.map Subtype.val

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def eulerRejects (r s : ℕ) : Prop :=
  let residue := npowBinRec ((r - 1) / 2) (s : ZMod r)
  residue ≠ 0 ∧ residue ≠ 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (r s : ℕ) : Decidable (eulerRejects r s) := by
  unfold eulerRejects
  infer_instance

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem incompatibleResidue {r k n : ℕ} (hr : 0 < r)
    (hdiv : r ∣ 2 * k) (hn : 2 * k ∣ n ^ 2 + 3)
    (hno : ∀ a : Fin r, (a.val ^ 2 + 3) % r ≠ 0) : False := by
  have heq : ((n % r) ^ 2 + 3) % r = (n ^ 2 + 3) % r :=
    ((Nat.mod_modEq n r).pow 2).add_right 3
  exact hno ⟨n % r, Nat.mod_lt _ hr⟩ (heq.trans (Nat.mod_eq_zero_of_dvd (hdiv.trans hn)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem castNeZeroOfCoprime {N p a : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (ha : Nat.Coprime a N) : (a : ZMod p) ≠ 0 := by
  intro h
  have hdiv := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).1 h) hpN
  rw [ha.gcd_eq_one] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def mapQuadratic {R S : Type*} [CommRing R] [CommRing S] {d : R} {d' : S}
    (f : R →+* S) (h : f d = d') :
    QuadraticAlgebra R d 0 →+* QuadraticAlgebra S d' 0 where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero]
  map_zero' := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        map_add, map_mul, h, zero_mul, add_zero]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadraticReduce {N p d : ℕ} (h : p ∣ N) :
    QuadraticAlgebra (ZMod N) (d : ZMod N) 0 →+*
      QuadraticAlgebra (ZMod p) (d : ZMod p) 0 :=
  mapQuadratic (ZMod.castHom h (ZMod p)) (map_natCast _ d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdPred {p r : ℕ} (hp : 1 ≤ p) (hr : r ∣ p - 1) :
    p ≡ 1 [MOD r] :=
  ((Nat.modEq_iff_dvd' hp).2 hr).symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdSucc {p r : ℕ} (hr : 1 ≤ r) (hd : r ∣ p + 1) :
    p ≡ r - 1 [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hr]
  simp [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareResidue {r p q n z : ℕ} (he : p * q = 4 + n ^ 2)
    (h : p * q ≡ z + 4 [MOD r]) : n ^ 2 ≡ z [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 4
  simpa only [Nat.add_comm (n ^ 2) 4, ← he] using h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem zmodReduce_val {N p : ℕ} [NeZero N] (h : p ∣ N) (x : ZMod N) :
    ZMod.castHom h (ZMod p) x = (x.val : ZMod p) := by
  rw [← map_natCast (ZMod.castHom h (ZMod p)) x.val, ZMod.natCast_zmod_val]

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadraticConjugate {R : Type*} [CommRing R] {d : R}
    (z : QuadraticAlgebra R d 0) : QuadraticAlgebra R d 0 := ⟨z.re, -z.im⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticReduce_conjugate {N p d : ℕ} (h : p ∣ N)
    (z : QuadraticAlgebra (ZMod N) (d : ZMod N) 0) :
    quadraticReduce h (quadraticConjugate z) = quadraticConjugate (quadraticReduce h z) := by
  apply QuadraticAlgebra.ext
  · rfl
  · exact map_neg (ZMod.castHom h (ZMod p)) z.im

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Frobenius either fixes the quadratic algebra or acts by conjugation. -/
private theorem quadraticFrobeniusSigns {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hodd : p % 2 = 1) (hd : d ≠ 0) (z : QuadraticAlgebra (ZMod p) d 0) :
    z ^ p = z ∨ z ^ p = quadraticConjugate z := by
  let Q := QuadraticAlgebra (ZMod p) d 0
  let : CharP Q p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let i : Q := ⟨0, 1⟩
  have hi : i ^ 2 = (QuadraticAlgebra.C d : Q) := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, pow_two, QuadraticAlgebra.C]
  let e := (p - 1) / 2
  have hHalf : e * 2 = p - 1 := by dsimp [e]; omega
  have hExp : p = 2 * e + 1 := by dsimp [e]; omega
  have hCoeff : (d ^ e) ^ 2 = 1 := by
    rw [← pow_mul, hHalf, ZMod.pow_card_sub_one_eq_one hd]
  have hiFrob : i ^ p = (QuadraticAlgebra.C (d ^ e) : Q) * i := calc
    i ^ p = i ^ (2 * e + 1) := congrArg (fun t : ℕ => i ^ t) hExp
    _ = _ := by rw [pow_succ, pow_mul, hi, ← QuadraticAlgebra.C_pow]
  have hz : z = (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, QuadraticAlgebra.C]
  have hf : z ^ p = (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i ^ p := calc
    _ = ((QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i) ^ p :=
      congrArg (fun u : Q => u ^ p) hz
    _ = _ := by
      rw [add_pow_char, mul_pow, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow,
        ZMod.pow_card, ZMod.pow_card]
  rcases sq_eq_one_iff.mp hCoeff with h | h
  · left
    rw [hf, hiFrob, h, QuadraticAlgebra.C_one, one_mul, ← hz]
  · right
    have hiNeg : i ^ p = -i := by
      rw [hiFrob, h, QuadraticAlgebra.C_neg, QuadraticAlgebra.C_one, neg_mul, one_mul]
    rw [hf, hiNeg]
    apply QuadraticAlgebra.ext <;> simp [Q, i, quadraticConjugate, QuadraticAlgebra.C]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- A common norm-one witness puts its entire order on one side of p. -/
private theorem quadraticOrderSigns {N p d m : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hp : p.Prime) (hpN : p ∣ N) (hpodd : p % 2 = 1)
    (hd : Nat.Coprime d N) (hm : 0 < m)
    (factors : List PrimeFactor) (hfac : (factorValues factors).prod = m)
    (hnorm : x * quadraticConjugate x = 1) (hall : npowBinRec m x = 1)
    (hcop : ∀ r ∈ factorValues factors, Nat.Coprime (npowBinRec (m / r) x).im.val N) :
    m ∣ p - 1 ∨ m ∣ p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := quadraticReduce (d := d) hpN
  let y := f x
  have hy : y ^ m = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one, y] using congrArg f hall
  have hprod : y * quadraticConjugate y = 1 := by
    simpa only [map_mul, map_one, f, y, quadraticReduce_conjugate] using congrArg f hnorm
  have horder : orderOf y = m := by
    apply orderOf_eq_of_pow_and_pow_div_prime hm hy
    intro r hr hdiv hz
    have hmem := prime_mem_factors hr factors (hfac.symm ▸ hdiv)
    apply castNeZeroOfCoprime hp hpN (hcop r hmem)
    have hcoord : (f (npowBinRec (m / r) x)).im =
        ((npowBinRec (m / r) x).im.val : ZMod p) :=
      zmodReduce_val hpN _
    rw [← hcoord, binaryPower_eq, map_pow, show f x = y from rfl, hz, QuadraticAlgebra.im_one]
  rw [← horder]
  rcases quadraticFrobeniusSigns hpodd (castNeZeroOfCoprime hp hpN hd) y with hf | hf
  · left
    apply orderOf_dvd_of_pow_eq_one
    calc
      y ^ (p - 1) = y ^ (p - 1) * (y * quadraticConjugate y) := by rw [hprod, mul_one]
      _ = y ^ p * quadraticConjugate y := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos]
      _ = 1 := by rw [hf, hprod]
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, hf, mul_comm, hprod]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rejectFromResidue974 {r a p q n : ℕ} (hr : r.Prime) (odd : r % 2 = 1)
    (hp : p ≡ a [MOD r]) (hsize : 4 ≤ a * q)
    (hno : eulerRejects r (a * q - 4)) (he : p * q = 4 + n ^ 2) : False :=
  nonSquareFromEuler hr odd hno (squareResidue he (by
    rw [Nat.sub_add_cancel hsize]
    exact hp.mul (Nat.ModEq.refl q)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2 : Nat.Prime 2 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3 : Nat.Prime 3 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7 : Nat.Prime 7 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime37 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime47 : Nat.Prime 47 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime53 : Nat.Prime 53 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime61 : Nat.Prime 61 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime83 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime97 : Nat.Prime 97 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime101 : Nat.Prime 101 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime103 : Nat.Prime 103 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime107 : Nat.Prime 107 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime109 : Nat.Prime 109 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime151 : Nat.Prime 151 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime181 : Nat.Prime 181 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime197 : Nat.Prime 197 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime199 : Nat.Prime 199 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime233 : Nat.Prime 233 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime283 : Nat.Prime 283 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime311 : Nat.Prime 311 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime353 : Nat.Prime 353 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime457 : Nat.Prime 457 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime487 : Nat.Prime 487 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime641 : Nat.Prime 641 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime661 : Nat.Prime 661 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime839 : Nat.Prime 839 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime857 : Nat.Prime 857 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1013 : Nat.Prime 1013 :=
  primeOfLucas 1013 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1061 : Nat.Prime 1061 :=
  primeOfLucas 1061 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1091 : Nat.Prime 1091 :=
  primeOfLucas 1091 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1427 : Nat.Prime 1427 :=
  primeOfLucas 1427 2
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1459 : Nat.Prime 1459 :=
  primeOfLucas 1459 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1949 : Nat.Prime 1949 :=
  primeOfLucas 1949 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨487, prime487⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3181 : Nat.Prime 3181 :=
  primeOfLucas 3181 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4019 : Nat.Prime 4019 :=
  primeOfLucas 4019 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5167 : Nat.Prime 5167 :=
  primeOfLucas 5167 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6793 : Nat.Prime 6793 :=
  primeOfLucas 6793 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨283, prime283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7793 : Nat.Prime 7793 :=
  primeOfLucas 7793 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨487, prime487⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime8389 : Nat.Prime 8389 :=
  primeOfLucas 8389 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨233, prime233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9241 : Nat.Prime 9241 :=
  primeOfLucas 9241 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11161 : Nat.Prime 11161 :=
  primeOfLucas 11161 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11197 : Nat.Prime 11197 :=
  primeOfLucas 11197 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨311, prime311⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13669 : Nat.Prime 13669 :=
  primeOfLucas 13669 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime16381 : Nat.Prime 16381 :=
  primeOfLucas 16381 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime17509 : Nat.Prime 17509 :=
  primeOfLucas 17509 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1459, prime1459⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime19891 : Nat.Prime 19891 :=
  primeOfLucas 19891 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime21871 : Nat.Prime 21871 :=
  primeOfLucas 21871 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime22273 : Nat.Prime 22273 :=
  primeOfLucas 22273 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime26161 : Nat.Prime 26161 :=
  primeOfLucas 26161 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime31051 : Nat.Prime 31051 :=
  primeOfLucas 31051 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime55511 : Nat.Prime 55511 :=
  primeOfLucas 55511 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime59417 : Nat.Prime 59417 :=
  primeOfLucas 59417 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨1061, prime1061⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime87281 : Nat.Prime 87281 :=
  primeOfLucas 87281 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1091, prime1091⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime127241 : Nat.Prime 127241 :=
  primeOfLucas 127241 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨3181, prime3181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime149491 : Nat.Prime 149491 :=
  primeOfLucas 149491 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime156967 : Nat.Prime 156967 :=
  primeOfLucas 156967 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨26161, prime26161⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime590923 : Nat.Prime 590923 :=
  primeOfLucas 590923 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨353, prime353⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime703903 : Nat.Prime 703903 :=
  primeOfLucas 703903 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨67, prime67⟩, ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime735043 : Nat.Prime 735043 :=
  primeOfLucas 735043 7
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨37, prime37⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime890237 : Nat.Prime 890237 :=
  primeOfLucas 890237 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨457, prime457⟩, ⟨487, prime487⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2940173 : Nat.Prime 2940173 :=
  primeOfLucas 2940173 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨735043, prime735043⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime20389207 : Nat.Prime 20389207 :=
  primeOfLucas 20389207 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨53, prime53⟩, ⟨97, prime97⟩, ⟨661, prime661⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime29293597 : Nat.Prime 29293597 :=
  primeOfLucas 29293597 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨47, prime47⟩, ⟨199, prime199⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime109871423 : Nat.Prime 109871423 :=
  primeOfLucas 109871423 5
    [⟨2, prime2⟩, ⟨4019, prime4019⟩, ⟨13669, prime13669⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2646789683 : Nat.Prime 2646789683 :=
  primeOfLucas 2646789683 2
    [⟨2, prime2⟩, ⟨22273, prime22273⟩, ⟨59417, prime59417⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3482715191 : Nat.Prime 3482715191 :=
  primeOfLucas 3482715191 29
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17509, prime17509⟩, ⟨19891, prime19891⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5234036659 : Nat.Prime 5234036659 :=
  primeOfLucas 5234036659 10
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨197, prime197⟩, ⟨857, prime857⟩, ⟨5167, prime5167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime8382272023 : Nat.Prime 8382272023 :=
  primeOfLucas 8382272023 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨8389, prime8389⟩, ⟨55511, prime55511⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime75983172799 : Nat.Prime 75983172799 :=
  primeOfLucas 75983172799 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨11161, prime11161⟩, ⟨87281, prime87281⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime366610091359 : Nat.Prime 366610091359 :=
  primeOfLucas 366610091359 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨59, prime59⟩, ⟨73, prime73⟩, ⟨181, prime181⟩, ⟨11197, prime11197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3474831699359 : Nat.Prime 3474831699359 :=
  primeOfLucas 3474831699359 11
    [⟨2, prime2⟩, ⟨590923, prime590923⟩, ⟨2940173, prime2940173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1352846785083187 : Nat.Prime 1352846785083187 :=
  primeOfLucas 1352846785083187 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨101, prime101⟩, ⟨641, prime641⟩, ⟨3482715191, prime3482715191⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime15064591396749221 : Nat.Prime 15064591396749221 :=
  primeOfLucas 15064591396749221 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨37, prime37⟩, ⟨487, prime487⟩, ⟨1427, prime1427⟩, ⟨29293597, prime29293597⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23593534985817491 : Nat.Prime 23593534985817491 :=
  primeOfLucas 23593534985817491 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨31051, prime31051⟩, ⟨75983172799, prime75983172799⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2620429215089282353 : Nat.Prime 2620429215089282353 :=
  primeOfLucas 2620429215089282353 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨1013, prime1013⟩, ⟨366610091359, prime366610091359⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1170977863441656056113 : Nat.Prime 1170977863441656056113 :=
  primeOfLucas 1170977863441656056113 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨107, prime107⟩, ⟨21871, prime21871⟩, ⟨3474831699359, prime3474831699359⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime78572879035003693344205781 : Nat.Prime 78572879035003693344205781 :=
  primeOfLucas 78572879035003693344205781 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨37, prime37⟩, ⟨487, prime487⟩, ⟨9241, prime9241⟩, ⟨23593534985817491, prime23593534985817491⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime765127390408075650743952748313 : Nat.Prime 765127390408075650743952748313 :=
  primeOfLucas 765127390408075650743952748313 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨31, prime31⟩, ⟨487, prime487⟩, ⟨127241, prime127241⟩, ⟨2620429215089282353, prime2620429215089282353⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime33343791891038659689049690719331 : Nat.Prime 33343791891038659689049690719331 :=
  primeOfLucas 33343791891038659689049690719331 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨156967, prime156967⟩, ⟨5234036659, prime5234036659⟩, ⟨1352846785083187, prime1352846785083187⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime43606879892485863631197356078278763527729 : Nat.Prime 43606879892485863631197356078278763527729 :=
  primeOfLucas 43606879892485863631197356078278763527729 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨487, prime487⟩, ⟨703903, prime703903⟩, ⟨20389207, prime20389207⟩, ⟨1170977863441656056113, prime1170977863441656056113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime338185169333173240514923562972860728644080494968033 : Nat.Prime 338185169333173240514923562972860728644080494968033 :=
  primeOfLucas 338185169333173240514923562972860728644080494968033 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨23, prime23⟩, ⟨839, prime839⟩, ⟨149491, prime149491⟩, ⟨109871423, prime109871423⟩, ⟨33343791891038659689049690719331, prime33343791891038659689049690719331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4594583710560491645635751526549285859358477604635696339 : Nat.Prime 4594583710560491645635751526549285859358477604635696339 :=
  primeOfLucas 4594583710560491645635751526549285859358477604635696339 2
    [⟨2, prime2⟩, ⟨6793, prime6793⟩, ⟨338185169333173240514923562972860728644080494968033, prime338185169333173240514923562972860728644080494968033⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6144793408643039671781838523123136564262878350989411988346808108641719181 : Nat.Prime 6144793408643039671781838523123136564262878350989411988346808108641719181 :=
  primeOfLucas 6144793408643039671781838523123136564262878350989411988346808108641719181 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨487, prime487⟩, ⟨16381, prime16381⟩, ⟨8382272023, prime8382272023⟩, ⟨4594583710560491645635751526549285859358477604635696339, prime4594583710560491645635751526549285859358477604635696339⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def known974 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨1949, prime1949⟩, ⟨7793, prime7793⟩, ⟨890237, prime890237⟩,
   ⟨15064591396749221, prime15064591396749221⟩, ⟨78572879035003693344205781, prime78572879035003693344205781⟩, ⟨765127390408075650743952748313, prime765127390408075650743952748313⟩, ⟨43606879892485863631197356078278763527729, prime43606879892485863631197356078278763527729⟩,
   ⟨6144793408643039671781838523123136564262878350989411988346808108641719181, prime6144793408643039671781838523123136564262878350989411988346808108641719181⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactor974 : ℕ :=
  9731897901257744464208077526282782988129079026661029273172653543534128886917452489880241039129

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def scalar974 : ZMod cofactor974 :=
  5129621133840289154819719860187845382714764620156570939902436915135943590844624957630154019426

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadratic974 : QuadraticAlgebra (ZMod cofactor974) 24 0 :=
  ⟨6236462002696346499015216526651050282550192507140755629960835812161303697381525878600313338449,
   1753428031614858026186394117300429506586339430887354524105527840109509258112587421379151852913⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem scalarOrder974 {p : ℕ} (hp : p.Prime) (h : p ∣ cofactor974) :
    21174317464 ∣ p - 1 :=
  scalarOrderDivides scalar974 (by decide +kernel) hp h (by decide)
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2646789683, prime2646789683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactor974_modEight {p : ℕ} (hp : p.Prime) (h : p ∣ cofactor974) :
    p % 8 = 1 := by
  have h8 := (by decide : 8 ∣ 21174317464).trans (scalarOrder974 hp h)
  have hpos := hp.pos
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticOrder974 {p : ℕ} (hp : p.Prime) (h : p ∣ cofactor974) :
    581 ∣ p - 1 ∨ 581 ∣ p + 1 := by
  have h8 := cofactor974_modEight hp h
  exact quadraticOrderSigns (d := 24) quadratic974
    (by decide +kernel) hp h (by omega) (by decide +kernel) (by decide)
    [⟨7, prime7⟩, ⟨83, prime83⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rejectMixed974 {p q n : ℕ} (hp : p.Prime)
    (hpD : p ∣ cofactor974) (hqbig : 73 < q) (hq : q ∈ factorValues known974)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) : False := by
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rw [Nat.mul_mod, cofactor974_modEight hp hpD, one_mul, Nat.mod_mod] at h8
  have checked : ∀ t ∈ factorValues known974, 73 < t → t % 8 = 5 →
      eulerRejects 2646789683 (t - 4) ∨
        ((eulerRejects 7 (t - 4) ∨ eulerRejects 83 (t - 4)) ∧
          (eulerRejects 7 (6 * t - 4) ∨ eulerRejects 83 (82 * t - 4))) := by
    decide +kernel
  rcases checked q hq hqbig h8 with hc | ⟨hm, hp'⟩
  · exact rejectFromResidue974 prime2646789683 (by decide)
      (modEqOfDvdPred hp.pos ((by decide : 2646789683 ∣ 21174317464).trans (scalarOrder974 hp hpD)))
      (by omega) (by simpa only [one_mul] using hc) he
  · rcases quadraticOrder974 hp hpD with hlo | hhi
    · rcases hm with h | h
      · exact rejectFromResidue974 prime7 (by decide)
          (modEqOfDvdPred hp.pos ((by decide : 7 ∣ 581).trans hlo))
          (by omega) (by simpa only [one_mul] using h) he
      · exact rejectFromResidue974 prime83 (by decide)
          (modEqOfDvdPred hp.pos ((by decide : 83 ∣ 581).trans hlo))
          (by omega) (by simpa only [one_mul] using h) he
    · rcases hp' with h | h
      · exact rejectFromResidue974 prime7 (by decide)
          (modEqOfDvdSucc (by decide) ((by decide : 7 ∣ 581).trans hhi))
          (by omega) h he
      · exact rejectFromResidue974 prime83 (by decide)
          (modEqOfDvdSucc (by decide) ((by decide : 83 ∣ 581).trans hhi))
          (by omega) h he

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem classify974 {p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 974 + 1) :
    p ∈ factorValues known974 ∨ p ∣ cofactor974 := by
  have hfac : 2 ^ 974 + 1 = (factorValues known974).prod * cofactor974 := by decide +kernel
  rw [hfac, hp.dvd_mul] at h
  exact h.imp (prime_mem_factors hp known974) id

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem no_divisor_search_pair_974 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ 974 + 1) (hqk : q ∣ 2 ^ 974 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 974 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have hqbig : 73 < q := by omega
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rcases classify974 hp hpk with ha | ha <;> rcases classify974 hq hqk with hb | hb
  · have checked : ∀ a ∈ factorValues known974, ∀ b ∈ factorValues known974,
        73 < a → a ≤ b → 974 ∣ Nat.gcd ((a - 1) / 2) ((b - 1) / 2) →
          (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by decide +kernel
    have hno := checked p ha q hb hpbig hpq hg h8
    rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
    exact hno rfl
  · exact rejectMixed974 hq hb hpbig ha hn (by simpa only [Nat.mul_comm] using he)
  · exact rejectMixed974 hp ha hqbig hb hn he
  · rw [Nat.mul_mod, cofactor974_modEight hp ha, cofactor974_modEight hq hb] at h8
    omega

end Range3.At974

namespace Range3.At978

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem oddSquareAddFour (n : ℕ) (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hn
  interval_cases hrem : n % 8 <;> simp_all

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeModFour {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ 4 + n ^ 2) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have twoNe : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hdiv)
  have hzero := (ZMod.natCast_eq_zero_iff (4 + n ^ 2) p).mpr hd
  push_cast at hzero
  have hneg : (n : ZMod p) ^ 2 = -(2 : ZMod p) ^ 2 := by linear_combination hzero
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' twoNe hneg
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Modular restrictions shared by the cofactor bound and the finite divisor check. -/
private theorem divisor_search_constraints {k p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) :
    k % 4 = 2 ∧ 2 * k ∣ n ^ 2 + 3 := by
  have hqp4 := primeModFour hp (by omega) (he ▸ dvd_mul_right p q)
  have hqq4 := primeModFour hq (by omega) (he ▸ dvd_mul_left q p)
  have prod8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hpd : k ∣ (p - 1) / 2 := hg ▸ Nat.gcd_dvd_left _ _
  have hqd : k ∣ (q - 1) / 2 := hg ▸ Nat.gcd_dvd_right _ _
  have hkEven : 2 ∣ k := hg ▸ Nat.dvd_gcd (by omega) (by omega)
  have hkNotFour : ¬ 4 ∣ k := by
    intro h
    have hpdiv := h.trans hpd
    have hqdiv := h.trans hqd
    have hpOne : p % 8 = 1 := by omega
    have hqOne : q % 8 = 1 := by omega
    have hab : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hpOne, hqOne]
    omega
  have hkp : 2 * k ∣ p - 1 := by
    obtain ⟨w, hw⟩ := hpd
    refine ⟨w, ?_⟩
    have hexact : p - 1 = 2 * ((p - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hkq : 2 * k ∣ q - 1 := by
    obtain ⟨w, hw⟩ := hqd
    refine ⟨w, ?_⟩
    have hexact : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hpmod : 1 ≡ p [MOD 2 * k] := (Nat.modEq_iff_dvd' hp.pos).2 hkp
  have hqmod : 1 ≡ q [MOD 2 * k] := (Nat.modEq_iff_dvd' hq.pos).2 hkq
  have hmod : 1 ≡ 4 + n ^ 2 [MOD 2 * k] := by
    simpa only [one_mul, he] using hpmod.mul hqmod
  have hdiv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4 + n ^ 2)).1 hmod
  exact ⟨by omega, by simpa only [show 4 + n ^ 2 - 1 = n ^ 2 + 3 by omega] using hdiv⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private abbrev PrimeFactor := {p : ℕ // p.Prime}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def factorValues (factors : List PrimeFactor) : List ℕ :=
  factors.map Subtype.val

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def eulerRejects (r s : ℕ) : Prop :=
  let residue := npowBinRec ((r - 1) / 2) (s : ZMod r)
  residue ≠ 0 ∧ residue ≠ 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (r s : ℕ) : Decidable (eulerRejects r s) := by
  unfold eulerRejects
  infer_instance

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem incompatibleResidue {r k n : ℕ} (hr : 0 < r)
    (hdiv : r ∣ 2 * k) (hn : 2 * k ∣ n ^ 2 + 3)
    (hno : ∀ a : Fin r, (a.val ^ 2 + 3) % r ≠ 0) : False := by
  have heq : ((n % r) ^ 2 + 3) % r = (n ^ 2 + 3) % r :=
    ((Nat.mod_modEq n r).pow 2).add_right 3
  exact hno ⟨n % r, Nat.mod_lt _ hr⟩ (heq.trans (Nat.mod_eq_zero_of_dvd (hdiv.trans hn)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem castNeZeroOfCoprime {N p a : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (ha : Nat.Coprime a N) : (a : ZMod p) ≠ 0 := by
  intro h
  have hdiv := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).1 h) hpN
  rw [ha.gcd_eq_one] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdPred {p r : ℕ} (hp : 1 ≤ p) (hr : r ∣ p - 1) :
    p ≡ 1 [MOD r] :=
  ((Nat.modEq_iff_dvd' hp).2 hr).symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem zmodReduce_val {N p : ℕ} [NeZero N] (h : p ∣ N) (x : ZMod N) :
    ZMod.castHom h (ZMod p) x = (x.val : ZMod p) := by
  rw [← map_natCast (ZMod.castHom h (ZMod p)) x.val, ZMod.natCast_zmod_val]

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem doubleHalfDivisor978 {p : ℕ} (hp : p.Prime) (hpbig : 73 < p)
    (h : 978 ∣ (p - 1) / 2) : 1956 ∣ p - 1 := by
  have hodd := (hp.mod_two_eq_one_iff_ne_two).2 (by omega)
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  calc
    p - 1 = 2 * ((p - 1) / 2) := by omega
    _ = 1956 * a := by rw [ha, ← Nat.mul_assoc]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2 : Nat.Prime 2 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3 : Nat.Prime 3 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7 : Nat.Prime 7 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime61 : Nat.Prime 61 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime83 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime109 : Nat.Prime 109 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime131 : Nat.Prime 131 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime163 : Nat.Prime 163 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime193 : Nat.Prime 193 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime223 : Nat.Prime 223 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime269 : Nat.Prime 269 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime439 : Nat.Prime 439 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime607 : Nat.Prime 607 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime653 : Nat.Prime 653 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1049 : Nat.Prime 1049 :=
  primeOfLucas 1049 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2269 : Nat.Prime 2269 :=
  primeOfLucas 2269 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3229 : Nat.Prime 3229 :=
  primeOfLucas 3229 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨269, prime269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5987 : Nat.Prime 5987 :=
  primeOfLucas 5987 2
    [⟨2, prime2⟩, ⟨41, prime41⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9781 : Nat.Prime 9781 :=
  primeOfLucas 9781 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10531 : Nat.Prime 10531 :=
  primeOfLucas 10531 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime18439 : Nat.Prime 18439 :=
  primeOfLucas 18439 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨439, prime439⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23473 : Nat.Prime 23473 :=
  primeOfLucas 23473 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime48179 : Nat.Prime 48179 :=
  primeOfLucas 48179 6
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨17, prime17⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime87211 : Nat.Prime 87211 :=
  primeOfLucas 87211 13
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime135433 : Nat.Prime 135433 :=
  primeOfLucas 135433 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime162677 : Nat.Prime 162677 :=
  primeOfLucas 162677 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨67, prime67⟩, ⟨607, prime607⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime162751 : Nat.Prime 162751 :=
  primeOfLucas 162751 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime405659 : Nat.Prime 405659 :=
  primeOfLucas 405659 2
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨18439, prime18439⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3904249 : Nat.Prime 3904249 :=
  primeOfLucas 3904249 14
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨162677, prime162677⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4760363 : Nat.Prime 4760363 :=
  primeOfLucas 4760363 2
    [⟨2, prime2⟩, ⟨1049, prime1049⟩, ⟨2269, prime2269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7807049 : Nat.Prime 7807049 :=
  primeOfLucas 7807049 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨163, prime163⟩, ⟨5987, prime5987⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime272010961 : Nat.Prime 272010961 :=
  primeOfLucas 272010961 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨3229, prime3229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1396227421 : Nat.Prime 1396227421 :=
  primeOfLucas 1396227421 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨23, prime23⟩, ⟨48179, prime48179⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4826612561 : Nat.Prime 4826612561 :=
  primeOfLucas 4826612561 29
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨23, prime23⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime168007642969 : Nat.Prime 168007642969 :=
  primeOfLucas 168007642969 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨163, prime163⟩, ⟨3904249, prime3904249⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime45821391502379 : Nat.Prime 45821391502379 :=
  primeOfLucas 45821391502379 2
    [⟨2, prime2⟩, ⟨61, prime61⟩, ⟨269, prime269⟩, ⟨1396227421, prime1396227421⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime410598520605907 : Nat.Prime 410598520605907 :=
  primeOfLucas 410598520605907 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨83, prime83⟩, ⟨193, prime193⟩, ⟨10531, prime10531⟩, ⟨405659, prime405659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1279966048012066420189837 : Nat.Prime 1279966048012066420189837 :=
  primeOfLucas 1279966048012066420189837 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨163, prime163⟩, ⟨4760363, prime4760363⟩, ⟨45821391502379, prime45821391502379⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9716134201585679932947173 : Nat.Prime 9716134201585679932947173 :=
  primeOfLucas 9716134201585679932947173 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨163, prime163⟩, ⟨223, prime223⟩, ⟨162751, prime162751⟩, ⟨410598520605907, prime410598520605907⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11692013098647223345629483497433542615764159168513 : Nat.Prime 11692013098647223345629483497433542615764159168513 :=
  primeOfLucas 11692013098647223345629483497433542615764159168513 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨163, prime163⟩, ⟨87211, prime87211⟩, ⟨135433, prime135433⟩, ⟨272010961, prime272010961⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def known978 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨653, prime653⟩, ⟨9781, prime9781⟩,
   ⟨23473, prime23473⟩, ⟨7807049, prime7807049⟩, ⟨4826612561, prime4826612561⟩, ⟨168007642969, prime168007642969⟩,
   ⟨1279966048012066420189837, prime1279966048012066420189837⟩, ⟨9716134201585679932947173, prime9716134201585679932947173⟩, ⟨11692013098647223345629483497433542615764159168513, prime11692013098647223345629483497433542615764159168513⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactorA978 : ℕ :=
  350000113790274485117608195498144854771206594206143335374881117929449

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactorB978 : ℕ :=
  813672329919907795509032808672504412860070139160393241021029067559172251750472021321961

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def scalarA978 : ZMod cofactorA978 :=
  321963818360414800706791897958120381906785654632485970323069760072110

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def scalarB978 : ZMod cofactorB978 :=
  809780105360503524310321223478442490959451838643076054011087773960685280378550073487704

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem orderA978 {p : ℕ} (hp : p.Prime) (h : p ∣ cofactorA978) : 72 ∣ p - 1 :=
  scalarOrderDivides scalarA978 (by decide +kernel) hp h (by decide)
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem orderB978 {p : ℕ} (hp : p.Prime) (h : p ∣ cofactorB978) : 40 ∣ p - 1 :=
  scalarOrderDivides scalarB978 (by decide +kernel) hp h (by decide)
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactor978_modEight {p : ℕ} (hp : p.Prime)
    (h : p ∣ cofactorA978 ∨ p ∣ cofactorB978) : p % 8 = 1 := by
  have hd : 8 ∣ p - 1 := by
    rcases h with h | h
    · exact (by decide : 8 ∣ 72).trans (orderA978 hp h)
    · exact (by decide : 8 ∣ 40).trans (orderB978 hp h)
  have hpos := hp.pos
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem finiteResidueRejects978 {r p q n : ℕ} (hr : 0 < r)
    (hp : p ≡ 1 [MOD r]) (hno : ∀ b : Fin r, ¬ (4 + b.val ^ 2 ≡ q [MOD r]))
    (he : p * q = 4 + n ^ 2) : False := by
  have heq := hp.mul (Nat.ModEq.refl q)
  rw [he, one_mul] at heq
  exact hno ⟨n % r, Nat.mod_lt _ hr⟩
    (((Nat.ModEq.refl 4).add ((Nat.mod_modEq n r).pow 2)).trans heq)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rejectMixed978 {p q n : ℕ} (hp : p.Prime)
    (hd : p ∣ cofactorA978 ∨ p ∣ cofactorB978)
    (hqbig : 73 < q) (hq : q ∈ factorValues known978) (hqD : 1956 ∣ q - 1)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) : False := by
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rw [Nat.mul_mod, cofactor978_modEight hp hd, one_mul, Nat.mod_mod] at h8
  have checked : ∀ t ∈ factorValues known978, 73 < t → 1956 ∣ t - 1 → t % 8 = 5 →
      (∀ b : Fin 9, ¬ (4 + b.val ^ 2 ≡ t [MOD 9])) ∧
      (∀ b : Fin 5, ¬ (4 + b.val ^ 2 ≡ t [MOD 5])) := by decide +kernel
  have rejects := checked q hq hqbig hqD h8
  rcases hd with ha | hb
  · exact finiteResidueRejects978 (r := 9) (by decide)
      (modEqOfDvdPred hp.pos ((by decide : 9 ∣ 72).trans (orderA978 hp ha))) rejects.1 he
  · exact finiteResidueRejects978 (r := 5) (by decide)
      (modEqOfDvdPred hp.pos ((by decide : 5 ∣ 40).trans (orderB978 hp hb))) rejects.2 he

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem classify978 {p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 978 + 1) :
    p ∈ factorValues known978 ∨ (p ∣ cofactorA978 ∨ p ∣ cofactorB978) := by
  have hfac : 2 ^ 978 + 1 = (factorValues known978).prod * (cofactorA978 * cofactorB978) := by
    decide +kernel
  rw [hfac, hp.dvd_mul, hp.dvd_mul] at h
  exact h.imp (prime_mem_factors hp known978) id

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The half-gcd divisor case at 978 is excluded by two scalar orders. -/
theorem no_divisor_search_pair_978 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ 978 + 1) (hqk : q ∣ 2 ^ 978 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 978 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have hqbig : 73 < q := by omega
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rcases classify978 hp hpk with ha | ha <;> rcases classify978 hq hqk with hb | hb
  · have checked : ∀ a ∈ factorValues known978, ∀ b ∈ factorValues known978,
        73 < a → a ≤ b → 978 ∣ Nat.gcd ((a - 1) / 2) ((b - 1) / 2) →
          (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by decide +kernel
    have hno := checked p ha q hb hpbig hpq hg h8
    rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
    exact hno rfl
  · have hd := doubleHalfDivisor978 hp hpbig (hg.trans (Nat.gcd_dvd_left _ _))
    exact rejectMixed978 hq hb hpbig ha hd hn (by simpa only [Nat.mul_comm] using he)
  · have hd := doubleHalfDivisor978 hq hqbig (hg.trans (Nat.gcd_dvd_right _ _))
    exact rejectMixed978 hp ha hqbig hb hd hn he
  · rw [Nat.mul_mod, cofactor978_modEight hp ha, cofactor978_modEight hq hb] at h8
    omega

end Range3.At978

namespace Range3.At1022

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem oddSquareAddFour (n : ℕ) (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hn
  interval_cases hrem : n % 8 <;> simp_all

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeModFour {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hd : p ∣ 4 + n ^ 2) : p % 4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have twoNe : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hdiv)
  have hzero := (ZMod.natCast_eq_zero_iff (4 + n ^ 2) p).mpr hd
  push_cast at hzero
  have hneg : (n : ZMod p) ^ 2 = -(2 : ZMod p) ^ 2 := by linear_combination hzero
  have hne := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' twoNe hneg
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Modular restrictions shared by the cofactor bound and the finite divisor check. -/
private theorem divisor_search_constraints {k p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) :
    k % 4 = 2 ∧ 2 * k ∣ n ^ 2 + 3 := by
  have hqp4 := primeModFour hp (by omega) (he ▸ dvd_mul_right p q)
  have hqq4 := primeModFour hq (by omega) (he ▸ dvd_mul_left q p)
  have prod8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hpd : k ∣ (p - 1) / 2 := hg ▸ Nat.gcd_dvd_left _ _
  have hqd : k ∣ (q - 1) / 2 := hg ▸ Nat.gcd_dvd_right _ _
  have hkEven : 2 ∣ k := hg ▸ Nat.dvd_gcd (by omega) (by omega)
  have hkNotFour : ¬ 4 ∣ k := by
    intro h
    have hpdiv := h.trans hpd
    have hqdiv := h.trans hqd
    have hpOne : p % 8 = 1 := by omega
    have hqOne : q % 8 = 1 := by omega
    have hab : (p * q) % 8 = 1 := by rw [Nat.mul_mod, hpOne, hqOne]
    omega
  have hkp : 2 * k ∣ p - 1 := by
    obtain ⟨w, hw⟩ := hpd
    refine ⟨w, ?_⟩
    have hexact : p - 1 = 2 * ((p - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hkq : 2 * k ∣ q - 1 := by
    obtain ⟨w, hw⟩ := hqd
    refine ⟨w, ?_⟩
    have hexact : q - 1 = 2 * ((q - 1) / 2) := by omega
    rw [hexact, hw, mul_assoc]
  have hpmod : 1 ≡ p [MOD 2 * k] := (Nat.modEq_iff_dvd' hp.pos).2 hkp
  have hqmod : 1 ≡ q [MOD 2 * k] := (Nat.modEq_iff_dvd' hq.pos).2 hkq
  have hmod : 1 ≡ 4 + n ^ 2 [MOD 2 * k] := by
    simpa only [one_mul, he] using hpmod.mul hqmod
  have hdiv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 4 + n ^ 2)).1 hmod
  exact ⟨by omega, by simpa only [show 4 + n ^ 2 - 1 = n ^ 2 + 3 by omega] using hdiv⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private abbrev PrimeFactor := {p : ℕ // p.Prime}

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def factorValues (factors : List PrimeFactor) : List ℕ :=
  factors.map Subtype.val

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def eulerRejects (r s : ℕ) : Prop :=
  let residue := npowBinRec ((r - 1) / 2) (s : ZMod r)
  residue ≠ 0 ∧ residue ≠ 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (r s : ℕ) : Decidable (eulerRejects r s) := by
  unfold eulerRejects
  infer_instance

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem incompatibleResidue {r k n : ℕ} (hr : 0 < r)
    (hdiv : r ∣ 2 * k) (hn : 2 * k ∣ n ^ 2 + 3)
    (hno : ∀ a : Fin r, (a.val ^ 2 + 3) % r ≠ 0) : False := by
  have heq : ((n % r) ^ 2 + 3) % r = (n ^ 2 + 3) % r :=
    ((Nat.mod_modEq n r).pow 2).add_right 3
  exact hno ⟨n % r, Nat.mod_lt _ hr⟩ (heq.trans (Nat.mod_eq_zero_of_dvd (hdiv.trans hn)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem castNeZeroOfCoprime {N p a : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (ha : Nat.Coprime a N) : (a : ZMod p) ≠ 0 := by
  intro h
  have hdiv := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).1 h) hpN
  rw [ha.gcd_eq_one] at hdiv
  exact hp.ne_one (Nat.dvd_one.mp hdiv)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def mapQuadratic {R S : Type*} [CommRing R] [CommRing S] {d : R} {d' : S}
    (f : R →+* S) (h : f d = d') :
    QuadraticAlgebra R d 0 →+* QuadraticAlgebra S d' 0 where
  toFun x := ⟨f x.re, f x.im⟩
  map_one' := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero]
  map_zero' := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, map_zero]
  map_add' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        map_add, map_mul, h, zero_mul, add_zero]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadraticReduce {N p d : ℕ} (h : p ∣ N) :
    QuadraticAlgebra (ZMod N) (d : ZMod N) 0 →+*
      QuadraticAlgebra (ZMod p) (d : ZMod p) 0 :=
  mapQuadratic (ZMod.castHom h (ZMod p)) (map_natCast _ d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdPred {p r : ℕ} (hp : 1 ≤ p) (hr : r ∣ p - 1) :
    p ≡ 1 [MOD r] :=
  ((Nat.modEq_iff_dvd' hp).2 hr).symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem modEqOfDvdSucc {p r : ℕ} (hr : 1 ≤ r) (hd : r ∣ p + 1) :
    p ≡ r - 1 [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hr]
  simp [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareResidue {r p q n z : ℕ} (he : p * q = 4 + n ^ 2)
    (h : p * q ≡ z + 4 [MOD r]) : n ^ 2 ≡ z [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 4
  simpa only [Nat.add_comm (n ^ 2) 4, ← he] using h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem zmodReduce_val {N p : ℕ} [NeZero N] (h : p ∣ N) (x : ZMod N) :
    ZMod.castHom h (ZMod p) x = (x.val : ZMod p) := by
  rw [← map_natCast (ZMod.castHom h (ZMod p)) x.val, ZMod.natCast_zmod_val]

set_option maxRecDepth 18000 in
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

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadraticConjugate {R : Type*} [CommRing R] {d : R}
    (z : QuadraticAlgebra R d 0) : QuadraticAlgebra R d 0 := ⟨z.re, -z.im⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticReduce_conjugate {N p d : ℕ} (h : p ∣ N)
    (z : QuadraticAlgebra (ZMod N) (d : ZMod N) 0) :
    quadraticReduce h (quadraticConjugate z) = quadraticConjugate (quadraticReduce h z) := by
  apply QuadraticAlgebra.ext
  · rfl
  · exact map_neg (ZMod.castHom h (ZMod p)) z.im

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- Frobenius either fixes the quadratic algebra or acts by conjugation. -/
private theorem quadraticFrobeniusSigns {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hodd : p % 2 = 1) (hd : d ≠ 0) (z : QuadraticAlgebra (ZMod p) d 0) :
    z ^ p = z ∨ z ^ p = quadraticConjugate z := by
  let Q := QuadraticAlgebra (ZMod p) d 0
  let : CharP Q p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  let i : Q := ⟨0, 1⟩
  have hi : i ^ 2 = (QuadraticAlgebra.C d : Q) := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, pow_two, QuadraticAlgebra.C]
  let e := (p - 1) / 2
  have hHalf : e * 2 = p - 1 := by dsimp [e]; omega
  have hExp : p = 2 * e + 1 := by dsimp [e]; omega
  have hCoeff : (d ^ e) ^ 2 = 1 := by
    rw [← pow_mul, hHalf, ZMod.pow_card_sub_one_eq_one hd]
  have hiFrob : i ^ p = (QuadraticAlgebra.C (d ^ e) : Q) * i := calc
    i ^ p = i ^ (2 * e + 1) := congrArg (fun t : ℕ => i ^ t) hExp
    _ = _ := by rw [pow_succ, pow_mul, hi, ← QuadraticAlgebra.C_pow]
  have hz : z = (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i := by
    apply QuadraticAlgebra.ext <;> simp [Q, i, QuadraticAlgebra.C]
  have hf : z ^ p = (QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i ^ p := calc
    _ = ((QuadraticAlgebra.C z.re : Q) + QuadraticAlgebra.C z.im * i) ^ p :=
      congrArg (fun u : Q => u ^ p) hz
    _ = _ := by
      rw [add_pow_char, mul_pow, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow,
        ZMod.pow_card, ZMod.pow_card]
  rcases sq_eq_one_iff.mp hCoeff with h | h
  · left
    rw [hf, hiFrob, h, QuadraticAlgebra.C_one, one_mul, ← hz]
  · right
    have hiNeg : i ^ p = -i := by
      rw [hiFrob, h, QuadraticAlgebra.C_neg, QuadraticAlgebra.C_one, neg_mul, one_mul]
    rw [hf, hiNeg]
    apply QuadraticAlgebra.ext <;> simp [Q, i, quadraticConjugate, QuadraticAlgebra.C]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- A common norm-one witness puts its entire order on one side of p. -/
private theorem quadraticOrderSigns {N p d m : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hp : p.Prime) (hpN : p ∣ N) (hpodd : p % 2 = 1)
    (hd : Nat.Coprime d N) (hm : 0 < m)
    (factors : List PrimeFactor) (hfac : (factorValues factors).prod = m)
    (hnorm : x * quadraticConjugate x = 1) (hall : npowBinRec m x = 1)
    (hcop : ∀ r ∈ factorValues factors, Nat.Coprime (npowBinRec (m / r) x).im.val N) :
    m ∣ p - 1 ∨ m ∣ p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := quadraticReduce (d := d) hpN
  let y := f x
  have hy : y ^ m = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one, y] using congrArg f hall
  have hprod : y * quadraticConjugate y = 1 := by
    simpa only [map_mul, map_one, f, y, quadraticReduce_conjugate] using congrArg f hnorm
  have horder : orderOf y = m := by
    apply orderOf_eq_of_pow_and_pow_div_prime hm hy
    intro r hr hdiv hz
    have hmem := prime_mem_factors hr factors (hfac.symm ▸ hdiv)
    apply castNeZeroOfCoprime hp hpN (hcop r hmem)
    have hcoord : (f (npowBinRec (m / r) x)).im =
        ((npowBinRec (m / r) x).im.val : ZMod p) :=
      zmodReduce_val hpN _
    rw [← hcoord, binaryPower_eq, map_pow, show f x = y from rfl, hz, QuadraticAlgebra.im_one]
  rw [← horder]
  rcases quadraticFrobeniusSigns hpodd (castNeZeroOfCoprime hp hpN hd) y with hf | hf
  · left
    apply orderOf_dvd_of_pow_eq_one
    calc
      y ^ (p - 1) = y ^ (p - 1) * (y * quadraticConjugate y) := by rw [hprod, mul_one]
      _ = y ^ p * quadraticConjugate y := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos]
      _ = 1 := by rw [hf, hprod]
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, hf, mul_comm, hprod]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rejectFromResidue1022 {r a p q n : ℕ} (hr : r.Prime) (odd : r % 2 = 1)
    (hp : p ≡ a [MOD r]) (hsize : 4 ≤ a * q)
    (hno : eulerRejects r (a * q - 4)) (he : p * q = 4 + n ^ 2) : False :=
  nonSquareFromEuler hr odd hno (squareResidue he (by
    rw [Nat.sub_add_cancel hsize]
    exact hp.mul (Nat.ModEq.refl q)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem doubleHalfDivisor1022 {p : ℕ} (hp : p.Prime) (hpbig : 73 < p)
    (h : 1022 ∣ (p - 1) / 2) : 2044 ∣ p - 1 := by
  have hodd := (hp.mod_two_eq_one_iff_ne_two).2 (by omega)
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  calc
    p - 1 = 2 * ((p - 1) / 2) := by omega
    _ = 2044 * a := by rw [ha, ← Nat.mul_assoc]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2 : Nat.Prime 2 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3 : Nat.Prime 3 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5 : Nat.Prime 5 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7 : Nat.Prime 7 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11 : Nat.Prime 11 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13 : Nat.Prime 13 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime17 : Nat.Prime 17 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime31 : Nat.Prime 31 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime37 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime41 : Nat.Prime 41 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime59 : Nat.Prime 59 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime61 : Nat.Prime 61 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime67 : Nat.Prime 67 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime71 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime79 : Nat.Prime 79 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime83 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime109 : Nat.Prime 109 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime113 : Nat.Prime 113 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime131 : Nat.Prime 131 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime137 : Nat.Prime 137 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime139 : Nat.Prime 139 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime167 : Nat.Prime 167 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime173 : Nat.Prime 173 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime197 : Nat.Prime 197 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime239 : Nat.Prime 239 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime271 : Nat.Prime 271 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime293 : Nat.Prime 293 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime311 : Nat.Prime 311 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime313 : Nat.Prime 313 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime337 : Nat.Prime 337 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime383 : Nat.Prime 383 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime409 : Nat.Prime 409 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime521 : Nat.Prime 521 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime719 : Nat.Prime 719 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime751 : Nat.Prime 751 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime857 : Nat.Prime 857 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime953 : Nat.Prime 953 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1049 : Nat.Prime 1049 :=
  primeOfLucas 1049 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1259 : Nat.Prime 1259 :=
  primeOfLucas 1259 2
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1439 : Nat.Prime 1439 :=
  primeOfLucas 1439 7
    [⟨2, prime2⟩, ⟨719, prime719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1627 : Nat.Prime 1627 :=
  primeOfLucas 1627 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨271, prime271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1831 : Nat.Prime 1831 :=
  primeOfLucas 1831 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1913 : Nat.Prime 1913 :=
  primeOfLucas 1913 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨239, prime239⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2213 : Nat.Prime 2213 :=
  primeOfLucas 2213 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2243 : Nat.Prime 2243 :=
  primeOfLucas 2243 2
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2621 : Nat.Prime 2621 :=
  primeOfLucas 2621 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2713 : Nat.Prime 2713 :=
  primeOfLucas 2713 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨113, prime113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2741 : Nat.Prime 2741 :=
  primeOfLucas 2741 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6133 : Nat.Prime 6133 :=
  primeOfLucas 6133 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime8467 : Nat.Prime 8467 :=
  primeOfLucas 8467 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨83, prime83⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9929 : Nat.Prime 9929 :=
  primeOfLucas 9929 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11437 : Nat.Prime 11437 :=
  primeOfLucas 11437 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨953, prime953⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11491 : Nat.Prime 11491 :=
  primeOfLucas 11491 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨383, prime383⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime15727 : Nat.Prime 15727 :=
  primeOfLucas 15727 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2621, prime2621⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime17417 : Nat.Prime 17417 :=
  primeOfLucas 17417 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨311, prime311⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime18973 : Nat.Prime 18973 :=
  primeOfLucas 18973 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime37423 : Nat.Prime 37423 :=
  primeOfLucas 37423 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime56269 : Nat.Prime 56269 :=
  primeOfLucas 56269 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨521, prime521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime109097 : Nat.Prime 109097 :=
  primeOfLucas 109097 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨1049, prime1049⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime136949 : Nat.Prime 136949 :=
  primeOfLucas 136949 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨67, prime67⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime181981 : Nat.Prime 181981 :=
  primeOfLucas 181981 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨337, prime337⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime227363 : Nat.Prime 227363 :=
  primeOfLucas 227363 2
    [⟨2, prime2⟩, ⟨79, prime79⟩, ⟨1439, prime1439⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime238247 : Nat.Prime 238247 :=
  primeOfLucas 238247 5
    [⟨2, prime2⟩, ⟨139, prime139⟩, ⟨857, prime857⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime274489 : Nat.Prime 274489 :=
  primeOfLucas 274489 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11437, prime11437⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime350981 : Nat.Prime 350981 :=
  primeOfLucas 350981 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨23, prime23⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime531701 : Nat.Prime 531701 :=
  primeOfLucas 531701 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨409, prime409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime701963 : Nat.Prime 701963 :=
  primeOfLucas 701963 2
    [⟨2, prime2⟩, ⟨350981, prime350981⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7279241 : Nat.Prime 7279241 :=
  primeOfLucas 7279241 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨181981, prime181981⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime8104007 : Nat.Prime 8104007 :=
  primeOfLucas 8104007 5
    [⟨2, prime2⟩, ⟨1831, prime1831⟩, ⟨2213, prime2213⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime8810959 : Nat.Prime 8810959 :=
  primeOfLucas 8810959 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨37, prime37⟩, ⟨43, prime43⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10689221 : Nat.Prime 10689221 :=
  primeOfLucas 10689221 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨197, prime197⟩, ⟨2713, prime2713⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime12249407 : Nat.Prime 12249407 :=
  primeOfLucas 12249407 5
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨41, prime41⟩, ⟨11491, prime11491⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13824227 : Nat.Prime 13824227 :=
  primeOfLucas 13824227 2
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨531701, prime531701⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime14558483 : Nat.Prime 14558483 :=
  primeOfLucas 14558483 2
    [⟨2, prime2⟩, ⟨7279241, prime7279241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime21378443 : Nat.Prime 21378443 :=
  primeOfLucas 21378443 2
    [⟨2, prime2⟩, ⟨10689221, prime10689221⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime38780813 : Nat.Prime 38780813 :=
  primeOfLucas 38780813 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨73, prime73⟩, ⟨18973, prime18973⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime58775221 : Nat.Prime 58775221 :=
  primeOfLucas 58775221 19
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨71, prime71⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime107004929 : Nat.Prime 107004929 :=
  primeOfLucas 107004929 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨83, prime83⟩, ⟨1259, prime1259⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime256541317 : Nat.Prime 256541317 :=
  primeOfLucas 256541317 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨21378443, prime21378443⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime713120489 : Nat.Prime 713120489 :=
  primeOfLucas 713120489 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨1913, prime1913⟩, ⟨2741, prime2741⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1303592783 : Nat.Prime 1303592783 :=
  primeOfLucas 1303592783 5
    [⟨2, prime2⟩, ⟨17417, prime17417⟩, ⟨37423, prime37423⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1930398251 : Nat.Prime 1930398251 :=
  primeOfLucas 1930398251 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨701963, prime701963⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5136236593 : Nat.Prime 5136236593 :=
  primeOfLucas 5136236593 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨107004929, prime107004929⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime513623659301 : Nat.Prime 513623659301 :=
  primeOfLucas 513623659301 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5136236593, prime5136236593⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime816049082159 : Nat.Prime 816049082159 :=
  primeOfLucas 816049082159 11
    [⟨2, prime2⟩, ⟨313, prime313⟩, ⟨1303592783, prime1303592783⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1253161372513 : Nat.Prime 1253161372513 :=
  primeOfLucas 1253161372513 33
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨73, prime73⟩, ⟨1627, prime1627⟩, ⟨2243, prime2243⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2028060820549 : Nat.Prime 2028060820549 :=
  primeOfLucas 2028060820549 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨73, prime73⟩, ⟨12249407, prime12249407⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5351063951773 : Nat.Prime 5351063951773 :=
  primeOfLucas 5351063951773 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨1930398251, prime1930398251⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime19614556795003 : Nat.Prime 19614556795003 :=
  primeOfLucas 19614556795003 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨23, prime23⟩, ⟨751, prime751⟩, ⟨14558483, prime14558483⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime183740022061741 : Nat.Prime 183740022061741 :=
  primeOfLucas 183740022061741 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨23, prime23⟩, ⟨173, prime173⟩, ⟨256541317, prime256541317⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime649301712182209 : Nat.Prime 649301712182209 :=
  primeOfLucas 649301712182209 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨73, prime73⟩, ⟨15727, prime15727⟩, ⟨109097, prime109097⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime57802179370415939 : Nat.Prime 57802179370415939 :=
  primeOfLucas 57802179370415939 2
    [⟨2, prime2⟩, ⟨56269, prime56269⟩, ⟨513623659301, prime513623659301⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3971030046883817033 : Nat.Prime 3971030046883817033 :=
  primeOfLucas 3971030046883817033 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨79, prime79⟩, ⟨8810959, prime8810959⟩, ⟨713120489, prime713120489⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime57917783729156770879 : Nat.Prime 57917783729156770879 :=
  primeOfLucas 57917783729156770879 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨167, prime167⟩, ⟨57802179370415939, prime57802179370415939⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime83551365272047237967 : Nat.Prime 83551365272047237967 :=
  primeOfLucas 83551365272047237967 5
    [⟨2, prime2⟩, ⟨227363, prime227363⟩, ⟨183740022061741, prime183740022061741⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9444732965601851473921 : Nat.Prime 9444732965601851473921 :=
  primeOfLucas 9444732965601851473921 23
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨37, prime37⟩, ⟨73, prime73⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime29673421931954761522736935889142708934673077 : Nat.Prime 29673421931954761522736935889142708934673077 :=
  primeOfLucas 29673421931954761522736935889142708934673077 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨73, prime73⟩, ⟨57917783729156770879, prime57917783729156770879⟩, ⟨83551365272047237967, prime83551365272047237967⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime252034617015131423595449410423536569489098076053355833574552632139920437893909 : Nat.Prime 252034617015131423595449410423536569489098076053355833574552632139920437893909 :=
  primeOfLucas 252034617015131423595449410423536569489098076053355833574552632139920437893909 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨73, prime73⟩, ⟨8467, prime8467⟩, ⟨238247, prime238247⟩, ⟨13824227, prime13824227⟩, ⟨816049082159, prime816049082159⟩, ⟨5351063951773, prime5351063951773⟩, ⟨19614556795003, prime19614556795003⟩, ⟨3971030046883817033, prime3971030046883817033⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def known1022 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨293, prime293⟩,
   ⟨6133, prime6133⟩, ⟨9929, prime9929⟩, ⟨136949, prime136949⟩, ⟨38780813, prime38780813⟩,
   ⟨58775221, prime58775221⟩, ⟨1253161372513, prime1253161372513⟩, ⟨2028060820549, prime2028060820549⟩, ⟨649301712182209, prime649301712182209⟩,
   ⟨9444732965601851473921, prime9444732965601851473921⟩, ⟨29673421931954761522736935889142708934673077, prime29673421931954761522736935889142708934673077⟩, ⟨252034617015131423595449410423536569489098076053355833574552632139920437893909, prime252034617015131423595449410423536569489098076053355833574552632139920437893909⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactor1022 : ℕ :=
  4225138482725157825742026333221418246391395329817731277634892391765103250127013340575793441

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def scalar1022 : ZMod cofactor1022 :=
  748490608502911028145823781907590573620914463684211989740161656610252014112133906504547982

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def quadratic1022 : QuadraticAlgebra (ZMod cofactor1022) 3 0 :=
  ⟨308446290130333251062239383098468209361362300500083147890564486471437260135500287990172642,
   3312587260171523146907216339707145846033246497143062143933586610473600693537809954280473909⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem scalarOrder1022 {p : ℕ} (hp : p.Prime) (h : p ∣ cofactor1022) :
    324160280 ∣ p - 1 :=
  scalarOrderDivides scalar1022 (by decide +kernel) hp h (by decide)
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨8104007, prime8104007⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactor1022_modEight {p : ℕ} (hp : p.Prime) (h : p ∣ cofactor1022) :
    p % 8 = 1 := by
  have h8 := (by decide : 8 ∣ 324160280).trans (scalarOrder1022 hp h)
  have hpos := hp.pos
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticOrder1022 {p : ℕ} (hp : p.Prime) (h : p ∣ cofactor1022) :
    2354292153 ∣ p - 1 ∨ 2354292153 ∣ p + 1 := by
  have h8 := cofactor1022_modEight hp h
  exact quadraticOrderSigns (d := 3) quadratic1022
    (by decide +kernel) hp h (by omega) (by decide +kernel) (by decide)
    [⟨3, prime3⟩, ⟨3, prime3⟩, ⟨953, prime953⟩, ⟨274489, prime274489⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem rejectMixed1022 {p q n : ℕ} (hp : p.Prime)
    (hpD : p ∣ cofactor1022) (hqbig : 73 < q) (hq : q ∈ factorValues known1022)
    (hqD : 2044 ∣ q - 1) (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) : False := by
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rw [Nat.mul_mod, cofactor1022_modEight hp hpD, one_mul, Nat.mod_mod] at h8
  have checked : ∀ t ∈ factorValues known1022, 73 < t → 2044 ∣ t - 1 → t % 8 = 5 →
      eulerRejects 5 (t - 4) ∨ eulerRejects 8104007 (t - 4) ∨
        ((eulerRejects 953 (t - 4) ∨ eulerRejects 274489 (t - 4)) ∧
          (eulerRejects 953 (952 * t - 4) ∨ eulerRejects 274489 (274488 * t - 4) ∨
            ∀ b : Fin 9, ¬ (4 + b.val ^ 2 ≡ 8 * t [MOD 9]))) := by
    decide +kernel
  rcases checked q hq hqbig hqD h8 with h5 | h8104 | ⟨hpos, hneg⟩
  · exact rejectFromResidue1022 prime5 (by decide)
      (modEqOfDvdPred hp.pos ((by decide : 5 ∣ 324160280).trans (scalarOrder1022 hp hpD)))
      (by omega) (by simpa only [one_mul] using h5) he
  · exact rejectFromResidue1022 prime8104007 (by decide)
      (modEqOfDvdPred hp.pos ((by decide : 8104007 ∣ 324160280).trans (scalarOrder1022 hp hpD)))
      (by omega) (by simpa only [one_mul] using h8104) he
  · rcases quadraticOrder1022 hp hpD with hlo | hhi
    · rcases hpos with hr | hr
      · exact rejectFromResidue1022 prime953 (by decide)
          (modEqOfDvdPred hp.pos ((by decide : 953 ∣ 2354292153).trans hlo))
          (by omega) (by simpa only [one_mul] using hr) he
      · exact rejectFromResidue1022 prime274489 (by decide)
          (modEqOfDvdPred hp.pos ((by decide : 274489 ∣ 2354292153).trans hlo))
          (by omega) (by simpa only [one_mul] using hr) he
    · rcases hneg with hr | hr | hr
      · exact rejectFromResidue1022 prime953 (by decide)
          (modEqOfDvdSucc (by decide) ((by decide : 953 ∣ 2354292153).trans hhi))
          (by omega) hr he
      · exact rejectFromResidue1022 prime274489 (by decide)
          (modEqOfDvdSucc (by decide) ((by decide : 274489 ∣ 2354292153).trans hhi))
          (by omega) hr he
      · have hp9 := modEqOfDvdSucc (r := 9) (by decide) ((by decide : 9 ∣ 2354292153).trans hhi)
        have hres := hp9.mul (Nat.ModEq.refl q)
        rw [he] at hres
        exact hr ⟨n % 9, Nat.mod_lt _ (by decide)⟩
          (((Nat.ModEq.refl 4).add ((Nat.mod_modEq n 9).pow 2)).trans hres)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem classify1022 {p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 1022 + 1) :
    p ∈ factorValues known1022 ∨ p ∣ cofactor1022 := by
  have hfac : 2 ^ 1022 + 1 = (factorValues known1022).prod * cofactor1022 := by decide +kernel
  rw [hfac, hp.dvd_mul] at h
  exact h.imp (prime_mem_factors hp known1022) id

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The exclusion at 1022 only requires divisibility of the half-gcd. -/
theorem no_divisor_search_pair_of_dvd_gcd_1022 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ 1022 + 1) (hqk : q ∣ 2 ^ 1022 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 1022 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hn : n % 2 = 1) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have hqbig : 73 < q := by omega
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  rcases classify1022 hp hpk with ha | ha <;> rcases classify1022 hq hqk with hb | hb
  · have checked : ∀ a ∈ factorValues known1022, ∀ b ∈ factorValues known1022,
        73 < a → a ≤ b → 1022 ∣ Nat.gcd ((a - 1) / 2) ((b - 1) / 2) →
          (a * b) % 8 = 5 → (a * b - 4).sqrt ^ 2 ≠ a * b - 4 := by decide +kernel
    have hno := checked p ha q hb hpbig hpq hg h8
    rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
    exact hno rfl
  · have hd := doubleHalfDivisor1022 hp hpbig (hg.trans (Nat.gcd_dvd_left _ _))
    exact rejectMixed1022 hq hb hpbig ha hd hn (by simpa only [Nat.mul_comm] using he)
  · have hd := doubleHalfDivisor1022 hq hqbig (hg.trans (Nat.gcd_dvd_right _ _))
    exact rejectMixed1022 hp ha hqbig hb hd hn he
  · rw [Nat.mul_mod, cofactor1022_modEight hp ha, cofactor1022_modEight hq hb] at h8
    omega

end Range3.At1022

namespace Range3

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem oddSquareAddFour (n : ℕ) (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  rw [Nat.add_mod, Nat.pow_mod]
  have hb := Nat.mod_lt n (by decide : 0 < 8)
  have ho : n % 8 % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]; exact hn
  interval_cases hrem : n % 8 <;> simp_all

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def eligibleValues : List ℕ := [866, 878, 906, 914, 926, 938, 942, 962, 974, 978, 998, 1014, 1022]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def obstructionModulus : ℕ → ℕ
  | 858 => 11
  | 862 => 431
  | 870 => 5
  | 874 => 23
  | 882 => 9
  | 886 => 443
  | 890 => 5
  | 894 => 149
  | 898 => 449
  | 902 => 11
  | 910 => 5
  | 918 => 9
  | 922 => 461
  | 930 => 5
  | 934 => 467
  | 946 => 11
  | 950 => 5
  | 954 => 9
  | 958 => 479
  | 966 => 23
  | 970 => 5
  | 982 => 491
  | 986 => 17
  | 990 => 5
  | 994 => 71
  | 1002 => 167
  | 1006 => 503
  | 1010 => 5
  | 1018 => 509
  | _ => 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem residueSieve :
    ∀ d : Fin 1023, 854 < d.val → d.val % 4 = 2 → d.val ∉ eligibleValues →
      0 < obstructionModulus d.val ∧
      (2 * d.val) % obstructionModulus d.val = 0 ∧
      ∀ b : Fin (obstructionModulus d.val),
        (b.val ^ 2 + 3) % obstructionModulus d.val ≠ 0 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The finite divisor search for the interval ending at 1022. -/
theorem excludeRange3 {d p q n : ℕ}
    (lo : 854 < d) (hi : d ≤ 1022) (h4 : d % 4 = 2)
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ d + 1) (hqd : q ∣ 2 ^ d + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : d ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2))
    (hn : n % 2 = 1) (hdn : 2 * d ∣ n ^ 2 + 3) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have h8 : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have possible : d ∈ eligibleValues := by
    by_contra missing
    obtain ⟨positive, divides, noRoot⟩ := residueSieve ⟨d, by omega⟩ lo h4 missing
    let m := obstructionModulus d
    let residue : Fin m := ⟨n % m, Nat.mod_lt _ positive⟩
    have hz := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero divides).trans hdn)
    have eq : ((n % m) ^ 2 + 3) % m = (n ^ 2 + 3) % m :=
      ((Nat.mod_modEq n m).pow 2).add_right 3
    exact noRoot residue (eq.trans hz)
  simp only [eligibleValues, List.mem_cons, List.not_mem_nil, or_false] at possible
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Range3.At866.no_divisor_search_pair_866 hp hq hpd hqd hpbig hpq hg hn he
  · exact Range3.At878.no_divisor_search_pair_878 hp hq hpd hqd hpbig hpq hg hn he
  · exact Range3.Ordinary.exclude906 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range3.At914.exclude914 hp hq hpd hqd hpbig hpq hg hn he
  · exact Range3.At914.no_divisor_search_pair_926 hp hq hpd hqd hpbig hpq hg hn he
  · exact Range3.At938.no_divisor_search_pair_938 hp hq hpd hqd hpbig hpq hg hn he
  · exact Range3.Ordinary.exclude942 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range3.At962.no_divisor_search_pair_962 hp hq hpd hqd hpbig hpq hg hn he
  · exact Range3.At974.no_divisor_search_pair_974 hp hq hpd hqd hpbig hpq hg hn he
  · exact Range3.At978.no_divisor_search_pair_978 hp hq hpd hqd hpbig hpq hg hn he
  · exact Range3.Ordinary.exclude998 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range3.Ordinary.exclude1014 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range3.At1022.no_divisor_search_pair_of_dvd_gcd_1022 hp hq hpd hqd hpbig hpq hg hn he

end Range3

-- Step mo-239499.R2.H1.R1.H2.R2.H3
-- Credit: @Alienchisel

theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1_H2_R2.H3 := by
  intro d lo hi h4 p q hp hq hpd hqd hpbig hpq hg n hn hdn
  exact Range3.excludeRange3 lo hi h4 hp hq hpd hqd hpbig hpq hg hn hdn
