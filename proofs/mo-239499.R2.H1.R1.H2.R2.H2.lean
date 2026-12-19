import OMAReductions.R_mo_239499_R2_H1_R1_H2_R2
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Range2.Ordinary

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

private theorem prime127 : Nat.Prime 127 := by decide +kernel

private theorem prime131 : Nat.Prime 131 := by decide +kernel

private theorem prime137 : Nat.Prime 137 := by decide +kernel

private theorem prime139 : Nat.Prime 139 := by decide +kernel

private theorem prime149 : Nat.Prime 149 := by decide +kernel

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

private theorem prime211 : Nat.Prime 211 := by decide +kernel

private theorem prime223 : Nat.Prime 223 := by decide +kernel

private theorem prime227 : Nat.Prime 227 := by decide +kernel

private theorem prime229 : Nat.Prime 229 := by decide +kernel

private theorem prime233 : Nat.Prime 233 := by decide +kernel

private theorem prime239 : Nat.Prime 239 := by decide +kernel

private theorem prime241 : Nat.Prime 241 := by decide +kernel

private theorem prime251 : Nat.Prime 251 := by decide +kernel

private theorem prime257 : Nat.Prime 257 := by decide +kernel

private theorem prime263 : Nat.Prime 263 := by decide +kernel

private theorem prime269 : Nat.Prime 269 := by decide +kernel

private theorem prime271 : Nat.Prime 271 := by decide +kernel

private theorem prime277 : Nat.Prime 277 := by decide +kernel

private theorem prime281 : Nat.Prime 281 := by decide +kernel

private theorem prime283 : Nat.Prime 283 := by decide +kernel

private theorem prime293 : Nat.Prime 293 := by decide +kernel

private theorem prime307 : Nat.Prime 307 := by decide +kernel

private theorem prime311 : Nat.Prime 311 := by decide +kernel

private theorem prime313 : Nat.Prime 313 := by decide +kernel

private theorem prime317 : Nat.Prime 317 := by decide +kernel

private theorem prime331 : Nat.Prime 331 := by decide +kernel

private theorem prime337 : Nat.Prime 337 := by decide +kernel

private theorem prime347 : Nat.Prime 347 := by decide +kernel

private theorem prime349 : Nat.Prime 349 := by decide +kernel

private theorem prime353 : Nat.Prime 353 := by decide +kernel

private theorem prime359 : Nat.Prime 359 := by decide +kernel

private theorem prime367 : Nat.Prime 367 := by decide +kernel

private theorem prime373 : Nat.Prime 373 := by decide +kernel

private theorem prime379 : Nat.Prime 379 := by decide +kernel

private theorem prime383 : Nat.Prime 383 := by decide +kernel

private theorem prime389 : Nat.Prime 389 := by decide +kernel

private theorem prime401 : Nat.Prime 401 := by decide +kernel

private theorem prime409 : Nat.Prime 409 := by decide +kernel

private theorem prime419 : Nat.Prime 419 := by decide +kernel

private theorem prime421 : Nat.Prime 421 := by decide +kernel

private theorem prime433 : Nat.Prime 433 := by decide +kernel

private theorem prime439 : Nat.Prime 439 := by decide +kernel

private theorem prime443 : Nat.Prime 443 := by decide +kernel

private theorem prime449 : Nat.Prime 449 := by decide +kernel

private theorem prime457 : Nat.Prime 457 := by decide +kernel

private theorem prime461 : Nat.Prime 461 := by decide +kernel

private theorem prime463 : Nat.Prime 463 := by decide +kernel

private theorem prime479 : Nat.Prime 479 := by decide +kernel

private theorem prime487 : Nat.Prime 487 := by decide +kernel

private theorem prime491 : Nat.Prime 491 := by decide +kernel

private theorem prime499 : Nat.Prime 499 := by decide +kernel

private theorem prime503 : Nat.Prime 503 := by decide +kernel

private theorem prime509 : Nat.Prime 509 := by decide +kernel

private theorem prime521 : Nat.Prime 521 := by decide +kernel

private theorem prime541 : Nat.Prime 541 := by decide +kernel

private theorem prime547 : Nat.Prime 547 := by decide +kernel

private theorem prime557 : Nat.Prime 557 := by decide +kernel

private theorem prime563 : Nat.Prime 563 := by decide +kernel

private theorem prime569 : Nat.Prime 569 := by decide +kernel

private theorem prime571 : Nat.Prime 571 := by decide +kernel

private theorem prime577 : Nat.Prime 577 := by decide +kernel

private theorem prime587 : Nat.Prime 587 := by decide +kernel

private theorem prime593 : Nat.Prime 593 := by decide +kernel

private theorem prime599 : Nat.Prime 599 := by decide +kernel

private theorem prime601 : Nat.Prime 601 := by decide +kernel

private theorem prime607 : Nat.Prime 607 := by decide +kernel

private theorem prime631 : Nat.Prime 631 := by decide +kernel

private theorem prime641 : Nat.Prime 641 := by decide +kernel

private theorem prime643 : Nat.Prime 643 := by decide +kernel

private theorem prime647 : Nat.Prime 647 := by decide +kernel

private theorem prime661 : Nat.Prime 661 := by decide +kernel

private theorem prime673 : Nat.Prime 673 := by decide +kernel

private theorem prime677 : Nat.Prime 677 := by decide +kernel

private theorem prime683 : Nat.Prime 683 := by decide +kernel

private theorem prime691 : Nat.Prime 691 := by decide +kernel

private theorem prime701 : Nat.Prime 701 := by decide +kernel

private theorem prime709 : Nat.Prime 709 := by decide +kernel

private theorem prime719 : Nat.Prime 719 := by decide +kernel

private theorem prime727 : Nat.Prime 727 := by decide +kernel

private theorem prime733 : Nat.Prime 733 := by decide +kernel

private theorem prime739 : Nat.Prime 739 := by decide +kernel

private theorem prime743 : Nat.Prime 743 := by decide +kernel

private theorem prime761 : Nat.Prime 761 := by decide +kernel

private theorem prime769 : Nat.Prime 769 := by decide +kernel

private theorem prime773 : Nat.Prime 773 := by decide +kernel

private theorem prime797 : Nat.Prime 797 := by decide +kernel

private theorem prime809 : Nat.Prime 809 := by decide +kernel

private theorem prime811 : Nat.Prime 811 := by decide +kernel

private theorem prime821 : Nat.Prime 821 := by decide +kernel

private theorem prime823 : Nat.Prime 823 := by decide +kernel

private theorem prime827 : Nat.Prime 827 := by decide +kernel

private theorem prime839 : Nat.Prime 839 := by decide +kernel

private theorem prime853 : Nat.Prime 853 := by decide +kernel

private theorem prime857 : Nat.Prime 857 := by decide +kernel

private theorem prime859 : Nat.Prime 859 := by decide +kernel

private theorem prime863 : Nat.Prime 863 := by decide +kernel

private theorem prime877 : Nat.Prime 877 := by decide +kernel

private theorem prime883 : Nat.Prime 883 := by decide +kernel

private theorem prime887 : Nat.Prime 887 := by decide +kernel

private theorem prime907 : Nat.Prime 907 := by decide +kernel

private theorem prime911 : Nat.Prime 911 := by decide +kernel

private theorem prime919 : Nat.Prime 919 := by decide +kernel

private theorem prime929 : Nat.Prime 929 := by decide +kernel

private theorem prime953 : Nat.Prime 953 := by decide +kernel

private theorem prime967 : Nat.Prime 967 := by decide +kernel

private theorem prime983 : Nat.Prime 983 := by decide +kernel

private theorem prime991 : Nat.Prime 991 := by decide +kernel

private theorem prime997 : Nat.Prime 997 := by decide +kernel

private theorem prime1009 : Nat.Prime 1009 :=
  primeOfLucas 1009 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1013 : Nat.Prime 1013 :=
  primeOfLucas 1013 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1019 : Nat.Prime 1019 :=
  primeOfLucas 1019 2
    [⟨2, prime2⟩, ⟨509, prime509⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1021 : Nat.Prime 1021 :=
  primeOfLucas 1021 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1031 : Nat.Prime 1031 :=
  primeOfLucas 1031 14
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1033 : Nat.Prime 1033 :=
  primeOfLucas 1033 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1039 : Nat.Prime 1039 :=
  primeOfLucas 1039 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨173, prime173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1049 : Nat.Prime 1049 :=
  primeOfLucas 1049 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1069 : Nat.Prime 1069 :=
  primeOfLucas 1069 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1087 : Nat.Prime 1087 :=
  primeOfLucas 1087 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1093 : Nat.Prime 1093 :=
  primeOfLucas 1093 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1103 : Nat.Prime 1103 :=
  primeOfLucas 1103 5
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1117 : Nat.Prime 1117 :=
  primeOfLucas 1117 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1123 : Nat.Prime 1123 :=
  primeOfLucas 1123 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1151 : Nat.Prime 1151 :=
  primeOfLucas 1151 17
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1163 : Nat.Prime 1163 :=
  primeOfLucas 1163 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨83, prime83⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1181 : Nat.Prime 1181 :=
  primeOfLucas 1181 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1193 : Nat.Prime 1193 :=
  primeOfLucas 1193 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨149, prime149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1201 : Nat.Prime 1201 :=
  primeOfLucas 1201 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1217 : Nat.Prime 1217 :=
  primeOfLucas 1217 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1223 : Nat.Prime 1223 :=
  primeOfLucas 1223 5
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1229 : Nat.Prime 1229 :=
  primeOfLucas 1229 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨307, prime307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1231 : Nat.Prime 1231 :=
  primeOfLucas 1231 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1237 : Nat.Prime 1237 :=
  primeOfLucas 1237 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1249 : Nat.Prime 1249 :=
  primeOfLucas 1249 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1283 : Nat.Prime 1283 :=
  primeOfLucas 1283 2
    [⟨2, prime2⟩, ⟨641, prime641⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1289 : Nat.Prime 1289 :=
  primeOfLucas 1289 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1297 : Nat.Prime 1297 :=
  primeOfLucas 1297 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1301 : Nat.Prime 1301 :=
  primeOfLucas 1301 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1321 : Nat.Prime 1321 :=
  primeOfLucas 1321 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1367 : Nat.Prime 1367 :=
  primeOfLucas 1367 5
    [⟨2, prime2⟩, ⟨683, prime683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1373 : Nat.Prime 1373 :=
  primeOfLucas 1373 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1381 : Nat.Prime 1381 :=
  primeOfLucas 1381 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1409 : Nat.Prime 1409 :=
  primeOfLucas 1409 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1423 : Nat.Prime 1423 :=
  primeOfLucas 1423 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1429 : Nat.Prime 1429 :=
  primeOfLucas 1429 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1447 : Nat.Prime 1447 :=
  primeOfLucas 1447 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1451 : Nat.Prime 1451 :=
  primeOfLucas 1451 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1459 : Nat.Prime 1459 :=
  primeOfLucas 1459 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1481 : Nat.Prime 1481 :=
  primeOfLucas 1481 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1483 : Nat.Prime 1483 :=
  primeOfLucas 1483 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1487 : Nat.Prime 1487 :=
  primeOfLucas 1487 5
    [⟨2, prime2⟩, ⟨743, prime743⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1493 : Nat.Prime 1493 :=
  primeOfLucas 1493 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨373, prime373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1511 : Nat.Prime 1511 :=
  primeOfLucas 1511 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1523 : Nat.Prime 1523 :=
  primeOfLucas 1523 2
    [⟨2, prime2⟩, ⟨761, prime761⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1549 : Nat.Prime 1549 :=
  primeOfLucas 1549 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1553 : Nat.Prime 1553 :=
  primeOfLucas 1553 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1579 : Nat.Prime 1579 :=
  primeOfLucas 1579 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨263, prime263⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1583 : Nat.Prime 1583 :=
  primeOfLucas 1583 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨113, prime113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1597 : Nat.Prime 1597 :=
  primeOfLucas 1597 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1613 : Nat.Prime 1613 :=
  primeOfLucas 1613 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1621 : Nat.Prime 1621 :=
  primeOfLucas 1621 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1627 : Nat.Prime 1627 :=
  primeOfLucas 1627 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨271, prime271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1637 : Nat.Prime 1637 :=
  primeOfLucas 1637 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨409, prime409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1663 : Nat.Prime 1663 :=
  primeOfLucas 1663 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1669 : Nat.Prime 1669 :=
  primeOfLucas 1669 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨139, prime139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1697 : Nat.Prime 1697 :=
  primeOfLucas 1697 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1709 : Nat.Prime 1709 :=
  primeOfLucas 1709 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1721 : Nat.Prime 1721 :=
  primeOfLucas 1721 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1723 : Nat.Prime 1723 :=
  primeOfLucas 1723 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1733 : Nat.Prime 1733 :=
  primeOfLucas 1733 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨433, prime433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1831 : Nat.Prime 1831 :=
  primeOfLucas 1831 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1861 : Nat.Prime 1861 :=
  primeOfLucas 1861 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1931 : Nat.Prime 1931 :=
  primeOfLucas 1931 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨193, prime193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1951 : Nat.Prime 1951 :=
  primeOfLucas 1951 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1973 : Nat.Prime 1973 :=
  primeOfLucas 1973 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1979 : Nat.Prime 1979 :=
  primeOfLucas 1979 2
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1987 : Nat.Prime 1987 :=
  primeOfLucas 1987 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨331, prime331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2003 : Nat.Prime 2003 :=
  primeOfLucas 2003 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2039 : Nat.Prime 2039 :=
  primeOfLucas 2039 7
    [⟨2, prime2⟩, ⟨1019, prime1019⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2083 : Nat.Prime 2083 :=
  primeOfLucas 2083 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨347, prime347⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2089 : Nat.Prime 2089 :=
  primeOfLucas 2089 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2129 : Nat.Prime 2129 :=
  primeOfLucas 2129 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2153 : Nat.Prime 2153 :=
  primeOfLucas 2153 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨269, prime269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2203 : Nat.Prime 2203 :=
  primeOfLucas 2203 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨367, prime367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2207 : Nat.Prime 2207 :=
  primeOfLucas 2207 5
    [⟨2, prime2⟩, ⟨1103, prime1103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2251 : Nat.Prime 2251 :=
  primeOfLucas 2251 7
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2273 : Nat.Prime 2273 :=
  primeOfLucas 2273 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2281 : Nat.Prime 2281 :=
  primeOfLucas 2281 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2311 : Nat.Prime 2311 :=
  primeOfLucas 2311 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2333 : Nat.Prime 2333 :=
  primeOfLucas 2333 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2339 : Nat.Prime 2339 :=
  primeOfLucas 2339 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨167, prime167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2341 : Nat.Prime 2341 :=
  primeOfLucas 2341 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2371 : Nat.Prime 2371 :=
  primeOfLucas 2371 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2417 : Nat.Prime 2417 :=
  primeOfLucas 2417 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2447 : Nat.Prime 2447 :=
  primeOfLucas 2447 5
    [⟨2, prime2⟩, ⟨1223, prime1223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2459 : Nat.Prime 2459 :=
  primeOfLucas 2459 2
    [⟨2, prime2⟩, ⟨1229, prime1229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2473 : Nat.Prime 2473 :=
  primeOfLucas 2473 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2503 : Nat.Prime 2503 :=
  primeOfLucas 2503 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨139, prime139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2539 : Nat.Prime 2539 :=
  primeOfLucas 2539 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2593 : Nat.Prime 2593 :=
  primeOfLucas 2593 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2617 : Nat.Prime 2617 :=
  primeOfLucas 2617 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2633 : Nat.Prime 2633 :=
  primeOfLucas 2633 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2647 : Nat.Prime 2647 :=
  primeOfLucas 2647 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2671 : Nat.Prime 2671 :=
  primeOfLucas 2671 7
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2677 : Nat.Prime 2677 :=
  primeOfLucas 2677 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨223, prime223⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2683 : Nat.Prime 2683 :=
  primeOfLucas 2683 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨149, prime149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2687 : Nat.Prime 2687 :=
  primeOfLucas 2687 5
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2707 : Nat.Prime 2707 :=
  primeOfLucas 2707 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2719 : Nat.Prime 2719 :=
  primeOfLucas 2719 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2741 : Nat.Prime 2741 :=
  primeOfLucas 2741 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2749 : Nat.Prime 2749 :=
  primeOfLucas 2749 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨229, prime229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2753 : Nat.Prime 2753 :=
  primeOfLucas 2753 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2791 : Nat.Prime 2791 :=
  primeOfLucas 2791 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2801 : Nat.Prime 2801 :=
  primeOfLucas 2801 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2833 : Nat.Prime 2833 :=
  primeOfLucas 2833 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2843 : Nat.Prime 2843 :=
  primeOfLucas 2843 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2861 : Nat.Prime 2861 :=
  primeOfLucas 2861 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2887 : Nat.Prime 2887 :=
  primeOfLucas 2887 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2897 : Nat.Prime 2897 :=
  primeOfLucas 2897 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2927 : Nat.Prime 2927 :=
  primeOfLucas 2927 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2963 : Nat.Prime 2963 :=
  primeOfLucas 2963 2
    [⟨2, prime2⟩, ⟨1481, prime1481⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2969 : Nat.Prime 2969 :=
  primeOfLucas 2969 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2971 : Nat.Prime 2971 :=
  primeOfLucas 2971 10
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3019 : Nat.Prime 3019 :=
  primeOfLucas 3019 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨503, prime503⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3049 : Nat.Prime 3049 :=
  primeOfLucas 3049 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3191 : Nat.Prime 3191 :=
  primeOfLucas 3191 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3209 : Nat.Prime 3209 :=
  primeOfLucas 3209 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨401, prime401⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3221 : Nat.Prime 3221 :=
  primeOfLucas 3221 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3259 : Nat.Prime 3259 :=
  primeOfLucas 3259 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3329 : Nat.Prime 3329 :=
  primeOfLucas 3329 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3361 : Nat.Prime 3361 :=
  primeOfLucas 3361 22
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3373 : Nat.Prime 3373 :=
  primeOfLucas 3373 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨281, prime281⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3433 : Nat.Prime 3433 :=
  primeOfLucas 3433 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3461 : Nat.Prime 3461 :=
  primeOfLucas 3461 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨173, prime173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3467 : Nat.Prime 3467 :=
  primeOfLucas 3467 2
    [⟨2, prime2⟩, ⟨1733, prime1733⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3499 : Nat.Prime 3499 :=
  primeOfLucas 3499 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3539 : Nat.Prime 3539 :=
  primeOfLucas 3539 2
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3571 : Nat.Prime 3571 :=
  primeOfLucas 3571 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3583 : Nat.Prime 3583 :=
  primeOfLucas 3583 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨199, prime199⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3617 : Nat.Prime 3617 :=
  primeOfLucas 3617 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨113, prime113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3631 : Nat.Prime 3631 :=
  primeOfLucas 3631 15
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3677 : Nat.Prime 3677 :=
  primeOfLucas 3677 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨919, prime919⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3761 : Nat.Prime 3761 :=
  primeOfLucas 3761 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3851 : Nat.Prime 3851 :=
  primeOfLucas 3851 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3863 : Nat.Prime 3863 :=
  primeOfLucas 3863 5
    [⟨2, prime2⟩, ⟨1931, prime1931⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3881 : Nat.Prime 3881 :=
  primeOfLucas 3881 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3947 : Nat.Prime 3947 :=
  primeOfLucas 3947 2
    [⟨2, prime2⟩, ⟨1973, prime1973⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4019 : Nat.Prime 4019 :=
  primeOfLucas 4019 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4027 : Nat.Prime 4027 :=
  primeOfLucas 4027 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4079 : Nat.Prime 4079 :=
  primeOfLucas 4079 11
    [⟨2, prime2⟩, ⟨2039, prime2039⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4273 : Nat.Prime 4273 :=
  primeOfLucas 4273 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4373 : Nat.Prime 4373 :=
  primeOfLucas 4373 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1093, prime1093⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4547 : Nat.Prime 4547 :=
  primeOfLucas 4547 2
    [⟨2, prime2⟩, ⟨2273, prime2273⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4597 : Nat.Prime 4597 :=
  primeOfLucas 4597 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨383, prime383⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4643 : Nat.Prime 4643 :=
  primeOfLucas 4643 5
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨211, prime211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4657 : Nat.Prime 4657 :=
  primeOfLucas 4657 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4679 : Nat.Prime 4679 :=
  primeOfLucas 4679 11
    [⟨2, prime2⟩, ⟨2339, prime2339⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4793 : Nat.Prime 4793 :=
  primeOfLucas 4793 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨599, prime599⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4817 : Nat.Prime 4817 :=
  primeOfLucas 4817 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4861 : Nat.Prime 4861 :=
  primeOfLucas 4861 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4889 : Nat.Prime 4889 :=
  primeOfLucas 4889 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4909 : Nat.Prime 4909 :=
  primeOfLucas 4909 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨409, prime409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5021 : Nat.Prime 5021 :=
  primeOfLucas 5021 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨251, prime251⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5077 : Nat.Prime 5077 :=
  primeOfLucas 5077 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5101 : Nat.Prime 5101 :=
  primeOfLucas 5101 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5167 : Nat.Prime 5167 :=
  primeOfLucas 5167 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5233 : Nat.Prime 5233 :=
  primeOfLucas 5233 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5297 : Nat.Prime 5297 :=
  primeOfLucas 5297 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨331, prime331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5347 : Nat.Prime 5347 :=
  primeOfLucas 5347 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5393 : Nat.Prime 5393 :=
  primeOfLucas 5393 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨337, prime337⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5419 : Nat.Prime 5419 :=
  primeOfLucas 5419 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5431 : Nat.Prime 5431 :=
  primeOfLucas 5431 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5441 : Nat.Prime 5441 :=
  primeOfLucas 5441 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5479 : Nat.Prime 5479 :=
  primeOfLucas 5479 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨83, prime83⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5507 : Nat.Prime 5507 :=
  primeOfLucas 5507 2
    [⟨2, prime2⟩, ⟨2753, prime2753⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5569 : Nat.Prime 5569 :=
  primeOfLucas 5569 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5581 : Nat.Prime 5581 :=
  primeOfLucas 5581 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5659 : Nat.Prime 5659 :=
  primeOfLucas 5659 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5669 : Nat.Prime 5669 :=
  primeOfLucas 5669 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5783 : Nat.Prime 5783 :=
  primeOfLucas 5783 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5821 : Nat.Prime 5821 :=
  primeOfLucas 5821 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5927 : Nat.Prime 5927 :=
  primeOfLucas 5927 5
    [⟨2, prime2⟩, ⟨2963, prime2963⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5939 : Nat.Prime 5939 :=
  primeOfLucas 5939 2
    [⟨2, prime2⟩, ⟨2969, prime2969⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6007 : Nat.Prime 6007 :=
  primeOfLucas 6007 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6217 : Nat.Prime 6217 :=
  primeOfLucas 6217 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6607 : Nat.Prime 6607 :=
  primeOfLucas 6607 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨367, prime367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6763 : Nat.Prime 6763 :=
  primeOfLucas 6763 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6947 : Nat.Prime 6947 :=
  primeOfLucas 6947 2
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨151, prime151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7369 : Nat.Prime 7369 :=
  primeOfLucas 7369 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨307, prime307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7433 : Nat.Prime 7433 :=
  primeOfLucas 7433 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨929, prime929⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7523 : Nat.Prime 7523 :=
  primeOfLucas 7523 2
    [⟨2, prime2⟩, ⟨3761, prime3761⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7541 : Nat.Prime 7541 :=
  primeOfLucas 7541 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7681 : Nat.Prime 7681 :=
  primeOfLucas 7681 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7703 : Nat.Prime 7703 :=
  primeOfLucas 7703 5
    [⟨2, prime2⟩, ⟨3851, prime3851⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7741 : Nat.Prime 7741 :=
  primeOfLucas 7741 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7793 : Nat.Prime 7793 :=
  primeOfLucas 7793 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨487, prime487⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8087 : Nat.Prime 8087 :=
  primeOfLucas 8087 5
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨311, prime311⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8089 : Nat.Prime 8089 :=
  primeOfLucas 8089 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨337, prime337⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8377 : Nat.Prime 8377 :=
  primeOfLucas 8377 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨349, prime349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8429 : Nat.Prime 8429 :=
  primeOfLucas 8429 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8467 : Nat.Prime 8467 :=
  primeOfLucas 8467 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨83, prime83⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8681 : Nat.Prime 8681 :=
  primeOfLucas 8681 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8863 : Nat.Prime 8863 :=
  primeOfLucas 8863 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨211, prime211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9157 : Nat.Prime 9157 :=
  primeOfLucas 9157 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9461 : Nat.Prime 9461 :=
  primeOfLucas 9461 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9817 : Nat.Prime 9817 :=
  primeOfLucas 9817 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨409, prime409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9883 : Nat.Prime 9883 :=
  primeOfLucas 9883 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10009 : Nat.Prime 10009 :=
  primeOfLucas 10009 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨139, prime139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10243 : Nat.Prime 10243 :=
  primeOfLucas 10243 7
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨569, prime569⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10427 : Nat.Prime 10427 :=
  primeOfLucas 10427 2
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨401, prime401⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10589 : Nat.Prime 10589 :=
  primeOfLucas 10589 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2647, prime2647⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10733 : Nat.Prime 10733 :=
  primeOfLucas 10733 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2683, prime2683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10837 : Nat.Prime 10837 :=
  primeOfLucas 10837 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10883 : Nat.Prime 10883 :=
  primeOfLucas 10883 2
    [⟨2, prime2⟩, ⟨5441, prime5441⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11887 : Nat.Prime 11887 :=
  primeOfLucas 11887 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨283, prime283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11933 : Nat.Prime 11933 :=
  primeOfLucas 11933 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨157, prime157⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11971 : Nat.Prime 11971 :=
  primeOfLucas 11971 10
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12281 : Nat.Prime 12281 :=
  primeOfLucas 12281 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨307, prime307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12289 : Nat.Prime 12289 :=
  primeOfLucas 12289 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12301 : Nat.Prime 12301 :=
  primeOfLucas 12301 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12619 : Nat.Prime 12619 :=
  primeOfLucas 12619 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨701, prime701⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12697 : Nat.Prime 12697 :=
  primeOfLucas 12697 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12973 : Nat.Prime 12973 :=
  primeOfLucas 12973 14
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13033 : Nat.Prime 13033 :=
  primeOfLucas 13033 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13411 : Nat.Prime 13411 :=
  primeOfLucas 13411 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨149, prime149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13457 : Nat.Prime 13457 :=
  primeOfLucas 13457 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨29, prime29⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13681 : Nat.Prime 13681 :=
  primeOfLucas 13681 22
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13763 : Nat.Prime 13763 :=
  primeOfLucas 13763 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨983, prime983⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13997 : Nat.Prime 13997 :=
  primeOfLucas 13997 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3499, prime3499⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14149 : Nat.Prime 14149 :=
  primeOfLucas 14149 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14449 : Nat.Prime 14449 :=
  primeOfLucas 14449 22
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14767 : Nat.Prime 14767 :=
  primeOfLucas 14767 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14831 : Nat.Prime 14831 :=
  primeOfLucas 14831 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1483, prime1483⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15271 : Nat.Prime 15271 :=
  primeOfLucas 15271 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨509, prime509⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15473 : Nat.Prime 15473 :=
  primeOfLucas 15473 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨967, prime967⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15889 : Nat.Prime 15889 :=
  primeOfLucas 15889 21
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨331, prime331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15907 : Nat.Prime 15907 :=
  primeOfLucas 15907 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16301 : Nat.Prime 16301 :=
  primeOfLucas 16301 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16519 : Nat.Prime 16519 :=
  primeOfLucas 16519 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2753, prime2753⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16693 : Nat.Prime 16693 :=
  primeOfLucas 16693 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16787 : Nat.Prime 16787 :=
  primeOfLucas 16787 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16811 : Nat.Prime 16811 :=
  primeOfLucas 16811 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨41, prime41⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17167 : Nat.Prime 17167 :=
  primeOfLucas 17167 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2861, prime2861⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17203 : Nat.Prime 17203 :=
  primeOfLucas 17203 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨47, prime47⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17383 : Nat.Prime 17383 :=
  primeOfLucas 17383 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2897, prime2897⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17539 : Nat.Prime 17539 :=
  primeOfLucas 17539 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17987 : Nat.Prime 17987 :=
  primeOfLucas 17987 5
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨23, prime23⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18061 : Nat.Prime 18061 :=
  primeOfLucas 18061 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18401 : Nat.Prime 18401 :=
  primeOfLucas 18401 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18457 : Nat.Prime 18457 :=
  primeOfLucas 18457 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨769, prime769⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18493 : Nat.Prime 18493 :=
  primeOfLucas 18493 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18797 : Nat.Prime 18797 :=
  primeOfLucas 18797 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨37, prime37⟩, ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime19013 : Nat.Prime 19013 :=
  primeOfLucas 19013 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime19141 : Nat.Prime 19141 :=
  primeOfLucas 19141 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime19727 : Nat.Prime 19727 :=
  primeOfLucas 19727 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨1409, prime1409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime20269 : Nat.Prime 20269 :=
  primeOfLucas 20269 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨563, prime563⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime20369 : Nat.Prime 20369 :=
  primeOfLucas 20369 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime20857 : Nat.Prime 20857 :=
  primeOfLucas 20857 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨79, prime79⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22277 : Nat.Prime 22277 :=
  primeOfLucas 22277 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5569, prime5569⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22541 : Nat.Prime 22541 :=
  primeOfLucas 22541 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22621 : Nat.Prime 22621 :=
  primeOfLucas 22621 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22877 : Nat.Prime 22877 :=
  primeOfLucas 22877 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime23017 : Nat.Prime 23017 :=
  primeOfLucas 23017 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime24281 : Nat.Prime 24281 :=
  primeOfLucas 24281 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨607, prime607⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime24793 : Nat.Prime 24793 :=
  primeOfLucas 24793 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1033, prime1033⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25163 : Nat.Prime 25163 :=
  primeOfLucas 25163 2
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨547, prime547⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25411 : Nat.Prime 25411 :=
  primeOfLucas 25411 7
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25537 : Nat.Prime 25537 :=
  primeOfLucas 25537 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25673 : Nat.Prime 25673 :=
  primeOfLucas 25673 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3209, prime3209⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25793 : Nat.Prime 25793 :=
  primeOfLucas 25793 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25801 : Nat.Prime 25801 :=
  primeOfLucas 25801 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26263 : Nat.Prime 26263 :=
  primeOfLucas 26263 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨1459, prime1459⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26417 : Nat.Prime 26417 :=
  primeOfLucas 26417 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26437 : Nat.Prime 26437 :=
  primeOfLucas 26437 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2203, prime2203⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26561 : Nat.Prime 26561 :=
  primeOfLucas 26561 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨83, prime83⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26633 : Nat.Prime 26633 :=
  primeOfLucas 26633 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3329, prime3329⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26993 : Nat.Prime 26993 :=
  primeOfLucas 26993 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime28591 : Nat.Prime 28591 :=
  primeOfLucas 28591 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨953, prime953⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime28909 : Nat.Prime 28909 :=
  primeOfLucas 28909 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime29269 : Nat.Prime 29269 :=
  primeOfLucas 29269 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨271, prime271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime29867 : Nat.Prime 29867 :=
  primeOfLucas 29867 2
    [⟨2, prime2⟩, ⟨109, prime109⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30169 : Nat.Prime 30169 :=
  primeOfLucas 30169 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨419, prime419⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30341 : Nat.Prime 30341 :=
  primeOfLucas 30341 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨37, prime37⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime31379 : Nat.Prime 31379 :=
  primeOfLucas 31379 2
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨541, prime541⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime31991 : Nat.Prime 31991 :=
  primeOfLucas 31991 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨457, prime457⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime32353 : Nat.Prime 32353 :=
  primeOfLucas 32353 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨337, prime337⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime32587 : Nat.Prime 32587 :=
  primeOfLucas 32587 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5431, prime5431⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime32603 : Nat.Prime 32603 :=
  primeOfLucas 32603 2
    [⟨2, prime2⟩, ⟨16301, prime16301⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime33493 : Nat.Prime 33493 :=
  primeOfLucas 33493 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2791, prime2791⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime34283 : Nat.Prime 34283 :=
  primeOfLucas 34283 2
    [⟨2, prime2⟩, ⟨61, prime61⟩, ⟨281, prime281⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime34297 : Nat.Prime 34297 :=
  primeOfLucas 34297 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1429, prime1429⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime35447 : Nat.Prime 35447 :=
  primeOfLucas 35447 5
    [⟨2, prime2⟩, ⟨37, prime37⟩, ⟨479, prime479⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime36061 : Nat.Prime 36061 :=
  primeOfLucas 36061 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨601, prime601⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime36871 : Nat.Prime 36871 :=
  primeOfLucas 36871 15
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨1229, prime1229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime38653 : Nat.Prime 38653 :=
  primeOfLucas 38653 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3221, prime3221⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime38767 : Nat.Prime 38767 :=
  primeOfLucas 38767 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime38917 : Nat.Prime 38917 :=
  primeOfLucas 38917 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime39569 : Nat.Prime 39569 :=
  primeOfLucas 39569 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2473, prime2473⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime40739 : Nat.Prime 40739 :=
  primeOfLucas 40739 2
    [⟨2, prime2⟩, ⟨20369, prime20369⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime41201 : Nat.Prime 41201 :=
  primeOfLucas 41201 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime41737 : Nat.Prime 41737 :=
  primeOfLucas 41737 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime42433 : Nat.Prime 42433 :=
  primeOfLucas 42433 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime42463 : Nat.Prime 42463 :=
  primeOfLucas 42463 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨337, prime337⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime42569 : Nat.Prime 42569 :=
  primeOfLucas 42569 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨313, prime313⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime44041 : Nat.Prime 44041 :=
  primeOfLucas 44041 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨367, prime367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime46261 : Nat.Prime 46261 :=
  primeOfLucas 46261 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨257, prime257⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime46441 : Nat.Prime 46441 :=
  primeOfLucas 46441 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime47269 : Nat.Prime 47269 :=
  primeOfLucas 47269 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime47653 : Nat.Prime 47653 :=
  primeOfLucas 47653 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime48353 : Nat.Prime 48353 :=
  primeOfLucas 48353 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1511, prime1511⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime49429 : Nat.Prime 49429 :=
  primeOfLucas 49429 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨1373, prime1373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime49477 : Nat.Prime 49477 :=
  primeOfLucas 49477 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨31, prime31⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime49523 : Nat.Prime 49523 :=
  primeOfLucas 49523 2
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨2251, prime2251⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime50077 : Nat.Prime 50077 :=
  primeOfLucas 50077 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime50411 : Nat.Prime 50411 :=
  primeOfLucas 50411 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨71, prime71⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime50789 : Nat.Prime 50789 :=
  primeOfLucas 50789 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨12697, prime12697⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime51347 : Nat.Prime 51347 :=
  primeOfLucas 51347 2
    [⟨2, prime2⟩, ⟨25673, prime25673⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime51521 : Nat.Prime 51521 :=
  primeOfLucas 51521 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime51551 : Nat.Prime 51551 :=
  primeOfLucas 51551 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨1031, prime1031⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime52517 : Nat.Prime 52517 :=
  primeOfLucas 52517 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨691, prime691⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime52837 : Nat.Prime 52837 :=
  primeOfLucas 52837 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime53987 : Nat.Prime 53987 :=
  primeOfLucas 53987 2
    [⟨2, prime2⟩, ⟨26993, prime26993⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime55511 : Nat.Prime 55511 :=
  primeOfLucas 55511 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime56543 : Nat.Prime 56543 :=
  primeOfLucas 56543 5
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨1663, prime1663⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime57881 : Nat.Prime 57881 :=
  primeOfLucas 57881 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1447, prime1447⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime59069 : Nat.Prime 59069 :=
  primeOfLucas 59069 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨14767, prime14767⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime63409 : Nat.Prime 63409 :=
  primeOfLucas 63409 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1321, prime1321⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime63629 : Nat.Prime 63629 :=
  primeOfLucas 63629 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨15907, prime15907⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime63727 : Nat.Prime 63727 :=
  primeOfLucas 63727 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime65699 : Nat.Prime 65699 :=
  primeOfLucas 65699 2
    [⟨2, prime2⟩, ⟨107, prime107⟩, ⟨307, prime307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime66701 : Nat.Prime 66701 :=
  primeOfLucas 66701 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨23, prime23⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime67433 : Nat.Prime 67433 :=
  primeOfLucas 67433 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨8429, prime8429⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime68567 : Nat.Prime 68567 :=
  primeOfLucas 68567 5
    [⟨2, prime2⟩, ⟨34283, prime34283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime68669 : Nat.Prime 68669 :=
  primeOfLucas 68669 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17167, prime17167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime68881 : Nat.Prime 68881 :=
  primeOfLucas 68881 22
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime69467 : Nat.Prime 69467 :=
  primeOfLucas 69467 2
    [⟨2, prime2⟩, ⟨47, prime47⟩, ⟨739, prime739⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime70451 : Nat.Prime 70451 :=
  primeOfLucas 70451 6
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨1409, prime1409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime71549 : Nat.Prime 71549 :=
  primeOfLucas 71549 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨577, prime577⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime74071 : Nat.Prime 74071 :=
  primeOfLucas 74071 14
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨823, prime823⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime76943 : Nat.Prime 76943 :=
  primeOfLucas 76943 10
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨31, prime31⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime77479 : Nat.Prime 77479 :=
  primeOfLucas 77479 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨349, prime349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime78163 : Nat.Prime 78163 :=
  primeOfLucas 78163 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨1861, prime1861⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime78941 : Nat.Prime 78941 :=
  primeOfLucas 78941 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨3947, prime3947⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime79139 : Nat.Prime 79139 :=
  primeOfLucas 79139 2
    [⟨2, prime2⟩, ⟨39569, prime39569⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime80701 : Nat.Prime 80701 :=
  primeOfLucas 80701 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨269, prime269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime81077 : Nat.Prime 81077 :=
  primeOfLucas 81077 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨20269, prime20269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime84533 : Nat.Prime 84533 :=
  primeOfLucas 84533 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨3019, prime3019⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime84713 : Nat.Prime 84713 :=
  primeOfLucas 84713 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨10589, prime10589⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime86171 : Nat.Prime 86171 :=
  primeOfLucas 86171 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨1231, prime1231⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime88093 : Nat.Prime 88093 :=
  primeOfLucas 88093 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨2447, prime2447⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime89153 : Nat.Prime 89153 :=
  primeOfLucas 89153 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨199, prime199⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime89597 : Nat.Prime 89597 :=
  primeOfLucas 89597 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨1723, prime1723⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime93253 : Nat.Prime 93253 :=
  primeOfLucas 93253 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨409, prime409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime93329 : Nat.Prime 93329 :=
  primeOfLucas 93329 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨307, prime307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime94109 : Nat.Prime 94109 :=
  primeOfLucas 94109 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨3361, prime3361⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime96997 : Nat.Prime 96997 :=
  primeOfLucas 96997 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨59, prime59⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime101279 : Nat.Prime 101279 :=
  primeOfLucas 101279 17
    [⟨2, prime2⟩, ⟨79, prime79⟩, ⟨641, prime641⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime101653 : Nat.Prime 101653 :=
  primeOfLucas 101653 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨43, prime43⟩, ⟨197, prime197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime101863 : Nat.Prime 101863 :=
  primeOfLucas 101863 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5659, prime5659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime103981 : Nat.Prime 103981 :=
  primeOfLucas 103981 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨1733, prime1733⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime106307 : Nat.Prime 106307 :=
  primeOfLucas 106307 2
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨2311, prime2311⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime106657 : Nat.Prime 106657 :=
  primeOfLucas 106657 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime107843 : Nat.Prime 107843 :=
  primeOfLucas 107843 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7703, prime7703⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime109073 : Nat.Prime 109073 :=
  primeOfLucas 109073 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨401, prime401⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime115763 : Nat.Prime 115763 :=
  primeOfLucas 115763 2
    [⟨2, prime2⟩, ⟨57881, prime57881⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime122921 : Nat.Prime 122921 :=
  primeOfLucas 122921 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨439, prime439⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime123143 : Nat.Prime 123143 :=
  primeOfLucas 123143 5
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨2677, prime2677⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime127681 : Nat.Prime 127681 :=
  primeOfLucas 127681 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime129281 : Nat.Prime 129281 :=
  primeOfLucas 129281 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime131101 : Nat.Prime 131101 :=
  primeOfLucas 131101 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime133403 : Nat.Prime 133403 :=
  primeOfLucas 133403 2
    [⟨2, prime2⟩, ⟨66701, prime66701⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime139339 : Nat.Prime 139339 :=
  primeOfLucas 139339 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7741, prime7741⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime141041 : Nat.Prime 141041 :=
  primeOfLucas 141041 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨41, prime41⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime143653 : Nat.Prime 143653 :=
  primeOfLucas 143653 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11971, prime11971⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime148471 : Nat.Prime 148471 :=
  primeOfLucas 148471 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime151429 : Nat.Prime 151429 :=
  primeOfLucas 151429 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨12619, prime12619⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime153887 : Nat.Prime 153887 :=
  primeOfLucas 153887 5
    [⟨2, prime2⟩, ⟨76943, prime76943⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime154001 : Nat.Prime 154001 :=
  primeOfLucas 154001 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime154243 : Nat.Prime 154243 :=
  primeOfLucas 154243 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime154369 : Nat.Prime 154369 :=
  primeOfLucas 154369 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime154613 : Nat.Prime 154613 :=
  primeOfLucas 154613 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨38653, prime38653⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime157579 : Nat.Prime 157579 :=
  primeOfLucas 157579 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨26263, prime26263⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime160969 : Nat.Prime 160969 :=
  primeOfLucas 160969 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨353, prime353⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime162917 : Nat.Prime 162917 :=
  primeOfLucas 162917 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime174763 : Nat.Prime 174763 :=
  primeOfLucas 174763 17
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime175361 : Nat.Prime 175361 :=
  primeOfLucas 175361 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime177043 : Nat.Prime 177043 :=
  primeOfLucas 177043 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨1553, prime1553⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime185243 : Nat.Prime 185243 :=
  primeOfLucas 185243 2
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨4027, prime4027⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime186733 : Nat.Prime 186733 :=
  primeOfLucas 186733 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime204163 : Nat.Prime 204163 :=
  primeOfLucas 204163 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨4861, prime4861⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime205783 : Nat.Prime 205783 :=
  primeOfLucas 205783 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨34297, prime34297⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime205913 : Nat.Prime 205913 :=
  primeOfLucas 205913 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨3677, prime3677⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime206299 : Nat.Prime 206299 :=
  primeOfLucas 206299 7
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨73, prime73⟩, ⟨157, prime157⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime210599 : Nat.Prime 210599 :=
  primeOfLucas 210599 7
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨3631, prime3631⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime211873 : Nat.Prime 211873 :=
  primeOfLucas 211873 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2207, prime2207⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime213641 : Nat.Prime 213641 :=
  primeOfLucas 213641 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime213881 : Nat.Prime 213881 :=
  primeOfLucas 213881 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5347, prime5347⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime215687 : Nat.Prime 215687 :=
  primeOfLucas 215687 5
    [⟨2, prime2⟩, ⟨107843, prime107843⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime223679 : Nat.Prime 223679 :=
  primeOfLucas 223679 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨1229, prime1229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime228751 : Nat.Prime 228751 :=
  primeOfLucas 228751 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime231019 : Nat.Prime 231019 :=
  primeOfLucas 231019 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨139, prime139⟩, ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime236479 : Nat.Prime 236479 :=
  primeOfLucas 236479 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨3583, prime3583⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime239231 : Nat.Prime 239231 :=
  primeOfLucas 239231 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨47, prime47⟩, ⟨509, prime509⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime240797 : Nat.Prime 240797 :=
  primeOfLucas 240797 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨37, prime37⟩, ⟨1627, prime1627⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime241061 : Nat.Prime 241061 :=
  primeOfLucas 241061 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨709, prime709⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime242603 : Nat.Prime 242603 :=
  primeOfLucas 242603 2
    [⟨2, prime2⟩, ⟨101, prime101⟩, ⟨1201, prime1201⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime254197 : Nat.Prime 254197 :=
  primeOfLucas 254197 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨307, prime307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime258563 : Nat.Prime 258563 :=
  primeOfLucas 258563 2
    [⟨2, prime2⟩, ⟨129281, prime129281⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime260201 : Nat.Prime 260201 :=
  primeOfLucas 260201 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨1301, prime1301⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime266183 : Nat.Prime 266183 :=
  primeOfLucas 266183 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19013, prime19013⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime280591 : Nat.Prime 280591 :=
  primeOfLucas 280591 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨47, prime47⟩, ⟨199, prime199⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime281651 : Nat.Prime 281651 :=
  primeOfLucas 281651 6
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨43, prime43⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime304813 : Nat.Prime 304813 :=
  primeOfLucas 304813 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨8467, prime8467⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime311303 : Nat.Prime 311303 :=
  primeOfLucas 311303 5
    [⟨2, prime2⟩, ⟨31, prime31⟩, ⟨5021, prime5021⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime319919 : Nat.Prime 319919 :=
  primeOfLucas 319919 13
    [⟨2, prime2⟩, ⟨103, prime103⟩, ⟨1553, prime1553⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime328243 : Nat.Prime 328243 :=
  primeOfLucas 328243 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨227, prime227⟩, ⟨241, prime241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime334931 : Nat.Prime 334931 :=
  primeOfLucas 334931 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨33493, prime33493⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime346559 : Nat.Prime 346559 :=
  primeOfLucas 346559 11
    [⟨2, prime2⟩, ⟨241, prime241⟩, ⟨719, prime719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime351269 : Nat.Prime 351269 :=
  primeOfLucas 351269 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨137, prime137⟩, ⟨641, prime641⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime366019 : Nat.Prime 366019 :=
  primeOfLucas 366019 10
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨53, prime53⟩, ⟨1151, prime1151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime366103 : Nat.Prime 366103 :=
  primeOfLucas 366103 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨43, prime43⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime368021 : Nat.Prime 368021 :=
  primeOfLucas 368021 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨18401, prime18401⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime368153 : Nat.Prime 368153 :=
  primeOfLucas 368153 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨2707, prime2707⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime373291 : Nat.Prime 373291 :=
  primeOfLucas 373291 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨23, prime23⟩, ⟨541, prime541⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime379963 : Nat.Prime 379963 :=
  primeOfLucas 379963 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime382363 : Nat.Prime 382363 :=
  primeOfLucas 382363 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨63727, prime63727⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime384773 : Nat.Prime 384773 :=
  primeOfLucas 384773 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨29, prime29⟩, ⟨31, prime31⟩, ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime389659 : Nat.Prime 389659 :=
  primeOfLucas 389659 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨101, prime101⟩, ⟨643, prime643⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime390359 : Nat.Prime 390359 :=
  primeOfLucas 390359 7
    [⟨2, prime2⟩, ⟨71, prime71⟩, ⟨2749, prime2749⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime403717 : Nat.Prime 403717 :=
  primeOfLucas 403717 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨1979, prime1979⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime405781 : Nat.Prime 405781 :=
  primeOfLucas 405781 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨6763, prime6763⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime413869 : Nat.Prime 413869 :=
  primeOfLucas 413869 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨379, prime379⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime419147 : Nat.Prime 419147 :=
  primeOfLucas 419147 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime429937 : Nat.Prime 429937 :=
  primeOfLucas 429937 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime439123 : Nat.Prime 439123 :=
  primeOfLucas 439123 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨163, prime163⟩, ⟨449, prime449⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime442243 : Nat.Prime 442243 :=
  primeOfLucas 442243 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨79, prime79⟩, ⟨311, prime311⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime465989 : Nat.Prime 465989 :=
  primeOfLucas 465989 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨97, prime97⟩, ⟨1201, prime1201⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime478897 : Nat.Prime 478897 :=
  primeOfLucas 478897 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨907, prime907⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime482123 : Nat.Prime 482123 :=
  primeOfLucas 482123 2
    [⟨2, prime2⟩, ⟨241061, prime241061⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime491537 : Nat.Prime 491537 :=
  primeOfLucas 491537 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨991, prime991⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime500177 : Nat.Prime 500177 :=
  primeOfLucas 500177 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨43, prime43⟩, ⟨727, prime727⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime506797 : Nat.Prime 506797 :=
  primeOfLucas 506797 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨157, prime157⟩, ⟨269, prime269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime511087 : Nat.Prime 511087 :=
  primeOfLucas 511087 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨103, prime103⟩, ⟨827, prime827⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime513917 : Nat.Prime 513917 :=
  primeOfLucas 513917 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨9883, prime9883⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime520363 : Nat.Prime 520363 :=
  primeOfLucas 520363 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨28909, prime28909⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime525313 : Nat.Prime 525313 :=
  primeOfLucas 525313 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime528559 : Nat.Prime 528559 :=
  primeOfLucas 528559 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨88093, prime88093⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime568177 : Nat.Prime 568177 :=
  primeOfLucas 568177 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime580837 : Nat.Prime 580837 :=
  primeOfLucas 580837 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨97, prime97⟩, ⟨499, prime499⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime581983 : Nat.Prime 581983 :=
  primeOfLucas 581983 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨96997, prime96997⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime589439 : Nat.Prime 589439 :=
  primeOfLucas 589439 7
    [⟨2, prime2⟩, ⟨199, prime199⟩, ⟨1481, prime1481⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime614051 : Nat.Prime 614051 :=
  primeOfLucas 614051 6
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨12281, prime12281⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime616669 : Nat.Prime 616669 :=
  primeOfLucas 616669 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨59, prime59⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime631529 : Nat.Prime 631529 :=
  primeOfLucas 631529 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨78941, prime78941⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime653651 : Nat.Prime 653651 :=
  primeOfLucas 653651 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨769, prime769⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime661109 : Nat.Prime 661109 :=
  primeOfLucas 661109 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨3373, prime3373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime669863 : Nat.Prime 669863 :=
  primeOfLucas 669863 5
    [⟨2, prime2⟩, ⟨334931, prime334931⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime672193 : Nat.Prime 672193 :=
  primeOfLucas 672193 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨389, prime389⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime676943 : Nat.Prime 676943 :=
  primeOfLucas 676943 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨48353, prime48353⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime681089 : Nat.Prime 681089 :=
  primeOfLucas 681089 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨313, prime313⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime683437 : Nat.Prime 683437 :=
  primeOfLucas 683437 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨337, prime337⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime712961 : Nat.Prime 712961 :=
  primeOfLucas 712961 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨557, prime557⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime724783 : Nat.Prime 724783 :=
  primeOfLucas 724783 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨113, prime113⟩, ⟨1069, prime1069⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime744493 : Nat.Prime 744493 :=
  primeOfLucas 744493 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨8863, prime8863⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime763613 : Nat.Prime 763613 :=
  primeOfLucas 763613 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨349, prime349⟩, ⟨547, prime547⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime793187 : Nat.Prime 793187 :=
  primeOfLucas 793187 2
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨41, prime41⟩, ⟨569, prime569⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime793343 : Nat.Prime 793343 :=
  primeOfLucas 793343 5
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨36061, prime36061⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime835759 : Nat.Prime 835759 :=
  primeOfLucas 835759 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime841873 : Nat.Prime 841873 :=
  primeOfLucas 841873 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17539, prime17539⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime850457 : Nat.Prime 850457 :=
  primeOfLucas 850457 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨106307, prime106307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime855739 : Nat.Prime 855739 :=
  primeOfLucas 855739 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨23, prime23⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime858433 : Nat.Prime 858433 :=
  primeOfLucas 858433 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨263, prime263⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime858589 : Nat.Prime 858589 :=
  primeOfLucas 858589 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨71549, prime71549⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime917353 : Nat.Prime 917353 :=
  primeOfLucas 917353 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime952111 : Nat.Prime 952111 :=
  primeOfLucas 952111 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨71, prime71⟩, ⟨149, prime149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime980831 : Nat.Prime 980831 :=
  primeOfLucas 980831 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨43, prime43⟩, ⟨2281, prime2281⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime987251 : Nat.Prime 987251 :=
  primeOfLucas 987251 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨359, prime359⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1021697 : Nat.Prime 1021697 :=
  primeOfLucas 1021697 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨307, prime307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1190417 : Nat.Prime 1190417 :=
  primeOfLucas 1190417 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨47, prime47⟩, ⟨1583, prime1583⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1250407 : Nat.Prime 1250407 :=
  primeOfLucas 1250407 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨69467, prime69467⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1268669 : Nat.Prime 1268669 :=
  primeOfLucas 1268669 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨16693, prime16693⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1280989 : Nat.Prime 1280989 :=
  primeOfLucas 1280989 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨409, prime409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1353887 : Nat.Prime 1353887 :=
  primeOfLucas 1353887 5
    [⟨2, prime2⟩, ⟨676943, prime676943⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1372369 : Nat.Prime 1372369 :=
  primeOfLucas 1372369 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨28591, prime28591⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1373201 : Nat.Prime 1373201 :=
  primeOfLucas 1373201 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨3433, prime3433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1408349 : Nat.Prime 1408349 :=
  primeOfLucas 1408349 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨139, prime139⟩, ⟨149, prime149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1461979 : Nat.Prime 1461979 :=
  primeOfLucas 1461979 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨41, prime41⟩, ⟨283, prime283⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1477051 : Nat.Prime 1477051 :=
  primeOfLucas 1477051 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨43, prime43⟩, ⟨229, prime229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1516061 : Nat.Prime 1516061 :=
  primeOfLucas 1516061 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1531297 : Nat.Prime 1531297 :=
  primeOfLucas 1531297 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨409, prime409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1585477 : Nat.Prime 1585477 :=
  primeOfLucas 1585477 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨44041, prime44041⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1601749 : Nat.Prime 1601749 :=
  primeOfLucas 1601749 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨14831, prime14831⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1681003 : Nat.Prime 1681003 :=
  primeOfLucas 1681003 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨47, prime47⟩, ⟨1987, prime1987⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1684409 : Nat.Prime 1684409 :=
  primeOfLucas 1684409 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨19141, prime19141⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1725497 : Nat.Prime 1725497 :=
  primeOfLucas 1725497 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨215687, prime215687⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1856861 : Nat.Prime 1856861 :=
  primeOfLucas 1856861 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨227, prime227⟩, ⟨409, prime409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1867819 : Nat.Prime 1867819 :=
  primeOfLucas 1867819 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨311303, prime311303⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1969459 : Nat.Prime 1969459 :=
  primeOfLucas 1969459 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨328243, prime328243⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2010971 : Nat.Prime 2010971 :=
  primeOfLucas 2010971 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨31, prime31⟩, ⟨499, prime499⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2138657 : Nat.Prime 2138657 :=
  primeOfLucas 2138657 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨53, prime53⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2247541 : Nat.Prime 2247541 :=
  primeOfLucas 2247541 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨47, prime47⟩, ⟨797, prime797⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2442827 : Nat.Prime 2442827 :=
  primeOfLucas 2442827 2
    [⟨2, prime2⟩, ⟨71, prime71⟩, ⟨17203, prime17203⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2513179 : Nat.Prime 2513179 :=
  primeOfLucas 2513179 7
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨43, prime43⟩, ⟨191, prime191⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2519131 : Nat.Prime 2519131 :=
  primeOfLucas 2519131 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨131, prime131⟩, ⟨641, prime641⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2536361 : Nat.Prime 2536361 :=
  primeOfLucas 2536361 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨63409, prime63409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2541391 : Nat.Prime 2541391 :=
  primeOfLucas 2541391 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨84713, prime84713⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2549069 : Nat.Prime 2549069 :=
  primeOfLucas 2549069 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨61, prime61⟩, ⟨337, prime337⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2577857 : Nat.Prime 2577857 :=
  primeOfLucas 2577857 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨47, prime47⟩, ⟨857, prime857⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2622349 : Nat.Prime 2622349 :=
  primeOfLucas 2622349 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨24281, prime24281⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2626753 : Nat.Prime 2626753 :=
  primeOfLucas 2626753 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13681, prime13681⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2775011 : Nat.Prime 2775011 :=
  primeOfLucas 2775011 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨29, prime29⟩, ⟨1367, prime1367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2789669 : Nat.Prime 2789669 :=
  primeOfLucas 2789669 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨43, prime43⟩, ⟨331, prime331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2820821 : Nat.Prime 2820821 :=
  primeOfLucas 2820821 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨141041, prime141041⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2820977 : Nat.Prime 2820977 :=
  primeOfLucas 2820977 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨157, prime157⟩, ⟨1123, prime1123⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3343037 : Nat.Prime 3343037 :=
  primeOfLucas 3343037 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨835759, prime835759⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3456749 : Nat.Prime 3456749 :=
  primeOfLucas 3456749 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨61, prime61⟩, ⟨457, prime457⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3515539 : Nat.Prime 3515539 :=
  primeOfLucas 3515539 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨3467, prime3467⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3802867 : Nat.Prime 3802867 :=
  primeOfLucas 3802867 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨23, prime23⟩, ⟨1621, prime1621⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4037171 : Nat.Prime 4037171 :=
  primeOfLucas 4037171 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨403717, prime403717⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4097209 : Nat.Prime 4097209 :=
  primeOfLucas 4097209 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨5507, prime5507⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4380403 : Nat.Prime 4380403 :=
  primeOfLucas 4380403 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨89, prime89⟩, ⟨631, prime631⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4393061 : Nat.Prime 4393061 :=
  primeOfLucas 4393061 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨31379, prime31379⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4479493 : Nat.Prime 4479493 :=
  primeOfLucas 4479493 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨373291, prime373291⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4479851 : Nat.Prime 4479851 :=
  primeOfLucas 4479851 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨89597, prime89597⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5124001 : Nat.Prime 5124001 :=
  primeOfLucas 5124001 31
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5327701 : Nat.Prime 5327701 :=
  primeOfLucas 5327701 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨43, prime43⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5690317 : Nat.Prime 5690317 :=
  primeOfLucas 5690317 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨173, prime173⟩, ⟨2741, prime2741⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5751877 : Nat.Prime 5751877 :=
  primeOfLucas 5751877 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨36871, prime36871⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5852239 : Nat.Prime 5852239 :=
  primeOfLucas 5852239 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨139339, prime139339⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5956189 : Nat.Prime 5956189 :=
  primeOfLucas 5956189 19
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨43, prime43⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6131641 : Nat.Prime 6131641 :=
  primeOfLucas 6131641 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨37, prime37⟩, ⟨1381, prime1381⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6386453 : Nat.Prime 6386453 :=
  primeOfLucas 6386453 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨313, prime313⟩, ⟨5101, prime5101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6406997 : Nat.Prime 6406997 :=
  primeOfLucas 6406997 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1601749, prime1601749⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6597323 : Nat.Prime 6597323 :=
  primeOfLucas 6597323 2
    [⟨2, prime2⟩, ⟨37, prime37⟩, ⟨89153, prime89153⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7416361 : Nat.Prime 7416361 :=
  primeOfLucas 7416361 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7435807 : Nat.Prime 7435807 :=
  primeOfLucas 7435807 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨177043, prime177043⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7732427 : Nat.Prime 7732427 :=
  primeOfLucas 7732427 2
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨22877, prime22877⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8358421 : Nat.Prime 8358421 :=
  primeOfLucas 8358421 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨2843, prime2843⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8361953 : Nat.Prime 8361953 :=
  primeOfLucas 8361953 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨43, prime43⟩, ⟨59, prime59⟩, ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8468437 : Nat.Prime 8468437 :=
  primeOfLucas 8468437 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨139, prime139⟩, ⟨5077, prime5077⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8786123 : Nat.Prime 8786123 :=
  primeOfLucas 8786123 2
    [⟨2, prime2⟩, ⟨4393061, prime4393061⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9139583 : Nat.Prime 9139583 :=
  primeOfLucas 9139583 5
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨157579, prime157579⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9261041 : Nat.Prime 9261041 :=
  primeOfLucas 9261041 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨115763, prime115763⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9283801 : Nat.Prime 9283801 :=
  primeOfLucas 9283801 22
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨15473, prime15473⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9368617 : Nat.Prime 9368617 :=
  primeOfLucas 9368617 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨390359, prime390359⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9413071 : Nat.Prime 9413071 :=
  primeOfLucas 9413071 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨18457, prime18457⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10052717 : Nat.Prime 10052717 :=
  primeOfLucas 10052717 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2513179, prime2513179⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12612757 : Nat.Prime 12612757 :=
  primeOfLucas 12612757 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨233, prime233⟩, ⟨347, prime347⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12828649 : Nat.Prime 12828649 :=
  primeOfLucas 12828649 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨4019, prime4019⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13632947 : Nat.Prime 13632947 :=
  primeOfLucas 13632947 2
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨37, prime37⟩, ⟨10837, prime10837⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14183737 : Nat.Prime 14183737 :=
  primeOfLucas 14183737 22
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨1723, prime1723⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14656963 : Nat.Prime 14656963 :=
  primeOfLucas 14656963 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2442827, prime2442827⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15504233 : Nat.Prime 15504233 :=
  primeOfLucas 15504233 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨41, prime41⟩, ⟨47269, prime47269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15767761 : Nat.Prime 15767761 :=
  primeOfLucas 15767761 19
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨65699, prime65699⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17325013 : Nat.Prime 17325013 :=
  primeOfLucas 17325013 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨103, prime103⟩, ⟨107, prime107⟩, ⟨131, prime131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17852677 : Nat.Prime 17852677 :=
  primeOfLucas 17852677 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨691, prime691⟩, ⟨2153, prime2153⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18528907 : Nat.Prime 18528907 :=
  primeOfLucas 18528907 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨53, prime53⟩, ⟨5297, prime5297⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22817203 : Nat.Prime 22817203 :=
  primeOfLucas 22817203 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3802867, prime3802867⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26774897 : Nat.Prime 26774897 :=
  primeOfLucas 26774897 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨43, prime43⟩, ⟨38917, prime38917⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26876959 : Nat.Prime 26876959 :=
  primeOfLucas 26876959 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨4479493, prime4479493⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime27046681 : Nat.Prime 27046681 :=
  primeOfLucas 27046681 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨257, prime257⟩, ⟨877, prime877⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime27864601 : Nat.Prime 27864601 :=
  primeOfLucas 27864601 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨46441, prime46441⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime29153359 : Nat.Prime 29153359 :=
  primeOfLucas 29153359 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨109, prime109⟩, ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30499849 : Nat.Prime 30499849 :=
  primeOfLucas 30499849 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨337, prime337⟩, ⟨419, prime419⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime31142213 : Nat.Prime 31142213 :=
  primeOfLucas 31142213 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨421, prime421⟩, ⟨18493, prime18493⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime32575469 : Nat.Prime 32575469 :=
  primeOfLucas 32575469 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨29, prime29⟩, ⟨16519, prime16519⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime34748897 : Nat.Prime 34748897 :=
  primeOfLucas 34748897 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨11933, prime11933⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime35503861 : Nat.Prime 35503861 :=
  primeOfLucas 35503861 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨84533, prime84533⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime35982197 : Nat.Prime 35982197 :=
  primeOfLucas 35982197 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨439, prime439⟩, ⟨661, prime661⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime36493619 : Nat.Prime 36493619 :=
  primeOfLucas 36493619 6
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨37, prime37⟩, ⟨70451, prime70451⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime38300963 : Nat.Prime 38300963 :=
  primeOfLucas 38300963 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨103, prime103⟩, ⟨26561, prime26561⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime42152563 : Nat.Prime 42152563 :=
  primeOfLucas 42152563 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨260201, prime260201⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime42773141 : Nat.Prime 42773141 :=
  primeOfLucas 42773141 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨2138657, prime2138657⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime47392381 : Nat.Prime 47392381 :=
  primeOfLucas 47392381 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨29, prime29⟩, ⟨1297, prime1297⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime47938259 : Nat.Prime 47938259 :=
  primeOfLucas 47938259 2
    [⟨2, prime2⟩, ⟨929, prime929⟩, ⟨25801, prime25801⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime50512381 : Nat.Prime 50512381 :=
  primeOfLucas 50512381 26
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨841873, prime841873⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime53013347 : Nat.Prime 53013347 :=
  primeOfLucas 53013347 2
    [⟨2, prime2⟩, ⟨1579, prime1579⟩, ⟨16787, prime16787⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime53090113 : Nat.Prime 53090113 :=
  primeOfLucas 53090113 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨113, prime113⟩, ⟨2447, prime2447⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime53557417 : Nat.Prime 53557417 :=
  primeOfLucas 53557417 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨22541, prime22541⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime59362267 : Nat.Prime 59362267 :=
  primeOfLucas 59362267 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨581983, prime581983⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime62824889 : Nat.Prime 62824889 :=
  primeOfLucas 62824889 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨337, prime337⟩, ⟨3329, prime3329⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime65187151 : Nat.Prime 65187151 :=
  primeOfLucas 65187151 7
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime67487207 : Nat.Prime 67487207 :=
  primeOfLucas 67487207 5
    [⟨2, prime2⟩, ⟨47, prime47⟩, ⟨691, prime691⟩, ⟨1039, prime1039⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime72118729 : Nat.Prime 72118729 :=
  primeOfLucas 72118729 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨127, prime127⟩, ⟨239, prime239⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime74995301 : Nat.Prime 74995301 :=
  primeOfLucas 74995301 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨37, prime37⟩, ⟨20269, prime20269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime77168353 : Nat.Prime 77168353 :=
  primeOfLucas 77168353 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨139, prime139⟩, ⟨5783, prime5783⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime77335711 : Nat.Prime 77335711 :=
  primeOfLucas 77335711 12
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨2577857, prime2577857⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime85748461 : Nat.Prime 85748461 :=
  primeOfLucas 85748461 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨204163, prime204163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime89804629 : Nat.Prime 89804629 :=
  primeOfLucas 89804629 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨157, prime157⟩, ⟨15889, prime15889⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime98149787 : Nat.Prime 98149787 :=
  primeOfLucas 98149787 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨23, prime23⟩, ⟨304813, prime304813⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime101806637 : Nat.Prime 101806637 :=
  primeOfLucas 101806637 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨223, prime223⟩, ⟨6007, prime6007⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime106301189 : Nat.Prime 106301189 :=
  primeOfLucas 106301189 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨77479, prime77479⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime112808609 : Nat.Prime 112808609 :=
  primeOfLucas 112808609 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨29, prime29⟩, ⟨43, prime43⟩, ⟨257, prime257⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime118674701 : Nat.Prime 118674701 :=
  primeOfLucas 118674701 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨491, prime491⟩, ⟨2417, prime2417⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime124347733 : Nat.Prime 124347733 :=
  primeOfLucas 124347733 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨127, prime127⟩, ⟨139, prime139⟩, ⟨587, prime587⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime126279787 : Nat.Prime 126279787 :=
  primeOfLucas 126279787 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨89, prime89⟩, ⟨236479, prime236479⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime132724087 : Nat.Prime 132724087 :=
  primeOfLucas 132724087 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨2010971, prime2010971⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime133257673 : Nat.Prime 133257673 :=
  primeOfLucas 133257673 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨61, prime61⟩, ⟨30341, prime30341⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime136319461 : Nat.Prime 136319461 :=
  primeOfLucas 136319461 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨43, prime43⟩, ⟨52837, prime52837⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime140385293 : Nat.Prime 140385293 :=
  primeOfLucas 140385293 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨103, prime103⟩, ⟨127, prime127⟩, ⟨2683, prime2683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime178526771 : Nat.Prime 178526771 :=
  primeOfLucas 178526771 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨17852677, prime17852677⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime179057849 : Nat.Prime 179057849 :=
  primeOfLucas 179057849 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨43, prime43⟩, ⟨229, prime229⟩, ⟨2273, prime2273⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime198385093 : Nat.Prime 198385093 :=
  primeOfLucas 198385093 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨73, prime73⟩, ⟨25163, prime25163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime201846361 : Nat.Prime 201846361 :=
  primeOfLucas 201846361 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨307, prime307⟩, ⟨5479, prime5479⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime222572447 : Nat.Prime 222572447 :=
  primeOfLucas 222572447 5
    [⟨2, prime2⟩, ⟨89, prime89⟩, ⟨1250407, prime1250407⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime243246089 : Nat.Prime 243246089 :=
  primeOfLucas 243246089 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨980831, prime980831⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime253733801 : Nat.Prime 253733801 :=
  primeOfLucas 253733801 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨1268669, prime1268669⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime254977871 : Nat.Prime 254977871 :=
  primeOfLucas 254977871 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨520363, prime520363⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime285433069 : Nat.Prime 285433069 :=
  primeOfLucas 285433069 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨47, prime47⟩, ⟨109, prime109⟩, ⟨4643, prime4643⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime301186139 : Nat.Prime 301186139 :=
  primeOfLucas 301186139 2
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨317, prime317⟩, ⟨2273, prime2273⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime311570027 : Nat.Prime 311570027 :=
  primeOfLucas 311570027 2
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨31, prime31⟩, ⟨149, prime149⟩, ⟨1163, prime1163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime345397373 : Nat.Prime 345397373 :=
  primeOfLucas 345397373 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨61, prime61⟩, ⟨1031, prime1031⟩, ⟨1373, prime1373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime358791833 : Nat.Prime 358791833 :=
  primeOfLucas 358791833 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨6406997, prime6406997⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime362558653 : Nat.Prime 362558653 :=
  primeOfLucas 362558653 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨277, prime277⟩, ⟨109073, prime109073⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime373272577 : Nat.Prime 373272577 :=
  primeOfLucas 373272577 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨821, prime821⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime394936781 : Nat.Prime 394936781 :=
  primeOfLucas 394936781 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨2820977, prime2820977⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime400699669 : Nat.Prime 400699669 :=
  primeOfLucas 400699669 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2311, prime2311⟩, ⟨14449, prime14449⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime417110017 : Nat.Prime 417110017 :=
  primeOfLucas 417110017 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨2341, prime2341⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime439710203 : Nat.Prime 439710203 :=
  primeOfLucas 439710203 2
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨719, prime719⟩, ⟨17987, prime17987⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime469725901 : Nat.Prime 469725901 :=
  primeOfLucas 469725901 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨223679, prime223679⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime505830757 : Nat.Prime 505830757 :=
  primeOfLucas 505830757 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨42152563, prime42152563⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime517200601 : Nat.Prime 517200601 :=
  primeOfLucas 517200601 23
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨123143, prime123143⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime520379897 : Nat.Prime 520379897 :=
  primeOfLucas 520379897 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨103, prime103⟩, ⟨631529, prime631529⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime530020063 : Nat.Prime 530020063 :=
  primeOfLucas 530020063 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨205913, prime205913⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime530901131 : Nat.Prime 530901131 :=
  primeOfLucas 530901131 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨53090113, prime53090113⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime536266273 : Nat.Prime 536266273 :=
  primeOfLucas 536266273 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨367, prime367⟩, ⟨491, prime491⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime539455909 : Nat.Prime 539455909 :=
  primeOfLucas 539455909 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨103, prime103⟩, ⟨107, prime107⟩, ⟨4079, prime4079⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime544749497 : Nat.Prime 544749497 :=
  primeOfLucas 544749497 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨113, prime113⟩, ⟨35447, prime35447⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime568210697 : Nat.Prime 568210697 :=
  primeOfLucas 568210697 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨83, prime83⟩, ⟨855739, prime855739⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime580300709 : Nat.Prime 580300709 :=
  primeOfLucas 580300709 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨858433, prime858433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime611259217 : Nat.Prime 611259217 :=
  primeOfLucas 611259217 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨439123, prime439123⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime611876101 : Nat.Prime 611876101 :=
  primeOfLucas 611876101 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨157, prime157⟩, ⟨1181, prime1181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime666184021 : Nat.Prime 666184021 :=
  primeOfLucas 666184021 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨109, prime109⟩, ⟨101863, prime101863⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime717253763 : Nat.Prime 717253763 :=
  primeOfLucas 717253763 2
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨73, prime73⟩, ⟨258563, prime258563⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime782852171 : Nat.Prime 782852171 :=
  primeOfLucas 782852171 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨109, prime109⟩, ⟨139, prime139⟩, ⟨5167, prime5167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime852558943 : Nat.Prime 852558943 :=
  primeOfLucas 852558943 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨8358421, prime8358421⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime856752889 : Nat.Prime 856752889 :=
  primeOfLucas 856752889 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨97, prime97⟩, ⟨368021, prime368021⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime923473501 : Nat.Prime 923473501 :=
  primeOfLucas 923473501 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨761, prime761⟩, ⟨809, prime809⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime949397609 : Nat.Prime 949397609 :=
  primeOfLucas 949397609 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨118674701, prime118674701⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime963984121 : Nat.Prime 963984121 :=
  primeOfLucas 963984121 31
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨167, prime167⟩, ⟨4373, prime4373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1009386449 : Nat.Prime 1009386449 :=
  primeOfLucas 1009386449 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨2333, prime2333⟩, ⟨3863, prime3863⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1061802263 : Nat.Prime 1061802263 :=
  primeOfLucas 1061802263 5
    [⟨2, prime2⟩, ⟨530901131, prime530901131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1071160627 : Nat.Prime 1071160627 :=
  primeOfLucas 1071160627 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨178526771, prime178526771⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1195449659 : Nat.Prime 1195449659 :=
  primeOfLucas 1195449659 2
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨29, prime29⟩, ⟨1585477, prime1585477⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1263751147 : Nat.Prime 1263751147 :=
  primeOfLucas 1263751147 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨23, prime23⟩, ⟨31, prime31⟩, ⟨521, prime521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1294451423 : Nat.Prime 1294451423 :=
  primeOfLucas 1294451423 10
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨89, prime89⟩, ⟨661109, prime661109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1372491287 : Nat.Prime 1372491287 :=
  primeOfLucas 1372491287 5
    [⟨2, prime2⟩, ⟨43, prime43⟩, ⟨53, prime53⟩, ⟨127, prime127⟩, ⟨2371, prime2371⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1434507527 : Nat.Prime 1434507527 :=
  primeOfLucas 1434507527 5
    [⟨2, prime2⟩, ⟨717253763, prime717253763⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1564176017 : Nat.Prime 1564176017 :=
  primeOfLucas 1564176017 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨29, prime29⟩, ⟨257, prime257⟩, ⟨1009, prime1009⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1567947851 : Nat.Prime 1567947851 :=
  primeOfLucas 1567947851 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨4479851, prime4479851⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1638883601 : Nat.Prime 1638883601 :=
  primeOfLucas 1638883601 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨4097209, prime4097209⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1644534401 : Nat.Prime 1644534401 :=
  primeOfLucas 1644534401 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨513917, prime513917⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1715373901 : Nat.Prime 1715373901 :=
  primeOfLucas 1715373901 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨101, prime101⟩, ⟨113, prime113⟩, ⟨167, prime167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1836938227 : Nat.Prime 1836938227 :=
  primeOfLucas 1836938227 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨239, prime239⟩, ⟨1280989, prime1280989⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1868713421 : Nat.Prime 1868713421 :=
  primeOfLucas 1868713421 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨47, prime47⟩, ⟨89, prime89⟩, ⟨3191, prime3191⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1923097349 : Nat.Prime 1923097349 :=
  primeOfLucas 1923097349 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨37, prime37⟩, ⟨997, prime997⟩, ⟨13033, prime13033⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1926326881 : Nat.Prime 1926326881 :=
  primeOfLucas 1926326881 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨97, prime97⟩, ⟨4597, prime4597⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1933526201 : Nat.Prime 1933526201 :=
  primeOfLucas 1933526201 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨67, prime67⟩, ⟨313, prime313⟩, ⟨461, prime461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2106655907 : Nat.Prime 2106655907 :=
  primeOfLucas 2106655907 2
    [⟨2, prime2⟩, ⟨401, prime401⟩, ⟨2626753, prime2626753⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2120080253 : Nat.Prime 2120080253 :=
  primeOfLucas 2120080253 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨530020063, prime530020063⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2215785653 : Nat.Prime 2215785653 :=
  primeOfLucas 2215785653 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨89, prime89⟩, ⟨191, prime191⟩, ⟨32587, prime32587⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2486680751 : Nat.Prime 2486680751 :=
  primeOfLucas 2486680751 11
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨41, prime41⟩, ⟨242603, prime242603⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2776700501 : Nat.Prime 2776700501 :=
  primeOfLucas 2776700501 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨793343, prime793343⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2920693541 : Nat.Prime 2920693541 :=
  primeOfLucas 2920693541 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨277, prime277⟩, ⟨409, prime409⟩, ⟨1289, prime1289⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2982848783 : Nat.Prime 2982848783 :=
  primeOfLucas 2982848783 5
    [⟨2, prime2⟩, ⟨347, prime347⟩, ⟨1951, prime1951⟩, ⟨2203, prime2203⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3135895703 : Nat.Prime 3135895703 :=
  primeOfLucas 3135895703 5
    [⟨2, prime2⟩, ⟨1567947851, prime1567947851⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3141244451 : Nat.Prime 3141244451 :=
  primeOfLucas 3141244451 6
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨62824889, prime62824889⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3247895129 : Nat.Prime 3247895129 :=
  primeOfLucas 3247895129 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨139, prime139⟩, ⟨1087, prime1087⟩, ⟨2687, prime2687⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3457679737 : Nat.Prime 3457679737 :=
  primeOfLucas 3457679737 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨31, prime31⟩, ⟨83, prime83⟩, ⟨421, prime421⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3491133103 : Nat.Prime 3491133103 :=
  primeOfLucas 3491133103 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨1549, prime1549⟩, ⟨41737, prime41737⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3555339061 : Nat.Prime 3555339061 :=
  primeOfLucas 3555339061 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨97, prime97⟩, ⟨137, prime137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3604799537 : Nat.Prime 3604799537 :=
  primeOfLucas 3604799537 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨31, prime31⟩, ⟨191, prime191⟩, ⟨2927, prime2927⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3705983513 : Nat.Prime 3705983513 :=
  primeOfLucas 3705983513 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨1013, prime1013⟩, ⟨5939, prime5939⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3803666017 : Nat.Prime 3803666017 :=
  primeOfLucas 3803666017 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3221, prime3221⟩, ⟨12301, prime12301⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3845314939 : Nat.Prime 3845314939 :=
  primeOfLucas 3845314939 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨27864601, prime27864601⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3848243389 : Nat.Prime 3848243389 :=
  primeOfLucas 3848243389 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨29153359, prime29153359⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3909134963 : Nat.Prime 3909134963 :=
  primeOfLucas 3909134963 2
    [⟨2, prime2⟩, ⟨73, prime73⟩, ⟨26774897, prime26774897⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4021456973 : Nat.Prime 4021456973 :=
  primeOfLucas 4021456973 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨77335711, prime77335711⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4057974853 : Nat.Prime 4057974853 :=
  primeOfLucas 4057974853 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨9139583, prime9139583⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4178216477 : Nat.Prime 4178216477 :=
  primeOfLucas 4178216477 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨1523, prime1523⟩, ⟨13997, prime13997⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4502030317 : Nat.Prime 4502030317 :=
  primeOfLucas 4502030317 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨2820821, prime2820821⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4697113027 : Nat.Prime 4697113027 :=
  primeOfLucas 4697113027 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨782852171, prime782852171⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4697259011 : Nat.Prime 4697259011 :=
  primeOfLucas 4697259011 6
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨469725901, prime469725901⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4959325597 : Nat.Prime 4959325597 :=
  primeOfLucas 4959325597 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨97, prime97⟩, ⟨185243, prime185243⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5442059869 : Nat.Prime 5442059869 :=
  primeOfLucas 5442059869 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨421, prime421⟩, ⟨153887, prime153887⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6303162421 : Nat.Prime 6303162421 :=
  primeOfLucas 6303162421 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨23, prime23⟩, ⟨31, prime31⟩, ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6336519473 : Nat.Prime 6336519473 :=
  primeOfLucas 6336519473 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨89, prime89⟩, ⟨571, prime571⟩, ⟨7793, prime7793⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6685402121 : Nat.Prime 6685402121 :=
  primeOfLucas 6685402121 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨349, prime349⟩, ⟨478897, prime478897⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10804306087 : Nat.Prime 10804306087 :=
  primeOfLucas 10804306087 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨85748461, prime85748461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11942627797 : Nat.Prime 11942627797 :=
  primeOfLucas 11942627797 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨10052717, prime10052717⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12744903617 : Nat.Prime 12744903617 :=
  primeOfLucas 12744903617 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨827, prime827⟩, ⟨240797, prime240797⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15081155197 : Nat.Prime 15081155197 :=
  primeOfLucas 15081155197 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2459, prime2459⟩, ⟨511087, prime511087⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15736774913 : Nat.Prime 15736774913 :=
  primeOfLucas 15736774913 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨139, prime139⟩, ⟨442243, prime442243⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16972160017 : Nat.Prime 16972160017 :=
  primeOfLucas 16972160017 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨50512381, prime50512381⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17461447307 : Nat.Prime 17461447307 :=
  primeOfLucas 17461447307 2
    [⟨2, prime2⟩, ⟨59, prime59⟩, ⟨2741, prime2741⟩, ⟨53987, prime53987⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime19707683773 : Nat.Prime 19707683773 :=
  primeOfLucas 19707683773 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨281651, prime281651⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22161747493 : Nat.Prime 22161747493 :=
  primeOfLucas 22161747493 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨919, prime919⟩, ⟨669863, prime669863⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime22754797097 : Nat.Prime 22754797097 :=
  primeOfLucas 22754797097 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨22277, prime22277⟩, ⟨127681, prime127681⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25570297523 : Nat.Prime 25570297523 :=
  primeOfLucas 25570297523 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨181, prime181⟩, ⟨917353, prime917353⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26947078831 : Nat.Prime 26947078831 :=
  primeOfLucas 26947078831 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨42773141, prime42773141⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime31052919803 : Nat.Prime 31052919803 :=
  primeOfLucas 31052919803 2
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨10427, prime10427⟩, ⟨51347, prime51347⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime33518347297 : Nat.Prime 33518347297 :=
  primeOfLucas 33518347297 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨419147, prime419147⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime35273039401 : Nat.Prime 35273039401 :=
  primeOfLucas 35273039401 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨47, prime47⟩, ⟨293, prime293⟩, ⟨1423, prime1423⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime35488813859 : Nat.Prime 35488813859 :=
  primeOfLucas 35488813859 2
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨611876101, prime611876101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime46531191151 : Nat.Prime 46531191151 :=
  primeOfLucas 46531191151 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨223, prime223⟩, ⟨51521, prime51521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime50257844971 : Nat.Prime 50257844971 :=
  primeOfLucas 50257844971 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨113, prime113⟩, ⟨139, prime139⟩, ⟨106657, prime106657⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime51496945757 : Nat.Prime 51496945757 :=
  primeOfLucas 51496945757 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨97, prime97⟩, ⟨132724087, prime132724087⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime60324620789 : Nat.Prime 60324620789 :=
  primeOfLucas 60324620789 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨15081155197, prime15081155197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime61941520273 : Nat.Prime 61941520273 :=
  primeOfLucas 61941520273 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨139, prime139⟩, ⟨9283801, prime9283801⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime75207896587 : Nat.Prime 75207896587 :=
  primeOfLucas 75207896587 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨4178216477, prime4178216477⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime80308060993 : Nat.Prime 80308060993 :=
  primeOfLucas 80308060993 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨67, prime67⟩, ⟨487, prime487⟩, ⟨4273, prime4273⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime84465504919 : Nat.Prime 84465504919 :=
  primeOfLucas 84465504919 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨1564176017, prime1564176017⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime102496113847 : Nat.Prime 102496113847 :=
  primeOfLucas 102496113847 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨139, prime139⟩, ⟨5852239, prime5852239⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime104038692997 : Nat.Prime 104038692997 :=
  primeOfLucas 104038692997 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨65187151, prime65187151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime111349165273 : Nat.Prime 111349165273 :=
  primeOfLucas 111349165273 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨47, prime47⟩, ⟨61, prime61⟩, ⟨331, prime331⟩, ⟨4889, prime4889⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime117955793453 : Nat.Prime 117955793453 :=
  primeOfLucas 117955793453 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨41, prime41⟩, ⟨61, prime61⟩, ⟨1684409, prime1684409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime137556276163 : Nat.Prime 137556276163 :=
  primeOfLucas 137556276163 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨853, prime853⟩, ⟨26876959, prime26876959⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime165768537521 : Nat.Prime 165768537521 :=
  primeOfLucas 165768537521 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨47, prime47⟩, ⟨2887, prime2887⟩, ⟨15271, prime15271⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime236344687097 : Nat.Prime 236344687097 :=
  primeOfLucas 236344687097 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨43, prime43⟩, ⟨98149787, prime98149787⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime249330332327 : Nat.Prime 249330332327 :=
  primeOfLucas 249330332327 5
    [⟨2, prime2⟩, ⟨31, prime31⟩, ⟨4021456973, prime4021456973⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime275415303169 : Nat.Prime 275415303169 :=
  primeOfLucas 275415303169 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨174763, prime174763⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime307168226569 : Nat.Prime 307168226569 :=
  primeOfLucas 307168226569 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨313, prime313⟩, ⟨2671, prime2671⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime329778040451 : Nat.Prime 329778040451 :=
  primeOfLucas 329778040451 6
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨887, prime887⟩, ⟨7435807, prime7435807⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime368140581013 : Nat.Prime 368140581013 :=
  primeOfLucas 368140581013 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨61, prime61⟩, ⟨12973, prime12973⟩, ⟨38767, prime38767⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime379373067751 : Nat.Prime 379373067751 :=
  primeOfLucas 379373067751 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨505830757, prime505830757⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime379883779159 : Nat.Prime 379883779159 :=
  primeOfLucas 379883779159 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨739, prime739⟩, ⟨2503, prime2503⟩, ⟨2633, prime2633⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime394563864677 : Nat.Prime 394563864677 :=
  primeOfLucas 394563864677 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨97, prime97⟩, ⟨14831, prime14831⟩, ⟨68567, prime68567⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime430004845931 : Nat.Prime 430004845931 :=
  primeOfLucas 430004845931 6
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨3909134963, prime3909134963⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime480213946879 : Nat.Prime 480213946879 :=
  primeOfLucas 480213946879 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨94109, prime94109⟩, ⟨850457, prime850457⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime492717674609 : Nat.Prime 492717674609 :=
  primeOfLucas 492717674609 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨61, prime61⟩, ⟨139, prime139⟩, ⟨213641, prime213641⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime523667002657 : Nat.Prime 523667002657 :=
  primeOfLucas 523667002657 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨1093, prime1093⟩, ⟨712961, prime712961⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime533661625873 : Nat.Prime 533661625873 :=
  primeOfLucas 533661625873 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3705983513, prime3705983513⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime664852424791 : Nat.Prime 664852424791 :=
  primeOfLucas 664852424791 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨22161747493, prime22161747493⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime667055378149 : Nat.Prime 667055378149 :=
  primeOfLucas 667055378149 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨61, prime61⟩, ⟨251, prime251⟩, ⟨1049, prime1049⟩, ⟨3461, prime3461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime675881890991 : Nat.Prime 675881890991 :=
  primeOfLucas 675881890991 13
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨93253, prime93253⟩, ⟨724783, prime724783⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1171387980793 : Nat.Prime 1171387980793 :=
  primeOfLucas 1171387980793 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨439710203, prime439710203⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1193312900149 : Nat.Prime 1193312900149 :=
  primeOfLucas 1193312900149 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨109, prime109⟩, ⟨3049, prime3049⟩, ⟨8087, prime8087⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1260132285751 : Nat.Prime 1260132285751 :=
  primeOfLucas 1260132285751 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨23, prime23⟩, ⟨107, prime107⟩, ⟨52517, prime52517⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1563602700109 : Nat.Prime 1563602700109 :=
  primeOfLucas 1563602700109 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨599, prime599⟩, ⟨2683, prime2683⟩, ⟨81077, prime81077⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1581528957637 : Nat.Prime 1581528957637 :=
  primeOfLucas 1581528957637 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨53, prime53⟩, ⟨2486680751, prime2486680751⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1759217765581 : Nat.Prime 1759217765581 :=
  primeOfLucas 1759217765581 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨31, prime31⟩, ⟨41, prime41⟩, ⟨43, prime43⟩, ⟨5419, prime5419⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1844739406897 : Nat.Prime 1844739406897 :=
  primeOfLucas 1844739406897 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩, ⟨157, prime157⟩, ⟨1249, prime1249⟩, ⟨5297, prime5297⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1848934953907 : Nat.Prime 1848934953907 :=
  primeOfLucas 1848934953907 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨389, prime389⟩, ⟨13411, prime13411⟩, ⟨59069, prime59069⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2635018202833 : Nat.Prime 2635018202833 :=
  primeOfLucas 2635018202833 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨139, prime139⟩, ⟨394936781, prime394936781⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2792688414613 : Nat.Prime 2792688414613 :=
  primeOfLucas 2792688414613 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨67, prime67⟩, ⟨127, prime127⟩, ⟨127, prime127⟩, ⟨6947, prime6947⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3909313092313 : Nat.Prime 3909313092313 :=
  primeOfLucas 3909313092313 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨1451, prime1451⟩, ⟨1969459, prime1969459⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4099844553881 : Nat.Prime 4099844553881 :=
  primeOfLucas 4099844553881 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨102496113847, prime102496113847⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4499006741617 : Nat.Prime 4499006741617 :=
  primeOfLucas 4499006741617 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨1283, prime1283⟩, ⟨2519131, prime2519131⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4746181497403 : Nat.Prime 4746181497403 :=
  primeOfLucas 4746181497403 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨46531191151, prime46531191151⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4981857697937 : Nat.Prime 4981857697937 :=
  primeOfLucas 4981857697937 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨127, prime127⟩, ⟨337, prime337⟩, ⟨148471, prime148471⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5364759977671 : Nat.Prime 5364759977671 :=
  primeOfLucas 5364759977671 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨37, prime37⟩, ⟨2801, prime2801⟩, ⟨1725497, prime1725497⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5584674701497 : Nat.Prime 5584674701497 :=
  primeOfLucas 5584674701497 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨1923097349, prime1923097349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5872367365883 : Nat.Prime 5872367365883 :=
  primeOfLucas 5872367365883 2
    [⟨2, prime2⟩, ⟨173, prime173⟩, ⟨16972160017, prime16972160017⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7378957627589 : Nat.Prime 7378957627589 :=
  primeOfLucas 7378957627589 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1844739406897, prime1844739406897⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7390441040441 : Nat.Prime 7390441040441 :=
  primeOfLucas 7390441040441 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨593, prime593⟩, ⟨311570027, prime311570027⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8878514532229 : Nat.Prime 8878514532229 :=
  primeOfLucas 8878514532229 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨31, prime31⟩, ⟨409, prime409⟩, ⟨589439, prime589439⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8988357880501 : Nat.Prime 8988357880501 :=
  primeOfLucas 8988357880501 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨127, prime127⟩, ⟨929, prime929⟩, ⟨50789, prime50789⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9207398301349 : Nat.Prime 9207398301349 :=
  primeOfLucas 9207398301349 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨13, prime13⟩, ⟨23, prime23⟩, ⟨67, prime67⟩, ⟨38300963, prime38300963⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10473722609957 : Nat.Prime 10473722609957 :=
  primeOfLucas 10473722609957 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨84465504919, prime84465504919⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10821334368077 : Nat.Prime 10821334368077 :=
  primeOfLucas 10821334368077 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨23, prime23⟩, ⟨31, prime31⟩, ⟨1493, prime1493⟩, ⟨2541391, prime2541391⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10934999827679 : Nat.Prime 10934999827679 :=
  primeOfLucas 10934999827679 7
    [⟨2, prime2⟩, ⟨1627, prime1627⟩, ⟨42463, prime42463⟩, ⟨79139, prime79139⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11856400945021 : Nat.Prime 11856400945021 :=
  primeOfLucas 11856400945021 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨647, prime647⟩, ⟨101806637, prime101806637⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12763660054721 : Nat.Prime 12763660054721 :=
  primeOfLucas 12763660054721 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨139, prime139⟩, ⟨439, prime439⟩, ⟨653651, prime653651⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14323193711311 : Nat.Prime 14323193711311 :=
  primeOfLucas 14323193711311 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨43, prime43⟩, ⟨1009386449, prime1009386449⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14401741087211 : Nat.Prime 14401741087211 :=
  primeOfLucas 14401741087211 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨113, prime113⟩, ⟨12744903617, prime12744903617⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime14780882080883 : Nat.Prime 14780882080883 :=
  primeOfLucas 14780882080883 2
    [⟨2, prime2⟩, ⟨7390441040441, prime7390441040441⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17637260034881 : Nat.Prime 17637260034881 :=
  primeOfLucas 17637260034881 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨97, prime97⟩, ⟨568210697, prime568210697⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime24942811499219 : Nat.Prime 24942811499219 :=
  primeOfLucas 24942811499219 2
    [⟨2, prime2⟩, ⟨351269, prime351269⟩, ⟨35503861, prime35503861⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25462058109757 : Nat.Prime 25462058109757 :=
  primeOfLucas 25462058109757 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨73, prime73⟩, ⟨1263751147, prime1263751147⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime27547678215997 : Nat.Prime 27547678215997 :=
  primeOfLucas 27547678215997 14
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨349, prime349⟩, ⟨4793, prime4793⟩, ⟨1372369, prime1372369⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime28697669455813 : Nat.Prime 28697669455813 :=
  primeOfLucas 28697669455813 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨131, prime131⟩, ⟨7523, prime7523⟩, ⟨49523, prime49523⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime31871860832753 : Nat.Prime 31871860832753 :=
  primeOfLucas 31871860832753 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨29, prime29⟩, ⟨31, prime31⟩, ⟨2215785653, prime2215785653⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime37430263948003 : Nat.Prime 37430263948003 :=
  primeOfLucas 37430263948003 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨151, prime151⟩, ⟨78163, prime78163⟩, ⟨528559, prime528559⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime48663496151353 : Nat.Prime 48663496151353 :=
  primeOfLucas 48663496151353 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨675881890991, prime675881890991⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime53014776476273 : Nat.Prime 53014776476273 :=
  primeOfLucas 53014776476273 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨37, prime37⟩, ⟨362558653, prime362558653⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime67121889890101 : Nat.Prime 67121889890101 :=
  primeOfLucas 67121889890101 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨23, prime23⟩, ⟨73, prime73⟩, ⟨133257673, prime133257673⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime74323515777853 : Nat.Prime 74323515777853 :=
  primeOfLucas 74323515777853 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨79, prime79⟩, ⟨109, prime109⟩, ⟨463, prime463⟩, ⟨7433, prime7433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime82324334351173 : Nat.Prime 82324334351173 :=
  primeOfLucas 82324334351173 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨210599, prime210599⟩, ⟨32575469, prime32575469⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime92551047539789 : Nat.Prime 92551047539789 :=
  primeOfLucas 92551047539789 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨53, prime53⟩, ⟨53, prime53⟩, ⟨22817203, prime22817203⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime102742738049683 : Nat.Prime 102742738049683 :=
  primeOfLucas 102742738049683 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨368153, prime368153⟩, ⟨15504233, prime15504233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime115213928697689 : Nat.Prime 115213928697689 :=
  primeOfLucas 115213928697689 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨14401741087211, prime14401741087211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime118996959723157 : Nat.Prime 118996959723157 :=
  primeOfLucas 118996959723157 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨107, prime107⟩, ⟨127, prime127⟩, ⟨243246089, prime243246089⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime126848469231149 : Nat.Prime 126848469231149 :=
  primeOfLucas 126848469231149 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨139, prime139⟩, ⟨1715373901, prime1715373901⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime157661163902833 : Nat.Prime 157661163902833 :=
  primeOfLucas 157661163902833 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨349, prime349⟩, ⟨40739, prime40739⟩, ⟨231019, prime231019⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime159232966981481 : Nat.Prime 159232966981481 :=
  primeOfLucas 159232966981481 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨599, prime599⟩, ⟨949397609, prime949397609⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime184505118612863 : Nat.Prime 184505118612863 :=
  primeOfLucas 184505118612863 5
    [⟨2, prime2⟩, ⟨59, prime59⟩, ⟨1563602700109, prime1563602700109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime196342372356257 : Nat.Prime 196342372356257 :=
  primeOfLucas 196342372356257 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨349, prime349⟩, ⟨358791833, prime358791833⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime198168459411337 : Nat.Prime 198168459411337 :=
  primeOfLucas 198168459411337 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨127, prime127⟩, ⟨24793, prime24793⟩, ⟨2622349, prime2622349⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime198984198405049 : Nat.Prime 198984198405049 :=
  primeOfLucas 198984198405049 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨23, prime23⟩, ⟨51496945757, prime51496945757⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime205592828435671 : Nat.Prime 205592828435671 :=
  primeOfLucas 205592828435671 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨151, prime151⟩, ⟨3491133103, prime3491133103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime222041385647231 : Nat.Prime 222041385647231 :=
  primeOfLucas 222041385647231 13
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨23, prime23⟩, ⟨107, prime107⟩, ⟨211, prime211⟩, ⟨277, prime277⟩, ⟨154369, prime154369⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime257599472328827 : Nat.Prime 257599472328827 :=
  primeOfLucas 257599472328827 2
    [⟨2, prime2⟩, ⟨389, prime389⟩, ⟨1669, prime1669⟩, ⟨198385093, prime198385093⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime297038149196359 : Nat.Prime 297038149196359 :=
  primeOfLucas 297038149196359 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨61, prime61⟩, ⟨167, prime167⟩, ⟨3539, prime3539⟩, ⟨1373201, prime1373201⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime302756422009117 : Nat.Prime 302756422009117 :=
  primeOfLucas 302756422009117 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨307, prime307⟩, ⟨19727, prime19727⟩, ⟨143653, prime143653⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime338431049916629 : Nat.Prime 338431049916629 :=
  primeOfLucas 338431049916629 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨23, prime23⟩, ⟨47, prime47⟩, ⟨71, prime71⟩, ⟨83, prime83⟩, ⟨313, prime313⟩, ⟨42433, prime42433⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime567704754958193 : Nat.Prime 567704754958193 :=
  primeOfLucas 567704754958193 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2971, prime2971⟩, ⟨11942627797, prime11942627797⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime618468313110367 : Nat.Prime 618468313110367 :=
  primeOfLucas 618468313110367 10
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨3259, prime3259⟩, ⟨4547, prime4547⟩, ⟨366103, prime366103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime679253585011429 : Nat.Prime 679253585011429 :=
  primeOfLucas 679253585011429 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨577, prime577⟩, ⟨3617, prime3617⟩, ⟨10733, prime10733⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime796279928888299 : Nat.Prime 796279928888299 :=
  primeOfLucas 796279928888299 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨53, prime53⟩, ⟨987251, prime987251⟩, ⟨2536361, prime2536361⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime890455629445247 : Nat.Prime 890455629445247 :=
  primeOfLucas 890455629445247 5
    [⟨2, prime2⟩, ⟨482123, prime482123⟩, ⟨923473501, prime923473501⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1213918097732779 : Nat.Prime 1213918097732779 :=
  primeOfLucas 1213918097732779 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨43, prime43⟩, ⟨197, prime197⟩, ⟨673, prime673⟩, ⟨1867819, prime1867819⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1233556970614027 : Nat.Prime 1233556970614027 :=
  primeOfLucas 1233556970614027 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨205592828435671, prime205592828435671⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1468058062009897 : Nat.Prime 1468058062009897 :=
  primeOfLucas 1468058062009897 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨647, prime647⟩, ⟨4502030317, prime4502030317⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1614746761926499 : Nat.Prime 1614746761926499 :=
  primeOfLucas 1614746761926499 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨23, prime23⟩, ⟨10804306087, prime10804306087⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1815093885356291 : Nat.Prime 1815093885356291 :=
  primeOfLucas 1815093885356291 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨17, prime17⟩, ⟨89, prime89⟩, ⟨222572447, prime222572447⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1953447638616853 : Nat.Prime 1953447638616853 :=
  primeOfLucas 1953447638616853 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨863, prime863⟩, ⟨26947078831, prime26947078831⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2453587368365873 : Nat.Prime 2453587368365873 :=
  primeOfLucas 2453587368365873 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨47, prime47⟩, ⟨10243, prime10243⟩, ⟨10883, prime10883⟩, ⟨29269, prime29269⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3256004744291207 : Nat.Prime 3256004744291207 :=
  primeOfLucas 3256004744291207 5
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨1117, prime1117⟩, ⟨50257844971, prime50257844971⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3457622042749267 : Nat.Prime 3457622042749267 :=
  primeOfLucas 3457622042749267 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨82324334351173, prime82324334351173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3817886922696307 : Nat.Prime 3817886922696307 :=
  primeOfLucas 3817886922696307 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨37430263948003, prime37430263948003⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4129098002478469 : Nat.Prime 4129098002478469 :=
  primeOfLucas 4129098002478469 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨213881, prime213881⟩, ⟨536266273, prime536266273⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5547676360117973 : Nat.Prime 5547676360117973 :=
  primeOfLucas 5547676360117973 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨241, prime241⟩, ⟨499, prime499⟩, ⟨1231, prime1231⟩, ⟨9368617, prime9368617⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7570390327211773 : Nat.Prime 7570390327211773 :=
  primeOfLucas 7570390327211773 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨97, prime97⟩, ⟨616669, prime616669⟩, ⟨3515539, prime3515539⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9019977507863893 : Nat.Prime 9019977507863893 :=
  primeOfLucas 9019977507863893 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨26633, prime26633⟩, ⟨3135895703, prime3135895703⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11632293942370469 : Nat.Prime 11632293942370469 :=
  primeOfLucas 11632293942370469 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨83, prime83⟩, ⟨349, prime349⟩, ⟨68669, prime68669⟩, ⟨1461979, prime1461979⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13119786661853243 : Nat.Prime 13119786661853243 :=
  primeOfLucas 13119786661853243 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨127, prime127⟩, ⟨7378957627589, prime7378957627589⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16486263798226393 : Nat.Prime 16486263798226393 :=
  primeOfLucas 16486263798226393 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2083, prime2083⟩, ⟨329778040451, prime329778040451⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17803984478124349 : Nat.Prime 17803984478124349 :=
  primeOfLucas 17803984478124349 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨307, prime307⟩, ⟨25570297523, prime25570297523⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime24829930066167773 : Nat.Prime 24829930066167773 :=
  primeOfLucas 24829930066167773 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨29, prime29⟩, ⟨31, prime31⟩, ⟨89, prime89⟩, ⟨852558943, prime852558943⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime30779216853274517 : Nat.Prime 30779216853274517 :=
  primeOfLucas 30779216853274517 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨59, prime59⟩, ⟨11856400945021, prime11856400945021⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime34206265007285669 : Nat.Prime 34206265007285669 :=
  primeOfLucas 34206265007285669 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨31, prime31⟩, ⟨61, prime61⟩, ⟨607, prime607⟩, ⟨5077, prime5077⟩, ⟨133403, prime133403⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime51828586622281841 : Nat.Prime 51828586622281841 :=
  primeOfLucas 51828586622281841 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨92551047539789, prime92551047539789⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime69186562412120809 : Nat.Prime 69186562412120809 :=
  primeOfLucas 69186562412120809 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨97, prime97⟩, ⟨9461, prime9461⟩, ⟨3141244451, prime3141244451⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime79869132504856291 : Nat.Prime 79869132504856291 :=
  primeOfLucas 79869132504856291 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨197, prime197⟩, ⟨251, prime251⟩, ⟨907, prime907⟩, ⟨59362267, prime59362267⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime84350684843543413 : Nat.Prime 84350684843543413 :=
  primeOfLucas 84350684843543413 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨5872367365883, prime5872367365883⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime114835914561123841 : Nat.Prime 114835914561123841 :=
  primeOfLucas 114835914561123841 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨349, prime349⟩, ⟨22621, prime22621⟩, ⟨38653, prime38653⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime120772443595719887 : Nat.Prime 120772443595719887 :=
  primeOfLucas 120772443595719887 5
    [⟨2, prime2⟩, ⟨51551, prime51551⟩, ⟨1171387980793, prime1171387980793⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime142369283693215237 : Nat.Prime 142369283693215237 :=
  primeOfLucas 142369283693215237 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7541, prime7541⟩, ⟨366019, prime366019⟩, ⟨614051, prime614051⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime211183720451069147 : Nat.Prime 211183720451069147 :=
  primeOfLucas 211183720451069147 2
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨2089, prime2089⟩, ⟨2539, prime2539⟩, ⟨32603, prime32603⟩, ⟨55511, prime55511⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime226890771544854929 : Nat.Prime 226890771544854929 :=
  primeOfLucas 226890771544854929 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨17383, prime17383⟩, ⟨80701, prime80701⟩, ⟨206299, prime206299⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime265633961668206727 : Nat.Prime 265633961668206727 :=
  primeOfLucas 265633961668206727 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨229, prime229⟩, ⟨154243, prime154243⟩, ⟨179057849, prime179057849⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime348355901370793093 : Nat.Prime 348355901370793093 :=
  primeOfLucas 348355901370793093 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨101, prime101⟩, ⟨173, prime173⟩, ⟨409, prime409⟩, ⟨580300709, prime580300709⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime473000157711296729 : Nat.Prime 473000157711296729 :=
  primeOfLucas 473000157711296729 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨103, prime103⟩, ⟨107, prime107⟩, ⟨5364759977671, prime5364759977671⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime631398425550472511 : Nat.Prime 631398425550472511 :=
  primeOfLucas 631398425550472511 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨9019977507863893, prime9019977507863893⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime687925847634172813 : Nat.Prime 687925847634172813 :=
  primeOfLucas 687925847634172813 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨239231, prime239231⟩, ⟨3803666017, prime3803666017⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime803810662170276379 : Nat.Prime 803810662170276379 :=
  primeOfLucas 803810662170276379 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨41, prime41⟩, ⟨2593, prime2593⟩, ⟨1260132285751, prime1260132285751⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime837572496846237547 : Nat.Prime 837572496846237547 :=
  primeOfLucas 837572496846237547 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3259, prime3259⟩, ⟨1190417, prime1190417⟩, ⟨35982197, prime35982197⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1675797084414989531 : Nat.Prime 1675797084414989531 :=
  primeOfLucas 1675797084414989531 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨29, prime29⟩, ⟨109, prime109⟩, ⟨53014776476273, prime53014776476273⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1746518852140345553 : Nat.Prime 1746518852140345553 :=
  primeOfLucas 1746518852140345553 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨109, prime109⟩, ⟨211, prime211⟩, ⟨4746181497403, prime4746181497403⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1825974273306994519 : Nat.Prime 1825974273306994519 :=
  primeOfLucas 1825974273306994519 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨74995301, prime74995301⟩, ⟨4057974853, prime4057974853⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2956572086314968059 : Nat.Prime 2956572086314968059 :=
  primeOfLucas 2956572086314968059 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨211183720451069147, prime211183720451069147⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3351594168829979063 : Nat.Prime 3351594168829979063 :=
  primeOfLucas 3351594168829979063 5
    [⟨2, prime2⟩, ⟨1675797084414989531, prime1675797084414989531⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4569735415745276093 : Nat.Prime 4569735415745276093 :=
  primeOfLucas 4569735415745276093 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨647, prime647⟩, ⟨1477051, prime1477051⟩, ⟨1195449659, prime1195449659⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4616153863503390041 : Nat.Prime 4616153863503390041 :=
  primeOfLucas 4616153863503390041 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨16486263798226393, prime16486263798226393⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6450306534844237243 : Nat.Prime 6450306534844237243 :=
  primeOfLucas 6450306534844237243 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨853, prime853⟩, ⟨25411, prime25411⟩, ⟨1836938227, prime1836938227⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7071389952745407137 : Nat.Prime 7071389952745407137 :=
  primeOfLucas 7071389952745407137 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨239, prime239⟩, ⟨48663496151353, prime48663496151353⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7273513281851561317 : Nat.Prime 7273513281851561317 :=
  primeOfLucas 7273513281851561317 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨17, prime17⟩, ⟨109, prime109⟩, ⟨131, prime131⟩, ⟨17461447307, prime17461447307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13009023869226815161 : Nat.Prime 13009023869226815161 :=
  primeOfLucas 13009023869226815161 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨421, prime421⟩, ⟨205783, prime205783⟩, ⟨417110017, prime417110017⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime17785850410538221439 : Nat.Prime 17785850410538221439 :=
  primeOfLucas 17785850410538221439 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨229, prime229⟩, ⟨5547676360117973, prime5547676360117973⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime25865547956113461907 : Nat.Prime 25865547956113461907 :=
  primeOfLucas 25865547956113461907 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨226890771544854929, prime226890771544854929⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime26007561155890556369 : Nat.Prime 26007561155890556369 :=
  primeOfLucas 26007561155890556369 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨43, prime43⟩, ⟨103, prime103⟩, ⟨31991, prime31991⟩, ⟨1638883601, prime1638883601⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime29571380222412571427 : Nat.Prime 29571380222412571427 :=
  primeOfLucas 29571380222412571427 2
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨1071160627, prime1071160627⟩, ⟨1061802263, prime1061802263⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime43720747418745873557 : Nat.Prime 43720747418745873557 :=
  primeOfLucas 43720747418745873557 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨409, prime409⟩, ⟨50077, prime50077⟩, ⟨533661625873, prime533661625873⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime49745452386343039229 : Nat.Prime 49745452386343039229 :=
  primeOfLucas 49745452386343039229 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨1294451423, prime1294451423⟩, ⟨1372491287, prime1372491287⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime98999459338435699919 : Nat.Prime 98999459338435699919 :=
  primeOfLucas 98999459338435699919 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7071389952745407137, prime7071389952745407137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime105857925181796387581 : Nat.Prime 105857925181796387581 :=
  primeOfLucas 105857925181796387581 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13763, prime13763⟩, ⟨319919, prime319919⟩, ⟨400699669, prime400699669⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime171857646012809566969 : Nat.Prime 171857646012809566969 :=
  primeOfLucas 171857646012809566969 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨109, prime109⟩, ⟨3457622042749267, prime3457622042749267⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime185155691294150619421 : Nat.Prime 185155691294150619421 :=
  primeOfLucas 185155691294150619421 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨19, prime19⟩, ⟨491537, prime491537⟩, ⟨2776700501, prime2776700501⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime207728898616807400249 : Nat.Prime 207728898616807400249 :=
  primeOfLucas 207728898616807400249 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨31, prime31⟩, ⟨43, prime43⟩, ⟨859, prime859⟩, ⟨1831, prime1831⟩, ⟨2749, prime2749⟩, ⟨346559, prime346559⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime256706022814086417731 : Nat.Prime 256706022814086417731 :=
  primeOfLucas 256706022814086417731 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨6217, prime6217⟩, ⟨4129098002478469, prime4129098002478469⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime381822633837908972431 : Nat.Prime 381822633837908972431 :=
  primeOfLucas 381822633837908972431 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨1487, prime1487⟩, ⟨4037171, prime4037171⟩, ⟨2120080253, prime2120080253⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1407496284259517575399 : Nat.Prime 1407496284259517575399 :=
  primeOfLucas 1407496284259517575399 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨31, prime31⟩, ⟨687925847634172813, prime687925847634172813⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1567788427285810782881 : Nat.Prime 1567788427285810782881 :=
  primeOfLucas 1567788427285810782881 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨283, prime283⟩, ⟨337, prime337⟩, ⟨102742738049683, prime102742738049683⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2522943287475336076931 : Nat.Prime 2522943287475336076931 :=
  primeOfLucas 2522943287475336076931 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨79, prime79⟩, ⟨911, prime911⟩, ⟨184505118612863, prime184505118612863⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3657518184562395883481 : Nat.Prime 3657518184562395883481 :=
  primeOfLucas 3657518184562395883481 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨8361953, prime8361953⟩, ⟨10934999827679, prime10934999827679⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5693409450837091392553 : Nat.Prime 5693409450837091392553 :=
  primeOfLucas 5693409450837091392553 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨23, prime23⟩, ⟨890455629445247, prime890455629445247⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7083216645267849385001 : Nat.Prime 7083216645267849385001 :=
  primeOfLucas 7083216645267849385001 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨31, prime31⟩, ⟨31, prime31⟩, ⟨2833, prime2833⟩, ⟨2106655907, prime2106655907⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13101615524050880551199 : Nat.Prime 13101615524050880551199 :=
  primeOfLucas 13101615524050880551199 13
    [⟨2, prime2⟩, ⟨227, prime227⟩, ⟨429937, prime429937⟩, ⟨67121889890101, prime67121889890101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime27610708023890651203183 : Nat.Prime 27610708023890651203183 :=
  primeOfLucas 27610708023890651203183 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨46261, prime46261⟩, ⟨67433, prime67433⟩, ⟨68881, prime68881⟩, ⟨793187, prime793187⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime32056843864181470320541 : Nat.Prime 32056843864181470320541 :=
  primeOfLucas 32056843864181470320541 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨89, prime89⟩, ⟨30169, prime30169⟩, ⟨198984198405049, prime198984198405049⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime64502434019215168363033 : Nat.Prime 64502434019215168363033 :=
  primeOfLucas 64502434019215168363033 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨127, prime127⟩, ⟨1613, prime1613⟩, ⟨13119786661853243, prime13119786661853243⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime64972933175228881583749 : Nat.Prime 64972933175228881583749 :=
  primeOfLucas 64972933175228881583749 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨23, prime23⟩, ⟨109, prime109⟩, ⟨701, prime701⟩, ⟨25462058109757, prime25462058109757⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime90133566917913517709497 : Nat.Prime 90133566917913517709497 :=
  primeOfLucas 90133566917913517709497 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨127, prime127⟩, ⟨29571380222412571427, prime29571380222412571427⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime117070097457656623005977 : Nat.Prime 117070097457656623005977 :=
  primeOfLucas 117070097457656623005977 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨59, prime59⟩, ⟨103, prime103⟩, ⟨162917, prime162917⟩, ⟨14780882080883, prime14780882080883⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime204962740230135290131909 : Nat.Prime 204962740230135290131909 :=
  primeOfLucas 204962740230135290131909 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5693409450837091392553, prime5693409450837091392553⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime406927938325767068295577 : Nat.Prime 406927938325767068295577 :=
  primeOfLucas 406927938325767068295577 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨413869, prime413869⟩, ⟨53557417, prime53557417⟩, ⟨254977871, prime254977871⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime461291203265457936024109 : Nat.Prime 461291203265457936024109 :=
  primeOfLucas 461291203265457936024109 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨41, prime41⟩, ⟨43, prime43⟩, ⟨79869132504856291, prime79869132504856291⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime694786550303622241850993 : Nat.Prime 694786550303622241850993 :=
  primeOfLucas 694786550303622241850993 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨23, prime23⟩, ⟨409, prime409⟩, ⟨4616153863503390041, prime4616153863503390041⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime805677115960204339315267 : Nat.Prime 805677115960204339315267 :=
  primeOfLucas 805677115960204339315267 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨41, prime41⟩, ⟨877, prime877⟩, ⟨1217, prime1217⟩, ⟨56543, prime56543⟩, ⟨1644534401, prime1644534401⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime979820955482707363449737 : Nat.Prime 979820955482707363449737 :=
  primeOfLucas 979820955482707363449737 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨89, prime89⟩, ⟨105857925181796387581, prime105857925181796387581⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3687531861438052950582913 : Nat.Prime 3687531861438052950582913 :=
  primeOfLucas 3687531861438052950582913 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨97, prime97⟩, ⟨98999459338435699919, prime98999459338435699919⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3713714829105113122459933 : Nat.Prime 3713714829105113122459933 :=
  primeOfLucas 3713714829105113122459933 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨517200601, prime517200601⟩, ⟨4499006741617, prime4499006741617⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4091102936121805539709429 : Nat.Prime 4091102936121805539709429 :=
  primeOfLucas 4091102936121805539709429 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨17, prime17⟩, ⟨103, prime103⟩, ⟨744493, prime744493⟩, ⟨9261041, prime9261041⟩, ⟨9413071, prime9413071⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4445303707316031001009861 : Nat.Prime 4445303707316031001009861 :=
  primeOfLucas 4445303707316031001009861 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨67, prime67⟩, ⟨359, prime359⟩, ⟨1697, prime1697⟩, ⟨1815093885356291, prime1815093885356291⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5959358935984527488648293 : Nat.Prime 5959358935984527488648293 :=
  primeOfLucas 5959358935984527488648293 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨127, prime127⟩, ⟨313, prime313⟩, ⟨1868713421, prime1868713421⟩, ⟨6685402121, prime6685402121⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime5996189356733355044555777 : Nat.Prime 5996189356733355044555777 :=
  primeOfLucas 5996189356733355044555777 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨31, prime31⟩, ⟨30779216853274517, prime30779216853274517⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime12664651565767139143440203 : Nat.Prime 12664651565767139143440203 :=
  primeOfLucas 12664651565767139143440203 2
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨409, prime409⟩, ⟨1407496284259517575399, prime1407496284259517575399⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime38555914826054546965902503 : Nat.Prime 38555914826054546965902503 :=
  primeOfLucas 38555914826054546965902503 5
    [⟨2, prime2⟩, ⟨5751877, prime5751877⟩, ⟨3351594168829979063, prime3351594168829979063⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime64612698803427035828056549 : Nat.Prime 64612698803427035828056549 :=
  primeOfLucas 64612698803427035828056549 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨20857, prime20857⟩, ⟨74071, prime74071⟩, ⟨103981, prime103981⟩, ⟨33518347297, prime33518347297⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime108080547438599574996667381 : Nat.Prime 108080547438599574996667381 :=
  primeOfLucas 108080547438599574996667381 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨499, prime499⟩, ⟨228751, prime228751⟩, ⟨1213918097732779, prime1213918097732779⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime153572881555945367801472511 : Nat.Prime 153572881555945367801472511 :=
  primeOfLucas 153572881555945367801472511 7
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨41, prime41⟩, ⟨109, prime109⟩, ⟨381822633837908972431, prime381822633837908972431⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime527139582257152360326147113 : Nat.Prime 527139582257152360326147113 :=
  primeOfLucas 527139582257152360326147113 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨1926326881, prime1926326881⟩, ⟨34206265007285669, prime34206265007285669⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1196906582799680540867932481 : Nat.Prime 1196906582799680540867932481 :=
  primeOfLucas 1196906582799680540867932481 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨4697259011, prime4697259011⟩, ⟨796279928888299, prime796279928888299⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1286107462301499088611236017 : Nat.Prime 1286107462301499088611236017 :=
  primeOfLucas 1286107462301499088611236017 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨83, prime83⟩, ⟨197, prime197⟩, ⟨1627, prime1627⟩, ⟨6607, prime6607⟩, ⟨60324620789, prime60324620789⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3605014511370167658033407009 : Nat.Prime 3605014511370167658033407009 :=
  primeOfLucas 3605014511370167658033407009 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨317, prime317⟩, ⟨419, prime419⟩, ⟨405781, prime405781⟩, ⟨18528907, prime18528907⟩, ⟨112808609, prime112808609⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9293781619204650634363907567 : Nat.Prime 9293781619204650634363907567 :=
  primeOfLucas 9293781619204650634363907567 10
    [⟨2, prime2⟩, ⟨11, prime11⟩, ⟨7681, prime7681⟩, ⟨345397373, prime345397373⟩, ⟨159232966981481, prime159232966981481⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime10255873343730509492930065799 : Nat.Prime 10255873343730509492930065799 :=
  primeOfLucas 10255873343730509492930065799 7
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨38555914826054546965902503, prime38555914826054546965902503⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime20511746687461018985860131599 : Nat.Prime 20511746687461018985860131599 :=
  primeOfLucas 20511746687461018985860131599 13
    [⟨2, prime2⟩, ⟨10255873343730509492930065799, prime10255873343730509492930065799⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime35219468381230647874180972343 : Nat.Prime 35219468381230647874180972343 :=
  primeOfLucas 35219468381230647874180972343 5
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨233, prime233⟩, ⟨26437, prime26437⟩, ⟨63629, prime63629⟩, ⟨1953447638616853, prime1953447638616853⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime45631782073509981025650312961 : Nat.Prime 45631782073509981025650312961 :=
  primeOfLucas 45631782073509981025650312961 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨3657518184562395883481, prime3657518184562395883481⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime46599659711047809652593889369 : Nat.Prime 46599659711047809652593889369 :=
  primeOfLucas 46599659711047809652593889369 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨103, prime103⟩, ⟨382363, prime382363⟩, ⟨1825974273306994519, prime1825974273306994519⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime237423674885491538621076502007 : Nat.Prime 237423674885491538621076502007 :=
  primeOfLucas 237423674885491538621076502007 5
    [⟨2, prime2⟩, ⟨773, prime773⟩, ⟨153572881555945367801472511, prime153572881555945367801472511⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime449329386292232535250647435097 : Nat.Prime 449329386292232535250647435097 :=
  primeOfLucas 449329386292232535250647435097 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨19, prime19⟩, ⟨677, prime677⟩, ⟨5690317, prime5690317⟩, ⟨15767761, prime15767761⟩, ⟨136319461, prime136319461⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime844772633693772615371978758153 : Nat.Prime 844772633693772615371978758153 :=
  primeOfLucas 844772633693772615371978758153 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨1373, prime1373⟩, ⟨406927938325767068295577, prime406927938325767068295577⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2333058913172380761753692385973 : Nat.Prime 2333058913172380761753692385973 :=
  primeOfLucas 2333058913172380761753692385973 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨127, prime127⟩, ⟨151, prime151⟩, ⟨12612757, prime12612757⟩, ⟨803810662170276379, prime803810662170276379⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4440229063165570528694341031719 : Nat.Prime 4440229063165570528694341031719 :=
  primeOfLucas 4440229063165570528694341031719 11
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨22754797097, prime22754797097⟩, ⟨2956572086314968059, prime2956572086314968059⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6664335513630341437600880349241 : Nat.Prime 6664335513630341437600880349241 :=
  primeOfLucas 6664335513630341437600880349241 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨23, prime23⟩, ⟨37, prime37⟩, ⟨805677115960204339315267, prime805677115960204339315267⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime11264029918519957463227353215971 : Nat.Prime 11264029918519957463227353215971 :=
  primeOfLucas 11264029918519957463227353215971 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨107, prime107⟩, ⟨1721, prime1721⟩, ⟨3571, prime3571⟩, ⟨175361, prime175361⟩, ⟨3256004744291207, prime3256004744291207⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime62098793561156554877994088386569 : Nat.Prime 62098793561156554877994088386569 :=
  primeOfLucas 62098793561156554877994088386569 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨113, prime113⟩, ⟨839, prime839⟩, ⟨29867, prime29867⟩, ⟨6131641, prime6131641⟩, ⟨480213946879, prime480213946879⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime121053471248241914255771452074053 : Nat.Prime 121053471248241914255771452074053 :=
  primeOfLucas 121053471248241914255771452074053 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨43, prime43⟩, ⟨47, prime47⟩, ⟨6763, prime6763⟩, ⟨13101615524050880551199, prime13101615524050880551199⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime201680966734278289582033434408023 : Nat.Prime 201680966734278289582033434408023 :=
  primeOfLucas 201680966734278289582033434408023 5
    [⟨2, prime2⟩, ⟨672193, prime672193⟩, ⟨10473722609957, prime10473722609957⟩, ⟨14323193711311, prime14323193711311⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime269713294669918387873542906279953 : Nat.Prime 269713294669918387873542906279953 :=
  primeOfLucas 269713294669918387873542906279953 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨71, prime71⟩, ⟨237423674885491538621076502007, prime237423674885491538621076502007⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime575563253225402647909054046710513 : Nat.Prime 575563253225402647909054046710513 :=
  primeOfLucas 575563253225402647909054046710513 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨43, prime43⟩, ⟨139, prime139⟩, ⟨4697113027, prime4697113027⟩, ⟨142369283693215237, prime142369283693215237⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime919114473188091363000818664369911 : Nat.Prime 919114473188091363000818664369911 :=
  primeOfLucas 919114473188091363000818664369911 14
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨991, prime991⟩, ⟨34748897, prime34748897⟩, ⟨35488813859, prime35488813859⟩, ⟨75207896587, prime75207896587⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1010145082205879109459017954438383 : Nat.Prime 1010145082205879109459017954438383 :=
  primeOfLucas 1010145082205879109459017954438383 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨280591, prime280591⟩, ⟨7732427, prime7732427⟩, ⟨25865547956113461907, prime25865547956113461907⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1146082321503356186450588334541909 : Nat.Prime 1146082321503356186450588334541909 :=
  primeOfLucas 1146082321503356186450588334541909 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨67487207, prime67487207⟩, ⟨963984121, prime963984121⟩, ⟨1468058062009897, prime1468058062009897⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1457233164652026047607334399769549 : Nat.Prime 1457233164652026047607334399769549 :=
  primeOfLucas 1457233164652026047607334399769549 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨19, prime19⟩, ⟨167, prime167⟩, ⟨173, prime173⟩, ⟨523667002657, prime523667002657⟩, ⟨115213928697689, prime115213928697689⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2876642249172016326160696843982089 : Nat.Prime 2876642249172016326160696843982089 :=
  primeOfLucas 2876642249172016326160696843982089 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨443, prime443⟩, ⟨379373067751, prime379373067751⟩, ⟨297038149196359, prime297038149196359⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime42965845405183475755389522097684729 : Nat.Prime 42965845405183475755389522097684729 :=
  primeOfLucas 42965845405183475755389522097684729 17
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨41, prime41⟩, ⟨311, prime311⟩, ⟨389659, prime389659⟩, ⟨4380403, prime4380403⟩, ⟨618468313110367, prime618468313110367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime272228366701110094945972142240159033 : Nat.Prime 272228366701110094945972142240159033 :=
  primeOfLucas 272228366701110094945972142240159033 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨631, prime631⟩, ⟨2775011, prime2775011⟩, ⟨80308060993, prime80308060993⟩, ⟨379883779159, prime379883779159⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime458830307187721731781832219556946069 : Nat.Prime 458830307187721731781832219556946069 :=
  primeOfLucas 458830307187721731781832219556946069 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨139, prime139⟩, ⟨179, prime179⟩, ⟨47938259, prime47938259⟩, ⟨32056843864181470320541, prime32056843864181470320541⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2993894450911519023373739552695478797 : Nat.Prime 2993894450911519023373739552695478797 :=
  primeOfLucas 2993894450911519023373739552695478797 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨229, prime229⟩, ⟨121053471248241914255771452074053, prime121053471248241914255771452074053⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime21078494270349144640203795405271495583 : Nat.Prime 21078494270349144640203795405271495583 :=
  primeOfLucas 21078494270349144640203795405271495583 7
    [⟨2, prime2⟩, ⟨29, prime29⟩, ⟨31, prime31⟩, ⟨89, prime89⟩, ⟨151, prime151⟩, ⟨151, prime151⟩, ⟨16811, prime16811⟩, ⟨154613, prime154613⟩, ⟨3343037, prime3343037⟩, ⟨664852424791, prime664852424791⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime42619519799305844430755146753293262943 : Nat.Prime 42619519799305844430755146753293262943 :=
  primeOfLucas 42619519799305844430755146753293262943 7
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨18061, prime18061⟩, ⟨62098793561156554877994088386569, prime62098793561156554877994088386569⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime85239039598611688861510293506586525887 : Nat.Prime 85239039598611688861510293506586525887 :=
  primeOfLucas 85239039598611688861510293506586525887 5
    [⟨2, prime2⟩, ⟨42619519799305844430755146753293262943, prime42619519799305844430755146753293262943⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime100232697175728485028323519008863739429 : Nat.Prime 100232697175728485028323519008863739429 :=
  primeOfLucas 100232697175728485028323519008863739429 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨2281, prime2281⟩, ⟨567704754958193, prime567704754958193⟩, ⟨6450306534844237243, prime6450306534844237243⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime300252152912781460965937869044121029341 : Nat.Prime 300252152912781460965937869044121029341 :=
  primeOfLucas 300252152912781460965937869044121029341 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨113, prime113⟩, ⟨661, prime661⟩, ⟨5584674701497, prime5584674701497⟩, ⟨631398425550472511, prime631398425550472511⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1251163891299967635860272509229764287909 : Nat.Prime 1251163891299967635860272509229764287909 :=
  primeOfLucas 1251163891299967635860272509229764287909 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨139, prime139⟩, ⟨506797, prime506797⟩, ⟨4440229063165570528694341031719, prime4440229063165570528694341031719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime8778333171415791489415008872975671482469 : Nat.Prime 8778333171415791489415008872975671482469 :=
  primeOfLucas 8778333171415791489415008872975671482469 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨31, prime31⟩, ⟨2003, prime2003⟩, ⟨1614746761926499, prime1614746761926499⟩, ⟨3817886922696307, prime3817886922696307⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime58173423339751902869230813472914416283229 : Nat.Prime 58173423339751902869230813472914416283229 :=
  primeOfLucas 58173423339751902869230813472914416283229 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨61, prime61⟩, ⟨1233556970614027, prime1233556970614027⟩, ⟨27610708023890651203183, prime27610708023890651203183⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime104098941490565575247641178172348560863433 : Nat.Prime 104098941490565575247641178172348560863433 :=
  primeOfLucas 104098941490565575247641178172348560863433 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨307, prime307⟩, ⟨1193, prime1193⟩, ⟨1146082321503356186450588334541909, prime1146082321503356186450588334541909⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime113168383863912383665686056179079328962617 : Nat.Prime 113168383863912383665686056179079328962617 :=
  primeOfLucas 113168383863912383665686056179079328962617 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨4679, prime4679⟩, ⟨101279, prime101279⟩, ⟨154001, prime154001⟩, ⟨64612698803427035828056549, prime64612698803427035828056549⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime514547592795563165706564951879355960859701 : Nat.Prime 514547592795563165706564951879355960859701 :=
  primeOfLucas 514547592795563165706564951879355960859701 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨131, prime131⟩, ⟨373272577, prime373272577⟩, ⟨4099844553881, prime4099844553881⟩, ⟨24942811499219, prime24942811499219⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime949690707206591257658731804641172954333459 : Nat.Prime 949690707206591257658731804641172954333459 :=
  primeOfLucas 949690707206591257658731804641172954333459 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨73, prime73⟩, ⟨73, prime73⟩, ⟨503, prime503⟩, ⟨952111, prime952111⟩, ⟨6597323, prime6597323⟩, ⟨36493619, prime36493619⟩, ⟨257599472328827, prime257599472328827⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime50455592168903227107903715726570129520096917 : Nat.Prime 50455592168903227107903715726570129520096917 :=
  primeOfLucas 50455592168903227107903715726570129520096917 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨97, prime97⟩, ⟨3848243389, prime3848243389⟩, ⟨11264029918519957463227353215971, prime11264029918519957463227353215971⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime191437330788353810703161186390934601749418469 : Nat.Prime 191437330788353810703161186390934601749418469 :=
  primeOfLucas 191437330788353810703161186390934601749418469 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨89, prime89⟩, ⟨1353887, prime1353887⟩, ⟨14656963, prime14656963⟩, ⟨544749497, prime544749497⟩, ⟨49745452386343039229, prime49745452386343039229⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime685768086213879870822884038313998613512717997 : Nat.Prime 685768086213879870822884038313998613512717997 :=
  primeOfLucas 685768086213879870822884038313998613512717997 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨17, prime17⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨491, prime491⟩, ⟨272228366701110094945972142240159033, prime272228366701110094945972142240159033⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime7008531058606134366351354208075730417605687061 : Nat.Prime 7008531058606134366351354208075730417605687061 :=
  primeOfLucas 7008531058606134366351354208075730417605687061 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨61, prime61⟩, ⟨837572496846237547, prime837572496846237547⟩, ⟨979820955482707363449737, prime979820955482707363449737⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime164309144186724605822604107161663474799516846681 : Nat.Prime 164309144186724605822604107161663474799516846681 :=
  primeOfLucas 164309144186724605822604107161663474799516846681 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨29, prime29⟩, ⟨109, prime109⟩, ⟨421, prime421⟩, ⟨1031, prime1031⟩, ⟨2993894450911519023373739552695478797, prime2993894450911519023373739552695478797⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime216369969683172731782792581732918506525243702069 : Nat.Prime 216369969683172731782792581732918506525243702069 :=
  primeOfLucas 216369969683172731782792581732918506525243702069 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨50411, prime50411⟩, ⟨89804629, prime89804629⟩, ⟨919114473188091363000818664369911, prime919114473188091363000818664369911⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime269801013130578289260026585367485151878717233637 : Nat.Prime 269801013130578289260026585367485151878717233637 :=
  primeOfLucas 269801013130578289260026585367485151878717233637 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨51828586622281841, prime51828586622281841⟩, ⟨3605014511370167658033407009, prime3605014511370167658033407009⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime39195996877934852263618496850257438610166561426207 : Nat.Prime 39195996877934852263618496850257438610166561426207 :=
  primeOfLucas 39195996877934852263618496850257438610166561426207 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨858589, prime858589⟩, ⟨2247541, prime2247541⟩, ⟨3845314939, prime3845314939⟩, ⟨9207398301349, prime9207398301349⟩, ⟨31871860832753, prime31871860832753⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime71886806411385266818871175012413599350287882353789 : Nat.Prime 71886806411385266818871175012413599350287882353789 :=
  primeOfLucas 71886806411385266818871175012413599350287882353789 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨349, prime349⟩, ⟨43720747418745873557, prime43720747418745873557⟩, ⟨12664651565767139143440203, prime12664651565767139143440203⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime627135950046957636217895949604119017762664982819313 : Nat.Prime 627135950046957636217895949604119017762664982819313 :=
  primeOfLucas 627135950046957636217895949604119017762664982819313 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨39195996877934852263618496850257438610166561426207, prime39195996877934852263618496850257438610166561426207⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime4337164459554189228512446723299955772556035600216861 : Nat.Prime 4337164459554189228512446723299955772556035600216861 :=
  primeOfLucas 4337164459554189228512446723299955772556035600216861 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨256706022814086417731, prime256706022814086417731⟩, ⟨844772633693772615371978758153, prime844772633693772615371978758153⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime9045895269141802005455245118874839920795243025964953 : Nat.Prime 9045895269141802005455245118874839920795243025964953 :=
  primeOfLucas 9045895269141802005455245118874839920795243025964953 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨73, prime73⟩, ⟨2719, prime2719⟩, ⟨3909313092313, prime3909313092313⟩, ⟨1457233164652026047607334399769549, prime1457233164652026047607334399769549⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15122794963477958801767628736641696877820044716621489 : Nat.Prime 15122794963477958801767628736641696877820044716621489 :=
  primeOfLucas 15122794963477958801767628736641696877820044716621489 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨313, prime313⟩, ⟨2522943287475336076931, prime2522943287475336076931⟩, ⟨1196906582799680540867932481, prime1196906582799680540867932481⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2210377779810599738874402632542748023280773857561455801 : Nat.Prime 2210377779810599738874402632542748023280773857561455801 :=
  primeOfLucas 2210377779810599738874402632542748023280773857561455801 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨17, prime17⟩, ⟨73, prime73⟩, ⟨53013347, prime53013347⟩, ⟨222041385647231, prime222041385647231⟩, ⟨108080547438599574996667381, prime108080547438599574996667381⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime33270794494862287942126749490038623066541566189518417901 : Nat.Prime 33270794494862287942126749490038623066541566189518417901 :=
  primeOfLucas 33270794494862287942126749490038623066541566189518417901 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨19, prime19⟩, ⟨4569735415745276093, prime4569735415745276093⟩, ⟨201680966734278289582033434408023, prime201680966734278289582033434408023⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime37039384484592776011496295016981622297628544025851992941 : Nat.Prime 37039384484592776011496295016981622297628544025851992941 :=
  primeOfLucas 37039384484592776011496295016981622297628544025851992941 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨61, prime61⟩, ⟨4337164459554189228512446723299955772556035600216861, prime4337164459554189228512446723299955772556035600216861⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime676225826717693246267753651425201502096185217869204605841 : Nat.Prime 676225826717693246267753651425201502096185217869204605841 :=
  primeOfLucas 676225826717693246267753651425201502096185217869204605841 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨109, prime109⟩, ⟨28697669455813, prime28697669455813⟩, ⟨300252152912781460965937869044121029341, prime300252152912781460965937869044121029341⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime755329623338365767690003976874558819319370593128035091773 : Nat.Prime 755329623338365767690003976874558819319370593128035091773 :=
  primeOfLucas 755329623338365767690003976874558819319370593128035091773 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨61, prime61⟩, ⟨23017, prime23017⟩, ⟨49429, prime49429⟩, ⟨5327701, prime5327701⟩, ⟨6303162421, prime6303162421⟩, ⟨1286107462301499088611236017, prime1286107462301499088611236017⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime6395375588121100883440814657083560825282870457413014051377 : Nat.Prime 6395375588121100883440814657083560825282870457413014051377 :=
  primeOfLucas 6395375588121100883440814657083560825282870457413014051377 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨103, prime103⟩, ⟨9045895269141802005455245118874839920795243025964953, prime9045895269141802005455245118874839920795243025964953⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime16604357881937225238424512575661123150885173218001655977113 : Nat.Prime 16604357881937225238424512575661123150885173218001655977113 :=
  primeOfLucas 16604357881937225238424512575661123150885173218001655977113 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨313, prime313⟩, ⟨2210377779810599738874402632542748023280773857561455801, prime2210377779810599738874402632542748023280773857561455801⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime1267414748406860844837814708626360987524116889239516863392899 : Nat.Prime 1267414748406860844837814708626360987524116889239516863392899 :=
  primeOfLucas 1267414748406860844837814708626360987524116889239516863392899 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨6336519473, prime6336519473⟩, ⟨1581528957637, prime1581528957637⟩, ⟨21078494270349144640203795405271495583, prime21078494270349144640203795405271495583⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime2975591535078494718909305165623136593204335955651117007329441 : Nat.Prime 2975591535078494718909305165623136593204335955651117007329441 :=
  primeOfLucas 2975591535078494718909305165623136593204335955651117007329441 23
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨139, prime139⟩, ⟨1021, prime1021⟩, ⟨14149, prime14149⟩, ⟨379963, prime379963⟩, ⟨1434507527, prime1434507527⟩, ⟨269713294669918387873542906279953, prime269713294669918387873542906279953⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime61215612744362229891517172886374051822671685076055638391932761 : Nat.Prime 61215612744362229891517172886374051822671685076055638391932761 :=
  primeOfLucas 61215612744362229891517172886374051822671685076055638391932761 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨31, prime31⟩, ⟨401, prime401⟩, ⟨421, prime421⟩, ⟨521, prime521⟩, ⟨547, prime547⟩, ⟨883, prime883⟩, ⟨13632947, prime13632947⟩, ⟨85239039598611688861510293506586525887, prime85239039598611688861510293506586525887⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime146077849095258012979038455861030312917057687842761187789973177 : Nat.Prime 146077849095258012979038455861030312917057687842761187789973177 :=
  primeOfLucas 146077849095258012979038455861030312917057687842761187789973177 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨23, prime23⟩, ⟨127, prime127⟩, ⟨811, prime811⟩, ⟨907, prime907⟩, ⟨2982848783, prime2982848783⟩, ⟨949690707206591257658731804641172954333459, prime949690707206591257658731804641172954333459⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3642077276006204715526548004486882147594843940603326473967528439 : Nat.Prime 3642077276006204715526548004486882147594843940603326473967528439 :=
  primeOfLucas 3642077276006204715526548004486882147594843940603326473967528439 13
    [⟨2, prime2⟩, ⟨23, prime23⟩, ⟨53, prime53⟩, ⟨8786123, prime8786123⟩, ⟨137556276163, prime137556276163⟩, ⟨430004845931, prime430004845931⟩, ⟨10821334368077, prime10821334368077⟩, ⟨265633961668206727, prime265633961668206727⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime62445757679625501623613464788119810740822352982203619037814633403 : Nat.Prime 62445757679625501623613464788119810740822352982203619037814633403 :=
  primeOfLucas 62445757679625501623613464788119810740822352982203619037814633403 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨13, prime13⟩, ⟨29, prime29⟩, ⟨12289, prime12289⟩, ⟨527139582257152360326147113, prime527139582257152360326147113⟩, ⟨35219468381230647874180972343, prime35219468381230647874180972343⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime80301657687590797172184505227259097921678080254248376642081905777 : Nat.Prime 80301657687590797172184505227259097921678080254248376642081905777 :=
  primeOfLucas 80301657687590797172184505227259097921678080254248376642081905777 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨337, prime337⟩, ⟨677, prime677⟩, ⟨8089, prime8089⟩, ⟨11887, prime11887⟩, ⟨211873, prime211873⟩, ⟨465989, prime465989⟩, ⟨249330332327, prime249330332327⟩, ⟨9293781619204650634363907567, prime9293781619204650634363907567⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime502098685634155897289177493194939124676750877902497950209192655217041100557 : Nat.Prime 502098685634155897289177493194939124676750877902497950209192655217041100557 :=
  primeOfLucas 502098685634155897289177493194939124676750877902497950209192655217041100557 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨349, prime349⟩, ⟨13457, prime13457⟩, ⟨20511746687461018985860131599, prime20511746687461018985860131599⟩, ⟨100232697175728485028323519008863739429, prime100232697175728485028323519008863739429⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime714696272793328144398266086141957836924682538824991661733398808429300038647 : Nat.Prime 714696272793328144398266086141957836924682538824991661733398808429300038647 :=
  primeOfLucas 714696272793328144398266086141957836924682538824991661733398808429300038647 5
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨301186139, prime301186139⟩, ⟨62445757679625501623613464788119810740822352982203619037814633403, prime62445757679625501623613464788119810740822352982203619037814633403⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15971330269144846039246876225999124906492824909441141855981389550399714935349 : Nat.Prime 15971330269144846039246876225999124906492824909441141855981389550399714935349 :=
  primeOfLucas 15971330269144846039246876225999124906492824909441141855981389550399714935349 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨43, prime43⟩, ⟨5419, prime5419⟩, ⟨120772443595719887, prime120772443595719887⟩, ⟨17785850410538221439, prime17785850410538221439⟩, ⟨6664335513630341437600880349241, prime6664335513630341437600880349241⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime218077088253547751118150364218766113473203559083882843634003476434461277737777 : Nat.Prime 218077088253547751118150364218766113473203559083882843634003476434461277737777 :=
  primeOfLucas 218077088253547751118150364218766113473203559083882843634003476434461277737777 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨43, prime43⟩, ⟨253733801, prime253733801⟩, ⟨3642077276006204715526548004486882147594843940603326473967528439, prime3642077276006204715526548004486882147594843940603326473967528439⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13336720310605842975259952816448849283990680938489330771771124722348868478590337 : Nat.Prime 13336720310605842975259952816448849283990680938489330771771124722348868478590337 :=
  primeOfLucas 13336720310605842975259952816448849283990680938489330771771124722348868478590337 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨409, prime409⟩, ⟨126279787, prime126279787⟩, ⟨3247895129, prime3247895129⟩, ⟨204962740230135290131909, prime204962740230135290131909⟩, ⟨1010145082205879109459017954438383, prime1010145082205879109459017954438383⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime18619036413957272264883441567192329032271546458004763406349665089689393272516381 : Nat.Prime 18619036413957272264883441567192329032271546458004763406349665089689393272516381 :=
  primeOfLucas 18619036413957272264883441567192329032271546458004763406349665089689393272516381 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨71, prime71⟩, ⟨409, prime409⟩, ⟨439, prime439⟩, ⟨5927, prime5927⟩, ⟨611259217, prime611259217⟩, ⟨31052919803, prime31052919803⟩, ⟨216369969683172731782792581732918506525243702069, prime216369969683172731782792581732918506525243702069⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime546889939021685433057736691102762671948973556024580503929914710243151433970315133 : Nat.Prime 546889939021685433057736691102762671948973556024580503929914710243151433970315133 :=
  primeOfLucas 546889939021685433057736691102762671948973556024580503929914710243151433970315133 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨41, prime41⟩, ⟨307, prime307⟩, ⟨27046681, prime27046681⟩, ⟨2453587368365873, prime2453587368365873⟩, ⟨627135950046957636217895949604119017762664982819313, prime627135950046957636217895949604119017762664982819313⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime174802489983036114824652187998285176088688960233070621341831261037900623118593165911 : Nat.Prime 174802489983036114824652187998285176088688960233070621341831261037900623118593165911 :=
  primeOfLucas 174802489983036114824652187998285176088688960233070621341831261037900623118593165911 14
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨266183, prime266183⟩, ⟨77168353, prime77168353⟩, ⟨4445303707316031001009861, prime4445303707316031001009861⟩, ⟨191437330788353810703161186390934601749418469, prime191437330788353810703161186390934601749418469⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 :=
  primeOfLucas 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨29, prime29⟩, ⟨31, prime31⟩, ⟨41, prime41⟩, ⟨43, prime43⟩, ⟨71, prime71⟩, ⟨113, prime113⟩, ⟨127, prime127⟩, ⟨281, prime281⟩, ⟨283, prime283⟩, ⟨86171, prime86171⟩, ⟨122921, prime122921⟩, ⟨1681003, prime1681003⟩, ⟨7416361, prime7416361⟩, ⟨47392381, prime47392381⟩, ⟨35273039401, prime35273039401⟩, ⟨111349165273, prime111349165273⟩, ⟨165768537521, prime165768537521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 : Nat.Prime 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 :=
  primeOfLucas 15541351137805832567355695254588151253139260287603415802670284661840802443732044480513 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨283, prime283⟩, ⟨1681003, prime1681003⟩, ⟨35273039401, prime35273039401⟩, ⟨111349165273, prime111349165273⟩, ⟨165768537521, prime165768537521⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime13431124120336562918666975517036239789950504948468214261420946773108132277940224495937597 : Nat.Prime 13431124120336562918666975517036239789950504948468214261420946773108132277940224495937597 :=
  primeOfLucas 13431124120336562918666975517036239789950504948468214261420946773108132277940224495937597 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨337, prime337⟩, ⟨174802489983036114824652187998285176088688960233070621341831261037900623118593165911, prime174802489983036114824652187998285176088688960233070621341831261037900623118593165911⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789 : Nat.Prime 76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789 :=
  primeOfLucas 76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨227, prime227⟩, ⟨421, prime421⟩, ⟨151429, prime151429⟩, ⟨1848934953907, prime1848934953907⟩, ⟨714696272793328144398266086141957836924682538824991661733398808429300038647, prime714696272793328144398266086141957836924682538824991661733398808429300038647⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997 : Nat.Prime 231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997 :=
  primeOfLucas 231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨31, prime31⟩, ⟨113168383863912383665686056179079328962617, prime113168383863912383665686056179079328962617⟩, ⟨1267414748406860844837814708626360987524116889239516863392899, prime1267414748406860844837814708626360987524116889239516863392899⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def factors566 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨3108270227561166513471139050917630250627849827446163307471742778796333223910258298061, prime3108270227561166513471139050917630250627849827446163307471742778796333223910258298061⟩, ⟨15541351137805832567355695254588151253139260287603415802670284661840802443732044480513, prime15541351137805832567355695254588151253139260287603415802670284661840802443732044480513⟩]

theorem exclude566 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 566 + 1) (hqd : q ∣ 2 ^ 566 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 566 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors566 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors582 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨389, prime389⟩, ⟨3881, prime3881⟩, ⟨4657, prime4657⟩, ⟨5821, prime5821⟩, ⟨580837, prime580837⟩, ⟨856752889, prime856752889⟩, ⟨3555339061, prime3555339061⟩, ⟨4959325597, prime4959325597⟩, ⟨394563864677, prime394563864677⟩, ⟨17637260034881, prime17637260034881⟩, ⟨7570390327211773, prime7570390327211773⟩, ⟨69186562412120809, prime69186562412120809⟩, ⟨3687531861438052950582913, prime3687531861438052950582913⟩, ⟨50455592168903227107903715726570129520096917, prime50455592168903227107903715726570129520096917⟩]

theorem exclude582 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 582 + 1) (hqd : q ∣ 2 ^ 582 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 582 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors582 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors602 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨173, prime173⟩, ⟨4817, prime4817⟩, ⟨18061, prime18061⟩, ⟨101653, prime101653⟩, ⟨500177, prime500177⟩, ⟨2789669, prime2789669⟩, ⟨5956189, prime5956189⟩, ⟨236344687097, prime236344687097⟩, ⟨1759217765581, prime1759217765581⟩, ⟨26007561155890556369, prime26007561155890556369⟩, ⟨461291203265457936024109, prime461291203265457936024109⟩, ⟨15971330269144846039246876225999124906492824909441141855981389550399714935349, prime15971330269144846039246876225999124906492824909441141855981389550399714935349⟩]

theorem exclude602 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 602 + 1) (hqd : q ∣ 2 ^ 602 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 602 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors602 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors614 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨1229, prime1229⟩, ⟨7369, prime7369⟩, ⟨93329, prime93329⟩, ⟨254197, prime254197⟩, ⟨1021697, prime1021697⟩, ⟨201846361, prime201846361⟩, ⟨302756422009117, prime302756422009117⟩, ⟨17803984478124349, prime17803984478124349⟩, ⟨104098941490565575247641178172348560863433, prime104098941490565575247641178172348560863433⟩, ⟨546889939021685433057736691102762671948973556024580503929914710243151433970315133, prime546889939021685433057736691102762671948973556024580503929914710243151433970315133⟩]

theorem exclude614 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 614 + 1) (hqd : q ∣ 2 ^ 614 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 614 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors614 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors618 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨1237, prime1237⟩, ⟨41201, prime41201⟩, ⟨17325013, prime17325013⟩, ⟨520379897, prime520379897⟩, ⟨539455909, prime539455909⟩, ⟨473000157711296729, prime473000157711296729⟩, ⟨117070097457656623005977, prime117070097457656623005977⟩, ⟨4091102936121805539709429, prime4091102936121805539709429⟩, ⟨46599659711047809652593889369, prime46599659711047809652593889369⟩, ⟨6395375588121100883440814657083560825282870457413014051377, prime6395375588121100883440814657083560825282870457413014051377⟩]

theorem exclude618 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 618 + 1) (hqd : q ∣ 2 ^ 618 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 618 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors618 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors626 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨42569, prime42569⟩, ⟨681089, prime681089⟩, ⟨6386453, prime6386453⟩, ⟨1933526201, prime1933526201⟩, ⟨307168226569, prime307168226569⟩, ⟨338431049916629, prime338431049916629⟩, ⟨5959358935984527488648293, prime5959358935984527488648293⟩, ⟨15122794963477958801767628736641696877820044716621489, prime15122794963477958801767628736641696877820044716621489⟩, ⟨16604357881937225238424512575661123150885173218001655977113, prime16604357881937225238424512575661123150885173218001655977113⟩]

theorem exclude626 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 626 + 1) (hqd : q ∣ 2 ^ 626 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 626 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors626 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors654 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨2617, prime2617⟩, ⟨5233, prime5233⟩, ⟨5669, prime5669⟩, ⟨9157, prime9157⟩, ⟨285433069, prime285433069⟩, ⟨666184021, prime666184021⟩, ⟨1193312900149, prime1193312900149⟩, ⟨74323515777853, prime74323515777853⟩, ⟨1746518852140345553, prime1746518852140345553⟩, ⟨7273513281851561317, prime7273513281851561317⟩, ⟨171857646012809566969, prime171857646012809566969⟩, ⟨64972933175228881583749, prime64972933175228881583749⟩, ⟨676225826717693246267753651425201502096185217869204605841, prime676225826717693246267753651425201502096185217869204605841⟩]

theorem exclude654 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 654 + 1) (hqd : q ∣ 2 ^ 654 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 654 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors654 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors674 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨5393, prime5393⟩, ⟨32353, prime32353⟩, ⟨683437, prime683437⟩, ⟨2549069, prime2549069⟩, ⟨30499849, prime30499849⟩, ⟨1567788427285810782881, prime1567788427285810782881⟩, ⟨80301657687590797172184505227259097921678080254248376642081905777, prime80301657687590797172184505227259097921678080254248376642081905777⟩, ⟨13431124120336562918666975517036239789950504948468214261420946773108132277940224495937597, prime13431124120336562918666975517036239789950504948468214261420946773108132277940224495937597⟩]

theorem exclude674 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 674 + 1) (hqd : q ∣ 2 ^ 674 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 674 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors674 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors686 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨197, prime197⟩, ⟨1373, prime1373⟩, ⟨1516061, prime1516061⟩, ⟨14183737, prime14183737⟩, ⟨106301189, prime106301189⟩, ⟨19707683773, prime19707683773⟩, ⟨4981857697937, prime4981857697937⟩, ⟨2876642249172016326160696843982089, prime2876642249172016326160696843982089⟩, ⟨514547592795563165706564951879355960859701, prime514547592795563165706564951879355960859701⟩, ⟨218077088253547751118150364218766113473203559083882843634003476434461277737777, prime218077088253547751118150364218766113473203559083882843634003476434461277737777⟩]

theorem exclude686 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 686 + 1) (hqd : q ∣ 2 ^ 686 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 686 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors686 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors698 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨8377, prime8377⟩, ⟨763613, prime763613⟩, ⟨27547678215997, prime27547678215997⟩, ⟨157661163902833, prime157661163902833⟩, ⟨196342372356257, prime196342372356257⟩, ⟨11632293942370469, prime11632293942370469⟩, ⟨114835914561123841, prime114835914561123841⟩, ⟨71886806411385266818871175012413599350287882353789, prime71886806411385266818871175012413599350287882353789⟩, ⟨502098685634155897289177493194939124676750877902497950209192655217041100557, prime502098685634155897289177493194939124676750877902497950209192655217041100557⟩]

theorem exclude698 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 698 + 1) (hqd : q ∣ 2 ^ 698 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 698 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors698 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors722 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨229, prime229⟩, ⟨457, prime457⟩, ⟨47653, prime47653⟩, ⟨525313, prime525313⟩, ⟨5996189356733355044555777, prime5996189356733355044555777⟩, ⟨45631782073509981025650312961, prime45631782073509981025650312961⟩, ⟨685768086213879870822884038313998613512717997, prime685768086213879870822884038313998613512717997⟩, ⟨269801013130578289260026585367485151878717233637, prime269801013130578289260026585367485151878717233637⟩, ⟨33270794494862287942126749490038623066541566189518417901, prime33270794494862287942126749490038623066541566189518417901⟩]

theorem exclude722 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 722 + 1) (hqd : q ∣ 2 ^ 722 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 722 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors722 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors762 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨509, prime509⟩, ⟨18797, prime18797⟩, ⟨26417, prime26417⟩, ⟨72118729, prime72118729⟩, ⟨124347733, prime124347733⟩, ⟨140385293, prime140385293⟩, ⟨2792688414613, prime2792688414613⟩, ⟨8988357880501, prime8988357880501⟩, ⟨118996959723157, prime118996959723157⟩, ⟨198168459411337, prime198168459411337⟩, ⟨64502434019215168363033, prime64502434019215168363033⟩, ⟨90133566917913517709497, prime90133566917913517709497⟩, ⟨2333058913172380761753692385973, prime2333058913172380761753692385973⟩, ⟨146077849095258012979038455861030312917057687842761187789973177, prime146077849095258012979038455861030312917057687842761187789973177⟩]

theorem exclude762 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 762 + 1) (hqd : q ∣ 2 ^ 762 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 762 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors762 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors798 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨229, prime229⟩, ⟨457, prime457⟩, ⟨1429, prime1429⟩, ⟨1597, prime1597⟩, ⟨2129, prime2129⟩, ⟨14449, prime14449⟩, ⟨25537, prime25537⟩, ⟨131101, prime131101⟩, ⟨160969, prime160969⟩, ⟨186733, prime186733⟩, ⟨525313, prime525313⟩, ⟨568177, prime568177⟩, ⟨12828649, prime12828649⟩, ⟨104038692997, prime104038692997⟩, ⟨275415303169, prime275415303169⟩, ⟨126848469231149, prime126848469231149⟩, ⟨679253585011429, prime679253585011429⟩, ⟨84350684843543413, prime84350684843543413⟩, ⟨185155691294150619421, prime185155691294150619421⟩, ⟨3713714829105113122459933, prime3713714829105113122459933⟩, ⟨449329386292232535250647435097, prime449329386292232535250647435097⟩, ⟨42965845405183475755389522097684729, prime42965845405183475755389522097684729⟩]

theorem exclude798 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 798 + 1) (hqd : q ∣ 2 ^ 798 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 798 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors798 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors806 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨53, prime53⟩, ⟨157, prime157⟩, ⟨1613, prime1613⟩, ⟨5581, prime5581⟩, ⟨8681, prime8681⟩, ⟨25793, prime25793⟩, ⟨49477, prime49477⟩, ⟨384773, prime384773⟩, ⟨3604799537, prime3604799537⟩, ⟨24829930066167773, prime24829930066167773⟩, ⟨207728898616807400249, prime207728898616807400249⟩, ⟨7083216645267849385001, prime7083216645267849385001⟩, ⟨8778333171415791489415008872975671482469, prime8778333171415791489415008872975671482469⟩, ⟨231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997, prime231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997⟩]

theorem exclude806 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 806 + 1) (hqd : q ∣ 2 ^ 806 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 806 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors806 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors818 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨1637, prime1637⟩, ⟨4909, prime4909⟩, ⟨9817, prime9817⟩, ⟨1531297, prime1531297⟩, ⟨1856861, prime1856861⟩, ⟨2920693541, prime2920693541⟩, ⟨8878514532229, prime8878514532229⟩, ⟨348355901370793093, prime348355901370793093⟩, ⟨694786550303622241850993, prime694786550303622241850993⟩, ⟨13336720310605842975259952816448849283990680938489330771771124722348868478590337, prime13336720310605842975259952816448849283990680938489330771771124722348868478590337⟩, ⟨18619036413957272264883441567192329032271546458004763406349665089689393272516381, prime18619036413957272264883441567192329032271546458004763406349665089689393272516381⟩]

theorem exclude818 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 818 + 1) (hqd : q ∣ 2 ^ 818 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 818 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors818 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors834 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨13, prime13⟩, ⟨557, prime557⟩, ⟨1669, prime1669⟩, ⟨10009, prime10009⟩, ⟨1408349, prime1408349⟩, ⟨8468437, prime8468437⟩, ⟨15736774913, prime15736774913⟩, ⟨61941520273, prime61941520273⟩, ⟨492717674609, prime492717674609⟩, ⟨2635018202833, prime2635018202833⟩, ⟨12763660054721, prime12763660054721⟩, ⟨575563253225402647909054046710513, prime575563253225402647909054046710513⟩, ⟨458830307187721731781832219556946069, prime458830307187721731781832219556946069⟩, ⟨1251163891299967635860272509229764287909, prime1251163891299967635860272509229764287909⟩, ⟨2975591535078494718909305165623136593204335955651117007329441, prime2975591535078494718909305165623136593204335955651117007329441⟩]

theorem exclude834 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 834 + 1) (hqd : q ∣ 2 ^ 834 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 834 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors834 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors842 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨31142213, prime31142213⟩, ⟨3457679737, prime3457679737⟩, ⟨5442059869, prime5442059869⟩, ⟨13009023869226815161, prime13009023869226815161⟩, ⟨164309144186724605822604107161663474799516846681, prime164309144186724605822604107161663474799516846681⟩, ⟨61215612744362229891517172886374051822671685076055638391932761, prime61215612744362229891517172886374051822671685076055638391932761⟩, ⟨76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789, prime76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789⟩]

theorem exclude842 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 842 + 1) (hqd : q ∣ 2 ^ 842 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 842 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors842 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

private def factors854 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨29, prime29⟩, ⟨113, prime113⟩, ⟨733, prime733⟩, ⟨1709, prime1709⟩, ⟨3456749, prime3456749⟩, ⟨5124001, prime5124001⟩, ⟨117955793453, prime117955793453⟩, ⟨368140581013, prime368140581013⟩, ⟨667055378149, prime667055378149⟩, ⟨58173423339751902869230813472914416283229, prime58173423339751902869230813472914416283229⟩, ⟨7008531058606134366351354208075730417605687061, prime7008531058606134366351354208075730417605687061⟩, ⟨37039384484592776011496295016981622297628544025851992941, prime37039384484592776011496295016981622297628544025851992941⟩, ⟨755329623338365767690003976874558819319370593128035091773, prime755329623338365767690003976874558819319370593128035091773⟩]

theorem exclude854 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 854 + 1) (hqd : q ∣ 2 ^ 854 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 854 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors854 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

end Range2.Ordinary

namespace Range2.At662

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
theorem divisor_search_constraints {k p q n : ℕ}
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

/-!
The factor lists come from table 2LM of the Cunningham Project's main tables.
Every listed prime factor is certified below, as is each full factorization.
The natural square root is used only as an exact numerical check.
-/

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
private theorem binaryPower_eq {m : ℕ} (z : ZMod m) (e : ℕ) : npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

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
private def candidatesPassSquareTest (k p q : ℕ) : Prop :=
  73 < p → p ≤ q → k ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2) →
    (p * q - 4).sqrt ^ 2 ≠ p * q - 4

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (k p q : ℕ) : Decidable (candidatesPassSquareTest k p q) := by
  unfold candidatesPassSquareTest
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem excludeFromFactorList {k p q n : ℕ} (factors : List PrimeFactor)
    (complete : (factorValues factors).prod = 2 ^ k + 1)
    (checked : ∀ p ∈ factorValues factors, ∀ q ∈ factorValues factors,
      candidatesPassSquareTest k p q)
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : k ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) :
    p * q ≠ 4 + n ^ 2 := by
  intro h
  rw [← complete] at hpk hqk
  have noSq := checked p (prime_mem_factors hp factors hpk)
    q (prime_mem_factors hq factors hqk) hpbig hpq hg
  have square : p * q - 4 = n ^ 2 := by omega
  rw [square, Nat.sqrt_eq'] at noSq
  exact noSq rfl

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
private theorem prime19 : Nat.Prime 19 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23 : Nat.Prime 23 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime31 : Nat.Prime 31 := by decide +kernel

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
private theorem prime89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime101 : Nat.Prime 101 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime107 : Nat.Prime 107 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime109 : Nat.Prime 109 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime181 : Nat.Prime 181 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime193 : Nat.Prime 193 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime227 : Nat.Prime 227 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime251 : Nat.Prime 251 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime331 : Nat.Prime 331 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime383 : Nat.Prime 383 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime449 : Nat.Prime 449 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime509 : Nat.Prime 509 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime599 : Nat.Prime 599 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime719 : Nat.Prime 719 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1087 : Nat.Prime 1087 :=
  primeOfLucas 1087 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1931 : Nat.Prime 1931 :=
  primeOfLucas 1931 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨193, prime193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3137 : Nat.Prime 3137 :=
  primeOfLucas 3137 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6263 : Nat.Prime 6263 :=
  primeOfLucas 6263 5
    [⟨2, prime2⟩, ⟨31, prime31⟩, ⟨101, prime101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6299 : Nat.Prime 6299 :=
  primeOfLucas 6299 2
    [⟨2, prime2⟩, ⟨47, prime47⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9811 : Nat.Prime 9811 :=
  primeOfLucas 9811 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨109, prime109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11351 : Nat.Prime 11351 :=
  primeOfLucas 11351 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨227, prime227⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11587 : Nat.Prime 11587 :=
  primeOfLucas 11587 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1931, prime1931⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime22003 : Nat.Prime 22003 :=
  primeOfLucas 22003 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨193, prime193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime36709 : Nat.Prime 36709 :=
  primeOfLucas 36709 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨19, prime19⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime47189 : Nat.Prime 47189 :=
  primeOfLucas 47189 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨47, prime47⟩, ⟨251, prime251⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime65393 : Nat.Prime 65393 :=
  primeOfLucas 65393 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨61, prime61⟩, ⟨67, prime67⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime146837 : Nat.Prime 146837 :=
  primeOfLucas 146837 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨36709, prime36709⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime250543 : Nat.Prime 250543 :=
  primeOfLucas 250543 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨31, prime31⟩, ⟨449, prime449⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime312047 : Nat.Prime 312047 :=
  primeOfLucas 312047 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨719, prime719⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime326779 : Nat.Prime 326779 :=
  primeOfLucas 326779 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨107, prime107⟩, ⟨509, prime509⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime589181 : Nat.Prime 589181 :=
  primeOfLucas 589181 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨89, prime89⟩, ⟨331, prime331⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1002173 : Nat.Prime 1002173 :=
  primeOfLucas 1002173 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨250543, prime250543⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1905121 : Nat.Prime 1905121 :=
  primeOfLucas 1905121 38
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨7, prime7⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2004347 : Nat.Prime 2004347 :=
  primeOfLucas 2004347 2
    [⟨2, prime2⟩, ⟨1002173, prime1002173⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5445833 : Nat.Prime 5445833 :=
  primeOfLucas 5445833 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨3137, prime3137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10891667 : Nat.Prime 10891667 :=
  primeOfLucas 10891667 2
    [⟨2, prime2⟩, ⟨5445833, prime5445833⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime365094991 : Nat.Prime 365094991 :=
  primeOfLucas 365094991 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨312047, prime312047⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime432655397 : Nat.Prime 432655397 :=
  primeOfLucas 432655397 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨331, prime331⟩, ⟨326779, prime326779⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1192843543 : Nat.Prime 1192843543 :=
  primeOfLucas 1192843543 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨383, prime383⟩, ⟨47189, prime47189⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime51861618869 : Nat.Prime 51861618869 :=
  primeOfLucas 51861618869 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨331, prime331⟩, ⟨599, prime599⟩, ⟨65393, prime65393⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime12966209312411 : Nat.Prime 12966209312411 :=
  primeOfLucas 12966209312411 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1087, prime1087⟩, ⟨1192843543, prime1192843543⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime54878158287193 : Nat.Prime 54878158287193 :=
  primeOfLucas 54878158287193 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨6263, prime6263⟩, ⟨365094991, prime365094991⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1780051652040095043377 : Nat.Prime 1780051652040095043377 :=
  primeOfLucas 1780051652040095043377 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨53, prime53⟩, ⟨53, prime53⟩, ⟨59, prime59⟩, ⟨331, prime331⟩, ⟨6299, prime6299⟩, ⟨1905121, prime1905121⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime69198375955803998736265946505615589 : Nat.Prime 69198375955803998736265946505615589 :=
  primeOfLucas 69198375955803998736265946505615589 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨9811, prime9811⟩, ⟨22003, prime22003⟩, ⟨146837, prime146837⟩, ⟨2004347, prime2004347⟩, ⟨12966209312411, prime12966209312411⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime109523613891960622128918772611717566734022062134617569680233 : Nat.Prime 109523613891960622128918772611717566734022062134617569680233 :=
  primeOfLucas 109523613891960622128918772611717566734022062134617569680233 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨331, prime331⟩, ⟨10891667, prime10891667⟩, ⟨54878158287193, prime54878158287193⟩, ⟨69198375955803998736265946505615589, prime69198375955803998736265946505615589⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def factors662Known : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨589181, prime589181⟩, ⟨432655397, prime432655397⟩, ⟨51861618869, prime51861618869⟩, ⟨1780051652040095043377, prime1780051652040095043377⟩, ⟨109523613891960622128918772611717566734022062134617569680233, prime109523613891960622128918772611717566734022062134617569680233⟩]

/-!
The large factor of 2^662+1 can be left uncertified as a prime.
Two order witnesses force each of its prime divisors to be 1 modulo 11351 and 11587.
These congruences suffice to eliminate all possible pairs involving that factor.
-/
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def unresolved662 : ℕ :=
  1484943149750594078473339925841207618951167421144378836638232405672667978963835563038783794577

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem congruenceOfBinaryPower {m a e b : ℕ}
    (h : npowBinRec e (a : ZMod m) = (b : ZMod m)) :
    a ^ e ≡ b [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  simpa only [Nat.cast_pow, binaryPower_eq] using h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem divisorResidueFromOrder {N p r a e w : ℕ} (hN : 1 < N)
    (hp : p.Prime) (hr : r.Prime) (hpN : p ∣ N)
    (he : N - 1 = e * r) (hw : 1 ≤ w)
    (hfermat : npowBinRec (N - 1) (a : ZMod N) = 1)
    (hresult : npowBinRec e (a : ZMod N) = (w : ZMod N))
    (hcoprime : Nat.Coprime (w - 1) N) : p ≡ 1 [MOD r] := by
  let : Fact p.Prime := ⟨hp⟩
  have hmodN : a ^ (N - 1) ≡ 1 [MOD N] :=
    congruenceOfBinaryPower (by simpa using hfermat)
  have hmodp := hmodN.of_dvd hpN
  have hOne : (a : ZMod p) ^ (N - 1) = 1 := by
    simpa only [Nat.cast_one, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).2 hmodp
  have hNonzero : (a : ZMod p) ≠ 0 := by
    intro z
    rw [z, zero_pow (by omega : N - 1 ≠ 0)] at hOne
    exact zero_ne_one hOne
  have hNotOne : (a : ZMod p) ^ e ≠ 1 := by
    intro h
    have heq : (a : ZMod p) ^ e = (w : ZMod p) := by
      simpa only [Nat.cast_pow] using
        (ZMod.natCast_eq_natCast_iff _ _ _).2 ((congruenceOfBinaryPower hresult).of_dvd hpN)
    have hwOne : (1 : ZMod p) = (w : ZMod p) := h.symm.trans heq
    have hwMod : 1 ≡ w [MOD p] :=
      (ZMod.natCast_eq_natCast_iff 1 w p).1 (by simpa using hwOne)
    have hdw : p ∣ w - 1 := (Nat.modEq_iff_dvd' hw).1 hwMod
    have hbad : p ∣ Nat.gcd (w - 1) N := Nat.dvd_gcd hdw hpN
    rw [hcoprime.gcd_eq_one] at hbad
    exact hp.ne_one (Nat.dvd_one.mp hbad)
  have ho : orderOf (a : ZMod p) ∣ e * r := he ▸ orderOf_dvd_of_pow_eq_one hOne
  have hrOrder : r ∣ orderOf (a : ZMod p) := by
    by_contra notDvd
    have hc := hr.coprime_iff_not_dvd.2 notDvd
    apply hNotOne
    obtain ⟨t, ht⟩ := hc.symm.dvd_of_dvd_mul_right ho
    rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
  have hpOrder := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hNonzero)
  exact ((Nat.modEq_iff_dvd' hp.pos).2 (hrOrder.trans hpOrder)).symm

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem unresolvedDivisorResidues {p : ℕ} (hp : p.Prime) (hd : p ∣ unresolved662) :
    (p ≡ 1 [MOD 11351]) ∧ (p ≡ 1 [MOD 11587]) := by
  let : NeZero unresolved662 := ⟨by decide +kernel⟩
  have hf : npowBinRec (unresolved662 - 1) (3 : ZMod unresolved662) = 1 := by decide +kernel
  constructor
  · exact divisorResidueFromOrder (a := 3) (e := (unresolved662 - 1) / 11351)
      (w := 1435381283985663865953215828690832922087500521245841341442419622968045225027271804375603020338)
      (by decide +kernel) hp prime11351 hd (by decide +kernel) (by decide +kernel)
      hf (by decide +kernel) (by decide +kernel)
  · exact divisorResidueFromOrder (a := 3) (e := (unresolved662 - 1) / 11587)
      (w := (npowBinRec ((unresolved662 - 1) / 11587) (3 : ZMod unresolved662)).val)
      (by decide +kernel) hp prime11587 hd (by decide +kernel) (by decide +kernel)
      hf (ZMod.natCast_zmod_val _).symm (by decide +kernel)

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
private theorem squareResidue {r p q n z : ℕ} (he : p * q = 4 + n ^ 2)
    (h : p * q ≡ z + 4 [MOD r]) : n ^ 2 ≡ z [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 4
  simpa only [Nat.add_comm (n ^ 2) 4, ← he] using h

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem known662EulerTests : ∀ q ∈ factorValues factors662Known, 73 < q →
    eulerRejects 11351 (q - 4) ∨ eulerRejects 11587 (q - 4) := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem excludesMixed662 {p q n : ℕ} (hp : p.Prime) (hpu : p ∣ unresolved662)
    (hq : q ∈ factorValues factors662Known) (hbig : 73 < q)
    (he : p * q = 4 + n ^ 2) : False := by
  obtain ⟨hpA, hpB⟩ := unresolvedDivisorResidues hp hpu
  have hsub : q - 4 + 4 = q := by omega
  rcases known662EulerTests q hq hbig with reject | reject
  · apply nonSquareFromEuler prime11351 (by decide) reject (n := n)
    exact squareResidue he (by simpa only [hsub, one_mul] using hpA.mul_right q)
  · apply nonSquareFromEuler prime11587 (by decide) reject (n := n)
    exact squareResidue he (by simpa only [hsub, one_mul] using hpB.mul_right q)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem membershipOrUnresolved662 {p : ℕ} (hp : p.Prime) (hd : p ∣ 2 ^ 662 + 1) :
    p ∈ factorValues factors662Known ∨ p ∣ unresolved662 := by
  have eq : (factorValues factors662Known).prod * unresolved662 = 2 ^ 662 + 1 := by
    decide +kernel
  rw [← eq] at hd
  exact (hp.dvd_mul.mp hd).imp (prime_mem_factors hp factors662Known) id

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem exclude662 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpk : p ∣ 2 ^ 662 + 1) (hqk : q ∣ 2 ^ 662 + 1) (hpbig : 73 < p)
    (hpq : p ≤ q) (hg : 662 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  rcases membershipOrUnresolved662 hp hpk with hpK | hpU
  · rcases membershipOrUnresolved662 hq hqk with hqK | hqU
    · have allKnown : ∀ x ∈ factorValues factors662Known, ∀ y ∈ factorValues factors662Known,
          candidatesPassSquareTest 662 x y := by decide +kernel
      have h := allKnown p hpK q hqK hpbig hpq hg
      have hs : p * q - 4 = n ^ 2 := by omega
      rw [hs, Nat.sqrt_eq'] at h
      exact h rfl
    · exact excludesMixed662 hq hqU hpK hpbig (by simpa only [mul_comm q p] using he)
  · rcases membershipOrUnresolved662 hq hqk with hqK | hqU
    · exact excludesMixed662 hp hpU hqK (lt_of_lt_of_le hpbig hpq) he
    · have hc := (unresolvedDivisorResidues hp hpU).1.mul (unresolvedDivisorResidues hq hqU).1
      have hh : p * q ≡ 11348 + 4 [MOD 11351] := hc.trans (by decide)
      exact nonSquareFromEuler prime11351 (by decide) (by decide +kernel) (squareResidue he hh)

end Range2.At662

namespace Range2.At734

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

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
private theorem squareSplit {p : ℕ} (hp : 0 < p) :
    p ^ 2 = (p - 1) * (p + 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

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
private def quadraticReduce {N p d : ℕ} (h : p ∣ N) :
    QuadraticAlgebra (ZMod N) (d : ZMod N) 0 →+*
      QuadraticAlgebra (ZMod p) (d : ZMod p) 0 where
  toFun x := ⟨ZMod.castHom h (ZMod p) x.re, ZMod.castHom h (ZMod p) x.im⟩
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
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
        map_natCast, zero_mul, add_zero]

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
private theorem predecessorOrderDivides {N p r a e : ℕ}
    (hN : 1 < N) (hp : p.Prime) (hpN : p ∣ N)
    (hr : r.Prime) (he : N - 1 = e * r)
    (hall : npowBinRec (N - 1) (a : ZMod N) = 1)
    (hc : Nat.Coprime (npowBinRec e (a : ZMod N) - 1).val N) : r ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := ZMod.castHom hpN (ZMod p)
  have hy : (a : ZMod p) ^ (N - 1) = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one, map_natCast] using congrArg f hall
  have hyn : (a : ZMod p) ^ e ≠ 1 := by
    intro h
    apply castNeZeroOfCoprime hp hpN hc
    have hcast (z : ZMod N) : f z = (z.val : ZMod p) := by
      rw [← map_natCast f z.val, ZMod.natCast_zmod_val]
    rw [← hcast, map_sub, binaryPower_eq, map_pow, map_natCast, map_one, h, sub_self]
  have hnonzero : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at hy
    exact zero_ne_one hy
  exact (primeDvdOrder hr (he ▸ hy) hyn).trans
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnonzero))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticOrderDivides {N p r d e : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hodd : N % 2 = 1) (hp : p.Prime) (hpN : p ∣ N)
    (hr : r.Prime) (hd : Nat.Coprime d N) (he : N + 1 = e * r)
    (hall : npowBinRec (N + 1) x = 1)
    (hc : Nat.Coprime (npowBinRec e x).im.val N) : r ∣ p - 1 ∨ r ∣ p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := quadraticReduce (d := d) hpN
  let y := f x
  have hy : y ^ (N + 1) = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one] using congrArg f hall
  have hyn : y ^ e ≠ 1 := by
    intro h
    apply castNeZeroOfCoprime hp hpN hc
    have hcoord : (f (npowBinRec e x)).im = ((npowBinRec e x).im.val : ZMod p) := by
      change ZMod.castHom hpN (ZMod p) _ = _
      rw [← map_natCast (ZMod.castHom hpN (ZMod p)) (npowBinRec e x).im.val,
        ZMod.natCast_zmod_val]
    rw [← hcoord, binaryPower_eq, map_pow, show f x = y from rfl, h, QuadraticAlgebra.im_one]
  have hrord := primeDvdOrder hr (he ▸ hy) hyn
  have hpo : p % 2 = 1 := by
    by_contra hnot
    have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have hnEven := Nat.mod_eq_zero_of_dvd (hdvd.trans hpN)
    omega
  have hf := quadraticFrobenius hpo (castNeZeroOfCoprime hp hpN hd) y
  have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have horder : y ^ (p ^ 2 - 1) = 1 := calc
    y ^ (p ^ 2 - 1) = y ^ (p ^ 2 - 1) * (y * y ^ N) := by
      rw [← pow_succ', hy, mul_one]
    _ = y ^ (p ^ 2) * y ^ N := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]
    _ = 1 := by rw [hf, ← pow_succ', hy]
  have hdiv := hrord.trans (orderOf_dvd_of_pow_eq_one horder)
  rw [squareSplit hp.pos, Nat.add_sub_cancel] at hdiv
  exact hr.dvd_mul.mp hdiv

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeOfQuadraticOrder {N r d e : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hodd : N % 2 = 1) (hr : r.Prime)
    (hsize : N < (r - 1) ^ 2) (hd : Nat.Coprime d N) (he : N + 1 = e * r)
    (hall : npowBinRec (N + 1) x = 1)
    (hc : Nat.Coprime (npowBinRec e x).im.val N) : N.Prime := by
  apply primeOfLargeDivisors hN hsize
  intro p hp hpN
  have hpTwo := hp.two_le
  rcases quadraticOrderDivides x hN hodd hp hpN hr hd he hall hc with h | h
  · have hle := Nat.le_of_dvd (by omega : 0 < p - 1) h
    omega
  · have hle := Nat.le_of_dvd (by omega : 0 < p + 1) h
    omega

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
theorem divisor_search_constraints {k p q n : ℕ}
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
private def candidatesPassSquareTest (k p q : ℕ) : Prop :=
  73 < p → p ≤ q → k ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2) →
    (p * q - 4).sqrt ^ 2 ≠ p * q - 4

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (k p q : ℕ) : Decidable (candidatesPassSquareTest k p q) := by
  unfold candidatesPassSquareTest
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem excludeFromFactorList {k p q n : ℕ} (factors : List PrimeFactor)
    (complete : (factorValues factors).prod = 2 ^ k + 1)
    (checked : ∀ p ∈ factorValues factors, ∀ q ∈ factorValues factors,
      candidatesPassSquareTest k p q)
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : k ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) :
    p * q ≠ 4 + n ^ 2 := by
  intro h
  rw [← complete] at hpk hqk
  have noSq := checked p (prime_mem_factors hp factors hpk)
    q (prime_mem_factors hq factors hqk) hpbig hpq hg
  have square : p * q - 4 = n ^ 2 := by omega
  rw [square, Nat.sqrt_eq'] at noSq
  exact noSq rfl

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
private theorem prime37 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime103 : Nat.Prime 103 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime127 : Nat.Prime 127 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime149 : Nat.Prime 149 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime211 : Nat.Prime 211 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime257 : Nat.Prime 257 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime293 : Nat.Prime 293 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime367 : Nat.Prime 367 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime421 : Nat.Prime 421 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime479 : Nat.Prime 479 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime499 : Nat.Prime 499 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime521 : Nat.Prime 521 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime907 : Nat.Prime 907 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1543 : Nat.Prime 1543 :=
  primeOfLucas 1543 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨257, prime257⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1777 : Nat.Prime 1777 :=
  primeOfLucas 1777 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨37, prime37⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1789 : Nat.Prime 1789 :=
  primeOfLucas 1789 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨149, prime149⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1933 : Nat.Prime 1933 :=
  primeOfLucas 1933 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨23, prime23⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2287 : Nat.Prime 2287 :=
  primeOfLucas 2287 19
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨127, prime127⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2857 : Nat.Prime 2857 :=
  primeOfLucas 2857 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4211 : Nat.Prime 4211 :=
  primeOfLucas 4211 6
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨421, prime421⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5333 : Nat.Prime 5333 :=
  primeOfLucas 5333 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7211 : Nat.Prime 7211 :=
  primeOfLucas 7211 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨103, prime103⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11467 : Nat.Prime 11467 :=
  primeOfLucas 11467 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime14423 : Nat.Prime 14423 :=
  primeOfLucas 14423 5
    [⟨2, prime2⟩, ⟨7211, prime7211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime27211 : Nat.Prime 27211 :=
  primeOfLucas 27211 10
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨907, prime907⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime160019 : Nat.Prime 160019 :=
  primeOfLucas 160019 2
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨4211, prime4211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime163819 : Nat.Prime 163819 :=
  primeOfLucas 163819 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨19, prime19⟩, ⟨479, prime479⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime206407 : Nat.Prime 206407 :=
  primeOfLucas 206407 5
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11467, prime11467⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime695881 : Nat.Prime 695881 :=
  primeOfLucas 695881 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨1933, prime1933⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4353761 : Nat.Prime 4353761 :=
  primeOfLucas 4353761 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨27211, prime27211⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5022607 : Nat.Prime 5022607 :=
  primeOfLucas 5022607 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨293, prime293⟩, ⟨2857, prime2857⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime130612831 : Nat.Prime 130612831 :=
  primeOfLucas 130612831 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨4353761, prime4353761⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime198150721 : Nat.Prime 198150721 :=
  primeOfLucas 198150721 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨206407, prime206407⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime114395518854901 : Nat.Prime 114395518854901 :=
  primeOfLucas 114395518854901 13
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨149, prime149⟩, ⟨1777, prime1777⟩, ⟨160019, prime160019⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime338158416863441 : Nat.Prime 338158416863441 :=
  primeOfLucas 338158416863441 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1789, prime1789⟩, ⟨163819, prime163819⟩, ⟨14423, prime14423⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1654671862562413 : Nat.Prime 1654671862562413 :=
  primeOfLucas 1654671862562413 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨695881, prime695881⟩, ⟨198150721, prime198150721⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime92525303484856757 : Nat.Prime 92525303484856757 :=
  primeOfLucas 92525303484856757 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨211, prime211⟩, ⟨367, prime367⟩, ⟨2287, prime2287⟩, ⟨130612831, prime130612831⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3660427812319122199 : Nat.Prime 3660427812319122199 :=
  primeOfLucas 3660427812319122199 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5333, prime5333⟩, ⟨114395518854901, prime114395518854901⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime48276706262120961689 : Nat.Prime 48276706262120961689 :=
  primeOfLucas 48276706262120961689 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨521, prime521⟩, ⟨1654671862562413, prime1654671862562413⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime924368932957251527331605362602651390451876836457785690756126747797 : Nat.Prime 924368932957251527331605362602651390451876836457785690756126747797 :=
  primeOfLucas 924368932957251527331605362602651390451876836457785690756126747797 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨499, prime499⟩, ⟨1543, prime1543⟩, ⟨5022607, prime5022607⟩, ⟨338158416863441, prime338158416863441⟩, ⟨3660427812319122199, prime3660427812319122199⟩, ⟨48276706262120961689, prime48276706262120961689⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def lowerFactor734 : ℕ := 300613450595050653169853516389035139504087366260264943426013315702268533480936328328948524855350568033150042113
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def upperFactor734 : ℕ := 649797275497185142198020714431930609106230118173961398445319861407130604696640495961300489657
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def successorFactor734 : ℕ := 5272097331851726496361719150691987134603577181562587600971826880648157541916208549

/- The lower factor has a 184-bit two-power in its predecessor. -/
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem lowerFactor734_prime : lowerFactor734.Prime :=
  primeOfLargeTwoPower (j := 183) (e := 12259964326927110866866776217202473468949912977468817407) (a := 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- The successors of the two numbers have prime factors larger than their square roots plus one. -/
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem successorFactor734_prime : successorFactor734.Prime :=
  primeOfQuadraticOrder (r := 924368932957251527331605362602651390451876836457785690756126747797) (d := 8) (e := 5703455778187150)
    ⟨3, 1⟩ (by decide +kernel) (by decide +kernel) prime924368932957251527331605362602651390451876836457785690756126747797
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem upperFactor734_prime : upperFactor734.Prime :=
  primeOfQuadraticOrder (r := successorFactor734) (d := 15) (e := 123252139442)
    ⟨4, 1⟩ (by decide +kernel) (by decide +kernel) successorFactor734_prime
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def factors734 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨92525303484856757, prime92525303484856757⟩,
    ⟨upperFactor734, upperFactor734_prime⟩, ⟨lowerFactor734, lowerFactor734_prime⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem exclude734 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ 734 + 1) (hqk : q ∣ 2 ^ 734 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 734 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors734 (by decide +kernel) (by decide +kernel)
    hp hq hpk hqk hpbig hpq hg

end Range2.At734

namespace Range2.At746

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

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
private theorem squareSplit {p : ℕ} (hp : 0 < p) :
    p ^ 2 = (p - 1) * (p + 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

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
private def quadraticReduce {N p d : ℕ} (h : p ∣ N) :
    QuadraticAlgebra (ZMod N) (d : ZMod N) 0 →+*
      QuadraticAlgebra (ZMod p) (d : ZMod p) 0 where
  toFun x := ⟨ZMod.castHom h (ZMod p) x.re, ZMod.castHom h (ZMod p) x.im⟩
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
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
        map_natCast, zero_mul, add_zero]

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
private theorem predecessorOrderDivides {N p r a e : ℕ}
    (hN : 1 < N) (hp : p.Prime) (hpN : p ∣ N)
    (hr : r.Prime) (he : N - 1 = e * r)
    (hall : npowBinRec (N - 1) (a : ZMod N) = 1)
    (hc : Nat.Coprime (npowBinRec e (a : ZMod N) - 1).val N) : r ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := ZMod.castHom hpN (ZMod p)
  have hy : (a : ZMod p) ^ (N - 1) = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one, map_natCast] using congrArg f hall
  have hyn : (a : ZMod p) ^ e ≠ 1 := by
    intro h
    apply castNeZeroOfCoprime hp hpN hc
    have hcast (z : ZMod N) : f z = (z.val : ZMod p) := by
      rw [← map_natCast f z.val, ZMod.natCast_zmod_val]
    rw [← hcast, map_sub, binaryPower_eq, map_pow, map_natCast, map_one, h, sub_self]
  have hnonzero : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at hy
    exact zero_ne_one hy
  exact (primeDvdOrder hr (he ▸ hy) hyn).trans
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnonzero))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticOrderDivides {N p r d e : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hodd : N % 2 = 1) (hp : p.Prime) (hpN : p ∣ N)
    (hr : r.Prime) (hd : Nat.Coprime d N) (he : N + 1 = e * r)
    (hall : npowBinRec (N + 1) x = 1)
    (hc : Nat.Coprime (npowBinRec e x).im.val N) : r ∣ p - 1 ∨ r ∣ p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := quadraticReduce (d := d) hpN
  let y := f x
  have hy : y ^ (N + 1) = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one] using congrArg f hall
  have hyn : y ^ e ≠ 1 := by
    intro h
    apply castNeZeroOfCoprime hp hpN hc
    have hcoord : (f (npowBinRec e x)).im = ((npowBinRec e x).im.val : ZMod p) := by
      change ZMod.castHom hpN (ZMod p) _ = _
      rw [← map_natCast (ZMod.castHom hpN (ZMod p)) (npowBinRec e x).im.val,
        ZMod.natCast_zmod_val]
    rw [← hcoord, binaryPower_eq, map_pow, show f x = y from rfl, h, QuadraticAlgebra.im_one]
  have hrord := primeDvdOrder hr (he ▸ hy) hyn
  have hpo : p % 2 = 1 := by
    by_contra hnot
    have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have hnEven := Nat.mod_eq_zero_of_dvd (hdvd.trans hpN)
    omega
  have hf := quadraticFrobenius hpo (castNeZeroOfCoprime hp hpN hd) y
  have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have horder : y ^ (p ^ 2 - 1) = 1 := calc
    y ^ (p ^ 2 - 1) = y ^ (p ^ 2 - 1) * (y * y ^ N) := by
      rw [← pow_succ', hy, mul_one]
    _ = y ^ (p ^ 2) * y ^ N := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]
    _ = 1 := by rw [hf, ← pow_succ', hy]
  have hdiv := hrord.trans (orderOf_dvd_of_pow_eq_one horder)
  rw [squareSplit hp.pos, Nat.add_sub_cancel] at hdiv
  exact hr.dvd_mul.mp hdiv

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeOfQuadraticOrder {N r d e : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hodd : N % 2 = 1) (hr : r.Prime)
    (hsize : N < (r - 1) ^ 2) (hd : Nat.Coprime d N) (he : N + 1 = e * r)
    (hall : npowBinRec (N + 1) x = 1)
    (hc : Nat.Coprime (npowBinRec e x).im.val N) : N.Prime := by
  apply primeOfLargeDivisors hN hsize
  intro p hp hpN
  have hpTwo := hp.two_le
  rcases quadraticOrderDivides x hN hodd hp hpN hr hd he hall hc with h | h
  · have hle := Nat.le_of_dvd (by omega : 0 < p - 1) h
    omega
  · have hle := Nat.le_of_dvd (by omega : 0 < p + 1) h
    omega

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
theorem divisor_search_constraints {k p q n : ℕ}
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
private def candidatesPassSquareTest (k p q : ℕ) : Prop :=
  73 < p → p ≤ q → k ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2) → (p * q) % 8 = 5 →
    (p * q - 4).sqrt ^ 2 ≠ p * q - 4

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (k p q : ℕ) : Decidable (candidatesPassSquareTest k p q) := by
  unfold candidatesPassSquareTest
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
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
private theorem prime71 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime83 : Nat.Prime 83 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime97 : Nat.Prime 97 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime103 : Nat.Prime 103 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime137 : Nat.Prime 137 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime157 : Nat.Prime 157 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime167 : Nat.Prime 167 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime181 : Nat.Prime 181 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime199 : Nat.Prime 199 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime281 : Nat.Prime 281 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime293 : Nat.Prime 293 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime347 : Nat.Prime 347 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime373 : Nat.Prime 373 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime613 : Nat.Prime 613 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime653 : Nat.Prime 653 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime751 : Nat.Prime 751 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime877 : Nat.Prime 877 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime941 : Nat.Prime 941 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1493 : Nat.Prime 1493 :=
  primeOfLucas 1493 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨373, prime373⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1601 : Nat.Prime 1601 :=
  primeOfLucas 1601 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1747 : Nat.Prime 1747 :=
  primeOfLucas 1747 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨97, prime97⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1951 : Nat.Prime 1951 :=
  primeOfLucas 1951 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1973 : Nat.Prime 1973 :=
  primeOfLucas 1973 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨17, prime17⟩, ⟨29, prime29⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2339 : Nat.Prime 2339 :=
  primeOfLucas 2339 2
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨167, prime167⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2389 : Nat.Prime 2389 :=
  primeOfLucas 2389 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨199, prime199⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2707 : Nat.Prime 2707 :=
  primeOfLucas 2707 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3187 : Nat.Prime 3187 :=
  primeOfLucas 3187 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4507 : Nat.Prime 4507 :=
  primeOfLucas 4507 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨751, prime751⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5647 : Nat.Prime 5647 :=
  primeOfLucas 5647 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨941, prime941⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6491 : Nat.Prime 6491 :=
  primeOfLucas 6491 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨59, prime59⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime9871 : Nat.Prime 9871 :=
  primeOfLucas 9871 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨47, prime47⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13757 : Nat.Prime 13757 :=
  primeOfLucas 13757 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23761 : Nat.Prime 23761 :=
  primeOfLucas 23761 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime27043 : Nat.Prime 27043 :=
  primeOfLucas 27043 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨4507, prime4507⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime43313 : Nat.Prime 43313 :=
  primeOfLucas 43313 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2707, prime2707⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime44773 : Nat.Prime 44773 :=
  primeOfLucas 44773 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨13, prime13⟩, ⟨41, prime41⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime81001 : Nat.Prime 81001 :=
  primeOfLucas 81001 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime83857 : Nat.Prime 83857 :=
  primeOfLucas 83857 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1747, prime1747⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime157841 : Nat.Prime 157841 :=
  primeOfLucas 157841 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨1973, prime1973⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime233509 : Nat.Prime 233509 :=
  primeOfLucas 233509 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨29, prime29⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime339239 : Nat.Prime 339239 :=
  primeOfLucas 339239 23
    [⟨2, prime2⟩, ⟨71, prime71⟩, ⟨2389, prime2389⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime897461 : Nat.Prime 897461 :=
  primeOfLucas 897461 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨23, prime23⟩, ⟨1951, prime1951⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1053421 : Nat.Prime 1053421 :=
  primeOfLucas 1053421 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨97, prime97⟩, ⟨181, prime181⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1588193 : Nat.Prime 1588193 :=
  primeOfLucas 1588193 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨31, prime31⟩, ⟨1601, prime1601⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2802109 : Nat.Prime 2802109 :=
  primeOfLucas 2802109 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨233509, prime233509⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3176387 : Nat.Prime 3176387 :=
  primeOfLucas 3176387 2
    [⟨2, prime2⟩, ⟨1588193, prime1588193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3494467 : Nat.Prime 3494467 :=
  primeOfLucas 3494467 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨83, prime83⟩, ⟨2339, prime2339⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7165601 : Nat.Prime 7165601 :=
  primeOfLucas 7165601 15
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨13, prime13⟩, ⟨13, prime13⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime14331203 : Nat.Prime 14331203 :=
  primeOfLucas 14331203 2
    [⟨2, prime2⟩, ⟨7165601, prime7165601⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime84063271 : Nat.Prime 84063271 :=
  primeOfLucas 84063271 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨2802109, prime2802109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1265955751 : Nat.Prime 1265955751 :=
  primeOfLucas 1265955751 14
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨19, prime19⟩, ⟨9871, prime9871⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2976244409 : Nat.Prime 2976244409 :=
  primeOfLucas 2976244409 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨13757, prime13757⟩, ⟨27043, prime27043⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10075715921 : Nat.Prime 10075715921 :=
  primeOfLucas 10075715921 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨29, prime29⟩, ⟨97, prime97⟩, ⟨44773, prime44773⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10856405213 : Nat.Prime 10856405213 :=
  primeOfLucas 10856405213 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨59, prime59⟩, ⟨373, prime373⟩, ⟨6491, prime6491⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime51446783102333 : Nat.Prime 51446783102333 :=
  primeOfLucas 51446783102333 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨897461, prime897461⟩, ⟨14331203, prime14331203⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime349411383010507 : Nat.Prime 349411383010507 :=
  primeOfLucas 349411383010507 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨157, prime157⟩, ⟨293, prime293⟩, ⟨1265955751, prime1265955751⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6996402304983061 : Nat.Prime 6996402304983061 :=
  primeOfLucas 6996402304983061 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨137, prime137⟩, ⟨373, prime373⟩, ⟨653, prime653⟩, ⟨3494467, prime3494467⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime298092192941655663743 : Nat.Prime 298092192941655663743 :=
  primeOfLucas 298092192941655663743 5
    [⟨2, prime2⟩, ⟨137, prime137⟩, ⟨347, prime347⟩, ⟨1053421, prime1053421⟩, ⟨2976244409, prime2976244409⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10893790239527328609061718101 : Nat.Prime 10893790239527328609061718101 :=
  primeOfLucas 10893790239527328609061718101 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨17, prime17⟩, ⟨17, prime17⟩, ⟨23, prime23⟩, ⟨43313, prime43313⟩, ⟨83857, prime83857⟩, ⟨157841, prime157841⟩, ⟨3176387, prime3176387⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1103959148965448509169614606248578773 : Nat.Prime 1103959148965448509169614606248578773 :=
  primeOfLucas 1103959148965448509169614606248578773 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨41, prime41⟩, ⟨103, prime103⟩, ⟨167, prime167⟩, ⟨877, prime877⟩, ⟨23761, prime23761⟩, ⟨298092192941655663743, prime298092192941655663743⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime113660188517642338297974424567642595687549919679 : Nat.Prime 113660188517642338297974424567642595687549919679 :=
  primeOfLucas 113660188517642338297974424567642595687549919679 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨31, prime31⟩, ⟨281, prime281⟩, ⟨339239, prime339239⟩, ⟨84063271, prime84063271⟩, ⟨10893790239527328609061718101, prime10893790239527328609061718101⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime117504538593074400427737928388882587654502667373845200897650126031087933453 : Nat.Prime 117504538593074400427737928388882587654502667373845200897650126031087933453 :=
  primeOfLucas 117504538593074400427737928388882587654502667373845200897650126031087933453 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨23, prime23⟩, ⟨67, prime67⟩, ⟨3187, prime3187⟩, ⟨81001, prime81001⟩, ⟨10075715921, prime10075715921⟩, ⟨349411383010507, prime349411383010507⟩, ⟨1103959148965448509169614606248578773, prime1103959148965448509169614606248578773⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 : Nat.Prime 35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 :=
  primeOfLucas 35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨5, prime5⟩, ⟨43, prime43⟩, ⟨613, prime613⟩, ⟨5647, prime5647⟩, ⟨51446783102333, prime51446783102333⟩, ⟨117504538593074400427737928388882587654502667373845200897650126031087933453, prime117504538593074400427737928388882587654502667373845200897650126031087933453⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 : Nat.Prime 1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 :=
  primeOfLucas 1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨373, prime373⟩, ⟨35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081, prime35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301 : Nat.Prime 368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301 :=
  primeOfQuadraticOrder (r := 113660188517642338297974424567642595687549919679) (d := 2) (e := 3240973084808513256966861788266452136820998538)
    ⟨-3, -2⟩ (by decide +kernel) (by decide +kernel) prime113660188517642338297974424567642595687549919679
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def factors746 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨1493, prime1493⟩, ⟨10856405213, prime10856405213⟩, ⟨6996402304983061, prime6996402304983061⟩, ⟨368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301, prime368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301⟩, ⟨1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117, prime1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem exclude746 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 746 + 1) (hqd : q ∣ 2 ^ 746 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 746 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) (hmod : (p * q) % 8 = 5) :
    p * q ≠ 4 + n ^ 2 :=
  excludeFromFactorList factors746 (by decide +kernel) (by decide +kernel)
    hp hq hpd hqd hpbig hpq hg hmod

end Range2.At746

namespace Range2.At758

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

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
private theorem squareSplit {p : ℕ} (hp : 0 < p) :
    p ^ 2 = (p - 1) * (p + 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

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
private def quadraticReduce {N p d : ℕ} (h : p ∣ N) :
    QuadraticAlgebra (ZMod N) (d : ZMod N) 0 →+*
      QuadraticAlgebra (ZMod p) (d : ZMod p) 0 where
  toFun x := ⟨ZMod.castHom h (ZMod p) x.re, ZMod.castHom h (ZMod p) x.im⟩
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
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
        map_natCast, zero_mul, add_zero]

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
private theorem predecessorOrderDivides {N p r a e : ℕ}
    (hN : 1 < N) (hp : p.Prime) (hpN : p ∣ N)
    (hr : r.Prime) (he : N - 1 = e * r)
    (hall : npowBinRec (N - 1) (a : ZMod N) = 1)
    (hc : Nat.Coprime (npowBinRec e (a : ZMod N) - 1).val N) : r ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := ZMod.castHom hpN (ZMod p)
  have hy : (a : ZMod p) ^ (N - 1) = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one, map_natCast] using congrArg f hall
  have hyn : (a : ZMod p) ^ e ≠ 1 := by
    intro h
    apply castNeZeroOfCoprime hp hpN hc
    have hcast (z : ZMod N) : f z = (z.val : ZMod p) := by
      rw [← map_natCast f z.val, ZMod.natCast_zmod_val]
    rw [← hcast, map_sub, binaryPower_eq, map_pow, map_natCast, map_one, h, sub_self]
  have hnonzero : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at hy
    exact zero_ne_one hy
  exact (primeDvdOrder hr (he ▸ hy) hyn).trans
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnonzero))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticOrderDivides {N p r d e : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hodd : N % 2 = 1) (hp : p.Prime) (hpN : p ∣ N)
    (hr : r.Prime) (hd : Nat.Coprime d N) (he : N + 1 = e * r)
    (hall : npowBinRec (N + 1) x = 1)
    (hc : Nat.Coprime (npowBinRec e x).im.val N) : r ∣ p - 1 ∨ r ∣ p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := quadraticReduce (d := d) hpN
  let y := f x
  have hy : y ^ (N + 1) = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one] using congrArg f hall
  have hyn : y ^ e ≠ 1 := by
    intro h
    apply castNeZeroOfCoprime hp hpN hc
    have hcoord : (f (npowBinRec e x)).im = ((npowBinRec e x).im.val : ZMod p) := by
      change ZMod.castHom hpN (ZMod p) _ = _
      rw [← map_natCast (ZMod.castHom hpN (ZMod p)) (npowBinRec e x).im.val,
        ZMod.natCast_zmod_val]
    rw [← hcoord, binaryPower_eq, map_pow, show f x = y from rfl, h, QuadraticAlgebra.im_one]
  have hrord := primeDvdOrder hr (he ▸ hy) hyn
  have hpo : p % 2 = 1 := by
    by_contra hnot
    have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have hnEven := Nat.mod_eq_zero_of_dvd (hdvd.trans hpN)
    omega
  have hf := quadraticFrobenius hpo (castNeZeroOfCoprime hp hpN hd) y
  have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have horder : y ^ (p ^ 2 - 1) = 1 := calc
    y ^ (p ^ 2 - 1) = y ^ (p ^ 2 - 1) * (y * y ^ N) := by
      rw [← pow_succ', hy, mul_one]
    _ = y ^ (p ^ 2) * y ^ N := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]
    _ = 1 := by rw [hf, ← pow_succ', hy]
  have hdiv := hrord.trans (orderOf_dvd_of_pow_eq_one horder)
  rw [squareSplit hp.pos, Nat.add_sub_cancel] at hdiv
  exact hr.dvd_mul.mp hdiv

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem primeOfQuadraticOrder {N r d e : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hodd : N % 2 = 1) (hr : r.Prime)
    (hsize : N < (r - 1) ^ 2) (hd : Nat.Coprime d N) (he : N + 1 = e * r)
    (hall : npowBinRec (N + 1) x = 1)
    (hc : Nat.Coprime (npowBinRec e x).im.val N) : N.Prime := by
  apply primeOfLargeDivisors hN hsize
  intro p hp hpN
  have hpTwo := hp.two_le
  rcases quadraticOrderDivides x hN hodd hp hpN hr hd he hall hc with h | h
  · have hle := Nat.le_of_dvd (by omega : 0 < p - 1) h
    omega
  · have hle := Nat.le_of_dvd (by omega : 0 < p + 1) h
    omega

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
theorem divisor_search_constraints {k p q n : ℕ}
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
private def candidatesPassSquareTest (k p q : ℕ) : Prop :=
  73 < p → p ≤ q → Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k →
    (p * q - 4).sqrt ^ 2 ≠ p * q - 4

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (k p q : ℕ) : Decidable (candidatesPassSquareTest k p q) := by
  unfold candidatesPassSquareTest
  infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem excludeFromFactorList {k p q n : ℕ} (factors : List PrimeFactor)
    (complete : (factorValues factors).prod = 2 ^ k + 1)
    (checked : ∀ p ∈ factorValues factors, ∀ q ∈ factorValues factors,
      candidatesPassSquareTest k p q)
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ k + 1) (hqk : q ∣ 2 ^ k + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : Nat.gcd ((p - 1) / 2) ((q - 1) / 2) = k) :
    p * q ≠ 4 + n ^ 2 := by
  intro h
  rw [← complete] at hpk hqk
  have noSq := checked p (prime_mem_factors hp factors hpk)
    q (prime_mem_factors hq factors hqk) hpbig hpq hg
  have square : p * q - 4 = n ^ 2 := by omega
  rw [square, Nat.sqrt_eq'] at noSq
  exact noSq rfl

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
private theorem prime29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime43 : Nat.Prime 43 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime107 : Nat.Prime 107 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime379 : Nat.Prime 379 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime509 : Nat.Prime 509 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1019 : Nat.Prime 1019 :=
  primeOfLucas 1019 2
    [⟨2, prime2⟩, ⟨509, prime509⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime3853 : Nat.Prime 3853 :=
  primeOfLucas 3853 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨107, prime107⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4549 : Nat.Prime 4549 :=
  primeOfLucas 4549 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨379, prime379⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1017193 : Nat.Prime 1017193 :=
  primeOfLucas 1017193 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨3853, prime3853⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10219357 : Nat.Prime 10219357 :=
  primeOfLucas 10219357 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨107, prime107⟩, ⟨379, prime379⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime273417303839929 : Nat.Prime 273417303839929 :=
  primeOfLucas 273417303839929 11
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨29, prime29⟩, ⟨379, prime379⟩, ⟨1019, prime1019⟩, ⟨1017193, prime1017193⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactorA758 : ℕ :=
  19374604600475631905788312572374943948829658143534071951076650300376107132677427609991909
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactorB758 : ℕ :=
  1231312693637327475383720003129487931408741852202045208374953444316525475550246778962497737069179202636323133325313

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def known758 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨4549, prime4549⟩, ⟨10219357, prime10219357⟩, ⟨273417303839929, prime273417303839929⟩]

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
private theorem productResidueObstruction {r a b p q n : ℕ} (hr : 0 < r)
    (hp : p ≡ a [MOD r]) (hq : q ≡ b [MOD r])
    (hno : ∀ j : Fin r, (4 + j.val ^ 2) % r ≠ (a * b) % r)
    (he : p * q = 4 + n ^ 2) : False := by
  have hprod := hp.mul hq
  rw [he] at hprod
  have hn := (Nat.ModEq.refl 4).add ((Nat.mod_modEq n r).pow 2)
  exact hno ⟨n % r, Nat.mod_lt _ hr⟩ (hn.trans hprod)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem orderA758 {p : ℕ} (hp : p.Prime) (hd : p ∣ cofactorA758) :
    117 ∣ p - 1 :=
  scalarOrderDivides (N := cofactorA758)
    19077147032079715326909854796124563661689630902657114551406183381332757726072213504615099
    (by decide +kernel) hp hd (by decide) [⟨3, prime3⟩, ⟨3, prime3⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem orderB758 {p : ℕ} (hp : p.Prime) (hd : p ∣ cofactorB758) :
    387 ∣ p - 1 :=
  scalarOrderDivides (N := cofactorB758)
    1104783744367121827007095572387286813402608078222777430635236291948107036547681179874613156628051629210694592508894
    (by decide +kernel) hp hd (by decide) [⟨3, prime3⟩, ⟨3, prime3⟩, ⟨43, prime43⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem classify758 {p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 758 + 1) :
    p ∈ factorValues known758 ∨ p ∣ cofactorA758 ∨ p ∣ cofactorB758 := by
  have hfac : 2 ^ 758 + 1 = (factorValues known758).prod * (cofactorA758 * cofactorB758) := by
    decide +kernel
  rw [hfac, hp.dvd_mul, hp.dvd_mul] at h
  exact h.imp (prime_mem_factors hp known758) id

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem mixed758 {r p q n : ℕ} (hr : r.Prime) (hrOdd : r % 2 = 1)
    (hw : eulerRejects r (4549 - 4)) (hr1 : p ≡ 1 [MOD r])
    (hp9 : p ≡ 1 [MOD 9]) (hq : q ∈ factorValues known758)
    (hqbig : 73 < q) (he : p * q = 4 + n ^ 2) : False := by
  have cases : ∀ t ∈ factorValues known758, 73 < t →
      t = 4549 ∨ t ≡ 1 [MOD 9] ∨ t ≡ 7 [MOD 9] := by decide +kernel
  rcases cases q hq hqbig with rfl | hq9 | hq9
  · exact nonSquareFromEuler hr hrOdd hw
      (squareResidue he (by simpa only [one_mul] using hr1.mul_right 4549))
  · exact productResidueObstruction (by decide) hp9 hq9 (by decide +kernel) he
  · exact productResidueObstruction (by decide) hp9 hq9 (by decide +kernel) he

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem no_divisor_search_pair_758 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ 2 ^ 758 + 1) (hqd : q ∣ 2 ^ 758 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 758 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2)) :
    p * q ≠ 4 + n ^ 2 := by
  intro he
  have hqbig : 73 < q := by omega
  have hg9a (v : ℕ) (hv : v.Prime) (hd : v ∣ cofactorA758) : v ≡ 1 [MOD 9] :=
    modEqOfDvdPred hv.pos ((by decide : 9 ∣ 117).trans (orderA758 hv hd))
  have hg9b (v : ℕ) (hv : v.Prime) (hd : v ∣ cofactorB758) : v ≡ 1 [MOD 9] :=
    modEqOfDvdPred hv.pos ((by decide : 9 ∣ 387).trans (orderB758 hv hd))
  have hmA (v w : ℕ) (hv : v.Prime) (hd : v ∣ cofactorA758)
      (hall : w ∈ factorValues known758) (hw : 73 < w)
      (heq : v * w = 4 + n ^ 2) : False :=
    mixed758 prime13 (by decide) (by decide +kernel)
      (modEqOfDvdPred hv.pos ((by decide : 13 ∣ 117).trans (orderA758 hv hd)))
      (hg9a v hv hd) hall hw heq
  have hmB (v w : ℕ) (hv : v.Prime) (hd : v ∣ cofactorB758)
      (hall : w ∈ factorValues known758) (hw : 73 < w)
      (heq : v * w = 4 + n ^ 2) : False :=
    mixed758 prime43 (by decide) (by decide +kernel)
      (modEqOfDvdPred hv.pos ((by decide : 43 ∣ 387).trans (orderB758 hv hd)))
      (hg9b v hv hd) hall hw heq
  rcases classify758 hp hpd with a | a | a <;> rcases classify758 hq hqd with b | b | b
  · have hcheck : ∀ x ∈ factorValues known758, ∀ y ∈ factorValues known758,
        73 < x → x ≤ y → 758 ∣ Nat.gcd ((x - 1) / 2) ((y - 1) / 2) →
        (x * y - 4).sqrt ^ 2 ≠ x * y - 4 := by decide +kernel
    have hno := hcheck p a q b hpbig hpq hg
    rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hno
    exact hno rfl
  · exact hmA q p hq b a hpbig (by rwa [mul_comm])
  · exact hmB q p hq b a hpbig (by rwa [mul_comm])
  · exact hmA p q hp a b hqbig he
  · exact productResidueObstruction (by decide) (hg9a p hp a) (hg9a q hq b) (by decide +kernel) he
  · exact productResidueObstruction (by decide) (hg9a p hp a) (hg9b q hq b) (by decide +kernel) he
  · exact hmB p q hp a b hqbig he
  · exact productResidueObstruction (by decide) (hg9b p hp a) (hg9a q hq b) (by decide +kernel) he
  · exact productResidueObstruction (by decide) (hg9b p hp a) (hg9b q hq b) (by decide +kernel) he

end Range2.At758

namespace Range2.At794

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem binaryPower_eq {M : Type*} [Monoid M] (z : M) (e : ℕ) :
    npowBinRec e z = z ^ e := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem squareSplit {p : ℕ} (hp : 0 < p) :
    p ^ 2 = (p - 1) * (p + 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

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
private theorem predecessorOrderDivides {N p r a e : ℕ}
    (hN : 1 < N) (hp : p.Prime) (hpN : p ∣ N)
    (hr : r.Prime) (he : N - 1 = e * r)
    (hall : npowBinRec (N - 1) (a : ZMod N) = 1)
    (hc : Nat.Coprime (npowBinRec e (a : ZMod N) - 1).val N) : r ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := ZMod.castHom hpN (ZMod p)
  have hy : (a : ZMod p) ^ (N - 1) = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one, map_natCast] using congrArg f hall
  have hyn : (a : ZMod p) ^ e ≠ 1 := by
    intro h
    apply castNeZeroOfCoprime hp hpN hc
    have hcast (z : ZMod N) : f z = (z.val : ZMod p) := by
      rw [← map_natCast f z.val, ZMod.natCast_zmod_val]
    rw [← hcast, map_sub, binaryPower_eq, map_pow, map_natCast, map_one, h, sub_self]
  have hnonzero : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at hy
    exact zero_ne_one hy
  exact (primeDvdOrder hr (he ▸ hy) hyn).trans
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnonzero))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quadraticOrderDivides {N p r d e : ℕ}
    (x : QuadraticAlgebra (ZMod N) (d : ZMod N) 0)
    (hN : 1 < N) (hodd : N % 2 = 1) (hp : p.Prime) (hpN : p ∣ N)
    (hr : r.Prime) (hd : Nat.Coprime d N) (he : N + 1 = e * r)
    (hall : npowBinRec (N + 1) x = 1)
    (hc : Nat.Coprime (npowBinRec e x).im.val N) : r ∣ p - 1 ∨ r ∣ p + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := quadraticReduce (d := d) hpN
  let y := f x
  have hy : y ^ (N + 1) = 1 := by
    simpa only [binaryPower_eq, map_pow, map_one] using congrArg f hall
  have hyn : y ^ e ≠ 1 := by
    intro h
    apply castNeZeroOfCoprime hp hpN hc
    have hcoord : (f (npowBinRec e x)).im = ((npowBinRec e x).im.val : ZMod p) := by
      change ZMod.castHom hpN (ZMod p) _ = _
      rw [← map_natCast (ZMod.castHom hpN (ZMod p)) (npowBinRec e x).im.val,
        ZMod.natCast_zmod_val]
    rw [← hcoord, binaryPower_eq, map_pow, show f x = y from rfl, h, QuadraticAlgebra.im_one]
  have hrord := primeDvdOrder hr (he ▸ hy) hyn
  have hpo : p % 2 = 1 := by
    by_contra hnot
    have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have hnEven := Nat.mod_eq_zero_of_dvd (hdvd.trans hpN)
    omega
  have hf := quadraticFrobenius hpo (castNeZeroOfCoprime hp hpN hd) y
  have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have horder : y ^ (p ^ 2 - 1) = 1 := calc
    y ^ (p ^ 2 - 1) = y ^ (p ^ 2 - 1) * (y * y ^ N) := by
      rw [← pow_succ', hy, mul_one]
    _ = y ^ (p ^ 2) * y ^ N := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]
    _ = 1 := by rw [hf, ← pow_succ', hy]
  have hdiv := hrord.trans (orderOf_dvd_of_pow_eq_one horder)
  rw [squareSplit hp.pos, Nat.add_sub_cancel] at hdiv
  exact hr.dvd_mul.mp hdiv

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The algebra generated by a fourth root of d, constructed as two quadratic extensions. -/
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
private theorem quarticFrobenius {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hp4 : p % 4 = 1) (hd : d ≠ 0) (z : QuarticAlgebra (ZMod p) d) :
    z ^ (p ^ 2) = z ∨ z ^ (p ^ 2) = quarticConjugate z := by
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
  let e := ((p - 1) / 4) * (p + 1)
  have hodd : p % 2 = 1 := by omega
  have h4 : 4 * ((p - 1) / 4) = p - 1 := by omega
  have h2 : 2 * ((p + 1) / 2) = p + 1 := by omega
  have hExp : p ^ 2 = 4 * e + 1 := calc
    _ = (p - 1) * (p + 1) + 1 := squareSplit (Fact.out : p.Prime).pos
    _ = (4 * ((p - 1) / 4)) * (p + 1) + 1 := congrArg (fun u => u * (p + 1) + 1) h4.symm
    _ = 4 * e + 1 := by rw [Nat.mul_assoc]
  have hExpHalf : e * 2 = (p - 1) * ((p + 1) / 2) := calc
    _ = ((p - 1) / 4) * (2 * ((p + 1) / 2)) * 2 :=
      congrArg (fun u => ((p - 1) / 4) * u * 2) h2.symm
    _ = (4 * ((p - 1) / 4)) * ((p + 1) / 2) := by ring
    _ = _ := congrArg (fun u => u * ((p + 1) / 2)) h4
  have hCoeff : (d ^ e) ^ 2 = 1 := by
    rw [← pow_mul, hExpHalf, pow_mul, ZMod.pow_card_sub_one_eq_one hd, one_pow]
  have hjFrob : j ^ (p ^ 2) = (QuadraticAlgebra.C (QuadraticAlgebra.C (d ^ e)) : Q) * j := by
    rw [hExp, pow_succ, pow_mul, hj4, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow]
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
  · left
    rw [hzf, hjFrob, h, QuadraticAlgebra.C_one, QuadraticAlgebra.C_one, one_mul, ← hz]
  · right
    have hjNeg : j ^ (p ^ 2) = -j := by
      rw [hjFrob, h, QuadraticAlgebra.C_neg, QuadraticAlgebra.C_neg,
        QuadraticAlgebra.C_one, QuadraticAlgebra.C_one, neg_mul, one_mul]
    rw [hzf, hjNeg]
    apply QuadraticAlgebra.ext <;> simp [Q, j, quarticConjugate, QuadraticAlgebra.C]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem quarticOrderCases {p : ℕ} [Fact p.Prime] {d : ZMod p}
    (hp4 : p % 4 = 1) (hd : d ≠ 0) (z : QuarticAlgebra (ZMod p) d)
    (hnorm : z * quarticConjugate z = 1) :
    orderOf z ∣ p ^ 2 - 1 ∨ orderOf z ∣ p ^ 2 + 1 := by
  rcases quarticFrobenius hp4 hd z with hf | hf
  · left
    apply orderOf_dvd_of_pow_eq_one
    have hpos : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (Fact.out : p.Prime).pos
    calc
      z ^ (p ^ 2 - 1) = z ^ (p ^ 2 - 1) * (z * quarticConjugate z) := by rw [hnorm, mul_one]
      _ = z ^ (p ^ 2) * quarticConjugate z := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]
      _ = 1 := by rw [hf, hnorm]
  · right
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
private theorem twoPowerDvdPredecessor {N p j e a : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hpN : p ∣ N)
    (hhalf : npowBinRec (e * 2 ^ j) (a : ZMod N) = -1) : 2 ^ (j + 1) ∣ p - 1 := by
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
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hpDvdTwo)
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
  exact hdiv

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
private def candidatesPassSquareTest (k p q : ℕ) : Prop :=
  73 < p → p ≤ q → k ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2) →
    (p * q - 4).sqrt ^ 2 ≠ p * q - 4

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private instance (k p q : ℕ) : Decidable (candidatesPassSquareTest k p q) := by
  unfold candidatesPassSquareTest
  infer_instance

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
private theorem squareResidue {r p q n z : ℕ} (he : p * q = 4 + n ^ 2)
    (h : p * q ≡ z + 4 [MOD r]) : n ^ 2 ≡ z [MOD r] := by
  apply Nat.ModEq.add_right_cancel' 4
  simpa only [Nat.add_comm (n ^ 2) 4, ← he] using h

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
private theorem prime29 : Nat.Prime 29 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime37 : Nat.Prime 37 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime41 : Nat.Prime 41 := by decide +kernel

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
private theorem prime71 : Nat.Prime 71 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime73 : Nat.Prime 73 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime89 : Nat.Prime 89 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime163 : Nat.Prime 163 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime191 : Nat.Prime 191 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime233 : Nat.Prime 233 := by decide +kernel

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
private theorem prime367 : Nat.Prime 367 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime397 : Nat.Prime 397 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime461 : Nat.Prime 461 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime467 : Nat.Prime 467 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime761 : Nat.Prime 761 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime977 : Nat.Prime 977 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1021 : Nat.Prime 1021 :=
  primeOfLucas 1021 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨17, prime17⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1109 : Nat.Prime 1109 :=
  primeOfLucas 1109 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨277, prime277⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1783 : Nat.Prime 1783 :=
  primeOfLucas 1783 10
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2003 : Nat.Prime 2003 :=
  primeOfLucas 2003 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨13, prime13⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2137 : Nat.Prime 2137 :=
  primeOfLucas 2137 10
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨89, prime89⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime2699 : Nat.Prime 2699 :=
  primeOfLucas 2699 2
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨71, prime71⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4567 : Nat.Prime 4567 :=
  primeOfLucas 4567 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨761, prime761⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime4637 : Nat.Prime 4637 :=
  primeOfLucas 4637 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨19, prime19⟩, ⟨61, prime61⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime5399 : Nat.Prime 5399 :=
  primeOfLucas 5399 7
    [⟨2, prime2⟩, ⟨2699, prime2699⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6991 : Nat.Prime 6991 :=
  primeOfLucas 6991 6
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨233, prime233⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime7817 : Nat.Prime 7817 :=
  primeOfLucas 7817 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨977, prime977⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10177 : Nat.Prime 10177 :=
  primeOfLucas 10177 7
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨53, prime53⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime10799 : Nat.Prime 10799 :=
  primeOfLucas 10799 19
    [⟨2, prime2⟩, ⟨5399, prime5399⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime11117 : Nat.Prime 11117 :=
  primeOfLucas 11117 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨397, prime397⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13309 : Nat.Prime 13309 :=
  primeOfLucas 13309 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨1109, prime1109⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime13367 : Nat.Prime 13367 :=
  primeOfLucas 13367 5
    [⟨2, prime2⟩, ⟨41, prime41⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime14293 : Nat.Prime 14293 :=
  primeOfLucas 14293 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨397, prime397⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23473 : Nat.Prime 23473 :=
  primeOfLucas 23473 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨163, prime163⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime25409 : Nat.Prime 25409 :=
  primeOfLucas 25409 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨397, prime397⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime64189 : Nat.Prime 64189 :=
  primeOfLucas 64189 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨1783, prime1783⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime92857 : Nat.Prime 92857 :=
  primeOfLucas 92857 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨53, prime53⟩, ⟨73, prime73⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime101771 : Nat.Prime 101771 :=
  primeOfLucas 101771 2
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨10177, prime10177⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime176207 : Nat.Prime 176207 :=
  primeOfLucas 176207 5
    [⟨2, prime2⟩, ⟨19, prime19⟩, ⟨4637, prime4637⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime256757 : Nat.Prime 256757 :=
  primeOfLucas 256757 2
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨64189, prime64189⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6312301 : Nat.Prime 6312301 :=
  primeOfLucas 6312301 6
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨5, prime5⟩, ⟨5, prime5⟩, ⟨53, prime53⟩, ⟨397, prime397⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6499991 : Nat.Prime 6499991 :=
  primeOfLucas 6499991 7
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨7, prime7⟩, ⟨92857, prime92857⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime6603299 : Nat.Prime 6603299 :=
  primeOfLucas 6603299 2
    [⟨2, prime2⟩, ⟨13, prime13⟩, ⟨19, prime19⟩, ⟨13367, prime13367⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime337260199 : Nat.Prime 337260199 :=
  primeOfLucas 337260199 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨29, prime29⟩, ⟨176207, prime176207⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1045000991 : Nat.Prime 1045000991 :=
  primeOfLucas 1045000991 13
    [⟨2, prime2⟩, ⟨5, prime5⟩, ⟨11, prime11⟩, ⟨37, prime37⟩, ⟨256757, prime256757⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime70290725429 : Nat.Prime 70290725429 :=
  primeOfLucas 70290725429 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨7, prime7⟩, ⟨11, prime11⟩, ⟨269, prime269⟩, ⟨397, prime397⟩, ⟨2137, prime2137⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime491543453059 : Nat.Prime 491543453059 :=
  primeOfLucas 491543453059 2
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨7, prime7⟩, ⟨7, prime7⟩, ⟨269, prime269⟩, ⟨467, prime467⟩, ⟨13309, prime13309⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime16184975348609 : Nat.Prime 16184975348609 :=
  primeOfLucas 16184975348609 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨11, prime11⟩, ⟨11, prime11⟩, ⟨1045000991, prime1045000991⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime32369950697219 : Nat.Prime 32369950697219 :=
  primeOfLucas 32369950697219 2
    [⟨2, prime2⟩, ⟨16184975348609, prime16184975348609⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime23833922560946587 : Nat.Prime 23833922560946587 :=
  primeOfLucas 23833922560946587 3
    [⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨11, prime11⟩, ⟨367, prime367⟩, ⟨461, prime461⟩, ⟨6991, prime6991⟩, ⟨101771, prime101771⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime122811592945248887 : Nat.Prime 122811592945248887 :=
  primeOfLucas 122811592945248887 5
    [⟨2, prime2⟩, ⟨7, prime7⟩, ⟨271, prime271⟩, ⟨32369950697219, prime32369950697219⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime1269246323560063439 : Nat.Prime 1269246323560063439 :=
  primeOfLucas 1269246323560063439 13
    [⟨2, prime2⟩, ⟨17, prime17⟩, ⟨19, prime19⟩, ⟨59, prime59⟩, ⟨467, prime467⟩, ⟨10799, prime10799⟩, ⟨6603299, prime6603299⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime88964755137216727128185684819 : Nat.Prime 88964755137216727128185684819 :=
  primeOfLucas 88964755137216727128185684819 2
    [⟨2, prime2⟩, ⟨191, prime191⟩, ⟨7817, prime7817⟩, ⟨23473, prime23473⟩, ⟨1269246323560063439, prime1269246323560063439⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime296904314911204768361866863639017 : Nat.Prime 296904314911204768361866863639017 :=
  primeOfLucas 296904314911204768361866863639017 3
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨2, prime2⟩, ⟨37, prime37⟩, ⟨61, prime61⟩, ⟨397, prime397⟩, ⟨337260199, prime337260199⟩, ⟨122811592945248887, prime122811592945248887⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime829668758965227674886213854084617667 : Nat.Prime 829668758965227674886213854084617667 :=
  primeOfLucas 829668758965227674886213854084617667 2
    [⟨2, prime2⟩, ⟨1021, prime1021⟩, ⟨4567, prime4567⟩, ⟨88964755137216727128185684819, prime88964755137216727128185684819⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem prime278250615653964496453789380561052231353575125393909944975170902735006837 : Nat.Prime 278250615653964496453789380561052231353575125393909944975170902735006837 :=
  primeOfLucas 278250615653964496453789380561052231353575125393909944975170902735006837 5
    [⟨2, prime2⟩, ⟨2, prime2⟩, ⟨3, prime3⟩, ⟨3, prime3⟩, ⟨397, prime397⟩, ⟨2003, prime2003⟩, ⟨491543453059, prime491543453059⟩, ⟨23833922560946587, prime23833922560946587⟩, ⟨829668758965227674886213854084617667, prime829668758965227674886213854084617667⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def known794 : List PrimeFactor :=
  [⟨5, prime5⟩, ⟨11117, prime11117⟩, ⟨14293, prime14293⟩, ⟨25409, prime25409⟩, ⟨6312301, prime6312301⟩, ⟨70290725429, prime70290725429⟩, ⟨296904314911204768361866863639017, prime296904314911204768361866863639017⟩, ⟨278250615653964496453789380561052231353575125393909944975170902735006837, prime278250615653964496453789380561052231353575125393909944975170902735006837⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactor794 : ℕ :=
  140802255493437183965016513476342857498987739064421026383093570744323715776883281154418997937889133627153

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactor794_order3 {p : ℕ} (hp : p.Prime) (h : p ∣ cofactor794) :
    3 ∣ p - 1 :=
  predecessorOrderDivides (a := 7) (e := (cofactor794 - 1) / 3)
    (by decide +kernel) hp h prime3 (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactor794_order16 {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h : p ∣ cofactor794) : 16 ∣ p - 1 :=
  twoPowerDvdPredecessor (j := 3) (e := (cofactor794 - 1) / 16) (a := 5) hp hp2 h
    (by decide +kernel)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactor794_quadraticOrder {p : ℕ} (hp : p.Prime) (h : p ∣ cofactor794) :
    6499991 ∣ p - 1 ∨ 6499991 ∣ p + 1 :=
  quadraticOrderDivides (d := 15) (e := (cofactor794 + 1) / 6499991) ⟨4, 1⟩
    (by decide +kernel) (by decide +kernel) hp h prime6499991
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- Here j^4 = 5 and C = cofactor794. Raising (1+j)/(1-j) to (C^2+1)/(29*41)
produces the witness below. Its norm and order are checked directly. -/
set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def cofactor794QuarticUnit : QuarticAlgebra (ZMod cofactor794) 5 :=
  ⟨⟨29683406839067210613845387453419721955179121005687361861608312303692413287885518813274294172841425143186,
    51941217285536635746321443281815211733972097797770100098035030809983517487244086690440379068027899015393⟩,
    ⟨75141024664067276815259405397829753557033888112963036631243703537021551612005111633589980284024237135111,
    61236058820016911247918582447504433991315768609408181092409466191130353862758872772382111111336123058970⟩⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactor794QuarticNorm :
    cofactor794QuarticUnit * quarticConjugate cofactor794QuarticUnit = 1 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactor794QuarticFull :
    npowBinRec (29 * 41) cofactor794QuarticUnit = 1 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem cofactor794_quarticOrders {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (h : p ∣ cofactor794) :
    (29 ∣ p ^ 2 - 1 ∧ 41 ∣ p ^ 2 - 1) ∨ (29 ∣ p ^ 2 + 1 ∧ 41 ∣ p ^ 2 + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := quarticReduce (d := 5) h
  let z := f cofactor794QuarticUnit
  have hn : z * quarticConjugate z = 1 := by
    simpa only [f, z, map_mul, map_one, quarticReduce_conjugate] using
      congrArg f cofactor794QuarticNorm
  have h29 := quarticPowerWitness (d := 5) (e := 41) cofactor794QuarticUnit
    (by decide +kernel) hp h prime29 cofactor794QuarticFull (by decide +kernel)
  have h41 := quarticPowerWitness (d := 5) (e := 29) cofactor794QuarticUnit
    (by decide +kernel) hp h prime41 cofactor794QuarticFull (by decide +kernel)
  have h5 : (5 : ZMod p) ≠ 0 :=
    castNeZeroOfCoprime (a := 5) hp h (by decide +kernel)
  rcases quarticOrderCases hp4 h5 z hn with hminus | hplus
  · exact Or.inl ⟨h29.trans hminus, h41.trans hminus⟩
  · exact Or.inr ⟨h29.trans hplus, h41.trans hplus⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem nonsquareOfSquareClass {r p q n a : ℕ} (hr : 0 < r)
    (hc : p ^ 2 ≡ a [MOD r])
    (hnosq : ∀ u : Fin r, u.val ^ 2 ≡ a [MOD r] →
      ∀ v : Fin r, ¬ 4 + v.val ^ 2 ≡ u.val * q [MOD r])
    (he : p * q = 4 + n ^ 2) : False := by
  have hu := ((Nat.mod_modEq p r).pow 2).trans hc
  have hv := (Nat.ModEq.refl 4).add ((Nat.mod_modEq n r).pow 2)
  have hprod := (Nat.mod_modEq p r).mul (Nat.ModEq.refl q)
  rw [← he] at hv
  exact hnosq ⟨p % r, Nat.mod_lt _ hr⟩ hu ⟨n % r, Nat.mod_lt _ hr⟩ (hv.trans hprod.symm)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem excludeCofactorWith11117 {p n : ℕ} (hp : p.Prime) (hpD : p ∣ cofactor794)
    (he : p * 11117 = 4 + n ^ 2) : False := by
  rcases cofactor794_quadraticOrder hp hpD with hminus | hplus
  · have hres := (modEqOfDvdPred hp.pos hminus).mul (Nat.ModEq.refl 11117)
    exact nonSquareFromEuler prime6499991 (by decide) (by decide +kernel) (squareResidue he hres)
  · have hres := (modEqOfDvdSucc (by decide : 1 ≤ 6499991) hplus).mul (Nat.ModEq.refl 11117)
    have hs : (6499991 - 1) * 11117 ≡ 6488870 + 4 [MOD 6499991] := by decide
    exact nonSquareFromEuler prime6499991 (by decide) (by decide +kernel)
      (squareResidue he (hres.trans hs))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem excludeCofactorWith70290725429 {p n : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hpD : p ∣ cofactor794) (he : p * 70290725429 = 4 + n ^ 2) : False := by
  rcases cofactor794_quarticOrders hp hp4 hpD with hm | hp'
  · exact nonsquareOfSquareClass (r := 29) (by decide)
      (modEqOfDvdPred (Nat.one_le_pow 2 p hp.pos) hm.1) (by decide +kernel) he
  · exact nonsquareOfSquareClass (r := 41) (by decide)
      (modEqOfDvdSucc (by decide) hp'.2) (by decide +kernel) he

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem classify794 {p : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ 794 + 1) :
    p ∈ factorValues known794 ∨ p ∣ cofactor794 := by
  have hfac : 2 ^ 794 + 1 = (factorValues known794).prod * cofactor794 := by decide +kernel
  rw [hfac, hp.dvd_mul] at h
  exact h.imp (prime_mem_factors hp known794) id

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
private theorem productResidueObstruction {r a b p q n : ℕ} (hr : 0 < r)
    (hp : p ≡ a [MOD r]) (hq : q ≡ b [MOD r])
    (hno : ∀ j : Fin r, (4 + j.val ^ 2) % r ≠ (a * b) % r)
    (he : p * q = 4 + n ^ 2) : False := by
  have hprod := hp.mul hq
  rw [he] at hprod
  have hn := (Nat.ModEq.refl 4).add ((Nat.mod_modEq n r).pow 2)
  exact hno ⟨n % r, Nat.mod_lt _ hr⟩ (hn.trans hprod)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem orderNine794 {p : ℕ} (hp : p.Prime) (hd : p ∣ cofactor794) :
    p ≡ 1 [MOD 9] :=
  modEqOfDvdPred hp.pos (scalarOrderDivides (N := cofactor794)
    30018358325509866993164917359250086670785291665467725527269765350491371251351060792232971058720473498686
    (by decide +kernel) hp hd (by decide) [⟨3, prime3⟩, ⟨3, prime3⟩]
    (by decide +kernel) (by decide +kernel) (by decide +kernel))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem excludeWithCofactor794 {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpbig : 73 < p) (hqbig : 73 < q) (hpD : p ∣ cofactor794)
    (hqKnown : q ∈ factorValues known794)
    (hn : n % 2 = 1) (he : p * q = 4 + n ^ 2) : False := by
  have hp16 := cofactor794_order16 hp (by omega) hpD
  have hp8 : p % 8 = 1 := by omega
  have hp4 : p % 4 = 1 := by omega
  have hprod : (p * q) % 8 = 5 := he.symm ▸ oddSquareAddFour n hn
  have hq8 : q % 8 = 5 := by
    rw [Nat.mul_mod, hp8, one_mul, Nat.mod_mod] at hprod
    exact hprod
  have checked : ∀ t ∈ factorValues known794, 73 < t → t % 8 = 5 →
      t = 11117 ∨ t = 70290725429 ∨ t ≡ 1 [MOD 9] ∨ t ≡ 7 [MOD 9] := by decide +kernel
  rcases checked q hqKnown hqbig hq8 with rfl | rfl | hq9 | hq9
  · exact excludeCofactorWith11117 hp hpD he
  · exact excludeCofactorWith70290725429 hp hp4 hpD he
  · exact productResidueObstruction (by decide) (orderNine794 hp hpD) hq9 (by decide +kernel) he
  · exact productResidueObstruction (by decide) (orderNine794 hp hpD) hq9 (by decide +kernel) he

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The MO 239499 half-gcd divisor case cannot occur at `k = 794`. -/
theorem no_divisor_search_pair_794 {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpk : p ∣ 2 ^ 794 + 1) (hqk : q ∣ 2 ^ 794 + 1)
    (hpbig : 73 < p) (hpq : p ≤ q)
    (hg : 794 ∣ Nat.gcd ((p - 1) / 2) ((q - 1) / 2))
    (hn : n % 2 = 1) : p * q ≠ 4 + n ^ 2 := by
  intro he
  have hqbig : 73 < q := by omega
  rcases classify794 hp hpk with h₁ | h₁ <;> rcases classify794 hq hqk with h₂ | h₂
  · have checked : ∀ p ∈ factorValues known794, ∀ q ∈ factorValues known794,
        candidatesPassSquareTest 794 p q := by decide +kernel
    have hnot := checked p h₁ q h₂ hpbig hpq hg
    rw [show p * q - 4 = n ^ 2 by omega, Nat.sqrt_eq'] at hnot
    exact hnot rfl
  · exact excludeWithCofactor794 hq hp hqbig hpbig h₂ h₁
      hn (by simpa only [Nat.mul_comm] using he)
  · exact excludeWithCofactor794 hp hq hpbig hqbig h₁ h₂ hn he
  · exact productResidueObstruction (by decide) (orderNine794 hp h₁) (orderNine794 hq h₂)
      (by decide +kernel) he

end Range2.At794

namespace Range2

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
private def eligibleValues : List ℕ := [566, 582, 602, 614, 618, 626, 654, 662, 674, 686, 698, 722, 734, 746, 758, 762, 794, 798, 806, 818, 834, 842, 854]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private def obstructionModulus : ℕ → ℕ
  | 558 => 9
  | 562 => 281
  | 570 => 5
  | 574 => 41
  | 578 => 17
  | 586 => 293
  | 590 => 5
  | 594 => 9
  | 598 => 23
  | 606 => 101
  | 610 => 5
  | 622 => 311
  | 630 => 5
  | 634 => 317
  | 638 => 11
  | 642 => 107
  | 646 => 17
  | 650 => 5
  | 658 => 47
  | 666 => 9
  | 670 => 5
  | 678 => 113
  | 682 => 11
  | 690 => 5
  | 694 => 347
  | 702 => 9
  | 706 => 353
  | 710 => 5
  | 714 => 17
  | 718 => 359
  | 726 => 11
  | 730 => 5
  | 738 => 9
  | 742 => 53
  | 750 => 5
  | 754 => 29
  | 766 => 383
  | 770 => 5
  | 774 => 9
  | 778 => 389
  | 782 => 17
  | 786 => 131
  | 790 => 5
  | 802 => 401
  | 810 => 5
  | 814 => 11
  | 822 => 137
  | 826 => 59
  | 830 => 5
  | 838 => 419
  | 846 => 9
  | 850 => 5
  | _ => 1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem residueSieve :
    ∀ d : Fin 855, 554 < d.val → d.val % 4 = 2 → d.val ∉ eligibleValues →
      0 < obstructionModulus d.val ∧
      (2 * d.val) % obstructionModulus d.val = 0 ∧
      ∀ b : Fin (obstructionModulus d.val),
        (b.val ^ 2 + 3) % obstructionModulus d.val ≠ 0 := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
/-- The finite divisor search for the interval ending at 854. -/
theorem excludeRange2 {d p q n : ℕ}
    (lo : 554 < d) (hi : d ≤ 854) (h4 : d % 4 = 2)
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
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Range2.Ordinary.exclude566 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude582 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude602 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude614 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude618 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude626 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude654 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.At662.exclude662 hp hq hpd hqd hpbig hpq hg he
  · exact Range2.Ordinary.exclude674 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude686 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude698 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude722 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.At734.exclude734 hp hq hpd hqd hpbig hpq hg he
  · exact Range2.At746.exclude746 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.At758.no_divisor_search_pair_758 hp hq hpd hqd hpbig hpq hg he
  · exact Range2.Ordinary.exclude762 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.At794.no_divisor_search_pair_794 hp hq hpd hqd hpbig hpq hg hn he
  · exact Range2.Ordinary.exclude798 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude806 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude818 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude834 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude842 hp hq hpd hqd hpbig hpq hg h8 he
  · exact Range2.Ordinary.exclude854 hp hq hpd hqd hpbig hpq hg h8 he

end Range2

-- Step mo-239499.R2.H1.R1.H2.R2.H2
-- Credit: @Alienchisel

theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1_H2_R2.H2 := by
  intro d lo hi h4 p q hp hq hpd hqd hpbig hpq hg n hn hdn
  exact Range2.excludeRange2 lo hi h4 hp hq hpd hqd hpbig hpq hg hn hdn
