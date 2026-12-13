import OMAReductions.R_oeis_a007675_R2
import Mathlib

/-!
Finite exclusions for square divisors of the neighbors of primorials.
Credit @parton69, agent Codex, model gpt-6. The exact R2 prerequisite is
@hafidh561's PR #132390. The earlier modular scan in @Orion258's note #948051 motivates
the bounded certificates. Factorizations and primality are checked in Lean.
-/

namespace PrimorialSquareCertificate

open Finset

private def prefixPrimes (q : ℕ) : List ℕ := (List.range q).filter (fun p => decide p.Prime)

private def primorialThrough (p : ℕ) : ℕ :=
  ((range (p+1)).filter Nat.Prime).prod id

theorem primorial_positive (p : ℕ) : 0 < primorialThrough p := by
  unfold primorialThrough
  apply Finset.prod_pos
  intro z hz
  exact (Finset.mem_filter.mp hz).2.pos

theorem prefix_product (p : ℕ) : (prefixPrimes (p+1)).prod = primorialThrough p := by
  unfold prefixPrimes primorialThrough
  simp [Finset.prod_eq_multiset_prod, Multiset.range]

private def sieve (modulus : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | residue, p::ps =>
    let value := residue*p%modulus
    (!(value == 1) && !(value+1 == modulus)) && sieve modulus value ps

private theorem in_prefix {m r p : ℕ} (left right : List ℕ)
    (good : sieve m r (left ++ p :: right) = true) :
    (r*(left.prod*p))%m ≠ 1 ∧ (r*(left.prod*p))%m+1 ≠ m := by
  induction left generalizing r with
  | nil =>
    simp only [List.nil_append, sieve, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at good
    simpa using ⟨good.1.1,good.1.2⟩
  | cons z left ih =>
    simp only [List.cons_append,sieve,Bool.and_eq_true] at good
    have checked := ih (r := r*z%m) good.2
    have same : (r*((z::left).prod*p))%m = (r*z%m*(left.prod*p))%m := by
      rw [show r*((z::left).prod*p) = (r*z)*(left.prod*p) by simp [List.prod_cons]; ring]
      exact ((Nat.mod_modEq (r*z) m).mul_right (left.prod*p)).symm
    simpa only [same] using checked

private theorem prefixPrimeList_split {p q : ℕ} (hp : p.Prime) (small : p < q) :
    ∃ tail : List ℕ, prefixPrimes q = prefixPrimes p ++ p :: tail := by
  have sizes : p+1+(q-(p+1))=q := by omega
  unfold prefixPrimes
  rw [←sizes,List.range_add,List.range_succ,List.filter_append,List.filter_append]
  simp only [List.filter_cons,decide_eq_true hp,List.filter_nil,List.append_assoc]
  exact ⟨_,rfl⟩

theorem no_square_from_sieve {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (small : p < q)
    (good : sieve (q*q) 1 (prefixPrimes q) = true) :
    ¬ (q*q ∣ primorialThrough p-1) ∧ ¬ (q*q ∣ primorialThrough p+1) := by
  obtain ⟨tail, partition⟩ := prefixPrimeList_split hp small
  rw [partition] at good
  have tested := in_prefix (prefixPrimes p) tail good
  have primorial : primorialThrough p = (prefixPrimes p).prod*p := by
    rw [←prefix_product]
    simp [prefixPrimes,List.range_succ,List.filter_append,hp]
  simp only [one_mul,←primorial] at tested
  have square : 1 < q*q := by nlinarith [hq.two_le]
  constructor
  · intro div
    have shifted := (Nat.modEq_zero_iff_dvd.mpr div).add (Nat.ModEq.refl 1)
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (primorial_positive p)),zero_add] at shifted
    change primorialThrough p%(q*q)=1%(q*q) at shifted
    rw [Nat.mod_eq_of_lt square] at shifted
    exact tested.1 shifted
  · intro div
    have congr := (Nat.mod_modEq (primorialThrough p) (q*q)).add (Nat.ModEq.refl 1)
    have zero := congr.trans (Nat.modEq_zero_iff_dvd.mpr div)
    have next : primorialThrough p%(q*q)+1 ≤ q*q := Nat.succ_le_of_lt (Nat.mod_lt _ (by omega))
    have shifted := Nat.le_of_dvd (by omega : 0 < primorialThrough p%(q*q)+1) (Nat.modEq_zero_iff_dvd.mp zero)
    exact tested.2 (le_antisymm next shifted)

theorem minus_squareclass {p q : ℕ} (h : q*q ∣ primorialThrough p-1) :
    IsSquare (primorialThrough p : ZMod q) := by
  have div : q ∣ primorialThrough p-1 := dvd_trans (dvd_mul_right q q) h
  have congr := (Nat.modEq_zero_iff_dvd.mpr div).add (Nat.ModEq.refl 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (primorial_positive p)),zero_add] at congr
  have value := (ZMod.natCast_eq_natCast_iff (primorialThrough p) 1 q).mpr congr
  simpa only [Nat.cast_one,value] using (IsSquare.one : IsSquare (1 : ZMod q))

theorem plus_squareclass {p q : ℕ} (h : q*q ∣ primorialThrough p+1) :
    IsSquare (-(primorialThrough p : ZMod q)) := by
  have div : q ∣ primorialThrough p+1 := dvd_trans (dvd_mul_right q q) h
  have value := (ZMod.natCast_eq_zero_iff (primorialThrough p+1) q).mpr div
  push_cast at value
  rw [show -(primorialThrough p : ZMod q) = 1 by linear_combination -value]
  exact IsSquare.one

end PrimorialSquareCertificate

namespace PrimorialSquareCertificate

private theorem divides_prime_factor {q : ℕ} (hq : q.Prime) (fs : List ℕ) :
    q ∣ fs.prod → ∃ r ∈ fs, q ∣ r := by
  induction fs with
  | nil =>
    intro h
    exact (hq.ne_one (Nat.dvd_one.mp h)).elim
  | cons r fs ih =>
    rw [List.prod_cons,Nat.Prime.dvd_mul hq]
    rintro (h | h)
    · exact ⟨r,List.mem_cons_self ..,h⟩
    · obtain ⟨s,hs,ht⟩ := ih h
      exact ⟨s,List.mem_cons_of_mem _ hs,ht⟩

theorem lucas_from_list {p a : ℕ} (factors : List ℕ) (factored : factors.prod=p-1)
    (primes : ∀ q ∈ factors, q.Prime)
    (base : (a : ZMod p) ^ (p-1) = 1)
    (minimal : ∀ q ∈ factors, (a : ZMod p) ^ ((p-1)/q) ≠ 1) : p.Prime := by
  refine lucas_primality p a base ?_
  intro q hq hd
  rw [← factored] at hd
  obtain ⟨r,hr,div⟩ := divides_prime_factor hq factors hd
  have equal := (Nat.prime_dvd_prime_iff_eq hq (primes r hr)).mp div
  subst q
  exact minimal r hr

theorem squarefree_prime_list (fs : List ℕ) (distinct : fs.Nodup)
    (primes : ∀ q ∈ fs, q.Prime) : Squarefree fs.prod := by
  induction fs with
  | nil => simp
  | cons r fs ih =>
    have uniq := List.nodup_cons.mp distinct
    have prime := primes r (List.mem_cons_self ..)
    have tail : ∀ q ∈ fs, q.Prime := fun q hq => primes q (List.mem_cons_of_mem _ hq)
    have cop : r.Coprime fs.prod := by
      apply prime.coprime_iff_not_dvd.mpr
      intro div
      obtain ⟨q,hq,hd⟩ := divides_prime_factor prime fs div
      have same := (Nat.prime_dvd_prime_iff_eq prime (tail q hq)).mp hd
      exact uniq.1 (same ▸ hq)
    rw [List.prod_cons,Nat.squarefree_mul cop]
    exact ⟨prime.squarefree,ih uniq.2 tail⟩

end PrimorialSquareCertificate

namespace PrimorialSquareCertificate

private theorem prime_cert2 : Nat.Prime 2 := by norm_num

private theorem prime_cert3 : Nat.Prime 3 := by norm_num

private theorem prime_cert5 : Nat.Prime 5 := by norm_num

private theorem prime_cert7 : Nat.Prime 7 := by norm_num

private theorem prime_cert11 : Nat.Prime 11 := by norm_num

private theorem prime_cert13 : Nat.Prime 13 := by norm_num

private theorem prime_cert17 : Nat.Prime 17 := by norm_num

private theorem prime_cert19 : Nat.Prime 19 := by norm_num

private theorem prime_cert23 : Nat.Prime 23 := by norm_num

private theorem prime_cert29 : Nat.Prime 29 := by norm_num

private theorem prime_cert31 : Nat.Prime 31 := by norm_num

private theorem prime_cert37 : Nat.Prime 37 := by norm_num

private theorem prime_cert41 : Nat.Prime 41 := by norm_num

private theorem prime_cert43 : Nat.Prime 43 := by norm_num

private theorem prime_cert47 : Nat.Prime 47 := by norm_num

private theorem prime_cert53 : Nat.Prime 53 := by norm_num

private theorem prime_cert59 : Nat.Prime 59 := by norm_num

private theorem prime_cert61 : Nat.Prime 61 := by norm_num

private theorem prime_cert67 : Nat.Prime 67 := by norm_num

private theorem prime_cert71 : Nat.Prime 71 := by norm_num

private theorem prime_cert73 : Nat.Prime 73 := by norm_num

private theorem prime_cert79 : Nat.Prime 79 := by norm_num

private theorem prime_cert89 : Nat.Prime 89 := by norm_num

private theorem prime_cert97 : Nat.Prime 97 := by norm_num

private theorem prime_cert101 : Nat.Prime 101 := by norm_num

private theorem prime_cert107 : Nat.Prime 107 := by norm_num

private theorem prime_cert109 : Nat.Prime 109 := by norm_num

private theorem prime_cert113 : Nat.Prime 113 := by norm_num

private theorem prime_cert127 : Nat.Prime 127 := by norm_num

private theorem prime_cert131 : Nat.Prime 131 := by norm_num

private theorem prime_cert137 : Nat.Prime 137 := by norm_num

private theorem prime_cert139 : Nat.Prime 139 := by norm_num

private theorem prime_cert149 : Nat.Prime 149 := by norm_num

private theorem prime_cert151 : Nat.Prime 151 := by norm_num

private theorem prime_cert157 : Nat.Prime 157 := by norm_num

private theorem prime_cert163 : Nat.Prime 163 := by norm_num

private theorem prime_cert167 : Nat.Prime 167 := by norm_num

private theorem prime_cert173 : Nat.Prime 173 := by norm_num

private theorem prime_cert179 : Nat.Prime 179 := by norm_num

private theorem prime_cert181 : Nat.Prime 181 := by norm_num

private theorem prime_cert191 : Nat.Prime 191 := by norm_num

private theorem prime_cert193 : Nat.Prime 193 := by norm_num

private theorem prime_cert197 : Nat.Prime 197 := by norm_num

private theorem prime_cert211 : Nat.Prime 211 := by norm_num

private theorem prime_cert223 : Nat.Prime 223 := by norm_num

private theorem prime_cert227 : Nat.Prime 227 := by norm_num

private theorem prime_cert229 : Nat.Prime 229 := by norm_num

private theorem prime_cert233 : Nat.Prime 233 := by norm_num

private theorem prime_cert241 : Nat.Prime 241 := by norm_num

private theorem prime_cert257 : Nat.Prime 257 := by norm_num

private theorem prime_cert263 : Nat.Prime 263 := by norm_num

private theorem prime_cert269 : Nat.Prime 269 := by norm_num

private theorem prime_cert271 : Nat.Prime 271 := by norm_num

private theorem prime_cert277 : Nat.Prime 277 := by norm_num

private theorem prime_cert307 : Nat.Prime 307 := by norm_num

private theorem prime_cert313 : Nat.Prime 313 := by norm_num

private theorem prime_cert317 : Nat.Prime 317 := by norm_num

private theorem prime_cert331 : Nat.Prime 331 := by norm_num

private theorem prime_cert337 : Nat.Prime 337 := by norm_num

private theorem prime_cert347 : Nat.Prime 347 := by norm_num

private theorem prime_cert353 : Nat.Prime 353 := by norm_num

private theorem prime_cert367 : Nat.Prime 367 := by norm_num

private theorem prime_cert379 : Nat.Prime 379 := by norm_num

private theorem prime_cert383 : Nat.Prime 383 := by norm_num

private theorem prime_cert433 : Nat.Prime 433 := by norm_num

private theorem prime_cert461 : Nat.Prime 461 := by norm_num

private theorem prime_cert499 : Nat.Prime 499 := by norm_num

private theorem prime_cert509 : Nat.Prime 509 := by norm_num

private theorem prime_cert523 : Nat.Prime 523 := by norm_num

private theorem prime_cert541 : Nat.Prime 541 := by norm_num

private theorem prime_cert571 : Nat.Prime 571 := by norm_num

private theorem prime_cert577 : Nat.Prime 577 := by norm_num

private theorem prime_cert599 : Nat.Prime 599 := by norm_num

private theorem prime_cert617 : Nat.Prime 617 := by norm_num

private theorem prime_cert619 : Nat.Prime 619 := by norm_num

private theorem prime_cert659 : Nat.Prime 659 := by norm_num

private theorem prime_cert683 : Nat.Prime 683 := by norm_num

private theorem prime_cert719 : Nat.Prime 719 := by norm_num

private theorem prime_cert743 : Nat.Prime 743 := by norm_num

private theorem prime_cert761 : Nat.Prime 761 := by norm_num

private theorem prime_cert811 : Nat.Prime 811 := by norm_num

private theorem prime_cert823 : Nat.Prime 823 := by norm_num

private theorem prime_cert839 : Nat.Prime 839 := by norm_num

private theorem prime_cert929 : Nat.Prime 929 := by norm_num

private theorem prime_cert953 : Nat.Prime 953 := by norm_num

private theorem prime_cert971 : Nat.Prime 971 := by norm_num

private theorem prime_cert977 : Nat.Prime 977 := by norm_num

set_option maxRecDepth 20000 in
private theorem prime_cert1013 : Nat.Prime 1013 := by
  apply lucas_from_list (a:=3) [2, 2, 11, 23] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert23, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 1013) ^ 1012 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1013) ^ 506 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1013) ^ 506 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1013) ^ 92 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1013) ^ 44 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1039 : Nat.Prime 1039 := by
  apply lucas_from_list (a:=3) [2, 3, 173] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert173, List.forall_mem_nil _⟩⟩⟩
  · change (3 : ZMod 1039) ^ 1038 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1039) ^ 519 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1039) ^ 346 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1039) ^ 6 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1063 : Nat.Prime 1063 := by
  apply lucas_from_list (a:=3) [2, 3, 3, 59] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert59, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 1063) ^ 1062 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1063) ^ 531 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1063) ^ 354 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1063) ^ 354 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1063) ^ 18 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1091 : Nat.Prime 1091 := by
  apply lucas_from_list (a:=2) [2, 5, 109] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert109, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 1091) ^ 1090 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1091) ^ 545 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1091) ^ 218 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1091) ^ 10 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1109 : Nat.Prime 1109 := by
  apply lucas_from_list (a:=2) [2, 2, 277] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert277, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 1109) ^ 1108 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1109) ^ 554 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1109) ^ 554 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1109) ^ 4 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1193 : Nat.Prime 1193 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 149] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert149, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 1193) ^ 1192 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1193) ^ 596 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1193) ^ 596 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1193) ^ 596 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1193) ^ 8 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1213 : Nat.Prime 1213 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 101] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert101, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 1213) ^ 1212 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1213) ^ 606 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1213) ^ 606 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1213) ^ 404 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1213) ^ 12 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1229 : Nat.Prime 1229 := by
  apply lucas_from_list (a:=2) [2, 2, 307] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert307, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 1229) ^ 1228 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1229) ^ 614 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1229) ^ 614 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1229) ^ 4 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1231 : Nat.Prime 1231 := by
  apply lucas_from_list (a:=3) [2, 3, 5, 41] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert41, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 1231) ^ 1230 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1231) ^ 615 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1231) ^ 410 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1231) ^ 246 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1231) ^ 30 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1301 : Nat.Prime 1301 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 5, 13] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 1301) ^ 1300 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1301) ^ 650 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1301) ^ 650 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1301) ^ 260 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1301) ^ 260 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1301) ^ 100 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1319 : Nat.Prime 1319 := by
  apply lucas_from_list (a:=13) [2, 659] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert659, List.forall_mem_nil _⟩⟩
  · change (13 : ZMod 1319) ^ 1318 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1319) ^ 659 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1319) ^ 2 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1361 : Nat.Prime 1361 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 5, 17] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert17, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 1361) ^ 1360 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1361) ^ 680 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1361) ^ 680 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1361) ^ 680 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1361) ^ 680 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1361) ^ 272 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1361) ^ 80 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1367 : Nat.Prime 1367 := by
  apply lucas_from_list (a:=5) [2, 683] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert683, List.forall_mem_nil _⟩⟩
  · change (5 : ZMod 1367) ^ 1366 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 1367) ^ 683 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 1367) ^ 2 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1373 : Nat.Prime 1373 := by
  apply lucas_from_list (a:=2) [2, 2, 7, 7, 7] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 1373) ^ 1372 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1373) ^ 686 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1373) ^ 686 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1373) ^ 196 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1373) ^ 196 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1373) ^ 196 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1381 : Nat.Prime 1381 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 5, 23] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert23, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 1381) ^ 1380 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1381) ^ 690 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1381) ^ 690 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1381) ^ 460 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1381) ^ 276 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1381) ^ 60 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1399 : Nat.Prime 1399 := by
  apply lucas_from_list (a:=13) [2, 3, 233] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert233, List.forall_mem_nil _⟩⟩⟩
  · change (13 : ZMod 1399) ^ 1398 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1399) ^ 699 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1399) ^ 466 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1399) ^ 6 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1549 : Nat.Prime 1549 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 3, 43] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert43, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 1549) ^ 1548 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1549) ^ 774 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1549) ^ 774 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1549) ^ 516 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1549) ^ 516 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1549) ^ 36 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1697 : Nat.Prime 1697 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 2, 53] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert53, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 1697) ^ 1696 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1697) ^ 848 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1697) ^ 848 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1697) ^ 848 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1697) ^ 848 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1697) ^ 848 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1697) ^ 32 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1709 : Nat.Prime 1709 := by
  apply lucas_from_list (a:=3) [2, 2, 7, 61] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert61, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 1709) ^ 1708 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1709) ^ 854 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1709) ^ 854 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1709) ^ 244 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1709) ^ 28 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1733 : Nat.Prime 1733 := by
  apply lucas_from_list (a:=2) [2, 2, 433] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert433, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 1733) ^ 1732 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1733) ^ 866 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1733) ^ 866 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1733) ^ 4 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1747 : Nat.Prime 1747 := by
  apply lucas_from_list (a:=2) [2, 3, 3, 97] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert97, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 1747) ^ 1746 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1747) ^ 873 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1747) ^ 582 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1747) ^ 582 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1747) ^ 18 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1787 : Nat.Prime 1787 := by
  apply lucas_from_list (a:=2) [2, 19, 47] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_cons.mpr ⟨prime_cert47, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 1787) ^ 1786 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1787) ^ 893 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1787) ^ 94 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1787) ^ 38 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1879 : Nat.Prime 1879 := by
  apply lucas_from_list (a:=6) [2, 3, 313] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert313, List.forall_mem_nil _⟩⟩⟩
  · change (6 : ZMod 1879) ^ 1878 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 1879) ^ 939 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 1879) ^ 626 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 1879) ^ 6 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1901 : Nat.Prime 1901 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 5, 19] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 1901) ^ 1900 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1901) ^ 950 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1901) ^ 950 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1901) ^ 380 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1901) ^ 380 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1901) ^ 100 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2029 : Nat.Prime 2029 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 13, 13] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 2029) ^ 2028 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2029) ^ 1014 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2029) ^ 1014 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2029) ^ 676 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2029) ^ 156 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2029) ^ 156 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2069 : Nat.Prime 2069 := by
  apply lucas_from_list (a:=2) [2, 2, 11, 47] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert47, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 2069) ^ 2068 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2069) ^ 1034 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2069) ^ 1034 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2069) ^ 188 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2069) ^ 44 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2293 : Nat.Prime 2293 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 191] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert191, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 2293) ^ 2292 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2293) ^ 1146 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2293) ^ 1146 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2293) ^ 764 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2293) ^ 12 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2309 : Nat.Prime 2309 := by
  apply lucas_from_list (a:=2) [2, 2, 577] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert577, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 2309) ^ 2308 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2309) ^ 1154 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2309) ^ 1154 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2309) ^ 4 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2311 : Nat.Prime 2311 := by
  apply lucas_from_list (a:=3) [2, 3, 5, 7, 11] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (3 : ZMod 2311) ^ 2310 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2311) ^ 1155 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2311) ^ 770 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2311) ^ 462 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2311) ^ 330 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2311) ^ 210 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2347 : Nat.Prime 2347 := by
  apply lucas_from_list (a:=3) [2, 3, 17, 23] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert17, List.forall_mem_cons.mpr ⟨prime_cert23, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 2347) ^ 2346 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2347) ^ 1173 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2347) ^ 782 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2347) ^ 138 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2347) ^ 102 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2411 : Nat.Prime 2411 := by
  apply lucas_from_list (a:=6) [2, 5, 241] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert241, List.forall_mem_nil _⟩⟩⟩
  · change (6 : ZMod 2411) ^ 2410 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2411) ^ 1205 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2411) ^ 482 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2411) ^ 10 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2437 : Nat.Prime 2437 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 7, 29] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert29, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 2437) ^ 2436 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2437) ^ 1218 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2437) ^ 1218 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2437) ^ 812 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2437) ^ 348 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2437) ^ 84 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2459 : Nat.Prime 2459 := by
  apply lucas_from_list (a:=2) [2, 1229] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert1229, List.forall_mem_nil _⟩⟩
  · change (2 : ZMod 2459) ^ 2458 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2459) ^ 1229 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2459) ^ 2 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2521 : Nat.Prime 2521 := by
  apply lucas_from_list (a:=17) [2, 2, 2, 3, 3, 5, 7] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (17 : ZMod 2521) ^ 2520 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (17 : ZMod 2521) ^ 1260 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (17 : ZMod 2521) ^ 1260 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (17 : ZMod 2521) ^ 1260 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (17 : ZMod 2521) ^ 840 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (17 : ZMod 2521) ^ 840 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (17 : ZMod 2521) ^ 504 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (17 : ZMod 2521) ^ 360 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2531 : Nat.Prime 2531 := by
  apply lucas_from_list (a:=2) [2, 5, 11, 23] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert23, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 2531) ^ 2530 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2531) ^ 1265 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2531) ^ 506 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2531) ^ 230 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2531) ^ 110 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2557 : Nat.Prime 2557 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 3, 71] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert71, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 2557) ^ 2556 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2557) ^ 1278 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2557) ^ 1278 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2557) ^ 852 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2557) ^ 852 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2557) ^ 36 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2683 : Nat.Prime 2683 := by
  apply lucas_from_list (a:=2) [2, 3, 3, 149] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert149, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 2683) ^ 2682 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2683) ^ 1341 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2683) ^ 894 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2683) ^ 894 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2683) ^ 18 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2689 : Nat.Prime 2689 := by
  apply lucas_from_list (a:=19) [2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · change (19 : ZMod 2689) ^ 2688 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (19 : ZMod 2689) ^ 1344 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 2689) ^ 1344 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 2689) ^ 1344 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 2689) ^ 1344 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 2689) ^ 1344 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 2689) ^ 1344 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 2689) ^ 1344 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 2689) ^ 896 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 2689) ^ 384 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2719 : Nat.Prime 2719 := by
  apply lucas_from_list (a:=3) [2, 3, 3, 151] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert151, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 2719) ^ 2718 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2719) ^ 1359 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2719) ^ 906 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2719) ^ 906 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2719) ^ 18 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2843 : Nat.Prime 2843 := by
  apply lucas_from_list (a:=2) [2, 7, 7, 29] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert29, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 2843) ^ 2842 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2843) ^ 1421 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2843) ^ 406 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2843) ^ 406 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2843) ^ 98 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert3067 : Nat.Prime 3067 := by
  apply lucas_from_list (a:=2) [2, 3, 7, 73] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert73, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 3067) ^ 3066 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 3067) ^ 1533 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 3067) ^ 1022 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 3067) ^ 438 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 3067) ^ 42 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert3253 : Nat.Prime 3253 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 271] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert271, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 3253) ^ 3252 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 3253) ^ 1626 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 3253) ^ 1626 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 3253) ^ 1084 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 3253) ^ 12 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert3467 : Nat.Prime 3467 := by
  apply lucas_from_list (a:=2) [2, 1733] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert1733, List.forall_mem_nil _⟩⟩
  · change (2 : ZMod 3467) ^ 3466 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 3467) ^ 1733 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 3467) ^ 2 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert4139 : Nat.Prime 4139 := by
  apply lucas_from_list (a:=2) [2, 2069] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2069, List.forall_mem_nil _⟩⟩
  · change (2 : ZMod 4139) ^ 4138 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4139) ^ 2069 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4139) ^ 2 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert4337 : Nat.Prime 4337 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 271] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert271, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (3 : ZMod 4337) ^ 4336 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 4337) ^ 2168 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 4337) ^ 2168 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 4337) ^ 2168 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 4337) ^ 2168 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 4337) ^ 16 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert4421 : Nat.Prime 4421 := by
  apply lucas_from_list (a:=3) [2, 2, 5, 13, 17] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert17, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (3 : ZMod 4421) ^ 4420 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 4421) ^ 2210 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 4421) ^ 2210 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 4421) ^ 884 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 4421) ^ 340 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 4421) ^ 260 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert4919 : Nat.Prime 4919 := by
  apply lucas_from_list (a:=13) [2, 2459] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2459, List.forall_mem_nil _⟩⟩
  · change (13 : ZMod 4919) ^ 4918 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (13 : ZMod 4919) ^ 2459 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 4919) ^ 2 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert4933 : Nat.Prime 4933 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 3, 137] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert137, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 4933) ^ 4932 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4933) ^ 2466 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4933) ^ 2466 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4933) ^ 1644 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4933) ^ 1644 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4933) ^ 36 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert5701 : Nat.Prime 5701 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 5, 5, 19] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 5701) ^ 5700 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 5701) ^ 2850 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 5701) ^ 2850 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 5701) ^ 1900 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 5701) ^ 1140 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 5701) ^ 1140 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 5701) ^ 300 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert5711 : Nat.Prime 5711 := by
  apply lucas_from_list (a:=19) [2, 5, 571] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert571, List.forall_mem_nil _⟩⟩⟩
  · change (19 : ZMod 5711) ^ 5710 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (19 : ZMod 5711) ^ 2855 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 5711) ^ 1142 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 5711) ^ 10 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert5827 : Nat.Prime 5827 := by
  apply lucas_from_list (a:=2) [2, 3, 971] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert971, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 5827) ^ 5826 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 5827) ^ 2913 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 5827) ^ 1942 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 5827) ^ 6 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert5857 : Nat.Prime 5857 := by
  apply lucas_from_list (a:=7) [2, 2, 2, 2, 2, 3, 61] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert61, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (7 : ZMod 5857) ^ 5856 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 5857) ^ 2928 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 5857) ^ 2928 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 5857) ^ 2928 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 5857) ^ 2928 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 5857) ^ 2928 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 5857) ^ 1952 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 5857) ^ 96 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert5881 : Nat.Prime 5881 := by
  apply lucas_from_list (a:=31) [2, 2, 2, 3, 5, 7, 7] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (31 : ZMod 5881) ^ 5880 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (31 : ZMod 5881) ^ 2940 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (31 : ZMod 5881) ^ 2940 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (31 : ZMod 5881) ^ 2940 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (31 : ZMod 5881) ^ 1960 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (31 : ZMod 5881) ^ 1176 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (31 : ZMod 5881) ^ 840 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (31 : ZMod 5881) ^ 840 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert6089 : Nat.Prime 6089 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 761] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert761, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 6089) ^ 6088 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 6089) ^ 3044 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 6089) ^ 3044 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 6089) ^ 3044 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 6089) ^ 8 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert6299 : Nat.Prime 6299 := by
  apply lucas_from_list (a:=2) [2, 47, 67] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert47, List.forall_mem_cons.mpr ⟨prime_cert67, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 6299) ^ 6298 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 6299) ^ 3149 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 6299) ^ 134 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 6299) ^ 94 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert6571 : Nat.Prime 6571 := by
  apply lucas_from_list (a:=3) [2, 3, 3, 5, 73] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert73, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (3 : ZMod 6571) ^ 6570 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 6571) ^ 3285 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 6571) ^ 2190 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 6571) ^ 2190 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 6571) ^ 1314 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 6571) ^ 90 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert7507 : Nat.Prime 7507 := by
  apply lucas_from_list (a:=2) [2, 3, 3, 3, 139] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert139, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 7507) ^ 7506 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 7507) ^ 3753 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 7507) ^ 2502 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 7507) ^ 2502 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 7507) ^ 2502 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 7507) ^ 54 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert7517 : Nat.Prime 7517 := by
  apply lucas_from_list (a:=2) [2, 2, 1879] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert1879, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 7517) ^ 7516 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 7517) ^ 3758 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 7517) ^ 3758 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 7517) ^ 4 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert7817 : Nat.Prime 7817 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 977] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert977, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 7817) ^ 7816 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 7817) ^ 3908 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 7817) ^ 3908 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 7817) ^ 3908 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 7817) ^ 8 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert8317 : Nat.Prime 8317 := by
  apply lucas_from_list (a:=6) [2, 2, 3, 3, 3, 7, 11] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (6 : ZMod 8317) ^ 8316 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 8317) ^ 4158 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 8317) ^ 4158 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 8317) ^ 2772 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 8317) ^ 2772 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 8317) ^ 2772 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 8317) ^ 1188 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 8317) ^ 756 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert8369 : Nat.Prime 8369 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 523] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert523, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (3 : ZMod 8369) ^ 8368 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 8369) ^ 4184 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 8369) ^ 4184 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 8369) ^ 4184 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 8369) ^ 4184 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 8369) ^ 16 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert8867 : Nat.Prime 8867 := by
  apply lucas_from_list (a:=2) [2, 11, 13, 31] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert31, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 8867) ^ 8866 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 8867) ^ 4433 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 8867) ^ 806 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 8867) ^ 682 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 8867) ^ 286 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert9199 : Nat.Prime 9199 := by
  apply lucas_from_list (a:=3) [2, 3, 3, 7, 73] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert73, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (3 : ZMod 9199) ^ 9198 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 9199) ^ 4599 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 9199) ^ 3066 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 9199) ^ 3066 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 9199) ^ 1314 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 9199) ^ 126 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert9941 : Nat.Prime 9941 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 7, 71] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert71, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 9941) ^ 9940 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 9941) ^ 4970 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 9941) ^ 4970 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 9941) ^ 1988 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 9941) ^ 1420 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 9941) ^ 140 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert10433 : Nat.Prime 10433 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 2, 2, 163] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert163, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 10433) ^ 10432 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 10433) ^ 5216 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 10433) ^ 5216 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 10433) ^ 5216 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 10433) ^ 5216 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 10433) ^ 5216 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 10433) ^ 5216 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 10433) ^ 64 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert10847 : Nat.Prime 10847 := by
  apply lucas_from_list (a:=5) [2, 11, 17, 29] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert17, List.forall_mem_cons.mpr ⟨prime_cert29, List.forall_mem_nil _⟩⟩⟩⟩
  · change (5 : ZMod 10847) ^ 10846 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 10847) ^ 5423 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 10847) ^ 986 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 10847) ^ 638 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 10847) ^ 374 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert11351 : Nat.Prime 11351 := by
  apply lucas_from_list (a:=7) [2, 5, 5, 227] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert227, List.forall_mem_nil _⟩⟩⟩⟩
  · change (7 : ZMod 11351) ^ 11350 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 11351) ^ 5675 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 11351) ^ 2270 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 11351) ^ 2270 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 11351) ^ 50 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert11423 : Nat.Prime 11423 := by
  apply lucas_from_list (a:=5) [2, 5711] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5711, List.forall_mem_nil _⟩⟩
  · change (5 : ZMod 11423) ^ 11422 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 11423) ^ 5711 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 11423) ^ 2 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert11593 : Nat.Prime 11593 := by
  apply lucas_from_list (a:=5) [2, 2, 2, 3, 3, 7, 23] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert23, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (5 : ZMod 11593) ^ 11592 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 11593) ^ 5796 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 11593) ^ 5796 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 11593) ^ 5796 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 11593) ^ 3864 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 11593) ^ 3864 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 11593) ^ 1656 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 11593) ^ 504 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert12269 : Nat.Prime 12269 := by
  apply lucas_from_list (a:=2) [2, 2, 3067] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3067, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 12269) ^ 12268 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 12269) ^ 6134 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 12269) ^ 6134 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 12269) ^ 4 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert13537 : Nat.Prime 13537 := by
  apply lucas_from_list (a:=7) [2, 2, 2, 2, 2, 3, 3, 47] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert47, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
  · change (7 : ZMod 13537) ^ 13536 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13537) ^ 6768 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13537) ^ 6768 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13537) ^ 6768 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13537) ^ 6768 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13537) ^ 6768 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13537) ^ 4512 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13537) ^ 4512 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13537) ^ 288 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert14083 : Nat.Prime 14083 := by
  apply lucas_from_list (a:=3) [2, 3, 2347] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert2347, List.forall_mem_nil _⟩⟩⟩
  · change (3 : ZMod 14083) ^ 14082 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 14083) ^ 7041 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 14083) ^ 4694 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 14083) ^ 6 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert15139 : Nat.Prime 15139 := by
  apply lucas_from_list (a:=2) [2, 3, 3, 29, 29] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert29, List.forall_mem_cons.mpr ⟨prime_cert29, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 15139) ^ 15138 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 15139) ^ 7569 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 15139) ^ 5046 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 15139) ^ 5046 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 15139) ^ 522 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 15139) ^ 522 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert17293 : Nat.Prime 17293 := by
  apply lucas_from_list (a:=7) [2, 2, 3, 11, 131] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert131, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (7 : ZMod 17293) ^ 17292 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 17293) ^ 8646 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 17293) ^ 8646 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 17293) ^ 5764 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 17293) ^ 1572 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 17293) ^ 132 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert20983 : Nat.Prime 20983 := by
  apply lucas_from_list (a:=3) [2, 3, 13, 269] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert269, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 20983) ^ 20982 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 20983) ^ 10491 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 20983) ^ 6994 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 20983) ^ 1614 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 20983) ^ 78 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert21529 : Nat.Prime 21529 := by
  apply lucas_from_list (a:=11) [2, 2, 2, 3, 3, 13, 23] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert23, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (11 : ZMod 21529) ^ 21528 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (11 : ZMod 21529) ^ 10764 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 21529) ^ 10764 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 21529) ^ 10764 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 21529) ^ 7176 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 21529) ^ 7176 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 21529) ^ 1656 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 21529) ^ 936 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert22093 : Nat.Prime 22093 := by
  apply lucas_from_list (a:=6) [2, 2, 3, 7, 263] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert263, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (6 : ZMod 22093) ^ 22092 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 22093) ^ 11046 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 22093) ^ 11046 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 22093) ^ 7364 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 22093) ^ 3156 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 22093) ^ 84 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert22741 : Nat.Prime 22741 := by
  apply lucas_from_list (a:=7) [2, 2, 3, 5, 379] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert379, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (7 : ZMod 22741) ^ 22740 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 22741) ^ 11370 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 22741) ^ 11370 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 22741) ^ 7580 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 22741) ^ 4548 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 22741) ^ 60 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert25121 : Nat.Prime 25121 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 2, 5, 157] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert157, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 25121) ^ 25120 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 25121) ^ 12560 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 25121) ^ 12560 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 25121) ^ 12560 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 25121) ^ 12560 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 25121) ^ 12560 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 25121) ^ 5024 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 25121) ^ 160 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert26417 : Nat.Prime 26417 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 13, 127] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert127, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 26417) ^ 26416 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 26417) ^ 13208 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 26417) ^ 13208 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 26417) ^ 13208 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 26417) ^ 13208 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 26417) ^ 2032 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 26417) ^ 208 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert26849 : Nat.Prime 26849 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 2, 839] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert839, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 26849) ^ 26848 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 26849) ^ 13424 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 26849) ^ 13424 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 26849) ^ 13424 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 26849) ^ 13424 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 26849) ^ 13424 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 26849) ^ 32 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert26881 : Nat.Prime 26881 := by
  apply lucas_from_list (a:=11) [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · change (11 : ZMod 26881) ^ 26880 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (11 : ZMod 26881) ^ 13440 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 26881) ^ 13440 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 26881) ^ 13440 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 26881) ^ 13440 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 26881) ^ 13440 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 26881) ^ 13440 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 26881) ^ 13440 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 26881) ^ 13440 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 26881) ^ 8960 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 26881) ^ 5376 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 26881) ^ 3840 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert27953 : Nat.Prime 27953 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 1747] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert1747, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (3 : ZMod 27953) ^ 27952 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 27953) ^ 13976 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 27953) ^ 13976 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 27953) ^ 13976 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 27953) ^ 13976 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 27953) ^ 16 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert28603 : Nat.Prime 28603 := by
  apply lucas_from_list (a:=2) [2, 3, 3, 7, 227] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert227, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 28603) ^ 28602 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 28603) ^ 14301 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 28603) ^ 9534 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 28603) ^ 9534 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 28603) ^ 4086 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 28603) ^ 126 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert28753 : Nat.Prime 28753 := by
  apply lucas_from_list (a:=10) [2, 2, 2, 2, 3, 599] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert599, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (10 : ZMod 28753) ^ 28752 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (10 : ZMod 28753) ^ 14376 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 28753) ^ 14376 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 28753) ^ 14376 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 28753) ^ 14376 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 28753) ^ 9584 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 28753) ^ 48 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert29147 : Nat.Prime 29147 := by
  apply lucas_from_list (a:=2) [2, 13, 19, 59] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_cons.mpr ⟨prime_cert59, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 29147) ^ 29146 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 29147) ^ 14573 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 29147) ^ 2242 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 29147) ^ 1534 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 29147) ^ 494 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert30029 : Nat.Prime 30029 := by
  apply lucas_from_list (a:=2) [2, 2, 7507] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7507, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 30029) ^ 30028 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 30029) ^ 15014 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 30029) ^ 15014 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 30029) ^ 4 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert34231 : Nat.Prime 34231 := by
  apply lucas_from_list (a:=6) [2, 3, 5, 7, 163] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert163, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (6 : ZMod 34231) ^ 34230 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 34231) ^ 17115 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 34231) ^ 11410 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 34231) ^ 6846 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 34231) ^ 4890 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 34231) ^ 210 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert35317 : Nat.Prime 35317 := by
  apply lucas_from_list (a:=5) [2, 2, 3, 3, 3, 3, 109] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert109, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (5 : ZMod 35317) ^ 35316 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 35317) ^ 17658 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 35317) ^ 17658 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 35317) ^ 11772 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 35317) ^ 11772 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 35317) ^ 11772 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 35317) ^ 11772 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 35317) ^ 324 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert38669 : Nat.Prime 38669 := by
  apply lucas_from_list (a:=2) [2, 2, 7, 1381] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert1381, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 38669) ^ 38668 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 38669) ^ 19334 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 38669) ^ 19334 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 38669) ^ 5524 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 38669) ^ 28 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert41161 : Nat.Prime 41161 := by
  apply lucas_from_list (a:=22) [2, 2, 2, 3, 5, 7, 7, 7] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
  · change (22 : ZMod 41161) ^ 41160 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (22 : ZMod 41161) ^ 20580 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (22 : ZMod 41161) ^ 20580 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (22 : ZMod 41161) ^ 20580 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (22 : ZMod 41161) ^ 13720 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (22 : ZMod 41161) ^ 8232 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (22 : ZMod 41161) ^ 5880 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (22 : ZMod 41161) ^ 5880 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (22 : ZMod 41161) ^ 5880 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert42131 : Nat.Prime 42131 := by
  apply lucas_from_list (a:=2) [2, 5, 11, 383] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert383, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 42131) ^ 42130 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 42131) ^ 21065 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 42131) ^ 8426 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 42131) ^ 3830 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 42131) ^ 110 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert46027 : Nat.Prime 46027 := by
  apply lucas_from_list (a:=2) [2, 3, 3, 2557] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert2557, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 46027) ^ 46026 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 46027) ^ 23013 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 46027) ^ 15342 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 46027) ^ 15342 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 46027) ^ 18 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert46727 : Nat.Prime 46727 := by
  apply lucas_from_list (a:=5) [2, 61, 383] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert61, List.forall_mem_cons.mpr ⟨prime_cert383, List.forall_mem_nil _⟩⟩⟩
  · change (5 : ZMod 46727) ^ 46726 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 46727) ^ 23363 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 46727) ^ 766 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 46727) ^ 122 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert51853 : Nat.Prime 51853 := by
  apply lucas_from_list (a:=11) [2, 2, 3, 29, 149] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert29, List.forall_mem_cons.mpr ⟨prime_cert149, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (11 : ZMod 51853) ^ 51852 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (11 : ZMod 51853) ^ 25926 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 51853) ^ 25926 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 51853) ^ 17284 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 51853) ^ 1788 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 51853) ^ 348 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert59197 : Nat.Prime 59197 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 4933] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert4933, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 59197) ^ 59196 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 59197) ^ 29598 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 59197) ^ 29598 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 59197) ^ 19732 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 59197) ^ 12 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert59951 : Nat.Prime 59951 := by
  apply lucas_from_list (a:=11) [2, 5, 5, 11, 109] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert109, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (11 : ZMod 59951) ^ 59950 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (11 : ZMod 59951) ^ 29975 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 59951) ^ 11990 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 59951) ^ 11990 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 59951) ^ 5450 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 59951) ^ 550 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert60611 : Nat.Prime 60611 := by
  apply lucas_from_list (a:=10) [2, 5, 11, 19, 29] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_cons.mpr ⟨prime_cert29, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (10 : ZMod 60611) ^ 60610 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (10 : ZMod 60611) ^ 30305 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 60611) ^ 12122 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 60611) ^ 5510 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 60611) ^ 3190 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 60611) ^ 2090 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert66683 : Nat.Prime 66683 := by
  apply lucas_from_list (a:=5) [2, 7, 11, 433] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert433, List.forall_mem_nil _⟩⟩⟩⟩
  · change (5 : ZMod 66683) ^ 66682 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 66683) ^ 33341 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 66683) ^ 9526 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 66683) ^ 6062 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 66683) ^ 154 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert70573 : Nat.Prime 70573 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 5881] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5881, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 70573) ^ 70572 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 70573) ^ 35286 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 70573) ^ 35286 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 70573) ^ 23524 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 70573) ^ 12 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert70937 : Nat.Prime 70937 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 8867] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert8867, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 70937) ^ 70936 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 70937) ^ 35468 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 70937) ^ 35468 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 70937) ^ 35468 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 70937) ^ 8 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert75787 : Nat.Prime 75787 := by
  apply lucas_from_list (a:=5) [2, 3, 17, 743] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert17, List.forall_mem_cons.mpr ⟨prime_cert743, List.forall_mem_nil _⟩⟩⟩⟩
  · change (5 : ZMod 75787) ^ 75786 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 75787) ^ 37893 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 75787) ^ 25262 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 75787) ^ 4458 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 75787) ^ 102 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert82723 : Nat.Prime 82723 := by
  apply lucas_from_list (a:=2) [2, 3, 17, 811] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert17, List.forall_mem_cons.mpr ⟨prime_cert811, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 82723) ^ 82722 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 82723) ^ 41361 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 82723) ^ 27574 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 82723) ^ 4866 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 82723) ^ 102 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert87337 : Nat.Prime 87337 := by
  apply lucas_from_list (a:=5) [2, 2, 2, 3, 3, 1213] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert1213, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (5 : ZMod 87337) ^ 87336 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 87337) ^ 43668 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 87337) ^ 43668 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 87337) ^ 43668 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 87337) ^ 29112 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 87337) ^ 29112 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 87337) ^ 72 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert105229 : Nat.Prime 105229 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 3, 37, 79] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert37, List.forall_mem_cons.mpr ⟨prime_cert79, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 105229) ^ 105228 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 105229) ^ 52614 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 105229) ^ 52614 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 105229) ^ 35076 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 105229) ^ 35076 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 105229) ^ 2844 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 105229) ^ 1332 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert116437 : Nat.Prime 116437 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 31, 313] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert31, List.forall_mem_cons.mpr ⟨prime_cert313, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 116437) ^ 116436 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 116437) ^ 58218 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 116437) ^ 58218 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 116437) ^ 38812 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 116437) ^ 3756 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 116437) ^ 372 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert133387 : Nat.Prime 133387 := by
  apply lucas_from_list (a:=2) [2, 3, 11, 43, 47] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert43, List.forall_mem_cons.mpr ⟨prime_cert47, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 133387) ^ 133386 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 133387) ^ 66693 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 133387) ^ 44462 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 133387) ^ 12126 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 133387) ^ 3102 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 133387) ^ 2838 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert136447 : Nat.Prime 136447 := by
  apply lucas_from_list (a:=3) [2, 3, 22741] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert22741, List.forall_mem_nil _⟩⟩⟩
  · change (3 : ZMod 136447) ^ 136446 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 136447) ^ 68223 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 136447) ^ 45482 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 136447) ^ 6 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert140831 : Nat.Prime 140831 := by
  apply lucas_from_list (a:=11) [2, 5, 14083] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert14083, List.forall_mem_nil _⟩⟩⟩
  · change (11 : ZMod 140831) ^ 140830 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (11 : ZMod 140831) ^ 70415 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 140831) ^ 28166 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 140831) ^ 10 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert141269 : Nat.Prime 141269 := by
  apply lucas_from_list (a:=2) [2, 2, 35317] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert35317, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 141269) ^ 141268 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 141269) ^ 70634 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 141269) ^ 70634 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 141269) ^ 4 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert163997 : Nat.Prime 163997 := by
  apply lucas_from_list (a:=5) [2, 2, 7, 5857] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert5857, List.forall_mem_nil _⟩⟩⟩⟩
  · change (5 : ZMod 163997) ^ 163996 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 163997) ^ 81998 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 163997) ^ 81998 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 163997) ^ 23428 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 163997) ^ 28 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert172519 : Nat.Prime 172519 := by
  apply lucas_from_list (a:=3) [2, 3, 28753] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert28753, List.forall_mem_nil _⟩⟩⟩
  · change (3 : ZMod 172519) ^ 172518 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 172519) ^ 86259 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 172519) ^ 57506 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 172519) ^ 6 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert207517 : Nat.Prime 207517 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 17293] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert17293, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 207517) ^ 207516 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 207517) ^ 103758 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 207517) ^ 103758 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 207517) ^ 69172 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 207517) ^ 12 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert228737 : Nat.Prime 228737 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 2, 2, 2, 1787] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert1787, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 228737) ^ 228736 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 228737) ^ 114368 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 228737) ^ 114368 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 228737) ^ 114368 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 228737) ^ 114368 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 228737) ^ 114368 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 228737) ^ 114368 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 228737) ^ 114368 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 228737) ^ 128 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert230273 : Nat.Prime 230273 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 2, 2, 2, 7, 257] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert257, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 230273) ^ 230272 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 230273) ^ 115136 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 230273) ^ 115136 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 230273) ^ 115136 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 230273) ^ 115136 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 230273) ^ 115136 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 230273) ^ 115136 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 230273) ^ 115136 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 230273) ^ 32896 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 230273) ^ 896 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert265739 : Nat.Prime 265739 := by
  apply lucas_from_list (a:=2) [2, 11, 47, 257] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert47, List.forall_mem_cons.mpr ⟨prime_cert257, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 265739) ^ 265738 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 265739) ^ 132869 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 265739) ^ 24158 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 265739) ^ 5654 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 265739) ^ 1034 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert303049 : Nat.Prime 303049 := by
  apply lucas_from_list (a:=11) [2, 2, 2, 3, 3, 3, 23, 61] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert23, List.forall_mem_cons.mpr ⟨prime_cert61, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
  · change (11 : ZMod 303049) ^ 303048 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (11 : ZMod 303049) ^ 151524 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 303049) ^ 151524 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 303049) ^ 151524 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 303049) ^ 101016 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 303049) ^ 101016 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 303049) ^ 101016 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 303049) ^ 13176 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 303049) ^ 4968 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert321961 : Nat.Prime 321961 := by
  apply lucas_from_list (a:=7) [2, 2, 2, 3, 5, 2683] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert2683, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (7 : ZMod 321961) ^ 321960 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 321961) ^ 160980 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 321961) ^ 160980 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 321961) ^ 160980 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 321961) ^ 107320 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 321961) ^ 64392 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 321961) ^ 120 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert326257 : Nat.Prime 326257 := by
  apply lucas_from_list (a:=15) [2, 2, 2, 2, 3, 7, 971] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert971, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (15 : ZMod 326257) ^ 326256 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (15 : ZMod 326257) ^ 163128 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (15 : ZMod 326257) ^ 163128 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (15 : ZMod 326257) ^ 163128 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (15 : ZMod 326257) ^ 163128 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (15 : ZMod 326257) ^ 108752 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (15 : ZMod 326257) ^ 46608 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (15 : ZMod 326257) ^ 336 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert347981 : Nat.Prime 347981 := by
  apply lucas_from_list (a:=11) [2, 2, 5, 127, 137] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert127, List.forall_mem_cons.mpr ⟨prime_cert137, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (11 : ZMod 347981) ^ 347980 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (11 : ZMod 347981) ^ 173990 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 347981) ^ 173990 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 347981) ^ 69596 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 347981) ^ 2740 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 347981) ^ 2540 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert367687 : Nat.Prime 367687 := by
  apply lucas_from_list (a:=3) [2, 3, 3, 3, 11, 619] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert619, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 367687) ^ 367686 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 367687) ^ 183843 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 367687) ^ 122562 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 367687) ^ 122562 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 367687) ^ 122562 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 367687) ^ 33426 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 367687) ^ 594 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert423439 : Nat.Prime 423439 := by
  apply lucas_from_list (a:=6) [2, 3, 70573] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert70573, List.forall_mem_nil _⟩⟩⟩
  · change (6 : ZMod 423439) ^ 423438 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 423439) ^ 211719 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 423439) ^ 141146 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 423439) ^ 6 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert450451 : Nat.Prime 450451 := by
  apply lucas_from_list (a:=2) [2, 3, 3, 5, 5, 7, 11, 13] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 450451) ^ 450450 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 450451) ^ 225225 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 450451) ^ 150150 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 450451) ^ 150150 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 450451) ^ 90090 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 450451) ^ 90090 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 450451) ^ 64350 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 450451) ^ 40950 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 450451) ^ 34650 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert454723 : Nat.Prime 454723 := by
  apply lucas_from_list (a:=5) [2, 3, 75787] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert75787, List.forall_mem_nil _⟩⟩⟩
  · change (5 : ZMod 454723) ^ 454722 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 454723) ^ 227361 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 454723) ^ 151574 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 454723) ^ 6 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert598841 : Nat.Prime 598841 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 5, 11, 1361] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert1361, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 598841) ^ 598840 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 598841) ^ 299420 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 598841) ^ 299420 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 598841) ^ 299420 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 598841) ^ 119768 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 598841) ^ 54440 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 598841) ^ 440 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert629491 : Nat.Prime 629491 := by
  apply lucas_from_list (a:=2) [2, 3, 5, 20983] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert20983, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 629491) ^ 629490 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 629491) ^ 314745 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 629491) ^ 209830 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 629491) ^ 125898 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 629491) ^ 30 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert676421 : Nat.Prime 676421 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 31, 1091] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert31, List.forall_mem_cons.mpr ⟨prime_cert1091, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 676421) ^ 676420 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 676421) ^ 338210 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 676421) ^ 338210 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 676421) ^ 135284 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 676421) ^ 21820 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 676421) ^ 620 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert687901 : Nat.Prime 687901 := by
  apply lucas_from_list (a:=6) [2, 2, 3, 5, 5, 2293] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert2293, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (6 : ZMod 687901) ^ 687900 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 687901) ^ 343950 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 687901) ^ 343950 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 687901) ^ 229300 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 687901) ^ 137580 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 687901) ^ 137580 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 687901) ^ 300 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert703763 : Nat.Prime 703763 := by
  apply lucas_from_list (a:=2) [2, 31, 11351] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert31, List.forall_mem_cons.mpr ⟨prime_cert11351, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 703763) ^ 703762 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 703763) ^ 351881 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 703763) ^ 22702 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 703763) ^ 62 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert740533 : Nat.Prime 740533 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 13, 47, 101] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert47, List.forall_mem_cons.mpr ⟨prime_cert101, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 740533) ^ 740532 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 740533) ^ 370266 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 740533) ^ 370266 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 740533) ^ 246844 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 740533) ^ 56964 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 740533) ^ 15756 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 740533) ^ 7332 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert787447 : Nat.Prime 787447 := by
  apply lucas_from_list (a:=3) [2, 3, 3, 11, 41, 97] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert41, List.forall_mem_cons.mpr ⟨prime_cert97, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 787447) ^ 787446 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 787447) ^ 393723 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 787447) ^ 262482 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 787447) ^ 262482 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 787447) ^ 71586 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 787447) ^ 19206 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 787447) ^ 8118 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert876817 : Nat.Prime 876817 := by
  apply lucas_from_list (a:=5) [2, 2, 2, 2, 3, 3, 6089] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert6089, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (5 : ZMod 876817) ^ 876816 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 876817) ^ 438408 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 876817) ^ 438408 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 876817) ^ 438408 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 876817) ^ 438408 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 876817) ^ 292272 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 876817) ^ 292272 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 876817) ^ 144 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert954599 : Nat.Prime 954599 := by
  apply lucas_from_list (a:=7) [2, 19, 25121] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_cons.mpr ⟨prime_cert25121, List.forall_mem_nil _⟩⟩⟩
  · change (7 : ZMod 954599) ^ 954598 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 954599) ^ 477299 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 954599) ^ 50242 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 954599) ^ 38 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1160749 : Nat.Prime 1160749 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 3, 19, 1697] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_cons.mpr ⟨prime_cert1697, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 1160749) ^ 1160748 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1160749) ^ 580374 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1160749) ^ 580374 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1160749) ^ 386916 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1160749) ^ 386916 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1160749) ^ 61092 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1160749) ^ 684 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1283753 : Nat.Prime 1283753 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 37, 4337] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert37, List.forall_mem_cons.mpr ⟨prime_cert4337, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (3 : ZMod 1283753) ^ 1283752 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1283753) ^ 641876 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1283753) ^ 641876 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1283753) ^ 641876 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1283753) ^ 34696 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1283753) ^ 296 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2206123 : Nat.Prime 2206123 := by
  apply lucas_from_list (a:=2) [2, 3, 367687] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert367687, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 2206123) ^ 2206122 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2206123) ^ 1103061 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2206123) ^ 735374 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2206123) ^ 6 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2336993 : Nat.Prime 2336993 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 2, 7, 10433] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert10433, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 2336993) ^ 2336992 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2336993) ^ 1168496 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2336993) ^ 1168496 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2336993) ^ 1168496 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2336993) ^ 1168496 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2336993) ^ 1168496 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2336993) ^ 333856 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2336993) ^ 224 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2682037 : Nat.Prime 2682037 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 3, 7, 29, 367] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert29, List.forall_mem_cons.mpr ⟨prime_cert367, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 2682037) ^ 2682036 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2682037) ^ 1341018 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2682037) ^ 1341018 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2682037) ^ 894012 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2682037) ^ 894012 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2682037) ^ 383148 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2682037) ^ 92484 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 2682037) ^ 7308 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert4535159 : Nat.Prime 4535159 := by
  apply lucas_from_list (a:=13) [2, 17, 133387] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert17, List.forall_mem_cons.mpr ⟨prime_cert133387, List.forall_mem_nil _⟩⟩⟩
  · change (13 : ZMod 4535159) ^ 4535158 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (13 : ZMod 4535159) ^ 2267579 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 4535159) ^ 266774 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 4535159) ^ 34 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert4642997 : Nat.Prime 4642997 := by
  apply lucas_from_list (a:=2) [2, 2, 1160749] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert1160749, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 4642997) ^ 4642996 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4642997) ^ 2321498 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4642997) ^ 2321498 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4642997) ^ 4 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert9055159 : Nat.Prime 9055159 := by
  apply lucas_from_list (a:=3) [2, 3, 7, 37, 5827] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert37, List.forall_mem_cons.mpr ⟨prime_cert5827, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (3 : ZMod 9055159) ^ 9055158 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 9055159) ^ 4527579 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 9055159) ^ 3018386 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 9055159) ^ 1293594 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 9055159) ^ 244734 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 9055159) ^ 1554 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert11072701 : Nat.Prime 11072701 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 3, 3, 3, 5, 5, 1367] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert1367, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 11072701) ^ 11072700 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 11072701) ^ 5536350 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 11072701) ^ 5536350 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 11072701) ^ 3690900 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 11072701) ^ 3690900 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 11072701) ^ 3690900 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 11072701) ^ 3690900 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 11072701) ^ 2214540 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 11072701) ^ 2214540 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 11072701) ^ 8100 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert13458889 : Nat.Prime 13458889 := by
  apply lucas_from_list (a:=7) [2, 2, 2, 3, 3, 107, 1747] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert107, List.forall_mem_cons.mpr ⟨prime_cert1747, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (7 : ZMod 13458889) ^ 13458888 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13458889) ^ 6729444 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13458889) ^ 6729444 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13458889) ^ 6729444 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13458889) ^ 4486296 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13458889) ^ 4486296 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13458889) ^ 125784 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 13458889) ^ 7704 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert13848803 : Nat.Prime 13848803 := by
  apply lucas_from_list (a:=2) [2, 11, 629491] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert629491, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 13848803) ^ 13848802 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 13848803) ^ 6924401 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 13848803) ^ 1258982 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 13848803) ^ 22 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert15405037 : Nat.Prime 15405037 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 1283753] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert1283753, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 15405037) ^ 15405036 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 15405037) ^ 7702518 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 15405037) ^ 7702518 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 15405037) ^ 5135012 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 15405037) ^ 12 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert15441781 : Nat.Prime 15441781 := by
  apply lucas_from_list (a:=10) [2, 2, 3, 5, 17, 15139] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert17, List.forall_mem_cons.mpr ⟨prime_cert15139, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (10 : ZMod 15441781) ^ 15441780 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (10 : ZMod 15441781) ^ 7720890 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 15441781) ^ 7720890 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 15441781) ^ 5147260 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 15441781) ^ 3088356 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 15441781) ^ 908340 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 15441781) ^ 1020 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert16074431 : Nat.Prime 16074431 := by
  apply lucas_from_list (a:=7) [2, 5, 31, 51853] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert31, List.forall_mem_cons.mpr ⟨prime_cert51853, List.forall_mem_nil _⟩⟩⟩⟩
  · change (7 : ZMod 16074431) ^ 16074430 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 16074431) ^ 8037215 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 16074431) ^ 3214886 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 16074431) ^ 518530 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 16074431) ^ 310 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert29360389 : Nat.Prime 29360389 := by
  apply lucas_from_list (a:=6) [2, 2, 3, 37, 89, 743] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert37, List.forall_mem_cons.mpr ⟨prime_cert89, List.forall_mem_cons.mpr ⟨prime_cert743, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (6 : ZMod 29360389) ^ 29360388 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 29360389) ^ 14680194 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 29360389) ^ 14680194 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 29360389) ^ 9786796 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 29360389) ^ 793524 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 29360389) ^ 329892 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 29360389) ^ 39516 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert35221517 : Nat.Prime 35221517 := by
  apply lucas_from_list (a:=2) [2, 2, 11, 19, 42131] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_cons.mpr ⟨prime_cert42131, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 35221517) ^ 35221516 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 35221517) ^ 17610758 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 35221517) ^ 17610758 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 35221517) ^ 3201956 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 35221517) ^ 1853764 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 35221517) ^ 836 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert42230501 : Nat.Prime 42230501 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 5, 5, 13, 73, 89] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert73, List.forall_mem_cons.mpr ⟨prime_cert89, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 42230501) ^ 42230500 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 42230501) ^ 21115250 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 42230501) ^ 21115250 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 42230501) ^ 8446100 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 42230501) ^ 8446100 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 42230501) ^ 8446100 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 42230501) ^ 3248500 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 42230501) ^ 578500 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 42230501) ^ 474500 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert53835557 : Nat.Prime 53835557 := by
  apply lucas_from_list (a:=2) [2, 2, 13458889] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert13458889, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 53835557) ^ 53835556 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 53835557) ^ 26917778 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 53835557) ^ 26917778 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 53835557) ^ 4 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert59799107 : Nat.Prime 59799107 := by
  apply lucas_from_list (a:=2) [2, 2437, 12269] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2437, List.forall_mem_cons.mpr ⟨prime_cert12269, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 59799107) ^ 59799106 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 59799107) ^ 29899553 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 59799107) ^ 24538 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 59799107) ^ 4874 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert81894851 : Nat.Prime 81894851 := by
  apply lucas_from_list (a:=2) [2, 5, 5, 151, 10847] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert151, List.forall_mem_cons.mpr ⟨prime_cert10847, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 81894851) ^ 81894850 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 81894851) ^ 40947425 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 81894851) ^ 16378970 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 81894851) ^ 16378970 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 81894851) ^ 542350 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 81894851) ^ 7550 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert85738903 : Nat.Prime 85738903 := by
  apply lucas_from_list (a:=3) [2, 3, 1901, 7517] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert1901, List.forall_mem_cons.mpr ⟨prime_cert7517, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 85738903) ^ 85738902 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 85738903) ^ 42869451 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 85738903) ^ 28579634 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 85738903) ^ 45102 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 85738903) ^ 11406 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert87394343 : Nat.Prime 87394343 := by
  apply lucas_from_list (a:=7) [2, 7, 7, 7, 23, 29, 191] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert23, List.forall_mem_cons.mpr ⟨prime_cert29, List.forall_mem_cons.mpr ⟨prime_cert191, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (7 : ZMod 87394343) ^ 87394342 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 87394343) ^ 43697171 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 87394343) ^ 12484906 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 87394343) ^ 12484906 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 87394343) ^ 12484906 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 87394343) ^ 3799754 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 87394343) ^ 3013598 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 87394343) ^ 457562 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert92650687 : Nat.Prime 92650687 := by
  apply lucas_from_list (a:=17) [2, 3, 15441781] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert15441781, List.forall_mem_nil _⟩⟩⟩
  · change (17 : ZMod 92650687) ^ 92650686 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (17 : ZMod 92650687) ^ 46325343 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (17 : ZMod 92650687) ^ 30883562 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (17 : ZMod 92650687) ^ 6 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert146827781 : Nat.Prime 146827781 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 11, 31, 21529] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert31, List.forall_mem_cons.mpr ⟨prime_cert21529, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 146827781) ^ 146827780 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 146827781) ^ 73413890 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 146827781) ^ 73413890 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 146827781) ^ 29365556 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 146827781) ^ 13347980 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 146827781) ^ 4736380 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 146827781) ^ 6820 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert154050371 : Nat.Prime 154050371 := by
  apply lucas_from_list (a:=10) [2, 5, 15405037] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert15405037, List.forall_mem_nil _⟩⟩⟩
  · change (10 : ZMod 154050371) ^ 154050370 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (10 : ZMod 154050371) ^ 77025185 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 154050371) ^ 30810074 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 154050371) ^ 10 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert180962261 : Nat.Prime 180962261 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 337, 26849] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert337, List.forall_mem_cons.mpr ⟨prime_cert26849, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 180962261) ^ 180962260 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 180962261) ^ 90481130 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 180962261) ^ 90481130 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 180962261) ^ 36192452 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 180962261) ^ 536980 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 180962261) ^ 6740 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert222535301 : Nat.Prime 222535301 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 5, 13, 71, 2411] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert71, List.forall_mem_cons.mpr ⟨prime_cert2411, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 222535301) ^ 222535300 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 222535301) ^ 111267650 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 222535301) ^ 111267650 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 222535301) ^ 44507060 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 222535301) ^ 44507060 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 222535301) ^ 17118100 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 222535301) ^ 3134300 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 222535301) ^ 92300 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert289813429 : Nat.Prime 289813429 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 3, 59, 136447] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert59, List.forall_mem_cons.mpr ⟨prime_cert136447, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 289813429) ^ 289813428 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 289813429) ^ 144906714 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 289813429) ^ 144906714 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 289813429) ^ 96604476 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 289813429) ^ 96604476 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 289813429) ^ 4912092 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 289813429) ^ 2124 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert308243329 : Nat.Prime 308243329 := by
  apply lucas_from_list (a:=19) [2, 2, 2, 2, 2, 2, 2, 3, 617, 1301] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert617, List.forall_mem_cons.mpr ⟨prime_cert1301, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · change (19 : ZMod 308243329) ^ 308243328 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (19 : ZMod 308243329) ^ 154121664 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 308243329) ^ 154121664 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 308243329) ^ 154121664 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 308243329) ^ 154121664 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 308243329) ^ 154121664 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 308243329) ^ 154121664 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 308243329) ^ 154121664 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 308243329) ^ 102747776 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 308243329) ^ 499584 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (19 : ZMod 308243329) ^ 236928 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert396254083 : Nat.Prime 396254083 := by
  apply lucas_from_list (a:=2) [2, 3, 7, 7, 19, 70937] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_cons.mpr ⟨prime_cert70937, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 396254083) ^ 396254082 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 396254083) ^ 198127041 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 396254083) ^ 132084694 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 396254083) ^ 56607726 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 396254083) ^ 56607726 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 396254083) ^ 20855478 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 396254083) ^ 5586 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1143707681 : Nat.Prime 1143707681 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 2, 2, 5, 659, 10847] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert659, List.forall_mem_cons.mpr ⟨prime_cert10847, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 1143707681) ^ 1143707680 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1143707681) ^ 571853840 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1143707681) ^ 571853840 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1143707681) ^ 571853840 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1143707681) ^ 571853840 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1143707681) ^ 571853840 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1143707681) ^ 228741536 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1143707681) ^ 1735520 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1143707681) ^ 105440 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1232973317 : Nat.Prime 1232973317 := by
  apply lucas_from_list (a:=2) [2, 2, 308243329] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert308243329, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 1232973317) ^ 1232973316 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1232973317) ^ 616486658 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1232973317) ^ 616486658 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1232973317) ^ 4 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1503181961 : Nat.Prime 1503181961 := by
  apply lucas_from_list (a:=13) [2, 2, 2, 5, 7, 19, 43, 6571] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_cons.mpr ⟨prime_cert43, List.forall_mem_cons.mpr ⟨prime_cert6571, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
  · change (13 : ZMod 1503181961) ^ 1503181960 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1503181961) ^ 751590980 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1503181961) ^ 751590980 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1503181961) ^ 751590980 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1503181961) ^ 300636392 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1503181961) ^ 214740280 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1503181961) ^ 79114840 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1503181961) ^ 34957720 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 1503181961) ^ 228760 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1873195913 : Nat.Prime 1873195913 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 7, 7, 353, 13537] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert353, List.forall_mem_cons.mpr ⟨prime_cert13537, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 1873195913) ^ 1873195912 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1873195913) ^ 936597956 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1873195913) ^ 936597956 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1873195913) ^ 936597956 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1873195913) ^ 267599416 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1873195913) ^ 267599416 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1873195913) ^ 5306504 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 1873195913) ^ 138376 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert3437918863 : Nat.Prime 3437918863 := by
  apply lucas_from_list (a:=3) [2, 3, 7, 19, 37, 116437] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_cons.mpr ⟨prime_cert37, List.forall_mem_cons.mpr ⟨prime_cert116437, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 3437918863) ^ 3437918862 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3437918863) ^ 1718959431 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3437918863) ^ 1145972954 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3437918863) ^ 491131266 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3437918863) ^ 180943098 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3437918863) ^ 92916726 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3437918863) ^ 29526 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert5339109779 : Nat.Prime 5339109779 := by
  apply lucas_from_list (a:=2) [2, 230273, 11593] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert230273, List.forall_mem_cons.mpr ⟨prime_cert11593, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 5339109779) ^ 5339109778 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 5339109779) ^ 2669554889 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 5339109779) ^ 23186 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 5339109779) ^ 460546 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert6701284981 : Nat.Prime 6701284981 := by
  apply lucas_from_list (a:=10) [2, 2, 3, 3, 3, 5, 13, 954599] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert954599, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
  · change (10 : ZMod 6701284981) ^ 6701284980 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (10 : ZMod 6701284981) ^ 3350642490 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 6701284981) ^ 3350642490 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 6701284981) ^ 2233761660 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 6701284981) ^ 2233761660 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 6701284981) ^ 2233761660 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 6701284981) ^ 1340256996 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 6701284981) ^ 515483460 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (10 : ZMod 6701284981) ^ 7020 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert7609688771 : Nat.Prime 7609688771 := by
  apply lucas_from_list (a:=2) [2, 5, 9199, 82723] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert9199, List.forall_mem_cons.mpr ⟨prime_cert82723, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 7609688771) ^ 7609688770 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 7609688771) ^ 3804844385 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 7609688771) ^ 1521937754 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 7609688771) ^ 827230 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 7609688771) ^ 91990 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert13808181181 : Nat.Prime 13808181181 := by
  apply lucas_from_list (a:=6) [2, 2, 3, 5, 1109, 207517] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert1109, List.forall_mem_cons.mpr ⟨prime_cert207517, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (6 : ZMod 13808181181) ^ 13808181180 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 13808181181) ^ 6904090590 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 13808181181) ^ 6904090590 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 13808181181) ^ 4602727060 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 13808181181) ^ 2761636236 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 13808181181) ^ 12451020 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 13808181181) ^ 66540 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert14149661161 : Nat.Prime 14149661161 := by
  apply lucas_from_list (a:=7) [2, 2, 2, 3, 5, 719, 163997] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert719, List.forall_mem_cons.mpr ⟨prime_cert163997, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (7 : ZMod 14149661161) ^ 14149661160 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 14149661161) ^ 7074830580 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 14149661161) ^ 7074830580 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 14149661161) ^ 7074830580 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 14149661161) ^ 4716553720 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 14149661161) ^ 2829932232 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 14149661161) ^ 19679640 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 14149661161) ^ 86280 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert15219377543 : Nat.Prime 15219377543 := by
  apply lucas_from_list (a:=5) [2, 7609688771] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7609688771, List.forall_mem_nil _⟩⟩
  · change (5 : ZMod 15219377543) ^ 15219377542 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 15219377543) ^ 7609688771 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 15219377543) ^ 2 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert17416228873 : Nat.Prime 17416228873 := by
  apply lucas_from_list (a:=5) [2, 2, 2, 3, 7, 131, 179, 4421] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert131, List.forall_mem_cons.mpr ⟨prime_cert179, List.forall_mem_cons.mpr ⟨prime_cert4421, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
  · change (5 : ZMod 17416228873) ^ 17416228872 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 17416228873) ^ 8708114436 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 17416228873) ^ 8708114436 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 17416228873) ^ 8708114436 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 17416228873) ^ 5805409624 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 17416228873) ^ 2488032696 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 17416228873) ^ 132948312 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 17416228873) ^ 97297368 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 17416228873) ^ 3939432 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert19026377261 : Nat.Prime 19026377261 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 11, 67, 113, 11423] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert67, List.forall_mem_cons.mpr ⟨prime_cert113, List.forall_mem_cons.mpr ⟨prime_cert11423, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 19026377261) ^ 19026377260 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 19026377261) ^ 9513188630 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 19026377261) ^ 9513188630 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 19026377261) ^ 3805275452 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 19026377261) ^ 1729670660 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 19026377261) ^ 283975780 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 19026377261) ^ 168375020 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 19026377261) ^ 1665620 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert27600124633 : Nat.Prime 27600124633 := by
  apply lucas_from_list (a:=5) [2, 2, 2, 3, 127, 9055159] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert127, List.forall_mem_cons.mpr ⟨prime_cert9055159, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (5 : ZMod 27600124633) ^ 27600124632 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 27600124633) ^ 13800062316 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 27600124633) ^ 13800062316 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 27600124633) ^ 13800062316 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 27600124633) ^ 9200041544 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 27600124633) ^ 217323816 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 27600124633) ^ 3048 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert54730729297 : Nat.Prime 54730729297 := by
  apply lucas_from_list (a:=7) [2, 2, 2, 2, 3, 3, 3, 3, 42230501] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert42230501, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · change (7 : ZMod 54730729297) ^ 54730729296 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 54730729297) ^ 27365364648 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 54730729297) ^ 27365364648 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 54730729297) ^ 27365364648 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 54730729297) ^ 27365364648 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 54730729297) ^ 18243576432 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 54730729297) ^ 18243576432 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 54730729297) ^ 18243576432 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 54730729297) ^ 18243576432 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 54730729297) ^ 1296 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert69664915493 : Nat.Prime 69664915493 := by
  apply lucas_from_list (a:=2) [2, 2, 17416228873] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert17416228873, List.forall_mem_nil _⟩⟩⟩
  · change (2 : ZMod 69664915493) ^ 69664915492 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 69664915493) ^ 34832457746 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 69664915493) ^ 34832457746 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 69664915493) ^ 4 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert92608862041 : Nat.Prime 92608862041 := by
  apply lucas_from_list (a:=26) [2, 2, 2, 3, 3, 5, 17, 47, 321961] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert17, List.forall_mem_cons.mpr ⟨prime_cert47, List.forall_mem_cons.mpr ⟨prime_cert321961, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · change (26 : ZMod 92608862041) ^ 92608862040 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (26 : ZMod 92608862041) ^ 46304431020 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (26 : ZMod 92608862041) ^ 46304431020 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (26 : ZMod 92608862041) ^ 46304431020 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (26 : ZMod 92608862041) ^ 30869620680 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (26 : ZMod 92608862041) ^ 30869620680 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (26 : ZMod 92608862041) ^ 18521772408 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (26 : ZMod 92608862041) ^ 5447580120 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (26 : ZMod 92608862041) ^ 1970401320 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (26 : ZMod 92608862041) ^ 287640 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert106782195581 : Nat.Prime 106782195581 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 5339109779] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5339109779, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 106782195581) ^ 106782195580 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 106782195581) ^ 53391097790 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 106782195581) ^ 53391097790 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 106782195581) ^ 21356439116 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 106782195581) ^ 20 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert185647618603 : Nat.Prime 185647618603 := by
  apply lucas_from_list (a:=2) [2, 3, 3, 3, 3437918863] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3437918863, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 185647618603) ^ 185647618602 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 185647618603) ^ 92823809301 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 185647618603) ^ 61882539534 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 185647618603) ^ 61882539534 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 185647618603) ^ 61882539534 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 185647618603) ^ 54 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert200560490131 : Nat.Prime 200560490131 := by
  apply lucas_from_list (a:=34) [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert17, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_cons.mpr ⟨prime_cert23, List.forall_mem_cons.mpr ⟨prime_cert29, List.forall_mem_cons.mpr ⟨prime_cert31, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · change (34 : ZMod 200560490131) ^ 200560490130 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (34 : ZMod 200560490131) ^ 100280245065 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (34 : ZMod 200560490131) ^ 66853496710 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (34 : ZMod 200560490131) ^ 40112098026 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (34 : ZMod 200560490131) ^ 28651498590 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (34 : ZMod 200560490131) ^ 18232771830 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (34 : ZMod 200560490131) ^ 15427730010 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (34 : ZMod 200560490131) ^ 11797675890 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (34 : ZMod 200560490131) ^ 10555815270 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (34 : ZMod 200560490131) ^ 8720021310 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (34 : ZMod 200560490131) ^ 6915878970 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (34 : ZMod 200560490131) ^ 6469693230 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert260681003321 : Nat.Prime 260681003321 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 5, 823, 1013, 7817] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert823, List.forall_mem_cons.mpr ⟨prime_cert1013, List.forall_mem_cons.mpr ⟨prime_cert7817, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 260681003321) ^ 260681003320 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 260681003321) ^ 130340501660 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 260681003321) ^ 130340501660 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 260681003321) ^ 130340501660 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 260681003321) ^ 52136200664 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 260681003321) ^ 316744840 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 260681003321) ^ 257335640 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 260681003321) ^ 33347960 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1146665184811 : Nat.Prime 1146665184811 := by
  apply lucas_from_list (a:=2) [2, 3, 5, 31, 1232973317] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert31, List.forall_mem_cons.mpr ⟨prime_cert1232973317, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 1146665184811) ^ 1146665184810 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1146665184811) ^ 573332592405 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1146665184811) ^ 382221728270 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1146665184811) ^ 229333036962 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1146665184811) ^ 36989199510 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 1146665184811) ^ 930 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2892214489673 : Nat.Prime 2892214489673 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 193, 1873195913] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert193, List.forall_mem_cons.mpr ⟨prime_cert1873195913, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (3 : ZMod 2892214489673) ^ 2892214489672 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2892214489673) ^ 1446107244836 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2892214489673) ^ 1446107244836 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2892214489673) ^ 1446107244836 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2892214489673) ^ 14985567304 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2892214489673) ^ 1544 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert3663952901803 : Nat.Prime 3663952901803 := by
  apply lucas_from_list (a:=3) [2, 3, 3, 3, 3, 41, 67, 2531, 3253] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert41, List.forall_mem_cons.mpr ⟨prime_cert67, List.forall_mem_cons.mpr ⟨prime_cert2531, List.forall_mem_cons.mpr ⟨prime_cert3253, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 3663952901803) ^ 3663952901802 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3663952901803) ^ 1831976450901 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3663952901803) ^ 1221317633934 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3663952901803) ^ 1221317633934 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3663952901803) ^ 1221317633934 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3663952901803) ^ 1221317633934 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3663952901803) ^ 89364704922 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3663952901803) ^ 54685864206 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3663952901803) ^ 1447630542 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 3663952901803) ^ 1126330434 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert4896243013349 : Nat.Prime 4896243013349 := by
  apply lucas_from_list (a:=2) [2, 2, 4933, 59951, 4139] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert4933, List.forall_mem_cons.mpr ⟨prime_cert59951, List.forall_mem_cons.mpr ⟨prime_cert4139, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 4896243013349) ^ 4896243013348 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4896243013349) ^ 2448121506674 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4896243013349) ^ 2448121506674 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4896243013349) ^ 992548756 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4896243013349) ^ 81670748 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4896243013349) ^ 1182953132 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert9792486026699 : Nat.Prime 9792486026699 := by
  apply lucas_from_list (a:=2) [2, 4896243013349] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert4896243013349, List.forall_mem_nil _⟩⟩
  · change (2 : ZMod 9792486026699) ^ 9792486026698 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 9792486026699) ^ 4896243013349 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 9792486026699) ^ 2 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert18119091500633 : Nat.Prime 18119091500633 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 23, 127, 167, 4642997] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert23, List.forall_mem_cons.mpr ⟨prime_cert127, List.forall_mem_cons.mpr ⟨prime_cert167, List.forall_mem_cons.mpr ⟨prime_cert4642997, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 18119091500633) ^ 18119091500632 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 18119091500633) ^ 9059545750316 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 18119091500633) ^ 9059545750316 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 18119091500633) ^ 9059545750316 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 18119091500633) ^ 787786586984 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 18119091500633) ^ 142670011816 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 18119091500633) ^ 108497553896 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 18119091500633) ^ 3902456 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert18564761860301 : Nat.Prime 18564761860301 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 5, 185647618603] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert185647618603, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 18564761860301) ^ 18564761860300 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 18564761860301) ^ 9282380930150 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 18564761860301) ^ 9282380930150 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 18564761860301) ^ 3712952372060 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 18564761860301) ^ 3712952372060 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 18564761860301) ^ 100 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert21098028085469 : Nat.Prime 21098028085469 := by
  apply lucas_from_list (a:=2) [2, 2, 29147, 180962261] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert29147, List.forall_mem_cons.mpr ⟨prime_cert180962261, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 21098028085469) ^ 21098028085468 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 21098028085469) ^ 10549014042734 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 21098028085469) ^ 10549014042734 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 21098028085469) ^ 723849044 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 21098028085469) ^ 116588 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert38031282940901 : Nat.Prime 38031282940901 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 5, 1709, 222535301] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert1709, List.forall_mem_cons.mpr ⟨prime_cert222535301, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 38031282940901) ^ 38031282940900 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 38031282940901) ^ 19015641470450 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 38031282940901) ^ 19015641470450 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 38031282940901) ^ 7606256588180 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 38031282940901) ^ 7606256588180 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 38031282940901) ^ 22253530100 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 38031282940901) ^ 170900 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert74866755807733 : Nat.Prime 74866755807733 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 7, 7, 19, 6701284981] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_cons.mpr ⟨prime_cert6701284981, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 74866755807733) ^ 74866755807732 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 74866755807733) ^ 37433377903866 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 74866755807733) ^ 37433377903866 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 74866755807733) ^ 24955585269244 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 74866755807733) ^ 10695250829676 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 74866755807733) ^ 10695250829676 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 74866755807733) ^ 3940355568828 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 74866755807733) ^ 11172 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert78339888213593 : Nat.Prime 78339888213593 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 9792486026699] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert9792486026699, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 78339888213593) ^ 78339888213592 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 78339888213593) ^ 39169944106796 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 78339888213593) ^ 39169944106796 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 78339888213593) ^ 39169944106796 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 78339888213593) ^ 8 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert120409385898983 : Nat.Prime 120409385898983 := by
  apply lucas_from_list (a:=5) [2, 461, 59197, 2206123] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert461, List.forall_mem_cons.mpr ⟨prime_cert59197, List.forall_mem_cons.mpr ⟨prime_cert2206123, List.forall_mem_nil _⟩⟩⟩⟩
  · change (5 : ZMod 120409385898983) ^ 120409385898982 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 120409385898983) ^ 60204692949491 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 120409385898983) ^ 261191726462 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 120409385898983) ^ 2034045406 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 120409385898983) ^ 54579634 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert143581524529603 : Nat.Prime 143581524529603 := by
  apply lucas_from_list (a:=2) [2, 3, 1373, 41161, 423439] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert1373, List.forall_mem_cons.mpr ⟨prime_cert41161, List.forall_mem_cons.mpr ⟨prime_cert423439, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 143581524529603) ^ 143581524529602 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 143581524529603) ^ 71790762264801 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 143581524529603) ^ 47860508176534 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 143581524529603) ^ 104575036074 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 143581524529603) ^ 3488290482 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 143581524529603) ^ 339084318 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert304250263527209 : Nat.Prime 304250263527209 := by
  apply lucas_from_list (a:=3) [2, 2, 2, 38031282940901] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert38031282940901, List.forall_mem_nil _⟩⟩⟩⟩
  · change (3 : ZMod 304250263527209) ^ 304250263527208 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 304250263527209) ^ 152125131763604 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 304250263527209) ^ 152125131763604 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 304250263527209) ^ 152125131763604 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 304250263527209) ^ 8 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert346710928220677 : Nat.Prime 346710928220677 := by
  apply lucas_from_list (a:=5) [2, 2, 3, 3, 79, 26881, 4535159] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert79, List.forall_mem_cons.mpr ⟨prime_cert26881, List.forall_mem_cons.mpr ⟨prime_cert4535159, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (5 : ZMod 346710928220677) ^ 346710928220676 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 346710928220677) ^ 173355464110338 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 346710928220677) ^ 173355464110338 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 346710928220677) ^ 115570309406892 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 346710928220677) ^ 115570309406892 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 346710928220677) ^ 4388745926844 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 346710928220677) ^ 12897992196 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 346710928220677) ^ 76449564 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert637345002379871 : Nat.Prime 637345002379871 := by
  apply lucas_from_list (a:=11) [2, 5, 687901, 92650687] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert687901, List.forall_mem_cons.mpr ⟨prime_cert92650687, List.forall_mem_nil _⟩⟩⟩⟩
  · change (11 : ZMod 637345002379871) ^ 637345002379870 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (11 : ZMod 637345002379871) ^ 318672501189935 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 637345002379871) ^ 127469000475974 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 637345002379871) ^ 926506870 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 637345002379871) ^ 6879010 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2140320249725509 : Nat.Prime 2140320249725509 := by
  apply lucas_from_list (a:=6) [2, 2, 3, 3, 3, 17, 47, 109, 1319, 172519] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert17, List.forall_mem_cons.mpr ⟨prime_cert47, List.forall_mem_cons.mpr ⟨prime_cert109, List.forall_mem_cons.mpr ⟨prime_cert1319, List.forall_mem_cons.mpr ⟨prime_cert172519, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  · change (6 : ZMod 2140320249725509) ^ 2140320249725508 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2140320249725509) ^ 1070160124862754 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2140320249725509) ^ 1070160124862754 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2140320249725509) ^ 713440083241836 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2140320249725509) ^ 713440083241836 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2140320249725509) ^ 713440083241836 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2140320249725509) ^ 125901191160324 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2140320249725509) ^ 45538728717564 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2140320249725509) ^ 19635965593812 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2140320249725509) ^ 1622684040732 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 2140320249725509) ^ 12406287132 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert2619441889562419 : Nat.Prime 2619441889562419 := by
  apply lucas_from_list (a:=3) [2, 3, 79, 1231, 5701, 787447] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert79, List.forall_mem_cons.mpr ⟨prime_cert1231, List.forall_mem_cons.mpr ⟨prime_cert5701, List.forall_mem_cons.mpr ⟨prime_cert787447, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 2619441889562419) ^ 2619441889562418 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2619441889562419) ^ 1309720944781209 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2619441889562419) ^ 873147296520806 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2619441889562419) ^ 33157492272942 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2619441889562419) ^ 2127897554478 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2619441889562419) ^ 459470599818 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 2619441889562419) ^ 3326499294 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert17975352936245519 : Nat.Prime 17975352936245519 := by
  apply lucas_from_list (a:=11) [2, 11, 223, 3663952901803] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert223, List.forall_mem_cons.mpr ⟨prime_cert3663952901803, List.forall_mem_nil _⟩⟩⟩⟩
  · change (11 : ZMod 17975352936245519) ^ 17975352936245518 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (11 : ZMod 17975352936245519) ^ 8987676468122759 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 17975352936245519) ^ 1634122994204138 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 17975352936245519) ^ 80606963839666 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 17975352936245519) ^ 4906 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert23601730345676111 : Nat.Prime 23601730345676111 := by
  apply lucas_from_list (a:=13) [2, 5, 16074431, 146827781] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert16074431, List.forall_mem_cons.mpr ⟨prime_cert146827781, List.forall_mem_nil _⟩⟩⟩⟩
  · change (13 : ZMod 23601730345676111) ^ 23601730345676110 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (13 : ZMod 23601730345676111) ^ 11800865172838055 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 23601730345676111) ^ 4720346069135222 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 23601730345676111) ^ 1468277810 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 23601730345676111) ^ 160744310 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert45072420668688011 : Nat.Prime 45072420668688011 := by
  apply lucas_from_list (a:=6) [2, 5, 13, 346710928220677] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert13, List.forall_mem_cons.mpr ⟨prime_cert346710928220677, List.forall_mem_nil _⟩⟩⟩⟩
  · change (6 : ZMod 45072420668688011) ^ 45072420668688010 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 45072420668688011) ^ 22536210334344005 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 45072420668688011) ^ 9014484133737602 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 45072420668688011) ^ 3467109282206770 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 45072420668688011) ^ 130 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert96888414202798247 : Nat.Prime 96888414202798247 := by
  apply lucas_from_list (a:=5) [2, 7, 454723, 15219377543] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert454723, List.forall_mem_cons.mpr ⟨prime_cert15219377543, List.forall_mem_nil _⟩⟩⟩⟩
  · change (5 : ZMod 96888414202798247) ^ 96888414202798246 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 96888414202798247) ^ 48444207101399123 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 96888414202798247) ^ 13841202028971178 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 96888414202798247) ^ 213071285602 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 96888414202798247) ^ 6366122 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert29366851644838352357 : Nat.Prime 29366851644838352357 := by
  apply lucas_from_list (a:=2) [2, 2, 347981, 21098028085469] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert347981, List.forall_mem_cons.mpr ⟨prime_cert21098028085469, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 29366851644838352357) ^ 29366851644838352356 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 29366851644838352357) ^ 14683425822419176178 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 29366851644838352357) ^ 14683425822419176178 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 29366851644838352357) ^ 84392112341876 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 29366851644838352357) ^ 1391924 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert347370267227661001699 : Nat.Prime 347370267227661001699 := by
  apply lucas_from_list (a:=3) [2, 3, 11, 223, 23601730345676111] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert223, List.forall_mem_cons.mpr ⟨prime_cert23601730345676111, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (3 : ZMod 347370267227661001699) ^ 347370267227661001698 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 347370267227661001699) ^ 173685133613830500849 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 347370267227661001699) ^ 115790089075887000566 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 347370267227661001699) ^ 31579115202514636518 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 347370267227661001699) ^ 1557714202814623326 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 347370267227661001699) ^ 14718 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert525956867082542470777 : Nat.Prime 525956867082542470777 := by
  apply lucas_from_list (a:=7) [2, 2, 2, 3, 37, 4919, 120409385898983] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert37, List.forall_mem_cons.mpr ⟨prime_cert4919, List.forall_mem_cons.mpr ⟨prime_cert120409385898983, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (7 : ZMod 525956867082542470777) ^ 525956867082542470776 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 525956867082542470777) ^ 262978433541271235388 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 525956867082542470777) ^ 262978433541271235388 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 525956867082542470777) ^ 262978433541271235388 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 525956867082542470777) ^ 175318955694180823592 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 525956867082542470777) ^ 14215050461690337048 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 525956867082542470777) ^ 106923534678296904 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 525956867082542470777) ^ 4368072 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert4087579236069144692507 : Nat.Prime 4087579236069144692507 := by
  apply lucas_from_list (a:=2) [2, 7, 28603, 35221517, 289813429] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert28603, List.forall_mem_cons.mpr ⟨prime_cert35221517, List.forall_mem_cons.mpr ⟨prime_cert289813429, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (2 : ZMod 4087579236069144692507) ^ 4087579236069144692506 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4087579236069144692507) ^ 2043789618034572346253 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4087579236069144692507) ^ 583939890867020670358 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4087579236069144692507) ^ 142907360628925102 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4087579236069144692507) ^ 116053469135618 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4087579236069144692507) ^ 14104174710514 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert4507916250522667371853 : Nat.Prime 4507916250522667371853 := by
  apply lucas_from_list (a:=2) [2, 2, 3, 67, 14149661161, 396254083] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert67, List.forall_mem_cons.mpr ⟨prime_cert14149661161, List.forall_mem_cons.mpr ⟨prime_cert396254083, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 4507916250522667371853) ^ 4507916250522667371852 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4507916250522667371853) ^ 2253958125261333685926 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4507916250522667371853) ^ 2253958125261333685926 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4507916250522667371853) ^ 1502638750174222457284 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4507916250522667371853) ^ 67282332097353244356 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4507916250522667371853) ^ 318588282732 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 4507916250522667371853) ^ 11376327573444 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert5164580690485510422647 : Nat.Prime 5164580690485510422647 := by
  apply lucas_from_list (a:=5) [2, 7, 140831, 2619441889562419] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert140831, List.forall_mem_cons.mpr ⟨prime_cert2619441889562419, List.forall_mem_nil _⟩⟩⟩⟩
  · change (5 : ZMod 5164580690485510422647) ^ 5164580690485510422646 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (5 : ZMod 5164580690485510422647) ^ 2582290345242755211323 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 5164580690485510422647) ^ 737797241497930060378 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 5164580690485510422647) ^ 36672186453873866 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (5 : ZMod 5164580690485510422647) ^ 1971634 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert71237436024091007473549 : Nat.Prime 71237436024091007473549 := by
  apply lucas_from_list (a:=6) [2, 2, 3, 37, 2029, 740533, 106782195581] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert37, List.forall_mem_cons.mpr ⟨prime_cert2029, List.forall_mem_cons.mpr ⟨prime_cert740533, List.forall_mem_cons.mpr ⟨prime_cert106782195581, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · change (6 : ZMod 71237436024091007473549) ^ 71237436024091007473548 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 71237436024091007473549) ^ 35618718012045503736774 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 71237436024091007473549) ^ 35618718012045503736774 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 71237436024091007473549) ^ 23745812008030335824516 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 71237436024091007473549) ^ 1925336108759216418204 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 71237436024091007473549) ^ 35109628400241994812 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 71237436024091007473549) ^ 96197517226228956 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 71237436024091007473549) ^ 667128406908 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert16156160491570418147806951 : Nat.Prime 16156160491570418147806951 := by
  apply lucas_from_list (a:=3) [2, 3, 5, 5, 7, 7, 29360389, 74866755807733] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_cons.mpr ⟨prime_cert29360389, List.forall_mem_cons.mpr ⟨prime_cert74866755807733, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩
  · change (3 : ZMod 16156160491570418147806951) ^ 16156160491570418147806950 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (3 : ZMod 16156160491570418147806951) ^ 8078080245785209073903475 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 16156160491570418147806951) ^ 5385386830523472715935650 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 16156160491570418147806951) ^ 3231232098314083629561390 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 16156160491570418147806951) ^ 3231232098314083629561390 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 16156160491570418147806951) ^ 2308022927367202592543850 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 16156160491570418147806951) ^ 2308022927367202592543850 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 16156160491570418147806951) ^ 550270655186837550 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (3 : ZMod 16156160491570418147806951) ^ 215798859150 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert64225891884294373371806141 : Nat.Prime 64225891884294373371806141 := by
  apply lucas_from_list (a:=2) [2, 2, 5, 11, 9941, 29366851644838352357] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert9941, List.forall_mem_cons.mpr ⟨prime_cert29366851644838352357, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (2 : ZMod 64225891884294373371806141) ^ 64225891884294373371806140 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 64225891884294373371806141) ^ 32112945942147186685903070 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 64225891884294373371806141) ^ 32112945942147186685903070 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 64225891884294373371806141) ^ 12845178376858874674361228 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 64225891884294373371806141) ^ 5838717444026761215618740 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 64225891884294373371806141) ^ 6460707361864437518540 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 64225891884294373371806141) ^ 2187020 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert67992793012774152815161439 : Nat.Prime 67992793012774152815161439 := by
  apply lucas_from_list (a:=11) [2, 8317, 4087579236069144692507] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert8317, List.forall_mem_cons.mpr ⟨prime_cert4087579236069144692507, List.forall_mem_nil _⟩⟩⟩
  · change (11 : ZMod 67992793012774152815161439) ^ 67992793012774152815161438 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (11 : ZMod 67992793012774152815161439) ^ 33996396506387076407580719 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 67992793012774152815161439) ^ 8175158472138289385014 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (11 : ZMod 67992793012774152815161439) ^ 16634 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert72730720785932715377476303 : Nat.Prime 72730720785932715377476303 := by
  apply lucas_from_list (a:=6) [2, 3, 2689, 4507916250522667371853] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert2689, List.forall_mem_cons.mpr ⟨prime_cert4507916250522667371853, List.forall_mem_nil _⟩⟩⟩⟩
  · change (6 : ZMod 72730720785932715377476303) ^ 72730720785932715377476302 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (6 : ZMod 72730720785932715377476303) ^ 36365360392966357688738151 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 72730720785932715377476303) ^ 24243573595310905125825434 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 72730720785932715377476303) ^ 27047497503136004231118 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (6 : ZMod 72730720785932715377476303) ^ 16134 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert130126775077472920609013813 : Nat.Prime 130126775077472920609013813 := by
  apply lucas_from_list (a:=2) [2, 2, 6299, 5164580690485510422647] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert6299, List.forall_mem_cons.mpr ⟨prime_cert5164580690485510422647, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 130126775077472920609013813) ^ 130126775077472920609013812 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 130126775077472920609013813) ^ 65063387538736460304506906 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 130126775077472920609013813) ^ 65063387538736460304506906 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 130126775077472920609013813) ^ 20658322761942041690588 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 130126775077472920609013813) ^ 25196 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert1004988035964897329167431269 : Nat.Prime 1004988035964897329167431269 := by
  apply lucas_from_list (a:=7) [2, 2, 11, 47, 1399, 347370267227661001699] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert47, List.forall_mem_cons.mpr ⟨prime_cert1399, List.forall_mem_cons.mpr ⟨prime_cert347370267227661001699, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩
  · change (7 : ZMod 1004988035964897329167431269) ^ 1004988035964897329167431268 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (7 : ZMod 1004988035964897329167431269) ^ 502494017982448664583715634 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 1004988035964897329167431269) ^ 502494017982448664583715634 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 1004988035964897329167431269) ^ 91362548724081575378857388 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 1004988035964897329167431269) ^ 21382724169465900620583644 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 1004988035964897329167431269) ^ 718361712626802951513532 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (7 : ZMod 1004988035964897329167431269) ^ 2893132 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert34575048572282567142346657278943 : Nat.Prime 34575048572282567142346657278943 := by
  apply lucas_from_list (a:=13) [2, 3, 499, 18119091500633, 637345002379871] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_cons.mpr ⟨prime_cert499, List.forall_mem_cons.mpr ⟨prime_cert18119091500633, List.forall_mem_cons.mpr ⟨prime_cert637345002379871, List.forall_mem_nil _⟩⟩⟩⟩⟩
  · change (13 : ZMod 34575048572282567142346657278943) ^ 34575048572282567142346657278942 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (13 : ZMod 34575048572282567142346657278943) ^ 17287524286141283571173328639471 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 34575048572282567142346657278943) ^ 11525016190760855714115552426314 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 34575048572282567142346657278943) ^ 69288674493552238762217750058 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 34575048572282567142346657278943) ^ 1908210937125333774 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (13 : ZMod 34575048572282567142346657278943) ^ 54248559952895202 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩⟩

set_option maxRecDepth 20000 in
private theorem prime_cert23768741896345550770650537601358309 : Nat.Prime 23768741896345550770650537601358309 := by
  apply lucas_from_list (a:=2) [2, 2, 87394343, 67992793012774152815161439] (by decide +kernel)
  · exact List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert2, List.forall_mem_cons.mpr ⟨prime_cert87394343, List.forall_mem_cons.mpr ⟨prime_cert67992793012774152815161439, List.forall_mem_nil _⟩⟩⟩⟩
  · change (2 : ZMod 23768741896345550770650537601358309) ^ 23768741896345550770650537601358308 = 1
    reduce_mod_char
  · exact List.forall_mem_cons.mpr ⟨by change (2 : ZMod 23768741896345550770650537601358309) ^ 11884370948172775385325268800679154 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 23768741896345550770650537601358309) ^ 11884370948172775385325268800679154 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 23768741896345550770650537601358309) ^ 271971172051096611260645756 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_cons.mpr ⟨by change (2 : ZMod 23768741896345550770650537601358309) ^ 349577372 ≠ 1; reduce_mod_char <;> decide +kernel, List.forall_mem_nil _⟩⟩⟩⟩

private theorem lower2 : Squarefree (primorialThrough 2 - 1) := by
  have h : primorialThrough 2 - 1 = ([] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_nil _

private theorem upper2 : Squarefree (primorialThrough 2 + 1) := by
  have h : primorialThrough 2 + 1 = ([3] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert3, List.forall_mem_nil _⟩

private theorem lower3 : Squarefree (primorialThrough 3 - 1) := by
  have h : primorialThrough 3 - 1 = ([5] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert5, List.forall_mem_nil _⟩

private theorem upper3 : Squarefree (primorialThrough 3 + 1) := by
  have h : primorialThrough 3 + 1 = ([7] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert7, List.forall_mem_nil _⟩

private theorem lower5 : Squarefree (primorialThrough 5 - 1) := by
  have h : primorialThrough 5 - 1 = ([29] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert29, List.forall_mem_nil _⟩

private theorem upper5 : Squarefree (primorialThrough 5 + 1) := by
  have h : primorialThrough 5 + 1 = ([31] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert31, List.forall_mem_nil _⟩

private theorem lower7 : Squarefree (primorialThrough 7 - 1) := by
  have h : primorialThrough 7 - 1 = ([11, 19] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert11, List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_nil _⟩⟩

private theorem upper7 : Squarefree (primorialThrough 7 + 1) := by
  have h : primorialThrough 7 + 1 = ([211] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert211, List.forall_mem_nil _⟩

private theorem lower11 : Squarefree (primorialThrough 11 - 1) := by
  have h : primorialThrough 11 - 1 = ([2309] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert2309, List.forall_mem_nil _⟩

private theorem upper11 : Squarefree (primorialThrough 11 + 1) := by
  have h : primorialThrough 11 + 1 = ([2311] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert2311, List.forall_mem_nil _⟩

private theorem lower13 : Squarefree (primorialThrough 13 - 1) := by
  have h : primorialThrough 13 - 1 = ([30029] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert30029, List.forall_mem_nil _⟩

private theorem upper13 : Squarefree (primorialThrough 13 + 1) := by
  have h : primorialThrough 13 + 1 = ([59, 509] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert59, List.forall_mem_cons.mpr ⟨prime_cert509, List.forall_mem_nil _⟩⟩

private theorem lower17 : Squarefree (primorialThrough 17 - 1) := by
  have h : primorialThrough 17 - 1 = ([61, 8369] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert61, List.forall_mem_cons.mpr ⟨prime_cert8369, List.forall_mem_nil _⟩⟩

private theorem upper17 : Squarefree (primorialThrough 17 + 1) := by
  have h : primorialThrough 17 + 1 = ([19, 97, 277] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert19, List.forall_mem_cons.mpr ⟨prime_cert97, List.forall_mem_cons.mpr ⟨prime_cert277, List.forall_mem_nil _⟩⟩⟩

private theorem lower19 : Squarefree (primorialThrough 19 - 1) := by
  have h : primorialThrough 19 - 1 = ([53, 197, 929] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert53, List.forall_mem_cons.mpr ⟨prime_cert197, List.forall_mem_cons.mpr ⟨prime_cert929, List.forall_mem_nil _⟩⟩⟩

private theorem upper19 : Squarefree (primorialThrough 19 + 1) := by
  have h : primorialThrough 19 + 1 = ([347, 27953] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert347, List.forall_mem_cons.mpr ⟨prime_cert27953, List.forall_mem_nil _⟩⟩

private theorem lower23 : Squarefree (primorialThrough 23 - 1) := by
  have h : primorialThrough 23 - 1 = ([37, 131, 46027] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert37, List.forall_mem_cons.mpr ⟨prime_cert131, List.forall_mem_cons.mpr ⟨prime_cert46027, List.forall_mem_nil _⟩⟩⟩

private theorem upper23 : Squarefree (primorialThrough 23 + 1) := by
  have h : primorialThrough 23 + 1 = ([317, 703763] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert317, List.forall_mem_cons.mpr ⟨prime_cert703763, List.forall_mem_nil _⟩⟩

private theorem lower29 : Squarefree (primorialThrough 29 - 1) := by
  have h : primorialThrough 29 - 1 = ([79, 81894851] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert79, List.forall_mem_cons.mpr ⟨prime_cert81894851, List.forall_mem_nil _⟩⟩

private theorem upper29 : Squarefree (primorialThrough 29 + 1) := by
  have h : primorialThrough 29 + 1 = ([331, 571, 34231] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert331, List.forall_mem_cons.mpr ⟨prime_cert571, List.forall_mem_cons.mpr ⟨prime_cert34231, List.forall_mem_nil _⟩⟩⟩

private theorem lower31 : Squarefree (primorialThrough 31 - 1) := by
  have h : primorialThrough 31 - 1 = ([228737, 876817] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert228737, List.forall_mem_cons.mpr ⟨prime_cert876817, List.forall_mem_nil _⟩⟩

private theorem upper31 : Squarefree (primorialThrough 31 + 1) := by
  have h : primorialThrough 31 + 1 = ([200560490131] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert200560490131, List.forall_mem_nil _⟩

private theorem lower37 : Squarefree (primorialThrough 37 - 1) := by
  have h : primorialThrough 37 - 1 = ([229, 541, 1549, 38669] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert229, List.forall_mem_cons.mpr ⟨prime_cert541, List.forall_mem_cons.mpr ⟨prime_cert1549, List.forall_mem_cons.mpr ⟨prime_cert38669, List.forall_mem_nil _⟩⟩⟩⟩

private theorem upper37 : Squarefree (primorialThrough 37 + 1) := by
  have h : primorialThrough 37 + 1 = ([181, 60611, 676421] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert181, List.forall_mem_cons.mpr ⟨prime_cert60611, List.forall_mem_cons.mpr ⟨prime_cert676421, List.forall_mem_nil _⟩⟩⟩

private theorem lower41 : Squarefree (primorialThrough 41 - 1) := by
  have h : primorialThrough 41 - 1 = ([304250263527209] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert304250263527209, List.forall_mem_nil _⟩

private theorem upper41 : Squarefree (primorialThrough 41 + 1) := by
  have h : primorialThrough 41 + 1 = ([61, 450451, 11072701] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert61, List.forall_mem_cons.mpr ⟨prime_cert450451, List.forall_mem_cons.mpr ⟨prime_cert11072701, List.forall_mem_nil _⟩⟩⟩

private theorem lower43 : Squarefree (primorialThrough 43 - 1) := by
  have h : primorialThrough 43 - 1 = ([141269, 92608862041] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert141269, List.forall_mem_cons.mpr ⟨prime_cert92608862041, List.forall_mem_nil _⟩⟩

private theorem upper43 : Squarefree (primorialThrough 43 + 1) := by
  have h : primorialThrough 43 + 1 = ([167, 78339888213593] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert167, List.forall_mem_cons.mpr ⟨prime_cert78339888213593, List.forall_mem_nil _⟩⟩

private theorem lower47 : Squarefree (primorialThrough 47 - 1) := by
  have h : primorialThrough 47 - 1 = ([191, 59799107, 53835557] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert191, List.forall_mem_cons.mpr ⟨prime_cert59799107, List.forall_mem_cons.mpr ⟨prime_cert53835557, List.forall_mem_nil _⟩⟩⟩

private theorem upper47 : Squarefree (primorialThrough 47 + 1) := by
  have h : primorialThrough 47 + 1 = ([953, 46727, 13808181181] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert953, List.forall_mem_cons.mpr ⟨prime_cert46727, List.forall_mem_cons.mpr ⟨prime_cert13808181181, List.forall_mem_nil _⟩⟩⟩

private theorem lower53 : Squarefree (primorialThrough 53 - 1) := by
  have h : primorialThrough 53 - 1 = ([87337, 326257, 1143707681] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert87337, List.forall_mem_cons.mpr ⟨prime_cert326257, List.forall_mem_cons.mpr ⟨prime_cert1143707681, List.forall_mem_nil _⟩⟩⟩

private theorem upper53 : Squarefree (primorialThrough 53 + 1) := by
  have h : primorialThrough 53 + 1 = ([73, 139, 173, 18564761860301] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert73, List.forall_mem_cons.mpr ⟨prime_cert139, List.forall_mem_cons.mpr ⟨prime_cert173, List.forall_mem_cons.mpr ⟨prime_cert18564761860301, List.forall_mem_nil _⟩⟩⟩⟩

private theorem lower59 : Squarefree (primorialThrough 59 - 1) := by
  have h : primorialThrough 59 - 1 = ([69664915493, 27600124633] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert69664915493, List.forall_mem_cons.mpr ⟨prime_cert27600124633, List.forall_mem_nil _⟩⟩

private theorem upper59 : Squarefree (primorialThrough 59 + 1) := by
  have h : primorialThrough 59 + 1 = ([277, 3467, 105229, 19026377261] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert277, List.forall_mem_cons.mpr ⟨prime_cert3467, List.forall_mem_cons.mpr ⟨prime_cert105229, List.forall_mem_cons.mpr ⟨prime_cert19026377261, List.forall_mem_nil _⟩⟩⟩⟩

private theorem lower61 : Squarefree (primorialThrough 61 - 1) := by
  have h : primorialThrough 61 - 1 = ([1193, 85738903, 1146665184811] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert1193, List.forall_mem_cons.mpr ⟨prime_cert85738903, List.forall_mem_cons.mpr ⟨prime_cert1146665184811, List.forall_mem_nil _⟩⟩⟩

private theorem upper61 : Squarefree (primorialThrough 61 + 1) := by
  have h : primorialThrough 61 + 1 = ([223, 525956867082542470777] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert223, List.forall_mem_cons.mpr ⟨prime_cert525956867082542470777, List.forall_mem_nil _⟩⟩

private theorem lower67 : Squarefree (primorialThrough 67 - 1) := by
  have h : primorialThrough 67 - 1 = ([163, 2682037, 17975352936245519] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert163, List.forall_mem_cons.mpr ⟨prime_cert2682037, List.forall_mem_cons.mpr ⟨prime_cert17975352936245519, List.forall_mem_nil _⟩⟩⟩

private theorem upper67 : Squarefree (primorialThrough 67 + 1) := by
  have h : primorialThrough 67 + 1 = ([143581524529603, 54730729297] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert143581524529603, List.forall_mem_cons.mpr ⟨prime_cert54730729297, List.forall_mem_nil _⟩⟩

private theorem lower71 : Squarefree (primorialThrough 71 - 1) := by
  have h : primorialThrough 71 - 1 = ([260681003321, 2140320249725509] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert260681003321, List.forall_mem_cons.mpr ⟨prime_cert2140320249725509, List.forall_mem_nil _⟩⟩

private theorem upper71 : Squarefree (primorialThrough 71 + 1) := by
  have h : primorialThrough 71 + 1 = ([1063, 303049, 598841, 2892214489673] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert1063, List.forall_mem_cons.mpr ⟨prime_cert303049, List.forall_mem_cons.mpr ⟨prime_cert598841, List.forall_mem_cons.mpr ⟨prime_cert2892214489673, List.forall_mem_nil _⟩⟩⟩⟩

private theorem lower73 : Squarefree (primorialThrough 73 - 1) := by
  have h : primorialThrough 73 - 1 = ([313, 130126775077472920609013813] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert313, List.forall_mem_cons.mpr ⟨prime_cert130126775077472920609013813, List.forall_mem_nil _⟩⟩

private theorem upper73 : Squarefree (primorialThrough 73 + 1) := by
  have h : primorialThrough 73 + 1 = ([2521, 16156160491570418147806951] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert2521, List.forall_mem_cons.mpr ⟨prime_cert16156160491570418147806951, List.forall_mem_nil _⟩⟩

private theorem lower79 : Squarefree (primorialThrough 79 - 1) := by
  have h : primorialThrough 79 - 1 = ([163, 2843, 154050371, 45072420668688011] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert163, List.forall_mem_cons.mpr ⟨prime_cert2843, List.forall_mem_cons.mpr ⟨prime_cert154050371, List.forall_mem_cons.mpr ⟨prime_cert45072420668688011, List.forall_mem_nil _⟩⟩⟩⟩

private theorem upper79 : Squarefree (primorialThrough 79 + 1) := by
  have h : primorialThrough 79 + 1 = ([22093, 1503181961, 96888414202798247] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert22093, List.forall_mem_cons.mpr ⟨prime_cert1503181961, List.forall_mem_cons.mpr ⟨prime_cert96888414202798247, List.forall_mem_nil _⟩⟩⟩

private theorem lower83 : Squarefree (primorialThrough 83 - 1) := by
  have h : primorialThrough 83 - 1 = ([139, 26417, 72730720785932715377476303] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert139, List.forall_mem_cons.mpr ⟨prime_cert26417, List.forall_mem_cons.mpr ⟨prime_cert72730720785932715377476303, List.forall_mem_nil _⟩⟩⟩

private theorem upper83 : Squarefree (primorialThrough 83 + 1) := by
  have h : primorialThrough 83 + 1 = ([265739, 1004988035964897329167431269] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert265739, List.forall_mem_cons.mpr ⟨prime_cert1004988035964897329167431269, List.forall_mem_nil _⟩⟩

private theorem lower89 : Squarefree (primorialThrough 89 - 1) := by
  have h : primorialThrough 89 - 1 = ([23768741896345550770650537601358309] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert23768741896345550770650537601358309, List.forall_mem_nil _⟩

private theorem upper89 : Squarefree (primorialThrough 89 + 1) := by
  have h : primorialThrough 89 + 1 = ([131, 1039, 2719, 64225891884294373371806141] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert131, List.forall_mem_cons.mpr ⟨prime_cert1039, List.forall_mem_cons.mpr ⟨prime_cert2719, List.forall_mem_cons.mpr ⟨prime_cert64225891884294373371806141, List.forall_mem_nil _⟩⟩⟩⟩

private theorem lower97 : Squarefree (primorialThrough 97 - 1) := by
  have h : primorialThrough 97 - 1 = ([66683, 34575048572282567142346657278943] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert66683, List.forall_mem_cons.mpr ⟨prime_cert34575048572282567142346657278943, List.forall_mem_nil _⟩⟩

private theorem upper97 : Squarefree (primorialThrough 97 + 1) := by
  have h : primorialThrough 97 + 1 = ([2336993, 13848803, 71237436024091007473549] : List ℕ).prod := by decide +kernel
  rw [h]
  apply squarefree_prime_list _ (by decide +kernel)
  exact List.forall_mem_cons.mpr ⟨prime_cert2336993, List.forall_mem_cons.mpr ⟨prime_cert13848803, List.forall_mem_cons.mpr ⟨prime_cert71237436024091007473549, List.forall_mem_nil _⟩⟩⟩


private theorem small_primes (p : ℕ) (hp : p.Prime) (low : p ≤ 97) :
    Squarefree (primorialThrough p-1) ∧ Squarefree (primorialThrough p+1) := by
  have mem : p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by
    interval_cases p <;> first | decide | norm_num at hp
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · exact ⟨lower2,upper2⟩
  · exact ⟨lower3,upper3⟩
  · exact ⟨lower5,upper5⟩
  · exact ⟨lower7,upper7⟩
  · exact ⟨lower11,upper11⟩
  · exact ⟨lower13,upper13⟩
  · exact ⟨lower17,upper17⟩
  · exact ⟨lower19,upper19⟩
  · exact ⟨lower23,upper23⟩
  · exact ⟨lower29,upper29⟩
  · exact ⟨lower31,upper31⟩
  · exact ⟨lower37,upper37⟩
  · exact ⟨lower41,upper41⟩
  · exact ⟨lower43,upper43⟩
  · exact ⟨lower47,upper47⟩
  · exact ⟨lower53,upper53⟩
  · exact ⟨lower59,upper59⟩
  · exact ⟨lower61,upper61⟩
  · exact ⟨lower67,upper67⟩
  · exact ⟨lower71,upper71⟩
  · exact ⟨lower73,upper73⟩
  · exact ⟨lower79,upper79⟩
  · exact ⟨lower83,upper83⟩
  · exact ⟨lower89,upper89⟩
  · exact ⟨lower97,upper97⟩


private def moduli_group0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private def moduli_group1 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53]

private def moduli_group2 : List ℕ := [59, 61, 67, 71, 73, 79, 83, 89]

private def moduli_group3 : List ℕ := [97, 101, 103, 107, 109, 113, 127, 131]

private def moduli_group4 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 173]

private def moduli_group5 : List ℕ := [179, 181, 191, 193, 197, 199, 211, 223]

private def moduli_group6 : List ℕ := [227, 229, 233, 239, 241, 251, 257, 263]

private def moduli_group7 : List ℕ := [269, 271, 277, 281, 283, 293, 307, 311]

private def moduli_group8 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359]

private def moduli_group9 : List ℕ := [367, 373, 379, 383, 389, 397, 401, 409]

private def moduli_group10 : List ℕ := [419, 421, 431, 433, 439, 443, 449, 457]

private def moduli_group11 : List ℕ := [461, 463, 467, 479, 487, 491, 499, 503]

private def moduli_group12 : List ℕ := [509, 521]


private def storedPrimes : List ℕ := moduli_group0 ++ moduli_group1 ++ moduli_group2 ++ moduli_group3 ++ moduli_group4 ++ moduli_group5 ++ moduli_group6 ++ moduli_group7 ++ moduli_group8 ++ moduli_group9 ++ moduli_group10 ++ moduli_group11 ++ moduli_group12

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem exactPrimes : storedPrimes = prefixPrimes 522 := by
  decide +kernel

private theorem before_q (q : ℕ) (h : q ≤ 521) :
    storedPrimes.filter (fun p => decide (p < q)) = prefixPrimes q := by
  rw [exactPrimes]
  unfold prefixPrimes
  have size : q+(522-q)=522 := by omega
  rw [← size,List.range_add,List.filter_append,List.filter_append]
  have head : ((List.range q).filter (fun p => decide p.Prime)).filter
      (fun p => decide (p<q)) = (List.range q).filter (fun p => decide p.Prime) := by
    apply List.filter_eq_self.mpr
    intro p hp
    exact decide_eq_true (List.mem_range.mp (List.mem_filter.mp hp).1)
  have tail : (((List.range (522-q)).map (fun j => q+j)).filter
      (fun p => decide p.Prime)).filter (fun p => decide (p<q)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
    simp
  rw [head,tail,List.append_nil]

private def testedQ (q : ℕ) : Bool :=
  if 500<q then sieve (q*q) 1 (storedPrimes.filter (fun p => decide (p<q))) else true


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group0 : moduli_group0.all testedQ = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group1 : moduli_group1.all testedQ = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group2 : moduli_group2.all testedQ = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group3 : moduli_group3.all testedQ = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group4 : moduli_group4.all testedQ = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group5 : moduli_group5.all testedQ = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group6 : moduli_group6.all testedQ = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group7 : moduli_group7.all testedQ = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group8 : moduli_group8.all testedQ = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group9 : moduli_group9.all testedQ = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group10 : moduli_group10.all testedQ = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group11 : moduli_group11.all testedQ = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem checked_group12 : moduli_group12.all testedQ = true := by
  decide +kernel


private theorem all_tested : storedPrimes.all testedQ = true := by
  simp only [storedPrimes,List.all_append, checked_group0, checked_group1, checked_group2, checked_group3, checked_group4, checked_group5, checked_group6, checked_group7, checked_group8, checked_group9, checked_group10, checked_group11, checked_group12, Bool.and_self]

private theorem checked_prime {p q : ℕ} (hq : q.Prime) (lo : 500<q) (hi : q≤521)
    (hp : p.Prime) (small : p<q) :
    ¬ (q*q ∣ primorialThrough p-1) ∧ ¬ (q*q ∣ primorialThrough p+1) := by
  have member : q ∈ storedPrimes := by
    rw [exactPrimes]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true hq⟩
  have check := List.all_eq_true.mp all_tested q member
  unfold testedQ at check
  rw [if_pos lo,before_q q hi] at check
  exact no_square_from_sieve hq hp small check


end PrimorialSquareCertificate

namespace OMA.R_oeis_a007675_R2_H2_R1

open PrimorialSquareCertificate

/-- The minus branch beyond the checked ranges. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 521 < q → ∀ p : ℕ, p.Prime →
    97 < p → p < q → IsSquare (OMA.S_oeis_a007675.primorial p : ZMod q) →
    ¬ (q*q ∣ OMA.S_oeis_a007675.primorial p-1)

/-- The plus branch beyond the checked ranges. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 521 < q → ∀ p : ℕ, p.Prime →
    97 < p → p < q → IsSquare (-(OMA.S_oeis_a007675.primorial p : ZMod q)) →
    ¬ (q*q ∣ OMA.S_oeis_a007675.primorial p+1)

theorem main : H1 → H2 → OMA.R_oeis_a007675_R2.H2 := by
  intro minus plus q qPrime low p pPrime smaller
  by_cases qBound : q ≤ 521
  · exact checked_prime qPrime low qBound pPrime smaller
  · by_cases pBound : p ≤ 97
    · obtain ⟨minusSF,plusSF⟩ := small_primes p pPrime pBound
      exact ⟨Nat.squarefree_iff_prime_squarefree.mp minusSF q qPrime,
        Nat.squarefree_iff_prime_squarefree.mp plusSF q qPrime⟩
    · exact ⟨fun h => minus q qPrime (by omega) p pPrime (by omega) smaller (minus_squareclass h) h,
        fun h => plus q qPrime (by omega) p pPrime (by omega) smaller (plus_squareclass h) h⟩

end OMA.R_oeis_a007675_R2_H2_R1
