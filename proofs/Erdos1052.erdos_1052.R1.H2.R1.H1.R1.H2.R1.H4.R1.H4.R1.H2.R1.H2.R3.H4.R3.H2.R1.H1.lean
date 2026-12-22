import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R3_H2_R1
import Mathlib.NumberTheory.LucasPrimality

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R3.H2.R1.H1
-- Credit: @tharunekam

/-! Proof of 86 odd-cofactor obstructions for the repeated prime 53.
Each certified seed prime divides the unitary divisor sum for 53. Its successors
force either a square in one successor factor or a common divisor of two factors.
Both contradict the assumption that 53 is the only repeated odd prime.

The 72 archived certificates and the successor-path arguments are W154's.
The 14 additional certificates concern dyadic level 24. The modular-power and
Lucas arguments follow @OjusSinghal's earlier repeated-53 reduction. The balance
lemmas are from the canonical unitary-perfect root reduction. Related dyadic
obstructions were contributed by @perturbedmuffin, @proxical, @betaww and
@jerryttuyan. -/

namespace OMA.Repeated53OddTable

namespace Repeated53Levels

theorem powMod_eq (v b : ℕ) : ∀ (f e : ℕ), e < 16 ^ f →
    @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f e = b ^ e % v
  | 0, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
    change (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v b f (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1.Prime) → q ∣ (es.map (fun e => e.1 ^ e.2)).prod →
      ∃ e ∈ es, q = e.1
  | [], _, hd => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.ne_one
  | e :: t, hp, hd => by
    rw [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨e, List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq (hp e List.mem_cons_self)).mp (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨x, hx, rfl⟩ := prime_dvd_prod_pow hq t (fun a ha => hp a (List.mem_cons_of_mem _ ha)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

theorem prime_of_lucas (p g fuel : ℕ) (es : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hlt : p < 16 ^ fuel)
    (hfac : p - 1 = (es.map (fun e => e.1 ^ e.2)).prod)
    (hpr : ∀ e ∈ es, e.1.Prime)
    (hferm : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
      (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel (p - 1) = 1)
    (hord : es.all (fun e =>
      @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
        (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel ((p - 1) / e.1) != 1) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hcast : ∀ e : ℕ, (g : ZMod p) ^ e = 1 ↔ g ^ e % p = 1 := fun e => by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    change g ^ e % p = 1 % p ↔ g ^ e % p = 1
    rw [h1p]
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · rw [hcast, ← powMod_eq p g fuel (p - 1) (by omega)]
    exact hferm
  · intro q hq hqd
    rw [hfac] at hqd
    obtain ⟨e, he, rfl⟩ := prime_dvd_prod_pow hq es hpr hqd
    have hne := List.all_eq_true.mp hord e he
    rw [bne_iff_ne] at hne
    intro heq
    rw [hcast, ← powMod_eq p g fuel ((p - 1) / e.1) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at heq
    exact hne heq

theorem dvd_pow_add_one_of_powMod (b e q f : ℕ) (he : e < 16 ^ f) (hq : 1 ≤ q)
    (hmod : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % q)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % q) f e = q - 1) :
    q ∣ b ^ e + 1 := by
  rw [powMod_eq q b f e he] at hmod
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  rcases eq_or_lt_of_le hq with rfl | hgt
  · simp
  · rw [Nat.mod_eq_of_lt hgt, Nat.sub_add_cancel hq, Nat.mod_self]

end Repeated53Levels

namespace UnitaryOrdinaryPaths

theorem mem_pf {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩

theorem single_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq

theorem pair_dvd {n p q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have product := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
  rwa [Finset.prod_pair hne] at product

theorem odd_dvd {n x : ℕ} (cop : Nat.Coprime x 2) (hd : x ∣ 2*n) : x ∣ n :=
  cop.dvd_of_dvd_mul_left hd

def follows (good : List ℕ) (p finish : ℕ) : List ℕ → Bool
  | [] => decide (p = finish)
  | s :: rest => decide (s ∈ good ∧ s ∣ p + 1) && follows good s finish rest

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {good : List ℕ}
    (ordinary : ∀ p ∈ good, p.Prime ∧ p ≠ 2 ∧ ¬ p^2 ∣ n)

include h ordinary

private theorem simple {p : ℕ} (mem : p ∈ good) (pn : p ∣ n) : n.factorization p = 1 := by
  obtain ⟨prime, _, square⟩ := ordinary p mem
  have pos := (prime.dvd_iff_one_le_factorization h.2.ne').mp pn
  have small : ¬ 2 ≤ n.factorization p :=
    fun le => square ((prime.pow_dvd_iff_le_factorization h.2.ne').mpr le)
  omega

private theorem follow {p finish : ℕ} (xs : List ℕ) (start : p ∈ good) (pn : p ∣ n)
    (valid : follows good p finish xs = true) : finish ∈ good ∧ finish ∣ n := by
  induction xs generalizing p with
  | nil =>
    simp only [follows, decide_eq_true_eq] at valid
    subst finish
    exact ⟨start, pn⟩
  | cons s xs ih =>
    simp only [follows, Bool.and_eq_true_iff, decide_eq_true_eq] at valid
    obtain ⟨⟨mem, step⟩, rest⟩ := valid
    have form := single_dvd h (mem_pf h.2.ne' (ordinary p start).1 pn)
    rw [simple h ordinary start pn, pow_one, Nat.add_comm 1] at form
    obtain ⟨sp, s2, _⟩ := ordinary s mem
    exact ih (p := s) mem (odd_dvd ((Nat.coprime_primes sp Nat.prime_two).mpr s2)
      (step.trans form)) rest

omit h in
private theorem forbidden {r : ℕ} (mem : r ∈ good) (d : r^2 ∣ 2*n) : False := by
  obtain ⟨rp, r2, square⟩ := ordinary r mem
  exact square (odd_dvd (((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2) d)

omit ordinary in
/-- A prime factor of an odd-power divisor of the unitary sum divides the number. -/
theorem seed {b m q : ℕ} (bp : b.Prime) (bn : b ∣ n) (qp : q.Prime) (q2 : q ≠ 2)
    (level : n.factorization b % (2*m) = m) (root : q ∣ b^m+1) : q ∣ n := by
  let e := n.factorization b
  have he : e = m * (2*(e/(2*m))+1) := by
    have div := Nat.div_add_mod e (2*m)
    change e % (2*m) = m at level
    rw [level] at div
    calc e = 2*m*(e/(2*m))+m := div.symm
         _ = _ := by ring
  have odd : Odd (2*(e/(2*m))+1) := ⟨e/(2*m), rfl⟩
  have power := Odd.nat_add_dvd_pow_add_pow (b^m) 1 odd
  rw [one_pow, ← pow_mul, ← he] at power
  have form := single_dvd h (mem_pf h.2.ne' bp bn)
  exact odd_dvd ((Nat.coprime_primes qp Nat.prime_two).mpr q2)
    ((root.trans power).trans (by simpa only [Nat.add_comm 1] using form))

/-- A single terminal component supplies a square of a prime known to be simple. -/
theorem square {q p r : ℕ} (xs : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (qn : q ∣ n) (route : follows good q p xs = true) (divisor : r^2 ∣ p+1) : False := by
  obtain ⟨mem, pn⟩ := follow h ordinary xs qm qn route
  have form := single_dvd h (mem_pf h.2.ne' (ordinary p mem).1 pn)
  rw [simple h ordinary mem pn, pow_one, Nat.add_comm 1] at form
  exact forbidden ordinary rm (divisor.trans form)

/-- Two distinct terminal components supply the same prime known to be simple. -/
theorem collision {q p s r : ℕ} (xs ys : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (qn : q ∣ n) (left : follows good q p xs = true) (right : follows good q s ys = true)
    (distinct : p ≠ s) (dp : r ∣ p+1) (ds : r ∣ s+1) : False := by
  obtain ⟨mp,pn⟩ := follow h ordinary xs qm qn left
  obtain ⟨ms,sn⟩ := follow h ordinary ys qm qn right
  have form := pair_dvd h (mem_pf h.2.ne' (ordinary p mp).1 pn)
    (mem_pf h.2.ne' (ordinary s ms).1 sn) distinct
  rw [simple h ordinary mp pn, simple h ordinary ms sn, pow_one, pow_one] at form
  have both : r^2 ∣ (1+p)*(1+s) := by simpa only [sq, Nat.add_comm 1] using mul_dvd_mul dp ds
  exact forbidden ordinary rm (both.trans form)

end UnitaryOrdinaryPaths

namespace Unitary53OddPaths

abbrev follows := UnitaryOrdinaryPaths.follows

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    {good : List ℕ} (ordinary : ∀ p ∈ good, p.Prime ∧ p ≠ 2 ∧ p ≠ 53)

include unique ordinary

private theorem simple_vertices :
    ∀ p ∈ good, p.Prime ∧ p ≠ 2 ∧ ¬ p^2 ∣ n := by
  intro p hp
  obtain ⟨prime, p2, p53⟩ := ordinary p hp
  exact ⟨prime, p2, fun square => p53 ((unique p).mp ⟨prime, p2, square⟩)⟩

include h

private theorem seed {m q : ℕ} (qm : q ∈ good) (root : q ∣ 53^m+1)
    (level : n.factorization 53 % (2*m) = m) : q ∣ n := by
  have n53 : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  obtain ⟨qp, q2, _⟩ := ordinary q qm
  exact UnitaryOrdinaryPaths.seed h (by norm_num : Nat.Prime 53) n53 qp q2 level root

/-- One terminal component supplies a square of an ordinary odd prime. -/
theorem square_path {m q p r : ℕ} (xs : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (route : follows good q p xs = true) (square : r^2 ∣ p+1) (modular : q ∣ 53^m+1) :
    n.factorization 53 % (2*m) ≠ m := by
  intro level
  exact UnitaryOrdinaryPaths.square h (simple_vertices unique ordinary) xs qm rm
    (seed h unique ordinary qm modular level) route square

/-- Two different terminal components supply the same ordinary odd prime. -/
theorem meeting_paths {m q p s r : ℕ} (xs ys : List ℕ) (qm : q ∈ good) (rm : r ∈ good)
    (left : follows good q p xs = true) (right : follows good q s ys = true)
    (distinct : p ≠ s) (dp : r ∣ p+1) (ds : r ∣ s+1) (modular : q ∣ 53^m+1) :
    n.factorization 53 % (2*m) ≠ m := by
  intro level
  exact UnitaryOrdinaryPaths.collision h (simple_vertices unique ordinary) xs ys qm rm
    (seed h unique ordinary qm modular level) left right distinct dp ds

end Unitary53OddPaths

/- Odd-cofactor obstructions at dyadic level 18 of the exponent of 53. -/
namespace Unitary53OddLevel18

open Unitary53OddPaths

private theorem prime_805517 : Nat.Prime 805517 :=
  Repeated53Levels.prime_of_lucas 805517 2 5 [(2, 2), (277, 1), (727, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 277)
      · exact (by norm_num : Nat.Prime 727))
    (by decide +kernel) (by decide +kernel)

private theorem prime_7340033 : Nat.Prime 7340033 :=
  Repeated53Levels.prime_of_lucas 7340033 3 6 [(2, 20), (7, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_23068673 : Nat.Prime 23068673 :=
  Repeated53Levels.prime_of_lucas 23068673 3 7 [(2, 21), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_37224449 : Nat.Prime 37224449 :=
  Repeated53Levels.prime_of_lucas 37224449 3 7 [(2, 19), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_104857601 : Nat.Prime 104857601 :=
  Repeated53Levels.prime_of_lucas 104857601 3 7 [(2, 22), (5, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_136314881 : Nat.Prime 136314881 :=
  Repeated53Levels.prime_of_lucas 136314881 3 7 [(2, 21), (5, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_329777153 : Nat.Prime 329777153 :=
  Repeated53Levels.prime_of_lucas 329777153 5 8 [(2, 19), (17, 1), (37, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_391643137 : Nat.Prime 391643137 :=
  Repeated53Levels.prime_of_lucas 391643137 5 8 [(2, 19), (3, 2), (83, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 83))
    (by decide +kernel) (by decide +kernel)

private theorem prime_19477823489 : Nat.Prime 19477823489 :=
  Repeated53Levels.prime_of_lucas 19477823489 3 9 [(2, 19), (97, 1), (383, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 97)
      · exact (by norm_num : Nat.Prime 383))
    (by decide +kernel) (by decide +kernel)

private theorem prime_31491883009 : Nat.Prime 31491883009 :=
  Repeated53Levels.prime_of_lucas 31491883009 13 9 [(2, 20), (3, 2), (47, 1), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_146198757377 : Nat.Prime 146198757377 :=
  Repeated53Levels.prime_of_lucas 146198757377 3 10 [(2, 21), (7, 1), (23, 1), (433, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 433))
    (by decide +kernel) (by decide +kernel)

private theorem prime_161781645313 : Nat.Prime 161781645313 :=
  Repeated53Levels.prime_of_lucas 161781645313 5 10 [(2, 20), (3, 2), (7, 1), (31, 1), (79, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 7, 17, 79, 293, 677, 1291, 805517, 7340033, 23068673, 37224449, 104857601, 136314881, 329777153, 391643137, 19477823489, 31491883009, 146198757377, 161781645313]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 79), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 293), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 677), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1291), by decide, by decide⟩
  · exact ⟨prime_805517, by decide, by decide⟩
  · exact ⟨prime_7340033, by decide, by decide⟩
  · exact ⟨prime_23068673, by decide, by decide⟩
  · exact ⟨prime_37224449, by decide, by decide⟩
  · exact ⟨prime_104857601, by decide, by decide⟩
  · exact ⟨prime_136314881, by decide, by decide⟩
  · exact ⟨prime_329777153, by decide, by decide⟩
  · exact ⟨prime_391643137, by decide, by decide⟩
  · exact ⟨prime_19477823489, by decide, by decide⟩
  · exact ⟨prime_31491883009, by decide, by decide⟩
  · exact ⟨prime_146198757377, by decide, by decide⟩
  · exact ⟨prime_161781645313, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97] : List ℕ),
      n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply square_path h unique ordinary (q := 104857601) (p := 17) (r := 3)
      [1291, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*5) 104857601 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 7340033) (p := 7340033) (s := 677) (r := 3)
      [] [677] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*7) 7340033 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 23068673) (p := 23068673) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*11) 23068673 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 136314881) (p := 136314881) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*13) 136314881 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 329777153) (p := 329777153) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*17) 329777153 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 146198757377) (p := 146198757377) (s := 5) (r := 3)
      [] [79, 5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*23) 146198757377 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 31491883009) (p := 31491883009) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*47) 31491883009 6
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 37224449) (p := 37224449) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*71) 37224449 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 391643137) (p := 391643137) (r := 293)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*83) 391643137 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 161781645313) (p := 805517) (r := 3)
      [805517] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*93) 161781645313 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 19477823489) (p := 19477823489) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (262144*97) 19477823489 7
      (by norm_num) (by norm_num) (by decide +kernel)

end Unitary53OddLevel18

/- Odd-cofactor obstructions at dyadic level 24 of the exponent of 53. -/
namespace Unitary53OddLevel24

open Unitary53OddPaths

private theorem prime_73883 : Nat.Prime 73883 :=
  Repeated53Levels.prime_of_lucas 73883 2 5 [(2, 1), (17, 1), (41, 1), (53, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 53))
    (by decide +kernel) (by decide +kernel)

private theorem prime_113177 : Nat.Prime 113177 :=
  Repeated53Levels.prime_of_lucas 113177 3 5 [(2, 3), (7, 1), (43, 1), (47, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1297799 : Nat.Prime 1297799 :=
  Repeated53Levels.prime_of_lucas 1297799 19 6 [(2, 1), (23, 1), (89, 1), (317, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 89)
      · exact (by norm_num : Nat.Prime 317))
    (by decide +kernel) (by decide +kernel)

private theorem prime_40283 : Nat.Prime 40283 :=
  Repeated53Levels.prime_of_lucas 40283 2 4 [(2, 1), (11, 1), (1831, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 1831))
    (by decide +kernel) (by decide +kernel)

private theorem prime_80567 : Nat.Prime 80567 :=
  Repeated53Levels.prime_of_lucas 80567 5 5 [(2, 1), (40283, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_40283)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4511753 : Nat.Prime 4511753 :=
  Repeated53Levels.prime_of_lucas 4511753 3 6 [(2, 3), (7, 1), (80567, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_80567)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1108775861 : Nat.Prime 1108775861 :=
  Repeated53Levels.prime_of_lucas 1108775861 3 8 [(2, 2), (5, 1), (4231, 1), (13103, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 4231)
      · exact (by norm_num : Nat.Prime 13103))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2885681153 : Nat.Prime 2885681153 :=
  Repeated53Levels.prime_of_lucas 2885681153 3 8 [(2, 26), (43, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4194304001 : Nat.Prime 4194304001 :=
  Repeated53Levels.prime_of_lucas 4194304001 3 8 [(2, 25), (5, 3)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_11341398017 : Nat.Prime 11341398017 :=
  Repeated53Levels.prime_of_lucas 11341398017 3 9 [(2, 26), (13, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_23957864449 : Nat.Prime 23957864449 :=
  Repeated53Levels.prime_of_lucas 23957864449 22 9 [(2, 26), (3, 1), (7, 1), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_26944208897 : Nat.Prime 26944208897 :=
  Repeated53Levels.prime_of_lucas 26944208897 3 9 [(2, 25), (11, 1), (73, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_35903242241 : Nat.Prime 35903242241 :=
  Repeated53Levels.prime_of_lucas 35903242241 3 9 [(2, 26), (5, 1), (107, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem prime_42446356481 : Nat.Prime 42446356481 :=
  Repeated53Levels.prime_of_lucas 42446356481 6 9 [(2, 25), (5, 1), (11, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_18630067 : Nat.Prime 18630067 :=
  Repeated53Levels.prime_of_lucas 18630067 2 7 [(2, 1), (3, 1), (7, 1), (13, 1), (149, 1), (229, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 149)
      · exact (by norm_num : Nat.Prime 229))
    (by decide +kernel) (by decide +kernel)

private theorem prime_46165306027 : Nat.Prime 46165306027 :=
  Repeated53Levels.prime_of_lucas 46165306027 2 9 [(2, 1), (3, 1), (7, 1), (59, 1), (18630067, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 59)
      · exact prime_18630067)
    (by decide +kernel) (by decide +kernel)

private theorem prime_61371056129 : Nat.Prime 61371056129 :=
  Repeated53Levels.prime_of_lucas 61371056129 3 9 [(2, 25), (31, 1), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_77879836673 : Nat.Prime 77879836673 :=
  Repeated53Levels.prime_of_lucas 77879836673 3 10 [(2, 25), (11, 1), (211, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 211))
    (by decide +kernel) (by decide +kernel)

private theorem prime_192971538433 : Nat.Prime 192971538433 :=
  Repeated53Levels.prime_of_lucas 192971538433 5 10 [(2, 25), (3, 4), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_276991836161 : Nat.Prime 276991836161 :=
  Repeated53Levels.prime_of_lucas 276991836161 3 10 [(2, 25), (5, 1), (13, 1), (127, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 127))
    (by decide +kernel) (by decide +kernel)

private theorem prime_315042562049 : Nat.Prime 315042562049 :=
  Repeated53Levels.prime_of_lucas 315042562049 3 10 [(2, 25), (41, 1), (229, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 229))
    (by decide +kernel) (by decide +kernel)

private theorem prime_315176779777 : Nat.Prime 315176779777 :=
  Repeated53Levels.prime_of_lucas 315176779777 5 10 [(2, 25), (3, 1), (31, 1), (101, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 101))
    (by decide +kernel) (by decide +kernel)

private theorem prime_401109680129 : Nat.Prime 401109680129 :=
  Repeated53Levels.prime_of_lucas 401109680129 3 10 [(2, 26), (43, 1), (139, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 139))
    (by decide +kernel) (by decide +kernel)

private theorem prime_459494391809 : Nat.Prime 459494391809 :=
  Repeated53Levels.prime_of_lucas 459494391809 3 10 [(2, 26), (41, 1), (167, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 167))
    (by decide +kernel) (by decide +kernel)

private theorem prime_483854909441 : Nat.Prime 483854909441 :=
  Repeated53Levels.prime_of_lucas 483854909441 11 10 [(2, 27), (5, 1), (7, 1), (103, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1483542102017 : Nat.Prime 1483542102017 :=
  Repeated53Levels.prime_of_lucas 1483542102017 3 11 [(2, 25), (13, 1), (19, 1), (179, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 179))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3341786546177 : Nat.Prime 3341786546177 :=
  Repeated53Levels.prime_of_lucas 3341786546177 3 11 [(2, 25), (13, 1), (47, 1), (163, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 163))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4008915763201 : Nat.Prime 4008915763201 :=
  Repeated53Levels.prime_of_lucas 4008915763201 7 11 [(2, 25), (3, 4), (5, 2), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_5524569456641 : Nat.Prime 5524569456641 :=
  Repeated53Levels.prime_of_lucas 5524569456641 6 11 [(2, 25), (5, 1), (13, 1), (17, 1), (149, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 149))
    (by decide +kernel) (by decide +kernel)

private theorem prime_5851683225601 : Nat.Prime 5851683225601 :=
  Repeated53Levels.prime_of_lucas 5851683225601 23 11 [(2, 23), (3, 1), (5, 2), (71, 1), (131, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 71)
      · exact (by norm_num : Nat.Prime 131))
    (by decide +kernel) (by decide +kernel)

private theorem prime_11674526416897 : Nat.Prime 11674526416897 :=
  Repeated53Levels.prime_of_lucas 11674526416897 20 11 [(2, 28), (3, 1), (7, 1), (19, 1), (109, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem prime_11703366451201 : Nat.Prime 11703366451201 :=
  Repeated53Levels.prime_of_lucas 11703366451201 21 11 [(2, 24), (3, 1), (5, 2), (71, 1), (131, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 71)
      · exact (by norm_num : Nat.Prime 131))
    (by decide +kernel) (by decide +kernel)

private theorem prime_23406732902401 : Nat.Prime 23406732902401 :=
  Repeated53Levels.prime_of_lucas 23406732902401 23 12 [(2, 25), (3, 1), (5, 2), (71, 1), (131, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 71)
      · exact (by norm_num : Nat.Prime 131))
    (by decide +kernel) (by decide +kernel)

private theorem prime_69215042142209 : Nat.Prime 69215042142209 :=
  Repeated53Levels.prime_of_lucas 69215042142209 3 12 [(2, 25), (79, 1), (26111, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 79)
      · exact (by norm_num : Nat.Prime 26111))
    (by decide +kernel) (by decide +kernel)

private theorem prime_105301525135361 : Nat.Prime 105301525135361 :=
  Repeated53Levels.prime_of_lucas 105301525135361 15 12 [(2, 26), (5, 1), (19, 1), (83, 1), (199, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 83)
      · exact (by norm_num : Nat.Prime 199))
    (by decide +kernel) (by decide +kernel)

private theorem prime_459135527157761 : Nat.Prime 459135527157761 :=
  Repeated53Levels.prime_of_lucas 459135527157761 3 13 [(2, 25), (5, 1), (89, 1), (97, 1), (317, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 89)
      · exact (by norm_num : Nat.Prime 97)
      · exact (by norm_num : Nat.Prime 317))
    (by decide +kernel) (by decide +kernel)

private theorem prime_616507088306177 : Nat.Prime 616507088306177 :=
  Repeated53Levels.prime_of_lucas 616507088306177 5 13 [(2, 25), (23, 1), (67, 1), (11923, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 67)
      · exact (by norm_num : Nat.Prime 11923))
    (by decide +kernel) (by decide +kernel)

private theorem prime_725138119065601 : Nat.Prime 725138119065601 :=
  Repeated53Levels.prime_of_lucas 725138119065601 7 13 [(2, 29), (3, 4), (5, 2), (23, 1), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1313517466550273 : Nat.Prime 1313517466550273 :=
  Repeated53Levels.prime_of_lucas 1313517466550273 3 13 [(2, 25), (19, 1), (83, 1), (103, 1), (241, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 83)
      · exact (by norm_num : Nat.Prime 103)
      · exact (by norm_num : Nat.Prime 241))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 7, 11, 17, 23, 41, 67, 89, 107, 109, 197, 653, 967, 1087, 1451, 2267, 10529, 73883, 113177, 1297799, 4511753, 1108775861, 2885681153, 4194304001, 11341398017, 23957864449, 26944208897, 35903242241, 42446356481, 46165306027, 61371056129, 77879836673, 192971538433, 276991836161, 315042562049, 315176779777, 401109680129, 459494391809, 483854909441, 1483542102017, 3341786546177, 4008915763201, 5524569456641, 5851683225601, 11674526416897, 11703366451201, 23406732902401, 69215042142209, 105301525135361, 459135527157761, 616507088306177, 725138119065601, 1313517466550273]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 41), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 67), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 89), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 109), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 197), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 653), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 967), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1087), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1451), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 2267), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 10529), by decide, by decide⟩
  · exact ⟨prime_73883, by decide, by decide⟩
  · exact ⟨prime_113177, by decide, by decide⟩
  · exact ⟨prime_1297799, by decide, by decide⟩
  · exact ⟨prime_4511753, by decide, by decide⟩
  · exact ⟨prime_1108775861, by decide, by decide⟩
  · exact ⟨prime_2885681153, by decide, by decide⟩
  · exact ⟨prime_4194304001, by decide, by decide⟩
  · exact ⟨prime_11341398017, by decide, by decide⟩
  · exact ⟨prime_23957864449, by decide, by decide⟩
  · exact ⟨prime_26944208897, by decide, by decide⟩
  · exact ⟨prime_35903242241, by decide, by decide⟩
  · exact ⟨prime_42446356481, by decide, by decide⟩
  · exact ⟨prime_46165306027, by decide, by decide⟩
  · exact ⟨prime_61371056129, by decide, by decide⟩
  · exact ⟨prime_77879836673, by decide, by decide⟩
  · exact ⟨prime_192971538433, by decide, by decide⟩
  · exact ⟨prime_276991836161, by decide, by decide⟩
  · exact ⟨prime_315042562049, by decide, by decide⟩
  · exact ⟨prime_315176779777, by decide, by decide⟩
  · exact ⟨prime_401109680129, by decide, by decide⟩
  · exact ⟨prime_459494391809, by decide, by decide⟩
  · exact ⟨prime_483854909441, by decide, by decide⟩
  · exact ⟨prime_1483542102017, by decide, by decide⟩
  · exact ⟨prime_3341786546177, by decide, by decide⟩
  · exact ⟨prime_4008915763201, by decide, by decide⟩
  · exact ⟨prime_5524569456641, by decide, by decide⟩
  · exact ⟨prime_5851683225601, by decide, by decide⟩
  · exact ⟨prime_11674526416897, by decide, by decide⟩
  · exact ⟨prime_11703366451201, by decide, by decide⟩
  · exact ⟨prime_23406732902401, by decide, by decide⟩
  · exact ⟨prime_69215042142209, by decide, by decide⟩
  · exact ⟨prime_105301525135361, by decide, by decide⟩
  · exact ⟨prime_459135527157761, by decide, by decide⟩
  · exact ⟨prime_616507088306177, by decide, by decide⟩
  · exact ⟨prime_725138119065601, by decide, by decide⟩
  · exact ⟨prime_1313517466550273, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([3, 11, 13, 17, 23, 29, 31, 35, 43, 47, 59, 67, 71, 73, 79, 89, 103, 107, 125, 127, 131, 133, 139, 149, 167, 179, 199, 229] : List ℕ),
      n.factorization 53 % (2*(16777216*d)) ≠ 16777216*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply square_path h unique ordinary (q := 4008915763201) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*3) 4008915763201 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 77879836673) (p := 77879836673) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*11) 77879836673 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 11341398017) (p := 107) (r := 3)
      [107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*13) 11341398017 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 23957864449) (p := 23957864449) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*17) 23957864449 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 42446356481) (p := 17) (r := 3)
      [1087, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*23) 42446356481 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 725138119065601) (p := 4511753) (r := 3)
      [4511753] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*29) 725138119065601 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 315176779777) (p := 2267) (r := 3)
      [2267] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*31) 315176779777 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 483854909441) (p := 10529) (r := 3)
      [10529] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*35) 483854909441 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 2885681153) (p := 2885681153) (s := 23) (r := 3)
      [] [23] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*43) 2885681153 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 3341786546177) (p := 3341786546177) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*47) 3341786546177 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 61371056129) (p := 61371056129) (s := 5) (r := 3)
      [] [5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*59) 61371056129 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 616507088306177) (p := 967) (r := 11)
      [967] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*67) 616507088306177 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 192971538433) (p := 1451) (r := 11)
      [113177, 1451] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*71) 192971538433 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 26944208897) (p := 197) (r := 3)
      [197] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*73) 26944208897 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 69215042142209) (p := 69215042142209) (s := 5) (r := 3)
      [] [5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*79) 69215042142209 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 459135527157761) (p := 459135527157761) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*89) 459135527157761 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 1313517466550273) (p := 89) (r := 3)
      [89] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*103) 1313517466550273 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 35903242241) (p := 35903242241) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*107) 35903242241 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 4194304001) (p := 4194304001) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*125) 4194304001 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 276991836161) (p := 1297799) (r := 3)
      [46165306027, 1297799] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*127) 276991836161 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 23406732902401) (p := 17) (r := 3)
      [11703366451201, 5851683225601, 67, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*131) 23406732902401 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 11674526416897) (p := 653) (s := 5) (r := 3)
      [653] [653, 109, 5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*133) 11674526416897 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 401109680129) (p := 401109680129) (r := 41)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*139) 401109680129 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 5524569456641) (p := 5524569456641) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*149) 5524569456641 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 459494391809) (p := 459494391809) (s := 5) (r := 3)
      [] [5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*167) 459494391809 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 1483542102017) (p := 1108775861) (r := 3)
      [1108775861] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*179) 1483542102017 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 105301525135361) (p := 105301525135361) (s := 73883) (r := 3)
      [] [73883] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*199) 105301525135361 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 315042562049) (p := 315042562049) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (16777216*229) 315042562049 8
      (by norm_num) (by norm_num) (by decide +kernel)

end Unitary53OddLevel24

/- Odd-cofactor obstructions at dyadic level 25 of the exponent of 53. -/
namespace Unitary53OddLevel25

open Unitary53OddPaths

private theorem prime_93323 : Nat.Prime 93323 :=
  Repeated53Levels.prime_of_lucas 93323 2 5 [(2, 1), (29, 1), (1609, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 1609))
    (by decide +kernel) (by decide +kernel)

private theorem prime_315593 : Nat.Prime 315593 :=
  Repeated53Levels.prime_of_lucas 315593 3 5 [(2, 3), (103, 1), (383, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 103)
      · exact (by norm_num : Nat.Prime 383))
    (by decide +kernel) (by decide +kernel)

private theorem prime_631187 : Nat.Prime 631187 :=
  Repeated53Levels.prime_of_lucas 631187 2 5 [(2, 1), (315593, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_315593)
    (by decide +kernel) (by decide +kernel)

private theorem prime_32472031 : Nat.Prime 32472031 :=
  Repeated53Levels.prime_of_lucas 32472031 6 7 [(2, 1), (3, 1), (5, 1), (601, 1), (1801, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 601)
      · exact (by norm_num : Nat.Prime 1801))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4593761 : Nat.Prime 4593761 :=
  Repeated53Levels.prime_of_lucas 4593761 6 6 [(2, 5), (5, 1), (28711, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 28711))
    (by decide +kernel) (by decide +kernel)

private theorem prime_9187523 : Nat.Prime 9187523 :=
  Repeated53Levels.prime_of_lucas 9187523 2 6 [(2, 1), (4593761, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_4593761)
    (by decide +kernel) (by decide +kernel)

private theorem prime_183750461 : Nat.Prime 183750461 :=
  Repeated53Levels.prime_of_lucas 183750461 2 7 [(2, 2), (5, 1), (9187523, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_9187523)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2013265921 : Nat.Prime 2013265921 :=
  Repeated53Levels.prime_of_lucas 2013265921 31 8 [(2, 27), (3, 1), (5, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1651787 : Nat.Prime 1651787 :=
  Repeated53Levels.prime_of_lucas 1651787 2 6 [(2, 1), (109, 1), (7577, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 109)
      · exact (by norm_num : Nat.Prime 7577))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2071340899 : Nat.Prime 2071340899 :=
  Repeated53Levels.prime_of_lucas 2071340899 3 8 [(2, 1), (3, 1), (11, 1), (19, 1), (1651787, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_1651787)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4142681797 : Nat.Prime 4142681797 :=
  Repeated53Levels.prime_of_lucas 4142681797 2 8 [(2, 2), (3, 1), (11, 1), (19, 1), (1651787, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_1651787)
    (by decide +kernel) (by decide +kernel)

private theorem prime_7717519361 : Nat.Prime 7717519361 :=
  Repeated53Levels.prime_of_lucas 7717519361 3 9 [(2, 26), (5, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_13555990529 : Nat.Prime 13555990529 :=
  Repeated53Levels.prime_of_lucas 13555990529 3 9 [(2, 27), (101, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 101))
    (by decide +kernel) (by decide +kernel)

private theorem prime_29393682433 : Nat.Prime 29393682433 :=
  Repeated53Levels.prime_of_lucas 29393682433 5 9 [(2, 27), (3, 1), (73, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_31876710401 : Nat.Prime 31876710401 :=
  Repeated53Levels.prime_of_lucas 31876710401 3 9 [(2, 26), (5, 2), (19, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_107709726721 : Nat.Prime 107709726721 :=
  Repeated53Levels.prime_of_lucas 107709726721 29 10 [(2, 26), (3, 1), (5, 1), (107, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem prime_134351945729 : Nat.Prime 134351945729 :=
  Repeated53Levels.prime_of_lucas 134351945729 3 10 [(2, 27), (7, 1), (11, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_183676960769 : Nat.Prime 183676960769 :=
  Repeated53Levels.prime_of_lucas 183676960769 3 10 [(2, 26), (7, 1), (17, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_286554849281 : Nat.Prime 286554849281 :=
  Repeated53Levels.prime_of_lucas 286554849281 3 10 [(2, 27), (5, 1), (7, 1), (61, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

private theorem prime_5102622474241 : Nat.Prime 5102622474241 :=
  Repeated53Levels.prime_of_lucas 5102622474241 11 11 [(2, 26), (3, 1), (5, 1), (37, 1), (137, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6919863402497 : Nat.Prime 6919863402497 :=
  Repeated53Levels.prime_of_lucas 6919863402497 5 11 [(2, 27), (11, 1), (43, 1), (109, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem prime_22548242759681 : Nat.Prime 22548242759681 :=
  Repeated53Levels.prime_of_lucas 22548242759681 6 12 [(2, 26), (5, 1), (11, 1), (41, 1), (149, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 149))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 11, 17, 107, 179, 241, 1907, 3433, 93323, 631187, 32472031, 183750461, 2013265921, 2071340899, 4142681797, 7717519361, 13555990529, 29393682433, 31876710401, 107709726721, 134351945729, 183676960769, 286554849281, 5102622474241, 6919863402497, 22548242759681]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 179), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 241), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1907), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 3433), by decide, by decide⟩
  · exact ⟨prime_93323, by decide, by decide⟩
  · exact ⟨prime_631187, by decide, by decide⟩
  · exact ⟨prime_32472031, by decide, by decide⟩
  · exact ⟨prime_183750461, by decide, by decide⟩
  · exact ⟨prime_2013265921, by decide, by decide⟩
  · exact ⟨prime_2071340899, by decide, by decide⟩
  · exact ⟨prime_4142681797, by decide, by decide⟩
  · exact ⟨prime_7717519361, by decide, by decide⟩
  · exact ⟨prime_13555990529, by decide, by decide⟩
  · exact ⟨prime_29393682433, by decide, by decide⟩
  · exact ⟨prime_31876710401, by decide, by decide⟩
  · exact ⟨prime_107709726721, by decide, by decide⟩
  · exact ⟨prime_134351945729, by decide, by decide⟩
  · exact ⟨prime_183676960769, by decide, by decide⟩
  · exact ⟨prime_286554849281, by decide, by decide⟩
  · exact ⟨prime_5102622474241, by decide, by decide⟩
  · exact ⟨prime_6919863402497, by decide, by decide⟩
  · exact ⟨prime_22548242759681, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([3, 11, 13, 37, 61, 73, 95, 101, 107, 109, 115, 119] : List ℕ),
      n.factorization 53 % (2*(33554432*d)) ≠ 33554432*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply square_path h unique ordinary (q := 2013265921) (p := 179) (r := 3)
      [32472031, 179] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*3) 2013265921 7
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 22548242759681) (p := 1907) (r := 3)
      [1907] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*11) 22548242759681 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 134351945729) (p := 134351945729) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*13) 134351945729 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 5102622474241) (p := 241) (r := 11)
      [241] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*37) 5102622474241 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 286554849281) (p := 286554849281) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*61) 286554849281 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 29393682433) (p := 17) (r := 3)
      [3433, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*73) 29393682433 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 31876710401) (p := 31876710401) (s := 93323) (r := 3)
      [] [93323] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*95) 31876710401 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 13555990529) (p := 13555990529) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*101) 13555990529 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 107709726721) (p := 2071340899) (r := 5)
      [4142681797, 2071340899] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*107) 107709726721 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 6919863402497) (p := 631187) (r := 3)
      [631187] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*109) 6919863402497 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 7717519361) (p := 183750461) (r := 3)
      [183750461] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*115) 7717519361 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 183676960769) (p := 107) (r := 3)
      [107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (33554432*119) 183676960769 8
      (by norm_num) (by norm_num) (by decide +kernel)

end Unitary53OddLevel25

/- Odd-cofactor obstructions at dyadic level 26 of the exponent of 53. -/
namespace Unitary53OddLevel26

open Unitary53OddPaths

private theorem prime_235607 : Nat.Prime 235607 :=
  Repeated53Levels.prime_of_lucas 235607 5 5 [(2, 1), (7, 1), (16829, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 16829))
    (by decide +kernel) (by decide +kernel)

private theorem prime_640584611 : Nat.Prime 640584611 :=
  Repeated53Levels.prime_of_lucas 640584611 2 8 [(2, 1), (5, 1), (3331, 1), (19231, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 3331)
      · exact (by norm_num : Nat.Prime 19231))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2281701377 : Nat.Prime 2281701377 :=
  Repeated53Levels.prime_of_lucas 2281701377 3 8 [(2, 27), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_8858370049 : Nat.Prime 8858370049 :=
  Repeated53Levels.prime_of_lucas 8858370049 23 9 [(2, 28), (3, 1), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_9529458689 : Nat.Prime 9529458689 :=
  Repeated53Levels.prime_of_lucas 9529458689 3 9 [(2, 27), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_10871635969 : Nat.Prime 10871635969 :=
  Repeated53Levels.prime_of_lucas 10871635969 7 9 [(2, 27), (3, 4)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

private theorem prime_14092861441 : Nat.Prime 14092861441 :=
  Repeated53Levels.prime_of_lucas 14092861441 19 9 [(2, 27), (3, 1), (5, 1), (7, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_4835357 : Nat.Prime 4835357 :=
  Repeated53Levels.prime_of_lucas 4835357 2 6 [(2, 2), (191, 1), (6329, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 191)
      · exact (by norm_num : Nat.Prime 6329))
    (by decide +kernel) (by decide +kernel)

private theorem prime_195870641357 : Nat.Prime 195870641357 :=
  Repeated53Levels.prime_of_lucas 195870641357 2 10 [(2, 2), (13, 1), (19, 1), (41, 1), (4835357, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_4835357)
    (by decide +kernel) (by decide +kernel)

private theorem prime_203608293377 : Nat.Prime 203608293377 :=
  Repeated53Levels.prime_of_lucas 203608293377 3 10 [(2, 27), (37, 1), (41, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_240786604033 : Nat.Prime 240786604033 :=
  Repeated53Levels.prime_of_lucas 240786604033 5 10 [(2, 28), (3, 1), (13, 1), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_333665271809 : Nat.Prime 333665271809 :=
  Repeated53Levels.prime_of_lucas 333665271809 3 10 [(2, 28), (11, 1), (113, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

private theorem prime_352321536001 : Nat.Prime 352321536001 :=
  Repeated53Levels.prime_of_lucas 352321536001 11 10 [(2, 27), (3, 1), (5, 3), (7, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

private theorem prime_368696098817 : Nat.Prime 368696098817 :=
  Repeated53Levels.prime_of_lucas 368696098817 5 10 [(2, 27), (41, 1), (67, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1958706413569 : Nat.Prime 1958706413569 :=
  Repeated53Levels.prime_of_lucas 1958706413569 7 11 [(2, 26), (3, 3), (23, 1), (47, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2541949550593 : Nat.Prime 2541949550593 :=
  Repeated53Levels.prime_of_lucas 2541949550593 5 11 [(2, 27), (3, 1), (59, 1), (107, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 59)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

private theorem prime_3917412827137 : Nat.Prime 3917412827137 :=
  Repeated53Levels.prime_of_lucas 3917412827137 5 11 [(2, 27), (3, 3), (23, 1), (47, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6146500853761 : Nat.Prime 6146500853761 :=
  Repeated53Levels.prime_of_lucas 6146500853761 17 11 [(2, 27), (3, 1), (5, 1), (43, 1), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_9475234725889 : Nat.Prime 9475234725889 :=
  Repeated53Levels.prime_of_lucas 9475234725889 17 11 [(2, 29), (3, 2), (37, 1), (53, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 53))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 7, 11, 17, 29, 101, 229, 587, 1009, 1373, 14669, 235607, 640584611, 2281701377, 8858370049, 9529458689, 10871635969, 14092861441, 195870641357, 203608293377, 240786604033, 333665271809, 352321536001, 368696098817, 1958706413569, 2541949550593, 3917412827137, 6146500853761, 9475234725889]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 11), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 29), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 101), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 229), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 587), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1009), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1373), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 14669), by decide, by decide⟩
  · exact ⟨prime_235607, by decide, by decide⟩
  · exact ⟨prime_640584611, by decide, by decide⟩
  · exact ⟨prime_2281701377, by decide, by decide⟩
  · exact ⟨prime_8858370049, by decide, by decide⟩
  · exact ⟨prime_9529458689, by decide, by decide⟩
  · exact ⟨prime_10871635969, by decide, by decide⟩
  · exact ⟨prime_14092861441, by decide, by decide⟩
  · exact ⟨prime_195870641357, by decide, by decide⟩
  · exact ⟨prime_203608293377, by decide, by decide⟩
  · exact ⟨prime_240786604033, by decide, by decide⟩
  · exact ⟨prime_333665271809, by decide, by decide⟩
  · exact ⟨prime_352321536001, by decide, by decide⟩
  · exact ⟨prime_368696098817, by decide, by decide⟩
  · exact ⟨prime_1958706413569, by decide, by decide⟩
  · exact ⟨prime_2541949550593, by decide, by decide⟩
  · exact ⟨prime_3917412827137, by decide, by decide⟩
  · exact ⟨prime_6146500853761, by decide, by decide⟩
  · exact ⟨prime_9475234725889, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([17, 21, 25, 33, 37, 41, 43, 47, 53, 69, 71, 81, 107, 113] : List ℕ),
      n.factorization 53 % (2*(67108864*d)) ≠ 67108864*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply meeting_paths h unique ordinary (q := 2281701377) (p := 2281701377) (s := 11) (r := 3)
      [] [11] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*17) 2281701377 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 14092861441) (p := 640584611) (r := 3)
      [640584611] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*21) 14092861441 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 352321536001) (p := 587) (r := 7)
      [587] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*25) 352321536001 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 8858370049) (p := 8858370049) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*33) 8858370049 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 203608293377) (p := 17) (r := 3)
      [17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*37) 203608293377 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 368696098817) (p := 368696098817) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*41) 368696098817 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 6146500853761) (p := 1373) (s := 5) (r := 3)
      [1373] [1373, 229, 5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*43) 6146500853761 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 3917412827137) (p := 5) (s := 195870641357) (r := 3)
      [1958706413569, 5] [1958706413569, 195870641357] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*47) 3917412827137 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 9475234725889) (p := 5) (s := 235607) (r := 3)
      [5] [235607] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*53) 9475234725889 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 240786604033) (p := 240786604033) (r := 29)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*69) 240786604033 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 9529458689) (p := 9529458689) (s := 5) (r := 3)
      [] [5] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*71) 9529458689 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 10871635969) (p := 14669) (r := 3)
      [14669] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*81) 10871635969 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 2541949550593) (p := 17) (r := 3)
      [1009, 101, 17] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*107) 2541949550593 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 333665271809) (p := 333665271809) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (67108864*113) 333665271809 9
      (by norm_num) (by norm_num) (by decide +kernel)

end Unitary53OddLevel26

/- Odd-cofactor obstructions at dyadic level 27 of the exponent of 53. -/
namespace Unitary53OddLevel27

open Unitary53OddPaths

private theorem prime_3489660929 : Nat.Prime 3489660929 :=
  Repeated53Levels.prime_of_lucas 3489660929 3 8 [(2, 28), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_12348030977 : Nat.Prime 12348030977 :=
  Repeated53Levels.prime_of_lucas 12348030977 5 9 [(2, 29), (23, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

private theorem prime_302795194369 : Nat.Prime 302795194369 :=
  Repeated53Levels.prime_of_lucas 302795194369 11 10 [(2, 31), (3, 1), (47, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1802544087041 : Nat.Prime 1802544087041 :=
  Repeated53Levels.prime_of_lucas 1802544087041 6 11 [(2, 28), (5, 1), (17, 1), (79, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

private theorem prime_67332470734849 : Nat.Prime 67332470734849 :=
  Repeated53Levels.prime_of_lucas 67332470734849 7 12 [(2, 28), (3, 1), (11, 2), (691, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 691))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 7, 113, 3489660929, 12348030977, 302795194369, 1802544087041, 67332470734849]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 113), by decide, by decide⟩
  · exact ⟨prime_3489660929, by decide, by decide⟩
  · exact ⟨prime_12348030977, by decide, by decide⟩
  · exact ⟨prime_302795194369, by decide, by decide⟩
  · exact ⟨prime_1802544087041, by decide, by decide⟩
  · exact ⟨prime_67332470734849, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([3, 5, 13, 23, 121] : List ℕ),
      n.factorization 53 % (2*(134217728*d)) ≠ 134217728*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · apply meeting_paths h unique ordinary (q := 302795194369) (p := 5) (s := 113) (r := 3)
      [5] [113] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (134217728*3) 302795194369 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 1802544087041) (p := 1802544087041) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (134217728*5) 1802544087041 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 3489660929) (p := 3489660929) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (134217728*13) 3489660929 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 12348030977) (p := 12348030977) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (134217728*23) 12348030977 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 67332470734849) (p := 67332470734849) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (134217728*121) 67332470734849 9
      (by norm_num) (by norm_num) (by decide +kernel)

end Unitary53OddLevel27

/- Odd-cofactor obstructions at dyadic level 28 of the exponent of 53. -/
namespace Unitary53OddLevel28

open Unitary53OddPaths

private theorem prime_33569 : Nat.Prime 33569 :=
  Repeated53Levels.prime_of_lucas 33569 3 4 [(2, 5), (1049, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 1049))
    (by decide +kernel) (by decide +kernel)

private theorem prime_67139 : Nat.Prime 67139 :=
  Repeated53Levels.prime_of_lucas 67139 2 5 [(2, 1), (33569, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_33569)
    (by decide +kernel) (by decide +kernel)

private theorem prime_172999 : Nat.Prime 172999 :=
  Repeated53Levels.prime_of_lucas 172999 6 5 [(2, 1), (3, 2), (7, 1), (1373, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 1373))
    (by decide +kernel) (by decide +kernel)

private theorem prime_2633223997 : Nat.Prime 2633223997 :=
  Repeated53Levels.prime_of_lucas 2633223997 2 8 [(2, 2), (3, 2), (13, 1), (677, 1), (8311, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 677)
      · exact (by norm_num : Nat.Prime 8311))
    (by decide +kernel) (by decide +kernel)

private theorem prime_78383153153 : Nat.Prime 78383153153 :=
  Repeated53Levels.prime_of_lucas 78383153153 3 10 [(2, 30), (73, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

private theorem prime_83751862273 : Nat.Prime 83751862273 :=
  Repeated53Levels.prime_of_lucas 83751862273 11 10 [(2, 31), (3, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_108984795137 : Nat.Prime 108984795137 :=
  Repeated53Levels.prime_of_lucas 108984795137 3 10 [(2, 29), (7, 1), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_110595407873 : Nat.Prime 110595407873 :=
  Repeated53Levels.prime_of_lucas 110595407873 3 10 [(2, 30), (103, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

private theorem prime_140123308033 : Nat.Prime 140123308033 :=
  Repeated53Levels.prime_of_lucas 140123308033 5 10 [(2, 29), (3, 2), (29, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

private theorem prime_194884141057 : Nat.Prime 194884141057 :=
  Repeated53Levels.prime_of_lucas 194884141057 10 10 [(2, 29), (3, 1), (11, 2)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private theorem prime_246423748609 : Nat.Prime 246423748609 :=
  Repeated53Levels.prime_of_lucas 246423748609 7 10 [(2, 29), (3, 3), (17, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

private theorem prime_351113576449 : Nat.Prime 351113576449 :=
  Repeated53Levels.prime_of_lucas 351113576449 7 10 [(2, 30), (3, 1), (109, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

private theorem prime_402653184001 : Nat.Prime 402653184001 :=
  Repeated53Levels.prime_of_lucas 402653184001 7 10 [(2, 30), (3, 1), (5, 3)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

private theorem prime_418759311361 : Nat.Prime 418759311361 :=
  Repeated53Levels.prime_of_lucas 418759311361 7 10 [(2, 31), (3, 1), (5, 1), (13, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

private theorem prime_734439407617 : Nat.Prime 734439407617 :=
  Repeated53Levels.prime_of_lucas 734439407617 5 10 [(2, 32), (3, 2), (19, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

private theorem prime_800474529793 : Nat.Prime 800474529793 :=
  Repeated53Levels.prime_of_lucas 800474529793 5 10 [(2, 29), (3, 1), (7, 1), (71, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1350767214593 : Nat.Prime 1350767214593 :=
  Repeated53Levels.prime_of_lucas 1350767214593 3 11 [(2, 31), (17, 1), (37, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1540819517441 : Nat.Prime 1540819517441 :=
  Repeated53Levels.prime_of_lucas 1540819517441 6 11 [(2, 30), (5, 1), (7, 1), (41, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

private theorem prime_1805496877057 : Nat.Prime 1805496877057 :=
  Repeated53Levels.prime_of_lucas 1805496877057 7 11 [(2, 29), (3, 1), (19, 1), (59, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

private theorem prime_6643777536001 : Nat.Prime 6643777536001 :=
  Repeated53Levels.prime_of_lucas 6643777536001 13 11 [(2, 29), (3, 2), (5, 3), (11, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

private def ordinaryPrimes : List ℕ :=
  [3, 5, 7, 13, 17, 23, 71, 89, 107, 197, 293, 307, 499, 577, 1171, 67139, 172999, 2633223997, 78383153153, 83751862273, 108984795137, 110595407873, 140123308033, 194884141057, 246423748609, 351113576449, 402653184001, 418759311361, 734439407617, 800474529793, 1350767214593, 1540819517441, 1805496877057, 6643777536001]

private theorem ordinary : ∀ p ∈ ordinaryPrimes, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
  intro p hp
  simp only [ordinaryPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num : Nat.Prime 3), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 5), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 7), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 13), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 17), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 23), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 71), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 89), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 107), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 197), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 293), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 307), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 499), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 577), by decide, by decide⟩
  · exact ⟨(by norm_num : Nat.Prime 1171), by decide, by decide⟩
  · exact ⟨prime_67139, by decide, by decide⟩
  · exact ⟨prime_172999, by decide, by decide⟩
  · exact ⟨prime_2633223997, by decide, by decide⟩
  · exact ⟨prime_78383153153, by decide, by decide⟩
  · exact ⟨prime_83751862273, by decide, by decide⟩
  · exact ⟨prime_108984795137, by decide, by decide⟩
  · exact ⟨prime_110595407873, by decide, by decide⟩
  · exact ⟨prime_140123308033, by decide, by decide⟩
  · exact ⟨prime_194884141057, by decide, by decide⟩
  · exact ⟨prime_246423748609, by decide, by decide⟩
  · exact ⟨prime_351113576449, by decide, by decide⟩
  · exact ⟨prime_402653184001, by decide, by decide⟩
  · exact ⟨prime_418759311361, by decide, by decide⟩
  · exact ⟨prime_734439407617, by decide, by decide⟩
  · exact ⟨prime_800474529793, by decide, by decide⟩
  · exact ⟨prime_1350767214593, by decide, by decide⟩
  · exact ⟨prime_1540819517441, by decide, by decide⟩
  · exact ⟨prime_1805496877057, by decide, by decide⟩
  · exact ⟨prime_6643777536001, by decide, by decide⟩

/-- Each listed divisor of the odd part would force another repeated odd prime. -/
theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    ∀ d ∈ ([7, 9, 11, 15, 19, 29, 37, 39, 41, 59, 65, 71, 73, 103, 109, 125] : List ℕ),
      n.factorization 53 % (2*(268435456*d)) ≠ 268435456*d := by
  intro d member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply square_path h unique ordinary (q := 108984795137) (p := 108984795137) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*7) 108984795137 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 246423748609) (p := 246423748609) (r := 13)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*9) 246423748609 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 194884141057) (p := 293) (r := 7)
      [1171, 293] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*11) 194884141057 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 402653184001) (p := 402653184001) (r := 23)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*15) 402653184001 8
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply meeting_paths h unique ordinary (q := 734439407617) (p := 734439407617) (s := 307) (r := 7)
      [] [307] (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*19) 734439407617 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 140123308033) (p := 172999) (r := 5)
      [172999] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*29) 140123308033 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 1350767214593) (p := 1350767214593) (r := 3)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*37) 1350767214593 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 83751862273) (p := 71) (r := 3)
      [71] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*39) 83751862273 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 1540819517441) (p := 107) (r := 3)
      [107] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*41) 1540819517441 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 1805496877057) (p := 1805496877057) (r := 7)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*59) 1805496877057 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 418759311361) (p := 577) (r := 17)
      [577] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*65) 418759311361 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 800474529793) (p := 67139) (r := 3)
      [67139] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*71) 800474529793 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 78383153153) (p := 89) (r := 3)
      [89] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*73) 78383153153 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 110595407873) (p := 499) (r := 5)
      [2633223997, 499] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*103) 110595407873 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 351113576449) (p := 351113576449) (r := 5)
      [] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*109) 351113576449 9
      (by norm_num) (by norm_num) (by decide +kernel)
  · apply square_path h unique ordinary (q := 6643777536001) (p := 197) (r := 3)
      [197] (by decide) (by decide) (by decide +kernel) (by decide)
    exact Repeated53Levels.dvd_pow_add_one_of_powMod 53 (268435456*125) 6643777536001 9
      (by norm_num) (by norm_num) (by decide +kernel)

end Unitary53OddLevel28

end OMA.Repeated53OddTable

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R3_H2_R1.H1 := by
  intro n perfect unique row member d divides
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.Repeated53OddTable.Unitary53OddLevel18.exclusions perfect unique d divides
  · exact OMA.Repeated53OddTable.Unitary53OddLevel24.exclusions perfect unique d divides
  · exact OMA.Repeated53OddTable.Unitary53OddLevel25.exclusions perfect unique d divides
  · exact OMA.Repeated53OddTable.Unitary53OddLevel26.exclusions perfect unique d divides
  · exact OMA.Repeated53OddTable.Unitary53OddLevel27.exclusions perfect unique d divides
  · exact OMA.Repeated53OddTable.Unitary53OddLevel28.exclusions perfect unique d divides
