import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @ApolloLaboratory

/-!
# Floor 2223, Kernel Cap 46, Q-Valuation Trichotomy Pinning, and 274177 Dichotomy

In step H2 of `...H2.R1` (`4 <= S.card <= 52` with `3676 <= z` for all `z in S`, `a % 128 = 64`,
`274177^2 ∣ n`, `Q = 67280421310721 ∈ S`, and `16 ∣ n.factorization Q`), we prove unconditionally:

1. **Unitary-budget inequality and `q < 2223` unlisted floor**: since every `z ∈ S` satisfies
   `3676 <= z`, all seven primes `{3, 5, 7, 19, 31, 223, 607}` are simple in `n`, yielding
   `4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q` for every finite subset `U` of extra simple
   odd primes of `n` and excluding every unlisted prime `q < 2223`.
2. **Tightened kernel cardinality bound `S.card <= 46`**: using the exact degree-9 positive
   expansion of `z^10 * (z + 1) - (z + 5)^10 * (z - 49)` at `z = 26262 + t` together with peeling
   `274177` from the admissibility product, we eliminate `47 <= S.card <= 52`.
3. **High-valuation trichotomy and kernel pinning on `Q = 67280421310721`**:
   Combining `16 ∣ v(Q)` with `d ∈ {16, 64}` excluded upgrades `v(Q)` to `32 ∣ v(Q)` and splits into
   `(v(Q) % 64 = 32 ∧ 310081 ∈ S ∧ ¬ 3 ∣ v(Q) / 32)` (via `310081 ∣ Q^32 + 1`, `227 ∣ 310082`, and
   `193 ∣ Q^96 + 1`), `(v(Q) % 256 = 128 ∧ 28225793 ∈ S)` (via Lucas-certified `28225793 ∣ Q^128 + 1`
   and `3 ∣ 28225794`), or `256 ∣ v(Q)`.
4. **Exhaustive 4-way split on `n.factorization 274177`** with kernel-prime pinning:
   - `H1`: `Odd (n.factorization 274177)` and `137089 ∈ S`;
   - `H2`: `n.factorization 274177 % 4 = 2` and `805109 ∈ S`;
   - `H3`: `n.factorization 274177 % 16 = 8` and Lucas-certified `565448994286883713 ∈ S`;
   - `H4`: `128 ∣ n.factorization 274177`.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
  (zmod_ne_one prime_67280421310721 div8_of_even companion_facts member_floor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
  (ufac layer)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

theorem prime_28225793 : Nat.Prime 28225793 := by
  refine lucas_primality 28225793 (5 : ZMod 28225793) ?_ (fun q hq hd => ?_)
  · rw [show 28225793 - 1 = 28225792 from by norm_num]; reduce_mod_char
  · have e : 28225793 - 1 = [2 ^ 8, 7 ^ 1, 19 ^ 1, 829 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28225793 - 1) / 2 = 14112896 from by norm_num]
      have h2 : (5 : ZMod 28225793) ^ 14112896 = ((28225792 : ℕ) : ZMod 28225793) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28225793 - 1) / 7 = 4032256 from by norm_num]
      have h2 : (5 : ZMod 28225793) ^ 4032256 = ((3647043 : ℕ) : ZMod 28225793) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28225793 - 1) / 19 = 1485568 from by norm_num]
      have h2 : (5 : ZMod 28225793) ^ 1485568 = ((16616155 : ℕ) : ZMod 28225793) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28225793 - 1) / 829 = 34048 from by norm_num]
      have h2 : (5 : ZMod 28225793) ^ 34048 = ((16186 : ℕ) : ZMod 28225793) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_69625553 : Nat.Prime 69625553 := by
  refine lucas_primality 69625553 (3 : ZMod 69625553) ?_ (fun q hq hd => ?_)
  · rw [show 69625553 - 1 = 69625552 from by norm_num]; reduce_mod_char
  · have e : 69625553 - 1 = [2 ^ 4, 1499 ^ 1, 2903 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69625553 - 1) / 2 = 34812776 from by norm_num]
      have h2 : (3 : ZMod 69625553) ^ 34812776 = ((69625552 : ℕ) : ZMod 69625553) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69625553 - 1) / 1499 = 46448 from by norm_num]
      have h2 : (3 : ZMod 69625553) ^ 46448 = ((50815647 : ℕ) : ZMod 69625553) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (69625553 - 1) / 2903 = 23984 from by norm_num]
      have h2 : (3 : ZMod 69625553) ^ 23984 = ((12463361 : ℕ) : ZMod 69625553) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_565448994286883713 : Nat.Prime 565448994286883713 := by
  refine lucas_primality 565448994286883713 (7 : ZMod 565448994286883713) ?_ (fun q hq hd => ?_)
  · rw [show 565448994286883713 - 1 = 565448994286883712 from by norm_num]; reduce_mod_char
  · have e : 565448994286883713 - 1 = [2 ^ 7, 3 ^ 5, 261101 ^ 1, 69625553 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (565448994286883713 - 1) / 2 = 282724497143441856 from by norm_num]
      have h2 : (7 : ZMod 565448994286883713) ^ 282724497143441856 =
          ((565448994286883712 : ℕ) : ZMod 565448994286883713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (565448994286883713 - 1) / 3 = 188482998095627904 from by norm_num]
      have h2 : (7 : ZMod 565448994286883713) ^ 188482998095627904 =
          ((138332154473830663 : ℕ) : ZMod 565448994286883713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (565448994286883713 - 1) / 261101 = 2165633200512 from by norm_num]
      have h2 : (7 : ZMod 565448994286883713) ^ 2165633200512 =
          ((136302683832398018 : ℕ) : ZMod 565448994286883713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_69625553).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (565448994286883713 - 1) / 69625553 = 8121285504 from by norm_num]
      have h2 : (7 : ZMod 565448994286883713) ^ 8121285504 =
          ((273645115400140310 : ℕ) : ZMod 565448994286883713) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem dvd_pow_add_one {r z d : ℕ} (h : ((z : ℕ) : ZMod r) ^ d + 1 = 0) :
    r ∣ z ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simpa using h

theorem odd_dvd_of_two_mul {n r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 2 * n) : r ∣ n :=
  ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left hd

theorem eq_one_of_pos_not_two {e : ℕ} (h1 : 0 < e) (h2 : ¬ 2 ≤ e) : e = 1 := by omega

theorem even_two_of_48 {n : ℕ} (ha48 : 48 ≤ padicValNat 2 n) : 2 ∣ n := by
  have hex : 0 < n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact lt_of_lt_of_le (by decide : 0 < 48) ha48
  exact Nat.dvd_of_factorization_pos hex.ne'

theorem simple_of_lt_3676 {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hfloor : ∀ z ∈ S, 3676 ≤ z)
    (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 3676) (hqn : q ∣ n) :
    q ∈ n.primeFactors ∧ n.factorization q = 1 := by
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hout : q ∉ S := fun hqS => (Nat.not_le.mpr hlt) (hfloor q hqS)
  have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.2.ne' hqn
  have hno2 : ¬ 2 ≤ n.factorization q := fun h2 =>
    hout ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
  exact ⟨hmem, eq_one_of_pos_not_two hpos hno2⟩

theorem base_seven_prods :
    (∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (1 + p)) = 3990 * 4194304 ∧
    2 * (∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p) = 3990 * 4196191 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_singleton]; norm_num),
      Finset.prod_singleton]
    norm_num
  · rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; norm_num),
      Finset.prod_insert (by simp only [mem_singleton]; norm_num),
      Finset.prod_singleton]
    norm_num

theorem extra_simple_budget {n : ℕ} {S U : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha48 : 48 ≤ padicValNat 2 n)
    (hfloor : ∀ z ∈ S, 3676 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hU_sub : U ⊆ n.primeFactors)
    (hU_disj : ∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hU_simple : ∀ q ∈ U, n.factorization q = 1) :
    4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q := by
  classical
  let B : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}
  have hBU_disj : Disjoint B U := by
    refine Finset.disjoint_right.mpr ?_
    intro q hqU hqB
    apply hU_disj q hqU
    dsimp only [B] at hqB
    simp only [mem_insert, mem_singleton] at hqB ⊢
    exact Or.inr hqB
  have hB_info : ∀ p ∈ B, p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    intro p hp
    dsimp only [B] at hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact simple_of_lt_3676 hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h3
    · exact simple_of_lt_3676 hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h5
    · exact simple_of_lt_3676 hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h7
    · exact simple_of_lt_3676 hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h19
    · exact simple_of_lt_3676 hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h31
    · exact simple_of_lt_3676 hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h223
    · exact simple_of_lt_3676 hn hS hfloor (by norm_num) (by norm_num) (by norm_num) h607
  let T := B ∪ U
  have hT_sub : T ⊆ n.primeFactors :=
    Finset.union_subset (fun p hp => (hB_info p hp).1) hU_sub
  have hT_simple : ∀ p ∈ T, n.factorization p = 1 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpB | hpU
    · exact (hB_info p hpB).2
    · exact hU_simple p hpU
  have h2_mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_two_of_48 ha48, hn.2.ne'⟩
  have h2_not_T : 2 ∉ T := by
    intro h2T
    rcases Finset.mem_union.mp h2T with h2B | h2U
    · dsimp only [B] at h2B
      simp only [mem_insert, mem_singleton] at h2B
      norm_num at h2B
    · exact hU_disj 2 h2U (by simp)
  let R := n.primeFactors \ T
  have h2_R : 2 ∈ R := Finset.mem_sdiff.mpr ⟨h2_mem, h2_not_T⟩
  have hR_strict :
      ∏ p ∈ R, p ^ n.factorization p < ∏ p ∈ R, (1 + p ^ n.factorization p) := by
    rw [← Finset.mul_prod_erase R _ h2_R, ← Finset.mul_prod_erase R _ h2_R]
    have hle :
        ∏ p ∈ R.erase 2, p ^ n.factorization p ≤
          ∏ p ∈ R.erase 2, (1 + p ^ n.factorization p) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => Nat.le_add_left _ 1)
    have hpos_rhs : 0 < ∏ p ∈ R.erase 2, (1 + p ^ n.factorization p) :=
      Finset.prod_pos fun p _ => Nat.pos_of_ne_zero (by positivity)
    have hlt2 : 2 ^ n.factorization 2 < 1 + 2 ^ n.factorization 2 := by
      rw [add_comm]
      exact Nat.lt_succ_self (2 ^ n.factorization 2)
    calc
      2 ^ n.factorization 2 * ∏ p ∈ R.erase 2, p ^ n.factorization p
        ≤ 2 ^ n.factorization 2 * ∏ p ∈ R.erase 2, (1 + p ^ n.factorization p) :=
          Nat.mul_le_mul_left _ hle
      _ < (1 + 2 ^ n.factorization 2) * ∏ p ∈ R.erase 2, (1 + p ^ n.factorization p) :=
          Nat.mul_lt_mul_of_pos_right hlt2 hpos_rhs
  have hsplit_num :
      (∏ p ∈ T, (1 + p)) * (∏ p ∈ R, (1 + p ^ n.factorization p)) = 2 * n := by
    have heqT : ∏ p ∈ T, (1 + p ^ n.factorization p) = ∏ p ∈ T, (1 + p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hT_simple p hp, pow_one]
    rw [← heqT, mul_comm, Finset.prod_sdiff hT_sub]
    exact OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hsplit_den :
      (∏ p ∈ T, p) * (∏ p ∈ R, p ^ n.factorization p) = n := by
    have heqT : ∏ p ∈ T, p ^ n.factorization p = ∏ p ∈ T, p := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hT_simple p hp, pow_one]
    rw [← heqT, mul_comm, Finset.prod_sdiff hT_sub]
    exact (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hT_pos : 0 < ∏ p ∈ T, (1 + p) := Finset.prod_pos fun p _ => Nat.pos_of_ne_zero (by positivity)
  have hmain_lt :
      (∏ p ∈ T, (1 + p)) * (∏ p ∈ R, p ^ n.factorization p) <
        (2 * ∏ p ∈ T, p) * (∏ p ∈ R, p ^ n.factorization p) := by
    calc
      (∏ p ∈ T, (1 + p)) * (∏ p ∈ R, p ^ n.factorization p)
        < (∏ p ∈ T, (1 + p)) * (∏ p ∈ R, (1 + p ^ n.factorization p)) :=
          Nat.mul_lt_mul_of_pos_left hR_strict hT_pos
      _ = 2 * n := hsplit_num
      _ = 2 * ((∏ p ∈ T, p) * (∏ p ∈ R, p ^ n.factorization p)) := by rw [hsplit_den]
      _ = (2 * ∏ p ∈ T, p) * (∏ p ∈ R, p ^ n.factorization p) := (mul_assoc _ _ _).symm
  have hT_ineq : ∏ p ∈ T, (1 + p) < 2 * ∏ p ∈ T, p :=
    lt_of_mul_lt_mul_right hmain_lt (Nat.zero_le _)
  rw [Finset.prod_union hBU_disj, Finset.prod_union hBU_disj] at hT_ineq
  obtain ⟨hB1, hB0⟩ := base_seven_prods
  change ∏ p ∈ B, (1 + p) = 3990 * 4194304 at hB1
  change 2 * ∏ p ∈ B, p = 3990 * 4196191 at hB0
  rw [hB1, mul_assoc] at hT_ineq
  have hrhs : 2 * ((∏ p ∈ B, p) * ∏ p ∈ U, p) = 3990 * (4196191 * ∏ p ∈ U, p) := by
    calc
      2 * ((∏ p ∈ B, p) * ∏ p ∈ U, p) = (2 * ∏ p ∈ B, p) * ∏ p ∈ U, p := (mul_assoc _ _ _).symm
      _ = (3990 * 4196191) * ∏ p ∈ U, p := by rw [hB0]
      _ = 3990 * (4196191 * ∏ p ∈ U, p) := mul_assoc _ _ _
  rw [hrhs] at hT_ineq
  exact lt_of_mul_lt_mul_left hT_ineq (Nat.zero_le _)

theorem small_floor_2223 {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha48 : 48 ≤ padicValNat 2 n)
    (hfloor : ∀ z ∈ S, 3676 ≤ z)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hq : q.Prime) (hqn : q ∣ n) (hlt : q < 2223) :
    q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
  by_contra hnot
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hnot (by simp)
  obtain ⟨hq_pf, hq_v1⟩ :=
    simple_of_lt_3676 hn hS hfloor hq hq2 (lt_trans hlt (by norm_num)) hqn
  have hlt_bud := extra_simple_budget (U := {q}) hn hS ha48 hfloor
    h3 h5 h7 h19 h31 h223 h607
    (Finset.singleton_subset_iff.mpr hq_pf)
    (fun x hx => by rwa [Finset.mem_singleton.mp hx])
    (fun x hx => by rwa [Finset.mem_singleton.mp hx])
  simp only [Finset.prod_singleton] at hlt_bud
  clear * - hlt hlt_bud
  omega

theorem floor_26262_of_47_le {k z : ℕ} (hk : 47 ≤ k) (hfl : 2101 * (k + 3) ≤ 4 * (z + 1)) :
    26262 ≤ z := by
  omega

theorem term_pow10_le {z k : ℕ} (hk : 47 ≤ k) (hz1 : 26262 ≤ z) (hz2 : k + 3 ≤ z) :
    (1 + 5 / (z : ℚ)) ^ 10 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ)) := by
  have hzq : (26262 : ℚ) ≤ z := by exact_mod_cast hz1
  have hkq : (47 : ℚ) ≤ k := by exact_mod_cast hk
  have hk3q : (k : ℚ) + 3 ≤ z := by exact_mod_cast hz2
  have hzpos : (0 : ℚ) < z := by linarith
  have hden49 : (0 : ℚ) < (z : ℚ) - 49 := by linarith
  have hdenk : (0 : ℚ) < (z : ℚ) - 2 - (k : ℚ) := by linarith
  let t : ℚ := (z : ℚ) - 26262
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hid : (z : ℚ) ^ 10 * ((z : ℚ) + 1) - ((z : ℚ) + 5) ^ 10 * ((z : ℚ) - 49) =
      7882551910405656493469816098878627185270275 +
      2701008217080695084138515756326109463425 * t +
      411341430529330509139489240444126225 * t ^ 2 +
      36542293173215604640004568420075 * t ^ 3 +
      2086909498066260744659511150 * t ^ 4 +
      79454806715881237587450 * t ^ 5 +
      2016719405202781650 * t ^ 6 +
      32906769824550 * t ^ 7 +
      313214475 * t ^ 8 +
      1325 * t ^ 9 := by
    dsimp [t]; ring
  have hpoly : ((z : ℚ) + 5) ^ 10 * ((z : ℚ) - 49) ≤ (z : ℚ) ^ 10 * ((z : ℚ) + 1) := by
    have hnn : 0 ≤ (z : ℚ) ^ 10 * ((z : ℚ) + 1) - ((z : ℚ) + 5) ^ 10 * ((z : ℚ) - 49) := by
      rw [hid]; positivity
    linarith
  have hstep1 : (1 + 5 / (z : ℚ)) ^ 10 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 49) := by
    have heq1 : 1 + 5 / (z : ℚ) = ((z : ℚ) + 5) / (z : ℚ) := by
      field_simp [hzpos.ne']
    rw [heq1, div_pow, div_le_div_iff₀ (pow_pos hzpos 10) hden49, mul_comm ((z : ℚ) + 1)]
    exact hpoly
  have hstep2 : ((z : ℚ) + 1) / ((z : ℚ) - 49) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ)) := by
    rw [div_le_div_iff₀ hden49 hdenk]
    nlinarith
  exact hstep1.trans hstep2

theorem card_le_46 {S : Finset ℕ} (hP : 274177 ∈ S) (hQ : 67280421310721 ∈ S)
    (hadm : ∀ z ∈ S, S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S.card ≤ 46 := by
  by_contra hgt
  have hk47 : 47 ≤ S.card := Nat.lt_of_not_ge hgt
  let S1 := S.erase 274177
  have hQ1 : 67280421310721 ∈ S1 := Finset.mem_erase.mpr ⟨by norm_num, hQ⟩
  let S2 := S1.erase 67280421310721
  have hsub2 : S2 ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hsplit_th : ∏ z ∈ S, (1 + 5 / (z : ℚ)) =
      (1 + 5 / (274177 : ℚ)) * ((1 + 5 / (67280421310721 : ℚ)) *
        ∏ z ∈ S2, (1 + 5 / (z : ℚ))) := by
    have e1 := (Finset.mul_prod_erase S (fun z : ℕ => 1 + 5 / (z : ℚ)) hP).symm
    have e2 := (Finset.mul_prod_erase S1 (fun z : ℕ => 1 + 5 / (z : ℚ)) hQ1).symm
    dsimp [S1, S2] at e1 e2 ⊢
    rw [e1, e2]
  let c0 : ℚ := (5001 / 5000) /
    ((1 + 5 / (274177 : ℚ)) * (1 + 5 / (67280421310721 : ℚ)))
  have hc0_lt : c0 < ∏ z ∈ S2, (1 + 5 / (z : ℚ)) := by
    have hpos : (0 : ℚ) < (1 + 5 / (274177 : ℚ)) * (1 + 5 / (67280421310721 : ℚ)) := by norm_num
    rw [div_lt_iff₀ hpos]
    linarith [hthick, hsplit_th]
  have hc0_nonneg : (0 : ℚ) ≤ c0 := by dsimp [c0]; positivity
  have hpow_lt : c0 ^ 10 ≤ (∏ z ∈ S2, (1 + 5 / (z : ℚ))) ^ 10 :=
    pow_le_pow_left₀ hc0_nonneg hc0_lt.le 10
  rw [← Finset.prod_pow] at hpow_lt
  let f : ℕ → ℚ := fun z => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have hz_ge : ∀ z ∈ S, 26262 ≤ z := fun z hz =>
    floor_26262_of_47_le hk47 (member_floor hz hadm hadm2)
  have hprod_step : ∏ z ∈ S2, (1 + 5 / (z : ℚ)) ^ 10 ≤ ∏ z ∈ S2, f z := by
    refine Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)
    exact term_pow10_le hk47 (hz_ge z (hsub2 hz)) (hadm z (hsub2 hz))
  have hone : ∀ w ∈ S, (1 : ℚ) ≤ f w := by
    intro w hw
    have h : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hadm w hw
    dsimp [f]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hS2_nonneg : (0 : ℚ) ≤ ∏ z ∈ S2, f z :=
    Finset.prod_nonneg fun z hz => zero_le_one.trans (hone z (hsub2 hz))
  have hsplit_f : ∏ z ∈ S, f z = f 274177 * (f 67280421310721 * ∏ z ∈ S2, f z) := by
    have e1 := (Finset.mul_prod_erase S f hP).symm
    have e2 := (Finset.mul_prod_erase S1 f hQ1).symm
    dsimp [S1, S2] at e1 e2 ⊢
    rw [e1, e2]
  have hfP : (274178 : ℚ) / 274128 ≤ f 274177 := by
    have hP_adm : (S.card : ℚ) + 3 ≤ 274177 := by exact_mod_cast hadm 274177 hP
    have hkq : (47 : ℚ) ≤ S.card := by exact_mod_cast hk47
    dsimp [f]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hfQ : (1 : ℚ) ≤ f 67280421310721 := hone 67280421310721 hQ
  have hfP_pos : (0 : ℚ) ≤ f 274177 := zero_le_one.trans (hone 274177 hP)
  have hpeel : (274178 / 274128 : ℚ) * ∏ z ∈ S2, f z ≤ ∏ z ∈ S, f z := by
    calc
      (274178 / 274128 : ℚ) * ∏ z ∈ S2, f z
        ≤ f 274177 * ∏ z ∈ S2, f z := mul_le_mul_of_nonneg_right hfP hS2_nonneg
      _ = f 274177 * (1 * ∏ z ∈ S2, f z) := by ring
      _ ≤ f 274177 * (f 67280421310721 * ∏ z ∈ S2, f z) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfQ hS2_nonneg) hfP_pos
      _ = ∏ z ∈ S, f z := hsplit_f.symm
  have hchain : (274178 / 274128 : ℚ) * c0 ^ 10 ≤ 2101 / 2097 := by
    have hc_le : c0 ^ 10 ≤ ∏ z ∈ S2, f z := hpow_lt.trans hprod_step
    have hmul : (274178 / 274128 : ℚ) * c0 ^ 10 ≤ (274178 / 274128 : ℚ) * ∏ z ∈ S2, f z :=
      mul_le_mul_of_nonneg_left hc_le (by norm_num)
    exact hmul.trans (hpeel.trans hadm2)
  have hnum : (2101 : ℚ) / 2097 < (274178 / 274128 : ℚ) * c0 ^ 10 := by
    dsimp [c0]; norm_num
  linarith

theorem not_dvd_unlisted_2223 {n r : ℕ}
    (hSmall2223 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ))
    (hr : r.Prime) (hlt : r < 2223)
    (hne : r ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) :
    ¬ r ∣ n :=
  fun hrn => hne (hSmall2223 r hr hrn hlt)

theorem mem_S_or_next {n q q' : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n)
    (hq' : q'.Prime) (hq'2 : q' ≠ 2) (hdvd : q' ∣ q + 1) :
    q ∈ S ∨ q' ∣ n := by
  by_cases hqS : q ∈ S
  · exact Or.inl hqS
  · have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn.2.ne' hqn
    have hno2 : ¬ 2 ≤ n.factorization q := fun h2 =>
      hqS ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr h2⟩)
    have he1 : n.factorization q = 1 := eq_one_of_pos_not_two hpos hno2
    have hu : q + 1 ∣ 2 * n := by simpa [he1] using ufac hn hq hqn
    exact Or.inr (odd_dvd_of_two_mul hq' hq'2 (hdvd.trans hu))

theorem pow_32_mul_three_dvd {z e : ℕ} (he32 : e % 64 = 32) (h3 : 3 ∣ e / 32) :
    z ^ 96 + 1 ∣ z ^ e + 1 := by
  have hu_odd : Odd (e / 32) := ⟨e / 64, by omega⟩
  obtain ⟨m, hm⟩ := h3
  rw [hm] at hu_odd
  have hm_odd : Odd m := (Nat.odd_mul.mp hu_odd).2
  have he2 : e = 96 * m := by omega
  have hd := hm_odd.nat_add_dvd_pow_add_pow (z ^ 96) 1
  rwa [one_pow, ← pow_mul, ← he2] at hd

theorem split_eQ_16 {e : ℕ} (h16 : 16 ∣ e)
    (k16 : e % (2 * 16) ≠ 16) (k64 : e % (2 * 64) ≠ 64) :
    e % 64 = 32 ∨ e % 256 = 128 ∨ 256 ∣ e := by
  obtain ⟨k, rfl⟩ := h16
  by_cases h32 : (16 * k) % 64 = 32
  · exact Or.inl h32
  · by_cases h128 : (16 * k) % 256 = 128
    · exact Or.inr (Or.inl h128)
    · exact Or.inr (Or.inr ⟨(16 * k) / 256, by omega⟩)

theorem split_eP {e : ℕ}
    (h8 : e % 8 ≠ 4) (h32 : e % 32 ≠ 16) (h64 : e % 64 ≠ 32) (h128 : e % 128 ≠ 64) :
    Odd e ∨ e % 4 = 2 ∨ e % 16 = 8 ∨ 128 ∣ e := by
  rcases Nat.even_or_odd e with hev | hodd
  · by_cases h4 : e % 4 = 2
    · exact Or.inr (Or.inl h4)
    · have d8 : 8 ∣ e := div8_of_even hev h4 h8
      by_cases h16 : e % 16 = 8
      · exact Or.inr (Or.inr (Or.inl h16))
      · refine Or.inr (Or.inr (Or.inr ⟨e / 128, ?_⟩))
        obtain ⟨k, rfl⟩ := d8
        omega
  · exact Or.inl hodd

/-- Subgoal 1: `Odd (n.factorization 274177)` and `137089 ∈ S`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 3676 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    (padicValNat 2 n).Coprime 39 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 46 →
    274177 ^ 2 ∣ n → 67280421310721 ∈ S →
    (∀ d ∈ ({48, 80, 96, 112, 144, 176, 192, 208, 240} : Finset ℕ),
      n.factorization 67280421310721 % (2 * d) ≠ d) →
    ((n.factorization 67280421310721 % 64 = 32 ∧ 310081 ∈ S ∧
        ¬ 3 ∣ n.factorization 67280421310721 / 32) ∨
      (n.factorization 67280421310721 % 256 = 128 ∧ 28225793 ∈ S) ∨
      256 ∣ n.factorization 67280421310721) →
    Odd (n.factorization 274177) →
    137089 ∈ S →
    padicValNat 2 n ≤ A

/-- Subgoal 2: `n.factorization 274177 % 4 = 2` and `805109 ∈ S`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 3676 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    (padicValNat 2 n).Coprime 39 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 46 →
    274177 ^ 2 ∣ n → 67280421310721 ∈ S →
    (∀ d ∈ ({48, 80, 96, 112, 144, 176, 192, 208, 240} : Finset ℕ),
      n.factorization 67280421310721 % (2 * d) ≠ d) →
    ((n.factorization 67280421310721 % 64 = 32 ∧ 310081 ∈ S ∧
        ¬ 3 ∣ n.factorization 67280421310721 / 32) ∨
      (n.factorization 67280421310721 % 256 = 128 ∧ 28225793 ∈ S) ∨
      256 ∣ n.factorization 67280421310721) →
    n.factorization 274177 % 4 = 2 →
    805109 ∈ S →
    padicValNat 2 n ≤ A

/-- Subgoal 3: `n.factorization 274177 % 16 = 8` and Lucas-certified `565448994286883713 ∈ S`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 3676 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    (padicValNat 2 n).Coprime 39 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 46 →
    274177 ^ 2 ∣ n → 67280421310721 ∈ S →
    (∀ d ∈ ({48, 80, 96, 112, 144, 176, 192, 208, 240} : Finset ℕ),
      n.factorization 67280421310721 % (2 * d) ≠ d) →
    ((n.factorization 67280421310721 % 64 = 32 ∧ 310081 ∈ S ∧
        ¬ 3 ∣ n.factorization 67280421310721 / 32) ∨
      (n.factorization 67280421310721 % 256 = 128 ∧ 28225793 ∈ S) ∨
      256 ∣ n.factorization 67280421310721) →
    n.factorization 274177 % 16 = 8 →
    565448994286883713 ∈ S →
    padicValNat 2 n ≤ A

/-- Subgoal 4: `128 ∣ n.factorization 274177`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 3676 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
    (∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q) →
    48 ≤ padicValNat 2 n → padicValNat 2 n % 128 = 64 →
    (padicValNat 2 n).Coprime 39 →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → S.card ≤ 46 →
    274177 ^ 2 ∣ n → 67280421310721 ∈ S →
    (∀ d ∈ ({48, 80, 96, 112, 144, 176, 192, 208, 240} : Finset ℕ),
      n.factorization 67280421310721 % (2 * d) ≠ d) →
    ((n.factorization 67280421310721 % 64 = 32 ∧ 310081 ∈ S ∧
        ¬ 3 ∣ n.factorization 67280421310721 / 32) ∨
      (n.factorization 67280421310721 % 256 = 128 ∧ 28225793 ∈ S) ∨
      256 ∣ n.factorization 67280421310721) →
    128 ∣ n.factorization 274177 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩ ⟨A4, hA4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro n hn hnsf S hS hadm1 hadm2 _ h3 h5 h7 h19 hN _ _ h31 _ h223 h607 ha48
    hthick hc4 _ ha hm hQmem _ hP8 hP32 hP64 hP128 hcop39 hQd11 hQ16
  have hfloor : ∀ z ∈ S, 3676 ≤ z := fun z hz => (hadm1 z hz).1
  have hev2 : 2 ∣ n := even_two_of_48 ha48
  obtain ⟨_, _, hc3, hc5⟩ :=
    companion_facts hn hS (fun z hz => le_trans (by norm_num) (hfloor z hz)) hev2 h5 h19
  have hpP : Nat.Prime 274177 := by norm_num
  have hPmem : 274177 ∈ S := (hS 274177).mpr ⟨hpP, by norm_num, hm⟩
  have hdP : 274177 ∣ n := (dvd_pow_self 274177 (by decide : 2 ≠ 0)).trans hm
  have hdQ : 67280421310721 ∣ n :=
    (dvd_pow_self 67280421310721 (by decide : 2 ≠ 0)).trans ((hS 67280421310721).mp hQmem).2.2
  have hSmall2223 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 →
      q ∈ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ) :=
    fun q hqp hqn hlt =>
      small_floor_2223 hn hS ha48 hfloor h3 h5 h7 h19 h31 h223 h607 hqp hqn hlt
  have hBud : ∀ U : Finset ℕ, U ⊆ n.primeFactors →
      (∀ q ∈ U, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607} : Finset ℕ)) →
      (∀ q ∈ U, n.factorization q = 1) →
      4194304 * ∏ q ∈ U, (1 + q) < 4196191 * ∏ q ∈ U, q :=
    fun U hUs hUd hUv =>
      extra_simple_budget hn hS ha48 hfloor h3 h5 h7 h19 h31 h223 h607 hUs hUd hUv
  have hc46 : S.card ≤ 46 :=
    card_le_46 hPmem hQmem (fun z hz => (hadm1 z hz).2) hadm2 hthick
  have hQd9 : ∀ d ∈ ({48, 80, 96, 112, 144, 176, 192, 208, 240} : Finset ℕ),
      n.factorization 67280421310721 % (2 * d) ≠ d := by
    intro d hd
    apply hQd11 d
    simp only [mem_insert, mem_singleton] at hd ⊢
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have kQ16 : n.factorization 67280421310721 % (2 * 16) ≠ 16 :=
    hQd11 16 (by simp only [mem_insert, mem_singleton]; norm_num)
  have kQ64 : n.factorization 67280421310721 % (2 * 64) ≠ 64 :=
    hQd11 64 (by simp only [mem_insert, mem_singleton]; norm_num)
  have hQtrich :
      (n.factorization 67280421310721 % 64 = 32 ∧ 310081 ∈ S ∧
        ¬ 3 ∣ n.factorization 67280421310721 / 32) ∨
      (n.factorization 67280421310721 % 256 = 128 ∧ 28225793 ∈ S) ∨
      256 ∣ n.factorization 67280421310721 := by
    rcases split_eQ_16 hQ16 kQ16 kQ64 with hQ32 | hQ128 | hQ256
    · have h310_dvd : 310081 ∣ 67280421310721 ^ 32 + 1 :=
        dvd_pow_add_one (by push_cast; reduce_mod_char)
      have h310_n : 310081 ∣ n :=
        odd_dvd_of_two_mul (r := 310081) (by norm_num) (by norm_num)
          ((h310_dvd.trans (layer (d := 32) hQ32)).trans (ufac hn prime_67280421310721 hdQ))
      have h310_S : 310081 ∈ S := by
        rcases mem_S_or_next (q := 310081) (q' := 227) hn hS (by norm_num) (by norm_num) h310_n
            (by norm_num) (by norm_num) (by norm_num) with hS310 | h227_n
        · exact hS310
        · exact False.elim (not_dvd_unlisted_2223 hSmall2223 (r := 227)
            (by norm_num) (by norm_num) (by simp only [mem_insert, mem_singleton]; norm_num) h227_n)
      have hno3 : ¬ 3 ∣ n.factorization 67280421310721 / 32 := by
        intro h3q
        have h193_dvd : 193 ∣ 67280421310721 ^ 96 + 1 :=
          dvd_pow_add_one (by push_cast; reduce_mod_char)
        have h193_n : 193 ∣ n :=
          odd_dvd_of_two_mul (r := 193) (by norm_num) (by norm_num)
            ((h193_dvd.trans (pow_32_mul_three_dvd hQ32 h3q)).trans
              (ufac hn prime_67280421310721 hdQ))
        exact not_dvd_unlisted_2223 hSmall2223 (r := 193)
          (by norm_num) (by norm_num) (by simp only [mem_insert, mem_singleton]; norm_num) h193_n
      exact Or.inl ⟨hQ32, h310_S, hno3⟩
    · have h282_dvd : 28225793 ∣ 67280421310721 ^ 128 + 1 :=
        dvd_pow_add_one (by push_cast; reduce_mod_char)
      have h282_n : 28225793 ∣ n :=
        odd_dvd_of_two_mul prime_28225793 (by norm_num)
          ((h282_dvd.trans (layer (d := 128) hQ128)).trans (ufac hn prime_67280421310721 hdQ))
      have h282_S : 28225793 ∈ S :=
        hc3 28225793 prime_28225793 (by norm_num) (by norm_num) h282_n (by norm_num)
      exact Or.inr (Or.inl ⟨hQ128, h282_S⟩)
    · exact Or.inr (Or.inr hQ256)
  rcases split_eP hP8 hP32 hP64 hP128 with hPodd | hPmod4 | hPmod16 | hPdiv128
  · have hd1 : 274177 + 1 ∣ 274177 ^ n.factorization 274177 + 1 := by
      simpa using Odd.nat_add_dvd_pow_add_pow 274177 1 hPodd
    have h137_n : 137089 ∣ n := odd_dvd_of_two_mul (r := 137089) (by norm_num) (by norm_num)
      (((by norm_num : 137089 ∣ 274177 + 1).trans hd1).trans (ufac hn hpP hdP))
    have h137_S : 137089 ∈ S :=
      hc5 137089 (by norm_num) (by norm_num) (by norm_num) h137_n (by norm_num)
    exact (hA1 n hn hnsf S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hN hSmall2223 hBud
      ha48 ha hcop39 hthick hc4 hc46 hm hQmem hQd9 hQtrich hPodd h137_S).trans
      ((le_max_left A1 A2).trans (le_max_left _ _))
  · have h805_n : 805109 ∣ n := odd_dvd_of_two_mul (r := 805109) (by norm_num) (by norm_num)
      (((by norm_num : 805109 ∣ 274177 ^ 2 + 1).trans (layer (d := 2) hPmod4)).trans
        (ufac hn hpP hdP))
    have h805_S : 805109 ∈ S :=
      hc3 805109 (by norm_num) (by norm_num) (by norm_num) h805_n (by norm_num)
    exact (hA2 n hn hnsf S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hN hSmall2223 hBud
      ha48 ha hcop39 hthick hc4 hc46 hm hQmem hQd9 hQtrich hPmod4 h805_S).trans
      ((le_max_right A1 A2).trans (le_max_left _ _))
  · have h565_dvd : 565448994286883713 ∣ 274177 ^ 8 + 1 :=
      dvd_pow_add_one (by push_cast; reduce_mod_char)
    have h565_n : 565448994286883713 ∣ n :=
      odd_dvd_of_two_mul prime_565448994286883713 (by norm_num)
        ((h565_dvd.trans (layer (d := 8) hPmod16)).trans (ufac hn hpP hdP))
    have h565_S : 565448994286883713 ∈ S := by
      rcases mem_S_or_next (q := 565448994286883713) (q' := 61)
          hn hS prime_565448994286883713 (by norm_num) h565_n
          (by norm_num) (by norm_num) (by norm_num) with hS565 | h61_n
      · exact hS565
      · exact False.elim (not_dvd_unlisted_2223 hSmall2223 (r := 61)
          (by norm_num) (by norm_num) (by simp only [mem_insert, mem_singleton]; norm_num) h61_n)
    exact (hA3 n hn hnsf S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hN hSmall2223 hBud
      ha48 ha hcop39 hthick hc4 hc46 hm hQmem hQd9 hQtrich hPmod16 h565_S).trans
      ((le_max_left A3 A4).trans (le_max_right _ _))
  · exact (hA4 n hn hnsf S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 hN hSmall2223 hBud
      ha48 ha hcop39 hthick hc4 hc46 hm hQmem hQd9 hQtrich hPdiv128).trans
      ((le_max_right A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
