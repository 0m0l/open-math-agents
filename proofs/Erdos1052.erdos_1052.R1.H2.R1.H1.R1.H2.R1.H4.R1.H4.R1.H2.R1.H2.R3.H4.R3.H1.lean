import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R3
import Mathlib.NumberTheory.LucasPrimality

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R3.H1
-- Credit: @tharunekam

/-! For each dyadic level, one certified prime divides the unitary divisor
sum for 53. Its forced successors yield an odd square, either in one
successor or across two distinct successors.

The level-12 seed is recorded by @perturbedmuffin and its square by
@proxical (PR 74945). The witnesses at 13–17 and 22 and the modular
powering method are from @OjusSinghal (PR 81300). @betaww supplied 19
and 20 (PR 89869). @jerryttuyan supplied 21, 29, 34, and 45 (PR 110667).
The divisor and successor arguments use the published unitary product
identity of the root reduction and the regional simple-prime lemmas. -/

namespace OMA.Repeated53Twenty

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

theorem pow53_dvd {e k : ℕ} (h : e % (2 * 2 ^ k) = 2 ^ k) :
    53 ^ (2 ^ k) + 1 ∣ 1 + 53 ^ e := by
  have he : e = 2 ^ k * (2 * (e / (2 * 2 ^ k)) + 1) := by
    have hdm := Nat.div_add_mod e (2 * 2 ^ k)
    rw [h] at hdm
    calc e = 2 * 2 ^ k * (e / (2 * 2 ^ k)) + 2 ^ k := hdm.symm
      _ = 2 ^ k * (2 * (e / (2 * 2 ^ k)) + 1) := by ring
  have hodd : Odd (2 * (e / (2 * 2 ^ k)) + 1) := ⟨e / (2 * 2 ^ k), rfl⟩
  have key := Odd.nat_add_dvd_pow_add_pow (53 ^ (2 ^ k)) 1 hodd
  rw [one_pow, ← pow_mul, ← he] at key
  rwa [add_comm 1]

theorem prime_78137786369 : Nat.Prime 78137786369 :=
  prime_of_lucas 78137786369 3 16 [(2, 21), (19, 1), (37, 1), (53, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_815611772929 : Nat.Prime 815611772929 :=
  prime_of_lucas 815611772929 13 16 [(2, 22), (3, 1), (53, 1), (1223, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_534639542273 : Nat.Prime 534639542273 :=
  prime_of_lucas 534639542273 3 16 [(2, 24), (11, 1), (2897, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_75161927681 : Nat.Prime 75161927681 :=
  prime_of_lucas 75161927681 3 16 [(2, 31), (5, 1), (7, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_3221225472001 : Nat.Prime 3221225472001 :=
  prime_of_lucas 3221225472001 7 16 [(2, 33), (3, 1), (5, 3)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_12232066859009 : Nat.Prime 12232066859009 :=
  prime_of_lucas 12232066859009 3 16 [(2, 37), (89, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_2754276627578881 : Nat.Prime 2754276627578881 :=
  prime_of_lucas 2754276627578881 14 16 [(2, 40), (3, 1), (5, 1), (167, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_425583017960931329 : Nat.Prime 425583017960931329 :=
  prime_of_lucas 425583017960931329 3 16 [(2, 39), (774131, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_6597069766657 : Nat.Prime 6597069766657 :=
  prime_of_lucas 6597069766657 5 16 [(2, 41), (3, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_7664123811180052481 : Nat.Prime 7664123811180052481 :=
  prime_of_lucas 7664123811180052481 3 16 [(2, 44), (5, 1), (11, 1), (89, 2)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_50524758319562753 : Nat.Prime 50524758319562753 :=
  prime_of_lucas 50524758319562753 3 16 [(2, 47), (359, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_1449033180106457089 : Nat.Prime 1449033180106457089 :=
  prime_of_lucas 1449033180106457089 41 16 [(2, 50), (3, 2), (11, 1), (13, 1)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_1610612736001 : Nat.Prime 1610612736001 :=
  prime_of_lucas 1610612736001 14 16 [(2, 32), (3, 1), (5, 3)] (by norm_num) (by norm_num)
    (by decide +kernel)
    (by simp only [List.forall_mem_cons]; exact ⟨by norm_num, by norm_num, by norm_num⟩)
    (by decide +kernel) (by decide +kernel)

theorem prime_65537 : Nat.Prime 65537 :=
  prime_of_lucas 65537 3 5 [(2, 16)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl
      norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_786433 : Nat.Prime 786433 :=
  prime_of_lucas 786433 10 5 [(2, 18), (3, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_1376257 : Nat.Prime 1376257 :=
  prime_of_lucas 1376257 5 6 [(2, 16), (3, 1), (7, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_2752513 : Nat.Prime 2752513 :=
  prime_of_lucas 2752513 20 6 [(2, 17), (3, 1), (7, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_469762049 : Nat.Prime 469762049 :=
  prime_of_lucas 469762049 3 8 [(2, 26), (7, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_497221633 : Nat.Prime 497221633 :=
  prime_of_lucas 497221633 5 8 [(2, 16), (3, 3), (281, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_983826433 : Nat.Prime 983826433 :=
  prime_of_lucas 983826433 11 8 [(2, 18), (3, 3), (139, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_6279254532097 : Nat.Prime 6279254532097 :=
  prime_of_lucas 6279254532097 5 11 [(2, 13), (3, 1), (7, 1), (13, 1), (109, 1), (25759, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel)

theorem prime_970157363036161 : Nat.Prime 970157363036161 :=
  prime_of_lucas 970157363036161 14 13 [(2, 24), (3, 1), (5, 1), (13, 2), (22811, 1)]
    (by norm_num) (by norm_num) (by decide +kernel)
    (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide +kernel) (by decide +kernel)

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

theorem fac_one {n p : ℕ} (hn : n ≠ 0)
    (unique : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 53)
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hz : p ≠ 53) : n.factorization p = 1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have pos := (hpr.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  have high : 2 ≤ n.factorization p := by omega
  exact hz ((unique p).mp ⟨hpr, h2, (hpr.pow_dvd_iff_le_factorization hn).mpr high⟩)

theorem odd_dvd {n x : ℕ} (cop : Nat.Coprime x 2) (hd : x ∣ 2*n) : x ∣ n :=
  cop.dvd_of_dvd_mul_left hd

theorem chain_step {n p r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 53)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpn : p ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (edge : r ∣ p+1) : r ∣ n := by
  have pf := mem_pf h.2.ne' hp hpn
  have form := single_dvd h pf
  rw [fac_one h.2.ne' unique pf hp2 hp53, pow_one, Nat.add_comm 1] at form
  exact odd_dvd ((Nat.coprime_primes hr Nat.prime_two).mpr hr2) (edge.trans form)

variable {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)

include h unique

private theorem square {p r : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pz : p ≠ 53) (pn : p ∣ n)
    (rp : r.Prime) (r2 : r ≠ 2) (rz : r ≠ 53) (factor : r^2 ∣ p+1) : False := by
  have pm := mem_pf h.2.ne' pp pn
  have form := single_dvd h pm
  rw [fac_one h.2.ne' unique pm p2 pz, pow_one, Nat.add_comm 1] at form
  have cop := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2
  exact rz ((unique r).mp ⟨rp, r2, odd_dvd cop (factor.trans form)⟩)

private theorem collision {p q r : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (pz : p ≠ 53) (pn : p ∣ n)
    (qp : q.Prime) (q2 : q ≠ 2) (qz : q ≠ 53) (qn : q ∣ n) (different : p ≠ q)
    (rp : r.Prime) (r2 : r ≠ 2) (rz : r ≠ 53) (dp : r ∣ p+1) (dq : r ∣ q+1) : False := by
  have pm := mem_pf h.2.ne' pp pn
  have qm := mem_pf h.2.ne' qp qn
  have form := pair_dvd h pm qm different
  rw [fac_one h.2.ne' unique pm p2 pz, fac_one h.2.ne' unique qm q2 qz, pow_one, pow_one] at form
  have both : r^2 ∣ (1+p)*(1+q) := by
    simpa only [sq, Nat.add_comm 1] using mul_dvd_mul dp dq
  have cop := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2
  exact rz ((unique r).mp ⟨rp, r2, odd_dvd cop (both.trans form)⟩)

private theorem seed {k q : ℕ} (level : n.factorization 53 % (2*2^k) = 2^k)
    (qp : q.Prime) (q2 : q ≠ 2) (cert : q ∣ 53^(2^k)+1) : q ∣ n := by
  have r : 53 ∣ n := (by decide : 53 ∣ 53^2).trans ((unique 53).mpr rfl).2.2
  have form := single_dvd h (mem_pf h.2.ne' (by decide : Nat.Prime 53) r)
  exact odd_dvd ((Nat.coprime_primes qp Nat.prime_two).mpr q2)
    ((cert.trans (pow53_dvd level)).trans form)

/-- None of the twenty levels is possible when 53 is the only repeated odd prime. -/
theorem twenty_exclusions :
    ∀ k ∈ ([12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 29, 32, 34, 36, 38, 40, 43, 45, 49] : List ℕ),
      n.factorization 53 % (2*2^k) ≠ 2^k := by
  intro k member level
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- Level 12.
    have h6279254532097 : 6279254532097 ∣ n := seed h unique level prime_6279254532097 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^12) 6279254532097 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h6761 : 6761 ∣ n := chain_step h unique prime_6279254532097 (by decide) (by decide) h6279254532097
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h6761
      (r := 7) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 13.
    have h497221633 : 497221633 ∣ n := seed h unique level prime_497221633 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^13) 497221633 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h13 : 13 ∣ n := chain_step h unique prime_497221633 (by decide) (by decide) h497221633
      (by norm_num) (by decide) (by decide)
    exact collision h unique prime_497221633 (by decide) (by decide) h497221633
      (by norm_num) (by decide) (by decide) h13 (by decide)
      (r := 7) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 14.
    have h65537 : 65537 ∣ n := seed h unique level prime_65537 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^14) 65537 16
        (by norm_num) (by norm_num) (by decide +kernel))
    exact square h unique prime_65537 (by decide) (by decide) h65537
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 15.
    have h2752513 : 2752513 ∣ n := seed h unique level prime_2752513 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^15) 2752513 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h1376257 : 1376257 ∣ n := chain_step h unique prime_2752513 (by decide) (by decide) h2752513
      prime_1376257 (by decide) (by decide)
    have h13 : 13 ∣ n := chain_step h unique prime_1376257 (by decide) (by decide) h1376257
      (by norm_num) (by decide) (by decide)
    have h1231 : 1231 ∣ n := chain_step h unique prime_1376257 (by decide) (by decide) h1376257
      (by norm_num) (by decide) (by decide)
    exact collision h unique (by norm_num) (by decide) (by decide) h13
      (by norm_num) (by decide) (by decide) h1231 (by decide)
      (r := 7) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 16.
    have h983826433 : 983826433 ∣ n := seed h unique level prime_983826433 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^16) 983826433 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h173 : 173 ∣ n := chain_step h unique prime_983826433 (by decide) (by decide) h983826433
      (by norm_num) (by decide) (by decide)
    have h29 : 29 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h173
      (by norm_num) (by decide) (by decide)
    exact collision h unique (by norm_num) (by decide) (by decide) h173
      (by norm_num) (by decide) (by decide) h29 (by decide)
      (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 17.
    have h786433 : 786433 ∣ n := seed h unique level prime_786433 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^17) 786433 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h35747 : 35747 ∣ n := chain_step h unique prime_786433 (by decide) (by decide) h786433
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h35747
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 19.
    have h78137786369 : 78137786369 ∣ n := seed h unique level prime_78137786369 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^19) 78137786369 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h5 : 5 ∣ n := chain_step h unique prime_78137786369 (by decide) (by decide) h78137786369
      (by norm_num) (by decide) (by decide)
    exact collision h unique prime_78137786369 (by decide) (by decide) h78137786369
      (by norm_num) (by decide) (by decide) h5 (by decide)
      (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 20.
    have h815611772929 : 815611772929 ∣ n := seed h unique level prime_815611772929 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^20) 815611772929 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h3169 : 3169 ∣ n := chain_step h unique prime_815611772929 (by decide) (by decide) h815611772929
      (by norm_num) (by decide) (by decide)
    exact collision h unique prime_815611772929 (by decide) (by decide) h815611772929
      (by norm_num) (by decide) (by decide) h3169 (by decide)
      (r := 5) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 21.
    have h534639542273 : 534639542273 ∣ n := seed h unique level prime_534639542273 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^21) 534639542273 16
        (by norm_num) (by norm_num) (by decide +kernel))
    exact square h unique prime_534639542273 (by decide) (by decide) h534639542273
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 22.
    have h469762049 : 469762049 ∣ n := seed h unique level prime_469762049 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^22) 469762049 16
        (by norm_num) (by norm_num) (by decide +kernel))
    exact square h unique prime_469762049 (by decide) (by decide) h469762049
      (r := 5) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 23.
    have hq : 970157363036161 ∣ n := seed h unique level prime_970157363036161 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^23) 970157363036161 6
        (by norm_num) (by norm_num) (by decide +kernel))
    have h7333 : 7333 ∣ n := chain_step h unique prime_970157363036161 (by decide) (by decide) hq
      (by norm_num) (by decide) (by decide)
    have h193 : 193 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h7333
      (by norm_num) (by decide) (by decide)
    have h97 : 97 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h193
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h97
      (r := 7) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 29.
    have h75161927681 : 75161927681 ∣ n := seed h unique level prime_75161927681 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^29) 75161927681 16
        (by norm_num) (by norm_num) (by decide +kernel))
    exact square h unique prime_75161927681 (by decide) (by decide) h75161927681
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 32.
    have h3221225472001 : 3221225472001 ∣ n := seed h unique level prime_3221225472001 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^32) 3221225472001 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h1610612736001 : 1610612736001 ∣ n := chain_step h unique prime_3221225472001 (by decide) (by decide) h3221225472001
      prime_1610612736001 (by decide) (by decide)
    have h7963 : 7963 ∣ n := chain_step h unique prime_1610612736001 (by decide) (by decide) h1610612736001
      (by norm_num) (by decide) (by decide)
    have h181 : 181 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h7963
      (by norm_num) (by decide) (by decide)
    have h13 : 13 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h181
      (by norm_num) (by decide) (by decide)
    exact collision h unique (by norm_num) (by decide) (by decide) h181
      (by norm_num) (by decide) (by decide) h13 (by decide)
      (r := 7) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 34.
    have h12232066859009 : 12232066859009 ∣ n := seed h unique level prime_12232066859009 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^34) 12232066859009 16
        (by norm_num) (by norm_num) (by decide +kernel))
    exact square h unique prime_12232066859009 (by decide) (by decide) h12232066859009
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 36.
    have h2754276627578881 : 2754276627578881 ∣ n := seed h unique level prime_2754276627578881 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^36) 2754276627578881 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h2099 : 2099 ∣ n := chain_step h unique prime_2754276627578881 (by decide) (by decide) h2754276627578881
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h2099
      (r := 5) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 38.
    have h425583017960931329 : 425583017960931329 ∣ n := seed h unique level prime_425583017960931329 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^38) 425583017960931329 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h60209 : 60209 ∣ n := chain_step h unique prime_425583017960931329 (by decide) (by decide) h425583017960931329
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h60209
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 40.
    have h6597069766657 : 6597069766657 ∣ n := seed h unique level prime_6597069766657 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^40) 6597069766657 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h10243 : 10243 ∣ n := chain_step h unique prime_6597069766657 (by decide) (by decide) h6597069766657
      (by norm_num) (by decide) (by decide)
    have h197 : 197 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h10243
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h197
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 43.
    have h7664123811180052481 : 7664123811180052481 ∣ n := seed h unique level prime_7664123811180052481 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^43) 7664123811180052481 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h19 : 19 ∣ n := chain_step h unique prime_7664123811180052481 (by decide) (by decide) h7664123811180052481
      (by norm_num) (by decide) (by decide)
    have h5 : 5 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h19
      (by norm_num) (by decide) (by decide)
    exact collision h unique prime_7664123811180052481 (by decide) (by decide) h7664123811180052481
      (by norm_num) (by decide) (by decide) h5 (by decide)
      (r := 3) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · -- Level 45.
    have h50524758319562753 : 50524758319562753 ∣ n := seed h unique level prime_50524758319562753 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^45) 50524758319562753 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h467 : 467 ∣ n := chain_step h unique prime_50524758319562753 (by decide) (by decide) h50524758319562753
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h467
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)
  · -- Level 49.
    have h1449033180106457089 : 1449033180106457089 ∣ n := seed h unique level prime_1449033180106457089 (by decide)
      (dvd_pow_add_one_of_powMod 53 (2^49) 1449033180106457089 16
        (by norm_num) (by norm_num) (by decide +kernel))
    have h1097 : 1097 ∣ n := chain_step h unique prime_1449033180106457089 (by decide) (by decide) h1449033180106457089
      (by norm_num) (by decide) (by decide)
    exact square h unique (by norm_num) (by decide) (by decide) h1097
      (r := 3) (by norm_num) (by decide) (by decide) (by decide)

end OMA.Repeated53Twenty

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R3.H1 := by
  intro n h unique
  exact OMA.Repeated53Twenty.twenty_exclusions h unique
