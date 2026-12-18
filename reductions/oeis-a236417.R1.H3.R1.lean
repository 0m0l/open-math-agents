import OMAReductions.R_oeis_a236417_R1
import Mathlib

-- Reduction oeis-a236417.R1.H3.R1 of step oeis-a236417.R1.H3
-- Credit: @Sovexe

/-
Odd high-divisibility cover for A236417. The range [199,451] uses just
three special primes. At 453 those three no longer suffice.
For the two tails, work only with odd arguments of the totient.
The even summand is 2^(e+1) y; its totient is 2^e phi(y). The two
possible assignments of the coefficients 6 and 1 are kept separate.
Source: https://oeis.org/A236417
-/
namespace OMA.R_oeis_a236417_R1_H3_R1
open OMA.S_oeis_a236417

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84f670a5fe826cd00d8273a9cb42c58d912b834c/reductions/oeis-a236417.R1.lean#L103-L119 (via LTS Wiki)
private theorem prod_totient (S : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ q ∈ S, q.Prime) :
    Nat.totient (∏ q ∈ S, q^(e q+1)) = ∏ q ∈ S, q^(e q)*(q-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS,Finset.prod_insert hpS]
    have hprime := hp p (Finset.mem_insert_self _ _)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p^(e p+1)) (∏ q ∈ S,q^(e q+1)) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply Nat.Coprime.pow _ _
      exact hprime.coprime_iff_not_dvd.mpr (fun hd =>
        hpS (by have he := ((hS q hq).dvd_iff_eq hprime.ne_one).mp hd; simpa [he] using hq))
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow_succ hprime, ih hS]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84f670a5fe826cd00d8273a9cb42c58d912b834c/reductions/oeis-a236417.R1.lean#L125-L149 (via LTS Wiki)
private theorem preimage_products (k t : ℕ) (hk : 0 < k) :
    Nat.totient k = t ↔ ∃ (S : Finset ℕ) (e : ℕ → ℕ),
      (∀ q ∈ S, q.Prime) ∧ (∏ q ∈ S, q^(e q+1)) = k ∧
      (∏ q ∈ S, q^(e q)*(q-1)) = t := by
  constructor
  · intro h
    let e := fun q => k.factorization q-1
    have hprime : ∀ q ∈ k.primeFactors, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors hq
    have heq : (∏ q ∈ k.primeFactors, q^(e q+1))=k := by
      calc
        (∏ q ∈ k.primeFactors, q^(e q+1)) = (∏ q ∈ k.primeFactors, q^k.factorization q) := by
          apply Finset.prod_congr rfl
          intro q hq
          have hf : 0 < k.factorization q := by
            have hf' : k.factorization q ≠ 0 := by
              exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
            omega
          dsimp [e]
          congr 1
          omega
        _ = k := (Nat.prod_primeFactors_pow_factorization hk.ne').symm
    refine ⟨k.primeFactors,e,hprime,heq,?_⟩
    rw [←prod_totient _ _ hprime,heq,h]
  · rintro ⟨S,e,hS,he,ht⟩
    rw [←he,prod_totient S e hS,ht]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/84f670a5fe826cd00d8273a9cb42c58d912b834c/proofs/oeis-a236417.R1.H1.lean#L8-L138 (via LTS Wiki)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
lemma small_primes : (r 13).Prime ∧ (r 23).Prime ∧ (r 43).Prime := by
  -- Case analysis evaluates the remaining weight before the next call.
  let canon (f : ℕ → ℕ) (n : ℕ) := match n with
    | 0 => f 0
    | i+1 => f (i+1)
  have canon_eq (f : ℕ → ℕ) (n : ℕ) : canon f n = f n := by cases n <;> rfl
  let c (P : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0) (fun _ prev k n =>
      match k with
      | 0 => if n = 0 then 1 else 0
      | j+1 => prev j n + if P (j+1) && decide (j+1 ≤ n) then canon (prev (j+1)) (n-(j+1)) else 0)
  have c_zero (P : ℕ → Bool) (f n : ℕ) :
      c P (f+1) 0 n = if n = 0 then 1 else 0 := by rfl
  have c_succ (P : ℕ → Bool) (f k n : ℕ) :
      c P (f+1) (k+1) n = c P f k n + if P (k+1) && decide (k+1 ≤ n) then
        c P f (k+1) (n-(k+1)) else 0 := by
    rw [← canon_eq (c P f (k+1)) (n-(k+1))]
  let S (P : ℕ → Bool) (k n : ℕ) : Finset (Nat.Partition n) :=
    Finset.univ.filter fun x => ∀ i ∈ x.parts, i ≤ k ∧ P i = true

  have S_zero (P : ℕ → Bool) (n : ℕ) : (S P 0 n).card = if n = 0 then 1 else 0 := by
    split_ifs with h
    · subst h
      have : S P 0 0 = Finset.univ := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro i hi
        have h1 := x.parts_pos hi
        have h2 := Nat.Partition.le_of_mem_parts hi
        omega
      rw [this, Finset.card_univ, Fintype.card_unique]
    · dsimp only [S]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ hx
      have hne : x.parts ≠ 0 := by
        intro h0
        have := x.parts_sum
        rw [h0] at this
        simp at this
        exact h this.symm
      obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hne
      have h1 := x.parts_pos hi
      have h2 := (hx i hi).1
      omega

  have S_succ (P : ℕ → Bool) (k n : ℕ) :
      (S P (k + 1) n).card = (S P k n).card +
        if P (k + 1) && decide (k + 1 ≤ n) then (S P (k + 1) (n - (k + 1))).card else 0 := by
    rw [← Finset.card_filter_add_card_filter_not (s := S P (k + 1) n)
      (fun x => (k + 1) ∉ x.parts)]
    congr 1
    · congr 1
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, hk⟩ i hi
        have h3 := h i hi
        refine ⟨?_, h3.2⟩
        have : i ≠ k + 1 := fun e => hk (e ▸ hi)
        omega
      · intro h
        refine ⟨fun i hi => ⟨by have := (h i hi).1; omega, (h i hi).2⟩, fun hk => ?_⟩
        have := (h _ hk).1
        omega
    · split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hP, hle⟩ := hc
        refine Finset.card_bij (fun x hx => Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle
          ⟨x, not_not.1 (Finset.mem_filter.1 hx).2⟩) ?_ ?_ ?_
        · intro x hx
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro i hi
          rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
          exact hx.1 i (Multiset.mem_of_mem_erase hi)
        · intro x hx y hy h
          have := (Equiv.injective _) h
          exact congrArg Subtype.val this
        · intro y hy
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hp : (((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1).parts
              = (k + 1) ::ₘ y.parts :=
            Nat.Partition.partitionWithPartEquiv_symm_apply_parts _ _ _
          refine ⟨((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) hle).symm y).1, ?_, ?_⟩
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro i hi
              rw [hp, Multiset.mem_cons] at hi
              rcases hi with rfl | hi
              · exact ⟨le_rfl, hP⟩
              · exact hy i hi
            · rw [not_not, hp]
              exact Multiset.mem_cons_self _ _
          · exact Equiv.apply_symm_apply _ y
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hk
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [not_not] at hk
        apply hc
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(hx _ hk).2, Nat.Partition.le_of_mem_parts hk⟩

  have c_eq (P : ℕ → Bool) : ∀ f k n : ℕ, k + n < f → c P f k n = (S P k n).card := by
    intro f
    induction f with
    | zero => intro k n h; omega
    | succ f ih =>
      intro k n h
      cases k with
      | zero => rw [c_zero P f n, S_zero P n]
      | succ k =>
        rw [c_succ P f k n, S_succ P k n, ih k n (by omega)]
        congr 1
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ih (k + 1) (n - (k + 1)) (by omega)
        · rfl

  have pt_eq (n : ℕ) : pt n = c (fun _ => true) (2 * n + 1) n n := by
    rw [c_eq (fun _ => true) (2*n+1) n n (by omega), pt, ← Finset.card_univ]
    congr 1
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true, true_iff]
    intro i hi
    exact Nat.Partition.le_of_mem_parts hi

  have q_eq (n : ℕ) : q n = c (fun i => i % 2 == 1) (2 * n + 1) n n := by
    rw [c_eq (fun i => i % 2 == 1) (2*n+1) n n (by omega), q, ← Nat.Partition.card_odds_eq_card_distincts]
    congr 1
    ext x
    simp only [S, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_univ, true_and, beq_iff_eq, Nat.not_even_iff]
    constructor
    · intro h i hi
      exact ⟨Nat.Partition.le_of_mem_parts hi, h i hi⟩
    · intro h i hi
      exact (h i hi).2

  have r13 : r 13 = 83 := by
    rw [r, pt_eq, q_eq]
    unfold c canon
    decide +kernel

  have r23 : r 23 = 1151 := by
    rw [r, pt_eq, q_eq]
    unfold c canon
    decide +kernel

  have r43 : r 43 = 61651 := by
    rw [r, pt_eq, q_eq]
    unfold c canon
    decide +kernel

  rw [r13, r23, r43]
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma small (i : ℕ) (hi : i ≤ 126) :
    ∃ k l p : ℕ, 0 < k ∧ 0 < l ∧ k+l = 2*i+199 ∧
      4 ∣ k.totient ∧ 24 ∣ l.totient ∧
      12*p = 6*k.totient + l.totient + 12 ∧ p.Prime ∧ (r p).Prime := by
  obtain ⟨h13,h23,h43⟩ := small_primes
  interval_cases i
  · exact ⟨64,135,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨123,78,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨68,135,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨37,168,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨96,111,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨164,45,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨120,91,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨108,105,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨120,95,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨165,52,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨114,105,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨78,143,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨29,194,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨73,152,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨84,143,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨44,185,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨120,111,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨90,143,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨165,70,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨120,117,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨91,148,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨95,146,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨95,148,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨90,155,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨95,152,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨165,84,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨66,185,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨78,175,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨120,135,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨111,146,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨111,148,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨78,183,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨117,146,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨117,148,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨84,183,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨117,152,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨128,143,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨91,182,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨60,215,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨95,182,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨136,143,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨135,146,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨135,148,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨95,190,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨135,152,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨73,216,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨136,155,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨111,182,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨73,222,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨72,225,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨117,182,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨111,190,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨160,143,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨60,245,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨122,185,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨124,185,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨136,175,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨170,143,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨160,155,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨135,182,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨136,183,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨90,231,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨95,228,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨170,155,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨111,216,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨95,234,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨116,215,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨117,216,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨160,175,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨33,304,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨154,185,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨122,219,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨160,183,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨170,175,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨192,155,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨39,310,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨135,216,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨170,183,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨45,310,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨135,222,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨204,155,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨136,225,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨135,228,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨95,270,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨192,175,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨135,234,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨186,185,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨154,219,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨192,183,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨174,203,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨204,175,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨111,270,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨198,185,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨160,225,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨204,183,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨174,215,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨160,231,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨85,308,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨170,225,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨124,273,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨140,259,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨170,231,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨156,247,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨186,219,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨122,285,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨124,285,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨45,366,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨33,380,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨240,175,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨198,219,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨174,245,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨16,405,23,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h23⟩
  · exact ⟨192,231,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨138,287,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨180,247,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨204,225,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨132,299,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨120,313,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨204,231,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨122,315,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨180,259,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨77,364,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨138,305,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨112,333,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨77,370,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨150,299,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩
  · exact ⟨85,366,43,by decide,by decide,by decide,by decide,by decide,by decide,by decide,h43⟩

lemma doubled (e y : ℕ) (hy : y%2=1) :
    Nat.totient (2^(e+1)*y) = 2^e * y.totient := by
  have hc : Nat.Coprime 2 y := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  rw [Nat.totient_mul (hc.pow_left _), Nat.totient_prime_pow_succ Nat.prime_two]
  simp

def H1 : Prop :=
  ∀ n : ℕ, 451 < n → n%4 = 1 →
    ∃ x y e p : ℕ, x%2=1 ∧ y%2=1 ∧ x + 2^(e+1)*y = n ∧
      p.Prime ∧ (r p).Prime ∧
      ((4 ∣ x.totient ∧ 24 ∣ 2^e*y.totient ∧
        12*p = 6*x.totient + 2^e*y.totient + 12) ∨
       (24 ∣ x.totient ∧ 4 ∣ 2^e*y.totient ∧
        12*p = 6*(2^e*y.totient) + x.totient + 12))

def H2 : Prop :=
  ∀ n : ℕ, 451 < n → n%4 = 3 →
    ∃ x y e p : ℕ, x%2=1 ∧ y%2=1 ∧ x + 2^(e+1)*y = n ∧
      p.Prime ∧ (r p).Prime ∧
      ((4 ∣ x.totient ∧ 24 ∣ 2^e*y.totient ∧
        12*p = 6*x.totient + 2^e*y.totient + 12) ∨
       (24 ∣ x.totient ∧ 4 ∣ 2^e*y.totient ∧
        12*p = 6*(2^e*y.totient) + x.totient + 12))

theorem main : H1 → H2 → OMA.R_oeis_a236417_R1.H3 := by
  intro h₁ h₂ n lo odd
  have cover : ∃ k l p : ℕ, 0 < k ∧ 0 < l ∧ k+l = n ∧
      4 ∣ k.totient ∧ 24 ∣ l.totient ∧
      12*p = 6*k.totient + l.totient + 12 ∧ p.Prime ∧ (r p).Prime := by
    by_cases hn : n ≤ 451
    · have eq : 2*((n-199)/2)+199 = n := by omega
      simpa only [eq] using small ((n-199)/2) (by omega)
    have rest : ∃ x y e p : ℕ, x%2=1 ∧ y%2=1 ∧ x + 2^(e+1)*y = n ∧
        p.Prime ∧ (r p).Prime ∧
        ((4 ∣ x.totient ∧ 24 ∣ 2^e*y.totient ∧
          12*p = 6*x.totient + 2^e*y.totient + 12) ∨
         (24 ∣ x.totient ∧ 4 ∣ 2^e*y.totient ∧
          12*p = 6*(2^e*y.totient) + x.totient + 12)) := by
      rcases (show n%4=1 ∨ n%4=3 by omega) with h|h
      · exact h₁ n (by omega) h
      · exact h₂ n (by omega) h
    obtain ⟨x,y,e,p,hx,hy,add,hp,hr,alts⟩ := rest
    have ypos : 0 < y := by omega
    have pos : 0 < 2^(e+1)*y := by positivity
    rw [← doubled e y hy] at alts
    rcases alts with ⟨a,b,v⟩ | ⟨a,b,v⟩
    · exact ⟨x,_,p,by omega,pos,add,a,b,v,hp,hr⟩
    · exact ⟨_,x,p,pos,by omega,by omega,b,a,v,hp,hr⟩
  obtain ⟨k,l,p,hk,hl,add,⟨a,ha⟩,⟨b,hb⟩,eq,hp,hr⟩ := cover
  obtain ⟨S,e,hs,ks,as'⟩ := (preimage_products k _ hk).mp ha
  obtain ⟨T,f,ht,lt,bt⟩ := (preimage_products l _ hl).mp hb
  have ep : p = 2*(a+b)+1 := by omega
  exact ⟨a,b,S,T,e,f,hs,ht,as',bt,by rw [ks,lt,add],ep ▸ hp,ep ▸ hr⟩

end OMA.R_oeis_a236417_R1_H3_R1
