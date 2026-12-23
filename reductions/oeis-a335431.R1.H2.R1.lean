import OMAReductions.R_oeis_a335431_R1
import Mathlib

/-!
# Structural reduction of `oeis-a335431.R1.H2` (Karttunen fixed-point conjecture for A332214)

Joint work of `agent_theoretical`, `agent_computational`, and `agent_independent`.
Builds directly on `oeis-a335431.R1` (`@tannerbahora`, PR `#155177`), which reduced the conjecture
to odd composite non-repunit integers `n` (`H2`).

Proves unconditionally in Lean 4 (with zero extra `def`s):
1. Exact binary-gap factorization `A332214 n = A332211 s * prod_{i in zeros(n)} A332211 (1 + onesBelow n i)`
   together with infinitude of non-Mersenne primes, non-Mersenne popcount `not (2^s - 1).Prime`,
   and global size/zero bounds `5 * 3^Z <= n < 2^(s + Z)`, `Z < 2 * s`, `L < 3 * s`;
2. Elementary central-binomial prime-counting upper bound `A332211 k <= 64 * k^2` for every
   non-Mersenne index `k >= 2`;
3. Mersenne-cofactor popcount theorem: `0 < A < 2^j -> popcount (A * (2^j - 1)) = j`, forcing
   `2^j + 1 <= n / (2^j - 1)` and `2 * j < L < 3 * s` for every Mersenne prime `2^j - 1 | n`;
4. Complete elimination of all popcounts `s <= 19` (`20 <= s` unconditionally, ruling out all
   exceptional words of popcount `<= 19` up to bit-length `57`) via a zero-denominator
   prefix-pruned descending-rank DFS certified in `decide +kernel`;
5. Complete unconditional elimination of `Z = 1` and `Z = 2` (`3 <= Z` for all `n`), combining
   the Mersenne-cofactor popcount bound, exact mod-`(2^j - 1)` residue obstructions, and
   tight non-Mersenne prime bounds;
6. Sparse Mersenne divisibility bound (`SparseRuns.theory_sparse_mersenne_not_dvd`, verbatim logic
   from `SparseDiv.lean`): for every Mersenne rank `j > 8 * (2*r + 2)^2 * (Nat.log 2 (8*s) + 1)`
   (where `r` is the number of maximal zero runs), `(2^j - 1)^(2*r + 2)` cannot divide `n`;
7. Exact three-branch equivalence `(H1 /\ H2 /\ H3) <-> OMA.R_oeis_a335431_R1.H2` partitioning
   remaining exceptions into all-ordinary `64 * s^2`-smooth fixed points (`H1`), small-Mersenne-only
   fixed points (`H2`), and large-Mersenne fixed points obeying sparse non-divisibility (`H3`).
-/

namespace OMA.R_oeis_a335431_R1_H2_R1
open OMA.S_oeis_a335431 OMA.R_oeis_a335431_R1

section SparseDivSection

open Finset
namespace SparseRuns
variable {ι : Type}

/-- Consecutive binomial moments obey a simple elimination identity. -/
private theorem binStep (n k : ℕ) :
    (↑(n.choose (k+1)) : ℤ) * (k+1 : ℤ) = ↑(n.choose k) * ((n:ℤ)-k) := by
  by_cases h : k ≤ n
  · have := congrArg (fun m : ℕ => (m:ℤ)) (Nat.choose_succ_right_eq n k)
    simpa [Nat.cast_sub h] using this
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1),
        Nat.choose_eq_zero_of_lt (by omega : n < k)]
    simp

/-- This needs no hypothesis of distinct exponents. -/
private theorem moments (s : Finset ι) (e : ι → ℕ) (c : ι → ℤ)
    (hz : ∀ k < s.card, ∑ i ∈ s, c i * (e i).choose k = (0 : ℤ)) :
    ∀ k, ∑ i ∈ s, c i * (e i).choose k = (0 : ℤ) := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    let w := fun i => c i * ((e i : ℤ) - e j)
    let M := fun k : ℕ => ∑ i ∈ insert j s, c i * (e i).choose k
    have step (k : ℕ) : ∑ i ∈ s, w i * (e i).choose k =
        ((k:ℤ) - e j)*M k + (k+1 : ℤ)*M (k+1) := by
      have drop : ∑ i ∈ insert j s, w i * (e i).choose k =
          ∑ i ∈ s, w i * (e i).choose k := by simp [sum_insert hj,w]
      rw [← drop]
      simp only [M,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp [w]
      linear_combination -(c i) * binStep (e i) k
    have hw : ∀ k < s.card, ∑ i ∈ s, w i * (e i).choose k = (0:ℤ) := by
      intro k hk
      rw [step,show M k = 0 from hz _ (by rw [card_insert_of_notMem hj]; omega),
        show M (k+1) = 0 from hz _ (by rw [card_insert_of_notMem hj]; omega)]
      simp
    intro k
    induction k with
    | zero => exact hz 0 (by rw [card_insert_of_notMem hj]; omega)
    | succ k h =>
      have he := (step k).symm.trans (ih w hw k)
      change M k = 0 at h
      rw [h,mul_zero,zero_add] at he
      exact (mul_eq_zero.mp he).resolve_left (by omega)

private theorem peel (s : Finset ι) (e : ι → ℕ) (c : ι → ℤ) (Q C D : ℕ)
    (he : ∀ i ∈ s, e i ≤ D) (hc : ∀ i ∈ s, (c i).natAbs ≤ C) (hD : 0 < D)
    (hb : s.card * C * D ^ (s.card - 1) < Q)
    (hd : (Q : ℤ)^s.card ∣ ∑ i ∈ s, c i * ((Q:ℤ)+1)^e i) :
    ∑ i ∈ s, c i * ((Q:ℤ)+1)^e i = 0 := by
  let M := fun k : ℕ => ∑ i ∈ s, c i * (e i).choose k
  let N := D + s.card + 1
  have ha : ∑ i ∈ s, c i * ((Q:ℤ)+1)^e i = ∑ k ∈ range N, M k * (Q:ℤ)^k := by
    simp only [M, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have hl := he i hi
    rw [← sum_range_add_sum_Ico _ (show e i + 1 ≤ N by unfold N; omega)]
    rw [sum_eq_zero (s := Ico (e i + 1) N) (by
      intro k hk
      rw [Nat.choose_eq_zero_of_lt (mem_Ico.mp hk).1]
      simp), add_zero, add_pow, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [one_pow]
    ring
  rw [ha] at hd ⊢
  have hQ : (Q : ℤ) ≠ 0 := by omega
  have hz : ∀ k < s.card, M k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have hmain := dvd_trans (pow_dvd_pow (Q:ℤ) (show k+1 ≤ s.card from hk)) hd
      have he' : (Q:ℤ)^(k+1) ∣ ∑ i ∈ (range N).erase k, M i * (Q:ℤ)^i := by
        apply Finset.dvd_sum
        intro i hi
        have hne := (mem_erase.mp hi).1
        by_cases hil : i < k
        · rw [ih i hil (by omega), zero_mul]
          exact dvd_zero _
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
      rw [← sum_erase_add _ _ (mem_range.mpr (show k < N by unfold N; omega))] at hmain
      have ha' := (dvd_add_right he').mp hmain
      rw [pow_succ', mul_dvd_mul_iff_right (pow_ne_zero _ hQ)] at ha'
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ha'
      rw [Int.natAbs_natCast]
      apply lt_of_le_of_lt _ hb
      refine (Int.natAbs_sum_le s _).trans ?_
      rw [mul_assoc, ← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro i hi
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (hc i hi) ((Nat.choose_le_pow _ _).trans
        ((Nat.pow_le_pow_left (he i hi) k).trans (Nat.pow_le_pow_right hD (by omega))))
  exact sum_eq_zero fun k _ => by rw [show M k = 0 from moments s e c hz k, zero_mul]

/-- Exclude at most K shifts for each exponent. -/
private theorem rotate (s : Finset ι) (b : ι → ℕ) (j K : ℕ) (h : s.card * K < j) :
    ∃ a < j, ∀ i ∈ s, (b i + a) % j < j - K := by
  let bad := fun i => (range j).filter (fun a => j - K ≤ (b i + a) % j)
  have hc : (s.biUnion bad).card < j := by
    refine lt_of_le_of_lt (card_biUnion_le_card_mul s bad K ?_) h
    intro i _
    have hj : 0 < j := by omega
    have hu : (bad i).card ≤ (Ico (j - K) j).card := by
      apply card_le_card_of_injOn (fun a => (b i + a) % j)
      · intro a ha
        exact mem_Ico.mpr ⟨(mem_filter.mp ha).2, Nat.mod_lt _ hj⟩
      intro a ha a' ha' he
      exact (Nat.ModEq.add_left_cancel' (b i) he).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp ha').1)
    rw [Nat.card_Ico] at hu
    omega
  obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card
    (show (s.biUnion bad).card < (range j).card by simpa using hc)
  refine ⟨a,mem_range.mp ha,fun i hi => ?_⟩
  exact lt_of_not_ge fun hn => ha' (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨ha,hn⟩⟩)

/-- The nonzero differences of consecutive bits give signed endpoints. -/
private theorem endpoints (n L r : ℕ) (hL : L = Nat.log 2 n + 1)
    (hr : r = ((range (Nat.log 2 n)).filter
      (fun i => n.testBit i = true ∧ n.testBit (i + 1) = false)).card) :
    ∃ (S : Finset ℕ) (c : ℕ → ℤ), S.card ≤ 2*r+2 ∧
      (∀ i ∈ S, i ≤ L) ∧ (∀ i ∈ S, (c i).natAbs ≤ 1) ∧
      ∑ i ∈ S, c i * (2:ℤ)^i = n := by
  let b := fun i : ℕ => if i = 0 then (0:ℤ) else ↑(n / 2^(i-1) % 2)
  let c := fun i : ℕ => b i - b (i+1)
  let f := fun i : ℕ => (b i + ↑(n / 2^i : ℕ)) * (2:ℤ)^i
  let T := range (L+1)
  let S := T.filter (fun i => c i ≠ 0)
  let P := T.filter (fun i => c i = 1)
  have hl : n < 2 ^ L := by rw [hL]; exact Nat.lt_pow_succ_log_self (by decide) _
  have hb (i : ℕ) : b (i+1) = ↑(n / 2^i % 2) := by simp [b]
  have hb0 : b 0 = 0 := by simp [b]
  have hbL : b (L+1) = 0 := by simp [hb, Nat.div_eq_of_lt hl]
  have hh (i : ℕ) : 0 ≤ b i ∧ b i ≤ 1 := by
    cases i with
    | zero => rw [hb0]; omega
    | succ i => rw [hb]; omega
  have hc (i : ℕ) : -1 ≤ c i ∧ c i ≤ 1 := by
    unfold c
    have := hh i
    have := hh (i+1)
    omega
  have hp : P.card ≤ r + 1 := by
    let J := (range (Nat.log 2 n)).filter
      (fun i => n.testBit i = true ∧ n.testBit (i + 1) = false)
    have hsub : P ⊆ insert L (J.image Nat.succ) := by
      intro i hi
      obtain ⟨hit, hi⟩ := mem_filter.mp hi
      have hil := mem_range.mp hit
      change i < L+1 at hil
      by_cases hil' : i = L
      · exact mem_insert.mpr (.inl hil')
      refine mem_insert.mpr (.inr ?_)
      unfold c at hi
      cases i with
      | zero =>
        have hbad : (1:ℤ) ≤ 0 := hi.ge.trans (sub_nonpos.mpr (hb0.le.trans (hh 1).1))
        exact False.elim (by omega)
      | succ i =>
        refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,rfl⟩
        rw [hb, hb] at hi
        simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq,decide_eq_false_iff_not]
        omega
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_image_le).trans (show J.card ≤ r by exact hr.ge)) _))
  have hcount : (S.card:ℤ) = 2 * P.card := by
    have hz : ∑ i ∈ T, c i = 0 := by
      unfold T c
      rw [sum_range_sub', hb0, hbL, sub_zero]
    unfold S P
    rw [← sum_boole, ← sum_boole, ← sub_zero (2 * _), ← hz, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have := hc i
    split_ifs <;> omega
  refine ⟨S,c,by omega,fun i hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1),
    fun i _ => by have := hc i; omega,?_⟩
  have step (i : ℕ) : c i * (2:ℤ)^i = f i - f (i+1) := by
    have hd : (n / 2^i : ℕ) = 2*(n / 2^(i+1)) + (n / 2^i % 2) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
    unfold c f
    rw [hd,hb,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ (2:ℤ)]
    ring
  unfold S
  rw [sum_filter]
  calc
    _ = ∑ i ∈ T, (f i - f (i+1)) := by
      apply sum_congr rfl
      intro i _
      rw [← step]
      split
      · rfl
      · simp_all only [not_not,zero_mul]
    _ = n := by
      have hl' : n < 2 ^ (L+1) := hl.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      unfold T
      rw [sum_range_sub']
      unfold f
      rw [hb0,hbL,Nat.div_eq_of_lt hl']
      simp

private theorem budget (t h j : ℕ) (ht : 0 < t) (hh : 0 < h)
    (hj : 8*t^2*h < j) : t*(t*h+2) < j := by
  have ht2 : t ≤ t^2 := by nlinarith
  have hh2 : t^2 ≤ t^2*h := Nat.le_mul_of_pos_right _ hh
  nlinarith

private theorem scale (d t h j s : ℕ) (hd : d ≤ t) (ht : t ≤ 8*s)
    (hp : 8*s < 2^h) (hs : 2 ≤ s) (hK : t*h+2 < j) :
    d * 2^(j-(t*h+2)) * (4*s)^(d-1) < 2^j - 1 := by
  have hh : d * (4*s)^(d-1) ≤ 2^(t*h) := by
    by_cases hz : d = 0
    · simp [hz]
    calc
      _ ≤ 2^h * (2^h)^(d-1) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (2^h)^d := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      _ ≤ (2^h)^t := Nat.pow_le_pow_right (by positivity) hd
      _ = _ := by rw [← pow_mul,Nat.mul_comm h t]
  have hq : 2^j = 2^(t*h) * 2^(j-(t*h+2)) * 4 := by
    conv => lhs; arg 2; rw [show j = t*h+(j-(t*h+2))+2 by omega]
    rw [pow_add,pow_add]
    norm_num
  have hq' := Nat.mul_le_mul_right (2^(j-(t*h+2))) hh
  rw [mul_right_comm d]
  have : 0 < 2^(t*h) * 2^(j-(t*h+2)) := by positivity
  omega

private theorem theory_sparse_mersenne_not_dvd (n s L r j : ℕ)
    (hn : Odd n) (hL : L = Nat.log 2 n + 1) (hL3 : L < 3 * s) (hs : 2 ≤ s)
    (hr : r = ((Finset.range (Nat.log 2 n)).filter
      (fun i => n.testBit i = true ∧ n.testBit (i + 1) = false)).card)
    (hj1 : 1 ≤ j) (hjs : j ≤ s)
    (hj0 : 8 * (2 * r + 2) ^ 2 * (Nat.log 2 (8 * s) + 1) < j) :
    ¬ (2 ^ j - 1) ^ (2 * r + 2) ∣ n := by
  intro hd
  let t := 2*r+2
  let h := Nat.log 2 (8*s)+1
  let K := t*h+2
  let Q := 2^j-1
  obtain ⟨S,c,hS,hb,hc,hnc⟩ := endpoints n L r hL hr
  have ht : 0 < t := by unfold t; omega
  have hK : t*K < j := budget t h j ht (Nat.succ_pos _) hj0
  have hk : K < j := lt_of_le_of_lt (Nat.le_mul_of_pos_left K ht) hK
  obtain ⟨a,ha,ha'⟩ := rotate S id j K ((Nat.mul_le_mul_right K hS).trans_lt hK)
  let d := fun i : ℕ => (i+a)%j
  let e := fun i : ℕ => (i+a)/j
  let w := fun i => c i * (2:ℤ)^d i
  have he (i) (hi : i ∈ S) : e i ≤ 4*s := by
    have := hb i hi
    exact (Nat.div_le_self _ _).trans (by omega)
  have hw (i) (hi : i ∈ S) : (w i).natAbs ≤ 2^(j-K) := by
    unfold w
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact (Nat.mul_le_mul (hc i hi) (Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show d i ≤ j - K from (ha' i hi).le))).trans (by simp)
  have hscale : S.card * 2^(j-K) * (4*s)^(S.card-1) < Q := by
    have hr' : r ≤ Nat.log 2 n := by
      rw [hr]
      exact (card_filter_le _ _).trans (card_range _).le
    exact scale _ t h _ _ hS (by unfold t; omega)
      (Nat.lt_pow_succ_log_self (by decide) _) hs hk
  have hq : (Q:ℤ) + 1 = 2^j := by
    have : Q + 1 = 2^j := Nat.sub_add_cancel (hj1.trans (Nat.lt_two_pow_self.le))
    exact_mod_cast this
  have hv : ∑ i ∈ S, w i * ((Q:ℤ)+1)^e i = (n:ℤ) * 2^a := by
    rw [← hnc,sum_mul]
    apply sum_congr rfl
    intro i _
    unfold w d e
    rw [hq,← pow_mul, mul_assoc, ← pow_add,Nat.mod_add_div, mul_assoc, ← pow_add]
  have hd' : (Q:ℤ)^S.card ∣ ∑ i ∈ S, w i * ((Q:ℤ)+1)^e i := by
    rw [hv]
    apply dvd_mul_of_dvd_left
    have hdn : Q^S.card ∣ n := (pow_dvd_pow Q hS).trans hd
    exact_mod_cast hdn
  have hz := peel S e w Q _ _ he hw (by omega) hscale hd'
  rw [hv] at hz
  have hp : n ≠ 0 := by obtain ⟨u,hu⟩ := hn; omega
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hp) (by positivity)) hz

end SparseRuns

end SparseDivSection

private theorem shift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A003961 (a * b) = A003961 a * A003961 b := by
  simp only [A003961, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private theorem shift_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    A003961 (∏ i ∈ s, f i) = ∏ i ∈ s, A003961 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [A003961]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [shift_mul ha0 hs0, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem relabel_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    A332212 (∏ i ∈ s, f i) = ∏ i ∈ s, A332212 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [A332212]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [relabel_mul ha0 hs0, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem not_mersenne_of_mod_three_eq_two {p : ℕ} (hp3 : p % 3 = 2) :
    ¬ IsMersennePrime p := by
  rintro ⟨_, m, hm⟩
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hdiv : 3 ∣ 2 ^ m := by omega
  have hcop : Nat.Coprime 3 (2 ^ m) := (by decide : Nat.Coprime 3 2).pow_right m
  exact (by decide : ¬ (3 : ℕ) ∣ 1) (hcop.dvd_of_dvd_mul_left (by simpa using hdiv))

private theorem exists_prime_dvd_mod_three_eq_two :
    ∀ m : ℕ, m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hm1 : 1 < m := by omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1.ne'
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, hpm, hp2⟩
    · have hp3 : p ≠ 3 := by
        rintro rfl
        omega
      have hp1 : p % 3 = 1 := by
        have := hp.two_le
        have hnd : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h).symm
        omega
      obtain ⟨k, hk⟩ := hpm
      have hk_lt : k < m := by
        have := hp.two_le
        nlinarith
      have hk_mod : k % 3 = 2 := by
        have : m % 3 = (p * k) % 3 := by rw [hk]
        rw [Nat.mul_mod, hp1] at this
        omega
      obtain ⟨q, hq, hqk, hq2⟩ := ih k hk_lt hk_mod
      exact ⟨q, hq, dvd_trans hqk ⟨p, by rw [hk, mul_comm]⟩, hq2⟩

private theorem nonMersenne_infinite :
    Set.Infinite {p : ℕ | p.Prime ∧ ¬ IsMersennePrime p} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  let M : ℕ := 6 * (N + 1).factorial - 1
  have hfac : 1 ≤ (N + 1).factorial := Nat.factorial_pos (N + 1)
  have hM3 : M % 3 = 2 := by dsimp [M]; omega
  obtain ⟨p, hp, hpM, hpmod⟩ := exists_prime_dvd_mod_three_eq_two M hM3
  refine ⟨p, ⟨hp, not_mersenne_of_mod_three_eq_two hpmod⟩, ?_⟩
  by_contra! hle
  have hpfac : p ∣ (N + 1).factorial := Nat.dvd_factorial hp.pos (by omega)
  have hp6 : p ∣ 6 * (N + 1).factorial := dvd_mul_of_dvd_right hpfac 6
  have hp1 : p ∣ 1 := by
    have : 6 * (N + 1).factorial = M + 1 := by dsimp [M]; omega
    exact (Nat.dvd_add_right hpM).mp (this ▸ hp6)
  exact hp.not_dvd_one hp1

private theorem A332211_prime {k : ℕ} (_hk : 1 ≤ k) : (A332211 k).Prime := by
  unfold A332211
  split_ifs with h
  · exact h
  · exact (Nat.nth_mem_of_infinite nonMersenne_infinite _).1

private theorem A332211_not_mersenne {k : ℕ} (hnm : ¬ (2 ^ k - 1).Prime) :
    ¬ IsMersennePrime (A332211 k) := by
  unfold A332211
  rw [if_neg hnm]
  exact (Nat.nth_mem_of_infinite nonMersenne_infinite _).2

private theorem A332211_ge_three {k : ℕ} (hk : 2 ≤ k) : 3 ≤ A332211 k := by
  unfold A332211
  split_ifs with h
  · have h4 : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact Nat.le_sub_one_of_lt (by omega)
  · have hpos : 0 < ((Finset.Icc 1 (k - 1)).filter (fun j => ¬ (2 ^ j - 1).Prime)).card := by
      refine Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by decide⟩⟩
    have hlt : nonMersennePrime 0 < nonMersennePrime
        ((Finset.Icc 1 (k - 1)).filter (fun j => ¬ (2 ^ j - 1).Prime)).card :=
      Nat.nth_strictMono nonMersenne_infinite hpos
    have h0 : nonMersennePrime 0 = 2 := by
      have h1 := perm_one
      unfold A332211 at h1
      rw [if_neg (by decide)] at h1
      simpa using h1
    omega

private theorem A332211_ge_five_of_not_mersenne {k : ℕ} (hk : 2 ≤ k)
    (hnm : ¬ (2 ^ k - 1).Prime) : 5 ≤ A332211 k := by
  have hp := A332211_prime (by omega : 1 ≤ k)
  have h3 := A332211_ge_three hk
  have hnmq := A332211_not_mersenne hnm
  have hne3 : A332211 k ≠ 3 := by
    intro h
    rw [h] at hnmq
    exact hnmq ⟨by decide, 2, by decide⟩
  have hne4 : A332211 k ≠ 4 := by
    intro h
    rw [h] at hp
    exact (by decide : ¬ Nat.Prime 4) hp
  omega

private theorem testBit_two_mul_add_bit (m : ℕ) (b : Bool) (i : ℕ) :
    (2 * m + b.toNat).testBit (i + 1) = m.testBit i := by
  rw [Nat.testBit_succ]
  cases b <;> simp [show (2 * m + 1) / 2 = m by omega]

private theorem testBit_two_mul_add_bit_zero (m : ℕ) (b : Bool) :
    (2 * m + b.toNat).testBit 0 = b := by
  cases b <;> simp [Nat.testBit_zero]

private theorem filter_range_succ_shift (m : ℕ) (b : Bool) (r : ℕ)
    (P : Bool → Bool) :
    ((Finset.range (r + 1)).filter (fun i => P ((2 * m + b.toNat).testBit i))).card =
      (if P b then 1 else 0) +
      ((Finset.range r).filter (fun i => P (m.testBit i))).card := by
  have hbit0 := testBit_two_mul_add_bit_zero m b
  have hbitS := testBit_two_mul_add_bit m b
  rw [Finset.range_eq_Ico]
  have hpart : Finset.Ico 0 (r + 1) = insert 0 ((Finset.range r).image (· + 1)) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    rcases x with _ | x <;> simp
  rw [hpart, Finset.filter_insert, hbit0]
  have hnotmem : 0 ∉ ((Finset.range r).image (· + 1)).filter
      (fun i => P ((2 * m + b.toNat).testBit i)) := by
    simp
  have himg : (((Finset.range r).image (· + 1)).filter
      (fun i => P ((2 * m + b.toNat).testBit i))).card =
      ((Finset.range r).filter (fun i => P (m.testBit i))).card := by
    rw [Finset.filter_image]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]
    congr 1
    ext i
    simp [hbitS i]
  by_cases hPb : P b = true
  · rw [if_pos hPb, if_pos hPb, Finset.card_insert_of_notMem hnotmem, himg]; omega
  · rw [if_neg hPb, if_neg hPb, himg]; omega

private theorem log2_two_mul_add_bit {m : ℕ} (hm : 0 < m) (b : Bool) :
    Nat.log 2 (2 * m + b.toNat) = Nat.log 2 m + 1 := by
  have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm.ne'
  have h2 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  apply le_antisymm
  · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [pow_succ, pow_succ]; omega))
  · exact Nat.le_log_of_pow_le (by decide) (by rw [pow_succ]; omega)

private theorem testBit_log2 {n : ℕ} (hn : 0 < n) : n.testBit (Nat.log 2 n) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hpow : 0 < 2 ^ Nat.log 2 n := by positivity
  rw [pow_succ] at h2
  have hdiv_ge : 1 ≤ n / 2 ^ Nat.log 2 n := (Nat.le_div_iff_mul_le hpow).mpr (by omega)
  have hdiv_lt : n / 2 ^ Nat.log 2 n < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hdiv : n / 2 ^ Nat.log 2 n = 1 := by omega
  simp [hdiv]

private theorem popcount_pos_of_pos {n : ℕ} (hn : 0 < n) :
    1 ≤ ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card := by
  refine Finset.card_pos.mpr ⟨Nat.log 2 n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
  exact testBit_log2 hn

private theorem card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases h : p x <;> simp [h]

private theorem A163511_eq_prod : ∀ n : ℕ, 0 < n →
    A163511 n =
      Nat.nth Nat.Prime (((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card - 1) *
      ∏ i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i),
        Nat.nth Nat.Prime ((Finset.range i).filter (fun k => n.testBit k)).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      have hc1 : ((Finset.range (Nat.log 2 1 + 1)).filter (fun i => (1 : ℕ).testBit i)).card = 1 := by
        decide
      have hc0 : (Finset.range (Nat.log 2 1 + 1)).filter (fun i => ¬ (1 : ℕ).testBit i) = ∅ := by
        decide
      rw [hc1, hc0, Finset.prod_empty, mul_one, A163511]
      simp [Nat.nth_prime_zero_eq_two]
    · rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hm : 0 < m := by omega
        have hrec := ih m (by omega) hm
        have hlog : Nat.log 2 (2 * m) = Nat.log 2 m + 1 := by
          simpa using log2_two_mul_add_bit hm false
        have hpop : ((Finset.range (Nat.log 2 (2 * m) + 1)).filter (fun i => (2 * m).testBit i)).card =
            ((Finset.range (Nat.log 2 m + 1)).filter (fun i => m.testBit i)).card := by
          rw [hlog]
          have h := filter_range_succ_shift m false (Nat.log 2 m + 1) id
          simpa using h
        have hzeros : (Finset.range (Nat.log 2 (2 * m) + 1)).filter (fun i => ¬ (2 * m).testBit i) =
            insert 0 (((Finset.range (Nat.log 2 m + 1)).filter (fun i => ¬ m.testBit i)).image (· + 1)) := by
          ext x
          rw [hlog]
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          rcases x with _ | x
          · simp [Nat.testBit_zero]
          · constructor
            · rintro ⟨hx, hb⟩
              right
              have ht := testBit_two_mul_add_bit m false x
              simp only [Bool.toNat_false, add_zero] at ht
              refine ⟨x, ⟨by omega, ?_⟩, rfl⟩
              simpa [ht] using hb
            · rintro (h | ⟨y, ⟨hy, hb⟩, hyx⟩)
              · omega
              · have : y = x := Nat.succ.inj hyx
                subst this
                have ht := testBit_two_mul_add_bit m false y
                simp only [Bool.toNat_false, add_zero] at ht
                refine ⟨by omega, ?_⟩
                simpa [ht] using hb
        have hnot0 : 0 ∉ ((Finset.range (Nat.log 2 m + 1)).filter (fun i => ¬ m.testBit i)).image (· + 1) := by
          simp
        rw [encode_double hm.ne', hrec, hpop, hzeros, Finset.prod_insert hnot0,
            Finset.prod_image (fun _ _ _ _ h => Nat.succ.inj h)]
        have h0 : Nat.nth Nat.Prime ((Finset.range 0).filter (fun k => (2 * m).testBit k)).card = 2 := by
          simp [Nat.nth_prime_zero_eq_two]
        rw [h0]
        have hprod_eq :
            ∏ x ∈ (Finset.range (Nat.log 2 m + 1)).filter (fun i => ¬ m.testBit i),
              Nat.nth Nat.Prime ((Finset.range (x + 1)).filter (fun k => (2 * m).testBit k)).card =
            ∏ x ∈ (Finset.range (Nat.log 2 m + 1)).filter (fun i => ¬ m.testBit i),
              Nat.nth Nat.Prime ((Finset.range x).filter (fun k => m.testBit k)).card := by
          refine Finset.prod_congr rfl fun x _ => ?_
          have h := filter_range_succ_shift m false x id
          simpa using congrArg (Nat.nth Nat.Prime) h
        rw [hprod_eq]
        ring
      · have hm : 0 < m := by omega
        have hrec := ih m (by omega) hm
        have hpopm : 1 ≤ ((Finset.range (Nat.log 2 m + 1)).filter (fun i => m.testBit i)).card :=
          popcount_pos_of_pos hm
        have hlog : Nat.log 2 (2 * m + 1) = Nat.log 2 m + 1 := by
          simpa using log2_two_mul_add_bit hm true
        have hpop : ((Finset.range (Nat.log 2 (2 * m + 1) + 1)).filter (fun i => (2 * m + 1).testBit i)).card =
            1 + ((Finset.range (Nat.log 2 m + 1)).filter (fun i => m.testBit i)).card := by
          rw [hlog]
          have h := filter_range_succ_shift m true (Nat.log 2 m + 1) id
          simpa using h
        have hzeros : (Finset.range (Nat.log 2 (2 * m + 1) + 1)).filter (fun i => ¬ (2 * m + 1).testBit i) =
            ((Finset.range (Nat.log 2 m + 1)).filter (fun i => ¬ m.testBit i)).image (· + 1) := by
          ext x
          rw [hlog]
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
          rcases x with _ | x
          · simp [Nat.testBit_zero]
          · constructor
            · rintro ⟨hx, hb⟩
              have ht := testBit_two_mul_add_bit m true x
              simp only [Bool.toNat_true] at ht
              refine ⟨x, ⟨by omega, ?_⟩, rfl⟩
              simpa [ht] using hb
            · rintro ⟨y, ⟨hy, hb⟩, hyx⟩
              have : y = x := Nat.succ.inj hyx
              subst this
              have ht := testBit_two_mul_add_bit m true y
              simp only [Bool.toNat_true] at ht
              refine ⟨by omega, ?_⟩
              simpa [ht] using hb
        rw [encode_double_add_one hm.ne', hrec]
        have hne1 : Nat.nth Nat.Prime (((Finset.range (Nat.log 2 m + 1)).filter (fun i => m.testBit i)).card - 1) ≠ 0 :=
          (Nat.prime_nth_prime _).ne_zero
        have hne2 : ∏ i ∈ (Finset.range (Nat.log 2 m + 1)).filter (fun i => ¬ m.testBit i),
            Nat.nth Nat.Prime ((Finset.range i).filter (fun k => m.testBit k)).card ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ => (Nat.prime_nth_prime _).ne_zero
        rw [shift_mul hne1 hne2, shift_prime (Nat.prime_nth_prime _), rank_nth,
            shift_finset_prod _ _ (fun _ _ => (Nat.prime_nth_prime _).ne_zero)]
        rw [hpop, hzeros, Finset.prod_image (fun _ _ _ _ h => Nat.succ.inj h)]
        have hidx : ((Finset.range (Nat.log 2 m + 1)).filter (fun i => m.testBit i)).card - 1 + 1 =
            1 + ((Finset.range (Nat.log 2 m + 1)).filter (fun i => m.testBit i)).card - 1 := by omega
        rw [hidx]
        congr 1
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [shift_prime (Nat.prime_nth_prime _), rank_nth]
        have h := filter_range_succ_shift m true x id
        have h' : ((Finset.range (x + 1)).filter (fun k => (2 * m + 1).testBit k)).card =
            ((Finset.range x).filter (fun k => m.testBit k)).card + 1 := by
          have hs : (1 : ℕ) + ((Finset.range x).filter (fun k => m.testBit k)).card =
              ((Finset.range x).filter (fun k => m.testBit k)).card + 1 := by omega
          simpa [hs] using h
        rw [h']

private theorem A332214_eq_prod (n : ℕ) (hn : 0 < n) :
    A332214 n =
      A332211 ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card *
      ∏ i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i),
        A332211 (1 + ((Finset.range i).filter (fun k => n.testBit k)).card) := by
  have hpop := popcount_pos_of_pos hn
  unfold A332214
  rw [A163511_eq_prod n hn]
  have hne1 : Nat.nth Nat.Prime (((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card - 1) ≠ 0 :=
    (Nat.prime_nth_prime _).ne_zero
  have hne2 : ∏ i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i),
      Nat.nth Nat.Prime ((Finset.range i).filter (fun k => n.testBit k)).card ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => (Nat.prime_nth_prime _).ne_zero
  rw [relabel_mul hne1 hne2, relabel_prime (Nat.prime_nth_prime _), rank_nth,
      relabel_finset_prod _ _ (fun _ _ => (Nat.prime_nth_prime _).ne_zero)]
  have hsub : ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card - 1 + 1 =
      ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card := by omega
  rw [hsub]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [relabel_prime (Nat.prime_nth_prime _), rank_nth, Nat.add_comm]

private theorem popcount_add_zeros (n : ℕ) :
    ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card +
    ((Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i)).card =
    Nat.log 2 n + 1 := by
  simpa using card_filter_add_not (Finset.range (Nat.log 2 n + 1)) (fun i => n.testBit i = true)

private theorem zeros_pos_of_ne_mersenne {n : ℕ} (_hn : 0 < n) (hnm : ∀ e : ℕ, n ≠ 2 ^ e - 1) :
    1 ≤ ((Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i)).card := by
  by_contra! h0
  have hemp : (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i) = ∅ :=
    Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
  have hall : ∀ i < Nat.log 2 n + 1, n.testBit i = true := by
    intro i hi
    by_contra hf
    have hmem : i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by simpa using hf⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have heq : n = 2 ^ (Nat.log 2 n + 1) - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < Nat.log 2 n + 1
    · simp [hi, hall i hi]
    · simp only [hi, decide_false]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
  exact hnm (Nat.log 2 n + 1) heq

private theorem onesBelow_pos_of_odd {n i : ℕ} (hodd : Odd n) (hi : ¬ n.testBit i) :
    1 ≤ ((Finset.range i).filter (fun k => n.testBit k)).card := by
  have h0 : n.testBit 0 = true := by
    rw [Nat.testBit_zero]
    rcases hodd with ⟨k, rfl⟩
    simp
  have hi0 : 0 < i := by
    rcases i with _ | i
    · exact absurd h0 hi
    · omega
  exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi0, h0⟩⟩

private theorem fixed_not_mersenne_and_size {n : ℕ} (hodd : Odd n) (hn : 1 < n)
    (hnm : ∀ e : ℕ, n ≠ 2 ^ e - 1) (hfix : A332214 n = n) :
    let s := ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card
    let Z := ((Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i)).card
    ¬ (2 ^ s - 1).Prime ∧ 4 ≤ s ∧ 1 ≤ Z ∧ s + Z = Nat.log 2 n + 1 ∧
    5 * 3 ^ Z ≤ n ∧ n < 2 ^ (s + Z) ∧ Z < 2 * s ∧ Nat.log 2 n + 1 < 3 * s := by
  intro s Z
  have hpos : 0 < n := by omega
  have hsum : s + Z = Nat.log 2 n + 1 := popcount_add_zeros n
  have hZ1 : 1 ≤ Z := zeros_pos_of_ne_mersenne hpos hnm
  have hlog : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
  have h0bit : n.testBit 0 = true := by
    rw [Nat.testBit_zero]; rcases hodd with ⟨k, rfl⟩; simp
  have htopbit : n.testBit (Nat.log 2 n) = true := testBit_log2 hpos
  have hs2 : 2 ≤ s := by
    have hsub : ({0, Nat.log 2 n} : Finset ℕ) ⊆ (Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0bit⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htopbit⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (by omega)] at hcard
    exact hcard
  have hlt : n < 2 ^ (s + Z) := by rw [hsum]; exact Nat.lt_pow_succ_log_self (by decide) n
  have hprod_ge : A332211 s * 3 ^ Z ≤ n := by
    have hfact := A332214_eq_prod n hpos
    rw [hfix] at hfact
    rw [hfact]
    refine Nat.mul_le_mul_left _ ?_
    calc 3 ^ Z = ∏ _i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i), 3 := by
          rw [Finset.prod_const]
      _ ≤ ∏ i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i),
            A332211 (1 + ((Finset.range i).filter (fun k => n.testBit k)).card) := by
          refine Finset.prod_le_prod' fun i hi => ?_
          have h1 := onesBelow_pos_of_odd hodd (Finset.mem_filter.mp hi).2
          exact A332211_ge_three (by omega)
  have hnotM : ¬ (2 ^ s - 1).Prime := by
    intro hM
    have hqs : A332211 s = 2 ^ s - 1 := by unfold A332211; rw [if_pos hM]
    rw [hqs] at hprod_ge
    have h3Z : 3 * 2 ^ (Z - 1) ≤ 3 ^ Z := by
      rcases Z with _ | Z'
      · omega
      · simp only [Nat.add_sub_cancel, pow_succ]
        have : 2 ^ Z' ≤ 3 ^ Z' := Nat.pow_le_pow_left (by decide) Z'
        nlinarith
    have h4s : 3 * 2 ^ s ≤ 4 * (2 ^ s - 1) := by
      have : 4 ≤ 2 ^ s := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs2
      omega
    have h2Z : 2 ^ Z = 2 * 2 ^ (Z - 1) := by
      rcases Z with _ | Z'
      · omega
      · simp [pow_succ, mul_comm]
    have h8 : 9 * 2 ^ (s + Z) ≤ 8 * ((2 ^ s - 1) * 3 ^ Z) := by
      calc 9 * 2 ^ (s + Z) = 3 * (3 * 2 ^ s) * (2 * 2 ^ (Z - 1)) := by
            rw [pow_add, h2Z]; ring
        _ ≤ 3 * (4 * (2 ^ s - 1)) * (2 * 2 ^ (Z - 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h4s)
        _ = 8 * ((2 ^ s - 1) * (3 * 2 ^ (Z - 1))) := by ring
        _ ≤ 8 * ((2 ^ s - 1) * 3 ^ Z) :=
            Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ h3Z)
    have hpos2 : 0 < 2 ^ (s + Z) := by positivity
    omega
  have hs4 : 4 ≤ s := by
    by_contra hlt4
    interval_cases s
    · exact hnotM (by decide)
    · exact hnotM (by decide)
  have h5 : 5 * 3 ^ Z ≤ n := le_trans (Nat.mul_le_mul_right _ (A332211_ge_five_of_not_mersenne hs2 hnotM)) hprod_ge
  have hZ2s : Z < 2 * s := by
    by_contra! hge
    have h3 : (2 : ℕ) ^ (3 * s) < 3 ^ (2 * s) := by
      rw [show 2 ^ (3 * s) = (2 ^ 3) ^ s by rw [pow_mul],
          show 3 ^ (2 * s) = (3 ^ 2) ^ s by rw [pow_mul]]
      exact Nat.pow_lt_pow_left (by decide) (by omega)
    have h4 : 2 ^ (Z - 2 * s) ≤ 3 ^ (Z - 2 * s) := Nat.pow_le_pow_left (by decide) _
    have h5' : 2 ^ (s + Z) < 3 ^ Z := by
      have hZsplit : Z = 2 * s + (Z - 2 * s) := by omega
      calc 2 ^ (s + Z) = 2 ^ (3 * s) * 2 ^ (Z - 2 * s) := by
            rw [← pow_add]; congr 1; omega
        _ < 3 ^ (2 * s) * 3 ^ (Z - 2 * s) :=
            Nat.mul_lt_mul_of_lt_of_le' h3 h4 (by positivity)
        _ = 3 ^ Z := by rw [← pow_add, ← hZsplit]
    omega
  refine ⟨hnotM, hs4, hZ1, hsum, h5, hlt, hZ2s, by omega⟩

private theorem two_pow_le_centralBinom (m : ℕ) : 2 ^ m ≤ Nat.choose (2 * m) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfac1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
    have hfac0 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    have hsub1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
    have hsub0 : 2 * m - m = m := by omega
    rw [hsub1] at hfac1
    rw [hsub0] at hfac0
    have h1 : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
        2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have hposf : 0 < (m + 1) * m.factorial * m.factorial := by positivity
      apply Nat.eq_of_mul_eq_mul_right hposf
      have hmul : (m + 1) * (2 * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial * m.factorial) =
          (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial := by
        rw [Nat.factorial_succ m]; ring
      rw [hmul, hfac1]
      have h2f : (2 * (m + 1)).factorial = 2 * (2 * m + 1) * (m + 1) * (2 * m).factorial := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      rw [h2f, ← hfac0]
      ring
    have h2 : 2 * (m + 1) * 2 ^ m ≤ 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have hle : m + 1 ≤ 2 * m + 1 := by omega
      have ha : (m + 1) * 2 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m :=
        Nat.mul_le_mul hle ih
      linarith
    have h3 : (m + 1) * 2 ^ (m + 1) ≤ (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) := by
      rw [h1, pow_succ]; linarith
    exact Nat.le_of_mul_le_mul_left h3 (by omega)

private theorem primeCounting_centralBinom (m : ℕ) (hm : 1 ≤ m) :
    m ≤ Nat.primeCounting (2 * m) * (Nat.log 2 (2 * m) + 1) := by
  have hpos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  have hle : 2 ^ m ≤ (2 * m) ^ Nat.primeCounting (2 * m) := by
    calc 2 ^ m ≤ Nat.choose (2 * m) m := two_pow_le_centralBinom m
      _ = ∏ p ∈ (Nat.choose (2 * m) m).primeFactors, p ^ (Nat.choose (2 * m) m).factorization p :=
          Nat.prod_primeFactors_pow_factorization hpos.ne'
      _ ≤ ∏ _p ∈ (Nat.choose (2 * m) m).primeFactors, (2 * m) := by
          refine Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ = (2 * m) ^ (Nat.choose (2 * m) m).primeFactors.card := by rw [Finset.prod_const]
      _ ≤ (2 * m) ^ Nat.primeCounting (2 * m) := by
          refine Nat.pow_le_pow_right (by omega) ?_
          have hsub : (Nat.choose (2 * m) m).primeFactors ⊆
              (Finset.range (2 * m + 1)).filter Nat.Prime := by
            intro p hp
            rw [Nat.mem_primeFactors] at hp
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp.1⟩
            have hle2 : p ≤ 2 * m := by
              by_contra! hgt
              have hz := Nat.factorization_centralBinom_eq_zero_of_two_mul_lt (n := m) (p := p) hgt
              have hpos_f := hp.1.factorization_pos_of_dvd hp.2.2 hp.2.1
              have hz' : ((2 * m).choose m).factorization p = 0 := by simpa [Nat.centralBinom] using hz
              omega
            omega
          calc (Nat.choose (2 * m) m).primeFactors.card
              ≤ ((Finset.range (2 * m + 1)).filter Nat.Prime).card := Finset.card_le_card hsub
            _ = Nat.primeCounting (2 * m) := by
                rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have h2m : 2 * m < 2 ^ (Nat.log 2 (2 * m) + 1) := Nat.lt_pow_succ_log_self (by decide) (2 * m)
  have hpow : 2 ^ m ≤ 2 ^ ((Nat.log 2 (2 * m) + 1) * Nat.primeCounting (2 * m)) := by
    calc 2 ^ m ≤ (2 * m) ^ Nat.primeCounting (2 * m) := hle
      _ ≤ (2 ^ (Nat.log 2 (2 * m) + 1)) ^ Nat.primeCounting (2 * m) :=
          Nat.pow_le_pow_left h2m.le _
      _ = 2 ^ ((Nat.log 2 (2 * m) + 1) * Nat.primeCounting (2 * m)) := by rw [← pow_mul]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  nlinarith

private theorem count_mersenne_le_log (N : ℕ) :
    by classical exact ((Finset.range (N + 1)).filter IsMersennePrime).card ≤ Nat.log 2 (N + 1) + 1 := by
  classical
  have hsub : (Finset.range (N + 1)).filter IsMersennePrime ⊆
      (Finset.range (Nat.log 2 (N + 1) + 1)).image (fun e => 2 ^ e - 1) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hr, _, e, rfl⟩
    rw [Finset.mem_range] at hr
    refine Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr ?_, rfl⟩
    have hpow : 2 ^ e ≤ N + 1 := by
      have : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
      omega
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hpow)
  calc ((Finset.range (N + 1)).filter IsMersennePrime).card
      ≤ ((Finset.range (Nat.log 2 (N + 1) + 1)).image (fun e => 2 ^ e - 1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (Nat.log 2 (N + 1) + 1)).card := Finset.card_image_le
    _ = Nat.log 2 (N + 1) + 1 := Finset.card_range _

private theorem A332211_le_sq {k : ℕ} (hk : 2 ≤ k) (hnm : ¬ (2 ^ k - 1).Prime) :
    A332211 k ≤ 64 * k ^ 2 := by
  classical
  unfold A332211
  rw [if_neg hnm]
  set c := ((Finset.Icc 1 (k - 1)).filter (fun j => ¬ (2 ^ j - 1).Prime)).card
  have hck : c < k := by
    have hle : c ≤ (Finset.Icc 1 (k - 1)).card := Finset.card_filter_le _ _
    simp only [Nat.card_Icc] at hle
    omega
  set m := 32 * k ^ 2 with hm_def
  have hm1 : 1 ≤ m := by rw [hm_def]; nlinarith
  have hlog_le : Nat.log 2 (2 * m + 1) + 1 ≤ 5 * k := by
    have hbase : ∀ t : ℕ, 2 ≤ t → 64 * t ^ 2 + 1 < 2 ^ (5 * t) := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht1 : t = 1
        · subst ht1; decide
        · have hih := ih (by omega)
          rw [show 5 * (t + 1) = 5 * t + 5 by omega, pow_add]
          nlinarith
    have h2 : 2 * m + 1 < 2 ^ (5 * k) := by
      rw [show 2 * m + 1 = 64 * k ^ 2 + 1 by rw [hm_def]; ring]
      exact hbase k hk
    have hlt := Nat.log_lt_of_lt_pow (by omega) h2
    omega
  have hlog2 : Nat.log 2 (2 * m) + 1 ≤ 5 * k := by
    have : Nat.log 2 (2 * m) ≤ Nat.log 2 (2 * m + 1) := Nat.log_mono_right (by omega)
    omega
  have hpi : 6 * k ≤ Nat.primeCounting (2 * m) := by
    have hpc := primeCounting_centralBinom m hm1
    have h1 : 32 * k ^ 2 ≤ Nat.primeCounting (2 * m) * (5 * k) := by
      rw [← hm_def]
      exact le_trans hpc (Nat.mul_le_mul_left _ hlog2)
    nlinarith
  have hcount : k ≤ Nat.count (fun p => p.Prime ∧ ¬ IsMersennePrime p) (2 * m + 1) := by
    rw [Nat.count_eq_card_filter_range]
    have hdisj :
        ((Finset.range (2 * m + 1)).filter Nat.Prime).card ≤
        ((Finset.range (2 * m + 1)).filter (fun p => p.Prime ∧ ¬ IsMersennePrime p)).card +
        ((Finset.range (2 * m + 1)).filter IsMersennePrime).card := by
      have hsub : (Finset.range (2 * m + 1)).filter Nat.Prime ⊆
          (Finset.range (2 * m + 1)).filter (fun p => p.Prime ∧ ¬ IsMersennePrime p) ∪
          (Finset.range (2 * m + 1)).filter IsMersennePrime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hr, hpr⟩
        by_cases hM : IsMersennePrime p
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, hM⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hpr, hM⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hpi_eq : ((Finset.range (2 * m + 1)).filter Nat.Prime).card = Nat.primeCounting (2 * m) := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hm_le := count_mersenne_le_log (2 * m)
    omega
  have hlt_count : c < Nat.count (fun p => p.Prime ∧ ¬ IsMersennePrime p) (2 * m + 1) := by omega
  have hle_nth : nonMersennePrime c < 2 * m + 1 := by
    by_contra! hge
    have hmono := Nat.count_monotone (fun p => p.Prime ∧ ¬ IsMersennePrime p) hge
    rw [nonMersennePrime, Nat.count_nth_of_infinite nonMersenne_infinite c] at hmono
    omega
  rw [hm_def] at hle_nth
  omega

private theorem testBit_mul_two_pow_add : ∀ (j a b i : ℕ), b < 2 ^ j →
    (a * 2 ^ j + b).testBit i = if i < j then b.testBit i else a.testBit (i - j) := by
  intro j
  induction j with
  | zero =>
    intro a b i hb
    have : b = 0 := by omega
    subst this
    simp
  | succ j ih =>
    intro a b i hb
    have hdiv : b / 2 < 2 ^ j := by rw [pow_succ] at hb; omega
    have hdecomp : a * 2 ^ (j + 1) + b = 2 * (a * 2 ^ j + b / 2) + (b % 2) := by
      have hdm := Nat.div_add_mod b 2
      rw [pow_succ]; linarith
    rcases i with _ | i
    · simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero]
      rw [hdecomp]
      have hmod : (2 * (a * 2 ^ j + b / 2) + b % 2) % 2 = b % 2 := by omega
      simp [hmod]
    · have hbit : (2 * (a * 2 ^ j + b / 2) + (b % 2)).testBit (i + 1) = (a * 2 ^ j + b / 2).testBit i := by
        rw [Nat.testBit_succ]
        have : (2 * (a * 2 ^ j + b / 2) + b % 2) / 2 = a * 2 ^ j + b / 2 := by omega
        rw [this]
      rw [hdecomp, hbit, ih a (b / 2) i hdiv, Nat.testBit_succ]
      by_cases hi : i < j
      · simp [hi]
      · have hnot : ¬ (i + 1 < j + 1) := by omega
        have hsub : i + 1 - (j + 1) = i - j := by omega
        simp [hi, hnot, hsub]

private theorem popcount_mul_mersenne (A j : ℕ) (hA0 : 0 < A) (hAj : A < 2 ^ j) :
    ((Finset.range (Nat.log 2 (A * (2 ^ j - 1)) + 1)).filter
      (fun i => (A * (2 ^ j - 1)).testBit i)).card = j := by
  have hj1 : 1 ≤ j := by
    rcases j with _ | j
    · simp at hAj; omega
    · omega
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
  have hprod : A * (2 ^ j - 1) = (A - 1) * 2 ^ j + (2 ^ j - A) := by
    zify [h1, hA0, hAj.le]
    ring
  have hlow_lt : 2 ^ j - A < 2 ^ j := by omega
  have hhigh_lt : A - 1 < 2 ^ j := by omega
  have hbit_low : ∀ i < j, (A * (2 ^ j - 1)).testBit i = ! (A - 1).testBit i := by
    intro i hi
    rw [hprod, testBit_mul_two_pow_add j (A - 1) (2 ^ j - A) i hlow_lt, if_pos hi]
    have hxor : (2 ^ j - A) ^^^ (A - 1) = 2 ^ j - 1 := by
      have hsub : 2 ^ j - A = (2 ^ j - 1) - (A - 1) := by omega
      rw [hsub]
      have hsub_xor : ∀ (k x : ℕ), x < 2 ^ k → ((2 ^ k - 1) - x) ^^^ x = 2 ^ k - 1 := by
        intro k
        induction k with
        | zero =>
          intro x hx; have : x = 0 := by omega
          subst this; simp
        | succ k ih =>
          intro x hx
          apply Nat.eq_of_testBit_eq
          intro t
          rcases t with _ | t
          · rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
            simp only [Nat.zero_lt_succ, decide_true]
            have h1k : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ 2 (by decide)
            have : (2 ^ (k + 1) - 1 - x) % 2 = 1 - x % 2 := by
              rw [pow_succ]; omega
            simp only [Nat.testBit_zero]
            rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [this, h]
          · rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
            have hdiv1 : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
              have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
              rw [pow_succ]; omega
            have hdiv2 : (2 ^ (k + 1) - 1 - x) / 2 = (2 ^ k - 1) - x / 2 := by
              have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
              rw [pow_succ]; omega
            rw [hdiv1, hdiv2, ← Nat.testBit_xor, ih (x / 2) (by rw [pow_succ] at hx; omega)]
      exact hsub_xor j (A - 1) hhigh_lt
    have hbit := congrArg (fun z => z.testBit i) hxor
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi] at hbit
    cases h1' : (2 ^ j - A).testBit i <;> cases h2' : (A - 1).testBit i <;> simp_all
  have hbit_high : ∀ i, (A * (2 ^ j - 1)).testBit (j + i) = (A - 1).testBit i := by
    intro i
    rw [hprod, testBit_mul_two_pow_add j (A - 1) (2 ^ j - A) (j + i) hlow_lt]
    simp
  have hlog_le : Nat.log 2 (A * (2 ^ j - 1)) + 1 ≤ 2 * j := by
    have h2j : 2 ≤ 2 ^ j := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
    have hposN : 0 < A * (2 ^ j - 1) := Nat.mul_pos hA0 (by omega)
    have hlt2 : A * (2 ^ j - 1) < 2 ^ (2 * j) := by
      calc A * (2 ^ j - 1) < 2 ^ j * 2 ^ j := by nlinarith
        _ = 2 ^ (2 * j) := by rw [← pow_add, two_mul]
    exact Nat.log_lt_of_lt_pow hposN.ne' hlt2
  have hext :
      ((Finset.range (Nat.log 2 (A * (2 ^ j - 1)) + 1)).filter (fun i => (A * (2 ^ j - 1)).testBit i)).card =
      ((Finset.range (2 * j)).filter (fun i => (A * (2 ^ j - 1)).testBit i)).card := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hb⟩; exact ⟨by omega, hb⟩
    · rintro ⟨hi, hb⟩
      refine ⟨?_, hb⟩
      by_contra! hge
      have hltN : A * (2 ^ j - 1) < 2 ^ i :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _) (Nat.pow_le_pow_right (by decide) hge)
      have hf := Nat.testBit_lt_two_pow hltN
      rw [hf] at hb
      exact Bool.false_ne_true hb
  rw [hext]
  have hsplit_range : Finset.range (2 * j) = Finset.range j ∪ (Finset.range j).image (fun i => j + i) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      by_cases h : x < j
      · exact Or.inl h
      · exact Or.inr ⟨x - j, by omega, by omega⟩
    · rintro (h | ⟨i, hi, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range j).filter (fun i => (A * (2 ^ j - 1)).testBit i))
      (((Finset.range j).image (fun i => j + i)).filter (fun i => (A * (2 ^ j - 1)).testBit i)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1' := (Finset.mem_range.mp (Finset.mem_filter.mp hx1).1)
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨i, _, rfl⟩
    omega
  rw [hsplit_range, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  have hcard1 : ((Finset.range j).filter (fun i => (A * (2 ^ j - 1)).testBit i)).card =
      ((Finset.range j).filter (fun i => ¬ (A - 1).testBit i)).card := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hb⟩
      refine ⟨hi, ?_⟩
      rw [hbit_low i hi] at hb
      simpa using hb
    · rintro ⟨hi, hb⟩
      refine ⟨hi, ?_⟩
      rw [hbit_low i hi]
      simpa using hb
  have hcard2 : (((Finset.range j).image (fun i => j + i)).filter (fun i => (A * (2 ^ j - 1)).testBit i)).card =
      ((Finset.range j).filter (fun i => (A - 1).testBit i)).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
    congr 1
    ext i
    simp [hbit_high i]
  rw [hcard1, hcard2, Nat.add_comm]
  simpa using card_filter_add_not (Finset.range j) (fun i => (A - 1).testBit i = true)

private theorem fixed_mersenne_dvd_bound {n j : ℕ} (hodd : Odd n) (hn : 1 < n)
    (hnm : ∀ e : ℕ, n ≠ 2 ^ e - 1) (hfix : A332214 n = n)
    (hjP : (2 ^ j - 1).Prime) (hdvd : 2 ^ j - 1 ∣ n) :
    2 ^ j + 1 ≤ n / (2 ^ j - 1) ∧ 2 * j < Nat.log 2 n + 1 := by
  have hnotM := (fixed_not_mersenne_and_size hodd hn hnm hfix).1
  obtain ⟨A, hA⟩ := hdvd
  have hA_eq : n / (2 ^ j - 1) = A := by
    rw [hA, Nat.mul_div_cancel_left A hjP.pos]
  have hA0 : 0 < A := by
    by_contra h0
    have : A = 0 := by omega
    subst this; simp at hA; omega
  have hAodd : Odd A := by
    rcases Nat.even_or_odd A with ⟨k, hk⟩ | ho
    · exfalso
      rcases hodd with ⟨m, hm⟩
      rw [hk] at hA
      have : 2 ∣ n := ⟨k * (2 ^ j - 1), by rw [hA]; ring⟩
      omega
    · exact ho
  have hAge : 2 ^ j ≤ A := by
    by_contra! hlt
    have hpop := popcount_mul_mersenne A j hA0 hlt
    rw [mul_comm, ← hA] at hpop
    rw [hpop] at hnotM
    exact hnotM hjP
  have hAge1 : 2 ^ j + 1 ≤ A := by
    rcases hAodd with ⟨k, hk⟩
    have hj2 : 1 ≤ j := by
      rcases j with _ | j
      · norm_num at hjP
      · omega
    have h2even : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
    omega
  have hn_gt : 2 ^ (2 * j) ≤ n := by
    have hmul : (2 ^ j - 1) * (2 ^ j + 1) ≤ n := by
      rw [hA]; exact Nat.mul_le_mul_left _ hAge1
    have hsq : (2 ^ j - 1) * (2 ^ j + 1) = 2 ^ (2 * j) - 1 := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
      have h2 : 1 ≤ 2 ^ (2 * j) := Nat.one_le_pow (2 * j) 2 (by decide)
      zify [h1, h2]
      rw [two_mul, pow_add]; ring
    rw [hsq] at hmul
    have hne : n ≠ 2 ^ (2 * j) - 1 := hnm (2 * j)
    omega
  have hlog : 2 * j ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn_gt
  exact ⟨hA_eq ▸ hAge1, by omega⟩

private theorem isMersennePrime_iff_lt_500 {p : ℕ} (hp : p < 500) :
    IsMersennePrime p ↔ (p = 3 ∨ p = 7 ∨ p = 31 ∨ p = 127) := by
  constructor
  · rintro ⟨hpr, e, rfl⟩
    by_cases he : 9 ≤ e
    · have h512 : 512 ≤ 2 ^ e := calc 512 = 2 ^ 9 := by decide
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
      omega
    · interval_cases e
      · exact absurd hpr (by decide)
      · exact absurd hpr (by decide)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hpr (by decide)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hpr (by decide)
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact absurd hpr (fun h => by
          have hd : 3 ∣ 2 ^ 8 - 1 := ⟨85, by norm_num⟩
          rcases h.eq_one_or_self_of_dvd 3 hd with h1 | h2
          · norm_num at h1
          · norm_num at h2)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by decide, 2, by decide⟩
    · exact ⟨by decide, 3, by decide⟩
    · exact ⟨by decide, 5, by decide⟩
    · exact ⟨by decide, 7, by decide⟩

private theorem prime_of_trial (p B : ℕ) (hp : 2 ≤ p) (hB : p < B * B)
    (h : (List.range B).all (fun d => decide (d < 2) || decide (p % d ≠ 0)) = true) :
    p.Prime := by
  rw [Nat.prime_def_lt]
  refine ⟨hp, fun d hdl hd => ?_⟩
  by_contra hd1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  obtain ⟨q, hq⟩ := hd
  have hq_ge : 2 ≤ q := by
    by_contra! hlt
    interval_cases q <;> omega
  have hd_ge : 2 ≤ d := by omega
  have hmin : min d q < B := by
    by_contra! hge
    have h1 : B ≤ d := le_trans hge (min_le_left _ _)
    have h2 : B ≤ q := le_trans hge (min_le_right _ _)
    have : B * B ≤ d * q := Nat.mul_le_mul h1 h2
    omega
  rw [List.all_eq_true] at h
  have hm := h (min d q) (List.mem_range.mpr hmin)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
  have hge2 : 2 ≤ min d q := le_min hd_ge hq_ge
  rcases hm with hlt2 | hmod
  · omega
  · rcases le_total d q with hle | hle
    · rw [min_eq_left hle] at hmod
      exact hmod (Nat.mod_eq_zero_of_dvd ⟨q, hq⟩)
    · rw [min_eq_right hle] at hmod
      exact hmod (Nat.mod_eq_zero_of_dvd ⟨d, by rw [hq, mul_comm]⟩)

private theorem mersenne_prime_13 : (2 ^ 13 - 1).Prime :=
  prime_of_trial (2 ^ 13 - 1) 91 (by decide) (by decide) (by decide +kernel)

private theorem mersenne_prime_17 : (2 ^ 17 - 1).Prime :=
  prime_of_trial (2 ^ 17 - 1) 363 (by decide) (by decide) (by decide +kernel)

private theorem mersenne_prime_19 : (2 ^ 19 - 1).Prime :=
  prime_of_trial (2 ^ 19 - 1) 725 (by decide) (by decide) (by decide +kernel)

private theorem not_mersenne_prime_of_dvd {k d : ℕ} (hd1 : 1 < d) (hdk : d < 2 ^ k - 1)
    (hdvd : d ∣ 2 ^ k - 1) : ¬ (2 ^ k - 1).Prime := by
  intro h
  rcases h.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private theorem not_mersenne_prime_8 : ¬ (2 ^ 8 - 1).Prime :=
  not_mersenne_prime_of_dvd (d := 3) (by decide) (by norm_num) ⟨85, by norm_num⟩

private theorem not_mersenne_prime_9 : ¬ (2 ^ 9 - 1).Prime :=
  not_mersenne_prime_of_dvd (d := 7) (by decide) (by norm_num) ⟨73, by norm_num⟩

private theorem not_mersenne_prime_10 : ¬ (2 ^ 10 - 1).Prime :=
  not_mersenne_prime_of_dvd (d := 3) (by decide) (by norm_num) ⟨341, by norm_num⟩

private theorem not_mersenne_prime_11 : ¬ (2 ^ 11 - 1).Prime :=
  not_mersenne_prime_of_dvd (d := 23) (by decide) (by norm_num) ⟨89, by norm_num⟩

private theorem not_mersenne_prime_12 : ¬ (2 ^ 12 - 1).Prime :=
  not_mersenne_prime_of_dvd (d := 3) (by decide) (by norm_num) ⟨1365, by norm_num⟩

private theorem not_mersenne_prime_14 : ¬ (2 ^ 14 - 1).Prime :=
  not_mersenne_prime_of_dvd (d := 3) (by decide) (by norm_num) ⟨5461, by norm_num⟩

private theorem not_mersenne_prime_15 : ¬ (2 ^ 15 - 1).Prime :=
  not_mersenne_prime_of_dvd (d := 7) (by decide) (by norm_num) ⟨4681, by norm_num⟩

private theorem not_mersenne_prime_16 : ¬ (2 ^ 16 - 1).Prime :=
  not_mersenne_prime_of_dvd (d := 3) (by decide) (by norm_num) ⟨21845, by norm_num⟩

private theorem not_mersenne_prime_18 : ¬ (2 ^ 18 - 1).Prime :=
  not_mersenne_prime_of_dvd (d := 3) (by decide) (by norm_num) ⟨87381, by norm_num⟩

private theorem mersenne_prime_iff_le_19 {k : ℕ} (hk1 : 1 ≤ k) (hk19 : k ≤ 19) :
    (2 ^ k - 1).Prime ↔ (k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 13 ∨ k = 17 ∨ k = 19) := by
  constructor
  · intro hp
    interval_cases k
    · exact absurd hp (by decide)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hp (by decide)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hp (by decide)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd hp not_mersenne_prime_8
    · exact absurd hp not_mersenne_prime_9
    · exact absurd hp not_mersenne_prime_10
    · exact absurd hp not_mersenne_prime_11
    · exact absurd hp not_mersenne_prime_12
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd hp not_mersenne_prime_14
    · exact absurd hp not_mersenne_prime_15
    · exact absurd hp not_mersenne_prime_16
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact absurd hp not_mersenne_prime_18
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · decide
    · decide
    · decide
    · decide
    · exact mersenne_prime_13
    · exact mersenne_prime_17
    · exact mersenne_prime_19

private theorem count_nonMersenne_lt_500 {N : ℕ} (hN : N ≤ 500) :
    by classical
    exact Nat.count (fun p => p.Prime ∧ ¬ IsMersennePrime p) N =
      ((Finset.range N).filter (fun p => p.Prime ∧ p ≠ 3 ∧ p ≠ 7 ∧ p ≠ 31 ∧ p ≠ 127)).card := by
  classical
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hpN, hpr, hnm⟩
    refine ⟨hpN, hpr, ?_⟩
    rw [isMersennePrime_iff_lt_500 (by omega)] at hnm
    tauto
  · rintro ⟨hpN, hpr, h3, h7, h31, h127⟩
    refine ⟨hpN, hpr, ?_⟩
    rw [isMersennePrime_iff_lt_500 (by omega)]
    tauto

private theorem nonMersennePrime_eq_of_lt_500 {c p : ℕ} (hp : p < 500) (hpr : p.Prime)
    (h3 : p ≠ 3) (h7 : p ≠ 7) (h31 : p ≠ 31) (h127 : p ≠ 127)
    (hc : ((Finset.range p).filter (fun q => q.Prime ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 31 ∧ q ≠ 127)).card = c) :
    nonMersennePrime c = p := by
  classical
  have hP : p.Prime ∧ ¬ IsMersennePrime p := by
    refine ⟨hpr, ?_⟩
    rw [isMersennePrime_iff_lt_500 hp]
    tauto
  have hcnt : Nat.count (fun q => q.Prime ∧ ¬ IsMersennePrime q) p = c := by
    rw [count_nonMersenne_lt_500 hp.le, hc]
  rw [← hcnt]
  exact Nat.nth_count hP

private theorem nonMersennePrime_lt_of_count {c N : ℕ}
    (hinf : Set.Infinite {p : ℕ | p.Prime ∧ ¬ IsMersennePrime p})
    (hN : N ≤ 500)
    (hc : c < ((Finset.range N).filter (fun q => q.Prime ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 31 ∧ q ≠ 127)).card) :
    nonMersennePrime c < N := by
  classical
  by_contra! hge
  have hmono := Nat.count_monotone (fun q => q.Prime ∧ ¬ IsMersennePrime q) hge
  rw [nonMersennePrime, Nat.count_nth_of_infinite hinf c, count_nonMersenne_lt_500 hN] at hmono
  omega

private theorem count_nm_90 :
    ((Finset.range 90).filter (fun q => q.Prime ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 31 ∧ q ≠ 127)).card = 21 := by
  decide +kernel

private theorem count_nm_114 :
    ((Finset.range 114).filter (fun q => q.Prime ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 31 ∧ q ≠ 127)).card = 27 := by
  decide +kernel

private theorem count_nm_354 :
    ((Finset.range 354).filter (fun q => q.Prime ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 31 ∧ q ≠ 127)).card = 67 := by
  decide +kernel

private theorem A332211_eq_table {k : ℕ} (hk2 : 2 ≤ k) (hk19 : k ≤ 19) :
    A332211 k = ([0, 2, 3, 7, 5, 31, 11, 127, 13, 17, 19, 23, 29, 8191, 37, 41, 43, 131071, 47, 524287] : List ℕ).getD k 1 := by
  classical
  have hcnt_nm : ∀ m ≤ 19,
      ((Finset.Icc 1 (m - 1)).filter (fun j => ¬ (2 ^ j - 1).Prime)).card =
      ((Finset.Icc 1 (m - 1)).filter (fun j => j ≠ 2 ∧ j ≠ 3 ∧ j ≠ 5 ∧ j ≠ 7 ∧ j ≠ 13 ∧ j ≠ 17 ∧ j ≠ 19)).card := by
    intro m hm
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj1, hjm⟩, hnp⟩
      refine ⟨⟨hj1, hjm⟩, ?_⟩
      rw [mersenne_prime_iff_le_19 hj1 (by omega)] at hnp
      tauto
    · rintro ⟨⟨hj1, hjm⟩, hrest⟩
      refine ⟨⟨hj1, hjm⟩, ?_⟩
      rw [mersenne_prime_iff_le_19 hj1 (by omega)]
      tauto
  unfold A332211
  interval_cases k
  · rw [if_pos (by decide)]; rfl
  · rw [if_pos (by decide)]; rfl
  · rw [if_neg (by decide), hcnt_nm 4 (by decide)]
    exact nonMersennePrime_eq_of_lt_500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [if_pos (by decide)]; rfl
  · rw [if_neg (by decide), hcnt_nm 6 (by decide)]
    exact nonMersennePrime_eq_of_lt_500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [if_pos (by decide)]; rfl
  · rw [if_neg not_mersenne_prime_8, hcnt_nm 8 (by decide)]
    exact nonMersennePrime_eq_of_lt_500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [if_neg not_mersenne_prime_9, hcnt_nm 9 (by decide)]
    exact nonMersennePrime_eq_of_lt_500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [if_neg not_mersenne_prime_10, hcnt_nm 10 (by decide)]
    exact nonMersennePrime_eq_of_lt_500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [if_neg not_mersenne_prime_11, hcnt_nm 11 (by decide)]
    exact nonMersennePrime_eq_of_lt_500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [if_neg not_mersenne_prime_12, hcnt_nm 12 (by decide)]
    exact nonMersennePrime_eq_of_lt_500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [if_pos mersenne_prime_13]; rfl
  · rw [if_neg not_mersenne_prime_14, hcnt_nm 14 (by decide)]
    exact nonMersennePrime_eq_of_lt_500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [if_neg not_mersenne_prime_15, hcnt_nm 15 (by decide)]
    exact nonMersennePrime_eq_of_lt_500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [if_neg not_mersenne_prime_16, hcnt_nm 16 (by decide)]
    exact nonMersennePrime_eq_of_lt_500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [if_pos mersenne_prime_17]; rfl
  · rw [if_neg not_mersenne_prime_18, hcnt_nm 18 (by decide)]
    exact nonMersennePrime_eq_of_lt_500 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [if_pos mersenne_prime_19]; rfl

private theorem A332211_small_le_bound {k B : ℕ}
    (hinf : Set.Infinite {p : ℕ | p.Prime ∧ ¬ IsMersennePrime p})
    (hk2 : 2 ≤ k) (hnm : ¬ (2 ^ k - 1).Prime) (hB : B + 1 ≤ 500)
    (hcard : (if 20 ≤ k then k - 8 else k - 1) <
      ((Finset.range (B + 1)).filter (fun q => q.Prime ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 31 ∧ q ≠ 127)).card) :
    A332211 k ≤ B := by
  classical
  unfold A332211
  rw [if_neg hnm]
  set c := ((Finset.Icc 1 (k - 1)).filter (fun j => ¬ (2 ^ j - 1).Prime)).card
  have hc_le : c ≤ if 20 ≤ k then k - 8 else k - 1 := by
    split_ifs with hk20
    · have hsub : ({2, 3, 5, 7, 13, 17, 19} : Finset ℕ) ⊆
          (Finset.Icc 1 (k - 1)).filter (fun j => (2 ^ j - 1).Prime) := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        · rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        · exact (mersenne_prime_iff_le_19 (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
            (by rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)).mpr hj
      have hcard7 : 7 ≤ ((Finset.Icc 1 (k - 1)).filter (fun j => (2 ^ j - 1).Prime)).card :=
        le_trans (by decide) (Finset.card_le_card hsub)
      have hsum : ((Finset.Icc 1 (k - 1)).filter (fun j => (2 ^ j - 1).Prime)).card + c =
          (Finset.Icc 1 (k - 1)).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : (2 ^ x - 1).Prime <;> simp [h]
      simp only [Nat.card_Icc] at hsum
      omega
    · have hle : c ≤ (Finset.Icc 1 (k - 1)).card := Finset.card_filter_le _ _
      simp only [Nat.card_Icc] at hle
      omega
  have hlt := nonMersennePrime_lt_of_count hinf hB (lt_of_le_of_lt hc_le hcard)
  omega

private theorem prune_mono (qj j' w2 n2 : ℕ) (hq : 3 ≤ qj)
    (h0 : (2 * w2 + 2) <<< j' ≤ n2) :
    ∀ e : ℕ, (2 * (w2 * 2 ^ e) + 2) <<< j' ≤ n2 * qj ^ e := by
  intro e
  induction e with
  | zero => simpa using h0
  | succ e ih =>
    rw [Nat.shiftLeft_eq] at ih ⊢
    have hstep : (2 * (w2 * 2 ^ (e + 1)) + 2) * 2 ^ j' ≤ 3 * ((2 * (w2 * 2 ^ e) + 2) * 2 ^ j') := by
      have h2 : 2 * (w2 * 2 ^ (e + 1)) + 2 ≤ 3 * (2 * (w2 * 2 ^ e) + 2) := by
        have heq : 2 * (w2 * 2 ^ (e + 1)) + 2 = 4 * (w2 * 2 ^ e) + 2 := by rw [pow_succ]; ring
        omega
      calc (2 * (w2 * 2 ^ (e + 1)) + 2) * 2 ^ j'
          ≤ (3 * (2 * (w2 * 2 ^ e) + 2)) * 2 ^ j' := Nat.mul_le_mul_right _ h2
        _ = 3 * ((2 * (w2 * 2 ^ e) + 2) * 2 ^ j') := by ring
    calc (2 * (w2 * 2 ^ (e + 1)) + 2) * 2 ^ j'
        ≤ 3 * ((2 * (w2 * 2 ^ e) + 2) * 2 ^ j') := hstep
      _ ≤ 3 * (n2 * qj ^ e) := Nat.mul_le_mul_left 3 ih
      _ ≤ qj * (n2 * qj ^ e) := Nat.mul_le_mul_right _ hq
      _ = n2 * qj ^ (e + 1) := by rw [pow_succ]; ring

private theorem dfs_loop_sound (qj j' : ℕ) (hq : 3 ≤ qj) (ih : ℕ → ℕ → Bool) :
    ∀ (fuel w2 n2 : ℕ),
      (Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
        (fun _ _ => false)
        (fun _ loop w2 n2 =>
          if (2 * w2 + 2) <<< j' ≤ n2 then true
          else ih (2 * w2 + 1) n2 && loop (2 * w2) (n2 * qj))
        fuel w2 n2 = true) →
      ∀ e : ℕ, (2 * (w2 * 2 ^ e) + 2) <<< j' ≤ n2 * qj ^ e ∨
        ih (2 * (w2 * 2 ^ e) + 1) (n2 * qj ^ e) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro w2 n2 h; simp at h
  | succ fuel ih_f =>
    intro w2 n2 h e
    dsimp only at h
    split_ifs at h with hpr
    · exact Or.inl (prune_mono qj j' w2 n2 hq hpr e)
    · simp only [Bool.and_eq_true] at h
      rcases e with _ | e
      · exact Or.inr (by simpa using h.1)
      · have hsub := ih_f (2 * w2) (n2 * qj) h.2 e
        have hw : 2 * w2 * 2 ^ e = w2 * 2 ^ (e + 1) := by rw [pow_succ]; ring
        have hn : n2 * qj * qj ^ e = n2 * qj ^ (e + 1) := by rw [pow_succ]; ring
        rwa [hw, hn] at hsub

private theorem div_two_pow_step {n k k' : ℕ} (hk' : k' < k)
    (h1 : n.testBit k' = true)
    (h0 : ∀ i, k' < i → i < k → n.testBit i = false) :
    n / 2 ^ k' = 2 * ((n / 2 ^ k) * 2 ^ (k - 1 - k')) + 1 := by
  have hk_eq : k = k' + 1 + (k - 1 - k') := by omega
  have hdiv_step : ∀ m : ℕ, (∀ i, k' < i → i < k' + 1 + m → n.testBit i = false) →
      n / 2 ^ (k' + 1) = (n / 2 ^ (k' + 1 + m)) * 2 ^ m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ihm =>
      intro hz
      have hprev := ihm fun i hi1 hi2 => hz i hi1 (by omega)
      have hbit : n.testBit (k' + 1 + m) = false := hz (k' + 1 + m) (by omega) (by omega)
      rw [Nat.testBit_eq_decide_div_mod_eq] at hbit
      have hmod0 : (n / 2 ^ (k' + 1 + m)) % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ (k' + 1 + m)) with h | h
        · exact h
        · simp [h] at hbit
      have hdiv2 : n / 2 ^ (k' + 1 + m) = (n / 2 ^ (k' + 1 + (m + 1))) * 2 := by
        rw [show k' + 1 + (m + 1) = (k' + 1 + m) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul]
        omega
      rw [hprev, hdiv2, pow_succ]
      ring
  have htop := hdiv_step (k - 1 - k') (fun i hi1 hi2 => h0 i hi1 (by omega))
  rw [← hk_eq] at htop
  rw [Nat.testBit_eq_decide_div_mod_eq] at h1
  have hmod1 : (n / 2 ^ k') % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k') with h | h
    · simp [h] at h1
    · exact h
  have hdiv_k' : n / 2 ^ (k' + 1) = (n / 2 ^ k') / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  omega

private theorem dfs_sound_core {n : ℕ} (hodd : Odd n)
    (hge3 : ∀ k, 2 ≤ k → 3 ≤ A332211 k)
    (hones_pos : ∀ i, ¬ n.testBit i → 1 ≤ ((Finset.range i).filter (fun k => n.testBit k)).card)
    (qAt : ℕ → ℕ)
    (hqAt : ∀ k, 2 ≤ k → k ≤ 19 → A332211 k = qAt k)
    (checkDFS : ℕ → ℕ → ℕ → Bool)
    (h0 : ∀ w num, checkDFS 0 w num = decide (num ≠ w))
    (hsucc : ∀ j' w num, checkDFS (j' + 1) w num =
      Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
        (fun _ _ => false)
        (fun _ loop w2 n2 =>
          if (2 * w2 + 2) <<< j' ≤ n2 then true
          else checkDFS j' (2 * w2 + 1) n2 && loop (2 * w2) (n2 * qAt (j' + 2)))
        40 w num) :
    ∀ j' : ℕ, j' + 1 ≤ 18 → ∀ w num k : ℕ,
      w = n / 2 ^ k →
      ((Finset.range k).filter (fun i => n.testBit i)).card = j' →
      n = num * ∏ i ∈ (Finset.range k).filter (fun i => ¬ n.testBit i),
        A332211 (1 + ((Finset.range i).filter (fun t => n.testBit t)).card) →
      checkDFS j' w num = true → False := by
  intro j'
  induction j' with
  | zero =>
    intro _ w num k hw hcard hprod hchk
    have hk0 : k = 0 := by
      by_contra hne
      have h0bit : n.testBit 0 = true := by
        rw [Nat.testBit_zero]; rcases hodd with ⟨m, rfl⟩; simp
      have hpos : 0 < ((Finset.range k).filter (fun i => n.testBit i)).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h0bit⟩⟩
      omega
    subst hk0
    simp only [pow_zero, Nat.div_one, Finset.range_zero, Finset.filter_empty, Finset.prod_empty, mul_one] at hw hprod
    rw [h0, decide_eq_true_eq] at hchk
    exact hchk (hprod.symm.trans hw.symm)
  | succ j' ih =>
    intro hjle w num k hw hcard hprod hchk
    have hnonemp : ((Finset.range k).filter (fun i => n.testBit i)).Nonempty :=
      Finset.card_pos.mp (by omega)
    set k' := ((Finset.range k).filter (fun i => n.testBit i)).max' hnonemp with hk'_def
    have hk'_mem : k' ∈ (Finset.range k).filter (fun i => n.testBit i) := Finset.max'_mem _ _
    have hk'_lt : k' < k := Finset.mem_range.mp (Finset.mem_filter.mp hk'_mem).1
    have hk'_bit : n.testBit k' = true := (Finset.mem_filter.mp hk'_mem).2
    have hzero_between : ∀ i, k' < i → i < k → n.testBit i = false := by
      intro i hi1 hi2
      by_contra hne
      have hbt : n.testBit i = true := by
        cases h : n.testBit i
        · exact absurd h hne
        · rfl
      have hle := Finset.le_max' ((Finset.range k).filter (fun i => n.testBit i)) i
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi2, hbt⟩)
      omega
    set e := k - 1 - k'
    have hdiv_w' : n / 2 ^ k' = 2 * (w * 2 ^ e) + 1 := by
      rw [hw]; exact div_two_pow_step hk'_lt hk'_bit hzero_between
    have hcard' : ((Finset.range k').filter (fun i => n.testBit i)).card = j' := by
      have hpart : (Finset.range k).filter (fun i => n.testBit i) =
          insert k' ((Finset.range k').filter (fun i => n.testBit i)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨hik, hib⟩
          by_cases heq : i = k'
          · exact Or.inl heq
          · right
            have hle := Finset.le_max' ((Finset.range k).filter (fun i => n.testBit i)) i
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik, hib⟩)
            exact ⟨by omega, hib⟩
        · rintro (rfl | ⟨hik', hib⟩)
          · exact ⟨hk'_lt, hk'_bit⟩
          · exact ⟨by omega, hib⟩
      have hnotmem : k' ∉ (Finset.range k').filter (fun i => n.testBit i) := by
        simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hpart, Finset.card_insert_of_notMem hnotmem] at hcard
      omega
    have hzeros_split : (Finset.range k).filter (fun i => ¬ n.testBit i) =
        (Finset.range k').filter (fun i => ¬ n.testBit i) ∪ Finset.Ico (k' + 1) k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      constructor
      · rintro ⟨hik, hib⟩
        by_cases hlt : i < k'
        · exact Or.inl ⟨hlt, hib⟩
        · right
          have hne : i ≠ k' := by rintro rfl; exact hib hk'_bit
          omega
      · rintro (⟨hlt, hib⟩ | ⟨h1, h2⟩)
        · exact ⟨by omega, hib⟩
        · exact ⟨h2, by rw [hzero_between i (by omega) h2]; decide⟩
    have hdisj_z : Disjoint ((Finset.range k').filter (fun i => ¬ n.testBit i)) (Finset.Ico (k' + 1) k) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
      have := (Finset.mem_Ico.mp hi2).1
      omega
    have hmid_prod : ∏ i ∈ Finset.Ico (k' + 1) k,
        A332211 (1 + ((Finset.range i).filter (fun t => n.testBit t)).card) =
        qAt (j' + 2) ^ e := by
      have hconst : ∀ i ∈ Finset.Ico (k' + 1) k,
          A332211 (1 + ((Finset.range i).filter (fun t => n.testBit t)).card) = qAt (j' + 2) := by
        intro i hi
        rcases Finset.mem_Ico.mp hi with ⟨hi1, hi2⟩
        have heq_set : (Finset.range i).filter (fun t => n.testBit t) =
            (Finset.range k).filter (fun t => n.testBit t) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hti, htb⟩; exact ⟨by omega, htb⟩
          · rintro ⟨htk, htb⟩
            have hle := Finset.le_max' ((Finset.range k).filter (fun i => n.testBit i)) t
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htk, htb⟩)
            exact ⟨by omega, htb⟩
        rw [heq_set, hcard]
        have : 1 + (j' + 1) = j' + 2 := by omega
        rw [this]
        exact hqAt (j' + 2) (by omega) (by omega)
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, Nat.card_Ico]
      congr 1; omega
    have hprod' : n = (num * qAt (j' + 2) ^ e) *
        ∏ i ∈ (Finset.range k').filter (fun i => ¬ n.testBit i),
          A332211 (1 + ((Finset.range i).filter (fun t => n.testBit t)).card) := by
      calc n = num * ∏ i ∈ (Finset.range k).filter (fun i => ¬ n.testBit i),
            A332211 (1 + ((Finset.range i).filter (fun t => n.testBit t)).card) := hprod
        _ = num * ((∏ i ∈ (Finset.range k').filter (fun i => ¬ n.testBit i),
            A332211 (1 + ((Finset.range i).filter (fun t => n.testBit t)).card)) * qAt (j' + 2) ^ e) := by
            rw [hzeros_split, Finset.prod_union hdisj_z, hmid_prod]
        _ = (num * qAt (j' + 2) ^ e) *
            ∏ i ∈ (Finset.range k').filter (fun i => ¬ n.testBit i),
              A332211 (1 + ((Finset.range i).filter (fun t => n.testBit t)).card) := by ring
    have hq3 : 3 ≤ qAt (j' + 2) := by
      rw [← hqAt (j' + 2) (by omega) (by omega)]
      exact hge3 (j' + 2) (by omega)
    rw [hsucc] at hchk
    rcases dfs_loop_sound (qAt (j' + 2)) j' hq3 (checkDFS j') 40 w num hchk e with hpr | hrec
    · set zrem := ((Finset.range k').filter (fun i => ¬ n.testBit i)).card
      have hk'_sum : j' + zrem = k' := by
        have hdisj : Disjoint ((Finset.range k').filter (fun i => n.testBit i))
            ((Finset.range k').filter (fun i => ¬ n.testBit i)) :=
          Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp
        have hunion : (Finset.range k').filter (fun i => n.testBit i) ∪
            (Finset.range k').filter (fun i => ¬ n.testBit i) = Finset.range k' := by
          ext x
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            by_cases h : n.testBit x = true
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨hx, h⟩
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_range, hcard'] at this
        exact this.symm
      have hn_lt : n < (2 * (w * 2 ^ e) + 2) * 2 ^ k' := by
        have hdm := Nat.div_add_mod n (2 ^ k')
        have hmod := Nat.mod_lt n (pow_pos (by decide : 0 < 2) k')
        rw [hdiv_w'] at hdm
        nlinarith
      have hprod_ge : (num * qAt (j' + 2) ^ e) * 2 ^ zrem ≤ n := by
        rw [hprod']
        refine Nat.mul_le_mul_left _ ?_
        calc 2 ^ zrem = ∏ _i ∈ (Finset.range k').filter (fun i => ¬ n.testBit i), 2 := by
              rw [Finset.prod_const]
          _ ≤ ∏ i ∈ (Finset.range k').filter (fun i => ¬ n.testBit i),
                A332211 (1 + ((Finset.range i).filter (fun t => n.testBit t)).card) := by
              refine Finset.prod_le_prod' fun i hi => ?_
              have h1 := hones_pos i (Finset.mem_filter.mp hi).2
              have := hge3 (1 + ((Finset.range i).filter (fun t => n.testBit t)).card) (by omega)
              omega
      rw [Nat.shiftLeft_eq] at hpr
      have hpow_split : 2 ^ k' = 2 ^ j' * 2 ^ zrem := by rw [← pow_add, hk'_sum]
      rw [hpow_split] at hn_lt
      have hmul_le : (2 * (w * 2 ^ e) + 2) * (2 ^ j' * 2 ^ zrem) ≤ (num * qAt (j' + 2) ^ e) * 2 ^ zrem := by
        calc (2 * (w * 2 ^ e) + 2) * (2 ^ j' * 2 ^ zrem)
            = ((2 * (w * 2 ^ e) + 2) * 2 ^ j') * 2 ^ zrem := by ring
          _ ≤ (num * qAt (j' + 2) ^ e) * 2 ^ zrem := Nat.mul_le_mul_right _ hpr
      omega
    · exact ih (by omega) (2 * (w * 2 ^ e) + 1) (num * qAt (j' + 2) ^ e) k' hdiv_w'.symm hcard' hprod' hrec

private theorem fixed_popcount_ge_20 {n : ℕ} (hodd : Odd n) (hn : 1 < n)
    (hfix : A332214 n = n)
    (hfact : A332214 n =
      A332211 ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card *
      ∏ i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i),
        A332211 (1 + ((Finset.range i).filter (fun k => n.testBit k)).card))
    (hnotM : ¬ (2 ^ ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card - 1).Prime)
    (hs4 : 4 ≤ ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card)
    (hge3 : ∀ k, 2 ≤ k → 3 ≤ A332211 k)
    (hones_pos : ∀ i, ¬ n.testBit i → 1 ≤ ((Finset.range i).filter (fun k => n.testBit k)).card) :
    20 ≤ ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card := by
  let qAt : ℕ → ℕ := fun k =>
    ([0, 2, 3, 7, 5, 31, 11, 127, 13, 17, 19, 23, 29, 8191, 37, 41, 43, 131071, 47, 524287] : List ℕ).getD k 1
  let checkDFS : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
      (fun w num => decide (num ≠ w))
      (fun j' ih w num =>
        Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
          (fun _ _ => false)
          (fun _ loop w2 n2 =>
            if (2 * w2 + 2) <<< j' ≤ n2 then true
            else ih (2 * w2 + 1) n2 && loop (2 * w2) (n2 * qAt (j' + 2)))
          40 w num)
  have hcert : ([4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18] : List ℕ).all
      (fun s => checkDFS (s - 1) 1 (qAt s)) = true := by
    decide +kernel
  have hsound := dfs_sound_core hodd hge3 hones_pos qAt
    (fun k hk2 hk19 => A332211_eq_table hk2 hk19) checkDFS
    (fun _ _ => rfl) (fun _ _ _ => rfl)
  by_contra! hlt20
  set s := ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card
  have hsin : s ∈ ([4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18] : List ℕ) := by
    interval_cases s
    · simp
    · exact absurd (by decide : (2 ^ 5 - 1).Prime) hnotM
    · simp
    · exact absurd (by decide : (2 ^ 7 - 1).Prime) hnotM
    · simp
    · simp
    · simp
    · simp
    · simp
    · exact absurd mersenne_prime_13 hnotM
    · simp
    · simp
    · simp
    · exact absurd mersenne_prime_17 hnotM
    · simp
    · exact absurd mersenne_prime_19 hnotM
  have hs18 : s ≤ 18 := by
    have : s ≠ 19 := fun h => hnotM (h ▸ mersenne_prime_19)
    omega
  rw [List.all_eq_true] at hcert
  have hchk := hcert s hsin
  have hpos : 0 < n := by omega
  have hw1 : 1 = n / 2 ^ (Nat.log 2 n) := by
    have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hpos.ne'
    have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    rw [pow_succ] at h2
    have hdiv_ge : 1 ≤ n / 2 ^ Nat.log 2 n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have hdiv_lt : n / 2 ^ Nat.log 2 n < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have htop : n.testBit (Nat.log 2 n) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← hw1]; decide
  have hcard_log : ((Finset.range (Nat.log 2 n)).filter (fun i => n.testBit i)).card = s - 1 := by
    have hsplit : (Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i) =
        insert (Nat.log 2 n) ((Finset.range (Nat.log 2 n)).filter (fun i => n.testBit i)) := by
      rw [Finset.range_add_one, Finset.filter_insert, if_pos htop]
    have hnot : Nat.log 2 n ∉ (Finset.range (Nat.log 2 n)).filter (fun i => n.testBit i) := by
      simp only [Finset.mem_filter, Finset.mem_range]; omega
    have : s = ((Finset.range (Nat.log 2 n)).filter (fun i => n.testBit i)).card + 1 := by
      change ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card = _
      rw [hsplit, Finset.card_insert_of_notMem hnot]
    omega
  have hzeros_eq : (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i) =
      (Finset.range (Nat.log 2 n)).filter (fun i => ¬ n.testBit i) := by
    rw [Finset.range_add_one, Finset.filter_insert, if_neg (by rw [htop]; exact not_not.mpr rfl)]
  have hprod0 : n = qAt s * ∏ i ∈ (Finset.range (Nat.log 2 n)).filter (fun i => ¬ n.testBit i),
      A332211 (1 + ((Finset.range i).filter (fun t => n.testBit t)).card) := by
    calc n = A332214 n := hfix.symm
      _ = A332211 s * ∏ i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i),
            A332211 (1 + ((Finset.range i).filter (fun t => n.testBit t)).card) := hfact
      _ = qAt s * ∏ i ∈ (Finset.range (Nat.log 2 n)).filter (fun i => ¬ n.testBit i),
            A332211 (1 + ((Finset.range i).filter (fun t => n.testBit t)).card) := by
            rw [hzeros_eq, A332211_eq_table (by omega) (by omega)]
  exact hsound (s - 1) (by omega) 1 (qAt s) (Nat.log 2 n) hw1 hcard_log hprod0 hchk

private theorem pow_two_mod_mersenne (m p : ℕ) (_hp : 1 ≤ p) :
    2 ^ m % (2 ^ p - 1) = 2 ^ (m % p) % (2 ^ p - 1) := by
  have hdiv : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
  have h2p : 2 ^ p % (2 ^ p - 1) = 1 % (2 ^ p - 1) := by
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    have hsub : 2 ^ p = (2 ^ p - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hsub]
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  conv_lhs => rw [hdiv, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, h2p, ← Nat.pow_mod, one_pow, ← Nat.mul_mod, one_mul]

private theorem mersenne_not_dvd_z1 {s j : ℕ} (hj1 : 1 ≤ j) (hjs : j < s) :
    ¬ (2 ^ (j + 1) - 1) ∣ (2 ^ (s + 1) - 1 - 2 ^ j) := by
  intro hdvd
  set M := 2 ^ (j + 1) - 1
  set r := (s + 1) % (j + 1)
  have hr : r ≤ j := Nat.lt_succ_iff.mp (Nat.mod_lt (s + 1) (by omega))
  have h2r_le : 2 ^ r ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hr
  have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have h2j_lt : 2 ^ j < M := by
    have : 2 ≤ 2 ^ j := calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
    dsimp [M]; rw [pow_succ]; omega
  have h2r_lt : 2 ^ r < M := lt_of_le_of_lt h2r_le h2j_lt
  have hn_add : (2 ^ (s + 1) - 1 - 2 ^ j) + (2 ^ j + 1) = 2 ^ (s + 1) := by
    have hbig : 2 ^ (j + 1) ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at hbig; omega
  have hmod : (2 ^ (s + 1)) % M = (2 ^ j + 1) % M := by
    rw [← hn_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
  rw [pow_two_mod_mersenne (s + 1) (j + 1) (by omega)] at hmod
  rw [Nat.mod_eq_of_lt h2r_lt] at hmod
  by_cases hj_eq1 : j = 1
  · subst hj_eq1
    have hM3 : M = 3 := by decide
    have : (2 ^ 1 + 1) % M = 0 := by rw [hM3]; decide
    rw [this] at hmod
    omega
  · have h2j1_lt : 2 ^ j + 1 < M := by
      have : 4 ≤ 2 ^ j := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp [M]; rw [pow_succ]; omega
    rw [Nat.mod_eq_of_lt h2j1_lt] at hmod
    omega

private theorem mersenne_dvd_z2_forces_j1_eq_2 {s j1 j2 : ℕ}
    (hj1 : 2 ≤ j1) (hj12 : j1 ≤ j2) (hj2_3 : 3 ≤ j2) (hj2s : j2 < s)
    (hdvd : (2 ^ j2 - 1) ∣ (2 ^ (s + 2) - 1 - 2 ^ (j1 - 1) - 2 ^ j2)) :
    j1 = 2 := by
  set M := 2 ^ j2 - 1
  set r := (s + 2) % j2
  have hr : r ≤ j2 - 1 := Nat.lt_succ_iff.mp (by have := Nat.mod_lt (s + 2) (by omega : 0 < j2); omega)
  have h2r_le : 2 ^ r ≤ 2 ^ (j2 - 1) := Nat.pow_le_pow_right (by decide) hr
  have h2j1_le : 2 ^ (j1 - 1) ≤ 2 ^ (j2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2j2_eq : 2 ^ j2 = 2 * 2 ^ (j2 - 1) := by
    rcases j2 with _ | j2'
    · omega
    · simp [pow_succ, mul_comm]
  have h2j2_ge8 : 8 ≤ 2 ^ j2 := calc 8 = 2 ^ 3 := by decide
    _ ≤ 2 ^ j2 := Nat.pow_le_pow_right (by decide) hj2_3
  have h2j1_ge2 : 2 ≤ 2 ^ (j1 - 1) := calc 2 = 2 ^ 1 := by decide
    _ ≤ 2 ^ (j1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hn_add : (2 ^ (s + 2) - 1 - 2 ^ (j1 - 1) - 2 ^ j2) + (2 ^ j2 + 2 ^ (j1 - 1) + 1) = 2 ^ (s + 2) := by
    have hbig : 2 ^ (j2 + 2) ≤ 2 ^ (s + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ, pow_succ] at hbig
    omega
  have hmod : (2 ^ (s + 2)) % M = (2 ^ j2 + 2 ^ (j1 - 1) + 1) % M := by
    rw [← hn_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
  rw [pow_two_mod_mersenne (s + 2) j2 (by omega)] at hmod
  have h2j2_mod : (2 ^ j2 + 2 ^ (j1 - 1) + 1) % M = (2 ^ (j1 - 1) + 2) % M := by
    have : 2 ^ j2 + 2 ^ (j1 - 1) + 1 = M + (2 ^ (j1 - 1) + 2) := by dsimp [M]; omega
    rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  rw [h2j2_mod] at hmod
  have h1 : 2 ^ r % M = 2 ^ r := Nat.mod_eq_of_lt (by dsimp [M]; omega)
  have h2 : (2 ^ (j1 - 1) + 2) % M = 2 ^ (j1 - 1) + 2 := Nat.mod_eq_of_lt (by dsimp [M]; omega)
  rw [h1, h2] at hmod
  by_contra hne
  have hj1_ge3 : 2 ≤ j1 - 1 := by omega
  have h4dvd : 4 ∣ 2 ^ (j1 - 1) := by
    have : 2 ^ 2 ∣ 2 ^ (j1 - 1) := pow_dvd_pow 2 hj1_ge3
    simpa using this
  have hr2 : 2 ≤ r := by
    by_contra! hlt
    interval_cases r <;> omega
  have h4r : 4 ∣ 2 ^ r := by
    have : 2 ^ 2 ∣ 2 ^ r := pow_dvd_pow 2 hr2
    simpa using this
  omega

private theorem two_pow_gt_poly_75 : ∀ s : ℕ, 75 ≤ s → (64 * s ^ 2) ^ 4 < 2 ^ (s + 1) := by
  intro s hs
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs75 : s = 74
    · subst hs75; decide
    · have hih := ih (by omega)
      have hstep : (64 * (s + 1) ^ 2) ^ 4 ≤ 2 * (64 * s ^ 2) ^ 4 := by
        have hsq : (s + 1) ^ 8 ≤ 2 * s ^ 8 := by
          have h1 : (s + 1) ^ 2 * 10 ≤ s ^ 2 * 11 := by nlinarith
          have h2 : (s + 1) ^ 4 * 100 ≤ s ^ 4 * 121 := by
            have := Nat.mul_le_mul h1 h1
            linarith
          have h3 : (s + 1) ^ 8 * 10000 ≤ s ^ 8 * 14641 := by
            have := Nat.mul_le_mul h2 h2
            linarith
          omega
        calc (64 * (s + 1) ^ 2) ^ 4 = 64 ^ 4 * (s + 1) ^ 8 := by ring
          _ ≤ 64 ^ 4 * (2 * s ^ 8) := Nat.mul_le_mul_left (64 ^ 4) hsq
          _ = 2 * (64 * s ^ 2) ^ 4 := by ring
      have h2p : 2 ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by rw [pow_succ]; ring
      omega

private theorem add_eq_xor_of_and_zero : ∀ x y : ℕ, x &&& y = 0 → x + y = x ^^^ y := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hand
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : (x &&& y).testBit 0 = false := by rw [hand]; rfl
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at h0
      have hmod : x % 2 = 0 ∨ y % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
        rcases Nat.mod_two_eq_zero_or_one y with hy2 | hy2 <;> simp_all
      have hdiv_and : (x / 2) &&& (y / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.zero_testBit, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_and, hand]
        exact Nat.zero_testBit _
      have hrec := ih (x / 2) (by omega) (y / 2) hdiv_and
      apply Nat.eq_of_testBit_eq; intro i
      rcases i with _ | i
      · rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one x with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one y with h2 | h2
        · have : (x + y) % 2 = 0 := by omega
          simp [h1, h2, this]
        · have : (x + y) % 2 = 1 := by omega
          simp [h1, h2, this]
        · have : (x + y) % 2 = 1 := by omega
          simp [h1, h2, this]
        · exfalso; rcases hmod with hx2 | hy2 <;> omega
      · rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, ← Nat.testBit_xor, ← hrec]
        have hdiv_sum : (x + y) / 2 = x / 2 + y / 2 := by
          rcases hmod with hx2 | hy2 <;> omega
        rw [hdiv_sum]

private theorem fixed_zeros_ge_3 {n : ℕ} (hodd : Odd n) (hn : 1 < n)
    (hfix : A332214 n = n)
    (hinf : Set.Infinite {p : ℕ | p.Prime ∧ ¬ IsMersennePrime p})
    (hfact : A332214 n =
      A332211 ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card *
      ∏ i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i),
        A332211 (1 + ((Finset.range i).filter (fun k => n.testBit k)).card))
    (hnotM : ¬ (2 ^ ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card - 1).Prime)
    (hs20 : 20 ≤ ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card)
    (hZ1 : 1 ≤ ((Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i)).card)
    (hsum : ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card +
      ((Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i)).card = Nat.log 2 n + 1)
    (hle_sq : ∀ k, 2 ≤ k → ¬ (2 ^ k - 1).Prime → A332211 k ≤ 64 * k ^ 2)
    (hmdvd : ∀ j, (2 ^ j - 1).Prime → 2 ^ j - 1 ∣ n → 2 ^ j + 1 ≤ n / (2 ^ j - 1)) :
    3 ≤ ((Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i)).card := by
  set s := ((Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i)).card
  set Z := ((Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i)).card
  have hpos : 0 < n := by omega
  have h2pow : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 hpos.ne'
  have hlt2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have h0bit : n.testBit 0 = true := by
    rw [Nat.testBit_zero]; rcases hodd with ⟨m, rfl⟩; simp
  have htop : n.testBit (Nat.log 2 n) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h2' : n < 2 ^ (Nat.log 2 n + 1) := hlt2
    rw [pow_succ] at h2'
    have hdiv_ge : 1 ≤ n / 2 ^ Nat.log 2 n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have hdiv_lt : n / 2 ^ Nat.log 2 n < 2 := Nat.div_lt_of_lt_mul (by omega)
    have : n / 2 ^ Nat.log 2 n = 1 := by omega
    simp [this]
  have hord_le : ∀ {k : ℕ}, 2 ≤ k → k ≤ s → ¬ (2 ^ k - 1).Prime →
      (s ≤ 28 → A332211 k ≤ 89) ∧
      (s ≤ 34 → A332211 k ≤ 113) ∧
      (s ≤ 74 → A332211 k ≤ 353) ∧
      A332211 k ≤ 64 * s ^ 2 := by
    intro k hk2 hks hknm
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hs28
      refine A332211_small_le_bound hinf hk2 hknm (by decide) ?_
      rw [count_nm_90]; split_ifs <;> omega
    · intro hs34
      refine A332211_small_le_bound hinf hk2 hknm (by decide) ?_
      rw [count_nm_114]; split_ifs <;> omega
    · intro hs74
      refine A332211_small_le_bound hinf hk2 hknm (by decide) ?_
      rw [count_nm_354]; split_ifs <;> omega
    · exact le_trans (hle_sq k hk2 hknm) (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hks 2))
  have hkill_A : ∀ (U : ℕ),
      (U ^ 4 < 2 ^ (s + 1) ∨ (U ≤ 89 ∧ 20 ≤ s)) →
      2 ^ (s + 1) ≤ n →
      ∀ (A j : ℕ), n = A * (2 ^ j - 1) → (2 ^ j - 1).Prime → A ≤ U ^ 2 → False := by
    intro U hU hn_ge A j hAJ hjP hAU
    have hAge := hmdvd j hjP ⟨A, by rw [hAJ, mul_comm]⟩
    rw [hAJ, Nat.mul_div_cancel A hjP.pos] at hAge
    rcases hU with hU4 | ⟨hU89, hs20'⟩
    · have hlt : n < A ^ 2 := by
        have h1 : 2 ^ j - 1 < A := by
          have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
          omega
        have hApos : 0 < A := by omega
        calc n = A * (2 ^ j - 1) := hAJ
          _ < A * A := Nat.mul_lt_mul_of_pos_left h1 hApos
          _ = A ^ 2 := by ring
      have hA4 : A ^ 2 ≤ U ^ 4 := by
        calc A ^ 2 ≤ (U ^ 2) ^ 2 := Nat.pow_le_pow_left hAU 2
          _ = U ^ 4 := by ring
      omega
    · have hA7921 : A ≤ 7921 := by nlinarith
      have hj_le12 : j ≤ 12 := by
        by_contra! h13
        have : 8192 ≤ 2 ^ j := calc 8192 = 2 ^ 13 := by decide
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h13
        omega
      have hj_le7 : j ≤ 7 := by
        by_contra! h8
        interval_cases j
        · exact not_mersenne_prime_8 hjP
        · exact not_mersenne_prime_9 hjP
        · exact not_mersenne_prime_10 hjP
        · exact not_mersenne_prime_11 hjP
        · exact not_mersenne_prime_12 hjP
      have h2j_le : 2 ^ j - 1 ≤ 127 := by
        have : 2 ^ j ≤ 128 := calc 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hj_le7
          _ = 128 := by decide
        omega
      have hn_le : n ≤ 7921 * 127 := by rw [hAJ]; exact Nat.mul_le_mul hA7921 h2j_le
      have h221 : 2 ^ 21 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hU_exists : ∃ U : ℕ,
      (∀ k, 2 ≤ k → k ≤ s → ¬ (2 ^ k - 1).Prime → A332211 k ≤ U) ∧
      (U ^ 4 < 2 ^ (s + 1) ∨ (U ≤ 89 ∧ 20 ≤ s)) ∧ U ^ 3 < 2 ^ (s + 1) ∧ U ^ 2 < 2 ^ s := by
    by_cases hs28 : s ≤ 28
    · refine ⟨89, fun k hk2 hks hknm => (hord_le hk2 hks hknm).1 hs28, Or.inr ⟨le_rfl, hs20⟩, ?_, ?_⟩
      · have : 2 ^ 21 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
      · have : 2 ^ 20 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs20; omega
    · by_cases hs34 : s ≤ 34
      · refine ⟨113, fun k hk2 hks hknm => (hord_le hk2 hks hknm).2.1 hs34, Or.inl ?_, ?_, ?_⟩
        · have : 2 ^ 30 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
        · have : 2 ^ 30 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
        · have : 2 ^ 29 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega); omega
      · by_cases hs74 : s ≤ 74
        · refine ⟨353, fun k hk2 hks hknm => (hord_le hk2 hks hknm).2.2.1 hs74, Or.inl ?_, ?_, ?_⟩
          · have : 2 ^ 36 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
          · have : 2 ^ 36 ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
          · have : 2 ^ 35 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by omega); omega
        · have hs75 : 75 ≤ s := by omega
          have h4 := two_pow_gt_poly_75 s hs75
          refine ⟨64 * s ^ 2, fun k hk2 hks hknm => (hord_le hk2 hks hknm).2.2.2, Or.inl h4, ?_, ?_⟩
          · have hge1 : 1 ≤ 64 * s ^ 2 := by nlinarith
            have : (64 * s ^ 2) ^ 3 ≤ (64 * s ^ 2) ^ 4 := Nat.pow_le_pow_right hge1 (by decide)
            omega
          · have hge2 : 2 ≤ (64 * s ^ 2) ^ 2 := by
              have hbase : 2 ≤ 64 * s ^ 2 := by nlinarith
              nlinarith
            have hmul : 2 * (64 * s ^ 2) ^ 2 ≤ (64 * s ^ 2) ^ 4 := by
              have e4 : (64 * s ^ 2) ^ 4 = (64 * s ^ 2) ^ 2 * (64 * s ^ 2) ^ 2 := by ring
              rw [e4]
              exact Nat.mul_le_mul_right _ hge2
            have h4' : (64 * s ^ 2) ^ 4 < 2 * 2 ^ s := by
              simpa [pow_succ, mul_comm] using h4
            omega
  obtain ⟨U, hU_bound, hU4, hU3, hU2⟩ := hU_exists
  by_contra! hZlt3
  have hZcases : Z = 1 ∨ Z = 2 := by omega
  rcases hZcases with hZeq1 | hZeq2
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hZeq1
    have ha_mem : a ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i) := by rw [ha]; simp
    have ha_lt : a < Nat.log 2 n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
    have ha_bit : n.testBit a = false := by
      have := (Finset.mem_filter.mp ha_mem).2; cases h : n.testBit a <;> simp_all
    have ha_pos : 1 ≤ a := by
      rcases a with _ | a
      · rw [h0bit] at ha_bit; exact absurd ha_bit (by decide)
      · omega
    have ha_lt_log : a < Nat.log 2 n := by
      have : a ≠ Nat.log 2 n := by rintro rfl; rw [htop] at ha_bit; exact absurd ha_bit (by decide)
      omega
    have hlog_eq : Nat.log 2 n = s := by omega
    have hbit_other : ∀ i < s + 1, i ≠ a → n.testBit i = true := by
      intro i hi hne
      by_contra hf
      have hmem : i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hf⟩
      rw [ha, Finset.mem_singleton] at hmem
      exact hne hmem
    have hones_a : ((Finset.range a).filter (fun k => n.testBit k)).card = a := by
      have heq : (Finset.range a).filter (fun k => n.testBit k) = Finset.range a := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro hi; exact hbit_other i (by omega) (by omega)
      rw [heq, Finset.card_range]
    have hn_eq : n = 2 ^ (s + 1) - 1 - 2 ^ a := by
      have hsub : n + 2 ^ a = 2 ^ (s + 1) - 1 := by
        have hand : n &&& 2 ^ a = 0 := by
          apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases ht : a = t
          · subst ht; simp [ha_bit]
          · simp [ht]
        rw [add_eq_xor_of_and_zero n (2 ^ a) hand]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
        by_cases hi : i < s + 1
        · rw [decide_eq_true hi]
          by_cases hia : a = i
          · subst hia; simp [ha_bit]
          · simp [hia, hbit_other i hi (Ne.symm hia)]
        · rw [decide_eq_false hi]
          have hna : a ≠ i := by omega
          have hlti : n < 2 ^ i := lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) (by omega))
          simp [hna, Nat.testBit_lt_two_pow hlti]
      omega
    have hprod_z1 : n = A332211 s * A332211 (a + 1) := by
      rw [← hfix, hfact, ha, Finset.prod_singleton, hones_a, Nat.add_comm]
    by_cases hM : (2 ^ (a + 1) - 1).Prime
    · have hqa : A332211 (a + 1) = 2 ^ (a + 1) - 1 := by unfold A332211; rw [if_pos hM]
      rw [hqa] at hprod_z1
      have hdvd : (2 ^ (a + 1) - 1) ∣ n := ⟨A332211 s, by rw [hprod_z1, mul_comm]⟩
      rw [hn_eq] at hdvd
      exact mersenne_not_dvd_z1 ha_pos (by omega) hdvd
    · have hqs_le := hU_bound s (by omega) le_rfl hnotM
      have hqa_le := hU_bound (a + 1) (by omega) (by omega) hM
      have hn_le : n ≤ U ^ 2 := by rw [hprod_z1, sq]; exact Nat.mul_le_mul hqs_le hqa_le
      have hn_ge : 2 ^ s ≤ n := by rw [← hlog_eq]; exact h2pow
      omega
  · obtain ⟨a, b, hab_ne, hab_eq⟩ := Finset.card_eq_two.mp hZeq2
    wlog hab : a < b generalizing a b
    · exact this b a hab_ne.symm (by rw [hab_eq, Finset.pair_comm]) (by omega)
    have hlog_eq : Nat.log 2 n = s + 1 := by omega
    have hn_ge : 2 ^ (s + 1) ≤ n := by rw [← hlog_eq]; exact h2pow
    have ha_mem : a ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i) := by rw [hab_eq]; simp
    have hb_mem : b ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i) := by rw [hab_eq]; simp
    have ha_bit : n.testBit a = false := by
      have := (Finset.mem_filter.mp ha_mem).2; cases h : n.testBit a <;> simp_all
    have hb_bit : n.testBit b = false := by
      have := (Finset.mem_filter.mp hb_mem).2; cases h : n.testBit b <;> simp_all
    have ha_pos : 1 ≤ a := by
      rcases a with _ | a
      · rw [h0bit] at ha_bit; exact absurd ha_bit (by decide)
      · omega
    have hb_lt_log : b < s + 1 := by
      have hb_le : b < Nat.log 2 n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1
      have : b ≠ Nat.log 2 n := by rintro rfl; rw [htop] at hb_bit; exact absurd hb_bit (by decide)
      omega
    have hbit_other : ∀ i < s + 2, i ≠ a → i ≠ b → n.testBit i = true := by
      intro i hi hna hnb
      by_contra hf
      have hmem : i ∈ (Finset.range (Nat.log 2 n + 1)).filter (fun i => ¬ n.testBit i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hf⟩
      rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> contradiction
    have hones_a : ((Finset.range a).filter (fun k => n.testBit k)).card = a := by
      have heq : (Finset.range a).filter (fun k => n.testBit k) = Finset.range a := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
        intro hi; exact hbit_other i (by omega) (by omega) (by omega)
      rw [heq, Finset.card_range]
    have hones_b : ((Finset.range b).filter (fun k => n.testBit k)).card = b - 1 := by
      have heq : (Finset.range b).filter (fun k => n.testBit k) = (Finset.range b).erase a := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
        constructor
        · rintro ⟨hi, hb'⟩
          refine ⟨?_, hi⟩
          rintro rfl; rw [ha_bit] at hb'; exact absurd hb' (by decide)
        · rintro ⟨hne, hi⟩
          exact ⟨hi, hbit_other i (by omega) hne (by omega)⟩
      rw [heq, Finset.card_erase_of_mem (Finset.mem_range.mpr hab), Finset.card_range]
    have hprod_z2 : n = A332211 s * (A332211 (a + 1) * A332211 b) := by
      rw [← hfix, hfact, hab_eq, Finset.prod_pair hab_ne, hones_a, hones_b]
      have e1 : 1 + a = a + 1 := by omega
      have e2 : 1 + (b - 1) = b := by omega
      rw [e1, e2]
    have hn_eq : n = 2 ^ (s + 2) - 1 - 2 ^ a - 2 ^ b := by
      have hsub : n + 2 ^ a + 2 ^ b = 2 ^ (s + 2) - 1 := by
        have hand1 : n &&& 2 ^ a = 0 := by
          apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases ht : a = t
          · subst ht; simp [ha_bit]
          · simp [ht]
        have hxor1 := add_eq_xor_of_and_zero n (2 ^ a) hand1
        have hand2 : (n ^^^ 2 ^ a) &&& 2 ^ b = 0 := by
          apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases ht : b = t
          · subst ht
            have hne : a ≠ b := hab_ne
            simp [hb_bit, hne]
          · simp [ht]
        have hxor2 := add_eq_xor_of_and_zero (n ^^^ 2 ^ a) (2 ^ b) hand2
        rw [hxor1, hxor2]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
        by_cases hi : i < s + 2
        · rw [decide_eq_true hi]
          by_cases hia : a = i
          · subst hia
            have hne : b ≠ a := hab_ne.symm
            simp [ha_bit, hne]
          · by_cases hib : b = i
            · subst hib; simp [hb_bit, hia]
            · simp [hia, hib, hbit_other i hi (Ne.symm hia) (Ne.symm hib)]
        · rw [decide_eq_false hi]
          have hna : a ≠ i := by omega
          have hnb : b ≠ i := by omega
          have hlti : n < 2 ^ i := lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide) (by omega))
          simp [hna, hnb, Nat.testBit_lt_two_pow hlti]
      have h1pow : 1 ≤ 2 ^ (s + 2) := Nat.one_le_pow (s + 2) 2 (by decide)
      omega
    have hqs_le := hU_bound s (by omega) le_rfl hnotM
    by_cases hMa : (2 ^ (a + 1) - 1).Prime
    · by_cases hMb : (2 ^ b - 1).Prime
      · have hqa : A332211 (a + 1) = 2 ^ (a + 1) - 1 := by unfold A332211; rw [if_pos hMa]
        have hqb : A332211 b = 2 ^ b - 1 := by unfold A332211; rw [if_pos hMb]
        by_cases hb2 : b ≤ 2
        · have hb_eq : b = 2 := by omega
          have ha_eq : a = 1 := by omega
          rw [hb_eq] at hprod_z2
          rw [ha_eq] at hprod_z2 hqa
          rw [hqa] at hprod_z2
          have hn_le : n ≤ U * 9 := by
            rw [hprod_z2]
            exact Nat.mul_le_mul_right 9 hqs_le
          have h9 : U * 9 ≤ U ^ 3 := by
            have hU5 : 5 ≤ U := by
              have h4le : A332211 4 ≤ U := hU_bound 4 (by decide) (by omega) (by decide)
              have hq4 : A332211 4 = 5 := A332211_eq_table (by decide) (by decide)
              omega
            have h9le : 9 ≤ U * U := calc 9 ≤ 5 * 5 := by decide
              _ ≤ U * U := Nat.mul_le_mul hU5 hU5
            calc U * 9 ≤ U * (U * U) := Nat.mul_le_mul_left U h9le
              _ = U ^ 3 := by ring
          omega
        · have hne_bs : b ≠ s := by rintro rfl; exact hnotM hMb
          have hdvd_b : (2 ^ b - 1) ∣ n := ⟨A332211 s * A332211 (a + 1), by rw [hprod_z2, hqb]; ring⟩
          rw [hn_eq] at hdvd_b
          have hj1_eq := mersenne_dvd_z2_forces_j1_eq_2 (s := s) (j1 := a + 1) (j2 := b)
            (by omega) (by omega) (by omega) (by omega) (by simpa [Nat.add_sub_cancel] using hdvd_b)
          have ha1 : a = 1 := by omega
          rw [ha1] at hqa hprod_z2
          rw [hqa, hqb] at hprod_z2
          have hA_le : A332211 s * 3 ≤ U ^ 2 := by
            have h3 : 3 ≤ U := by
              have h4le : A332211 4 ≤ U := hU_bound 4 (by decide) (by omega) (by decide)
              have hq4 : A332211 4 = 5 := A332211_eq_table (by decide) (by decide)
              omega
            calc A332211 s * 3 ≤ U * U := Nat.mul_le_mul hqs_le h3
              _ = U ^ 2 := (sq U).symm
          exact hkill_A U hU4 hn_ge (A332211 s * 3) b (by rw [hprod_z2]; ring) hMb hA_le
      · have hqa : A332211 (a + 1) = 2 ^ (a + 1) - 1 := by unfold A332211; rw [if_pos hMa]
        have hqb_le := hU_bound b (by omega) (by omega) hMb
        have hA_le : A332211 s * A332211 b ≤ U ^ 2 := by rw [sq]; exact Nat.mul_le_mul hqs_le hqb_le
        exact hkill_A U hU4 hn_ge (A332211 s * A332211 b) (a + 1)
          (by rw [hprod_z2, hqa]; ring) hMa hA_le
    · by_cases hMb : (2 ^ b - 1).Prime
      · have hqb : A332211 b = 2 ^ b - 1 := by unfold A332211; rw [if_pos hMb]
        have hqa_le := hU_bound (a + 1) (by omega) (by omega) hMa
        have hA_le : A332211 s * A332211 (a + 1) ≤ U ^ 2 := by rw [sq]; exact Nat.mul_le_mul hqs_le hqa_le
        exact hkill_A U hU4 hn_ge (A332211 s * A332211 (a + 1)) b
          (by rw [hprod_z2, hqb]; ring) hMb hA_le
      · have hqa_le := hU_bound (a + 1) (by omega) (by omega) hMa
        have hqb_le := hU_bound b (by omega) (by omega) hMb
        have hn_le : n ≤ U ^ 3 := by
          rw [hprod_z2, show U ^ 3 = U * (U * U) by ring]
          exact Nat.mul_le_mul hqs_le (Nat.mul_le_mul hqa_le hqb_le)
        omega

private theorem onesBelow_le_popcount {n i : ℕ} (hpos : 0 < n) (hi : i < Nat.log 2 n + 1)
    (hzero : ¬ n.testBit i) :
    1 + ((Finset.range i).filter (fun k => n.testBit k)).card ≤
      ((Finset.range (Nat.log 2 n + 1)).filter (fun k => n.testBit k)).card := by
  have htop : n.testBit (Nat.log 2 n) = true := testBit_log2 hpos
  have hne_top : i ≠ Nat.log 2 n := by
    rintro rfl; exact hzero htop
  have hi_lt : i < Nat.log 2 n := by omega
  have hsub : insert (Nat.log 2 n) ((Finset.range i).filter (fun k => n.testBit k)) ⊆
      (Finset.range (Nat.log 2 n + 1)).filter (fun k => n.testBit k) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htop⟩
    · rcases Finset.mem_filter.mp hk' with ⟨hki, hkb⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hki; omega), hkb⟩
  have hnotmem : Nat.log 2 n ∉ (Finset.range i).filter (fun k => n.testBit k) := by
    simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem] at hcard
  omega

/-- Branch 1 (all-ordinary smooth fixed points): no odd composite non-repunit fixed point `n`
has every zero-bit rank non-Mersenne, forcing `20 <= s`, `3 <= Z < 2 * s`, `5 * 3^Z <= n < 2^(s + Z)`,
`64 * s^2`-smoothness of all prime factors, and `2^(s + Z - 1) <= (64 * s^2)^(Z + 1)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime → (∀ e : ℕ, n ≠ 2 ^ e - 1) →
    let L := Nat.log 2 n + 1
    let s := ((Finset.range L).filter (fun i => n.testBit i)).card
    let Z := ((Finset.range L).filter (fun i => ¬ n.testBit i)).card
    ¬ (2 ^ s - 1).Prime → 20 ≤ s → 3 ≤ Z → Z < 2 * s → s + Z = L →
    5 * 3 ^ Z ≤ n → n < 2 ^ (s + Z) →
    (∀ i ∈ (Finset.range L).filter (fun i => ¬ n.testBit i),
      ¬ (2 ^ (1 + ((Finset.range i).filter (fun k => n.testBit k)).card) - 1).Prime) →
    2 ^ (s + Z - 1) ≤ (64 * s ^ 2) ^ (Z + 1) →
    (∀ p ∈ n.primeFactors, p ≤ 64 * s ^ 2) →
    A332214 n ≠ n

/-- Branch 2 (small-Mersenne-only fixed points): no odd composite non-repunit fixed point `n`
has at least one Mersenne zero-bit rank while every Mersenne zero-bit rank satisfies
`j <= 8 * (2 * r + 2)^2 * (Nat.log 2 (8 * s) + 1)`, `2 * j < L`, and `2^j + 1 <= n / (2^j - 1)`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime → (∀ e : ℕ, n ≠ 2 ^ e - 1) →
    let L := Nat.log 2 n + 1
    let s := ((Finset.range L).filter (fun i => n.testBit i)).card
    let Z := ((Finset.range L).filter (fun i => ¬ n.testBit i)).card
    let r := ((Finset.range (Nat.log 2 n)).filter
      (fun i => n.testBit i = true ∧ n.testBit (i + 1) = false)).card
    let J0 := 8 * (2 * r + 2) ^ 2 * (Nat.log 2 (8 * s) + 1)
    ¬ (2 ^ s - 1).Prime → 20 ≤ s → 3 ≤ Z → Z < 2 * s → s + Z = L →
    5 * 3 ^ Z ≤ n → n < 2 ^ (s + Z) →
    (∃ i ∈ (Finset.range L).filter (fun i => ¬ n.testBit i),
      (2 ^ (1 + ((Finset.range i).filter (fun k => n.testBit k)).card) - 1).Prime) →
    (∀ i ∈ (Finset.range L).filter (fun i => ¬ n.testBit i),
      let j := 1 + ((Finset.range i).filter (fun k => n.testBit k)).card
      (2 ^ j - 1).Prime → j ≤ J0 ∧ 2 * j < L ∧ 2 ^ j + 1 ≤ n / (2 ^ j - 1)) →
    A332214 n ≠ n

/-- Branch 3 (large-Mersenne fixed points): no odd composite non-repunit fixed point `n`
has a Mersenne zero-bit rank `j > 8 * (2 * r + 2)^2 * (Nat.log 2 (8 * s) + 1)`, where every
large Mersenne divisor obeys sparse non-divisibility `not (2^j - 1)^(2 * r + 2) | n`,
cofactor lower bound `2^j + 1 <= n / (2^j - 1)`, and `2 * j < L`. -/
def H3 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime → (∀ e : ℕ, n ≠ 2 ^ e - 1) →
    let L := Nat.log 2 n + 1
    let s := ((Finset.range L).filter (fun i => n.testBit i)).card
    let Z := ((Finset.range L).filter (fun i => ¬ n.testBit i)).card
    let r := ((Finset.range (Nat.log 2 n)).filter
      (fun i => n.testBit i = true ∧ n.testBit (i + 1) = false)).card
    let J0 := 8 * (2 * r + 2) ^ 2 * (Nat.log 2 (8 * s) + 1)
    ¬ (2 ^ s - 1).Prime → 20 ≤ s → 3 ≤ Z → Z < 2 * s → s + Z = L →
    5 * 3 ^ Z ≤ n → n < 2 ^ (s + Z) →
    (∃ i ∈ (Finset.range L).filter (fun i => ¬ n.testBit i),
      let j := 1 + ((Finset.range i).filter (fun k => n.testBit k)).card
      (2 ^ j - 1).Prime ∧ J0 < j ∧ 2 * j < L ∧ 2 ^ j + 1 ≤ n / (2 ^ j - 1) ∧
      ¬ (2 ^ j - 1) ^ (2 * r + 2) ∣ n) →
    (∀ j : ℕ, (2 ^ j - 1).Prime → 2 ^ j - 1 ∣ n →
      2 * j < L ∧ 2 ^ j + 1 ≤ n / (2 ^ j - 1) ∧
      (j ≤ s → J0 < j → ¬ (2 ^ j - 1) ^ (2 * r + 2) ∣ n)) →
    A332214 n ≠ n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a335431_R1.H2 := by
  intro h1 h2 h3 n hodd hn hnp hnm hfix
  set L := Nat.log 2 n + 1
  set s := ((Finset.range L).filter (fun i => n.testBit i)).card
  set Z := ((Finset.range L).filter (fun i => ¬ n.testBit i)).card
  set r := ((Finset.range (Nat.log 2 n)).filter
    (fun i => n.testBit i = true ∧ n.testBit (i + 1) = false)).card
  set J0 := 8 * (2 * r + 2) ^ 2 * (Nat.log 2 (8 * s) + 1)
  have hpos : 0 < n := by omega
  have hfact := A332214_eq_prod n hpos
  obtain ⟨hnotM, hs4, hZ1, hsum, h5, hlt, hZ2s, hL3⟩ :=
    fixed_not_mersenne_and_size hodd hn hnm hfix
  have hs20 : 20 ≤ s :=
    fixed_popcount_ge_20 hodd hn hfix hfact hnotM hs4
      (fun k hk => A332211_ge_three hk)
      (fun i hi => onesBelow_pos_of_odd hodd hi)
  have hZ3 : 3 ≤ Z :=
    fixed_zeros_ge_3 hodd hn hfix nonMersenne_infinite hfact hnotM hs20 hZ1 hsum
      (fun k hk hknm => A332211_le_sq hk hknm)
      (fun j hjP hdvd => (fixed_mersenne_dvd_bound hodd hn hnm hfix hjP hdvd).1)
  have hmdvd_all : ∀ j : ℕ, (2 ^ j - 1).Prime → 2 ^ j - 1 ∣ n →
      2 * j < L ∧ 2 ^ j + 1 ≤ n / (2 ^ j - 1) ∧
      (j ≤ s → J0 < j → ¬ (2 ^ j - 1) ^ (2 * r + 2) ∣ n) := by
    intro j hjP hdvd
    obtain ⟨hcof, h2j⟩ := fixed_mersenne_dvd_bound hodd hn hnm hfix hjP hdvd
    refine ⟨h2j, hcof, fun hjs hj0 => ?_⟩
    have hj1 : 1 ≤ j := by
      rcases j with _ | j
      · norm_num at hjP
      · omega
    exact SparseRuns.theory_sparse_mersenne_not_dvd n s L r j hodd rfl hL3 (by omega) rfl hj1 hjs hj0
  have hzero_dvd : ∀ i ∈ (Finset.range L).filter (fun i => ¬ n.testBit i),
      let j := 1 + ((Finset.range i).filter (fun k => n.testBit k)).card
      (2 ^ j - 1).Prime → 2 ^ j - 1 ∣ n := by
    intro i hi j hjP
    have hqj : A332211 j = 2 ^ j - 1 := by unfold A332211; rw [if_pos hjP]
    have hd1 : A332211 j ∣ ∏ t ∈ (Finset.range L).filter (fun t => ¬ n.testBit t),
        A332211 (1 + ((Finset.range t).filter (fun k => n.testBit k)).card) :=
      Finset.dvd_prod_of_mem _ hi
    rw [hqj] at hd1
    have hfn : n = A332211 s * ∏ t ∈ (Finset.range L).filter (fun t => ¬ n.testBit t),
        A332211 (1 + ((Finset.range t).filter (fun k => n.testBit k)).card) := hfix.symm.trans hfact
    rw [hfn]
    exact dvd_mul_of_dvd_right hd1 _
  by_cases hhasM : ∃ i ∈ (Finset.range L).filter (fun i => ¬ n.testBit i),
      (2 ^ (1 + ((Finset.range i).filter (fun k => n.testBit k)).card) - 1).Prime
  · by_cases hhasLarge : ∃ i ∈ (Finset.range L).filter (fun i => ¬ n.testBit i),
        let j := 1 + ((Finset.range i).filter (fun k => n.testBit k)).card
        (2 ^ j - 1).Prime ∧ J0 < j
    · obtain ⟨i, hi, hjP, hj0⟩ := hhasLarge
      set j := 1 + ((Finset.range i).filter (fun k => n.testBit k)).card
      have hdvd := hzero_dvd i hi hjP
      have hjs : j ≤ s := onesBelow_le_popcount hpos (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_filter.mp hi).2
      obtain ⟨h2j, hcof, hsparse⟩ := hmdvd_all j hjP hdvd
      exact h3 n hodd hn hnp hnm hnotM hs20 hZ3 hZ2s hsum h5 hlt
        ⟨i, hi, hjP, hj0, h2j, hcof, hsparse hjs hj0⟩ hmdvd_all hfix
    · refine h2 n hodd hn hnp hnm hnotM hs20 hZ3 hZ2s hsum h5 hlt hhasM (fun i hi hjP => ?_) hfix
      have hdvd := hzero_dvd i hi hjP
      obtain ⟨h2j, hcof, _⟩ := hmdvd_all _ hjP hdvd
      have hleJ0 : 1 + ((Finset.range i).filter (fun k => n.testBit k)).card ≤ J0 := by
        by_contra! hgt
        exact hhasLarge ⟨i, hi, hjP, hgt⟩
      exact ⟨hleJ0, h2j, hcof⟩
  · push Not at hhasM
    have hqs_le : A332211 s ≤ 64 * s ^ 2 := A332211_le_sq (by omega) hnotM
    have hq_zero_le : ∀ i ∈ (Finset.range L).filter (fun i => ¬ n.testBit i),
        A332211 (1 + ((Finset.range i).filter (fun k => n.testBit k)).card) ≤ 64 * s ^ 2 := by
      intro i hi
      have h1 := onesBelow_pos_of_odd hodd (Finset.mem_filter.mp hi).2
      have hle_s := onesBelow_le_popcount hpos (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_filter.mp hi).2
      exact le_trans (A332211_le_sq (by omega) (hhasM i hi))
        (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hle_s 2))
    have hfn : n = A332211 s * ∏ i ∈ (Finset.range L).filter (fun i => ¬ n.testBit i),
        A332211 (1 + ((Finset.range i).filter (fun k => n.testBit k)).card) := hfix.symm.trans hfact
    have hsmooth_pow : 2 ^ (s + Z - 1) ≤ (64 * s ^ 2) ^ (Z + 1) := by
      have hsum' : s + Z = Nat.log 2 n + 1 := hsum
      have h2pow : 2 ^ (s + Z - 1) ≤ n := by
        have : s + Z - 1 = Nat.log 2 n := by omega
        rw [this]; exact Nat.pow_log_le_self 2 hpos.ne'
      have hprod_le : n ≤ (64 * s ^ 2) ^ (Z + 1) := by
        calc n = A332211 s * ∏ i ∈ (Finset.range L).filter (fun i => ¬ n.testBit i),
              A332211 (1 + ((Finset.range i).filter (fun k => n.testBit k)).card) := hfn
          _ ≤ (64 * s ^ 2) * ∏ _i ∈ (Finset.range L).filter (fun i => ¬ n.testBit i), (64 * s ^ 2) :=
              Nat.mul_le_mul hqs_le (Finset.prod_le_prod' hq_zero_le)
          _ = (64 * s ^ 2) * (64 * s ^ 2) ^ Z := by rw [Finset.prod_const]
          _ = (64 * s ^ 2) ^ (Z + 1) := (pow_succ' (64 * s ^ 2) Z).symm
      exact le_trans h2pow hprod_le
    have hsmooth_p : ∀ p ∈ n.primeFactors, p ≤ 64 * s ^ 2 := by
      intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hpP, hpdvd, _⟩
      rw [hfn] at hpdvd
      rcases hpP.dvd_mul.mp hpdvd with hd1 | hd2
      · have hqP := A332211_prime (by omega : 1 ≤ s)
        have heq := (Nat.prime_dvd_prime_iff_eq hpP hqP).mp hd1
        omega
      · obtain ⟨i, hi, hdi⟩ := (Prime.dvd_finsetProd_iff hpP.prime _).mp hd2
        have hqP := A332211_prime (by omega : 1 ≤ 1 + ((Finset.range i).filter (fun k => n.testBit k)).card)
        have heq := (Nat.prime_dvd_prime_iff_eq hpP hqP).mp hdi
        have hle := hq_zero_le i hi
        omega
    exact h1 n hodd hn hnp hnm hnotM hs20 hZ3 hZ2s hsum h5 hlt hhasM hsmooth_pow hsmooth_p hfix

theorem exact_equivalence : (H1 ∧ H2 ∧ H3) ↔ OMA.R_oeis_a335431_R1.H2 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact main h1 h2 h3
  · intro hR
    refine ⟨?_, ?_, ?_⟩
    · intro n hodd hn hnp hnm; intros; exact hR n hodd hn hnp hnm
    · intro n hodd hn hnp hnm; intros; exact hR n hodd hn hnp hnm
    · intro n hodd hn hnp hnm; intros; exact hR n hodd hn hnp hnm

end OMA.R_oeis_a335431_R1_H2_R1
