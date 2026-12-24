import FormalConjectures.Arxiv.«1207.5099».SubprimeFibonacci

-- Reduction Arxiv.1207.5099.conjecture.R2
-- Credit: @qtyan0721

/-
A single finite sum test at large prime starts.

The first reduction (PR 130301) counts prime and odd composite sums. The
divisor refinement in issue comment 7625192051 and the parity potential
in desk note 2465869 motivate the following integer score. Each prime costs
9. An odd composite returns 4, 6, 7, 8 or 9 according to its least divisor.
Even composites contribute zero.

An injective orbit eventually leaves every finite box. Take the LAST
minimum of the potential on a sufficiently late tail. From that state
every nonempty prefix must have strictly positive score. In particular
the first sum p is prime. The next sum q either is composite with least
divisor below 23, or is another prime with a mod-3 restriction on the seed.

Each open hypothesis asks for just ONE nonpositive prefix, on its own
class of sufficiently large prime starts. The thresholds may differ.
No assertion that either arithmetic hypothesis holds is made here.
-/

namespace OMA.R_Arxiv_1207_5099_conjecture_R2

open Arxiv.«1207.5099»

/-- A prime followed by a composite with small least divisor. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → M < a+b → 3 < a+b → (a+b).Prime →
    ¬ (a+2*b).Prime → (a+2*b).minFac < 23 →
    let u := fun i : ℕ => (step^[i]) (a,b)
    let score := fun m : ℕ =>
      if m.Prime then (9 : ℤ) else if m % 2 = 0 then 0 else
      if m.minFac ≥ 23 then -9 else if m.minFac ≥ 11 then -8 else
      if m.minFac ≥ 7 then -7 else if m.minFac ≥ 5 then -6 else -4
    Function.Injective u → ∃ n : ℕ, 0 < n ∧
      (∑ i ∈ Finset.range n, score ((u i).1 + (u i).2)) ≤ 0

/-- Two successive primes, both larger than three. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ a b : ℕ, 0 < a → 0 < b → M < a+b → 3 < a+b → (a+b).Prime →
    (a+2*b).Prime → 2 ∣ b → (3 ∣ a ∨ 3 ∣ b) →
    let u := fun i : ℕ => (step^[i]) (a,b)
    let score := fun m : ℕ =>
      if m.Prime then (9 : ℤ) else if m % 2 = 0 then 0 else
      if m.minFac ≥ 23 then -9 else if m.minFac ≥ 11 then -8 else
      if m.minFac ≥ 7 then -7 else if m.minFac ≥ 5 then -6 else -4
    Function.Injective u → ∃ n : ℕ, 0 < n ∧
      (∑ i ∈ Finset.range n, score ((u i).1 + (u i).2)) ≤ 0


/-- Convert any of the rational one-step bounds to a common base. -/
theorem fourth_power {v w a b : ℕ} {e : ℤ}
    (hb : 0 < b) (h : b * v ≤ a * w)
    (hc : ((a : ℚ) / b)^4 ≤ (250/193 : ℚ)^e) :
    (v : ℚ)^4 ≤ (250/193 : ℚ)^e * (w : ℚ)^4 := by
  have hq : (b : ℚ) * v ≤ (a : ℚ) * w := by exact_mod_cast h
  have hv : (v : ℚ) ≤ (a : ℚ) / b * w := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).mpr
    rwa [mul_comm]
  calc
    _ ≤ ((a : ℚ) / b * w)^4 := pow_le_pow_left₀ (by positivity) hv 4
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hc (by positivity)

/- An integer potential, with one maximum of linear forms per parity class.
For odd composite sums only the lower bound on the divisor is used. -/
set_option maxHeartbeats 4000000 in
theorem potential :
    ∃ W : ℕ → ℕ → ℕ,
      (∀ x y, x + y ≤ W x y) ∧
      (∀ x y z, 2*z = x+y → W y z ≤ W x y) ∧
      (∀ x y, 0 < x → 0 < y → (x+y).Prime → 100 * W y (x+y) ≤ 179 * W x y) ∧
      (∀ x y z, (x+y) % 2 = 1 → z % 2 = 1 → 3*z ≤ x+y →
        250 * W y z ≤ 193 * W x y) ∧
      (∀ x y z, (x+y) % 2 = 1 → z % 2 = 1 → 5*z ≤ x+y →
        40 * W y z ≤ 27 * W x y) ∧
      (∀ x y z, (x+y) % 2 = 1 → z % 2 = 1 → 7*z ≤ x+y →
        30 * W y z ≤ 19 * W x y) ∧
      (∀ x y z, (x+y) % 2 = 1 → z % 2 = 1 → 11*z ≤ x+y →
        32 * W y z ≤ 19 * W x y) ∧
      (∀ x y z, (x+y) % 2 = 1 → z % 2 = 1 → 23*z ≤ x+y →
        120 * W y z ≤ 67 * W x y) := by
  let W := fun x y : ℕ =>
    if x % 2 = 0 then
      if y % 2 = 0 then 540 * (x + 2*y)
      else max (191*x + 539*y) (283*x + 397*y)
    else if y % 2 = 0 then
      max (172*x + 538*y) (max (233*x + 481*y) (302*x + 408*y))
    else max (max (204*x + 506*y) (237*x + 478*y))
             (max (241*x + 474*y) (269*x + 441*y))
  refine ⟨W, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold W
    split_ifs <;> omega
  · intro x y z h
    unfold W
    split_ifs <;> omega
  · intro x y hx hy hp
    rcases hp.eq_two_or_odd with h | h
    · obtain rfl : x = 1 := by omega
      obtain rfl : y = 1 := by omega
      norm_num [W]
    · unfold W
      split_ifs <;> omega
  all_goals
    intro x y z hs ho hz
    unfold W
    split_ifs <;> omega

/- One-step estimate for the actual subprime rule. -/
set_option maxHeartbeats 2000000 in
theorem score_bound :
    let score := fun m : ℕ =>
      if m.Prime then (9 : ℤ) else if m % 2 = 0 then 0 else
      if m.minFac ≥ 23 then -9 else if m.minFac ≥ 11 then -8 else
      if m.minFac ≥ 7 then -7 else if m.minFac ≥ 5 then -6 else -4
    ∃ W : ℕ → ℕ → ℕ, (∀ x y, x+y ≤ W x y) ∧
      ∀ x y, 0 < x → 0 < y →
        (W y (subprimePart (x+y)) : ℚ)^4 ≤
          (250/193 : ℚ)^(score (x+y)) * (W x y : ℚ)^4 := by
  intro score
  obtain ⟨W, hW, he, hp, h3, h5, h7, h11, h23⟩ := potential
  refine ⟨W, hW, ?_⟩
  intro x y hx hy
  have ht : 2 ≤ x+y := by omega
  by_cases pr : (x+y).Prime
  · rw [subprime_part_of_prime pr]
    simp only [score, pr, if_true]
    exact fourth_power (by decide) (hp x y hx hy pr) (by norm_num)
  rw [subprimePart, if_neg (by omega), if_neg pr]
  simp only [score, pr, if_false]
  by_cases ev : (x+y) % 2 = 0
  · have hd : 2 ∣ x+y := by omega
    simp only [ev, if_true, (Nat.minFac_eq_two_iff _).mpr hd, zpow_zero, one_mul]
    have hl := he x y _ (Nat.mul_div_cancel' hd)
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl) 4
  rw [if_neg ev]
  let d := (x+y).minFac
  let z := (x+y) / d
  have hs : (x+y) % 2 = 1 := by omega
  have hm : z*d = x+y := Nat.div_mul_cancel (Nat.minFac_dvd _)
  have ho : z % 2 = 1 := by
    by_contra! heven
    have h2 : 2 ∣ z := by omega
    have hmul := dvd_mul_of_dvd_left h2 d
    rw [hm] at hmul
    omega
  have hz (k : ℕ) (hk : k ≤ d) : k*z ≤ x+y :=
    (Nat.mul_le_mul_right z hk).trans (by rw [mul_comm, hm])
  have hd3 : 3 ≤ d := by
    have ne : d ≠ 2 := mt (Nat.minFac_eq_two_iff _).mp (by omega)
    have htwo : 2 ≤ d := (Nat.minFac_prime (by omega)).two_le
    omega
  by_cases hd23 : (x+y).minFac ≥ 23
  · rw [if_pos hd23]
    exact fourth_power (by decide) (h23 x y z hs ho (hz 23 hd23)) (by norm_num)
  rw [if_neg hd23]
  by_cases hd11 : (x+y).minFac ≥ 11
  · rw [if_pos hd11]
    exact fourth_power (by decide) (h11 x y z hs ho (hz 11 hd11)) (by norm_num)
  rw [if_neg hd11]
  by_cases hd7 : (x+y).minFac ≥ 7
  · rw [if_pos hd7]
    exact fourth_power (by decide) (h7 x y z hs ho (hz 7 hd7)) (by norm_num)
  rw [if_neg hd7]
  by_cases hd5 : (x+y).minFac ≥ 5
  · rw [if_pos hd5]
    exact fourth_power (by decide) (h5 x y z hs ho (hz 5 hd5)) (by norm_num)
  rw [if_neg hd5]
  exact fourth_power (by decide) (h3 x y z hs ho (hz 3 hd3)) (by norm_num)

/-- Iterate the estimate without any assumption about relative frequencies. -/
theorem ledger (W : ℕ → ℕ → ℕ) (score : ℕ → ℤ)
    (bound : ∀ x y, 0 < x → 0 < y →
      (W y (subprimePart (x+y)) : ℚ)^4 ≤
        (250/193 : ℚ)^(score (x+y)) * (W x y : ℚ)^4)
    (s : ℕ × ℕ) (h : 0 < s.1 ∧ 0 < s.2) (n : ℕ) :
    let u := fun i : ℕ => (step^[i]) s
    0 < (u n).1 ∧ 0 < (u n).2 ∧
      (W (u n).1 (u n).2 : ℚ)^4 ≤
        (250/193 : ℚ)^(∑ i ∈ Finset.range n, score ((u i).1 + (u i).2)) *
          (W s.1 s.2 : ℚ)^4 := by
  intro u
  induction n with
  | zero => simpa [u] using h
  | succ n ih =>
    obtain ⟨hx, hy, hv⟩ := ih
    have ht : 2 ≤ (u n).1 + (u n).2 := by omega
    have hn : u (n+1) = ((u n).2, subprimePart ((u n).1 + (u n).2)) := by
      unfold u
      rw [Function.iterate_succ_apply']
      rfl
    rw [hn]
    refine ⟨hy, ?_, ?_⟩
    · change 0 < subprimePart ((u n).1 + (u n).2)
      rw [subprimePart, if_neg (by omega)]
      split
      · omega
      · exact Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_prime (by omega)).pos
    · rw [Finset.sum_range_succ, zpow_add₀ (by norm_num : (250/193 : ℚ) ≠ 0),
        mul_comm (_ ^ (∑ i ∈ Finset.range n, score ((u i).1 + (u i).2))), mul_assoc]
      exact (bound _ _ hx hy).trans (mul_le_mul_of_nonneg_left hv (by positivity))

/-- A nonpositive total suffices for a return to the initial sublevel set. -/
theorem return_bound (a b : ℕ) (e : ℤ)
    (h : (a : ℚ)^4 ≤ (250/193 : ℚ)^e * (b : ℚ)^4) (he : e ≤ 0) : a ≤ b := by
  have hq : (a : ℚ)^4 ≤ (b : ℚ)^4 :=
    h.trans (mul_le_of_le_one_left (by positivity)
      (zpow_le_one_of_nonpos₀ (by norm_num) he))
  have hr := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (show (4:ℕ) ≠ 0 by decide)).mp hq
  exact_mod_cast hr

/-- The times spent in any fixed box are bounded on an injective orbit. -/
lemma box_times (u : ℕ → ℕ × ℕ) (hi : Function.Injective u) (B : ℕ) :
    ∃ L : ℕ, ∀ i, (u i).1 ≤ B → (u i).2 ≤ B → i ≤ L := by
  have hf := ((Set.finite_Iic B).prod (Set.finite_Iic B)).preimage hi.injOn
  obtain ⟨L, hL⟩ := hf.bddAbove
  exact ⟨L, fun i hx hy => hL (show i ∈ u ⁻¹' (Set.Iic B ×ˢ Set.Iic B) from ⟨hx,hy⟩)⟩

/-- Select the last minimum on a tail beyond a prescribed box. -/
lemma last_minimum (u : ℕ → ℕ × ℕ) (hi : Function.Injective u)
    (W : ℕ → ℕ → ℕ) (hw : ∀ x y, x+y ≤ W x y) (M : ℕ) :
    ∃ j : ℕ, M < (u j).1 + (u j).2 ∧
      ∀ i > j, W (u j).1 (u j).2 < W (u i).1 (u i).2 := by
  classical
  obtain ⟨L,hL⟩ := box_times u hi M
  let V := fun i => W (u i).1 (u i).2
  let P := fun m : ℕ => ∃ i > L, V i = m
  have hex : ∃ m, P m := ⟨V (L+1), L+1, by omega, rfl⟩
  let m := Nat.find hex
  let I := {i : ℕ | L < i ∧ V i = m}
  have hn : I.Nonempty := Nat.find_spec hex
  obtain ⟨K, hK⟩ := box_times u hi m
  have hb : BddAbove I := by
    refine ⟨K, fun i h => ?_⟩
    have hh := (hw (u i).1 (u i).2).trans (le_of_eq (show V i = m from h.2))
    exact hK i (by omega) (by omega)
  let j := sSup I
  have hj : L < j ∧ V j = m := Nat.sSup_mem hn hb
  refine ⟨j, ?_, ?_⟩
  · by_contra! small
    exact (not_le.mpr hj.1) (hL j (by omega) (by omega))
  · intro i hi'
    change V j < V i
    have hl : L < i := lt_trans hj.1 hi'
    have hm : m ≤ V i := Nat.find_min' hex (show P (V i) from ⟨i, hl, rfl⟩)
    have hn' : V i ≠ m := fun eq => (not_le.mpr hi') (le_csSup hb
      (show i ∈ I from ⟨hl, eq⟩))
    omega

-- The iterate identity used in R1, also in my previous note 2465869.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.1207.5099.conjecture.R1.lean
lemma injective_of_nonperiodic (s : ℕ × ℕ) (h : ¬ EventuallyPeriodic s) :
    Function.Injective (fun i : ℕ => (step^[i]) s) := by
  have ne : ∀ i j : ℕ, i < j → (step^[i]) s ≠ (step^[j]) s := by
    intro i j lt eq
    apply h
    refine ⟨i, j-i, by omega, ?_⟩
    change (step^[j-i]) ((step^[i]) s) = (step^[i]) s
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le]
    exact eq.symm
  intro i j eq
  by_contra! hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ne i j hij eq
  · exact ne j i hji eq.symm

/-- The weighted analogue of the frequency criterion. Any fixed upper
bound on a subsequence of scores suffices, even a positive one. -/
theorem periodic_of_bounded_scores (s : ℕ × ℕ) (h : 0 < s.1 ∧ 0 < s.2) :
    let score := fun m : ℕ =>
      if m.Prime then (9 : ℤ) else if m % 2 = 0 then 0 else
      if m.minFac ≥ 23 then -9 else if m.minFac ≥ 11 then -8 else
      if m.minFac ≥ 7 then -7 else if m.minFac ≥ 5 then -6 else -4
    let u := fun i : ℕ => (step^[i]) s
    ∀ B : ℤ, (∀ N : ℕ, ∃ n ≥ N,
      (∑ i ∈ Finset.range n, score ((u i).1 + (u i).2)) ≤ B) →
    EventuallyPeriodic s := by
  intro score u B often
  by_contra bad
  obtain ⟨W,hw,hstep⟩ := score_bound
  obtain ⟨K,hK⟩ := exists_nat_gt ((250/193 : ℚ)^B * (W s.1 s.2 : ℚ)^4)
  obtain ⟨L,hL⟩ := box_times u (injective_of_nonperiodic s bad) K
  obtain ⟨n,hn,hs⟩ := often (L+1)
  have he : (W (u n).1 (u n).2 : ℚ)^4 < K :=
    lt_of_le_of_lt ((ledger W score hstep s h n).2.2.trans
      (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hs) (by positivity))) hK
  have hn' : W (u n).1 (u n).2 ^ 4 < K := by exact_mod_cast he
  have hlow : W (u n).1 (u n).2 ≤ W (u n).1 (u n).2 ^ 4 :=
    Nat.le_self_pow (by decide) _
  have hh := hw (u n).1 (u n).2
  have := hL n (by omega) (by omega)
  omega

/-- Every counterexample has arbitrarily large tail starts for which
every nonempty prefix has strictly positive score. -/
theorem positive_tail (s : ℕ × ℕ) (h : 0 < s.1 ∧ 0 < s.2)
    (bad : ¬ EventuallyPeriodic s) (M : ℕ) :
    let score := fun m : ℕ =>
      if m.Prime then (9 : ℤ) else if m % 2 = 0 then 0 else
      if m.minFac ≥ 23 then -9 else if m.minFac ≥ 11 then -8 else
      if m.minFac ≥ 7 then -7 else if m.minFac ≥ 5 then -6 else -4
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ M < a+b ∧
      (∃ j : ℕ, (a,b) = (step^[j]) s) ∧
      let u := fun i : ℕ => (step^[i]) (a,b)
      Function.Injective u ∧ ∀ n : ℕ, 0 < n →
        0 < ∑ i ∈ Finset.range n, score ((u i).1 + (u i).2) := by
  intro score
  let v := fun i : ℕ => (step^[i]) s
  have hi : Function.Injective v := injective_of_nonperiodic s bad
  obtain ⟨W, hw, hstep⟩ := score_bound
  obtain ⟨j, hsum, hlast⟩ := last_minimum v hi W hw M
  have hpos := ledger W score hstep s h j
  refine ⟨(v j).1, (v j).2, hpos.1, hpos.2.1, hsum, ⟨j,rfl⟩, ?_⟩
  let u := fun i : ℕ => (step^[i]) (v j)
  have shift (n : ℕ) : u n = v (n+j) := (Function.iterate_add_apply step n j s).symm
  change Function.Injective u ∧ ∀ n : ℕ, 0 < n →
    0 < ∑ i ∈ Finset.range n, score ((u i).1 + (u i).2)
  constructor
  · intro i k eq
    rw [shift i, shift k] at eq
    exact Nat.add_right_cancel (hi eq)
  · intro n hn
    by_contra! hnonpos
    have hret : W (u n).1 (u n).2 ≤ W (v j).1 (v j).2 :=
      return_bound _ _ _ (ledger W score hstep (v j) ⟨hpos.1,hpos.2.1⟩ n).2.2 hnonpos
    rw [shift n] at hret
    exact (not_le.mpr (hlast (n+j) (by omega))) hret

/-- A prime pair above three forces the indicated parity and mod-3 restriction. -/
lemma prime_pair (a b : ℕ) (h : 3 < a+b)
    (hp : (a+b).Prime) (hq : (a+2*b).Prime) :
    2 ∣ b ∧ (3 ∣ a ∨ 3 ∣ b) := by
  have h3 : ¬ 3 ∣ a+b := by rw [Nat.dvd_prime hp]; omega
  have h3' : ¬ 3 ∣ a+2*b := by rw [Nat.dvd_prime hq]; omega
  have ho := hp.eq_two_or_odd
  have ho' := hq.eq_two_or_odd
  refine ⟨by omega, ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at h3
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod] at h3'
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
  have ra : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have rb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ra with ha | ha | ha <;> rcases rb with hb | hb | hb <;>
    (revert h3 h3'; rw [ha, hb]; decide)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → type_of% @Arxiv.«1207.5099».conjecture := by
  rintro ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ x y hx hy
  by_contra bad
  let score := fun m : ℕ =>
      if m.Prime then (9 : ℤ) else if m % 2 = 0 then 0 else
      if m.minFac ≥ 23 then -9 else if m.minFac ≥ 11 then -8 else
      if m.minFac ≥ 7 then -7 else if m.minFac ≥ 5 then -6 else -4
  obtain ⟨a,b,ha,hb,hM,_,hi,hh⟩ :=
    positive_tail (x,y) ⟨hx,hy⟩ bad (max 3 (max M₁ M₂))
  let u := fun i : ℕ => (step^[i]) (a,b)
  have pos (n : ℕ) (hn : 0 < n) :
      0 < ∑ i ∈ Finset.range n, score ((u i).1 + (u i).2) := hh n hn
  have hfirst : 0 < score (a+b) := by
    simpa [u] using pos 1 (by decide)
  have hp : (a+b).Prime := by
    by_contra np
    simp only [score, np, if_false] at hfirst
    split_ifs at hfirst <;> omega
  have large : 3 < a+b := by omega
  by_cases hq : (a+2*b).Prime
  · obtain ⟨he,hd⟩ := prime_pair a b large hp hq
    obtain ⟨n,hn,hs⟩ := h₂ a b ha hb (by omega) large hp hq he hd hi
    exact (not_le.mpr (pos n hn)) hs
  · have small : (a+2*b).minFac < 23 := by
      by_contra! big
      have odd : (a+2*b) % 2 ≠ 0 := by
        intro ev
        have htwo := (Nat.minFac_eq_two_iff (a+2*b)).mpr (by omega)
        omega
      have hsum : (u 1).1 + (u 1).2 = a+2*b := by
        change b + subprimePart (a+b) = _
        rw [subprime_part_of_prime hp]
        omega
      have htwo := pos (1+1) (by decide)
      rw [Finset.sum_range_succ, hsum, Finset.sum_range_one] at htwo
      change 0 < score (a+b) + score (a+2*b) at htwo
      have ep : score (a+b) = 9 := by unfold score; rw [if_pos hp]
      have eq : score (a+2*b) = -9 := by
        unfold score
        rw [if_neg hq, if_neg odd, if_pos big]
      rw [ep, eq] at htwo
      omega
    obtain ⟨n,hn,hs⟩ := h₁ a b ha hb (by omega) large hp hq small hi
    exact (not_le.mpr (pos n hn)) hs

end OMA.R_Arxiv_1207_5099_conjecture_R2
