import OMAReductions.R_Erdos470_erdos_470_parts_ii_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.Chebyshev

/-!
# A moment criterion for prime hits to the right of dyadic squares

For each exponent, W is the increase of the Chebyshev psi function across
the exact interval in the parent, divided by the number of integers in it.
The two open inputs concern the first and second moments on exponent blocks.
Higher prime powers contribute at most (2s+15)² on a prime-free interval.
For s ≥ 8 this is at most one eighth of its length. Cauchy–Schwarz on the
prime-bearing intervals then forces a strict majority.
-/

-- Credit: @animeinc
namespace OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R1_H1_R1

open Finset ArithmeticFunction

/-- First moment lower bound on arbitrarily late blocks. -/
def H1 : Prop :=
  let W (s : ℕ) : ℝ :=
    let x := (128*2^s : ℕ)^2
    let h : ℕ := 256*2^s / 5
    (∑ n ∈ Ioc x (x+h), vonMangoldt n) / (h:ℝ)
  ∀ B : ℕ, ∃ m ≥ B, 7*(m:ℝ) < 8*∑ s ∈ Ico m (2*m), W s

/-- Eventual second moment upper bound on the same family of blocks. -/
def H2 : Prop :=
  let W (s : ℕ) : ℝ :=
    let x := (128*2^s : ℕ)^2
    let h : ℕ := 256*2^s / 5
    (∑ n ∈ Ioc x (x+h), vonMangoldt n) / (h:ℝ)
  ∃ M : ℕ, ∀ m ≥ M, 8*(∑ s ∈ Ico m (2*m), (W s)^2) ≤ 9*(m:ℝ)

-- The exponent count and its spacing lemma adapt the merged sibling reduction
-- Erdos470.erdos_470.parts.ii.R1.H2.R2 by @yiklin21.
lemma power_separation {r u e h : ℕ} (hr : 2 ≤ r) (hru : r < u)
    (he : 2 ≤ e) (hh : h * h < r ^ e) : r ^ e + h < u ^ e := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 := ⟨e - 2, by omega⟩
  have sq : r ^ (d + 2) ≤ r ^ (d + 1) * r ^ (d + 1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have step : h < r ^ (d + 1) := by
    by_contra! hn
    exact hh.not_ge (sq.trans (Nat.mul_le_mul hn hn))
  calc
    r ^ (d + 2) + h < r ^ (d + 2) + r ^ (d + 1) := by omega
    _ = r ^ (d + 1) * (r + 1) := by rw [pow_succ r (d + 1)]; ring
    _ ≤ u ^ (d + 1) * u := Nat.mul_le_mul (Nat.pow_le_pow_left hru.le _) hru
    _ = u ^ (d + 2) := (pow_succ u (d + 1)).symm

/-- In an interval shorter than the square root of its left endpoint, each
exponent at least two can account for at most one nonprime prime power. -/
lemma higherPowerBound (x h E : ℕ) (small : h*h < x) (cap : x+h < 2^E) :
    ((Icc x (x+h)).filter fun n => IsPrimePow n ∧ ¬ n.Prime).card ≤ E := by
  classical
  let I := Icc x (x + h)
  let powers (e : ℕ) := I.filter fun n => 2 ≤ e ∧ ∃ r ≥ 2, r ^ e = n
  have one_per_exponent (e : ℕ) : (powers e).card ≤ 1 := by
    apply card_le_one.mpr
    intro m hm n hn
    obtain ⟨hmI, he, r, hr, rfl⟩ := mem_filter.mp hm
    obtain ⟨hnI, _, u, hu, rfl⟩ := mem_filter.mp hn
    obtain ⟨hm₁, hm₂⟩ := mem_Icc.mp hmI
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hnI
    rcases lt_trichotomy r u with hru | rfl | hur
    · have sep := power_separation hr hru he (small.trans_le hm₁)
      omega
    · rfl
    · have sep := power_separation hu hur he (small.trans_le hn₁)
      omega
  have covers : I.filter (fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆ (range E).biUnion powers := by
    intro n hn
    obtain ⟨hnI, hpow, composite⟩ := mem_filter.mp hn
    obtain ⟨r, e, hr, he, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have he₂ : 2 ≤ e := by
      by_contra! he₁
      have : e = 1 := by omega
      exact composite (by simpa [this] using hr)
    have smallExp : 2 ^ e < 2 ^ E :=
      (Nat.pow_le_pow_left hr.two_le e).trans_lt ((mem_Icc.mp hnI).2.trans_lt cap)
    exact mem_biUnion.mpr ⟨e, mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp smallExp),
      mem_filter.mpr ⟨hnI, he₂, r, hr.two_le, rfl⟩⟩
  calc
    _ ≤ ((range E).biUnion powers).card := card_le_card covers
    _ ≤ ∑ e ∈ range E, (powers e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ range E, 1 := sum_le_sum fun e _ => one_per_exponent e
    _ = E := by simp

lemma no_prime_weight (x h E : ℕ) (small : h*h < x) (cap : x+h < 2^E)
    (miss : ∀ n ∈ Ioc x (x+h), ¬ n.Prime) :
    (∑ n ∈ Ioc x (x+h), vonMangoldt n) ≤ (E : ℝ)^2 := by
  classical
  let bad := (Icc x (x+h)).filter fun n => IsPrimePow n ∧ ¬ n.Prime
  let support := (Ioc x (x+h)).filter fun n => IsPrimePow n
  have subset : support ⊆ bad := by
    intro n hn
    obtain ⟨hi, hp⟩ := mem_filter.mp hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.le, hu⟩, hp, miss n hi⟩
  have hc : support.card ≤ E :=
    (card_le_card subset).trans (higherPowerBound x h E small cap)
  have eql : (∑ n ∈ support, vonMangoldt n) = ∑ n ∈ Ioc x (x+h), vonMangoldt n := by
    apply sum_subset (filter_subset _ _)
    intro n hn hn'
    exact not_ne_iff.mp fun h => hn' (mem_filter.mpr ⟨hn, vonMangoldt_ne_zero_iff.mp h⟩)
  rw [← eql]
  calc
    _ ≤ ∑ _n ∈ support, (E : ℝ) := by
      apply sum_le_sum
      intro n hn
      have hi := mem_Ioc.mp (mem_filter.mp hn).1
      have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi.1
      have hcap : (n : ℝ) ≤ (2:ℝ)^E := by exact_mod_cast (hi.2.trans cap.le)
      calc
        _ ≤ Real.log n := vonMangoldt_le_log
        _ ≤ Real.log ((2:ℝ)^E) := Real.log_le_log hnpos hcap
        _ ≤ E := by
          rw [Real.log_pow]
          nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α := ℝ) E)]
    _ ≤ (E : ℝ)^2 := by
      simp only [sum_const, nsmul_eq_mul, sq]
      gcongr

lemma scale_error (s : ℕ) (hs : 8 ≤ s) : 8*(2*s+15)^2 ≤ 2^(s+5) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction j with
  | zero => decide
  | succ j ih =>
    calc
      _ ≤ 2*(8*(2*(8+j)+15)^2) := by ring_nf; omega
      _ ≤ 2*2^(8+j+5) := Nat.mul_le_mul_left 2 ih
      _ = _ := by rw [show 8+(j+1)+5=(8+j+5)+1 by omega, pow_succ 2 (8+j+5), Nat.mul_comm 2]

lemma dyadic_miss {s : ℕ} (hs : 8 ≤ s)
    (miss : ¬ ∃ q : ℕ, q.Prime ∧ (128*2^s)^2 < q ∧ 5*(q-(128*2^s)^2) ≤ 256*2^s) :
    let h : ℕ := 256*2^s / 5
    (∑ n ∈ Ioc ((128*2^s)^2) ((128*2^s)^2+h), vonMangoldt n) / (h:ℝ) ≤ 1/8 := by
  let t : ℕ := 2^s
  let h : ℕ := 256*t/5
  have ht : 0 < t := by dsimp [t]; positivity
  have hlo : 32*t ≤ h := by dsimp [h]; omega
  have hhi : h ≤ 64*t := by dsimp [h]; omega
  have ceiling : (2:ℕ)^(2*s+15) = 32768*t^2 := by
    dsimp [t]
    rw [pow_add, Nat.mul_comm 2 s, pow_mul]
    ring
  have bound := no_prime_weight ((128*t)^2) h (2*s+15)
    (by nlinarith [Nat.mul_le_mul hhi hhi, Nat.mul_pos ht ht])
    (by rw [ceiling]; nlinarith [Nat.le_mul_self t, Nat.mul_pos ht ht]) (by
      intro n hn hp
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
      apply miss
      refine ⟨n,hp,hl,?_⟩
      change 5*(n-(128*t)^2) ≤ 256*t
      dsimp [h] at hu
      omega)
  have width : (2:ℕ)^(s+5) = 32*t := by dsimp [t]; rw [pow_add]; ring
  have err : (8:ℝ)*(2*(s:ℝ)+15)^2 ≤ (h:ℝ) := by
    exact_mod_cast (scale_error s hs).trans (width ▸ hlo)
  have pos : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
  change _ / (h:ℝ) ≤ _
  apply (div_le_iff₀ pos).mpr
  push_cast at bound
  change (∑ n ∈ Ioc ((128*t)^2) ((128*t)^2+h), vonMangoldt n) ≤ _
  linarith



lemma block_majority (m : ℕ) (f : ℕ → ℝ) (hit : ℕ → Prop) [DecidablePred hit]
    (lower : 7*(m:ℝ) < 8*∑ s ∈ Ico m (2*m), f s)
    (upper : 8*(∑ s ∈ Ico m (2*m), (f s)^2) ≤ 9*(m:ℝ))
    (miss : ∀ s ∈ Ico m (2*m), ¬ hit s → f s ≤ 1/8) :
    m < 2*((Ico m (2*m)).filter hit).card := by
  classical
  let S := Ico m (2*m)
  let G := S.filter hit
  have sub : G ⊆ S := filter_subset _ _
  have sizeS : S.card = m := by simp [S]; omega
  have bad : (∑ s ∈ S \ G, f s) ≤ (m:ℝ)/8 := by
    calc
      _ ≤ ∑ _s ∈ S \ G, (1/8 : ℝ) := by
        apply sum_le_sum
        intro s hs
        obtain ⟨hS, hG⟩ := mem_sdiff.mp hs
        exact miss s hS (fun h => hG (mem_filter.mpr ⟨hS,h⟩))
      _ ≤ (m:ℝ)/8 := by
        have hc : (S \ G).card ≤ m := sizeS ▸ card_le_card (sdiff_subset (t := G))
        simp only [sum_const, nsmul_eq_mul]
        have hc' : (((S \ G).card : ℕ) : ℝ) ≤ m := by exact_mod_cast hc
        linarith
  have add := sum_sdiff sub (f := f)
  change 7*(m:ℝ) < 8*∑ s ∈ S, f s at lower
  have mass : 3*(m:ℝ) < 4*∑ s ∈ G, f s := by linarith
  by_contra! hn
  change 2*G.card ≤ m at hn
  have hc : 2*(G.card:ℝ) ≤ m := by exact_mod_cast hn
  have sqBound : (∑ s ∈ G, (f s)^2) ≤ ∑ s ∈ S, (f s)^2 :=
    sum_le_sum_of_subset_of_nonneg sub fun i _ _ => sq_nonneg (f i)
  have cs : (∑ s ∈ G, f s)^2 ≤ (G.card:ℝ)*∑ s ∈ G, (f s)^2 :=
    sq_sum_le_card_mul_sum_sq
  change 8*(∑ s ∈ S, (f s)^2) ≤ 9*(m:ℝ) at upper
  have lim := mul_le_mul hc (show 8*(∑ s ∈ G, (f s)^2) ≤ 9*(m:ℝ) by linarith)
    (by positivity) (by positivity)
  have hstrict := sq_lt_sq' (by linarith [Nat.cast_nonneg (α := ℝ) m] :
    -(4*∑ s ∈ G, f s) < 3*(m:ℝ)) mass
  nlinarith


theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R1.H1 := by
  classical
  intro first second B
  obtain ⟨M, hM⟩ := second
  obtain ⟨m, hm, lower⟩ := first (max B (max M 8))
  refine ⟨m, by omega, ?_⟩
  let W (s : ℕ) : ℝ :=
    let x := (128*2^s : ℕ)^2
    let h : ℕ := 256*2^s / 5
    (∑ n ∈ Ioc x (x+h), vonMangoldt n) / (h:ℝ)
  apply block_majority m W _ lower (hM m (by omega))
  intro s hs miss
  exact dyadic_miss (by have := (mem_Ico.mp hs).1; omega) miss

end OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R1_H1_R1
