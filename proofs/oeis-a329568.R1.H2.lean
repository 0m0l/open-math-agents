import OMAReductions.R_oeis_a329568_R1

-- Step oeis-a329568.R1.H2
-- Credit: @Cameron-Lyons
-- The construction is shared with my standalone proof of H1 for this reduction.

/-!
We construct a witness in blocks of three increasing integers. Consecutive
blocks form a complete bipartite graph for the relation "sum is prime".
We choose a block *and* a large supply of candidates for the next one
simultaneously. No assertion about simultaneous primes for prescribed
shifts is needed.
-/

namespace PrimeBlocks329568

open Finset OMA.S_oeis_a329568

/-- A very coarse consequence of Chebyshev's lower bound. -/
private lemma many_primes {k : ℕ} (hk : 65536 ≤ k) :
    5 * k^7 ≤ (k^8).primeCounting := by
  have hk' : (65536 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (1 : ℝ) < k := by linarith
  have hp : 0 < (k : ℝ) := by linarith
  have hlog : Real.log k ≤ (k : ℝ) / 128 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / 256 by positivity)
    rw [Real.log_div hp.ne' (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 256 by norm_num)]
  have h8 : (1:ℝ) < (k:ℝ)^8 := one_lt_pow₀ h1 (by decide)
  have h9 : Real.log ((k:ℝ)^8 + 1) ≤ 9 * Real.log k := by
    have h : (k:ℝ)^8 + 1 ≤ (k:ℝ)^9 := by
      rw [pow_succ]
      nlinarith only [h8, mul_le_mul_of_nonneg_left hk' (show (0:ℝ) ≤ (k:ℝ)^8 by positivity)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) h
  have hpi := Chebyshev.pi_ge (k^8)
  rw [Nat.cast_pow] at hpi
  suffices (5 : ℝ) * (k:ℝ)^7 ≤ ((k^8).primeCounting : ℝ) by exact_mod_cast this
  refine le_trans ?_ hpi
  rw [le_div_iff₀ (Real.log_pos h8), Real.log_pow, Nat.cast_ofNat]
  have h7 : (1:ℝ) ≤ (k:ℝ)^7 := one_le_pow₀ h1.le
  have h2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsmall := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (k:ℝ)^7 by positivity)
  have hlarge := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (k:ℝ)^8 by positivity)
  have hscale := mul_le_mul_of_nonneg_right h7 (Real.log_nonneg h1.le)
  linarith only [hsmall, hlarge, hscale, h9, show 0 ≤ (k:ℝ)^8 by positivity]

private def interval (k : ℕ) := Ioc (k^4) (k^8)

/-- Each candidate has many potential successors, by translation of primes. -/
private lemma row {k x : ℕ} (hk : 65536 ≤ k) (hx : x ≤ k^4) :
    3 * k^7 ≤ ((interval k).filter fun y => (x + y).Prime).card := by
  let S := (interval k).filter fun y => (x + y).Prime
  have hsub : (k^8).primesLE ⊆ Ioc 0 (2*k^4) ∪ S.image (x + ·) := by
    intro p hp
    obtain ⟨hp, h⟩ := Nat.mem_primesLE.mp hp
    apply mem_union.mpr
    by_cases ha : p ≤ 2*k^4
    · exact Or.inl (mem_Ioc.mpr ⟨h.pos, ha⟩)
    have he : x + (p - x) = p := by omega
    exact Or.inr (mem_image.mpr ⟨p-x, mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by rwa [he]⟩, he⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Ioc, Nat.sub_zero] at hc
  have hs : (S.image (x + ·)).card ≤ S.card := card_image_le
  have hpow : k^4 ≤ k^7 := Nat.pow_le_pow_right (by omega) (by decide)
  change 3 * k^7 ≤ S.card
  have := many_primes hk
  omega


private def neighbors (U : Finset ℕ) (y : ℕ) := U.filter fun x => (x + y).Prime

/-- Double-count incidences. At least k^7 columns have degree at least three. -/
private lemma columns {k : ℕ} (U : Finset ℕ) (hk : 65536 ≤ k)
    (hs : U.card = k) (hb : ∀ x ∈ U, x ≤ k^4) :
    k^7 ≤ ((interval k).filter fun y => 3 ≤ (neighbors U y).card).card := by
  let V := interval k
  let d := fun y => (neighbors U y).card
  let G := V.filter fun y => 3 ≤ d y
  have hlo : 3 * k^8 ≤ ∑ y ∈ V, d y := by
    calc
      _ = ∑ _x ∈ U, 3*k^7 := by rw [sum_const, hs, smul_eq_mul]; ring
      _ ≤ ∑ x ∈ U, (V.filter fun y => (x + y).Prime).card :=
        sum_le_sum fun x hx => row hk (hb x hx)
      _ = _ := by simp only [d, neighbors, card_filter]; rw [sum_comm]
  have hhi : ∑ y ∈ V, d y ≤ 2*k^8 + k*G.card := by
    calc
      _ ≤ ∑ y ∈ V, (2 + if 3 ≤ d y then k else 0) := by
        apply sum_le_sum
        intro y _
        have : d y ≤ k := (card_filter_le _ _).trans hs.le
        split <;> omega
      _ = 2*V.card + k*G.card := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
        exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm G.card k)
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (by rw [show V = Ioc (k^4) (k^8) from rfl, Nat.card_Ioc]; omega)) _
  change k^7 ≤ G.card
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
  rw [← pow_succ', show 7+1 = (8 : ℕ) from rfl]
  omega

private def common (k : ℕ) (B : Finset ℕ) :=
  (interval k).filter fun y => ∀ x ∈ B, (x + y).Prime

/-- Some triple has at least k² common successors, since there are at most
k³ possible triples and the good columns are covered by their neighborhoods. -/
private lemma triple {k : ℕ} (U : Finset ℕ) (hk : 65536 ≤ k) (hs : U.card = k)
    (hb : ∀ x ∈ U, x ≤ k^4) :
    ∃ B ∈ U.powersetCard 3, k^2 ≤ (common k B).card := by
  let G := (interval k).filter fun y => 3 ≤ (neighbors U y).card
  let A := U.powersetCard 3
  have hsub : G ⊆ A.biUnion (common k) := by
    intro y hy
    obtain ⟨hy, hd⟩ := mem_filter.mp hy
    obtain ⟨B, hB, h3⟩ := exists_subset_card_eq hd
    have h (x) (hx : x ∈ B) : x ∈ U ∧ (x + y).Prime := mem_filter.mp (hB hx)
    exact mem_biUnion.mpr ⟨B, mem_powersetCard.mpr ⟨fun x hx => (h x hx).1, h3⟩,
      mem_filter.mpr ⟨hy, fun x hx => (h x hx).2⟩⟩
  have hA : A.card ≤ k^3 := by
    rw [show A = U.powersetCard 3 from rfl, card_powersetCard, hs]
    exact Nat.choose_le_pow _ _
  by_contra! h
  have hfalse : k^7 ≤ k^5 := by
    calc
      _ ≤ G.card := columns U hk hs hb
      _ ≤ (A.biUnion (common k)).card := card_le_card hsub
      _ ≤ ∑ B ∈ A, (common k B).card := card_biUnion_le
      _ ≤ ∑ _B ∈ A, k^2 := sum_le_sum fun B hB => (h B hB).le
      _ = A.card * k^2 := by rw [sum_const, smul_eq_mul]
      _ ≤ k^3 * k^2 := Nat.mul_le_mul_right _ hA
      _ = k^5 := (pow_add k 3 2).symm
  exact (Nat.pow_lt_pow_right (show 1 < k by omega) (show 5 < 7 by decide)).not_ge hfalse


private structure Pool where
  s : Finset ℕ
  big : 65536 ≤ s.card
  bound : ∀ x ∈ s, 2 ≤ x ∧ x ≤ s.card^4

/-- Choose the current block and the next pool. The fourth power in the
invariant is preserved because the pool size is squared at each step. -/
private lemma advance (P : Pool) :
    ∃ (b : Fin 3 ↪o ℕ) (Q : Pool), (∀ i, b i ∈ P.s) ∧
      ∀ i, ∀ y ∈ Q.s, b i < y ∧ (b i + y).Prime := by
  let k := P.s.card
  have hk : 65536 ≤ k := P.big
  obtain ⟨B, hB, hg⟩ := triple P.s hk rfl fun x hx => (P.bound _ hx).2
  obtain ⟨hB, h3⟩ := mem_powersetCard.mp hB
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hg
  have hy (y) (h : y ∈ T) : k^4 < y ∧ y ≤ k^8 := mem_Ioc.mp (mem_filter.mp (hT h)).1
  have hp (y) (h : y ∈ T) : ∀ x ∈ B, (x + y).Prime := (mem_filter.mp (hT h)).2
  have hbig : 65536 ≤ T.card := by rw [ht]; exact hk.trans (Nat.le_self_pow (by decide) _)
  have hbound : ∀ y ∈ T, 2 ≤ y ∧ y ≤ T.card^4 := by
    intro y h
    rw [ht, ← pow_mul, show 2*4 = (8 : ℕ) from rfl]
    exact ⟨le_trans (le_trans (by decide : 2 ≤ 65536) hk)
      ((Nat.le_self_pow (by decide : 4 ≠ 0) k).trans (hy y h).1.le), (hy y h).2⟩
  refine ⟨B.orderEmbOfFin h3, ⟨T, hbig, hbound⟩, fun i => hB (B.orderEmbOfFin_mem h3 i), ?_⟩
  intro i y h
  have hi := B.orderEmbOfFin_mem h3 i
  exact ⟨lt_of_le_of_lt (P.bound _ (hB hi)).2 (hy y h).1, hp y h _ hi⟩

private lemma blocks : ∃ B : ℕ → Fin 3 ↪o ℕ, (∀ n i, 2 ≤ B n i) ∧
    ∀ n i j, B n i < B (n+1) j ∧ (B n i + B (n+1) j).Prime := by
  let init : Pool := ⟨Ioc 1 65537, by rw [Nat.card_Ioc], by
    intro x hx
    rw [Nat.card_Ioc]
    exact ⟨(mem_Ioc.mp hx).1, le_trans (mem_Ioc.mp hx).2 (by decide)⟩⟩
  choose b q hb hq using advance
  let P := fun n => q^[n] init
  refine ⟨fun n => b (P n), fun n i => ((P n).bound _ (hb (P n) i)).1, ?_⟩
  intro n i j
  have he : P (n+1) = q (P n) := Function.iterate_succ_apply' q n init
  exact hq (P n) i _ (by rw [← he]; exact hb (P (n+1)) j)


private lemma excluded {x y z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z)
    (hxz : (x + z).Prime) (hyz : (y + z).Prime) : ¬ (x + y).Prime := by
  intro h
  have := hxz.eq_two_or_odd
  have := hyz.eq_two_or_odd
  have := h.eq_two_or_odd
  omega

private def slot (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩

/-- Within a six-term window, precisely the pairs in adjacent blocks give primes.
For two entries in the same block, use a common neighbor in the following block.
For blocks two apart, use the intervening block. -/
private lemma sequence : ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ n, 2 ≤ f n) ∧
    ∀ i j, i < j → j < i + 6 → ((f i + f j).Prime ↔ i/3+1 = j/3) := by
  obtain ⟨B, hb, hnext⟩ := blocks
  let f := fun n => B (n/3) (slot n)
  refine ⟨f, strictMono_nat_of_lt_succ ?_, fun n => hb _ _, ?_⟩
  · intro i
    dsimp only [f]
    by_cases h : (i+1)/3 = i/3
    · rw [h]
      apply (B _).strictMono
      change i % 3 < (i+1) % 3
      omega
    · rw [show (i+1)/3 = i/3+1 by omega]
      exact (hnext _ _ _).1
  · intro i j hij hj
    have hi : 2 ≤ f i := hb _ _
    have hj' : 2 ≤ f j := hb _ _
    constructor
    · intro h
      by_contra hn
      apply excluded hi hj' (hb (i/3+1) 0) (hnext _ _ _).2 _ h
      change (B (j/3) (slot j) + B (i/3+1) 0).Prime
      rcases (by omega : j/3 = i/3 ∨ j/3 = i/3+1+1) with e | e
      · rw [e]
        exact (hnext _ _ _).2
      · rw [e, add_comm]
        exact (hnext _ _ _).2
    · intro h
      dsimp only [f]
      rw [← h]
      exact (hnext _ _ _).2

/-- The three possible starting offsets all give nine pairs. -/
private lemma count (r : ℕ) (hr : r < 3) :
    ((range 6 ×ˢ range 6).filter fun p =>
      p.1 < p.2 ∧ (r+p.1)/3 + 1 = (r+p.2)/3).card = 9 := by
  interval_cases r <;> decide

theorem exists_valid : ∃ f, Valid f := by
  obtain ⟨f, hm, hp, hprime⟩ := sequence
  refine ⟨fun n => f (n-1), fun n _ => lt_of_lt_of_le (by decide : 0 < 2) (hp _), ?_, ?_⟩
  · intro i hi j hj h
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    have he : i-1 = j-1 := hm.injective h
    omega
  · intro n hn
    unfold primeSums
    refine Eq.trans (congrArg Finset.card (filter_congr ?_)) (count ((n-1)%3) (by omega))
    intro p h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have h₁ := mem_range.mp hx
    have h₂ := mem_range.mp hy
    refine and_congr_right fun hlt => ?_
    rw [hprime _ _ (by omega) (by omega)]
    omega


private lemma length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma preserves (k : ℕ) : Extendable (terms k) := by
  induction k with
  | zero =>
    obtain ⟨f, hf⟩ := exists_valid
    exact ⟨f, hf, by simp [terms]⟩
  | succ k ih =>
    obtain ⟨f, hf, hp⟩ := ih
    rw [terms]
    refine Nat.sInf_mem (s := {m : ℕ | Extendable (terms k ++ [m])}) ?_
    refine ⟨f (k+1), f, hf, ?_⟩
    intro i hi
    rw [List.length_append, length, List.length_singleton] at hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · have hl : i < (terms k).length := by rwa [length]
      rw [List.getD_append _ _ _ _ hl]
      exact hp i hl
    · simp [List.getD, length]

private lemma stable (i k : ℕ) (hi : 1 ≤ i) (hk : i ≤ k) :
    a i = (terms k).getD (i-1) 0 := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    rw [terms, List.getD_append _ _ _ _ (by rw [length]; omega)]
    exact ih

private lemma prefix_valid (k : ℕ) :
    ∃ f, Valid f ∧ ∀ i, 1 ≤ i → i ≤ k → f i = a i := by
  obtain ⟨f, hf, hp⟩ := preserves k
  refine ⟨f, hf, fun i hi hik => ?_⟩
  rw [stable i k hi hik, ← hp (i-1) (by rw [length]; omega), Nat.sub_add_cancel hi]

/-- Each of the three defining conditions can be tested on finite prefixes. -/
theorem greedy_valid : Valid a := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨f, hf, h⟩ := prefix_valid i
    rw [← h i hi le_rfl]
    exact hf.1 _ hi
  · intro i hi j hj e
    obtain ⟨f, hf, h⟩ := prefix_valid (i+j)
    exact hf.2.1 hi hj (by rw [h i hi (by omega), h j hj (by omega), e])
  · intro n hn
    obtain ⟨f, hf, h⟩ := prefix_valid (n+5)
    refine Eq.trans ?_ (hf.2.2 n hn)
    unfold primeSums
    apply congrArg Finset.card
    apply filter_congr
    intro p hp
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    have := mem_range.mp hi
    have := mem_range.mp hj
    rw [h (n+p.1) (by omega) (by omega), h (n+p.2) (by omega) (by omega)]

end PrimeBlocks329568

theorem OMA.solution : OMA.R_oeis_a329568_R1.H2 := by
  exact PrimeBlocks329568.greedy_valid.2.1

