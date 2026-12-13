import FormalConjectures.ErdosProblems.«983»

/-!
Erdős 983 (i), shortened.  Same construction as the incumbent proof (credited there to
@OrangeHeadz; the upstream docstring credits Liam Price, GPT-5.5 Pro, Nat Sothanaphan and
Pomerance): a path of distinct primes with adjacent products `≤ n` gives a set of `π n + 1`
integers forcing `f (π n + 1) n ≥` (path length), and the alternating path
`p_{2c}, p_0, p_{2c-1}, p_1, …, p_c` works when `c` maximises `log p_k - ε k`
(the maximum exists by Chebyshev's lower bound `pi_ge`, as in the incumbent).
Changes: take `n = p_c ^ 2` (only a non-strict Pomerance inequality is needed, so any maximiser
works), get the maximiser from `Tendsto.exists_forall_ge`, merge the lower-bound lemmas and
count via `card_le_card_of_injOn`.
-/

namespace OMA983

open Finset

theorem pi_nth (n : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting']
  simp

theorem path_lower (n m : ℕ) (v : ℕ → ℕ) (hm : 0 < m) (hp : ∀ j, (v j).Prime)
    (hinj : ∀ i j, i ≤ m → j ≤ m → v i = v j → i = j)
    (he : ∀ j < m, v j * v (j + 1) ≤ n) :
    m + 1 ≤ Erdos983.f (Nat.primeCounting n + 1) n := by
  have hd : ∀ i j, i ≤ m → j < m → v i ∣ v j * v (j + 1) → i = j ∨ i = j + 1 :=
    fun i j hi hj h => by
      rcases (hp i).dvd_mul.1 h with h | h <;> [left; right] <;>
        exact hinj _ _ hi (by omega) ((Nat.prime_dvd_prime_iff_eq (hp _) (hp _)).1 h)
  have hE : ((range m).image fun j => v j * v (j + 1)).card = m := by
    rw [card_image_of_injOn, card_range]
    intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj h
    have := hd i j (by omega) hj (h ▸ dvd_mul_right _ _)
    have := hd (i + 1) j hi hj (h ▸ dvd_mul_left _ _)
    omega
  have hQ := le_card_sdiff ((Ico 1 m).image v) (Nat.primesLE n)
  have hI := card_image_le (s := Ico 1 m) (f := v)
  rw [Nat.primesLE_card_eq_primeCounting] at hQ
  rw [Nat.card_Ico] at hI
  set Q := Nat.primesLE n \ (Ico 1 m).image v
  set E := (range m).image fun j => v j * v (j + 1)
  have hEQ : Disjoint E Q := disjoint_left.2 fun a ha hq => by
    obtain ⟨j, -, rfl⟩ := mem_image.1 ha
    exact Nat.not_prime_mul (hp j).one_lt.ne' (hp _).one_lt.ne'
      (Nat.prime_of_mem_primesLE (mem_sdiff.1 hq).1)
  have hsub : E ∪ Q ⊆ Icc 1 n := fun a ha => by
    rcases mem_union.1 ha with ha | ha
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 ha
      exact mem_Icc.2 ⟨Nat.mul_pos (hp _).pos (hp _).pos, he j (mem_range.1 hj)⟩
    · have := Nat.mem_primesLE.1 (mem_sdiff.1 ha).1
      exact mem_Icc.2 ⟨this.2.one_le, this.1⟩
  have hbig : Nat.primeCounting n + 1 ≤ (E ∪ Q).card := by
    rw [card_union_of_disjoint hEQ, hE]; omega
  unfold Erdos983.f
  refine le_csInf ⟨_, fun B hB hBk => ⟨_, Nat.primesLE_card_eq_primeCounting n,
    fun p hp => Nat.prime_of_mem_primesLE hp, ?_⟩⟩ fun r hr => ?_
  · rw [Erdos983.numSmooth, filter_true_of_mem fun a ha p hp => Nat.mem_primesLE.2
      ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.1 (hB ha)).2,
        Nat.prime_of_mem_primeFactors hp⟩]
    omega
  obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq hbig
  obtain ⟨S, rfl, -, hlt⟩ := hr A (hA.trans hsub) hAc
  by_contra hr
  obtain ⟨_, ht, htS⟩ := exists_mem_notMem_of_card_lt_card (s := S)
    (t := (range (m + 1)).image v) (by
      rw [card_image_of_injOn fun i hi j hj => hinj i j (by simp at hi; omega)
        (by simp at hj; omega)]
      simp; omega)
  obtain ⟨t, hm, rfl⟩ := mem_image.1 ht
  rw [mem_range] at hm
  set J := (range m).filter fun j => v j ∈ S ∧ v (j + 1) ∈ S
  have hJ : ∀ j ∈ J, j < m ∧ j ≠ t ∧ j + 1 ≠ t ∧ v j ∈ S ∧ v (j + 1) ∈ S := fun j hj => by
    simp only [J, mem_filter, mem_range] at hj
    exact ⟨hj.1, fun h => htS (h ▸ hj.2.1), fun h => htS (h ▸ hj.2.2), hj.2⟩
  have h1 : Erdos983.numSmooth A S ≤ (J.image (fun j => v j * v (j + 1)) ∪ (S ∩ Q)).card :=
    card_le_card fun a ha => by
      obtain ⟨ha, hs⟩ := mem_filter.1 ha
      rcases mem_union.1 (hA ha) with ha | ha
      · obtain ⟨j, hj, rfl⟩ := mem_image.1 ha
        simp [Nat.primeFactors_mul, fun j => (hp j).ne_zero, Nat.Prime.primeFactors, hp] at hs
        exact mem_union_left _ (mem_image.2 ⟨j, mem_filter.2 ⟨hj, hs⟩, rfl⟩)
      · have := Nat.prime_of_mem_primesLE (mem_sdiff.1 ha).1
        exact mem_union_right _ (mem_inter.2
          ⟨hs a (Nat.mem_primeFactors.2 ⟨this, dvd_rfl, this.ne_zero⟩), ha⟩)
  have h2 : J.card ≤ (S \ Q).card := card_le_card_of_injOn
    (fun j => v (if j < t then j + 1 else j))
    (fun j hj => by
      have := hJ j hj
      dsimp only
      exact mem_sdiff.2 ⟨by split_ifs <;> tauto, fun h => (mem_sdiff.1 h).2
        (mem_image.2 ⟨_, mem_Ico.2 ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩, rfl⟩)⟩)
    fun i hi j hj h => by
      have := hJ i hi
      have := hJ j hj
      have := hinj _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) h
      split_ifs at this <;> omega
  have := card_union_le (J.image fun j => v j * v (j + 1)) (S ∩ Q)
  have := card_image_le (s := J) (f := fun j => v j * v (j + 1))
  have := card_sdiff_add_card_inter S Q
  omega

theorem grow (ε : ℝ) (hε : 0 < ε) :
    ∃ K, ∀ n : ℕ, Real.log (Nat.nth Nat.Prime n) ≤ ε * n + K := by
  refine ⟨2 * ε - 2 * Real.log (ε / 6), fun n => ?_⟩
  have h := Chebyshev.pi_ge (Nat.nth Nat.Prime n)
  have h2 : (2 : ℝ) ≤ Nat.nth Nat.Prime n := by exact_mod_cast (Nat.prime_nth_prime n).two_le
  rw [pi_nth, div_le_iff₀ (Real.log_pos (by linarith))] at h
  push_cast at h
  generalize (Nat.nth Nat.Prime n : ℝ) = p at *
  have e6 : 0 < ε / 6 := by linarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ p + 1)
  have hs0 := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < p + 1)
  have h1 := Real.log_le_log (by linarith) (by linarith : p ≤ p + 1)
  have h3 := Real.log_le_sub_one_of_pos hs0
  have h4 := Real.log_le_sub_one_of_pos (mul_pos e6 hs0)
  rw [Real.log_mul e6.ne' hs0.ne', Real.log_sqrt (by linarith)] at h4
  rw [Real.log_sqrt (by linarith)] at h3
  have hL := Real.log_two_gt_d9
  have hA : p * Real.log 2 ≤ (n + 2) * (2 * (√(p + 1) - 1)) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ n + 1),
      mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ n + 2)]
  have hs1 : 1 < √(p + 1) := by nlinarith
  have hB : √(p + 1) ≤ 3 * (n + 2) := by
    by_contra hc
    nlinarith [mul_pos (sub_pos.2 hs1) (sub_pos.2 (not_le.1 hc)),
      mul_nonneg (sub_pos.2 hs1).le (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hL.le (by linarith : (0 : ℝ) ≤ p)]
  nlinarith [mul_le_mul_of_nonneg_left hB hε.le]

open Filter in
theorem pom (a : ℕ → ℝ) (ha : StrictMono a) (hb : ∀ ε > 0, ∃ K, ∀ n : ℕ, a n ≤ ε * n + K)
    (B : ℕ) : ∃ c > B, ∀ x y : ℕ, x + y ≤ 2 * c → a x + a y ≤ 2 * a c := by
  obtain ⟨ε, hε, hεB⟩ : ∃ ε > 0, ε * (B + 2) = a (B + 1) - a B :=
    ⟨_, div_pos (by linarith [ha (Nat.lt_add_one B)]) (by positivity),
      div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨K, hK⟩ := hb (ε / 2) (half_pos hε)
  obtain ⟨c, hc⟩ : ∃ c, ∀ n : ℕ, a n - ε * n ≤ a c - ε * c :=
    Tendsto.exists_forall_ge (f := fun n : ℕ => a n - ε * n) (by
      rw [Nat.cofinite_eq_atTop]
      exact tendsto_atBot_mono (fun n => by linarith [hK n])
        (tendsto_atBot_add_const_left _ K
          (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith : -(ε / 2) < 0))))
  refine ⟨c, not_le.1 fun h => ?_, fun x y h => ?_⟩
  · have := hc (B + 1)
    have := ha.monotone h
    have := mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) c)
    push_cast at *
    linarith
  · have := hc x
    have := hc y
    have : (x : ℝ) + y ≤ 2 * c := by exact_mod_cast h
    nlinarith

end OMA983

open Filter in
theorem OMA.solution : type_of% @Erdos983.erdos_983.parts.i := by
  intro h
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (tendsto_atTop.1 h 2)
  have hq : ∀ k, (0 : ℝ) < Nat.nth Nat.Prime k := fun k =>
    Nat.cast_pos.2 (Nat.prime_nth_prime k).pos
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  obtain ⟨c, hc, hp⟩ := OMA983.pom _
    (fun x y h => Real.log_lt_log (hq x) (by exact_mod_cast hmono h)) OMA983.grow n0
  have key : ∀ x y, x + y ≤ 2 * c →
      Nat.nth Nat.Prime x * Nat.nth Nat.Prime y ≤ Nat.nth Nat.Prime c ^ 2 := fun x y h => by
    have := hp x y h
    rw [← Real.log_mul (hq x).ne' (hq y).ne', two_mul, ← Real.log_mul (hq c).ne' (hq c).ne',
      Real.log_le_log_iff (mul_pos (hq x) (hq y)) (mul_pos (hq c) (hq c))] at this
    rw [sq]
    exact_mod_cast this
  have hf := OMA983.path_lower (Nat.nth Nat.Prime c ^ 2) (2 * c)
    (fun j => Nat.nth Nat.Prime (if j % 2 = 0 then 2 * c - j / 2 else j / 2)) (by omega)
    (fun j => Nat.prime_nth_prime _)
    (fun i j hi hj h => by have := hmono.injective h; split_ifs at this <;> omega)
    fun j hj => key _ _ (by split_ifs <;> omega)
  have := hn0 _ (show n0 ≤ Nat.nth Nat.Prime c ^ 2 by nlinarith [Nat.add_two_le_nth_prime c])
  rw [Nat.sqrt_eq', OMA983.pi_nth] at this
  omega
