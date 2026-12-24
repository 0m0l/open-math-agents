import FormalConjectures.ErdosProblems.«357»

/-
# Erdős 357, the lower-density variant

Positive lower density would give an eventual bound A j < B * j.
In group i, use starts in [2^(m+i), 2^(m+i+1)) and lengths from 1 to 2^(m-i).
Each group gives 2^(2m) different intervals, but all their sums are below
3 * B times that number, independently of the group. Taking m > 3 * B
contradicts injectivity of the sum map.

The first step uses the same density observation as the previous proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c256f8bf54142287adabb9c8de607a2301a961cb/proofs/Erdos357.erdos_357.variants.infinite_set_lower_density.lean
-/

open Erdos357 Filter Finset

theorem OMA.solution : type_of% @Erdos357.erdos_357.variants.infinite_set_lower_density := by
  intro A hA hd
  apply le_antisymm _ (Set.lowerDensity_nonneg _ _)
  by_contra! h
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hA.tendsto_atTop.eventually
    (eventually_lt_of_lt_liminf hb (isBoundedUnder_of_eventually_ge (a := 0)
      (.of_forall fun _ => by positivity))))
  let B := b + 1
  -- Exactly j elements of the range are strictly below A j.
  have linear (j : ℕ) (hj : N < j) : A j < B * j := by
    have he : Set.range A ∩ Set.Iio (A j) = A '' Set.Iio j := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_Iio, Set.mem_image]
      exact ⟨fun ⟨⟨i, e⟩, hi⟩ => ⟨i, hA.lt_iff_lt.mp (e.symm ▸ hi), e⟩,
        fun ⟨i, hi, hi'⟩ => ⟨⟨i, hi'⟩, hi' ▸ hA hi⟩⟩
    have hj' : 0 < A j := lt_of_lt_of_le (Nat.zero_lt_of_lt hj) (hA.id_le j)
    have ht := hN j hj.le
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, he,
      Set.ncard_image_of_injective _ hA.injective, Set.ncard_Iio_nat] at ht
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm] at ht
    exact_mod_cast ht
  let m := 3 * B + N + 1
  let S := (range m).sigma fun i =>
    Ico (2 ^ (m + i)) (2 ^ (m + i + 1)) ×ˢ Icc 1 (2 ^ (m - i))
  have prod (i : ℕ) (hi : i < m) : 2 ^ (m + i) * 2 ^ (m - i) = (2 : ℕ) ^ (2 * m) := by
    rw [← pow_add, show m + i + (m - i) = 2 * m by omega]
  have count : S.card = m * 2 ^ (2 * m) := by
    unfold S
    rw [card_sigma]
    refine (sum_congr rfl (g := fun _ => 2 ^ (2 * m)) ?_).trans (by simp)
    intro i hi
    simp only [card_product, Nat.card_Ico, Nat.card_Icc, Nat.add_sub_cancel,
      pow_succ (2 : ℕ) (m + i), mul_two]
    exact prod i (mem_range.mp hi)
  let J (p : Σ _ : ℕ, ℕ × ℕ) := Ico p.2.1 (p.2.1 + p.2.2)
  have bound : S.card ≤ (range (3 * B * 2 ^ (2 * m))).card := by
    apply card_le_card_of_injOn (fun p => ∑ j ∈ J p, A j)
    -- Every index in this block is below 3 * 2^(m+i).
    · rintro ⟨i, x, l⟩ hp
      simp only [S, mem_coe, mem_sigma, mem_product, mem_range, mem_Ico, mem_Icc] at hp
      obtain ⟨hi, ⟨hx, hx'⟩, hl, hl'⟩ := hp
      rw [pow_succ] at hx'
      have hle := hl'.trans (Nat.pow_le_pow_right (by decide) (show m - i ≤ m + i by omega))
      have hN' : N < 3 * 2 ^ (m + i) := by
        have : m + i < 2 ^ (m + i) := Nat.lt_two_pow_self
        omega
      apply mem_range.mpr
      change ∑ j ∈ Ico x (x + l), A j < _
      calc
        _ ≤ ∑ _j ∈ Ico x (x + l), A (3 * 2 ^ (m + i)) :=
          sum_le_sum fun j hj => hA.monotone (by
            have := mem_Ico.mp hj
            omega)
        _ = l * A (3 * 2 ^ (m + i)) := by simp
        _ < 2 ^ (m - i) * (B * (3 * 2 ^ (m + i))) :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (linear _ hN') hl) (Nat.mul_le_mul_right _ hl')
        _ = _ := by
          rw [← prod i hi]
          ring
    -- A nonempty interval determines both endpoints, and its start determines i.
    · rintro ⟨i, x, l⟩ hp ⟨k, y, r⟩ hq he
      simp only [S, mem_coe, mem_sigma, mem_product, mem_range, mem_Ico, mem_Icc] at hp hq
      have conn (p) : (J p : Set ℕ).OrdConnected := by
        unfold J
        rw [coe_Ico]
        exact Set.ordConnected_Ico
      have eq := congrArg (fun t : Finset ℕ => (t : Set ℕ)) (hd (conn _) (conn _) he)
      simp only [J, coe_Ico, Set.Ico_eq_Ico_iff (Or.inl (show x < x + l by omega))] at eq
      have hi := Nat.log_eq_of_pow_le_of_lt_pow hp.2.1.1 hp.2.1.2
      have hk := Nat.log_eq_of_pow_le_of_lt_pow hq.2.1.1 hq.2.1.2
      obtain rfl : x = y := eq.1
      obtain rfl : i = k := by omega
      obtain rfl : l = r := by omega
      rfl
  rw [count, card_range] at bound
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right (show 3 * B < m by omega)
    (by positivity))) bound
