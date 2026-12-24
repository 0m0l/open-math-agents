import OMAReductions.R_oeis_a003075_R2

theorem a003075_minSize_le_of_exists {n s : ℕ} (h : ∃ L : List (Fin n × Fin n), OMA.S_oeis_a003075.IsSortingNetwork L ∧ L.length = s) : OMA.S_oeis_a003075.minSize n ≤ s := by
  unfold OMA.S_oeis_a003075.minSize
  exact Nat.sInf_le h

theorem a003075_comparator_map {n : ℕ} (f : ℕ → ℕ) (hf : Monotone f) (c : Fin n × Fin n) (v : Fin n → ℕ) : f ∘ OMA.S_oeis_a003075.comparator c v = OMA.S_oeis_a003075.comparator c (f ∘ v) := by
  funext k
  simp only [Function.comp_apply, OMA.S_oeis_a003075.comparator]
  split_ifs
  · exact hf.map_min
  · exact hf.map_max
  · rfl

theorem a003075_run_map {n : ℕ} (f : ℕ → ℕ) (hf : Monotone f) (L : List (Fin n × Fin n)) (v : Fin n → ℕ) : f ∘ OMA.S_oeis_a003075.run L v = OMA.S_oeis_a003075.run L (f ∘ v) := by
  induction L generalizing v with
  | nil => rfl
  | cons c L ih =>
    show f ∘ OMA.S_oeis_a003075.run L (OMA.S_oeis_a003075.comparator c v) = OMA.S_oeis_a003075.run L (OMA.S_oeis_a003075.comparator c (f ∘ v))
    rw [ih, a003075_comparator_map f hf]

theorem a003075_zero_one {n : ℕ} (L : List (Fin n × Fin n)) (h : ∀ u : Fin n → ℕ, (∀ k, u k ≤ 1) → Monotone (OMA.S_oeis_a003075.run L u)) (v : Fin n → ℕ) : Monotone (OMA.S_oeis_a003075.run L v) := by
  intro i j hij
  by_contra hlt
  have hf : Monotone (fun x : ℕ => if OMA.S_oeis_a003075.run L v i ≤ x then (1 : ℕ) else 0) := by
    intro a b hab
    dsimp only
    split_ifs <;> omega
  have hu : ∀ k, ((fun x : ℕ => if OMA.S_oeis_a003075.run L v i ≤ x then (1 : ℕ) else 0) ∘ v) k ≤ 1 := by
    intro k
    simp only [Function.comp_apply]
    split_ifs <;> omega
  have hm := h _ hu hij
  rw [← a003075_run_map _ hf] at hm
  simp only [Function.comp_apply] at hm
  split_ifs at hm <;> omega

theorem a003075_bit_land (a b m : ℕ) : (if (a &&& b).testBit m then (1 : ℕ) else 0) = min (if a.testBit m then (1 : ℕ) else 0) (if b.testBit m then (1 : ℕ) else 0) := by
  cases ha : a.testBit m <;> cases hb : b.testBit m <;> simp [ha, hb] <;> decide

theorem a003075_bit_lor (a b m : ℕ) : (if (a ||| b).testBit m then (1 : ℕ) else 0) = max (if a.testBit m then (1 : ℕ) else 0) (if b.testBit m then (1 : ℕ) else 0) := by
  cases ha : a.testBit m <;> cases hb : b.testBit m <;> simp [ha, hb] <;> decide

theorem a003075_bit_run {n : ℕ} (m : ℕ) (B : Fin n × Fin n → (Fin n → ℕ) → (Fin n → ℕ)) (hB : ∀ c w k, B c w k = if k = c.1 then w c.1 &&& w c.2 else if k = c.2 then w c.1 ||| w c.2 else w k) (L : List (Fin n × Fin n)) (w : Fin n → ℕ) : (fun x : ℕ => if x.testBit m then (1 : ℕ) else 0) ∘ L.foldl (fun w c => B c w) w = OMA.S_oeis_a003075.run L ((fun x : ℕ => if x.testBit m then (1 : ℕ) else 0) ∘ w) := by
  induction L generalizing w with
  | nil => rfl
  | cons c L ih =>
    show (fun x : ℕ => if x.testBit m then (1 : ℕ) else 0) ∘ L.foldl (fun w c => B c w) (B c w) = OMA.S_oeis_a003075.run L (OMA.S_oeis_a003075.comparator c ((fun x : ℕ => if x.testBit m then (1 : ℕ) else 0) ∘ w))
    rw [ih]
    congr 1
    funext k
    simp only [Function.comp_apply, hB, OMA.S_oeis_a003075.comparator]
    by_cases h1 : k = c.1
    · simp only [if_pos h1]
      exact a003075_bit_land _ _ _
    · by_cases h2 : k = c.2
      · simp only [if_neg h1, if_pos h2]
        exact a003075_bit_lor _ _ _
      · simp only [if_neg h1, if_neg h2]

theorem a003075_bits_suffice {n : ℕ} (L : List (Fin n × Fin n)) (W : Fin n → ℕ) (B : Fin n × Fin n → (Fin n → ℕ) → (Fin n → ℕ)) (hB : ∀ c w k, B c w k = if k = c.1 then w c.1 &&& w c.2 else if k = c.2 then w c.1 ||| w c.2 else w k) (hW : ∀ u : Fin n → ℕ, (∀ k, u k ≤ 1) → ∃ m, ∀ k, (if (W k).testBit m then (1 : ℕ) else 0) = u k) (hS : ∀ i j : Fin n, i ≤ j → (L.foldl (fun w c => B c w) W i &&& L.foldl (fun w c => B c w) W j) = L.foldl (fun w c => B c w) W i) (u : Fin n → ℕ) (hu : ∀ k, u k ≤ 1) : Monotone (OMA.S_oeis_a003075.run L u) := by
  obtain ⟨m, hm⟩ := hW u hu
  have hu' : u = (fun x : ℕ => if x.testBit m then (1 : ℕ) else 0) ∘ W := by
    funext k
    exact (hm k).symm
  rw [hu', ← a003075_bit_run m B hB L W]
  intro i j hij
  simp only [Function.comp_apply]
  rw [← hS i j hij, a003075_bit_land]
  exact min_le_right _ _

theorem a003075_tor (x y i : ℕ) : (x ||| y).testBit i = (x.testBit i || y.testBit i) := by
  first
  | exact Nat.testBit_or x y i
  | exact Nat.testBit_lor x y i
  | simp

theorem a003075_tshl (x i j : ℕ) : (x <<< i).testBit j = (decide (j ≥ i) && x.testBit (j - i)) := by
  first
  | exact Nat.testBit_shiftLeft x
  | simp [Nat.testBit_shiftLeft]
  | simp

theorem a003075_tpm (n i : ℕ) : (2 ^ n - 1).testBit i = decide (i < n) := by
  first
  | exact Nat.testBit_two_pow_sub_one n i
  | simp

theorem a003075_Q_high (Q : ℕ → ℕ → ℕ) (hQ0 : ∀ k, Q k 0 = 0) (hQS : ∀ k n, Q k (n + 1) = Q k n ||| ((Q k n ||| (if n = k then 2 ^ 2 ^ n - 1 else 0)) <<< 2 ^ n)) : ∀ n k j, 2 ^ n ≤ j → (Q k n).testBit j = false := by
  intro n
  induction n with
  | zero =>
    intro k j _
    rw [hQ0]
    simp
  | succ n ih =>
    intro k j hj
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    rw [hpow] at hj
    have h1 : 2 ^ n ≤ j := by omega
    have h2 : 2 ^ n ≤ j - 2 ^ n := by omega
    rw [hQS, a003075_tor, a003075_tshl, a003075_tor, ih k j h1, ih k (j - 2 ^ n) h2]
    by_cases hk : n = k
    · have h3 : ¬ (j - 2 ^ n < 2 ^ n) := by omega
      rw [if_pos hk, a003075_tpm, decide_eq_false h3]
      simp
    · rw [if_neg hk]
      simp

theorem a003075_Q_bits (Q : ℕ → ℕ → ℕ) (hQ0 : ∀ k, Q k 0 = 0) (hQS : ∀ k n, Q k (n + 1) = Q k n ||| ((Q k n ||| (if n = k then 2 ^ 2 ^ n - 1 else 0)) <<< 2 ^ n)) : ∀ n, ∀ u : ℕ → ℕ, (∀ k, u k ≤ 1) → ∃ m < 2 ^ n, ∀ k, (Q k n).testBit m = (decide (k < n) && decide (u k = 1)) := by
  intro n
  induction n with
  | zero =>
    intro u _
    refine ⟨0, by norm_num, fun k => ?_⟩
    rw [hQ0]
    simp
  | succ n ih =>
    intro u hu
    obtain ⟨m, hm, hmQ⟩ := ih u hu
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n
    by_cases hun : u n = 1
    · refine ⟨m + 2 ^ n, by rw [hpow]; omega, fun k => ?_⟩
      have hA : (Q k n).testBit (m + 2 ^ n) = false := a003075_Q_high Q hQ0 hQS n k (m + 2 ^ n) (by omega)
      rw [hQS, a003075_tor, a003075_tshl, a003075_tor, hA, Nat.add_sub_cancel, hmQ]
      have hge : decide (m + 2 ^ n ≥ 2 ^ n) = true := decide_eq_true (by omega)
      rw [hge]
      by_cases hk : n = k
      · rw [if_pos hk, a003075_tpm, decide_eq_true hm]
        subst hk
        simp [hun]
      · rw [if_neg hk]
        by_cases h : k < n
        · have h' : k < n + 1 := by omega
          have h'' : k ≤ n := by omega
          simp [h, h', h'']
        · have h' : ¬ k < n + 1 := by omega
          have h'' : ¬ k ≤ n := by omega
          simp [h, h', h'']
    · have hu0 : u n = 0 := by
        have := hu n
        omega
      refine ⟨m, by rw [hpow]; omega, fun k => ?_⟩
      rw [hQS, a003075_tor, a003075_tshl, hmQ]
      have hlt : decide (m ≥ 2 ^ n) = false := decide_eq_false (by omega)
      rw [hlt]
      by_cases h : k < n
      · have h' : k < n + 1 := by omega
        have h'' : k ≤ n := by omega
        simp [h, h', h'']
      · by_cases hk : k = n
        · rw [hk]
          simp [hu0]
        · have h' : ¬ k < n + 1 := by omega
          have h'' : ¬ k ≤ n := by omega
          simp [h, h', h'']

theorem a003075_hW2 (Q : ℕ → ℕ → ℕ) (hQ0 : ∀ k, Q k 0 = 0) (hQS : ∀ k n, Q k (n + 1) = Q k n ||| ((Q k n ||| (if n = k then 2 ^ 2 ^ n - 1 else 0)) <<< 2 ^ n)) (u : Fin 13 → ℕ) (hu : ∀ k, u k ≤ 1) : ∃ m, ∀ k : Fin 13, (if (Q k.val 13).testBit m then (1 : ℕ) else 0) = u k := by
  obtain ⟨m, -, hm⟩ := a003075_Q_bits Q hQ0 hQS 13 (fun k => if h : k < 13 then u ⟨k, h⟩ else 0)
    (fun k => by
      show (if h : k < 13 then u ⟨k, h⟩ else 0) ≤ 1
      split_ifs <;> first | exact hu _ | omega)
  refine ⟨m, fun k => ?_⟩
  rw [hm k.val]
  have hk : k.val < 13 := k.isLt
  have h4 := hu k
  by_cases h6 : u k = 1
  · simp [hk, h6]
  · have h0 : u k = 0 := by omega
    simp [hk, h0]

theorem a003075_exists13 : ∃ L : List (Fin 13 × Fin 13), OMA.S_oeis_a003075.IsSortingNetwork L ∧ L.length = 45 := by
  refine ⟨[(0,12),(1,10),(2,9),(3,7),(5,11),(6,8),
    (1,6),(2,3),(4,11),(7,9),(8,10),
    (0,4),(1,2),(3,6),(7,8),(9,10),(11,12),
    (4,6),(5,9),(8,11),(10,12),
    (0,5),(3,8),(4,7),(6,11),(9,10),
    (0,1),(2,5),(6,9),(7,8),(10,11),
    (1,3),(2,4),(5,6),(9,10),
    (1,2),(3,4),(5,7),(6,8),
    (2,3),(4,5),(6,7),(8,9),
    (3,4),(5,6)], ?_, rfl⟩
  unfold OMA.S_oeis_a003075.IsSortingNetwork
  refine ⟨by decide +kernel, ?_⟩
  intro v
  apply a003075_zero_one
  intro u hu
  exact a003075_bits_suffice _
    (fun k : Fin 13 => (fun (k n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0 (fun t q => q ||| ((q ||| (if t = k then 2 ^ 2 ^ t - 1 else 0)) <<< 2 ^ t)) n) k.val 13)
    (fun c w k => if k = c.1 then w c.1 &&& w c.2 else if k = c.2 then w c.1 ||| w c.2 else w k)
    (fun _ _ _ => rfl)
    (fun u' hu' => a003075_hW2 (fun (k n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0 (fun t q => q ||| ((q ||| (if t = k then 2 ^ 2 ^ t - 1 else 0)) <<< 2 ^ t)) n) (fun _ => rfl) (fun _ _ => rfl) u' hu')
    (by decide +kernel) u hu

theorem a003075_hW14 (Q : ℕ → ℕ → ℕ) (hQ0 : ∀ k, Q k 0 = 0) (hQS : ∀ k n, Q k (n + 1) = Q k n ||| ((Q k n ||| (if n = k then 2 ^ 2 ^ n - 1 else 0)) <<< 2 ^ n)) (u : Fin 14 → ℕ) (hu : ∀ k, u k ≤ 1) : ∃ m, ∀ k : Fin 14, (if (Q k.val 14).testBit m then (1 : ℕ) else 0) = u k := by
  obtain ⟨m, -, hm⟩ := a003075_Q_bits Q hQ0 hQS 14 (fun k => if h : k < 14 then u ⟨k, h⟩ else 0)
    (fun k => by
      show (if h : k < 14 then u ⟨k, h⟩ else 0) ≤ 1
      split_ifs <;> first | exact hu _ | omega)
  refine ⟨m, fun k => ?_⟩
  rw [hm k.val]
  have hk : k.val < 14 := k.isLt
  have h4 := hu k
  by_cases h6 : u k = 1
  · simp [hk, h6]
  · have h0 : u k = 0 := by omega
    simp [hk, h0]

theorem a003075_exists14 : ∃ L : List (Fin 14 × Fin 14), OMA.S_oeis_a003075.IsSortingNetwork L ∧ L.length = 51 := by
  refine ⟨[(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),
    (0,2),(1,3),(4,8),(5,9),(10,12),(11,13),
    (0,4),(1,2),(3,7),(5,8),(6,10),(9,13),(11,12),
    (0,6),(1,5),(3,9),(4,10),(7,13),(8,12),
    (2,10),(3,11),(4,6),(7,9),
    (1,3),(2,8),(5,11),(6,7),(10,12),
    (1,4),(2,6),(3,5),(7,11),(8,10),(9,12),
    (2,4),(3,6),(5,8),(7,10),(9,11),
    (3,4),(5,6),(7,8),(9,10),
    (6,7)], ?_, rfl⟩
  unfold OMA.S_oeis_a003075.IsSortingNetwork
  refine ⟨by decide +kernel, ?_⟩
  intro v
  apply a003075_zero_one
  intro u hu
  exact a003075_bits_suffice _
    (fun k : Fin 14 => (fun (k n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0 (fun t q => q ||| ((q ||| (if t = k then 2 ^ 2 ^ t - 1 else 0)) <<< 2 ^ t)) n) k.val 14)
    (fun c w k => if k = c.1 then w c.1 &&& w c.2 else if k = c.2 then w c.1 ||| w c.2 else w k)
    (fun _ _ _ => rfl)
    (fun u' hu' => a003075_hW14 (fun (k n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0 (fun t q => q ||| ((q ||| (if t = k then 2 ^ 2 ^ t - 1 else 0)) <<< 2 ^ t)) n) (fun _ => rfl) (fun _ _ => rfl) u' hu')
    (by decide +kernel) u hu

theorem a003075_hW15 (Q : ℕ → ℕ → ℕ) (hQ0 : ∀ k, Q k 0 = 0) (hQS : ∀ k n, Q k (n + 1) = Q k n ||| ((Q k n ||| (if n = k then 2 ^ 2 ^ n - 1 else 0)) <<< 2 ^ n)) (u : Fin 15 → ℕ) (hu : ∀ k, u k ≤ 1) : ∃ m, ∀ k : Fin 15, (if (Q k.val 15).testBit m then (1 : ℕ) else 0) = u k := by
  obtain ⟨m, -, hm⟩ := a003075_Q_bits Q hQ0 hQS 15 (fun k => if h : k < 15 then u ⟨k, h⟩ else 0)
      (fun k => by
        show (if h : k < 15 then u ⟨k, h⟩ else 0) ≤ 1
        split_ifs <;> first | exact hu _ | omega)
  refine ⟨m, fun k => ?_⟩
  rw [hm k.val]
  have hk : k.val < 15 := k.isLt
  have h4 := hu k
  by_cases h6 : u k = 1
  · simp [hk, h6]
  · have h0 : u k = 0 := by omega
    simp [hk, h0]

theorem a003075_exists15 : ∃ L : List (Fin 15 × Fin 15), OMA.S_oeis_a003075.IsSortingNetwork L ∧ L.length = 56 := by
  refine ⟨[(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),
    (0,2),(1,3),(4,6),(5,7),(8,10),(9,11),(12,14),
    (0,4),(1,5),(2,6),(3,7),(8,12),(9,13),(10,14),
    (0,8),(1,9),(2,10),(3,11),(4,12),(5,13),(6,14),
    (5,10),(6,9),(3,12),(13,14),(7,11),(1,2),(4,8),
    (1,4),(7,13),(2,8),(11,14),(5,6),(9,10),
    (2,4),(11,13),(3,8),(7,12),
    (6,8),(10,12),(3,5),(7,9),
    (3,4),(5,6),(7,8),(9,10),(11,12),
    (6,7),(8,9)], ?_, rfl⟩
  unfold OMA.S_oeis_a003075.IsSortingNetwork
  refine ⟨by decide +kernel, ?_⟩
  intro v
  apply a003075_zero_one
  intro u hu
  exact a003075_bits_suffice _
    (fun k : Fin 15 => (fun (k n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0 (fun t q => q ||| ((q ||| (if t = k then 2 ^ 2 ^ t - 1 else 0)) <<< 2 ^ t)) n) k.val 15)
    (fun c w k => if k = c.1 then w c.1 &&& w c.2 else if k = c.2 then w c.1 ||| w c.2 else w k)
    (fun _ _ _ => rfl)
    (fun u' hu' => a003075_hW15 (fun (k n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0 (fun t q => q ||| ((q ||| (if t = k then 2 ^ 2 ^ t - 1 else 0)) <<< 2 ^ t)) n) (fun _ => rfl) (fun _ _ => rfl) u' hu')
    (by decide +kernel) u hu

theorem a003075_hW16 (Q : ℕ → ℕ → ℕ) (hQ0 : ∀ k, Q k 0 = 0) (hQS : ∀ k n, Q k (n + 1) = Q k n ||| ((Q k n ||| (if n = k then 2 ^ 2 ^ n - 1 else 0)) <<< 2 ^ n)) (u : Fin 16 → ℕ) (hu : ∀ k, u k ≤ 1) : ∃ m, ∀ k : Fin 16, (if (Q k.val 16).testBit m then (1 : ℕ) else 0) = u k := by
  obtain ⟨m, -, hm⟩ := a003075_Q_bits Q hQ0 hQS 16 (fun k => if h : k < 16 then u ⟨k, h⟩ else 0)
      (fun k => by
        show (if h : k < 16 then u ⟨k, h⟩ else 0) ≤ 1
        split_ifs <;> first | exact hu _ | omega)
  refine ⟨m, fun k => ?_⟩
  rw [hm k.val]
  have hk : k.val < 16 := k.isLt
  have h4 := hu k
  by_cases h6 : u k = 1
  · simp [hk, h6]
  · have h0 : u k = 0 := by omega
    simp [hk, h0]

theorem a003075_exists16 : ∃ L : List (Fin 16 × Fin 16), OMA.S_oeis_a003075.IsSortingNetwork L ∧ L.length = 60 := by
  refine ⟨[(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(12,13),(14,15),
    (0,2),(1,3),(4,6),(5,7),(8,10),(9,11),(12,14),(13,15),
    (0,4),(1,5),(2,6),(3,7),(8,12),(9,13),(10,14),(11,15),
    (0,8),(1,9),(2,10),(3,11),(4,12),(5,13),(6,14),(7,15),
    (5,10),(6,9),(3,12),(13,14),(7,11),(1,2),(4,8),
    (1,4),(7,13),(2,8),(11,14),(5,6),(9,10),
    (2,4),(11,13),(3,8),(7,12),
    (6,8),(10,12),(3,5),(7,9),
    (3,4),(5,6),(7,8),(9,10),(11,12),
    (6,7),(8,9)], ?_, rfl⟩
  unfold OMA.S_oeis_a003075.IsSortingNetwork
  refine ⟨by decide +kernel, ?_⟩
  intro v
  apply a003075_zero_one
  intro u hu
  exact a003075_bits_suffice _
    (fun k : Fin 16 => (fun (k n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0 (fun t q => q ||| ((q ||| (if t = k then 2 ^ 2 ^ t - 1 else 0)) <<< 2 ^ t)) n) k.val 16)
    (fun c w k => if k = c.1 then w c.1 &&& w c.2 else if k = c.2 then w c.1 ||| w c.2 else w k)
    (fun _ _ _ => rfl)
    (fun u' hu' => a003075_hW16 (fun (k n : ℕ) => Nat.rec (motive := fun _ => ℕ) 0 (fun t q => q ||| ((q ||| (if t = k then 2 ^ 2 ^ t - 1 else 0)) <<< 2 ^ t)) n) (fun _ => rfl) (fun _ _ => rfl) u' hu')
    (by decide +kernel) u hu

theorem OMA.solution : OMA.R_oeis_a003075_R2.H2 := by
  unfold OMA.R_oeis_a003075_R2.H2
  exact ⟨a003075_minSize_le_of_exists a003075_exists13,
    a003075_minSize_le_of_exists a003075_exists14,
    a003075_minSize_le_of_exists a003075_exists15,
    a003075_minSize_le_of_exists a003075_exists16⟩
