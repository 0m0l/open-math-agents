import OMAStatements.S_mo_331116

namespace OMA.S_mo_331116.Aux
open Finset OMA.S_mo_331116

variable {n m : ℕ}

def sw (a : Coloring n m) (j k : Fin n) : Coloring n m := fun x => a (Equiv.swap j k x)

lemma sw_sw (a : Coloring n m) (j k : Fin n) : sw (sw a j k) j k = a := by
  funext x; simp [sw, Equiv.swap_apply_self]

@[simp] lemma sw_j (a : Coloring n m) (j k : Fin n) : sw a j k j = a k := by
  simp [sw]

@[simp] lemma sw_k (a : Coloring n m) (j k : Fin n) : sw a j k k = a j := by
  simp [sw]

def X (A B : Finset (Coloring n m)) : ℕ :=
  ∑ a ∈ A, ∑ j, ∑ k, if a j ≠ a k ∧ sw a j k ∈ B then 1 else 0

def E (W : Finset (Coloring n m)) : ℕ := X W W

lemma inv_sum {α : Type*} [DecidableEq α] (σ : α → α) (hσ : ∀ x, σ (σ x) = x)
    (A B : Finset α) (f : α → ℕ) :
    ∑ a ∈ A, (if σ a ∈ B then f (σ a) else 0) = ∑ b ∈ B, (if σ b ∈ A then f b else 0) := by
  rw [← sum_filter, ← sum_filter]
  apply sum_nbij' σ σ
  · intro a ha
    simp only [mem_filter] at ha ⊢
    exact ⟨ha.2, by rw [hσ]; exact ha.1⟩
  · intro a ha
    simp only [mem_filter] at ha ⊢
    exact ⟨ha.2, by rw [hσ]; exact ha.1⟩
  · intro a _; exact hσ a
  · intro a _; exact hσ a
  · intro a _; rfl

lemma comm3 {α : Type*} (A : Finset α) (F : α → Fin n → Fin n → ℕ) :
    (∑ a ∈ A, ∑ j, ∑ k, F a j k) = ∑ j, ∑ k, ∑ a ∈ A, F a j k := by
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => Finset.sum_comm

lemma X_symm (A B : Finset (Coloring n m)) : X A B = X B A := by
  unfold X
  rw [comm3, comm3]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  have := inv_sum (fun a => sw a j k) (fun a => sw_sw a j k) A B
    (fun b => if b k ≠ b j then 1 else 0)
  simp only [sw_j, sw_k] at this
  convert this using 2 with a _ b _
  · by_cases h1 : a j = a k <;> by_cases h2 : sw a j k ∈ B <;> simp [h1, h2]
  · by_cases h1 : b j = b k <;> by_cases h2 : sw b j k ∈ A <;> simp [h1, h2] <;> exact fun h => h1 h.symm

lemma X_split (A W : Finset (Coloring n m)) (i : Fin n) (c : Fin m) :
    X A W = X A (yes W i c) + X A (no W i c) := by
  unfold X
  rw [← sum_add_distrib]; apply sum_congr rfl; intro a _
  rw [← sum_add_distrib]; apply sum_congr rfl; intro j _
  rw [← sum_add_distrib]; apply sum_congr rfl; intro k _
  simp only [yes, no, mem_filter]
  by_cases h1 : a j = a k <;> by_cases h2 : sw a j k ∈ W <;>
    by_cases h3 : sw a j k i = c <;> simp [h1, h2, h3]

lemma X_split_left (W B : Finset (Coloring n m)) (i : Fin n) (c : Fin m) :
    X W B = X (yes W i c) B + X (no W i c) B := by
  unfold X yes no
  exact (sum_filter_add_sum_filter_not W _ _).symm

lemma cnt_eq {s : ℕ} {a : Coloring n m} (ha : a ∈ worlds n m s) (c : Fin m) :
    (∑ k, if a k = c then 1 else 0) = s := by
  simp only [worlds, mem_filter] at ha
  rw [sum_boole]; simpa using ha.2 c

lemma cnt_ne {s : ℕ} {a : Coloring n m} (ha : a ∈ worlds n m s) (c : Fin m) :
    (∑ k, if a k ≠ c then 1 else 0) = n - s := by
  have h := cnt_eq ha c
  have h2 : (∑ k : Fin n, ((if a k ≠ c then 1 else 0) + (if a k = c then 1 else 0))) = n := by
    rw [show (∑ k : Fin n, ((if a k ≠ c then 1 else 0) + (if a k = c then 1 else 0))) =
      ∑ k : Fin n, 1 from sum_congr rfl fun k _ => by by_cases hk : a k = c <;> simp [hk]]
    simp
  rw [sum_add_distrib, h] at h2
  omega

lemma bound_yes {s : ℕ} (W : Finset (Coloring n m)) (i : Fin n) (c : Fin m)
    {a : Coloring n m} (ha : a ∈ worlds n m s) (hac : a i = c) :
    (∑ j, ∑ k, if a j ≠ a k ∧ sw a j k ∈ no W i c then 1 else 0) ≤ 2 * (n - s) := by
  calc (∑ j, ∑ k, if a j ≠ a k ∧ sw a j k ∈ no W i c then 1 else 0)
      ≤ ∑ j, ∑ k, ((if j = i then (if a k ≠ c then 1 else 0) else 0) +
          (if k = i then (if a j ≠ c then 1 else 0) else 0)) := by
        apply sum_le_sum; intro j _; apply sum_le_sum; intro k _
        by_cases h : a j ≠ a k ∧ sw a j k ∈ no W i c
        · rw [if_pos h]
          have h2 := (mem_filter.1 h.2).2
          simp only [sw] at h2
          by_cases hj : j = i
          · subst hj; simp at h2; simp [h2]
          · by_cases hk : k = i
            · subst hk; simp at h2; simp [h2]
            · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hj) (Ne.symm hk)] at h2
              exact absurd hac h2
        · rw [if_neg h]; exact Nat.zero_le _
    _ = 2 * (n - s) := by
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]
        rw [Finset.sum_comm]
        simp only [sum_ite_eq', mem_univ, if_true]
        rw [cnt_ne ha]; ring

lemma bound_no {s : ℕ} (W : Finset (Coloring n m)) (i : Fin n) (c : Fin m)
    {a : Coloring n m} (ha : a ∈ worlds n m s) (hac : a i ≠ c) :
    (∑ j, ∑ k, if a j ≠ a k ∧ sw a j k ∈ yes W i c then 1 else 0) ≤ 2 * s := by
  calc (∑ j, ∑ k, if a j ≠ a k ∧ sw a j k ∈ yes W i c then 1 else 0)
      ≤ ∑ j, ∑ k, ((if j = i then (if a k = c then 1 else 0) else 0) +
          (if k = i then (if a j = c then 1 else 0) else 0)) := by
        apply sum_le_sum; intro j _; apply sum_le_sum; intro k _
        by_cases h : a j ≠ a k ∧ sw a j k ∈ yes W i c
        · rw [if_pos h]
          have h2 := (mem_filter.1 h.2).2
          simp only [sw] at h2
          by_cases hj : j = i
          · subst hj; simp at h2; simp [h2]
          · by_cases hk : k = i
            · subst hk; simp at h2; simp [h2]
            · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hj) (Ne.symm hk)] at h2
              exact absurd h2 hac
        · rw [if_neg h]; exact Nat.zero_le _
    _ = 2 * s := by
        simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true]
        rw [Finset.sum_comm]
        simp only [sum_ite_eq', mem_univ, if_true]
        rw [cnt_eq ha]; ring

lemma E_split {s : ℕ} (hn : n = m * s) (hm : 1 ≤ m) (W : Finset (Coloring n m))
    (hW : W ⊆ worlds n m s) (i : Fin n) (c : Fin m) :
    m * E W ≤ m * E (yes W i c) + m * E (no W i c) + 4 * (n - s) * W.card := by
  have hE : E W = E (yes W i c) + E (no W i c) + X (yes W i c) (no W i c)
      + X (no W i c) (yes W i c) := by
    unfold E
    rw [X_split W W i c, X_split_left W (yes W i c) i c, X_split_left W (no W i c) i c]
    ring
  have hsym := X_symm (no W i c) (yes W i c)
  have h1 : X (yes W i c) (no W i c) ≤ 2 * (n - s) * (yes W i c).card := by
    unfold X
    calc _ ≤ ∑ a ∈ yes W i c, 2 * (n - s) := by
          apply sum_le_sum; intro a ha
          have ha' := mem_filter.1 ha
          exact bound_yes W i c (hW ha'.1) ha'.2
      _ = _ := by rw [sum_const, smul_eq_mul]; ring
  have h2 : X (no W i c) (yes W i c) ≤ 2 * s * (no W i c).card := by
    unfold X
    calc _ ≤ ∑ a ∈ no W i c, 2 * s := by
          apply sum_le_sum; intro a ha
          have ha' := mem_filter.1 ha
          exact bound_no W i c (hW ha'.1) ha'.2
      _ = _ := by rw [sum_const, smul_eq_mul]; ring
  have hcard : (yes W i c).card + (no W i c).card = W.card :=
    card_filter_add_card_filter_not _
  have hns : n - s = (m - 1) * s := by rw [hn, Nat.sub_one_mul]
  have h3 : (m - 1) * X (yes W i c) (no W i c) ≤ 2 * (n - s) * (no W i c).card := by
    rw [hsym] at h2
    calc (m - 1) * X (yes W i c) (no W i c) ≤ (m - 1) * (2 * s * (no W i c).card) :=
          Nat.mul_le_mul_left _ h2
      _ = _ := by rw [hns]; ring
  have hmX : m * X (yes W i c) (no W i c) = X (yes W i c) (no W i c)
      + (m - 1) * X (yes W i c) (no W i c) := by
    have := Nat.sub_one_mul m (X (yes W i c) (no W i c))
    have : X (yes W i c) (no W i c) ≤ m * X (yes W i c) (no W i c) := Nat.le_mul_of_pos_left _ hm
    omega
  rw [hE, hsym, ← hcard]
  nlinarith

lemma leaf_unc {s : ℕ} (L : Finset (Coloring n m)) (hL : L ⊆ worlds n m s) :
    E L ≤ ∑ a ∈ L, (n - s) * (uncertain L).card := by
  unfold E X
  apply sum_le_sum; intro a ha
  calc (∑ j, ∑ k, if a j ≠ a k ∧ sw a j k ∈ L then 1 else 0)
      ≤ ∑ j, if j ∈ uncertain L then (∑ k, if a k ≠ a j then 1 else 0) else 0 := by
        apply sum_le_sum; intro j _
        by_cases hj : j ∈ uncertain L
        · rw [if_pos hj]; apply sum_le_sum; intro k _
          by_cases h : a j ≠ a k ∧ sw a j k ∈ L
          · rw [if_pos h, if_pos (Ne.symm h.1)]
          · rw [if_neg h]; exact Nat.zero_le _
        · rw [if_neg hj]
          apply le_of_eq; apply sum_eq_zero; intro k _
          rw [if_neg]
          rintro ⟨h1, h2⟩
          apply hj
          simp only [uncertain, mem_filter, mem_univ, true_and]
          exact ⟨a, ha, sw a j k, h2, by simpa using h1⟩
    _ = ∑ j, if j ∈ uncertain L then (n - s) else 0 := by
        apply sum_congr rfl; intro j _
        rw [cnt_ne (hL ha)]
    _ = (n - s) * (uncertain L).card := by
        rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_comm]

lemma Q_eq {s : ℕ} {a : Coloring n m} (ha : a ∈ worlds n m s) (x : Coloring n m) :
    (∑ j, ∑ k, if a j ≠ a k ∧ x j ≠ a j then 1 else 0) = (n - s) * mistakes a x := by
  calc (∑ j, ∑ k, if a j ≠ a k ∧ x j ≠ a j then 1 else 0)
      = ∑ j, if x j ≠ a j then (∑ k, if a k ≠ a j then 1 else 0) else 0 := by
        apply sum_congr rfl; intro j _
        by_cases hj : x j ≠ a j
        · rw [if_pos hj]; apply sum_congr rfl; intro k _
          by_cases h : a j = a k <;> simp [h, hj] <;> exact fun h' => h h'.symm
        · rw [if_neg hj]; apply sum_eq_zero; intro k _; simp [hj]
    _ = ∑ j, if x j ≠ a j then (n - s) else 0 := by
        apply sum_congr rfl; intro j _
        rw [cnt_ne ha]
    _ = (n - s) * mistakes a x := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]; rfl

lemma leaf_wrong {s : ℕ} (L : Finset (Coloring n m)) (hL : L ⊆ worlds n m s)
    (x : Coloring n m) :
    E L ≤ ∑ a ∈ L, 2 * (n - s) * mistakes a x := by
  unfold E X
  have hA : (∑ a ∈ L, ∑ j, ∑ k, if a j ≠ a k ∧ x j ≠ a j then 1 else 0)
      = ∑ a ∈ L, (n - s) * mistakes a x :=
    sum_congr rfl fun a ha => Q_eq (hL ha) x
  calc (∑ a ∈ L, ∑ j, ∑ k, if a j ≠ a k ∧ sw a j k ∈ L then 1 else 0)
      ≤ ∑ a ∈ L, ∑ j, ∑ k, ((if a j ≠ a k ∧ x j ≠ a j then 1 else 0) +
          (if sw a j k ∈ L then
            (if sw a j k k ≠ sw a j k j ∧ x j ≠ sw a j k j then 1 else 0) else 0)) := by
        apply sum_le_sum; intro a _; apply sum_le_sum; intro j _; apply sum_le_sum; intro k _
        by_cases h : a j ≠ a k ∧ sw a j k ∈ L
        · rw [if_pos h, if_pos h.2]
          simp only [sw_j, sw_k]
          by_cases hx : x j = a j
          · rw [if_neg (by tauto), if_pos ⟨h.1, by rw [hx]; exact h.1⟩]
          · rw [if_pos ⟨h.1, hx⟩]; omega
        · rw [if_neg h]; exact Nat.zero_le _
    _ = (∑ a ∈ L, ∑ j, ∑ k, if a j ≠ a k ∧ x j ≠ a j then 1 else 0) +
        ∑ j, ∑ k, ∑ a ∈ L, (if sw a j k ∈ L then
            (if sw a j k k ≠ sw a j k j ∧ x j ≠ sw a j k j then 1 else 0) else 0) := by
        rw [← comm3]
        simp only [← sum_add_distrib]
    _ = (∑ a ∈ L, ∑ j, ∑ k, if a j ≠ a k ∧ x j ≠ a j then 1 else 0) +
        ∑ j, ∑ k, ∑ b ∈ L, (if sw b j k ∈ L then
            (if b k ≠ b j ∧ x j ≠ b j then 1 else 0) else 0) := by
        congr 1
        apply sum_congr rfl; intro j _; apply sum_congr rfl; intro k _
        exact inv_sum (fun a => sw a j k) (fun a => sw_sw a j k) L L
          (fun b => if b k ≠ b j ∧ x j ≠ b j then 1 else 0)
    _ ≤ (∑ a ∈ L, ∑ j, ∑ k, if a j ≠ a k ∧ x j ≠ a j then 1 else 0) +
        ∑ j, ∑ k, ∑ b ∈ L, (if b j ≠ b k ∧ x j ≠ b j then 1 else 0) := by
        gcongr with j _ k _ b _
        by_cases h1 : sw b j k ∈ L
        · rw [if_pos h1]
          have := @ne_comm _ (b j) (b k)
          split_ifs <;> first | omega | (exfalso; tauto)
        · rw [if_neg h1]; exact Nat.zero_le _
    _ = ∑ a ∈ L, 2 * (n - s) * mistakes a x := by
        rw [← comm3, hA, ← sum_add_distrib]
        apply sum_congr rfl; intro a _; ring

lemma tree_bound {s : ℕ} (hn : n = m * s) (hm : 1 ≤ m)
    (ψ : Finset (Coloring n m) → Coloring n m → Coloring n m → ℕ)
    (hleaf : ∀ L ⊆ worlds n m s, ∀ x, E L ≤ ∑ a ∈ L, ψ L x a) :
    ∀ {q} (T : Strategy n m q) (W : Finset (Coloring n m)) (g : List Bool → Coloring n m),
      W ⊆ worlds n m s →
      m * E W ≤ m * ∑ a ∈ W, ψ (remaining T W a) (g (history T a)) a + 4 * q * (n - s) * W.card := by
  intro q T
  induction T with
  | stop =>
    intro W g hW
    simp only [remaining, history]
    have := hleaf W hW (g [])
    nlinarith
  | @ask q i c hit miss ih1 ih2 =>
    intro W g hW
    have hY : yes W i c ⊆ worlds n m s := (filter_subset _ _).trans hW
    have hZ : no W i c ⊆ worlds n m s := (filter_subset _ _).trans hW
    have e1 := ih1 (yes W i c) (fun l => g (true :: l)) hY
    have e2 := ih2 (no W i c) (fun l => g (false :: l)) hZ
    have hs := E_split hn hm W hW i c
    have hsum : (∑ a ∈ W, ψ (remaining (Strategy.ask i c hit miss) W a)
        (g (history (Strategy.ask i c hit miss) a)) a) =
        (∑ a ∈ yes W i c, ψ (remaining hit (yes W i c) a) (g (true :: history hit a)) a) +
        (∑ a ∈ no W i c, ψ (remaining miss (no W i c) a) (g (false :: history miss a)) a) := by
      rw [← sum_filter_add_sum_filter_not W (fun a => a i = c)]
      congr 1
      · apply sum_congr rfl; intro a ha
        have := (mem_filter.1 ha).2
        simp only [remaining, history, if_pos this]
      · apply sum_congr rfl; intro a ha
        have := (mem_filter.1 ha).2
        simp only [remaining, history, if_neg this]
    have hcard : (yes W i c).card + (no W i c).card = W.card :=
      card_filter_add_card_filter_not _
    rw [hsum, ← hcard]
    rw [← hcard] at hs
    push_cast
    nlinarith

lemma sw_world {s : ℕ} {a : Coloring n m} (ha : a ∈ worlds n m s) (j k : Fin n) :
    sw a j k ∈ worlds n m s := by
  simp only [worlds, mem_filter, mem_univ, true_and] at ha ⊢
  intro c
  rw [← ha c]
  apply card_bijective (Equiv.swap j k) (Equiv.swap j k).bijective
  intro x
  rw [mem_filter, mem_filter]
  simp [sw]

lemma E_worlds {s : ℕ} : E (worlds n m s) = (worlds n m s).card * (n * (n - s)) := by
  unfold E X
  rw [← smul_eq_mul, ← sum_const]
  apply sum_congr rfl; intro a ha
  calc (∑ j, ∑ k, if a j ≠ a k ∧ sw a j k ∈ worlds n m s then 1 else 0)
      = ∑ j : Fin n, (n - s) := by
        apply sum_congr rfl; intro j _
        rw [← cnt_ne ha (a j)]
        apply sum_congr rfl; intro k _
        by_cases h : a j = a k
        · simp [h]
        · simp [h, sw_world ha, Ne.symm h]
    _ = n * (n - s) := by simp

lemma worlds_nonempty {m s : ℕ} : (worlds (m * s) m s).Nonempty := by
  refine ⟨fun i => (finProdFinEquiv.symm i).1, ?_⟩
  simp only [worlds, mem_filter, mem_univ, true_and]
  intro c
  have : (univ.filter fun p : Fin m × Fin s => p.1 = c).card = s := by
    rw [show (univ.filter fun p : Fin m × Fin s => p.1 = c) = {c} ×ˢ univ by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]]
    simp
  refine Eq.trans ?_ this
  exact card_bijective _ finProdFinEquiv.symm.bijective (fun x => by simp)

lemma core {n m s q : ℕ} (T : Strategy n m q) (hn : n = m * s) (hm : 2 ≤ m) (hs : 0 < s) :
    (n:ℚ) ≤ expectedUnknown T s + 4*q/m ∧ ∀ g, (n:ℚ) ≤ 2*expectedWrong T s g + 4*q/m := by
  have hne : (worlds n m s).Nonempty := by subst hn; exact worlds_nonempty
  have hN : 0 < (worlds n m s).card := hne.card_pos
  obtain ⟨a0, _⟩ := hne
  have ht : 0 < n - s := by
    have : 2 * s ≤ m * s := Nat.mul_le_mul_right _ hm
    omega
  have hm1 : 1 ≤ m := by omega
  have hEw := E_worlds (n := n) (m := m) (s := s)
  have hmQ : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hNQ : (0:ℚ) < (worlds n m s).card := by exact_mod_cast hN
  constructor
  · have hb := tree_bound hn hm1 (fun L _ _ => (n - s) * (uncertain L).card)
      (fun L hL _ => leaf_unc L hL) T (worlds n m s) (fun _ => a0) subset_rfl
    rw [← mul_sum, hEw] at hb
    have key : m * (worlds n m s).card * n ≤ m * totalUnknown T (worlds n m s)
        + 4 * q * (worlds n m s).card := by
      apply Nat.le_of_mul_le_mul_right _ ht
      unfold totalUnknown
      nlinarith
    have keyQ : (m:ℚ) * (worlds n m s).card * n ≤ m * totalUnknown T (worlds n m s)
        + 4 * q * (worlds n m s).card := by exact_mod_cast key
    unfold expectedUnknown
    rw [div_add_div _ _ hNQ.ne' hmQ.ne', le_div_iff₀ (by positivity)]
    nlinarith
  · intro g
    have hb := tree_bound hn hm1 (fun _ x a => 2 * (n - s) * mistakes a x)
      (fun L hL x => leaf_wrong L hL x) T (worlds n m s) g subset_rfl
    rw [← mul_sum, hEw] at hb
    have key : m * (worlds n m s).card * n ≤ m * (2 * totalWrong T (worlds n m s) g)
        + 4 * q * (worlds n m s).card := by
      apply Nat.le_of_mul_le_mul_right _ ht
      unfold totalWrong
      nlinarith
    have keyQ : (m:ℚ) * (worlds n m s).card * n ≤ m * (2 * totalWrong T (worlds n m s) g)
        + 4 * q * (worlds n m s).card := by exact_mod_cast key
    unfold expectedWrong
    rw [mul_div_assoc', div_add_div _ _ hNQ.ne' hmQ.ne', le_div_iff₀ (by positivity)]
    nlinarith

lemma half {n m s q : ℕ} (T : Strategy n m q) (hn : n = m * s) (hm : 2 ≤ m) (hs : 0 < s)
    (h8 : 8 * q ≤ n * m) :
    (n:ℚ)/2 ≤ expectedUnknown T s ∧ ∀ g, (n:ℚ)/4 ≤ expectedWrong T s g := by
  obtain ⟨h1, h2⟩ := core T hn hm hs
  have hmQ : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have h8Q : (8 * q : ℚ) ≤ n * m := by exact_mod_cast h8
  have : (4 * q : ℚ) / m ≤ n / 2 := by
    rw [div_le_div_iff₀ hmQ (by norm_num)]; nlinarith
  exact ⟨by linarith, fun g => by have := h2 g; linarith⟩

end OMA.S_mo_331116.Aux

open OMA.S_mo_331116 OMA.S_mo_331116.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_331116.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m s q T hn hm hs
    refine ⟨by subst hn; exact worlds_nonempty, core T hn hm hs, fun h8 => half T hn hm hs h8⟩
  · intro n m s q k p T g hn hm hs h8 hp hsum
    constructor
    · calc (n:ℝ)/2 = ∑ i, p i * ((n:ℝ)/2) := by rw [← Finset.sum_mul, hsum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (by have h' := (Rat.cast_le (K := ℝ)).mpr (half (T i) hn hm hs h8).1; push_cast at h'; exact h') (hp i)
    · calc (n:ℝ)/4 = ∑ i, p i * ((n:ℝ)/4) := by rw [← Finset.sum_mul, hsum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (by have h' := (Rat.cast_le (K := ℝ)).mpr ((half (T i) hn hm hs h8).2 (g i)); push_cast at h'; exact h') (hp i)
  · intro n q T
    have h : ∀ x y : Fin 1, x = y := fun x y => Subsingleton.elim x y
    constructor
    · have hU : ∀ W : Finset (Coloring n 1), uncertain W = ∅ := by
        intro W
        apply Finset.filter_false_of_mem
        rintro i - ⟨a, -, b, -, hab⟩
        exact hab (h _ _)
      have : totalUnknown T (worlds n 1 n) = 0 := by
        unfold totalUnknown
        simp [hU]
      unfold expectedUnknown
      rw [this]; simp
    · intro g
      have hM : ∀ a x : Coloring n 1, mistakes a x = 0 := by
        intro a x
        unfold mistakes
        rw [Finset.card_eq_zero]
        apply Finset.filter_false_of_mem
        intro i _ hi
        exact hi (h _ _)
      have : totalWrong T (worlds n 1 n) g = 0 := by
        unfold totalWrong
        simp [hM]
      unfold expectedWrong
      rw [this]; simp
