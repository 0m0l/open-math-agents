import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H1_R1

/-!
# An integer bound for the upper endpoint mean in Erdős 1191

The dyadic decomposition is suggested in the parent reduction by @zxcipo753.
An induction on squared masses handles the cross term without real square roots.
We need only a choice of endpoints for each contributing difference.
-/

open Finset

namespace SidonMean

open scoped Classical

noncomputable def block (A : Set ℕ) (j : ℕ) : Finset ℕ :=
  (Icc 1 (2 ^ j)).filter (· ∈ A)

lemma mem_block {A : Set ℕ} {j x : ℕ} :
    x ∈ block A j ↔ x ∈ A ∧ 1 ≤ x ∧ x ≤ 2 ^ j := by
  simp [block, and_comm]

lemma sq_le {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  Nat.mul_self_le_mul_self_iff.mp (by simpa only [sq] using h)

/-- The two factors of j+1 cancel in the cross term. -/
lemma advance {X Y W j : ℕ} (hx : X ^ 2 ≤ 9 * W * (j + 1))
    (hy : Y ^ 2 * (j + 1) ≤ W) :
    (Y + X) ^ 2 ≤ 9 * W * (j + 2) := by
  have hxy : X * Y ≤ 3 * W := by
    apply sq_le
    calc
      _ = X ^ 2 * Y ^ 2 := mul_pow _ _ _
      _ ≤ (9 * W * (j + 1)) * Y ^ 2 := Nat.mul_le_mul_right _ hx
      _ = 9 * W * (Y ^ 2 * (j + 1)) := by ring
      _ ≤ 9 * W * W := Nat.mul_le_mul_left _ hy
      _ = _ := by ring
  have hy' : Y ^ 2 ≤ W :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos j)) hy
  nlinarith

/-- Absorb the finite initial segment and the zero scale into a uniform constant. -/
lemma profile (A : Set ℕ) (C J : ℕ)
    (h : ∀ j ≥ J, (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ j, (block A j).card ^ 2 * (j + 1) ≤ D * 2 ^ j := by
  refine ⟨2 * C + (2 ^ J) ^ 2 * (J + 1) + 1, by omega, ?_⟩
  intro j
  by_cases hj : J < j
  · have he : (↑(block A j) : Set ℕ) = A ∩ Set.Icc 1 (2 ^ j) := by
      ext x
      simp only [Finset.mem_coe, mem_block, Set.mem_inter_iff, Set.mem_Icc]
    have hh := h j hj.le
    rw [← he, Set.ncard_coe_finset] at hh
    calc
      _ ≤ (block A j).card ^ 2 * (j + j) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2 * C * 2 ^ j := by rw [mul_add, mul_assoc]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have hc : (block A j).card ≤ 2 ^ J := by
      apply le_trans (card_le_card (filter_subset _ (Icc 1 (2 ^ j))))
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) (show j + 1 ≤ J + 1 by omega))
      (le_trans (by exact Nat.le_succ_of_le (Nat.le_add_left _ _))
        (Nat.le_mul_of_pos_right _ (by positivity)))

def wt (N x : ℕ) := Nat.sqrt (N / (x + 1))

/-- Bounding a whole shell costs only one division, at its lower edge. -/
lemma shell {s : Finset ℕ} {r L D N : ℕ} (hr : 0 < r)
    (hmin : ∀ x ∈ s, r ≤ x + 1) (hcard : s.card ^ 2 * L ≤ D * r) :
    (∑ x ∈ s, wt N x) ^ 2 * L ≤ D * N := by
  have hsum : (∑ x ∈ s, wt N x) ≤ s.card * Nat.sqrt (N / r) := by
    simpa only [smul_eq_mul] using sum_le_card_nsmul s (wt N) (Nat.sqrt (N / r))
      (fun x hx => Nat.sqrt_le_sqrt (Nat.div_le_div_left (hmin x hx) hr))
  calc
    _ ≤ (s.card * Nat.sqrt (N / r)) ^ 2 * L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsum 2)
    _ = s.card ^ 2 * L * (Nat.sqrt (N / r) * Nat.sqrt (N / r)) := by ring
    _ ≤ D * r * (N / r) := Nat.mul_le_mul hcard (Nat.sqrt_le _)
    _ = D * (N / r * r) := by ring
    _ ≤ D * N := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

lemma mass {A : Set ℕ} {D : ℕ}
    (hp : ∀ j, (block A j).card ^ 2 * (j + 1) ≤ D * 2 ^ j) (N j : ℕ) :
    (∑ x ∈ block A j, wt N x) ^ 2 ≤ 9 * (2 * D * N) * (j + 1) := by
  induction j with
  | zero =>
    have h := shell (N := N) (by decide : 0 < 2 ^ 0)
      (fun x _ => by simp) (hp 0)
    norm_num at h ⊢
    nlinarith
  | succ j ih =>
    have inc : block A j ⊆ block A (j + 1) := by
      intro x hx
      obtain ⟨ha, hl, hu⟩ := mem_block.mp hx
      exact mem_block.mpr ⟨ha, hl, hu.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    rw [← sum_sdiff inc]
    apply advance ih
    apply shell (r := 2 ^ j) (by positivity)
    · intro x hx
      obtain ⟨h, hn⟩ := mem_sdiff.mp hx
      obtain ⟨ha, hl, _⟩ := mem_block.mp h
      have : ¬ x ≤ 2 ^ j := fun hle => hn (mem_block.mpr ⟨ha, hl, hle⟩)
      omega
    · calc
        _ ≤ (block A (j + 1)).card ^ 2 * (j + 1 + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (card_le_card sdiff_subset) 2) (by omega)
        _ ≤ D * 2 ^ (j + 1) := hp _
        _ = 2 * D * 2 ^ j := by ring

/-- Recover a gap from its two endpoints. Only the forward implication of
the code condition is needed, and entries of zero weight can be discarded. -/
lemma pairs {A : Set ℕ} (ha : ∀ a ∈ A, 1 ≤ a) {b : ℕ → ℕ}
    (hb : ∀ i, 0 < i → ∀ x, b i = x + 1 → x ∈ A ∧ x + i ∈ A)
    {N j : ℕ} (hn : 2 * N ≤ 2 ^ j) :
    (∑ i ∈ Icc 1 N, Nat.sqrt (N / b i)) ≤
      (∑ x ∈ block A j, wt N x) * (block A j).card := by
  let s := (Icc 1 N).filter (fun i => 0 < b i ∧ b i ≤ N)
  let f (i : ℕ) := (b i - 1, b i - 1 + i)
  let g (p : ℕ × ℕ) := wt N p.1
  have inj : Set.InjOn f ↑s := by
    intro i _ k _ he
    simp only [f, Prod.mk.injEq] at he
    omega
  have sub : s.image f ⊆ block A j ×ˢ block A j := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨hi, hpos, hle⟩ := mem_filter.mp hi
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    obtain ⟨hx, hy⟩ := hb i hl (b i - 1) (by omega)
    exact mem_product.mpr ⟨mem_block.mpr ⟨hx, ha _ hx, by dsimp [f]; omega⟩,
      mem_block.mpr ⟨hy, ha _ hy, by dsimp [f]; omega⟩⟩
  calc
    _ = ∑ i ∈ s, Nat.sqrt (N / b i) := by
      symm
      apply sum_filter_of_ne
      intro i _ hi
      constructor
      · by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at hi
      · by_contra! h
        simp [Nat.div_eq_of_lt h] at hi
    _ = ∑ p ∈ s.image f, g p := by
      rw [sum_image inj]
      refine sum_congr rfl fun i hi => ?_
      have h : 0 < b i := (mem_filter.mp hi).2.1
      simp only [g, f, wt, Nat.sub_add_cancel h]
    _ ≤ ∑ p ∈ block A j ×ˢ block A j, g p := sum_le_sum_of_subset sub
    _ = _ := by
      rw [sum_product, sum_mul]
      simp [g, mul_comm]

/-- A selected representation for each nonzero code suffices. -/
theorem upper {A : Set ℕ} (ha : ∀ a ∈ A, 1 ≤ a) {C J : ℕ}
    (h : ∀ j ≥ J, (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j)
    {b : ℕ → ℕ} (hb : ∀ i, 0 < i → ∀ x, b i = x + 1 → x ∈ A ∧ x + i ∈ A) :
    ∃ M : ℕ, ∀ N ≥ 1, ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) ≤ M * N := by
  obtain ⟨D, _, hp⟩ := profile A C J h
  refine ⟨9 * D, ?_⟩
  intro N hn
  let j := Nat.log 2 N + 2
  have lo : 2 * N ≤ 2 ^ j := by
    have h' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    change 2 * N ≤ 2 ^ ((Nat.log 2 N).succ + 1)
    rw [pow_succ]
    omega
  have hi : 2 ^ j ≤ 4 * N := by
    have h' := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    unfold j
    rw [pow_add]
    omega
  apply le_trans (pairs ha hb lo)
  apply sq_le
  rw [mul_pow _ (block A j).card]
  calc
    _ ≤ 9 * (2 * D * N) * (j + 1) * (block A j).card ^ 2 :=
      Nat.mul_le_mul_right _ (mass hp N j)
    _ = 9 * (2 * D * N) * ((block A j).card ^ 2 * (j + 1)) := by ring
    _ ≤ 9 * (2 * D * N) * (D * (4 * N)) :=
      Nat.mul_le_mul_left _ ((hp j).trans (Nat.mul_le_mul_left _ hi))
    _ = 72 * (D * N) ^ 2 := by ring
    _ ≤ 81 * (D * N) ^ 2 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

end SidonMean

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1_H1_R1.H1 := by
  intro A ha _ C J h b hb
  obtain ⟨M, hm⟩ := SidonMean.upper ha h (b := b) (fun i hi x => (hb i hi x).mp)
  exact ⟨M, 1, hm⟩
