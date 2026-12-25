import OMAReductions.R_oeis_a254677_R1_H2_R1

-- Credit: @vavo

-- Counting lemmas adapted from proofs/oeis-a254677.R1.H1.lean by @aaddbda.
-- Replaced the earlier interval check with a new witness for 101.
open Finset OMA.S_oeis_a254677

private def tri (x : ℕ) := x * (x + 1) / 2

private lemma tri_strict : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro x
  unfold tri
  have : (x + 1) * (x + 1 + 1) = x * (x + 1) + 2 * (x + 1) := by ring
  omega

-- Bit i records whether i occurs among the first k triangular numbers.
private def mask : ℕ → ℕ
  | 0 => 0
  | k + 1 => mask k ||| (2 ^ tri k)

private lemma mask_spec (k i : ℕ) :
    (mask k).testBit i = true ↔ ∃ x < k, tri x = i := by
  induction k with
  | zero => simp [mask]
  | succ k ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih]
    constructor
    · rintro (⟨x, hx, he⟩ | he)
      · exact ⟨x, by omega, he⟩
      · exact ⟨k, by omega, he⟩
    · rintro ⟨x, hx, he⟩
      obtain h | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx)
      · exact Or.inl ⟨x, h, he⟩
      · exact Or.inr he

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => total f n + f n

private lemma total_eq (f : ℕ → ℕ) (n : ℕ) :
    total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, sum_range_succ, ih]

private def base (y z : ℕ) := (2 * y) ^ 2 + z * (3 * z - 1) / 2

private def good (bits m u v : ℕ) : Prop :=
  base u v ≤ m ∧ bits.testBit (m - base u v) = true

private instance (bits m u v : ℕ) : Decidable (good bits m u v) := by
  unfold good
  infer_instance

private def countPairs (bits m b c : ℕ) :=
  total (fun u => total (fun v => if good bits m u v then 1 else 0) c) b

private lemma count_eq (bits m b c : ℕ) :
    countPairs bits m b c =
      (((range b) ×ˢ (range c)).filter (fun p => good bits m p.1 p.2)).card := by
  simp only [countPairs, total_eq, Finset.card_filter, sum_product]

private lemma certify (m b c k n : ℕ) (hm : 0 < m)
    (hb : m < (2 * b) ^ 2) (hc : m < c * (3 * c - 1) / 2)
    (hk : m < tri k) (hcount : countPairs (mask k) m b c = n) :
    ∃ m : ℕ, 0 < m ∧ r m = n := by
  refine ⟨m, hm, ?_⟩
  rw [← hcount, count_eq]
  unfold r
  apply Finset.card_bij (fun p _ => p.2)
  · rintro ⟨x, y, z⟩ hp
    simp only [mem_filter, mem_product, mem_range] at hp ⊢
    change _ ∧ tri x + (2 * y) ^ 2 + z * (3 * z - 1) / 2 = m at hp
    have hy : y < b := by
      by_contra! h
      have : (2 * b) ^ 2 ≤ (2 * y) ^ 2 := by gcongr
      omega
    have hz : z < c := by
      by_contra! h
      have : c * (3 * c - 1) / 2 ≤ z * (3 * z - 1) / 2 := by gcongr
      omega
    have hx : x < k := by
      by_contra! h
      have := tri_strict.monotone h
      omega
    refine ⟨⟨hy, hz⟩, ?_⟩
    exact ⟨by unfold base; omega, (mask_spec ..).2 ⟨x, hx, by unfold base; omega⟩⟩
  · rintro ⟨x, y, z⟩ hp ⟨x', y', z'⟩ hq e
    change (y, z) = (y', z') at e
    cases e
    have h := (mem_filter.mp hp).2
    have h' := (mem_filter.mp hq).2
    change tri x + _ + _ = m at h
    change tri x' + _ + _ = m at h'
    dsimp only at h h'
    congr 1
    exact tri_strict.injective (by omega)
  · rintro ⟨y, z⟩ hp
    obtain ⟨_, hs, hit⟩ := mem_filter.mp hp
    obtain ⟨x, _, hx⟩ := (mask_spec ..).1 hit
    refine ⟨(x, y, z), ?_, rfl⟩
    simp only [mem_filter, mem_product, mem_range]
    change _ ∧ tri x + (2 * y) ^ 2 + z * (3 * z - 1) / 2 = m
    have bx : x ≤ tri x := tri_strict.id_le x
    have by' : y ≤ (2 * y) ^ 2 := by nlinarith [Nat.le_mul_self y]
    have bz : z ≤ z * (3 * z - 1) / 2 := by
      cases z with
      | zero => decide
      | succ z =>
        have : 3 * (z + 1) - 1 = 3 * z + 2 := by omega
        rw [this]
        exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.2 (by nlinarith)
    dsimp only at hs hx ⊢
    unfold base at hs hx
    omega


set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a254677_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst n
  exact certify 13662 59 96 165 101 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
