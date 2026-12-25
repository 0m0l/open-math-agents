import OMAReductions.R_oeis_a254680_R1_H2_R1

-- Credit: @vavo

-- Counting lemmas adapted from proofs/oeis-a254680.R1.H1.lean by @shanyao114.
-- Replaced the earlier interval check with a new witness for 101.
namespace A254680

private abbrev f1 (x : ℕ) : ℕ := x * (x + 1) / 2
private abbrev f2 (y : ℕ) : ℕ := (2 * y) ^ 2
private abbrev f3 (z : ℕ) : ℕ := z * (3 * z + 1) / 2
private abbrev val (p : ℕ × ℕ × ℕ) : ℕ := f1 p.1 + f2 p.2.1 + f3 p.2.2

private def sumPow2 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => 4194304 ^ f a
  | d + 1, a => sumPow2 f d a + sumPow2 f d (a + 2 ^ d)

private def poly : ℕ := sumPow2 f1 8 0 * (sumPow2 f2 6 0 * sumPow2 f3 7 0)

private lemma sumPow2_eq (f : ℕ → ℕ) : ∀ d a,
    sumPow2 f d a = ∑ i ∈ Finset.range (2 ^ d), 4194304 ^ f (a + i)
  | 0, a => by simp [sumPow2]
  | d + 1, a => by
    rw [sumPow2, sumPow2_eq f d a, sumPow2_eq f d (a + 2 ^ d), pow_succ, mul_two, Finset.sum_range_add]
    simp only [add_assoc]

private lemma poly_eq_sum :
    poly = ∑ p ∈ Finset.range 256 ×ˢ Finset.range 64 ×ˢ Finset.range 128, 4194304 ^ val p := by
  rw [poly, sumPow2_eq, sumPow2_eq, sumPow2_eq]
  rw [show (2 ^ 8 : ℕ) = 256 from rfl, show (2 ^ 6 : ℕ) = 64 from rfl, show (2 ^ 7 : ℕ) = 128 from rfl]
  simp_rw [zero_add, Finset.sum_product]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only [val]
  rw [← pow_add, ← pow_add, Nat.add_assoc]

private lemma coeff_eq_card {α : Type*} (S : Finset α) (v : α → ℕ) (B m : ℕ)
    (hB : S.card < B) :
    ((∑ p ∈ S, B ^ v p) / B ^ m) % B = (S.filter (fun p => v p = m)).card := by
  have hBpos : 0 < B := by omega
  have hBm : 0 < B ^ m := pow_pos hBpos m
  have hf1 : (S.filter (fun p => ¬ v p < m)).filter (fun p => v p = m) = S.filter (fun p => v p = m) := by
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  have hf2 : (S.filter (fun p => ¬ v p < m)).filter (fun p => ¬ v p = m) = S.filter (fun p => m < v p) := by
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, by omega⟩, fun h => ⟨⟨h.1, by omega⟩, by omega⟩⟩
  have hsplit : ∑ p ∈ S, B ^ v p =
      (∑ p ∈ S.filter (fun p => v p < m), B ^ v p) +
      ((∑ p ∈ S.filter (fun p => v p = m), B ^ v p) +
       (∑ p ∈ S.filter (fun p => m < v p), B ^ v p)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => v p < m)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬ v p < m)) (fun p => v p = m), hf1, hf2]
  have hlt : ∑ p ∈ S.filter (fun p => v p < m), B ^ v p < B ^ m := by
    cases m with
    | zero =>
      have : S.filter (fun p => v p < 0) = ∅ := by ext p; simp
      rw [this]; simp
    | succ k =>
      calc ∑ p ∈ S.filter (fun p => v p < k + 1), B ^ v p
          ≤ ∑ _p ∈ S.filter (fun p => v p < k + 1), B ^ k :=
            Finset.sum_le_sum fun p hp =>
              Nat.pow_le_pow_right hBpos (by simp only [Finset.mem_filter] at hp; omega)
        _ = (S.filter (fun p => v p < k + 1)).card * B ^ k := by simp
        _ ≤ S.card * B ^ k := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ < B * B ^ k := Nat.mul_lt_mul_of_pos_right hB (pow_pos hBpos k)
        _ = B ^ (k + 1) := by rw [pow_succ, mul_comm]
  have heq : ∑ p ∈ S.filter (fun p => v p = m), B ^ v p =
      (S.filter (fun p => v p = m)).card * B ^ m := by
    calc ∑ p ∈ S.filter (fun p => v p = m), B ^ v p
        = ∑ _p ∈ S.filter (fun p => v p = m), B ^ m :=
          Finset.sum_congr rfl fun p hp => by simp only [Finset.mem_filter] at hp; rw [hp.2]
      _ = (S.filter (fun p => v p = m)).card * B ^ m := by simp
  have hdvd : B ^ (m + 1) ∣ ∑ p ∈ S.filter (fun p => m < v p), B ^ v p :=
    Finset.dvd_sum fun p hp =>
      pow_dvd_pow B (by simp only [Finset.mem_filter] at hp; omega)
  rcases hdvd with ⟨q, hq⟩
  have htot : ∑ p ∈ S, B ^ v p =
      (∑ p ∈ S.filter (fun p => v p < m), B ^ v p) +
      ((S.filter (fun p => v p = m)).card + q * B) * B ^ m := by
    rw [hsplit, heq, hq]; ring
  rw [htot, Nat.add_mul_div_right _ _ hBm, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lt_of_le_of_lt (Finset.card_filter_le _ _) hB)]

private lemma filter_card_eq_r {m : ℕ} (hm : m ≤ 15676) :
    ((Finset.range 256 ×ˢ Finset.range 64 ×ˢ Finset.range 128).filter
      (fun p => val p = m)).card = OMA.S_oeis_a254680.r m := by
  unfold OMA.S_oeis_a254680.r
  apply congrArg Finset.card
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, val, f1, f2, f3]
  have h1 : x ≤ x * (x + 1) / 2 := by
    rcases x with _ | k
    · simp
    · have : 2 * (k + 1) ≤ (k + 1) * (k + 1 + 1) := by nlinarith
      omega
  have h2 : y ≤ (2 * y) ^ 2 := by nlinarith
  have h3 : z ≤ z * (3 * z + 1) / 2 := by
    rcases z with _ | k
    · simp
    · have : 2 * (k + 1) ≤ (k + 1) * (3 * (k + 1) + 1) := by nlinarith
      omega
  constructor
  · rintro ⟨_, hval⟩
    exact ⟨⟨by omega, by omega, by omega⟩, hval⟩
  · rintro ⟨_, hval⟩
    have hx : x < 256 := by
      by_contra h
      have : 256 * 257 ≤ x * (x + 1) := by nlinarith
      omega
    have hy : y < 64 := by by_contra h; nlinarith
    have hz : z < 128 := by
      by_contra h
      have : 128 * 385 ≤ z * (3 * z + 1) := by nlinarith
      omega
    exact ⟨⟨hx, hy, hz⟩, hval⟩

private lemma poly_coeff_eq_r {m : ℕ} (hm : m ≤ 15676) :
    (poly / 4194304 ^ m) % 4194304 = OMA.S_oeis_a254680.r m := by
  rw [poly_eq_sum, coeff_eq_card _ _ _ _ (by simp), filter_card_eq_r hm]

end A254680

open A254680

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a254680_R1_H2_R1.H1 := by
  intro n _ _ hn
  subst n
  refine ⟨14416, by decide, ?_⟩
  rw [← poly_coeff_eq_r (by decide : 14416 ≤ 15676)]
  rfl
