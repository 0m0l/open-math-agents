import OMAReductions.R_Erdos677_erdos_677_R2_H2_R3

namespace OMA.R_Erdos677_erdos_677_R2_H2_R3_H2_R1

/-- Single-window normalization. The lower divisibility follows by partial
fractions for the reciprocal of the consecutive product. For the upper one,
multiply k * choose t k by choose (k-1) i to absorb the factor t-i. -/
def H1 : Prop := ∀ t k : ℕ, 0 < k → k ≤ t →
  ∃ a : ℕ, 0 < a ∧ a ∣ (Finset.range k).lcm (fun i => Nat.choose (k-1) i) ∧
    Finset.lcmInterval (t-k) k = k * (a * t.choose k)

/-- For each pair of row divisors only a linearly bounded range of endpoints
needs to be checked for a rational ratio of binomial coefficients. -/
def H2 : Prop := ∀ d k : ℕ, 5 ≤ k → k ≤ d →
  ∀ a b : ℕ, 0 < a → a ∣ (Finset.range k).lcm (fun i => Nat.choose (k-1) i) →
    b ∣ (Finset.range k).lcm (fun i => Nat.choose (k-1) i) → a < b →
  ∀ t ∈ (Finset.lcmInterval (d-1) k).divisors, d+k ≤ t →
    t * (b-a) ≤ b * d * k → a * t.choose k ≠ b * (t-d).choose k

lemma growth (u r d : ℕ) (hu : r ≤ u) (hd : 0 < d) :
    u.choose (r+1) < (u+d).choose (r+1) ∧
    (u+d).choose (r+1) ≤ u.choose (r+1) + d * (u+d-1).choose r := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.succ_eq_add_one r, Nat.add_sub_cancel, Nat.succ_mul]
    have hp : 0 < (u+d).choose r := Nat.choose_pos (by omega)
    have hm := Nat.choose_le_choose (r+1) (show u ≤ u+d by omega)
    constructor
    · omega
    · by_cases h : d = 0
      · subst d
        simp [add_comm]
      have he := (ih (by omega)).2
      have hl := Nat.mul_le_mul_left d (Nat.choose_le_choose r (show u+d-1 ≤ u+d by omega))
      omega

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R3.H2 := by
  intro norm test d k hk hd t ht hdt eq
  obtain ⟨a, ha, had, ea⟩ := norm t k (by omega) (by omega)
  obtain ⟨b, hb, hbd, eb⟩ := norm (t-d) k (by omega) (by omega)
  rw [ea, show t-k-d = t-d-k by omega, eb] at eq
  have e := Nat.eq_of_mul_eq_mul_left (show 0 < k by omega) eq
  obtain ⟨r, hr⟩ : ∃ r : ℕ, k = r+1 := ⟨k-1, by omega⟩
  obtain ⟨hlt, hle⟩ := growth (t-d) r d (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : d ≤ t), ← hr] at hlt hle
  have hab : a < b := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_pos_left hlt ha).not_ge
      (e.trans_le (Nat.mul_le_mul_right _ h))
  refine test d k hk hd a b ha had hbd hab t ht hdt ?_ e
  have key := Nat.add_one_mul_choose_eq (t-1) r
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t), ← hr] at key
  have aux : (b-a) * t.choose k ≤ b * d * (t-1).choose r := by
    rw [Nat.sub_mul, tsub_le_iff_right, e]
    simpa only [Nat.mul_add, ← Nat.mul_assoc, add_comm] using Nat.mul_le_mul_left b hle
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show k ≤ t by omega))
  calc
    t * (b-a) * t.choose k = t * ((b-a) * t.choose k) := by ring
    _ ≤ t * (b*d * (t-1).choose r) := Nat.mul_le_mul_left t aux
    _ = b*d * (t * (t-1).choose r) := by ring
    _ = b*d*k * t.choose k := by rw [key]; ring

end OMA.R_Erdos677_erdos_677_R2_H2_R3_H2_R1
