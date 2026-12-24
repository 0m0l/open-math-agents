import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1

namespace OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1

/-- Padding by isolated vertices preserves the girth constraint and any lower
bound on the chromatic number. -/
def H1 : Prop :=
  ∀ m v n c : ℕ, v ≤ n → ∀ G : SimpleGraph (Fin v),
    (m : ℕ∞) < G.egirth → (c : ℕ∞) ≤ G.chromaticNumber → c ≤ Erdos626.h m n

/-- Construction only at perfect powers. For girth at least 2k, allow loss
of one factor of the base from the benchmark t^s. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ s : ℕ, 2 ≤ s → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    ∃ G : SimpleGraph (Fin (t ^ (k * s))),
      ((2 * k - 1 : ℕ) : ℕ∞) < G.egirth ∧ ((t ^ (s - 1) : ℕ) : ℕ∞) ≤ G.chromaticNumber

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1.H2 := by
  intro pad build m hm h5 r hr
  obtain ⟨j, hj⟩ := hm
  let k := j + 1
  let b := r * (m + 1)
  let a := 2 * r - (m + 1)
  have hk : 3 ≤ k := by unfold k; omega
  have hb : 0 < b := Nat.mul_pos (by omega) (by omega)
  have he : k * (2 * r) = b := by unfold k b; rw [hj]; ring
  obtain ⟨T, hT⟩ := build k hk (2 * r) (by omega)
  rw [he] at hT
  let L := max T (2 ^ a)
  refine ⟨L ^ b, ?_⟩
  intro n hn
  have ex : ∃ t : ℕ, n < (t + 1) ^ b :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow hb.ne' _)⟩
  let t := Nat.find ex
  have hu : n < (t + 1) ^ b := Nat.find_spec ex
  have hl : L ≤ t := by
    by_contra! h
    exact hu.not_ge ((Nat.pow_le_pow_left h b).trans hn)
  have ht : 2 ^ a ≤ t := (le_max_right _ _).trans hl
  have hp : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hv : t ^ b ≤ n := by
    have h := Nat.find_min ex (show t - 1 < Nat.find ex from Nat.sub_lt hp (by decide))
    rw [Nat.sub_add_cancel hp] at h
    exact le_of_not_gt h
  obtain ⟨G, hg, hc⟩ := hT t ((le_max_left _ _).trans hl)
  rw [show 2 * k - 1 = m by unfold k; omega] at hg
  have lower := pad m _ n _ hv G hg hc
  have step : (t + 1) ^ a ≤ Erdos626.h m n := by
    calc
      _ ≤ (2 * t) ^ a := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ a * t ^ a := mul_pow _ _ _
      _ ≤ t * t ^ a := Nat.mul_le_mul_right _ ht
      _ = t ^ (a + 1) := (pow_succ' t a).symm
      _ ≤ t ^ (2 * r - 1) := Nat.pow_le_pow_right hp (by unfold a; omega)
      _ ≤ _ := lower
  change n ^ a ≤ Erdos626.h m n ^ b
  calc
    _ ≤ ((t + 1) ^ b) ^ a := Nat.pow_le_pow_left hu.le _
    _ = ((t + 1) ^ a) ^ b := by rw [← pow_mul, ← pow_mul, Nat.mul_comm b a]
    _ ≤ _ := Nat.pow_le_pow_left step _

end OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1_H2_R1
