import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R1

/-! A uniform bound for integers with only small digits in a fixed base range. -/

namespace OMA.Medium396Digits

open Finset

/-- Start with a quotient below L and append d small base-p digits. -/
def cover (p L : ℕ) : ℕ → Finset ℕ
  | 0 => range L
  | d + 1 => image₂ (fun a b => p * a + b) (cover p L d) (range (p / 2 + 1))

lemma cover_card (p L d : ℕ) : (cover p L d).card ≤ L * (p / 2 + 1) ^ d := by
  induction d with
  | zero => simp [cover]
  | succ d ih =>
    calc
      _ ≤ (cover p L d).card * (range (p / 2 + 1)).card := card_image₂_le _ _ _
      _ ≤ (L * (p / 2 + 1) ^ d) * (p / 2 + 1) := by
        rw [card_range]
        exact Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, mul_assoc]

lemma mem_cover {p L n d : ℕ} (hL : n / p ^ d < L)
    (hs : ∀ r < d, 2 * ((n / p ^ r) % p) ≤ p) : n ∈ cover p L d := by
  induction d generalizing n with
  | zero => simpa [cover] using hL
  | succ d ih =>
    have hq : n / p ∈ cover p L d := by
      apply ih
      · rwa [Nat.div_div_eq_div_mul, ← pow_succ']
      · intro r hr
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hs (r + 1) (by omega)
    have hb := hs 0 (Nat.zero_lt_succ d)
    simp only [pow_zero, Nat.div_one] at hb
    exact mem_image₂.mpr ⟨n / p, hq, n % p, mem_range.mpr (by omega), Nat.div_add_mod n p⟩

/-- Three small digits occupy at most half of the possible three-digit blocks. -/
lemma digit_ratio (p c : ℕ) (hp : 3 ≤ p) :
    c * (p / 2 + 1) ^ (3 * c) ≤ p ^ (3 * c) := by
  have h : 4 * (p / 2 + 1) ≤ 3 * p := by omega
  have hc := Nat.pow_le_pow_left h 3
  rw [mul_pow, mul_pow] at hc
  norm_num at hc
  have hhalf : 2 * (p / 2 + 1) ^ 3 ≤ p ^ 3 := by omega
  rw [pow_mul, pow_mul]
  calc
    _ ≤ 2 ^ c * ((p / 2 + 1) ^ 3) ^ c := Nat.mul_le_mul_right _ c.lt_two_pow_self.le
    _ = (2 * (p / 2 + 1) ^ 3) ^ c := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left hhalf _

def exceptional (T M p d : ℕ) : Finset ℕ :=
  (range T).filter fun t => M * (t + 1) - 1 ∈ cover p (M * T / p ^ d + 1) d

lemma exceptional_card {T M p d W : ℕ} (hM : 0 < M) (hW : 0 < W)
    (hperiod : p ^ d ≤ T) (hratio : (2 * M * W) * (p / 2 + 1) ^ d ≤ p ^ d) :
    (exceptional T M p d).card ≤ T / W := by
  let L := M * T / p ^ d + 1
  have hmono : StrictMono (fun t : ℕ => M * (t + 1) - 1) := by
    intro a b hab
    have hlt : M * (a + 1) < M * (b + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ hab) hM
    have hpos : 0 < M * (a + 1) := by positivity
    change M * (a + 1) - 1 < M * (b + 1) - 1
    omega
  have hinj : (exceptional T M p d).card ≤ (cover p L d).card :=
    card_le_card_of_injOn _ (fun _ ht => (mem_filter.mp ht).2) hmono.injective.injOn
  have hblocks : L * p ^ d ≤ (2 * M) * T := by
    have hdiv := Nat.div_mul_le_self (M * T) (p ^ d)
    have hle := Nat.le_mul_of_pos_left T hM
    dsimp [L]
    rw [Nat.add_mul, one_mul]
    linarith
  apply (Nat.le_div_iff_mul_le hW).mpr
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * M by positivity)
  calc
    _ ≤ (2 * M) * ((L * (p / 2 + 1) ^ d) * W) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hinj.trans (cover_card p L d)))
    _ = L * ((2 * M * W) * (p / 2 + 1) ^ d) := by ring
    _ ≤ L * p ^ d := Nat.mul_le_mul_left _ hratio
    _ ≤ _ := hblocks

end OMA.Medium396Digits

open Finset OMA.Medium396Digits

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4_H2_R1.H1 := by
  intro k B M Y hB _ _ hkM _
  let W := (Y + 1) * B
  let d := 3 * (2 * M * W)
  let bases := (range (Y + 1)).filter (B < ·)
  have hM : 0 < M := by omega
  have hBpos : 0 < B := by omega
  have hW : 0 < W := by dsimp [W]; positivity
  refine ⟨Y ^ d, ?_⟩
  intro T hT
  refine ⟨bases.biUnion (fun p => exceptional T M p d), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp hp).1
  · have heach : ∀ p ∈ bases, (exceptional T M p d).card ≤ T / W := by
      intro p hp
      obtain ⟨hpY, hBp⟩ := mem_filter.mp hp
      have hYp := mem_range.mp hpY
      apply exceptional_card hM hW
      · exact (Nat.pow_le_pow_left (by omega : p ≤ Y) d).trans hT
      · exact digit_ratio p (2 * M * W) (by omega)
    have hcount : bases.card ≤ Y + 1 :=
      (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    calc
      _ ≤ bases.card * (T / W) := card_biUnion_le_card_mul _ _ _ heach
      _ ≤ (Y + 1) * (T / W) := Nat.mul_le_mul_right _ hcount
      _ ≤ T / B := by
        apply (Nat.le_div_iff_mul_le hBpos).mpr
        calc
          _ = (T / W) * W := by dsimp [W]; ring
          _ ≤ _ := Nat.div_mul_le_self T W
      _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  · intro t ht hgood p _ hBp hpY i _ _
    by_contra hall
    apply hgood
    apply mem_biUnion.mpr
    refine ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hBp⟩, ?_⟩
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ht, mem_cover ?_ ?_⟩
    · have hle : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : M * (t + 1) - 1 ≤ M * T))
    · intro r _
      exact le_of_not_gt (fun h => hall ⟨r, h⟩)
