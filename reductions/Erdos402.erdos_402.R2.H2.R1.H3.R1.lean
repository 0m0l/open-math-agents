import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1

/-! Opposite residues and reduced sums, following the counting method of
Balasubramanian and Soundararajan, On a conjecture of R. L. Graham, §2.
The analytic estimate is formulated for arbitrary family sizes. -/

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1

open Finset

/-- Local arithmetic of a collision with a negative residue.
Cancel the gcd modulo p and use that the positive sum is below 2p. -/
def H1 : Prop :=
  ∀ p a b : ℕ, p.Prime → 0 < a → 0 < b → ¬ p ∣ a →
    a / a.gcd b < p → b / a.gcd b < p →
    (a : ZMod p) = -(b : ZMod p) → a / a.gcd b + b / a.gcd b = p

/-- Prime-window deficit. It suffices to bound the total number of
representations over a nonempty window strictly below the sum of the
interval lengths 2N-p+1, since then some prime has a deficit. -/
def H2 : Prop :=
  ∀ N : ℕ, 2220000000000 < N →
    ∀ A : Finset ℕ, 0 ∉ A → A.gcd id = 1 →
    (∀ a ∈ A, ∀ q : ℕ, q.Prime → q ∣ a → 2 * q < N) →
    (∀ a ∈ A, ∀ b ∈ A, a / a.gcd b < N) →
    ∃ p : ℕ, p.Prime ∧ N < p ∧ p < 2 * N ∧ ((A ×ˢ A).filter fun z => z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p).card ≤ 2 * N - p

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1.H3 := by
  intro collision deficit A h0 hg hN _ _ _ hs
  by_contra bad
  have pos : ∀ a ∈ A, 0 < a := by
    intro a ha
    exact Nat.pos_of_ne_zero (fun e => h0 (e ▸ ha))
  have quot : ∀ a ∈ A, ∀ b ∈ A, a / a.gcd b < A.card := by
    intro a ha b hb
    rw [Nat.div_lt_iff_lt_mul (Nat.gcd_pos_of_pos_left b (pos a ha))]
    exact lt_of_not_ge (fun h => bad ⟨a, ha, b, hb, h⟩)
  obtain ⟨p, hp, lo, hi, bound⟩ := deficit A.card hN A h0 hg hs quot
  letI : Fact p.Prime := ⟨hp⟩
  have unit : ∀ a ∈ A, ¬ p ∣ a := by
    intro a ha hd
    have := hs a ha p hp hd
    omega
  let f : ℕ → ZMod p := fun a => a
  have inj : Set.InjOn f ↑A := by
    intro a ha b hb eq
    have hx := (quot a ha b hb).trans lo
    have hy := (quot b hb a ha).trans lo
    rw [Nat.gcd_comm b a] at hy
    have hn : (↑(a.gcd b) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => unit a ha (dvd_trans h (Nat.gcd_dvd_left a b))
    have he : (↑(a / a.gcd b) : ZMod p) = ↑(b / a.gcd b) := by
      apply mul_left_cancel₀ hn
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
      exact eq
    have hv := congrArg ZMod.val he
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm.trans
      ((congrArg (a.gcd b * ·) hv).trans (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)))
  let S := A.image f
  let T := A.image (fun a => -f a)
  have cs : S.card = A.card := card_image_iff.mpr inj
  have ct : T.card = A.card := card_image_iff.mpr (by
    intro a ha b hb e
    exact inj ha hb (neg_injective e))
  have sub : S ∪ T ⊆ (univ : Finset (ZMod p)).erase 0 := by
    intro z hz
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rcases mem_union.mp hz with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact fun e => unit a ha ((ZMod.natCast_eq_zero_iff a p).mp e)
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      exact fun e => unit a ha ((ZMod.natCast_eq_zero_iff a p).mp (neg_eq_zero.mp e))
  have cu := card_le_card sub
  rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at cu
  have cover : S ∩ T ⊆ ((A ×ˢ A).filter fun z => z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p).image (fun z => f z.1) := by
    intro z hz
    obtain ⟨h, k⟩ := mem_inter.mp hz
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h
    obtain ⟨b, hb, e⟩ := mem_image.mp k
    refine mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, ?_⟩, rfl⟩
    apply collision p a b hp (pos a ha) (pos b hb) (unit a ha)
      ((quot a ha b hb).trans lo) _ e.symm
    rw [Nat.gcd_comm]
    exact (quot b hb a ha).trans lo
  have ci := (card_le_card cover).trans card_image_le
  have := card_union_add_card_inter S T
  omega

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1
