import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R3.H2.R4.H2.R2.H3

Disjoint consecutive blocks `[k * L, (k + 1) * L)` for `k < m / L` each contain an element
of `E`, giving `m / L ≤ E.card` and hence `m < (E.card + 1) * L`.
-/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R2.H3 := by
  intro E m L hL hgap
  let q := m / L
  have hblk : ∀ k ∈ Finset.range q, ∃ i ∈ E, k * L ≤ i ∧ i < k * L + L := by
    intro k hk
    have hklt : k < q := Finset.mem_range.mp hk
    have hle : k * L + L ≤ m := by
      have h1 : (k + 1) * L ≤ q * L := Nat.mul_le_mul_right L hklt
      have h2 : q * L ≤ m := Nat.div_mul_le_self m L
      linarith
    exact hgap (k * L) hle
  let f : ℕ → ℕ := fun k => if hk : k ∈ Finset.range q then (hblk k hk).choose else 0
  have hf_mem : ∀ k ∈ Finset.range q, f k ∈ E := fun k hk => by
    dsimp only [f]; rw [dif_pos hk]; exact (hblk k hk).choose_spec.1
  have hf_inj : Set.InjOn f (Finset.range q : Set ℕ) := by
    intro k1 hk1 k2 hk2 heq
    have hk1' : k1 ∈ Finset.range q := Finset.mem_coe.mp hk1
    have hk2' : k2 ∈ Finset.range q := Finset.mem_coe.mp hk2
    have h1 := (hblk k1 hk1').choose_spec.2
    have h2 := (hblk k2 hk2').choose_spec.2
    have heq' : (hblk k1 hk1').choose = (hblk k2 hk2').choose := by
      dsimp only [f] at heq; rwa [dif_pos hk1', dif_pos hk2'] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : k1 * L + L ≤ k2 * L := by
        have := Nat.mul_le_mul_right L hlt
        linarith
      omega
    · have : k2 * L + L ≤ k1 * L := by
        have := Nat.mul_le_mul_right L hgt
        linarith
      omega
  have hq_le : q ≤ E.card := by
    calc q = (Finset.range q).card := (Finset.card_range q).symm
      _ = ((Finset.range q).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ E.card := Finset.card_le_card (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          exact hf_mem k hk)
  have hdiv : m < (q + 1) * L := by
    have hmod : L * q + m % L = m := Nat.div_add_mod m L
    have hlt := Nat.mod_lt m hL
    have : (q + 1) * L = L * q + L := by ring
    omega
  exact hdiv.trans_le (Nat.mul_le_mul_right L (Nat.add_le_add_right hq_le 1))
