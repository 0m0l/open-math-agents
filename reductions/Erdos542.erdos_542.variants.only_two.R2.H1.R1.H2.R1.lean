import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1

/-!
Above n/3 the only possible conflicts are doubling pairs. Keep the smaller
member of each pair, omitting multiples of p. If a lower denominator divides
the smaller member it also excludes the larger one. Thus the available
part of this fixed pool dominates every upper selection.
-/

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H2_R1

/-- An explicit harmonic sum, with no set optimization. -/
def H1 : Prop :=
  ∀ (n p : ℕ), p.Prime → 7 ≤ p → p * p ≤ n → ¬ p ∣ n →
    1 / (p : ℝ) + (∑ m ∈ (Finset.Icc 1 n).filter
      (fun m => n < 3 * m ∧ ¬ p ∣ m ∧ (2 ∣ m → 3 * (m / 2) ≤ n)),
      (1 : ℝ) / m) ≤ 1

/-- Optimize only over the lower interval. Each selected divisor removes
its multiples from the fixed pool of upper representatives. -/
def H2 : Prop :=
  ∀ (n p : ℕ) (B : Finset ℕ), p.Prime → 7 ≤ p → p * p ≤ n → ¬ p ∣ n →
    B.Nonempty → Erdos542.IsLcmFree n B →
    (∀ b ∈ B, n < p * b ∧ 3 * b ≤ n ∧ ¬ p ∣ b ∧ ¬ b ∣ n) →
    1 / (p : ℝ) + (∑ b ∈ B, (1 : ℝ) / b) +
      (∑ m ∈ (Finset.Icc 1 n).filter
        (fun m => n < 3 * m ∧ ¬ p ∣ m ∧ (2 ∣ m → 3 * (m / 2) ≤ n) ∧
          ∀ b ∈ B, ¬ b ∣ m), (1 : ℝ) / m) ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1.H2 := by
  intro h₁ h₂ n p A hn hA hnA hp hp7 hpA hs
  have indiv : ∀ x ∈ A, ∀ y ∈ A, x ∣ y → x = y := by
    intro x hx y hy hd
    have hi := Finset.mem_Icc.mp (hA.1 hy)
    by_contra h
    exact (not_le_of_gt (hA.2 hx hy h))
      ((Nat.le_of_dvd hi.1 (Nat.lcm_dvd hd (dvd_refl y))).trans hi.2)
  have hpn : ¬ p ∣ n := by
    intro hd
    have := indiv p hpA n hnA hd
    nlinarith
  let B := (A.erase p).filter (fun b => 3 * b ≤ n)
  let U := (A.erase p).filter (fun b => ¬ 3 * b ≤ n)
  have low : ∀ b ∈ B, b ∈ A ∧ n < p * b ∧ 3 * b ≤ n ∧ ¬ p ∣ b ∧ ¬ b ∣ n := by
    intro b hb
    obtain ⟨he, hle⟩ := Finset.mem_filter.mp hb
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp he
    have hi := Finset.mem_Icc.mp (hA.1 ha)
    have hl : Nat.lcm p b ≤ p * b :=
      Nat.le_of_dvd (Nat.mul_pos hp.pos hi.1) (Nat.lcm_dvd_mul p b)
    exact ⟨ha, lt_of_lt_of_le (hA.2 hpA ha hne.symm) hl, hle,
      fun hd => hne (indiv p hpA b ha hd).symm,
      fun hd => by have := indiv b ha n hnA hd; omega⟩
  let S := (Finset.Icc 1 n).filter
    (fun m => n < 3 * m ∧ ¬ p ∣ m ∧ (2 ∣ m → 3 * (m / 2) ≤ n) ∧
      ∀ b ∈ B, ¬ b ∣ m)
  have bound : 1 / (p : ℝ) + (∑ b ∈ B, (1 : ℝ) / b) +
      (∑ m ∈ S, (1 : ℝ) / m) ≤ 1 := by
    rcases B.eq_empty_or_nonempty with h | h
    · simpa [S, h] using h₁ n p hp hp7 hs hpn
    · have sub : B ⊆ A := fun b hb => (low b hb).1
      exact h₂ n p B hp hp7 hs hpn h
        ⟨sub.trans hA.1, fun _ hx _ hy => hA.2 (sub hx) (sub hy)⟩
        (fun b hb => (low b hb).2)
  let f := fun x : ℕ => if 2 ∣ x ∧ n < 3 * (x / 2) then x / 2 else x
  have rep : ∀ x ∈ U, x ∈ A ∧ f x ∈ S ∧ (x = f x ∨ x = 2 * f x) := by
    intro x hx
    obtain ⟨he, hgt⟩ := Finset.mem_filter.mp hx
    obtain ⟨hne, ha⟩ := Finset.mem_erase.mp he
    have hi := Finset.mem_Icc.mp (hA.1 ha)
    have hf : n < 3 * f x ∧ (2 ∣ f x → 3 * (f x / 2) ≤ n) ∧
        (x = f x ∨ x = 2 * f x) := by
      dsimp [f]
      split <;> omega
    have hd : f x ∣ x := hf.2.2.elim (fun h => dvd_of_eq h.symm)
      (fun h => Dvd.intro_left 2 h.symm)
    refine ⟨ha, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      hf.1, fun d => hne (indiv p hpA x ha (d.trans hd)).symm, hf.2.1, ?_⟩, hf.2.2⟩
    intro b hb d
    have h := low b hb
    have := indiv b h.1 x ha (d.trans hd)
    omega
  have inj : Set.InjOn f (U : Set ℕ) := by
    intro x hx y hy he
    obtain ⟨ax, _, ex⟩ := rep x hx
    obtain ⟨ay, _, ey⟩ := rep y hy
    change f x = f y at he
    rcases ex with ex | ex <;> rcases ey with ey | ey
    · omega
    · exact indiv x ax y ay (Dvd.intro_left 2 (by omega))
    · exact (indiv y ay x ax (Dvd.intro_left 2 (by omega))).symm
    · omega
  have upper : (∑ x ∈ U, (1 : ℝ) / x) ≤ ∑ m ∈ S, (1 : ℝ) / m := by
    calc
      _ ≤ ∑ m ∈ U.image f, (1 : ℝ) / m := by
        rw [Finset.sum_image inj]
        apply Finset.sum_le_sum
        intro x hx
        have h := rep x hx
        have hi := Finset.mem_Icc.mp (Finset.mem_filter.mp h.2.1).1
        exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < f x by omega))
          (by exact_mod_cast (show f x ≤ x by omega))
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
          exact (rep x hx).2.1
        · intros
          positivity
  rw [← Finset.add_sum_erase A (fun x => (1 : ℝ) / x) hpA,
    ← Finset.sum_filter_add_sum_filter_not (A.erase p) (fun b => 3 * b ≤ n)
      (fun x => (1 : ℝ) / x), ← add_assoc]
  exact le_trans (add_le_add_right upper _) bound

end OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H2_R1
