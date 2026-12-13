import OMAReductions.R_Erdos425_erdos_425_parts_ii_R3

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_ii_R3.H1 := by
  classical
  intro A P b hP hdist
  let S : ℕ → Finset ℕ := fun p => (Finset.Icc 1 b).filter (fun x => p * x ∈ A)
  have hcard_le : (P.biUnion (fun p => (S p).image (fun x => p * x))).card ≤
      ∑ p ∈ P, (S p).card :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun p _ => Finset.card_image_le)
  have hstep : ∀ k : ℕ, k ≤ 1 + k.choose 2 := by
    intro k
    cases k with
    | zero => omega
    | succ m =>
      have h2 : 2 * m ≤ (m + 1) * m := by cases m with | zero => omega | succ m' => nlinarith
      have hc : (m + 1).choose 2 = (m + 1) * m / 2 := Nat.choose_two_right (m + 1)
      omega
  have hsum_le : ∑ p ∈ P, (S p).card ≤ P.card + ∑ p ∈ P, ((S p).powersetCard 2).card := by
    calc ∑ p ∈ P, (S p).card
        ≤ ∑ p ∈ P, (1 + (S p).card.choose 2) := Finset.sum_le_sum fun p _ => hstep (S p).card
      _ = P.card + ∑ p ∈ P, (S p).card.choose 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = P.card + ∑ p ∈ P, ((S p).powersetCard 2).card := by
          congr 1
          refine Finset.sum_congr rfl fun p _ => (Finset.card_powersetCard 2 (S p)).symm
  have hdisj : (P : Set ℕ).PairwiseDisjoint (fun p => (S p).powersetCard 2) := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨he₁_sub, he_card⟩ := Finset.mem_powersetCard.mp he₁
    obtain ⟨he₂_sub, _⟩ := Finset.mem_powersetCard.mp he₂
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he_card
    have hx₁ : x ∈ S p₁ := he₁_sub (by simp)
    have hy₁ : y ∈ S p₁ := he₁_sub (by simp)
    have hx₂ : x ∈ S p₂ := he₂_sub (by simp)
    have hy₂ : y ∈ S p₂ := he₂_sub (by simp)
    have hx_icc := (Finset.mem_filter.mp hx₁).1
    have hy_icc := (Finset.mem_filter.mp hy₁).1
    have hx_lo : 1 ≤ x := (Finset.mem_Icc.mp hx_icc).1
    have hx_hi : x ≤ b := (Finset.mem_Icc.mp hx_icc).2
    have hy_lo : 1 ≤ y := (Finset.mem_Icc.mp hy_icc).1
    have hy_hi : y ≤ b := (Finset.mem_Icc.mp hy_icc).2
    have hp₁_p : p₁.Prime := (hP p₁ hp₁).1
    have hp₁_gt : b < p₁ := (hP p₁ hp₁).2
    have hp₂_p : p₂.Prime := (hP p₂ hp₂).1
    have hp₂_gt : b < p₂ := (hP p₂ hp₂).2
    have hmul_ne : ∀ u v : ℕ, 1 ≤ u → u ≤ b → 1 ≤ v → v ≤ b → p₁ * u ≠ p₂ * v := by
      intro u v _ _ hv1 hvb heq
      have hdvd : p₁ ∣ p₂ * v := ⟨u, heq.symm⟩
      rcases hp₁_p.dvd_mul.mp hdvd with h12 | h1v
      · exact hne ((Nat.prime_dvd_prime_iff_eq hp₁_p hp₂_p).mp h12)
      · have := Nat.le_of_dvd (by omega) h1v
        omega
    have hneU : p₁ * x ≠ p₂ * y := hmul_ne x y hx_lo hx_hi hy_lo hy_hi
    have hneV : p₁ * y ≠ p₂ * x := hmul_ne y x hy_lo hy_hi hx_lo hx_hi
    let U : Finset ℕ := {p₁ * x, p₂ * y}
    let V : Finset ℕ := {p₁ * y, p₂ * x}
    have hUA : U ⊆ A := by
      intro z hz
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (Finset.mem_filter.mp hx₁).2
      · exact (Finset.mem_filter.mp hy₂).2
    have hVA : V ⊆ A := by
      intro z hz
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (Finset.mem_filter.mp hy₁).2
      · exact (Finset.mem_filter.mp hx₂).2
    have hUcard : U.card = 2 := Finset.card_pair hneU
    have hVcard : V.card = 2 := Finset.card_pair hneV
    have hprod : U.prod id = V.prod id := by
      dsimp only [U, V]
      rw [Finset.prod_pair hneU, Finset.prod_pair hneV]
      simp only [id_eq]
      ring
    have hUV : U = V := hdist hUA hVA hUcard hVcard hprod
    have hmemV : p₁ * x ∈ V := hUV ▸ (by simp [U])
    simp only [V, Finset.mem_insert, Finset.mem_singleton] at hmemV
    rcases hmemV with h1 | h2
    · exact hxy (Nat.eq_of_mul_eq_mul_left hp₁_p.pos h1)
    · exact hne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < x) h2)
  have hbi_eq : (P.biUnion (fun p => (S p).powersetCard 2)).card =
      ∑ p ∈ P, ((S p).powersetCard 2).card :=
    Finset.card_biUnion hdisj
  have hbi_sub : P.biUnion (fun p => (S p).powersetCard 2) ⊆ (Finset.Icc 1 b).powersetCard 2 := by
    intro e he
    obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp he
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
    exact Finset.mem_powersetCard.mpr ⟨hsub.trans (Finset.filter_subset _ _), hcard⟩
  have hbi_le : (P.biUnion (fun p => (S p).powersetCard 2)).card ≤ b.choose 2 := by
    calc (P.biUnion (fun p => (S p).powersetCard 2)).card
        ≤ ((Finset.Icc 1 b).powersetCard 2).card := Finset.card_le_card hbi_sub
      _ = (Finset.Icc 1 b).card.choose 2 := Finset.card_powersetCard 2 (Finset.Icc 1 b)
      _ = b.choose 2 := by simp
  exact le_trans hcard_le (le_trans hsum_le (by rw [← hbi_eq]; exact Nat.add_le_add_left hbi_le P.card))
