import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2

open Nat Finset
-- Credit: @Oceanswave

/-!
By `ExplicitDisjoint.inj₂`, each pair `(x, y)` determines at most one third coordinate `w` in `T₁`,
so the first-coordinate neighborhood sizes `d(y) = |{x ∈ S | ∃ w, (x, y, w) ∈ T₁}|` satisfy
`∑_y d(y) = |T₁| ≤ |S|^2`. Double counting off-diagonal pairs `(x₁, x₂)` over common neighbors `y`
gives `∑_{x₁ ≠ x₂} common(x₁, x₂) = ∑_y (d(y)^2 - d(y))`. Applying Cauchy–Schwarz
`(|T₁|)^2 ≤ |S| * ∑_y d(y)^2` with `|T₁| ≥ (δ / 54) * |S|^2` yields
`∑_{x₁ ≠ x₂} common(x₁, x₂) ≥ (δ^2 / 2916) * |S|^3 - |S|^2 ≥ (δ^2 / 6000) * |S| * |S.offDiag|`
for `|S| ≥ ⌈6000 / δ^2⌉ + 2`, so averaging produces a pair `x₁ ≠ x₂` with the desired codegree.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R3_H2_R2.H1 := by
  classical
  intro δ hδ
  refine ⟨ceil (6000 / δ ^ 2) + 2, ?_⟩
  intro S T₁ hS hED hT₁ _
  let N : S → Finset S := fun y => S.attach.filter (fun x => ∃ w, (x, y, w) ∈ T₁)
  let d : S → ℕ := fun y => (N y).card
  let common : S × S → ℕ := fun p =>
    (S.attach.filter (fun y => (∃ w, (p.1, y, w) ∈ T₁) ∧ (∃ w, (p.2, y, w) ∈ T₁))).card
  have hS2 : 2 ≤ S.card := by omega
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hδn : 6000 ≤ (S.card : ℝ) * δ ^ 2 := by
    have hceil : 6000 / δ ^ 2 ≤ (S.card : ℝ) :=
      (le_ceil (6000 / δ ^ 2)).trans
        (by exact_mod_cast (by omega : ceil (6000 / δ ^ 2) ≤ S.card))
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < δ ^ 2)).mp hceil
  have hsum_d : ∑ y ∈ S.attach, d y = T₁.card := by
    rw [card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.2.1) (t := S.attach)
      (fun e _ => mem_attach S e.2.1)]
    refine sum_congr rfl fun y _ => ?_
    dsimp only [d]
    symm
    refine card_bij (fun e _ => e.1) (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hEq => ?_)
      (fun x hx => ?_)
    · simp only [mem_filter] at he
      simp only [N, mem_filter, mem_attach, true_and]
      refine ⟨e.2.2, ?_⟩
      have he' : (e.1, e.2.1, e.2.2) ∈ T₁ := he.1
      rwa [he.2] at he'
    · simp only [mem_filter] at he₁ he₂
      have h21 : e₁.2.1 = e₂.2.1 := he₁.2.trans he₂.2.symm
      have h22 : e₁.2.2 = e₂.2.2 := by
        have h1 : (e₁.1, e₁.2.1, e₁.2.2) ∈ T₁ := he₁.1
        have h2 : (e₁.1, e₁.2.1, e₂.2.2) ∈ T₁ := by
          have h2' : (e₂.1, e₂.2.1, e₂.2.2) ∈ T₁ := he₂.1
          rwa [← hEq, ← h21] at h2'
        exact hED.inj₂ h1 h2
      exact Prod.ext hEq (Prod.ext h21 h22)
    · simp only [N, mem_filter, mem_attach, true_and] at hx
      obtain ⟨w, hw⟩ := hx
      exact ⟨(x, y, w), mem_filter.mpr ⟨hw, rfl⟩, rfl⟩
  have hT₁_le_nat : T₁.card ≤ S.card * S.card := by
    rw [← hsum_d]
    calc ∑ y ∈ S.attach, d y
        ≤ ∑ _y ∈ S.attach, S.card := sum_le_sum fun y _ =>
          (card_filter_le S.attach _).trans card_attach.le
      _ = S.card * S.card := by rw [sum_const, card_attach, smul_eq_mul]
  have hT₁_le : (T₁.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have hmul : (T₁.card : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hT₁_le_nat
    linarith [sq (S.card : ℝ)]
  have hsum_d_real : ∑ y ∈ S.attach, (d y : ℝ) = (T₁.card : ℝ) := by
    rw [← cast_sum, hsum_d]
  have hcs : (T₁.card : ℝ) ^ 2 ≤ (S.card : ℝ) * ∑ y ∈ S.attach, (d y : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S.attach) (f := fun y => (d y : ℝ))
    rw [hsum_d_real, card_attach] at h
    exact h
  have hsq_lo : (δ ^ 2 / 2916) * (S.card : ℝ) ^ 3 ≤ ∑ y ∈ S.attach, (d y : ℝ) ^ 2 := by
    have h1 : ((δ / 54) * (S.card : ℝ) ^ 2) ^ 2 ≤ (T₁.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hT₁ 2
    have h2 : (S.card : ℝ) * ((δ ^ 2 / 2916) * (S.card : ℝ) ^ 3) =
        ((δ / 54) * (S.card : ℝ) ^ 2) ^ 2 := by ring
    exact le_of_mul_le_mul_left (by linarith) hSpos
  have hdouble_nat : ∑ p ∈ S.attach.offDiag, common p = ∑ y ∈ S.attach, (N y).offDiag.card := by
    simp_rw [common, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← card_filter]
    congr 1
    ext p
    simp only [mem_filter, mem_offDiag, mem_attach, true_and, N]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ => ⟨h1, h2, h3⟩⟩
  have hdouble : ∑ p ∈ S.attach.offDiag, (common p : ℝ) =
      (∑ y ∈ S.attach, (d y : ℝ) ^ 2) - ∑ y ∈ S.attach, (d y : ℝ) := by
    rw [← cast_sum, hdouble_nat, cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    dsimp only [d]
    rw [offDiag_card, cast_sub (le_mul_self _), cast_mul, sq]
  have hoff_card_le : (S.attach.offDiag.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
    have hnat : S.attach.offDiag.card ≤ S.card * S.card := by
      rw [offDiag_card, card_attach]
      exact sub_le _ _
    have hmul : (S.attach.offDiag.card : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hnat
    linarith [sq (S.card : ℝ)]
  have hsum_lo : ∑ _p ∈ S.attach.offDiag, ((δ ^ 2 / 6000) * (S.card : ℝ)) ≤
      ∑ p ∈ S.attach.offDiag, (common p : ℝ) := by
    rw [sum_const, nsmul_eq_mul, hdouble, hsum_d_real]
    have hstep1 : (S.attach.offDiag.card : ℝ) * ((δ ^ 2 / 6000) * (S.card : ℝ)) ≤
        (S.card : ℝ) ^ 2 * ((δ ^ 2 / 6000) * (S.card : ℝ)) :=
      mul_le_mul_of_nonneg_right hoff_card_le (by positivity)
    have hstep2 : (S.card : ℝ) ^ 2 ≤ ((S.card : ℝ) * δ ^ 2 / 6000) * (S.card : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (S.card : ℝ) * δ ^ 2 / 6000 :=
        (one_le_div (by norm_num : (0 : ℝ) < 6000)).mpr hδn
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg (S.card : ℝ))
    have hgap : (S.card : ℝ) ^ 2 * ((δ ^ 2 / 6000) * (S.card : ℝ)) +
        ((S.card : ℝ) * δ ^ 2 / 6000) * (S.card : ℝ) ^ 2 ≤
        (δ ^ 2 / 2916) * (S.card : ℝ) ^ 3 := by
      have hcoeff : (δ ^ 2 / 2916) * (S.card : ℝ) ^ 3 -
          ((S.card : ℝ) ^ 2 * ((δ ^ 2 / 6000) * (S.card : ℝ)) +
            ((S.card : ℝ) * δ ^ 2 / 6000) * (S.card : ℝ) ^ 2) =
          (7 / 729000) * (δ ^ 2 * (S.card : ℝ) ^ 3) := by ring
      have hpos : (0 : ℝ) ≤ (7 / 729000) * (δ ^ 2 * (S.card : ℝ) ^ 3) := by positivity
      linarith
    linarith
  have hoff_ne : S.attach.offDiag.Nonempty := by
    rw [← card_pos, offDiag_card, card_attach]
    have hmul : 2 * S.card ≤ S.card * S.card := mul_le_mul_right S.card hS2
    omega
  obtain ⟨p, hp, hle⟩ := exists_le_of_sum_le hoff_ne hsum_lo
  refine ⟨p.1, p.2, (mem_offDiag.mp hp).2.2, hle⟩
