import OMAReductions.R_Green18_green_18_R1_H1_R1

/-!
The density range above one half follows by Cauchy--Schwarz on the row and
column sections. In the remaining range, right translations of the square of
an abelian subgroup include a square of at least the original density. The
subgroup causes a uniform loss when its index is bounded at the given density.
-/

open Finset
open scoped BigOperators

namespace Green18Density

theorem allCorners_card {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A : Finset (G × G)) :
    (((univ : Finset (G × G × G)).filter fun q =>
      (q.1, q.2.1) ∈ A ∧ (q.2.2 * q.1, q.2.1) ∈ A ∧ (q.1, q.2.2 * q.2.1) ∈ A)).card = Green18.numNaiveCorners A + A.card := by
  have hsplit := card_filter_add_card_filter_not (s := ((univ : Finset (G × G × G)).filter fun q =>
      (q.1, q.2.1) ∈ A ∧ (q.2.2 * q.1, q.2.1) ∈ A ∧ (q.1, q.2.2 * q.2.1) ∈ A))
    (p := fun q => q.2.2 ≠ 1)
  have heq : ((((univ : Finset (G × G × G)).filter fun q =>
      (q.1, q.2.1) ∈ A ∧ (q.2.2 * q.1, q.2.1) ∈ A ∧ (q.1, q.2.2 * q.2.1) ∈ A)).filter fun q => q.2.2 ≠ 1).card =
      Green18.numNaiveCorners A := by
    unfold Green18.numNaiveCorners
    congr 1
    ext q
    simp [and_comm]
  have hid : ((((univ : Finset (G × G × G)).filter fun q =>
      (q.1, q.2.1) ∈ A ∧ (q.2.2 * q.1, q.2.1) ∈ A ∧ (q.1, q.2.2 * q.2.1) ∈ A)).filter fun q => ¬ q.2.2 ≠ 1).card = A.card := by
    refine card_nbij' (fun q => (q.1, q.2.1)) (fun p => (p.1, p.2, (1 : G))) ?_ ?_ ?_ ?_
    · intro q hq
      exact (mem_filter.mp (mem_filter.mp hq).1).2.1
    · intro p hp
      simpa [] using hp
    · intro q hq
      have h : q.2.2 = 1 := not_not.mp (mem_filter.mp hq).2
      exact Prod.ext rfl (Prod.ext rfl h.symm)
    · intro p _; rfl
  rw [heq, hid] at hsplit
  exact hsplit.symm

private theorem xShifts_card {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A : Finset (G × G)) (p : G × G) :
    ((univ.filter fun g : G => (g * p.1, p.2) ∈ A)).card = (A.filter fun q => q.2 = p.2).card := by
  refine card_nbij' (fun g => (g * p.1, p.2)) (fun q => q.1 * p.1⁻¹) ?_ ?_ ?_ ?_
  · intro g hg
    simpa [] using hg
  · intro q hq
    have hp := mem_filter.mp hq
    simpa [mul_assoc, ← hp.2] using hp.1
  · intro g _
    simp [mul_assoc]
  · intro q hq
    have hp := mem_filter.mp hq
    simp [mul_assoc, ← hp.2]

private theorem yShifts_card {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A : Finset (G × G)) (p : G × G) :
    ((univ.filter fun g : G => (p.1, g * p.2) ∈ A)).card = (A.filter fun q => q.1 = p.1).card := by
  refine card_nbij' (fun g => (p.1, g * p.2)) (fun q => q.2 * p.2⁻¹) ?_ ?_ ?_ ?_
  · intro g hg
    simpa [] using hg
  · intro q hq
    have hp := mem_filter.mp hq
    simpa [mul_assoc, ← hp.2] using hp.1
  · intro g _
    simp [mul_assoc]
  · intro q hq
    have hp := mem_filter.mp hq
    simp [mul_assoc, ← hp.2]

private theorem sum_square_fibers {G : Type*} [Fintype G] [DecidableEq G]
    {β : Type*} (A : Finset β) (f : β → G) :
    A.card ^ 2 ≤ Fintype.card G * ∑ p ∈ A, (A.filter fun q => f q = f p).card := by
  let d : G → ℕ := fun z => (A.filter fun q => f q = z).card
  have hc : A.card = ∑ z : G, d z := card_eq_sum_card_fiberwise (by simp)
  have he : (∑ p ∈ A, d (f p)) = ∑ z : G, d z ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (t := (univ : Finset G)) (g := f) (by simp)]
    apply sum_congr rfl
    intro z _
    rw [sum_const_nat (m := d z)]
    · simp [d, pow_two]
    · intro p hp
      rw [(mem_filter.mp hp).2]
  change A.card ^ 2 ≤ Fintype.card G * ∑ p ∈ A, d (f p)
  rw [hc, he]
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) univ (fun _ : G => 1) d

private theorem count_by_base {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A : Finset (G × G)) :
    (((univ : Finset (G × G × G)).filter fun q =>
      (q.1, q.2.1) ∈ A ∧ (q.2.2 * q.1, q.2.1) ∈ A ∧ (q.1, q.2.2 * q.2.1) ∈ A)).card =
      ∑ p ∈ A, ((univ.filter fun g : G => (g * p.1, p.2) ∈ A) ∩ (univ.filter fun g : G => (p.1, g * p.2) ∈ A)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun q : G × G × G => (q.1, q.2.1))
    (t := A) (by
      intro q hq
      exact (mem_filter.mp hq).2.1)]
  apply sum_congr rfl
  intro p hp
  refine card_nbij' (fun q => q.2.2) (fun g => (p.1, p.2, g)) ?_ ?_ ?_ ?_
  · intro q hq
    have hp := (mem_filter.mp hq).2
    simpa [← hp] using (mem_filter.mp (mem_filter.mp hq).1).2.2
  · intro g hg
    simpa [hp] using hg
  · intro q hq
    have hp := (mem_filter.mp hq).2
    exact Prod.ext (congrArg Prod.fst hp).symm (Prod.ext (congrArg Prod.snd hp).symm rfl)
  · intro g _; rfl

theorem finite_bound {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (A : Finset (G × G)) :
    2 * A.card ^ 2 ≤ Fintype.card G * (Green18.numNaiveCorners A + A.card) +
      A.card * Fintype.card G ^ 2 := by
  have hx := sum_square_fibers A Prod.snd
  have hy := sum_square_fibers A Prod.fst
  simp_rw [← xShifts_card] at hx
  simp_rw [← yShifts_card] at hy
  have hs : (∑ p ∈ A, ((univ.filter fun g : G => (g * p.1, p.2) ∈ A)).card) + ∑ p ∈ A, ((univ.filter fun g : G => (p.1, g * p.2) ∈ A)).card ≤
      (∑ p ∈ A, ((univ.filter fun g : G => (g * p.1, p.2) ∈ A) ∩ (univ.filter fun g : G => (p.1, g * p.2) ∈ A)).card) + A.card * Fintype.card G := by
    rw [← sum_add_distrib, ← sum_const_nat (f := fun _ : G × G => Fintype.card G)
      (by intros; rfl), ← sum_add_distrib]
    apply sum_le_sum
    intro p _
    rw [← card_union_add_card_inter, Nat.add_comm _ (Fintype.card G)]
    exact Nat.add_le_add_right (card_le_univ ((univ.filter fun g : G => (g * p.1, p.2) ∈ A) ∪ (univ.filter fun g : G => (p.1, g * p.2) ∈ A))) _
  rw [← count_by_base, allCorners_card] at hs
  calc
    2 * A.card ^ 2 ≤ Fintype.card G *
        ((∑ p ∈ A, ((univ.filter fun g : G => (g * p.1, p.2) ∈ A)).card) + ∑ p ∈ A, ((univ.filter fun g : G => (p.1, g * p.2) ∈ A)).card) := by
      rw [mul_add]
      omega
    _ ≤ Fintype.card G * (Green18.numNaiveCorners A + A.card + A.card * Fintype.card G) :=
      Nat.mul_le_mul_left _ hs
    _ = _ := by ring

theorem high_density (α : ℝ) (hα : 1 / 2 < α) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
        Fintype.card G ≥ m₀ → (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →
        (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3 := by
  let k := α * (2 * α - 1)
  have hk : 0 < k := mul_pos (by linarith) (by linarith)
  obtain ⟨m, hm⟩ := exists_nat_ge (2 / k)
  refine ⟨k / 2, by positivity, m, ?_⟩
  intro G _ _ _ A hn hA
  let n := (Fintype.card G : ℝ)
  let a := (A.card : ℝ)
  let b := (Green18.numNaiveCorners A : ℝ)
  have hn0 : 0 < n := by
    dsimp only [n]
    exact_mod_cast Fintype.card_pos (α := G)
  have hδ : 0 ≤ 2 * α - 1 := by linarith
  have ha0 : 0 ≤ a := by positivity
  have hF : 2 * a ^ 2 ≤ n * (b + a) + a * n ^ 2 := by
    dsimp only [n, a, b]
    exact_mod_cast finite_bound A
  have hl : α * n ^ 2 * ((2 * α - 1) * n ^ 2) ≤ a * (2 * a - n ^ 2) := by
    apply mul_le_mul hA
    · linarith only [hA]
    · exact mul_nonneg hδ (sq_nonneg n)
    · exact ha0
  have hab : k * n ^ 3 ≤ b + a := by
    apply le_of_mul_le_mul_left _ hn0
    unfold k
    nlinarith only [hF, hl]
  have haMax : a ≤ n ^ 2 := by
    have := card_le_univ A
    rw [Fintype.card_prod] at this
    dsimp only [n, a]
    exact_mod_cast (show A.card ≤ Fintype.card G ^ 2 by simpa [pow_two] using this)
  have hm' : 2 / k ≤ n := hm.trans (by dsimp only [n]; exact_mod_cast hn)
  have hkN : 2 ≤ n * k := (div_le_iff₀ hk).mp hm'
  have hErr : n ^ 2 ≤ k / 2 * n ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right hkN (sq_nonneg n)]
  change k / 2 * n ^ 3 ≤ b
  linarith

end Green18Density

namespace Green18Slices

private theorem sum_slice_card {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (A : Finset (G × G)) (H : Subgroup G) [Fintype H] :
    (∑ t : G × G, ((univ : Finset (H × H)).filter fun p : H × H =>
      ((p.1 : G) * t.1, (p.2 : G) * t.2) ∈ A).card) = A.card * Fintype.card H ^ 2 := by
  rw [← card_sigma, pow_two, ← Fintype.card_prod (α := H), ← card_univ, ← card_product]
  refine card_nbij'
    (fun q => (((q.2.1 : G) * q.1.1, (q.2.2 : G) * q.1.2), q.2))
    (fun q => ⟨((q.2.1 : G)⁻¹ * q.1.1, (q.2.2 : G)⁻¹ * q.1.2), q.2⟩) ?_ ?_ ?_ ?_
  · intro q hq
    simpa [] using hq
  · intro q hq
    simpa [mul_assoc] using hq
  · intro q _
    rcases q with ⟨⟨t, u⟩, p⟩
    simp
  · intro q _
    rcases q with ⟨⟨t, u⟩, p⟩
    simp

private theorem exists_dense_slice {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (A : Finset (G × G)) (H : Subgroup G) [Fintype H]
    (α : ℝ) (hA : α * (Fintype.card G : ℝ) ^ 2 ≤ A.card) :
    ∃ t : G × G, α * (Fintype.card H : ℝ) ^ 2 ≤ ((univ : Finset (H × H)).filter fun p : H × H =>
      ((p.1 : G) * t.1, (p.2 : G) * t.2) ∈ A).card := by
  by_contra! h
  have htotal : (∑ t : G × G, (((univ : Finset (H × H)).filter fun p : H × H =>
      ((p.1 : G) * t.1, (p.2 : G) * t.2) ∈ A).card : ℝ)) =
      (A.card : ℝ) * (Fintype.card H : ℝ) ^ 2 := by
    exact_mod_cast sum_slice_card A H
  have hsmall : (∑ t : G × G, (((univ : Finset (H × H)).filter fun p : H × H =>
      ((p.1 : G) * t.1, (p.2 : G) * t.2) ∈ A).card : ℝ)) <
      ∑ _t : G × G, α * (Fintype.card H : ℝ) ^ 2 :=
    sum_lt_sum_of_nonempty univ_nonempty (fun t _ => h t)
  simp only [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul] at hsmall
  rw [htotal] at hsmall
  have hw := mul_le_mul_of_nonneg_right hA (sq_nonneg (Fintype.card H : ℝ))
  nlinarith only [hsmall, hw]

private theorem count_slice_le {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (A : Finset (G × G)) (H : Subgroup G) [Fintype H] [DecidableEq H] (t : G × G) :
    Green18.numNaiveCorners ((univ : Finset (H × H)).filter fun p : H × H =>
      ((p.1 : G) * t.1, (p.2 : G) * t.2) ∈ A) ≤ Green18.numNaiveCorners A := by
  unfold Green18.numNaiveCorners
  refine card_le_card_of_injOn
    (fun q : H × H × H => ((q.1 : G) * t.1, (q.2.1 : G) * t.2, (q.2.2 : G))) ?_ ?_
  · intro q hq
    change q ∈ (_ : Finset (H × H × H)) at hq
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hq ⊢
    exact ⟨fun he => hq.1 (Subtype.ext he), hq.2.1,
      by simpa [mul_assoc] using hq.2.2.1,
      by simpa [mul_assoc] using hq.2.2.2⟩
  · intro p _ q _ hpq
    exact Prod.ext (Subtype.ext (mul_right_cancel (congrArg Prod.fst hpq)))
      (Prod.ext (Subtype.ext (mul_right_cancel (congrArg (fun z => z.2.1) hpq)))
        (Subtype.ext (congrArg (fun z => z.2.2) hpq)))

theorem transfer {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (A : Finset (G × G)) (H : Subgroup G) [Fintype H] [DecidableEq H]
    (α c : ℝ) (hA : α * (Fintype.card G : ℝ) ^ 2 ≤ A.card)
    (bound : ∀ B : Finset (H × H), α * (Fintype.card H : ℝ) ^ 2 ≤ B.card →
      c * (Fintype.card H : ℝ) ^ 3 ≤ Green18.numNaiveCorners B) :
    c * (Fintype.card H : ℝ) ^ 3 ≤ Green18.numNaiveCorners A := by
  obtain ⟨t, ht⟩ := exists_dense_slice A H α hA
  exact (bound _ ht).trans (by exact_mod_cast count_slice_le A H t)

end Green18Slices

namespace OMA.R_Green18_green_18_R1_H1_R1_H1_R1

/-- Abelian corner counting in the density range needed by the remaining case. -/
def H1 : Prop :=
  ∀ α > (0 : ℝ), α ≤ 1 / 2 → ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
    ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
      (∀ a b : G, a * b = b * a) →
      Fintype.card G ≥ m₀ →
      (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →
      (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3

/-- The remaining even nonabelian groups, with a threshold on the least abelian
subgroup index that may depend on the target density. -/
def H2 : Prop :=
  ∀ α > (0 : ℝ), α ≤ 1 / 2 → ∃ D : ℕ, 2 ≤ D ∧
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
        (∃ a b : G, a * b ≠ b * a) →
        Even (Fintype.card G) →
        (∀ K : Subgroup G, (∀ a b : K, a * b = b * a) → D < K.index) →
        Fintype.card G ≥ m₀ →
        (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →
        (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3

theorem main : H1 → H2 → OMA.R_Green18_green_18_R1_H1_R1.H1 := by
  intro habelian hlarge α hα
  by_cases hhalf : α ≤ 1 / 2
  · obtain ⟨c₁, hc₁, m₁, h₁⟩ := habelian α hα hhalf
    obtain ⟨D, hD, c₂, hc₂, m₂, h₂⟩ := hlarge α hα hhalf
    have hDpos : 0 < D := by omega
    have hDreal : 0 < (D : ℝ) := by exact_mod_cast hDpos
    let c₀ := c₁ / (D : ℝ) ^ 3
    have hc₀ : 0 < c₀ := div_pos hc₁ (pow_pos hDreal _)
    refine ⟨min c₀ c₂, lt_min hc₀ hc₂, max (m₁ * D) m₂, ?_⟩
    intro G _ _ _ A hnoncomm heven hN hA
    have hn0 : 0 ≤ (Fintype.card G : ℝ) ^ 3 := by positivity
    by_cases hsmall : ∃ K : Subgroup G, (∀ a b : K, a * b = b * a) ∧ K.index ≤ D
    · obtain ⟨K, hcomm, hindex⟩ := hsmall
      let _ : Fintype K := Fintype.ofFinite K
      have hCard : Fintype.card K * K.index = Fintype.card G := by
        simpa [Nat.card_eq_fintype_card] using K.card_mul_index
      have hcomp : Fintype.card G ≤ Fintype.card K * D :=
        hCard.symm.le.trans (Nat.mul_le_mul_left _ hindex)
      have hKsize : m₁ ≤ Fintype.card K := by
        by_contra! hlt
        exact (not_lt_of_ge ((le_max_left (m₁ * D) m₂).trans hN))
          (hcomp.trans_lt (Nat.mul_lt_mul_of_pos_right hlt hDpos))
      have hCorners := Green18Slices.transfer A K α c₁ hA
        (fun B hB => h₁ K B hcomm hKsize hB)
      have hcomp' : (Fintype.card G : ℝ) ≤ (Fintype.card K : ℝ) * D := by
        exact_mod_cast hcomp
      have hpow : (Fintype.card G : ℝ) ^ 3 ≤ (Fintype.card K : ℝ) ^ 3 * D ^ 3 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hcomp' _
      have hscale : c₀ * (D : ℝ) ^ 3 = c₁ :=
        div_mul_cancel₀ _ (pow_ne_zero _ hDreal.ne')
      calc
        min c₀ c₂ * (Fintype.card G : ℝ) ^ 3 ≤ c₀ * (Fintype.card G : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hn0
        _ ≤ c₀ * ((Fintype.card K : ℝ) ^ 3 * D ^ 3) :=
          mul_le_mul_of_nonneg_left hpow hc₀.le
        _ = c₁ * (Fintype.card K : ℝ) ^ 3 := by rw [mul_left_comm, hscale, mul_comm]
        _ ≤ Green18.numNaiveCorners A := hCorners
    · have hnot : ∀ K : Subgroup G, (∀ a b : K, a * b = b * a) → D < K.index := by
        intro K hcomm
        exact lt_of_not_ge (fun hindex => hsmall ⟨K, hcomm, hindex⟩)
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hn0).trans
        (h₂ G A hnoncomm heven hnot ((le_max_right (m₁ * D) m₂).trans hN) hA)
  · obtain ⟨c, hc, m, hb⟩ := Green18Density.high_density α (lt_of_not_ge hhalf)
    exact ⟨c, hc, m, fun G _ _ _ A _ _ hN hA => hb G A hN hA⟩

end OMA.R_Green18_green_18_R1_H1_R1_H1_R1
