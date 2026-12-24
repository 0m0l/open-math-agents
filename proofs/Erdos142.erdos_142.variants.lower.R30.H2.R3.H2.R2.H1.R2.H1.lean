import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R2

-- Credit: @NathanNT
-- The energy extraction lemma and its dependencies are due to
-- cristian-frunze (LTS PR #74301). Source links precede each declaration.

namespace E142BSG

open Finset

section Graph

variable {α : Type*}

/-- in-neighbourhood of `v` inside `A` -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L33-L34 (via LTS Wiki)
def nb (A : Finset α) (R : α → α → Prop) [DecidableRel R] (v : α) : Finset α :=
  A.filter (fun a => R a v)

/-- common out-neighbourhood of `a` and `x` inside `A` -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L37-L38 (via LTS Wiki)
def cn (A : Finset α) (R : α → α → Prop) [DecidableRel R] (a x : α) : Finset α :=
  A.filter (fun b => R a b ∧ R x b)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L40-L43 (via LTS Wiki)
lemma mem_cn {A : Finset α} {R : α → α → Prop} [DecidableRel R] {a x b : α} :
    b ∈ cn A R a x ↔ b ∈ A ∧ R a b ∧ R x b := by
  unfold cn
  exact Finset.mem_filter

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L45-L48 (via LTS Wiki)
lemma mem_nb {A : Finset α} {R : α → α → Prop} [DecidableRel R] {v a : α} :
    a ∈ nb A R v ↔ a ∈ A ∧ R a v := by
  unfold nb
  exact Finset.mem_filter

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L50-L54 (via LTS Wiki)
lemma sum_card_filter_comm {β γ : Type*} (s : Finset β) (t : Finset γ) (P : β → γ → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ v ∈ s, (t.filter (fun q => P v q)).card = ∑ q ∈ t, (s.filter (fun v => P v q)).card := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L56-L61 (via LTS Wiki)
lemma sum_card_nb (A : Finset α) (R : α → α → Prop) [DecidableRel R] :
    ∑ v ∈ A, (nb A R v).card = ((A ×ˢ A).filter (fun q => R q.1 q.2)).card := by
  unfold nb
  simp_rw [Finset.card_filter]
  rw [Finset.sum_product]
  exact Finset.sum_comm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L63-L97 (via LTS Wiki)
lemma sum_bad_le (A : Finset α) (R : α → α → Prop) [DecidableRel R] (θ : ℝ) (hθ : 0 ≤ θ) :
    ∑ v ∈ A, (((nb A R v ×ˢ nb A R v).filter
        (fun q => ((cn A R q.1 q.2).card : ℝ) < θ)).card : ℝ) ≤ θ * (A.card : ℝ) ^ 2 := by
  have key : ∀ v, ((nb A R v ×ˢ nb A R v).filter (fun q => ((cn A R q.1 q.2).card : ℝ) < θ))
      = (A ×ˢ A).filter (fun q => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ) := by
    intro v
    unfold nb
    rw [← Finset.filter_product, Finset.filter_filter]
  have hswap : ∑ v ∈ A, ((A ×ˢ A).filter
        (fun q => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ)).card
      = ∑ q ∈ A ×ˢ A, (A.filter
        (fun v => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ)).card :=
    sum_card_filter_comm A (A ×ˢ A)
      (fun v q => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ)
  simp_rw [key]
  rw [← Nat.cast_sum, hswap, Nat.cast_sum]
  calc ∑ q ∈ A ×ˢ A, ((A.filter
          (fun v => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ)).card : ℝ)
      ≤ ∑ _q ∈ A ×ˢ A, θ := by
        refine Finset.sum_le_sum (fun q _ => ?_)
        by_cases hB : ((cn A R q.1 q.2).card : ℝ) < θ
        · have h : A.filter (fun v => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ)
              = cn A R q.1 q.2 :=
            Finset.filter_congr (fun v _ => ⟨fun h => h.1, fun h => ⟨h, hB⟩⟩)
          rw [h]
          exact hB.le
        · have h : A.filter (fun v => (R q.1 v ∧ R q.2 v) ∧ ((cn A R q.1 q.2).card : ℝ) < θ)
              = ∅ :=
            Finset.filter_eq_empty_iff.mpr (fun v _ h => hB h.2)
          rw [h, Finset.card_empty, Nat.cast_zero]
          exact hθ
    _ = θ * (A.card : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
        push_cast
        ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L99-L238 (via LTS Wiki)
lemma graph_lemma (A : Finset α) (R : α → α → Prop) [DecidableRel R]
    (δ : ℝ) (hδ : 0 < δ) (hA : A.Nonempty)
    (hedges : δ * (A.card : ℝ) ^ 2 ≤ (((A ×ˢ A).filter (fun q => R q.1 q.2)).card : ℝ)) :
    ∃ A'' : Finset α, A'' ⊆ A ∧ ∃ A' : Finset α, A' ⊆ A'' ∧
      δ / 4 * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      ∀ a₁ ∈ A', ∀ a₂ ∈ A',
        (A''.card : ℝ) / 2 ≤ ((A''.filter (fun x =>
          δ ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A R a₁ x).card : ℝ) ∧
          δ ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A R a₂ x).card : ℝ))).card : ℝ) := by
  classical
  have hnpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hθ : 0 ≤ δ ^ 2 / 16 * (A.card : ℝ) := by positivity
  -- degree sum and Cauchy-Schwarz
  have h1 : ∑ v ∈ A, ((nb A R v).card : ℝ) = (((A ×ˢ A).filter (fun q => R q.1 q.2)).card : ℝ) := by
    rw [← sum_card_nb A R, Nat.cast_sum]
  have hcs : (∑ v ∈ A, ((nb A R v).card : ℝ)) ^ 2
      ≤ (A.card : ℝ) * ∑ v ∈ A, ((nb A R v).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : δ ^ 2 * (A.card : ℝ) ^ 3 ≤ ∑ v ∈ A, ((nb A R v).card : ℝ) ^ 2 := by
    have h' : (A.card : ℝ) * (δ ^ 2 * (A.card : ℝ) ^ 3)
        ≤ (A.card : ℝ) * ∑ v ∈ A, ((nb A R v).card : ℝ) ^ 2 := by
      calc (A.card : ℝ) * (δ ^ 2 * (A.card : ℝ) ^ 3) = (δ * (A.card : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ (∑ v ∈ A, ((nb A R v).card : ℝ)) ^ 2 := by
            rw [h1]
            exact pow_le_pow_left₀ (by positivity) hedges 2
        _ ≤ _ := hcs
    exact le_of_mul_le_mul_left h' hnpos
  have h3 := sum_bad_le A R (δ ^ 2 / 16 * (A.card : ℝ)) hθ
  -- choose the vertex v
  have h4 : ∑ _v ∈ A, (δ ^ 2 * (A.card : ℝ) ^ 2 / 2) ≤
      ∑ v ∈ A, (((nb A R v).card : ℝ) ^ 2 - 8 * (((nb A R v ×ˢ nb A R v).filter
        (fun q => ((cn A R q.1 q.2).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    nlinarith [h2, h3]
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_sum_le hA h4
  -- notation for the chosen neighbourhood
  have hm0 : (0 : ℝ) ≤ ((nb A R v).card : ℝ) := Nat.cast_nonneg _
  have hbad0 : (0 : ℝ) ≤ (((nb A R v ×ˢ nb A R v).filter
        (fun q => ((cn A R q.1 q.2).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ) :=
    Nat.cast_nonneg _
  have hm_lb : δ / 2 * (A.card : ℝ) ≤ ((nb A R v).card : ℝ) := by
    by_contra h
    rw [not_le] at h
    have h5 : ((nb A R v).card : ℝ) ^ 2 < (δ / 2 * (A.card : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ h hm0 (by norm_num)
    nlinarith [sq_nonneg (δ * (A.card : ℝ))]
  have hmpos : (0 : ℝ) < ((nb A R v).card : ℝ) := lt_of_lt_of_le (by positivity) hm_lb
  have hbad_le : (((nb A R v ×ˢ nb A R v).filter
        (fun q => ((cn A R q.1 q.2).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
      ≤ ((nb A R v).card : ℝ) ^ 2 / 8 := by
    nlinarith [sq_nonneg (δ * (A.card : ℝ))]
  -- bad counts sum to the number of bad pairs
  have hsum : ∑ a ∈ nb A R v, (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
      = (((nb A R v ×ˢ nb A R v).filter
        (fun q => ((cn A R q.1 q.2).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    simp_rw [Finset.card_filter]
    exact (Finset.sum_product' (nb A R v) (nb A R v)
      (fun a x => if ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ) then 1 else 0)).symm
  -- the refined set
  refine ⟨nb A R v, Finset.filter_subset _ _,
    (nb A R v).filter (fun a => (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        ≤ ((nb A R v).card : ℝ) / 4), Finset.filter_subset _ _, ?_, ?_⟩
  · -- size of A'
    have hsplit := Finset.card_filter_add_card_filter_not (s := nb A R v)
      (fun a => (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        ≤ ((nb A R v).card : ℝ) / 4)
    have hsplit' : (((nb A R v).filter (fun a => (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        ≤ ((nb A R v).card : ℝ) / 4)).card : ℝ)
        + (((nb A R v).filter (fun a => ¬ (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        ≤ ((nb A R v).card : ℝ) / 4)).card : ℝ) = ((nb A R v).card : ℝ) := by
      exact_mod_cast hsplit
    have hK : (((nb A R v).filter (fun a => ¬ (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        ≤ ((nb A R v).card : ℝ) / 4)).card : ℝ) * (((nb A R v).card : ℝ) / 4)
        ≤ ((nb A R v).card : ℝ) ^ 2 / 8 := by
      calc (((nb A R v).filter (fun a => ¬ (((nb A R v).filter
            (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
            ≤ ((nb A R v).card : ℝ) / 4)).card : ℝ) * (((nb A R v).card : ℝ) / 4)
          = ∑ _a ∈ (nb A R v).filter (fun a => ¬ (((nb A R v).filter
            (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
            ≤ ((nb A R v).card : ℝ) / 4), (((nb A R v).card : ℝ) / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ (nb A R v).filter (fun a => ¬ (((nb A R v).filter
            (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
            ≤ ((nb A R v).card : ℝ) / 4), (((nb A R v).filter
            (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ) := by
            refine Finset.sum_le_sum (fun a ha => ?_)
            exact (not_le.mp (Finset.mem_filter.mp ha).2).le
        _ ≤ ∑ a ∈ nb A R v, (((nb A R v).filter
            (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun a _ _ => Nat.cast_nonneg _)
        _ ≤ ((nb A R v).card : ℝ) ^ 2 / 8 := by
            rw [hsum]
            exact hbad_le
    have hK' : (((nb A R v).filter (fun a => ¬ (((nb A R v).filter
        (fun x => ((cn A R a x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        ≤ ((nb A R v).card : ℝ) / 4)).card : ℝ) ≤ ((nb A R v).card : ℝ) / 2 := by
      by_contra h
      rw [not_le] at h
      nlinarith
    linarith
  · -- common middle points
    intro a₁ ha₁ a₂ ha₂
    have hb₁ := (Finset.mem_filter.mp ha₁).2
    have hb₂ := (Finset.mem_filter.mp ha₂).2
    have hcover : nb A R v ⊆
        ((nb A R v).filter (fun x =>
          δ ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A R a₁ x).card : ℝ) ∧
          δ ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A R a₂ x).card : ℝ)))
        ∪ ((nb A R v).filter
            (fun x => ((cn A R a₁ x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ)))
        ∪ ((nb A R v).filter
            (fun x => ((cn A R a₂ x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))) := by
      intro x hx
      by_cases h₁ : ((cn A R a₁ x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h₁⟩))
      · by_cases h₂ : ((cn A R a₂ x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h₂⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hx, not_lt.mp h₁, not_lt.mp h₂⟩))
    have hcard := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hcard' : ((nb A R v).card : ℝ) ≤
        (((nb A R v).filter (fun x =>
          δ ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A R a₁ x).card : ℝ) ∧
          δ ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A R a₂ x).card : ℝ))).card : ℝ)
        + (((nb A R v).filter
            (fun x => ((cn A R a₁ x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ)
        + (((nb A R v).filter
            (fun x => ((cn A R a₂ x).card : ℝ) < δ ^ 2 / 16 * (A.card : ℝ))).card : ℝ) := by
      exact_mod_cast hcard
    linarith

end Graph

section Additive

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- number of representations of `x` as a difference of two elements of `A` -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L247-L247 (via LTS Wiki)
def rep (A : Finset G) (x : G) : ℕ := ((A ×ˢ A).filter (fun q => q.1 - q.2 = x)).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L249-L260 (via LTS Wiki)
lemma rep_le_card (A : Finset G) (x : G) : rep A x ≤ A.card := by
  unfold rep
  refine Finset.card_le_card_of_injOn (fun q => q.1) ?_ ?_
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
    exact Finset.mem_coe.mpr hq.1.1
  · intro q hq q' hq' h
    rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
    have h1 : q.1 = q'.1 := h
    have h2 : q.1 - q.2 = q'.1 - q'.2 := hq.2.trans hq'.2.symm
    rw [h1] at h2
    exact Prod.ext h1 (sub_right_injective h2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L262-L292 (via LTS Wiki)
lemma energy_le_sum_rep (A : Finset G) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card
      ≤ ∑ u ∈ A ×ˢ A, rep A (u.1 - u.2) := by
  have hmaps : ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2) : Finset ((G × G) × (G × G))) :
        Set ((G × G) × (G × G))).MapsTo
      (fun q : (G × G) × (G × G) => (q.1.1, q.2.1)) (A ×ˢ A : Finset (G × G)) := by
    intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
      Finset.mem_product] at hq
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hq.1.1.1, hq.1.2.1⟩)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum (fun u _ => ?_)
  unfold rep
  refine Finset.card_le_card_of_injOn (fun q : (G × G) × (G × G) => (q.2.2, q.1.2)) ?_ ?_
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
      Finset.mem_product, Finset.mem_product] at hq
    obtain ⟨⟨⟨⟨_, hb⟩, ⟨_, hd⟩⟩, hsum⟩, hu⟩ := hq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hd, hb⟩, ?_⟩
    rw [← hu]
    show q.2.2 - q.1.2 = q.1.1 - q.2.1
    rw [sub_eq_sub_iff_add_eq_add, add_comm q.2.2 q.2.1]
    exact hsum.symm
  · intro q hq q' hq' h
    rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
    have hu : (q.1.1, q.2.1) = (q'.1.1, q'.2.1) := hq.2.trans hq'.2.symm
    have h1 := (Prod.mk.injEq _ _ _ _).mp hu
    have h2 := (Prod.mk.injEq _ _ _ _).mp h
    exact Prod.ext (Prod.ext h1.1 h2.2) (Prod.ext h1.2 h2.1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L294-L346 (via LTS Wiki)
lemma pop_edges (A : Finset G) (c : ℝ) (hc : 0 < c) (hA : A.Nonempty)
    (hE : c * (A.card : ℝ) ^ 3 ≤ ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)) :
    c / 2 * (A.card : ℝ) ^ 2 ≤ (((A ×ˢ A).filter
      (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))).card : ℝ) := by
  have hn : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have h1 : ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
      ≤ ∑ u ∈ A ×ˢ A, (rep A (u.1 - u.2) : ℝ) := by
    exact_mod_cast energy_le_sum_rep A
  have h2 : ∑ u ∈ A ×ˢ A, (rep A (u.1 - u.2) : ℝ)
      ≤ (A.card : ℝ) * (((A ×ˢ A).filter
          (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))).card : ℝ)
        + (A.card : ℝ) ^ 2 * (c * (A.card : ℝ) / 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (A ×ˢ A)
      (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))]
    apply add_le_add
    · calc ∑ u ∈ (A ×ˢ A).filter (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ)),
            (rep A (u.1 - u.2) : ℝ)
          ≤ ∑ _u ∈ (A ×ˢ A).filter (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ)),
            (A.card : ℝ) := by
            refine Finset.sum_le_sum (fun u _ => ?_)
            exact_mod_cast rep_le_card A _
        _ = (A.card : ℝ) * (((A ×ˢ A).filter
            (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    · have hc0 : 0 ≤ c * (A.card : ℝ) / 2 := by positivity
      calc ∑ u ∈ (A ×ˢ A).filter (fun u => ¬ c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ)),
              (rep A (u.1 - u.2) : ℝ)
            ≤ ∑ _u ∈ (A ×ˢ A).filter
                (fun u => ¬ c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ)),
              (c * (A.card : ℝ) / 2) := by
              refine Finset.sum_le_sum (fun u hu => ?_)
              exact (not_le.mp (Finset.mem_filter.mp hu).2).le
          _ = (((A ×ˢ A).filter
                (fun u => ¬ c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))).card : ℝ)
              * (c * (A.card : ℝ) / 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (A.card : ℝ) ^ 2 * (c * (A.card : ℝ) / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ hc0
              have h3 := Finset.card_le_card (Finset.filter_subset
                (fun u : G × G => ¬ c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ)) (A ×ˢ A))
              rw [Finset.card_product] at h3
              have h4 : (((A ×ˢ A).filter
                  (fun u => ¬ c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))).card : ℝ)
                  ≤ ((A.card * A.card : ℕ) : ℝ) := by exact_mod_cast h3
              rw [Nat.cast_mul] at h4
              nlinarith
  have h3 : (A.card : ℝ) * (c / 2 * (A.card : ℝ) ^ 2)
      ≤ (A.card : ℝ) * (((A ×ˢ A).filter
          (fun u => c * (A.card : ℝ) / 2 ≤ (rep A (u.1 - u.2) : ℝ))).card : ℝ) := by
    nlinarith
  exact le_of_mul_le_mul_left h3 hn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L348-L370 (via LTS Wiki)
lemma card_pop_le (A : Finset G) (c : ℝ) :
    ((((A ×ˢ A).image (fun u => u.1 - u.2)).filter
        (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))).card : ℝ) * (c * (A.card : ℝ) / 2)
      ≤ (A.card : ℝ) ^ 2 := by
  have h1 : ∑ x ∈ (A ×ˢ A).image (fun u => u.1 - u.2), rep A x = (A ×ˢ A).card := by
    unfold rep
    exact (Finset.card_eq_sum_card_image (fun u : G × G => u.1 - u.2) (A ×ˢ A)).symm
  have h2 : ∑ x ∈ (A ×ˢ A).image (fun u => u.1 - u.2), (rep A x : ℝ) = (A.card : ℝ) ^ 2 := by
    rw [← Nat.cast_sum, h1, Finset.card_product]
    push_cast
    ring
  calc ((((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))).card : ℝ) * (c * (A.card : ℝ) / 2)
      = ∑ _x ∈ ((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ)), (c * (A.card : ℝ) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ ((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ)), (rep A x : ℝ) :=
        Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    _ ≤ ∑ x ∈ (A ×ˢ A).image (fun u => u.1 - u.2), (rep A x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun x _ _ => Nat.cast_nonneg _)
    _ = (A.card : ℝ) ^ 2 := h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L372-L418 (via LTS Wiki)
lemma quad_count (A P : Finset G) (R : G → G → Prop) [DecidableRel R]
    (hR : ∀ a ∈ A, ∀ b ∈ A, R a b → a - b ∈ P)
    (S : Finset G) (hS : S ⊆ A) (a₁ a₂ : G) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (θ : ℝ) (hθ : 0 ≤ θ)
    (hgood : ∀ x ∈ S, θ ≤ ((cn A R a₁ x).card : ℝ) ∧ θ ≤ ((cn A R a₂ x).card : ℝ)) :
    (S.card : ℝ) * θ ^ 2 ≤
      (((P ×ˢ P ×ˢ P ×ˢ P).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = a₁ - a₂)).card : ℝ) := by
  have hmaps : ((S.sigma (fun x => cn A R a₁ x ×ˢ cn A R a₂ x) : Finset (Σ _ : G, G × G)) :
      Set (Σ _ : G, G × G)).MapsTo
      (fun w : (Σ _ : G, G × G) => (a₁ - w.2.1, w.1 - w.2.1, w.1 - w.2.2, a₂ - w.2.2))
      ((P ×ˢ P ×ˢ P ×ˢ P).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = a₁ - a₂) : Finset (G × G × G × G)) := by
    rintro ⟨x, b, b'⟩ hw
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, mem_cn, mem_cn] at hw
    obtain ⟨hx, ⟨hb, hR1, hR2⟩, ⟨hb', hR3, hR4⟩⟩ := hw
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_product]
      exact ⟨hR a₁ ha₁ b hb hR1, hR x (hS hx) b hb hR2, hR x (hS hx) b' hb' hR4,
        hR a₂ ha₂ b' hb' hR3⟩
    · show a₁ - b - (x - b) + (x - b') - (a₂ - b') = a₁ - a₂
      abel
  have hinj : Set.InjOn
      (fun w : (Σ _ : G, G × G) => (a₁ - w.2.1, w.1 - w.2.1, w.1 - w.2.2, a₂ - w.2.2))
      ((S.sigma (fun x => cn A R a₁ x ×ˢ cn A R a₂ x) : Finset (Σ _ : G, G × G)) :
        Set (Σ _ : G, G × G)) := by
    rintro ⟨x, b, b'⟩ _ ⟨y, e, e'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, _, h4⟩ := h
    have hb : b = e := sub_right_injective h1
    have hb' : b' = e' := sub_right_injective h4
    subst hb hb'
    have hx : x = y := sub_left_injective h2
    subst hx
    rfl
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_sigma] at hcard
  have hcard' : ∑ x ∈ S, (((cn A R a₁ x ×ˢ cn A R a₂ x).card : ℕ) : ℝ) ≤
      (((P ×ˢ P ×ˢ P ×ˢ P).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = a₁ - a₂)).card : ℝ) := by
    exact_mod_cast hcard
  refine le_trans ?_ hcard'
  calc (S.card : ℝ) * θ ^ 2 = ∑ _x ∈ S, θ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S, (((cn A R a₁ x ×ˢ cn A R a₂ x).card : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        rw [Finset.card_product, Nat.cast_mul, sq]
        exact mul_le_mul (hgood x hx).1 (hgood x hx).2 hθ (Nat.cast_nonneg _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L420-L472 (via LTS Wiki)
lemma final_arith (n c m m' Dc Pc : ℝ) (hn : 0 < n) (hc : 0 < c) (hm' : c / 8 * n ≤ m')
    (hmm : m' ≤ m) (hD : 0 ≤ Dc) (hP : 0 ≤ Pc)
    (ha : Dc * (m / 2 * ((c / 2) ^ 2 / 16 * n) ^ 2) ≤ Pc ^ 4)
    (hb : Pc * (c * n / 2) ≤ n ^ 2) :
    Dc ≤ (2 : ℝ) ^ 24 / c ^ 10 * m' := by
  have hm'pos : 0 < m' := lt_of_lt_of_le (by positivity) hm'
  have hPc : Pc * c ≤ 2 * n := by
    have h : (Pc * c) * n ≤ (2 * n) * n := by nlinarith
    exact le_of_mul_le_mul_right h hn
  have hPc4 : Pc ^ 4 * c ^ 4 ≤ 16 * n ^ 4 := by
    have h0 : 0 ≤ Pc * c := by positivity
    calc Pc ^ 4 * c ^ 4 = (Pc * c) ^ 4 := by ring
      _ ≤ (2 * n) ^ 4 := pow_le_pow_left₀ h0 hPc 4
      _ = 16 * n ^ 4 := by ring
  have h1 : Dc * m * c ^ 8 * n ^ 2 ≤ 131072 * n ^ 4 := by
    have h : Dc * (m / 2 * ((c / 2) ^ 2 / 16 * n) ^ 2) * c ^ 4 ≤ Pc ^ 4 * c ^ 4 :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have e : Dc * (m / 2 * ((c / 2) ^ 2 / 16 * n) ^ 2) * c ^ 4
        = Dc * m * c ^ 8 * n ^ 2 / 8192 := by ring
    rw [e] at h
    linarith
  have h2 : Dc * m * c ^ 8 ≤ 131072 * n ^ 2 := by
    have h : (Dc * m * c ^ 8) * n ^ 2 ≤ (131072 * n ^ 2) * n ^ 2 := by
      calc (Dc * m * c ^ 8) * n ^ 2 ≤ 131072 * n ^ 4 := h1
        _ = (131072 * n ^ 2) * n ^ 2 := by ring
    exact le_of_mul_le_mul_right h (by positivity)
  have h3 : c ^ 2 * n ^ 2 ≤ 64 * m' ^ 2 := by
    have h : c * n ≤ 8 * m' := by linarith
    have h0 : 0 ≤ c * n := by positivity
    calc c ^ 2 * n ^ 2 = (c * n) ^ 2 := by ring
      _ ≤ (8 * m') ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = 64 * m' ^ 2 := by ring
  have h4 : Dc * m' * c ^ 10 ≤ 8388608 * m' ^ 2 := by
    have h5 : Dc * m' * c ^ 10 ≤ Dc * m * c ^ 10 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmm hD) (by positivity)
    have h7 : (Dc * m * c ^ 8) * c ^ 2 ≤ (131072 * n ^ 2) * c ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    calc Dc * m' * c ^ 10 ≤ Dc * m * c ^ 10 := h5
      _ = (Dc * m * c ^ 8) * c ^ 2 := by ring
      _ ≤ (131072 * n ^ 2) * c ^ 2 := h7
      _ = 131072 * (c ^ 2 * n ^ 2) := by ring
      _ ≤ 131072 * (64 * m' ^ 2) := by linarith
      _ = 8388608 * m' ^ 2 := by ring
  have h8 : Dc * c ^ 10 ≤ 8388608 * m' := by
    have h : (Dc * c ^ 10) * m' ≤ (8388608 * m') * m' := by
      calc (Dc * c ^ 10) * m' = Dc * m' * c ^ 10 := by ring
        _ ≤ 8388608 * m' ^ 2 := h4
        _ = (8388608 * m') * m' := by ring
    exact le_of_mul_le_mul_right h hm'pos
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h9 : (2 : ℝ) ^ 24 = 16777216 := by norm_num
  rw [h9]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.H4.R1.H2.lean#L474-L556 (via LTS Wiki)
theorem bsg (A : Finset G) (c : ℝ) (hA : A.Nonempty) (hc : 0 < c)
    (hE : c * (A.card : ℝ) ^ 3 ≤ ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)) :
    ∃ A' : Finset G, A' ⊆ A ∧ (c / 8) * (A.card : ℝ) ≤ (A'.card : ℝ) ∧
      (((A' ×ˢ A').image (fun q => q.1 - q.2)).card : ℝ) ≤
        ((2 : ℝ) ^ 24 / c ^ 10) * (A'.card : ℝ) := by
  have hn : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hedges := pop_edges A c hc hA hE
  obtain ⟨A'', hA''A, A', hA'A'', hA'card, hgood⟩ :=
    graph_lemma A (fun a b => c * (A.card : ℝ) / 2 ≤ (rep A (a - b) : ℝ)) (c / 2)
      (by positivity) hA hedges
  have hA'A : A' ⊆ A := hA'A''.trans hA''A
  have hA'card' : c / 8 * (A.card : ℝ) ≤ (A'.card : ℝ) := by linarith
  refine ⟨A', hA'A, hA'card', ?_⟩
  have hθ : (0 : ℝ) ≤ (c / 2) ^ 2 / 16 * (A.card : ℝ) := by positivity
  -- popular differences
  have hR : ∀ a ∈ A, ∀ b ∈ A, c * (A.card : ℝ) / 2 ≤ (rep A (a - b) : ℝ) →
      a - b ∈ ((A ×ˢ A).image (fun u => u.1 - u.2)).filter
        (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ)) := by
    intro a ha b hb h
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, h⟩
  -- every difference of A' has many representations by quadruples of popular differences
  have hfib : ∀ d ∈ (A' ×ˢ A').image (fun q : G × G => q.1 - q.2),
      (A''.card : ℝ) / 2 * ((c / 2) ^ 2 / 16 * (A.card : ℝ)) ^ 2 ≤
      ((((((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ)))).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 = d)).card : ℝ) := by
    intro d hd
    obtain ⟨⟨a₁, a₂⟩, ha, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp ha
    have hq := quad_count A _ (fun a b => c * (A.card : ℝ) / 2 ≤ (rep A (a - b) : ℝ)) hR
      (A''.filter (fun x =>
          (c / 2) ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A
            (fun a b => c * (A.card : ℝ) / 2 ≤ (rep A (a - b) : ℝ)) a₁ x).card : ℝ) ∧
          (c / 2) ^ 2 / 16 * (A.card : ℝ) ≤ ((cn A
            (fun a b => c * (A.card : ℝ) / 2 ≤ (rep A (a - b) : ℝ)) a₂ x).card : ℝ)))
      ((Finset.filter_subset _ _).trans hA''A) a₁ a₂ (hA'A ha₁) (hA'A ha₂) _ hθ
      (fun x hx => (Finset.mem_filter.mp hx).2)
    have hS := hgood a₁ ha₁ a₂ ha₂
    refine le_trans ?_ hq
    exact mul_le_mul_of_nonneg_right hS (by positivity)
  -- sum over the differences
  have hsum := Finset.sum_le_sum hfib
  rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum,
    Finset.sum_card_fiberwise_eq_card_filter] at hsum
  have hle := Finset.card_le_card (Finset.filter_subset
    (fun q : G × G × G × G => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 ∈
      (A' ×ˢ A').image (fun q : G × G => q.1 - q.2))
    ((((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ)))))
  rw [Finset.card_product, Finset.card_product, Finset.card_product] at hle
  have hle' : ((((((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))) ×ˢ
        (((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ)))).filter
        (fun q => q.1 - q.2.1 + q.2.2.1 - q.2.2.2 ∈
          (A' ×ˢ A').image (fun q : G × G => q.1 - q.2))).card : ℝ)
      ≤ ((((A ×ˢ A).image (fun u => u.1 - u.2)).filter
          (fun x => c * (A.card : ℝ) / 2 ≤ (rep A x : ℝ))).card : ℝ) ^ 4 := by
    have h := (Nat.cast_le (α := ℝ)).mpr hle
    push_cast at h
    calc _ ≤ _ := h
      _ = _ := by ring
  exact final_arith (A.card : ℝ) c (A''.card : ℝ) (A'.card : ℝ) _ _ hn hc hA'card'
    (by exact_mod_cast Finset.card_le_card hA'A'') (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (le_trans hsum hle') (card_pop_le A c)

end Additive

end E142BSG

open Finset
open scoped Pointwise

-- Map each progression to its endpoints. Their sum lies in the doubled
-- copy of A, so the restricted-sum form of Cauchy applies directly.
private lemma rich_energy (A : Finset ℕ) :
    ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card ^ 2 ≤
    A.card * addEnergy (A.image (Nat.castRingHom ℤ)) (A.image (Nat.castRingHom ℤ)) := by
  let T := A.image (Nat.castRingHom ℤ)
  let D := A.image (fun a : ℕ => 2 * (a : ℤ))
  let P := (A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)
  let Q := (T ×ˢ T).filter (fun p => p.1 + p.2 ∈ D)
  have hc : P.card ≤ Q.card := by
    refine card_le_card_of_injOn (fun p => ((p.1 : ℤ), 2 * (p.2 : ℤ) - p.1)) ?_ ?_
    · intro p hp
      obtain ⟨hp', hlt, hm⟩ := mem_filter.mp hp
      obtain ⟨hx, hy⟩ := mem_product.mp hp'
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_image.mpr ⟨p.1, hx, rfl⟩, ?_⟩, ?_⟩
      · refine mem_image.mpr ⟨2 * p.2 - p.1, hm, ?_⟩
        change ((2 * p.2 - p.1 : ℕ) : ℤ) = 2 * p.2 - p.1
        omega
      · exact mem_image.mpr ⟨p.2, hy, by dsimp; omega⟩
    · rintro ⟨x, y⟩ _ ⟨x', y'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      omega
  exact (Nat.pow_le_pow_left hc 2).trans
    ((card_sq_le_card_mul_addEnergy T T D).trans
      (Nat.mul_le_mul_right _ card_image_le))

-- Plünnecke in the subtraction form gives four positive summands by
-- bounding the growth of B from the size of B - B.
private lemma four_sum (B : Finset ℤ) (hb : B.Nonempty) (K : ℝ) (hk : 2 ≤ K)
    (hd : ((B - B).card : ℝ) ≤ 2 ^ 24 / (1 / K ^ 2) ^ 10 * B.card) :
    ((B + B + B + B).card : ℝ) ≤ (B.card : ℝ) * K ^ 176 := by
  have hk0 : 0 < K := by linarith
  have hb0 : 0 < (B.card : ℝ) := by exact_mod_cast hb.card_pos
  have hr : ((B - B).card : ℝ) / B.card ≤ K ^ 44 := by
    refine (div_le_iff₀ hb0).mpr (hd.trans (mul_le_mul_of_nonneg_right ?_ hb0.le))
    calc
      _ = (2 : ℝ) ^ 24 * K ^ 20 := by
        rw [one_div, inv_pow, div_inv_eq_mul, ← pow_mul]
      _ ≤ K ^ 24 * K ^ 20 := by gcongr
      _ = K ^ 44 := (pow_add K 24 20).symm
  have hpr := pluennecke_ruzsa_inequality_nsmul_sub hb B 4
  have hpr' := (NNRat.cast_le (K := ℝ)).mpr hpr
  push_cast at hpr'
  have hfour : 4 • B = B + B + B + B := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, succ_nsmul, show (3 : ℕ) = 2 + 1 from rfl,
      succ_nsmul, two_nsmul]
  rw [hfour] at hpr'
  refine hpr'.trans ?_
  rw [mul_comm (B.card : ℝ), show (176 : ℕ) = 44 * 4 from rfl, pow_mul]
  gcongr

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H1_R2.H1 := by
  refine ⟨176, ?_⟩
  intro N A K hK hA hP
  let P := (A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)
  let f := Nat.castRingHom ℤ
  let T := A.image f
  have hf : Function.Injective f := Nat.cast_injective
  have ht : T.card = A.card := card_image_of_injective A hf
  have hK0 : 0 < K := by linarith
  have hN : (A.card : ℝ) ≤ N := by exact_mod_cast hA
  have hp : (N : ℝ) ^ 2 / K < P.card := hP
  have hpA : (P.card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    have hu : P.card ≤ (A ×ˢ A).card := card_filter_le _ _
    rw [card_product, ← sq] at hu
    exact_mod_cast hu
  have hp0 : 0 < (P.card : ℝ) := lt_of_le_of_lt (by positivity) hp
  have ha0 : (0 : ℝ) < A.card := by
    by_contra! h
    have h0 := le_antisymm h (Nat.cast_nonneg _)
    rw [h0] at hpA
    linarith
  have hn0 := lt_of_lt_of_le ha0 hN
  have hlarge : (N : ℝ) / K ≤ A.card := by
    apply le_of_mul_le_mul_left _ hn0
    rw [← mul_div_assoc, ← sq]
    exact hp.le.trans (hpA.trans (by rw [sq];gcongr))
  have hc : (P.card : ℝ) ^ 2 ≤ (A.card : ℝ) * addEnergy T T := by
    exact_mod_cast (show P.card ^ 2 ≤ A.card * addEnergy T T from rich_energy A)
  have he : 1 / K ^ 2 * (T.card : ℝ) ^ 3 ≤ (addEnergy T T : ℝ) := by
    rw [ht]
    apply le_of_mul_le_mul_left _ ha0
    calc
      _ = ((A.card : ℝ) ^ 2 / K) ^ 2 := by rw [div_pow]; ring
      _ ≤ (P.card : ℝ) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity)
          ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hN 2) hK0.le).trans hp.le) 2
      _ ≤ _ := hc
  have ht0 : T.Nonempty := card_pos.mp (by rw [ht]; exact_mod_cast ha0)
  rw [addEnergy_eq_card_filter] at he
  obtain ⟨B,hsub,hsize,hd⟩ := E142BSG.bsg T (1 / K ^ 2) ht0 (by positivity) he
  rw [ht] at hsize
  rw [image_sub_product] at hd
  have hb0 : 0 < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hsize
  have hb : B.Nonempty := card_pos.mp (by exact_mod_cast hb0)
  let S := A.filter fun x => f x ∈ B
  have hs : S ⊆ A := filter_subset _ _
  have hsB : S.image f = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp ha).2
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (hsub hx)
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,hx⟩, rfl⟩
  have hsB' : S.card = B.card := (card_image_of_injective S hf).symm.trans (congrArg card hsB)
  refine ⟨S,hs,?_,?_⟩
  · rw [hsB']
    have hk1 : 1 ≤ K := by linarith
    have hpow : 8 * K ^ 3 ≤ K ^ 176 := by
      calc
        _ ≤ K ^ 3 * K ^ 3 := mul_le_mul_of_nonneg_right
          (by rw [show (8 : ℝ) = 2 ^ 3 by norm_num]; exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK 3) (by positivity)
        _ = K ^ 6 := (pow_add K 3 3).symm
        _ ≤ _ := pow_le_pow_right₀ hk1 (by decide)
    calc
      _ ≤ (N : ℝ) / (8 * K ^ 3) := by gcongr
      _ = (1 / K ^ 2 / 8) * (N / K) := by ring
      _ ≤ (1 / K ^ 2 / 8) * A.card := by gcongr
      _ ≤ _ := hsize
  · rw [← card_image_of_injective (S + S + S + S) hf, image_add f, image_add f, image_add f, hsB]
    refine (four_sum B hb K hK hd).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← hsB']
    exact_mod_cast (card_le_card hs).trans hA
