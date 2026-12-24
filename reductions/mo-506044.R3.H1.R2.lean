import OMAReductions.R_mo_506044_R3
import Mathlib

/-!
# Sharp fourth moment for sparse slices

Erase one edge at a time to control the diagonal term of the square of a
block score. For the mixed term, count the overlaps of ordered pairs of
distinct edges. This gives a sufficient threshold of order k^4 for the
single-edge weighting, including v ≥ 15 for triples.
-/

-- Credit: @Falcury
namespace OMA.R_mo_506044_R3_H1_R2

open OMA.S_mo_506044 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/47720e717a2b732de1be6f1b5f98e4b5948bf838/proofs/mo-506044.R2.H2.lean#L20-L205 (via LTS Wiki)
-- Adapted by inlining the three auxiliary definitions.
private lemma sum_overlap {ι ι' : Type*} [DecidableEq ι'] (B : Finset ι) (E : Finset ι')
    (I : ι → Finset ι') (hI : ∀ t ∈ B, I t ⊆ E) (g : ι' → ι' → ℝ) :
    (∑ t ∈ B, ∑ e ∈ I t, ∑ f ∈ I t, g e f) =
      ∑ e ∈ E, ∑ f ∈ E, (((B.filter fun t => e ∈ I t ∧ f ∈ I t).card) : ℝ) * g e f := by
  calc
    _ = ∑ t ∈ B, ∑ e ∈ E, ∑ f ∈ E, if e ∈ I t ∧ f ∈ I t then g e f else 0 := by
      apply sum_congr rfl
      intro t ht
      rw [← sum_subset (hI t ht) (f := fun e => ∑ f ∈ E,
        if e ∈ I t ∧ f ∈ I t then g e f else 0) (by intro e _ he; simp [he])]
      apply sum_congr rfl
      intro e he
      simp only [he, true_and]
      rw [← sum_filter]
      rw [filter_mem_eq_inter, inter_eq_right.mpr (hI t ht)]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      rw [← sum_filter]
      simp

private lemma union_star_card {v k : ℕ} (s : Finset (Fin v)) :
    (((univ : Finset (Fin v)).powersetCard k).filter (s ⊆ ·)).card =
      if s.card ≤ k then (v - s.card).choose (k - s.card) else 0 := by
  classical
  split_ifs with h
  · simpa using card_filter_powersetCard_subset s univ k (subset_univ s) h
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht, hs⟩ := mem_filter.mp ht
    exact h ((card_le_card hs).trans_eq (mem_powersetCard.mp ht).2)

private lemma overlap_union {v k : ℕ} {e f : Finset (Fin v)}
    (he : e.card = 2) (hf : f.card = 2) :
    ((((univ : Finset (Fin v)).powersetCard k).filter fun t => e ∈ t.powersetCard 2 ∧ f ∈ t.powersetCard 2).card : ℝ) = (((univ : Finset (Fin v)).powersetCard k).filter (e ∪ f ⊆ ·)).card := by
  classical
  have h : (((univ : Finset (Fin v)).powersetCard k).filter fun t => e ∈ t.powersetCard 2 ∧ f ∈ t.powersetCard 2) =
      ((univ : Finset (Fin v)).powersetCard k).filter (e ∪ f ⊆ ·) := by
    ext t
    simp [mem_powersetCard, he, hf, union_subset_iff]
  rw [h]

private lemma inter_card_lt_two {α : Type*} [DecidableEq α] {e f : Finset α}
    (he : e.card = 2) (hf : f.card = 2) (hne : e ≠ f) : (e ∩ f).card < 2 := by
  by_contra! h
  exact hne ((eq_of_subset_of_card_le inter_subset_left (he ▸ h)).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (hf ▸ h)))

private lemma overlap_eq {v k : ℕ} (hk : 3 ≤ k)
    {e f : Finset (Fin v)} (he : e.card = 2) (hf : f.card = 2) :
    let N : ℝ := (v-2).choose (k-2)
    let c₃ : ℝ := (v-3).choose (k-3)
    let c₄ : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
    ((((univ : Finset (Fin v)).powersetCard k).filter fun t => e ∈ t.powersetCard 2 ∧ f ∈ t.powersetCard 2).card : ℝ) =
      (N - 2 * c₃ + c₄) * (if e = f then 1 else 0) +
        (c₃ - c₄) * ((e ∩ f).card : ℝ) + c₄ := by
  classical
  dsimp only
  rw [overlap_union he hf, union_star_card]
  by_cases h : e = f
  · subst f
    simp [he, show 2 ≤ k by omega]
    ring
  have hint := inter_card_lt_two he hf h
  have hu := card_union_add_card_inter e f
  rw [he, hf] at hu
  rcases (show (e ∩ f).card = 0 ∨ (e ∩ f).card = 1 by omega) with hi | hi
  · have hcard : (e ∪ f).card = 4 := by omega
    rw [hcard, hi]
    simp [h]
  · have hcard : (e ∪ f).card = 3 := by omega
    simp [hcard, hi, h, hk]

private lemma overlap_bound {v k : ℕ} (hk : 3 ≤ k)
    {e f : Finset (Fin v)} (he : e.card = 2) (hf : f.card = 2) (hne : e ≠ f)
    (h₄ : (if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0) ≤ ((v-3).choose (k-3) : ℝ)) :
    ((((univ : Finset (Fin v)).powersetCard k).filter fun t => e ∈ t.powersetCard 2 ∧ f ∈ t.powersetCard 2).card : ℝ) ≤ ((v-3).choose (k-3) : ℝ) := by
  have hi := inter_card_lt_two he hf hne
  rw [overlap_eq hk he hf, if_neg hne]
  rcases (show (e ∩ f).card = 0 ∨ (e ∩ f).card = 1 by omega) with hh | hh
  · simpa [hh] using h₄
  · simp [hh]

private lemma intersection_form {α : Type*} [Fintype α] [DecidableEq α]
    (E : Finset (Finset α)) (w : Finset α → ℝ) :
    (∑ e ∈ E, ∑ f ∈ E, ((e ∩ f).card : ℝ) * (w e * w f)) =
      ∑ x : α, (∑ e ∈ E, if x ∈ e then w e else 0)^2 := by
  symm
  simp only [pow_two, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  calc
    _ = ∑ x : α, if x ∈ e ∩ f then w e * w f else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases he : x ∈ e <;> by_cases hf : x ∈ f <;> simp [he, hf]
    _ = _ := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      simp

private lemma sum_diagonal {α : Type*} [DecidableEq α] (E : Finset α)
    (g : α → α → ℝ) :
    (∑ e ∈ E, ∑ f ∈ E, if e = f then g e f else 0) = ∑ e ∈ E, g e e := by
  apply sum_congr rfl
  intro e he
  simp [he]

/-- The vertex and constant parts of the pair incidence form are nonnegative. -/
private lemma second_bound {v k : ℕ} (hk : 3 ≤ k) (w : Finset (Fin v) → ℝ) :
    let E := (univ : Finset (Fin v)).powersetCard 2
    let N : ℝ := (v-2).choose (k-2)
    let c₃ : ℝ := (v-3).choose (k-3)
    let c₄ : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
    c₄ ≤ c₃ →
    (N - 2*c₃) * (∑ e ∈ E, w e ^ 2) ≤ moment k 2 w := by
  classical
  dsimp only
  intro h₄
  let E := (univ : Finset (Fin v)).powersetCard 2
  let N : ℝ := (v-2).choose (k-2)
  let c₃ : ℝ := (v-3).choose (k-3)
  let c₄ : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
  have hI (t : Finset (Fin v)) (_ : t ∈ (univ : Finset (Fin v)).powersetCard k) : t.powersetCard 2 ⊆ E :=
    powersetCard_mono (subset_univ _)
  have hc (e : Finset (Fin v)) (he : e ∈ E) : e.card = 2 :=
    (mem_powersetCard.mp he).2
  change (N - 2*c₃) * (∑ e ∈ E, w e ^ 2) ≤ ∑ t ∈ (univ : Finset (Fin v)).powersetCard k, (∑ e ∈ t.powersetCard 2, w e)^2
  simp only [pow_two, sum_mul_sum] at ⊢
  rw [sum_overlap _ E _ hI]
  have hform :
      (∑ e ∈ E, ∑ f ∈ E, ((((univ : Finset (Fin v)).powersetCard k).filter fun t => e ∈ t.powersetCard 2 ∧ f ∈ t.powersetCard 2).card : ℝ) * (w e * w f)) =
        (N - 2*c₃ + c₄) * (∑ e ∈ E, w e * w e) +
          (c₃-c₄) * (∑ x : Fin v, (∑ e ∈ E, if x ∈ e then w e else 0)^2) +
          c₄ * (∑ e ∈ E, w e)^2 := by
    calc
      _ = ∑ e ∈ E, ∑ f ∈ E,
          ((N - 2*c₃ + c₄) * (if e = f then 1 else 0) +
            (c₃-c₄) * ((e ∩ f).card : ℝ) + c₄) * (w e * w f) := by
        apply sum_congr rfl
        intro e he
        apply sum_congr rfl
        intro f hf
        rw [overlap_eq hk (hc e he) (hc f hf)]
      _ = _ := by
        simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
        rw [intersection_form]
        simp only [ite_mul, one_mul, zero_mul, sum_diagonal, pow_two, sum_mul_sum]
        simp only [mul_sum]
  rw [hform]
  have hc₄ : 0 ≤ c₄ := by dsimp [c₄]; split <;> positivity
  have hS : 0 ≤ ∑ e ∈ E, w e * w e := sum_nonneg fun e _ => mul_self_nonneg (w e)
  have hV : 0 ≤ ∑ x : Fin v, (∑ e ∈ E, if x ∈ e then w e else 0)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  change c₄ ≤ c₃ at h₄
  nlinarith only [mul_nonneg hc₄ hS, mul_nonneg (sub_nonneg.mpr h₄) hV,
    mul_nonneg hc₄ (sq_nonneg (∑ e ∈ E, w e))]

private lemma split_diagonal {α : Type*} [DecidableEq α] (E : Finset α)
    (g : α → α → ℝ) :
    (∑ e ∈ E, ∑ f ∈ E, g e f) =
      (∑ e ∈ E, ∑ f ∈ E, if e = f then 0 else g e f) + ∑ e ∈ E, g e e := by
  rw [← sum_diagonal E g, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro f _
  by_cases h : e = f <;> simp [h]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/47720e717a2b732de1be6f1b5f98e4b5948bf838/reductions/mo-506044.R2.lean#L38-L58 (via LTS Wiki)
lemma cardinal_star {v k : ℕ} (A : Finset (Fin v)) (hc : A.card = 2) (hk : 2 ≤ k) :
    (((Finset.univ : Finset (Fin v)).powersetCard k).filter (A ⊆ ·)).card = (v-2).choose (k-2) := by
  rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (hc ▸ hk), hc]
  simp

lemma single_moment {v k : ℕ} (A : Finset (Fin v)) (hc : A.card = 2) (hk : 2 ≤ k)
    (j : ℕ) (hj : j ≠ 0) : moment k j (twoClass A 0 0) = ((v-2).choose (k-2) : ℝ) := by
  classical
  have hscore (t : Finset (Fin v)) : (∑ e ∈ t.powersetCard 2, twoClass A 0 0 e) =
      if A ⊆ t then 1 else 0 := by
    calc
      _ = ∑ e ∈ t.powersetCard 2, (if A = e then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl; intro e he
        have hec := (Finset.mem_powersetCard.mp he).2
        by_cases h : e ⊆ A
        · have eq := Finset.eq_of_subset_of_card_le h (by omega); simp [twoClass, eq]
        · have ne : A ≠ e := fun eq => h (eq ▸ Finset.Subset.rfl)
          simp [twoClass, h, ne]
      _ = _ := by simp [hc]
  simp only [moment, hscore, ite_pow, one_pow, zero_pow hj]
  rw [← cardinal_star A hc hk]; simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/47720e717a2b732de1be6f1b5f98e4b5948bf838/proofs/mo-506044.R1.H1.lean#L6-L96 (via LTS Wiki)
private theorem chooseReal (n : ℕ) : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h := Nat.add_one_mul_choose_eq n 1
    rw [Nat.choose_one_right] at h
    have hr : ((n : ℝ) + 1) * (n : ℝ) = ((n + 1).choose 2 : ℝ) * 2 := by
      exact_mod_cast h
    push_cast
    nlinarith

private theorem pairSum {v : ℕ} (W A : Finset (Fin v)) (α β : ℝ) :
    (∑ e ∈ W.powersetCard 2, twoClass A α β e) =
      α * (W.card.choose 2 : ℝ) + (1 - α) * ((W ∩ A).card.choose 2 : ℝ) +
        (β - α) * ((W \ A).card.choose 2 : ℝ) := by
  classical
  have sub : (W.powersetCard 2).filter (fun e => e ⊆ A) = (W ∩ A).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  have dis : (W.powersetCard 2).filter (fun e => Disjoint e A) = (W \ A).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    tauto
  calc
    _ = ∑ e ∈ W.powersetCard 2,
        (α + (if e ⊆ A then 1 - α else 0) + (if Disjoint e A then β - α else 0)) := by
      apply sum_congr rfl
      intro e he
      by_cases hs : e ⊆ A
      · have hd : ¬ Disjoint e A := by
          intro hd
          have hempty := disjoint_self.mp (hd.mono_right hs)
          have hcard := (mem_powersetCard.mp he).2
          simp [hempty] at hcard
        simp [twoClass, hs, hd]
      · by_cases hd : Disjoint e A <;> simp [twoClass, hs, hd]
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sub, dis]
      simp only [sum_const, nsmul_eq_mul, card_powersetCard]
      ring

private theorem boundary : ∀ v k : ℕ, 2 ≤ k → k ≤ v → (k = 2 ∨ v ≤ k + 2) →
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
    moment k 4 (twoClass A α β) = (moment k 2 (twoClass A α β)) ^ 2 := by
  classical
  intro v k hk hv hb
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := k)
    (by simpa using hv)
  let α : ℝ := -((k : ℝ) - 2) / 2
  let β : ℝ := ((k : ℝ) - 2) * ((k : ℝ) - 1) / 2
  let C : ℝ := (k.choose 2 : ℝ)
  have hC : 0 < C := by
    change (0 : ℝ) < (k.choose 2 : ℝ)
    exact_mod_cast Nat.choose_pos hk
  have sumAt (W : Finset (Fin v)) (hW : W.card = k) :
      (∑ e ∈ W.powersetCard 2, twoClass A α β e) = if W = A then C else 0 := by
    let j := (W \ A).card
    have hjs : j ≤ k := (card_le_card sdiff_subset).trans_eq hW
    have hjc : (W ∩ A).card + j = k := (card_inter_add_card_sdiff W A).trans hW
    have hjv : j ≤ v - k := by
      have hd : W \ A ⊆ univ \ A := sdiff_subset_sdiff_left A (subset_univ W)
      simpa [j, card_sdiff_of_subset (subset_univ A), hA] using card_le_card hd
    have hj : j ≤ 2 := by rcases hb with rfl | h <;> omega
    have hz : j = 0 ↔ W = A := by
      constructor
      · intro h
        have hs : W ⊆ A := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h)
        exact eq_of_subset_of_card_le hs (by rw [hA, hW])
      · rintro rfl
        simp [j]
    rw [pairSum, hW]
    have hh : ((W ∩ A).card : ℝ) + (j : ℝ) = (k : ℝ) := by exact_mod_cast hjc
    have hi : ((W ∩ A).card : ℝ) = (k : ℝ) - (j : ℝ) := by linarith
    change α * (k.choose 2 : ℝ) + (1 - α) * ((W ∩ A).card.choose 2 : ℝ) +
        (β - α) * (j.choose 2 : ℝ) = _
    unfold C
    simp only [chooseReal, hi, ← hz, α, β]
    interval_cases j <;> norm_num <;> ring
  have hmoment (p : ℕ) (hp : p ≠ 0) : moment k p (twoClass A α β) = C ^ p := by
    unfold moment
    calc
      _ = ∑ W ∈ (univ : Finset (Fin v)).powersetCard k, (if W = A then C ^ p else 0) := by
        apply sum_congr rfl
        intro W hW
        rw [sumAt W (mem_powersetCard.mp hW).2]
        split_ifs <;> simp [hp]
      _ = _ := by simp [hA]
  refine ⟨A, α, β, ?_, ?_⟩
  · rw [hmoment 2 (by decide)]
    positivity
  · rw [hmoment 4 (by decide), hmoment 2 (by decide)]
    ring

private lemma off_eq {α : Type*} [DecidableEq α] (I : Finset α)
    (g : α → α → ℝ) :
    (∑ p ∈ I.offDiag, g p.1 p.2) =
      ∑ e ∈ I, ∑ f ∈ I, if e = f then 0 else g e f := by
  have he : I.offDiag = (I ×ˢ I).filter fun p => p.1 ≠ p.2 := by
    ext p
    simp [and_assoc]
  rw [he, sum_filter, sum_product]
  simp only [ne_eq, ite_not]

private lemma off_sq {α : Type*} [DecidableEq α] (I : Finset α) (w : α → ℝ) :
    (∑ p ∈ I.offDiag, w p.1 * w p.2) =
      (∑ e ∈ I, w e)^2 - ∑ e ∈ I, w e^2 := by
  rw [off_eq I (fun e f => w e * w f),eq_sub_iff_add_eq]
  simp only [pow_two, sum_mul_sum]
  exact (split_diagonal I (fun e f => w e * w f)).symm

/-- Sum over incidences in either order. -/
private lemma reverse_sum {ι α : Type*} [DecidableEq α] (B : Finset ι) (E : Finset α)
    (I : ι → Finset α) (hI : ∀ t ∈ B, I t ⊆ E) (g : ι → α → ℝ) :
    (∑ t ∈ B, ∑ e ∈ I t, g t e) =
      ∑ e ∈ E, ∑ t ∈ B with e ∈ I t, g t e := by
  simp only [sum_filter]
  rw [sum_comm (s := E)]
  apply sum_congr rfl
  intro t ht
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hI t ht)]

/-- Bound the squared norm of an incidence matrix by the maximum
row sum of its product with its transpose. -/
private lemma row_bound {ι α : Type*} [DecidableEq α] (B : Finset ι) (E : Finset α)
    (I : ι → Finset α) (hI : ∀ t ∈ B, I t ⊆ E) (g : α → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (row : ∀ t ∈ B, (∑ e ∈ I t, ((B.filter fun s => e ∈ I s).card : ℝ)) ≤ L) :
    (∑ t ∈ B, (∑ e ∈ I t, g e)^2) ≤ L * ∑ e ∈ E, g e^2 := by
  let X := fun t => ∑ e ∈ I t, g e
  let F := fun e => B.filter fun t => e ∈ I t
  let Y := fun e => ∑ t ∈ F e, X t
  have eq : (∑ t ∈ B, X t ^ 2) = ∑ e ∈ E, g e * Y e := by
    calc
      _ = ∑ t ∈ B, ∑ e ∈ I t, g e * X t := by simp only [← sum_mul, pow_two, X]
      _ = _ := by rw [reverse_sum B E I hI (fun t e => g e * X t)]; simp [Y,F,mul_sum]
  have bd : (∑ e ∈ E, Y e ^ 2) ≤ L * ∑ t ∈ B, X t ^ 2 := by
    calc
      _ ≤ ∑ e ∈ E, ∑ t ∈ F e, (F e).card * X t ^ 2 := by
        apply sum_le_sum
        intro e _
        rw [← mul_sum]
        exact sq_sum_le_card_mul_sum_sq
      _ = ∑ t ∈ B, ∑ e ∈ I t, (F e).card * X t ^ 2 :=
        (reverse_sum B E I hI (fun t e => (F e).card * X t ^ 2)).symm
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun t ht => by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row t ht) (sq_nonneg _)
  have hc := (sum_mul_sq_le_sq_mul_sq E g Y).trans
    (mul_le_mul_of_nonneg_left bd (sum_nonneg fun _ _ => sq_nonneg _))
  rw [← eq, ← mul_assoc, mul_comm _ L, pow_two] at hc
  change (∑ t ∈ B, X t ^ 2) ≤ _
  rcases (sum_nonneg (s := B) (fun t _ => sq_nonneg (X t))).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hL (sum_nonneg fun _ _ => sq_nonneg _)
  exact le_of_mul_le_mul_right hc h

/-- Restrict to blocks containing e. Erasing e before applying the
second moment lower bound controls all the other blocks at once. -/
private lemma erase_edge {ι α : Type*} [DecidableEq α] (B : Finset ι) (E : Finset α)
    (I : ι → Finset α) (w : α → ℝ) (q b : ℝ)
    (size : ∀ t ∈ B, ((I t).card : ℝ) = q)
    (low : ∀ u : α → ℝ, b * (∑ e ∈ E, u e^2) ≤ ∑ t ∈ B, (∑ e ∈ I t, u e)^2)
    (e : α) (he : e ∈ E) :
    (∑ t ∈ B with e ∈ I t, (∑ f ∈ I t, w f)^2) ≤
      (∑ t ∈ B, (∑ f ∈ I t, w f)^2) - b * ((∑ f ∈ E, w f ^ 2) - w e ^ 2) +
      (q-1) * ∑ t ∈ B with e ∈ I t, ((∑ f ∈ I t, w f^2) - w e^2) := by
  let u := fun f => if f = e then (0 : ℝ) else w f
  have cut : (∑ f ∈ E, u f^2) = (∑ f ∈ E, w f ^ 2) - w e ^ 2 := by
    rw [← sum_erase_eq_sub he]
    conv_lhs => rw [← sum_erase_add _ _ he]
    rw [show u e = 0 by simp [u],zero_pow (by decide : 2 ≠ 0),add_zero]
    apply sum_congr rfl
    intro f hf
    simp [u,(mem_erase.mp hf).1]
  have hu := low u
  rw [cut] at hu
  suffices hh : (∑ t ∈ B with e ∈ I t, (∑ f ∈ I t, w f)^2) +
      (∑ t ∈ B, (∑ f ∈ I t, u f)^2) ≤
      (∑ t ∈ B, (∑ f ∈ I t, w f)^2) +
      (q-1) * ∑ t ∈ B with e ∈ I t, ((∑ f ∈ I t, w f^2) - w e^2) by linarith
  rw [mul_sum, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  by_cases h : e ∈ I t
  · rw [if_pos h, if_pos h, add_le_add_iff_left]
    have eq : (∑ f ∈ I t, u f) = ∑ f ∈ (I t).erase e, w f := by
      conv_lhs => rw [← sum_erase_add _ _ h]
      simp only [show u e = 0 by simp [u], add_zero]
      exact sum_congr rfl fun f hf => if_neg (mem_erase.mp hf).1
    have card : (((I t).erase e).card : ℝ) = q-1 := by
      have := card_pos.mpr ⟨e,h⟩
      rw [card_erase_of_mem h,Nat.cast_sub (by omega),size t ht,Nat.cast_one]
    rw [eq,← sum_erase_eq_sub h,← card]
    exact sq_sum_le_card_mul_sum_sq
  · have eq : (∑ f ∈ I t, u f) = ∑ f ∈ I t, w f := by
      exact sum_congr rfl fun f hf => if_neg (fun eq : f = e => h (eq ▸ hf))
    simp [h,eq]

private lemma diagonal_bound {ι α : Type*} [DecidableEq α] (B : Finset ι) (E : Finset α)
    (I : ι → Finset α) (hI : ∀ t ∈ B, I t ⊆ E) (w : α → ℝ) (q b : ℝ)
    (size : ∀ t ∈ B, ((I t).card : ℝ) = q)
    (low : ∀ u : α → ℝ, b * (∑ e ∈ E, u e^2) ≤ ∑ t ∈ B, (∑ e ∈ I t, u e)^2) :
    let S t := ∑ e ∈ I t, w e
    let A t := ∑ e ∈ I t, w e^2
    let D := ∑ e ∈ E, w e^2
    (∑ t ∈ B, A t * S t^2) ≤
      D * (∑ t ∈ B, S t^2) - b * (D^2 - ∑ e ∈ E, w e^4) +
      (q-1) * ∑ t ∈ B, (A t^2 - ∑ e ∈ I t, w e^4) := by
  intro S A D
  let R := ∑ t ∈ B, S t^2
  have one (e : α) (he : e ∈ E) :
      (∑ t ∈ B with e ∈ I t, w e ^ 2 * S t ^ 2) ≤
      w e ^ 2 * R - b * (w e ^ 2 * D - w e ^ 4) +
      (q-1) * ∑ t ∈ B with e ∈ I t, w e ^ 2 * (A t - w e ^ 2) := by
    rw [← mul_sum, ← mul_sum]
    have := mul_le_mul_of_nonneg_left (erase_edge B E I w q b size low e he) (sq_nonneg (w e))
    change w e ^ 2 * _ ≤ w e ^ 2 * (R - b * (D - w e ^ 2) +
      (q-1) * ∑ t ∈ B with e ∈ I t, (A t - w e ^ 2)) at this
    exact this.trans_eq (by ring)
  have agg := sum_le_sum one
  rw [← reverse_sum B E I hI (fun t e => w e ^ 2 * S t ^ 2),
    sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ← mul_sum,
    ← reverse_sum B E I hI (fun t e => w e ^ 2 * (A t - w e ^ 2)),
    sum_sub_distrib, ← sum_mul] at agg
  have agg2 (t : ι) :
      (∑ e ∈ I t, w e ^ 2 * (A t - w e ^ 2)) = A t^2 - ∑ e ∈ I t, w e^4 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← pow_add, A]
    ring
  simp only [agg2, ← sum_mul] at agg
  rw [show D^2 = D*D from pow_two D]
  exact agg

/-- The diagonal of the incidence product contributes N times the
fourth powers. Its off-diagonal entries are bounded by d. -/
private lemma overlaps_sq {ι α : Type*} [DecidableEq α] (B : Finset ι) (E : Finset α)
    (I : ι → Finset α) (hI : ∀ t ∈ B, I t ⊆ E) (w : α → ℝ) (N d : ℝ)
    (diag : ∀ e ∈ E, ((B.filter fun t => e ∈ I t).card : ℝ) = N)
    (other : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      ((B.filter fun t => e ∈ I t ∧ f ∈ I t).card : ℝ) ≤ d) :
    (∑ t ∈ B, ∑ e ∈ I t, w e ^ 4) = N * (∑ e ∈ E, w e ^ 4) ∧
    (∑ t ∈ B, ((∑ e ∈ I t, w e ^ 2)^2 - ∑ e ∈ I t, w e ^ 4)) ≤
      d * ((∑ e ∈ E, w e ^ 2)^2 - ∑ e ∈ E, w e ^ 4) := by
  constructor
  · rw [reverse_sum B E I hI (fun _ e => w e ^ 4),mul_sum]
    exact sum_congr rfl fun e he => by rw [sum_const,nsmul_eq_mul,diag e he]
  have id (s : Finset α) : (∑ e ∈ s, w e ^ 2)^2 - ∑ e ∈ s, w e ^ 4 =
      ∑ e ∈ s, ∑ f ∈ s, if e = f then 0 else w e ^ 2 * w f ^ 2 := by
    rw [sub_eq_iff_eq_add, sq (∑ e ∈ s, w e ^ 2),sum_mul_sum,
      split_diagonal s (fun e f => w e ^ 2 * w f ^ 2)]
    simp only [← pow_add]
  simp_rw [id]
  rw [sum_overlap B E I hI (fun e f => if e = f then 0 else w e ^ 2 * w f ^ 2),
    mul_sum]
  apply sum_le_sum
  intro e he
  rw [mul_sum]
  apply sum_le_sum
  intro f hf
  by_cases h : e = f
  · simp [h]
  rw [if_neg h]
  exact mul_le_mul_of_nonneg_right (other e he f hf h) (by positivity)

private lemma mix_bound {ι α : Type*} [DecidableEq α] (B : Finset ι) (E : Finset α)
    (I : ι → Finset α) (hI : ∀ t ∈ B, I t ⊆ E) (w : α → ℝ)
    (L : ℝ) (hL : 0 ≤ L)
    (row : ∀ t ∈ B, (∑ p ∈ (I t).offDiag,
      ((B.filter fun s => p.1 ∈ I s ∧ p.2 ∈ I s).card : ℝ)) ≤ L) :
    (∑ t ∈ B, ((∑ e ∈ I t, w e)^2 - ∑ e ∈ I t, w e ^ 2)^2) ≤
      L * ((∑ e ∈ E, w e ^ 2)^2 - ∑ e ∈ E, w e ^ 4) := by
  have hr (t : ι) (ht : t ∈ B) :
      (∑ p ∈ (I t).offDiag, ((B.filter fun s => p ∈ (I s).offDiag).card : ℝ)) ≤ L := by
    refine le_trans (sum_le_sum ?_) (row t ht)
    intro p hp
    apply Nat.cast_le.mpr
    apply card_le_card
    intro s hs
    obtain ⟨hb,h⟩ := mem_filter.mp hs
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp h
    exact mem_filter.mpr ⟨hb,h₁,h₂⟩
  have h := row_bound B E.offDiag (fun t => (I t).offDiag)
    (fun t ht => offDiag_mono (hI t ht)) (fun p => w p.1 * w p.2) L hL hr
  have eq : (∑ p ∈ E.offDiag, (w p.1 * w p.2)^2) =
      (∑ e ∈ E, w e ^ 2)^2 - ∑ e ∈ E, w e ^ 4 := by
    simp only [mul_pow]
    rw [off_sq E (fun e => w e ^ 2)]
    congr 1
    apply sum_congr rfl
    intro e _
    ring
  simp_rw [off_sq,eq] at h
  exact h

set_option maxHeartbeats 1300000 in
/-- A sharp incidence inequality. N counts appearances of one edge,
d bounds appearances of two distinct edges, q is the block size in
edges, and L counts ordered pairs shared with all the other blocks
(including the block itself). -/
lemma sharp_incidence {ι α : Type*} [DecidableEq α] (B : Finset ι) (E : Finset α)
    (I : ι → Finset α) (hI : ∀ t ∈ B, I t ⊆ E) (w : α → ℝ)
    (N d q L : ℝ) (hN : 0 < N) (hq : 3 ≤ q) (hL : 0 ≤ L)
    (size : ∀ t ∈ B, ((I t).card : ℝ) = q)
    (diag : ∀ e ∈ E, ((B.filter fun t => e ∈ I t).card : ℝ) = N)
    (other : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      ((B.filter fun t => e ∈ I t ∧ f ∈ I t).card : ℝ) ≤ d)
    (low : ∀ u : α → ℝ, (N-2*d) * (∑ e ∈ E, u e^2) ≤ ∑ t ∈ B, (∑ e ∈ I t, u e)^2)
    (row : ∀ t ∈ B, (∑ p ∈ (I t).offDiag,
      ((B.filter fun s => p.1 ∈ I s ∧ p.2 ∈ I s).card : ℝ)) ≤ L) :
    N * (∑ t ∈ B, (∑ e ∈ I t, w e)^4) +
      ((∑ t ∈ B, (∑ e ∈ I t, w e)^2) - N * ∑ e ∈ E, w e ^ 2)^2 +
      N * (N - (L + (2*q+1)*d)) * (∑ p ∈ E.offDiag, w p.1 ^ 2 * w p.2 ^ 2) ≤
      (∑ t ∈ B, (∑ e ∈ I t, w e)^2)^2 := by
  let S t := ∑ e ∈ I t, w e
  let A t := ∑ e ∈ I t, w e^2
  let D := ∑ e ∈ E, w e^2
  let F := ∑ e ∈ E, w e^4
  let R := ∑ t ∈ B, S t ^ 2
  let U := ∑ t ∈ B, (A t^2 - ∑ e ∈ I t, w e^4)
  have off : (∑ p ∈ E.offDiag, w p.1 ^ 2 * w p.2 ^ 2) = D^2 - F := by
    rw [off_sq E (fun e => w e ^ 2)]
    unfold D F
    congr 1
    apply sum_congr rfl
    intro e _
    ring
  obtain ⟨eq,bd⟩ := overlaps_sq B E I hI w N d diag other
  change U ≤ d * (D^2 - F) at bd
  have mix := mix_bound B E I hI w L hL row
  have diagB := diagonal_bound B E I hI w q (N-2*d) size low
  have id : (∑ t ∈ B, S t^4) =
      (∑ t ∈ B, (S t^2 - A t)^2) + 2 * (∑ t ∈ B, A t * S t^2) - U - N*F := by
    unfold F U
    rw [← eq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    ring
  have lin : (∑ t ∈ B, S t ^ 4) + (N - (L + (2*q+1)*d)) * (D^2-F) ≤ 2*D*R - N*D^2 := by
    change (∑ t ∈ B, (S t^2 - A t)^2) ≤ L*(D^2-F) at mix
    change (∑ t ∈ B, A t * S t^2) ≤ D*R - (N-2*d)*(D^2-F) + (q-1)*U at diagB
    linarith only [id,mix,diagB, mul_le_mul_of_nonneg_left bd (show 0 ≤ 2*q-3 by linarith)]
  rw [off]
  change N * (∑ t ∈ B, S t ^ 4) + (R-N*D)^2 +
    N * (N - (L + (2*q+1)*d)) * (D^2-F) ≤ R^2
  linarith only [mul_le_mul_of_nonneg_left lin hN.le]

private lemma intersection_count {v k : ℕ} (hk : 3 ≤ k)
    (t e : Finset (Fin v)) (ht : t.card = k) (he : e ∈ t.powersetCard 2) :
    (∑ f ∈ t.powersetCard 2, ((e ∩ f).card : ℝ)) = 2*((k : ℝ)-1) := by
  obtain ⟨sub,ce⟩ := mem_powersetCard.mp he
  have count (x : Fin v) (hx : x ∈ e) :
      (∑ f ∈ t.powersetCard 2, if x ∈ f then (1:ℝ) else 0) = (k:ℝ)-1 := by
    have hc := card_filter_powersetCard_subset ({x} : Finset (Fin v)) t 2
      (singleton_subset_iff.mpr (sub hx)) (by simp)
    simp only [singleton_subset_iff,card_singleton,ht,Nat.reduceSub,Nat.choose_one_right] at hc
    rw [sum_boole,hc,Nat.cast_sub (by omega),Nat.cast_one]
  calc
    _ = ∑ f ∈ t.powersetCard 2, ∑ x ∈ e, if x ∈ f then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro f _
      rw [sum_boole,filter_mem_eq_inter]
    _ = _ := by
      rw [sum_comm, sum_congr rfl count,sum_const,nsmul_eq_mul,ce]
      norm_num

private lemma row_count {v k : ℕ} (hk : 3 ≤ k)
    (t : Finset (Fin v)) (ht : t.card = k) :
    let B := (univ : Finset (Fin v)).powersetCard k
    let d : ℝ := (v-3).choose (k-3)
    let z : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
    let q : ℝ := k.choose 2
    (∑ p ∈ (t.powersetCard 2).offDiag, ((B.filter fun s =>
      p.1 ∈ s.powersetCard 2 ∧ p.2 ∈ s.powersetCard 2).card : ℝ)) =
      q * (2*((k:ℝ)-2)*(d-z) + (q-1)*z) := by
  intro B d z q
  let I := t.powersetCard 2
  let N : ℝ := (v-2).choose (k-2)
  let g (e f : Finset (Fin v)) := ((B.filter fun s =>
      e ∈ s.powersetCard 2 ∧ f ∈ s.powersetCard 2).card : ℝ)
  have size : (I.card : ℝ) = q := by simp [I,ht,q]
  have col (e : Finset (Fin v)) (he : e ∈ I) :
      (∑ f ∈ I, g e f) = N + 2*((k:ℝ)-2)*(d-z) + (q-1)*z := by
    have form (f : Finset (Fin v)) (hf : f ∈ I) :
        g e f = (N-2*d+z) * (if e = f then 1 else 0) +
            (d-z)*((e ∩ f).card : ℝ) + z :=
      overlap_eq hk (mem_powersetCard.mp he).2 (mem_powersetCard.mp hf).2
    rw [sum_congr rfl form, sum_add_distrib, sum_add_distrib,← mul_sum, ← mul_sum,
      sum_const,nsmul_eq_mul,size,intersection_count hk t e ht he]
    simp only [sum_ite_eq,he,if_true]
    ring
  have diag (e : Finset (Fin v)) (he : e ∈ I) : g e e = N := by
    have ce := (mem_powersetCard.mp he).2
    unfold g N
    exact_mod_cast (show (B.filter fun s => e ∈ s.powersetCard 2 ∧ e ∈ s.powersetCard 2).card =
      (v-2).choose (k-2) by
        simpa [mem_powersetCard,ce,B] using cardinal_star e ce (by omega : 2 ≤ k))
  have eq := split_diagonal I g
  rw [sum_congr rfl col, sum_const,nsmul_eq_mul, size,
    sum_congr rfl diag,sum_const,nsmul_eq_mul,size] at eq
  change (∑ p ∈ I.offDiag, g p.1 p.2) = _
  rw [off_eq I g]
  linarith

private lemma finish {v k : ℕ} (A : Finset (Fin v)) (a b : ℝ)
    (hp : 0 < moment k 2 (twoClass A a b))
    (h : moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2 ∈ admissible v k) :
    IsLeast (admissible v k)
      (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2) :=
  ⟨h,fun _ hc => (div_le_iff₀ (sq_pos_of_pos hp)).mpr (hc _)⟩

/-- A stability estimate valid even below the threshold. In the strict
sparse range any two nonzero weights give a positive loss. -/
lemma stability {v k : ℕ} (hk : 3 ≤ k) (hv : k ≤ v) (w : Finset (Fin v) → ℝ) :
    let E := (univ : Finset (Fin v)).powersetCard 2
    let d : ℝ := (v-3).choose (k-3)
    let z : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
    let q : ℝ := k.choose 2
    let N : ℝ := (v-2).choose (k-2)
    let L := q * (2*((k:ℝ)-2)*(d-z) + (q-1)*z)
    N * moment k 4 w + (moment k 2 w - N * ∑ e ∈ E, w e ^ 2)^2 +
      N * (N - (L + (2*q+1)*d)) * (∑ p ∈ E.offDiag, w p.1 ^ 2 * w p.2 ^ 2) ≤
      moment k 2 w ^ 2 := by
  intro E d z q N L
  let B := (univ : Finset (Fin v)).powersetCard k
  let I := fun t : Finset (Fin v) => t.powersetCard 2
  have hN : 0 < N := by
    unfold N
    exact_mod_cast Nat.choose_pos (by omega : k-2 ≤ v-2)
  have hq : 3 ≤ q := by
    unfold q
    exact_mod_cast (show 3 ≤ k.choose 2 from Nat.choose_le_choose 2 hk)
  have hz : z ≤ d := by
    dsimp [z,d]
    split_ifs with h
    · exact_mod_cast (show (v-4).choose (k-4) ≤ (v-3).choose (k-3) by
        rw [show v-3 = (v-4)+1 by omega, show k-3 = (k-4)+1 by omega,
          Nat.choose_succ_succ']
        exact Nat.le_add_right _ _)
    · positivity
  have hL : 0 ≤ L := by
    have hz0 : 0 ≤ z := by unfold z; split <;> positivity
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    exact mul_nonneg (by linarith : 0 ≤ q) (add_nonneg
      (mul_nonneg (by linarith) (sub_nonneg.mpr hz))
      (mul_nonneg (by linarith) hz0))
  have hk2 : 2 ≤ k := by omega
  have sub (t : Finset (Fin v)) (_ : t ∈ B) : I t ⊆ E := powersetCard_mono (subset_univ _)
  have ce (e : Finset (Fin v)) (he : e ∈ E) := (mem_powersetCard.mp he).2
  apply sharp_incidence B E I sub w N d q L hN hq hL
  · intro t ht
    simp [q,I,(mem_powersetCard.mp ht).2]
  · intro e he
    unfold N
    exact_mod_cast (show (B.filter fun t => e ∈ I t).card = (v-2).choose (k-2) by
      simpa [B,I,mem_powersetCard,ce e he] using cardinal_star e (ce e he) hk2)
  · intro e he f hf ne
    exact overlap_bound hk (ce e he) (ce f hf) ne hz
  · exact fun u => second_bound hk u hz
  · exact fun t ht => (row_count hk t (mem_powersetCard.mp ht).2).le

lemma unique_support {v k : ℕ} (hk : 3 ≤ k) (hv : k ≤ v) (w : Finset (Fin v) → ℝ) :
    let E := (univ : Finset (Fin v)).powersetCard 2
    let d : ℝ := (v-3).choose (k-3)
    let z : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
    let q : ℝ := k.choose 2
    let N : ℝ := (v-2).choose (k-2)
    let L := q * (2*((k:ℝ)-2)*(d-z) + (q-1)*z)
    L + (2*q+1)*d < N → moment k 2 w ^ 2 ≤ N * moment k 4 w →
    ∀ e ∈ E, ∀ f ∈ E, w e ≠ 0 → w f ≠ 0 → e = f := by
  intro E d z q N L strict top e he f hf we wf
  by_contra ne
  have pos : 0 < (∑ p ∈ E.offDiag, w p.1 ^ 2 * w p.2 ^ 2) :=
    sum_pos' (fun _ _ => by positivity)
      ⟨(e,f),mem_offDiag.mpr ⟨he,hf,ne⟩,mul_pos (sq_pos_of_ne_zero we) (sq_pos_of_ne_zero wf)⟩
  have hN : 0 < N := by
    unfold N
    exact_mod_cast Nat.choose_pos (by omega : k-2 ≤ v-2)
  have st := stability hk hv w
  change N * moment k 4 w + (moment k 2 w - N * ∑ e ∈ E, w e ^ 2)^2 +
      N * (N - (L + (2*q+1)*d)) * (∑ p ∈ E.offDiag, w p.1 ^ 2 * w p.2 ^ 2) ≤
      moment k 2 w ^ 2 at st
  linarith only [st,top,sq_nonneg (moment k 2 w - N * ∑ e ∈ E, w e ^ 2),
    mul_pos (mul_pos hN (sub_pos.mpr strict)) pos]

/-- Sufficient condition in binomial coefficients. The overlap count
for two disjoint edges is zero when k = 3. -/
lemma sharp_sparse {v k : ℕ} (hk : 3 ≤ k) (hv : k ≤ v)
    (sparse :
      let d : ℝ := (v-3).choose (k-3)
      let z : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
      let q : ℝ := k.choose 2
      q * (2*((k:ℝ)-2)*(d-z) + (q-1)*z) + (2*q+1)*d ≤ ((v-2).choose (k-2) : ℝ)) :
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2) := by
  let E := (univ : Finset (Fin v)).powersetCard 2
  let d : ℝ := (v-3).choose (k-3)
  let z : ℝ := if 4 ≤ k then ((v-4).choose (k-4) : ℝ) else 0
  let q : ℝ := k.choose 2
  let N : ℝ := (v-2).choose (k-2)
  let L := q * (2*((k:ℝ)-2)*(d-z) + (q-1)*z)
  have hN : 0 < N := by
    unfold N
    exact_mod_cast Nat.choose_pos (by omega : k-2 ≤ v-2)
  have hk2 : 2 ≤ k := by omega
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := 2)
    (by simpa using hk2.trans hv)
  have h₂ := single_moment A ha hk2 2 (by decide)
  have h₄ := single_moment A ha hk2 4 (by decide)
  refine ⟨A,0,0,?_,?_⟩
  · rw [h₂]; exact hN
  apply finish _ _ _ (by rw [h₂]; exact hN)
  rw [h₂,h₄]
  change N / N^2 ∈ admissible v k
  rw [show N/N^2 = 1/N by field_simp]
  intro w
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hN, mul_comm]
  have st := stability hk hv w
  change N * moment k 4 w + (moment k 2 w - N * ∑ e ∈ E, w e ^ 2)^2 +
      N * (N - (L + (2*q+1)*d)) * (∑ p ∈ E.offDiag, w p.1 ^ 2 * w p.2 ^ 2) ≤
      moment k 2 w ^ 2 at st
  have gap : 0 ≤ N - (L + (2*q+1)*d) := sub_nonneg.mpr sparse
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _))
    (le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hN.le gap)
      (sum_nonneg fun _ _ => by positivity))) st)

/-- The binomial condition holds from a quartic polynomial in k
onwards. The exact test in sharp_sparse can be stronger. -/
lemma polynomial_range {v k : ℕ} (hk : 4 ≤ k) (hv : k ≤ v)
    (big : (k-2) * ((k.choose 2) * (2*(k-2)+3) + 1) ≤ v-2) :
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2) := by
  let q : ℝ := k.choose 2
  let d : ℝ := (v-3).choose (k-3)
  let z : ℝ := (v-4).choose (k-4)
  let N : ℝ := (v-2).choose (k-2)
  have hz : 0 ≤ z := by unfold z; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hsub : (k-3) * (k.choose 2) ≤ v-3 := by
    have e : k.choose 2 ≤ k.choose 2 * (2*(k-2)+3) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h := Nat.mul_le_mul (by omega : k-3 ≤ k-2) e
    rw [Nat.mul_add _ _ 1, Nat.mul_one] at big
    omega
  have small : q*z ≤ d := by
    have hv3 : (0:ℝ) < ((v-3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < v-3 by omega)
    have count : ((v-3 : ℕ) : ℝ) * z = d * ((k-3 : ℕ) : ℝ) := by
      have hn := Nat.add_one_mul_choose_eq (v-4) (k-4)
      rw [show v-4+1 = v-3 by omega, show k-4+1 = k-3 by omega] at hn
      dsimp only [z,d]
      exact_mod_cast hn
    have e : ((k-3 : ℕ) : ℝ) * q ≤ ((v-3 : ℕ) : ℝ) := by unfold q; exact_mod_cast hsub
    apply le_of_mul_le_mul_left _ hv3
    rw [mul_left_comm, count]
    nlinarith only [mul_le_mul_of_nonneg_right e hd]
  have count : ((v-2 : ℕ) : ℝ) * d = N * ((k-2 : ℕ) : ℝ) := by
    have hn := Nat.add_one_mul_choose_eq (v-3) (k-3)
    rw [show v-3+1 = v-2 by omega, show k-3+1 = k-2 by omega] at hn
    dsimp only [d,N]
    exact_mod_cast hn
  have e : ((k-2 : ℕ) : ℝ) * (q * (2*((k-2 : ℕ) : ℝ)+3)+1) ≤ ((v-2 : ℕ) : ℝ) := by
    unfold q
    exact_mod_cast big
  have est : (q * (2*((k-2 : ℕ) : ℝ)+3)+1) * d ≤ N := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0 < k-2 by omega) :
      (0 : ℝ) < ((k-2 : ℕ) : ℝ))
    rw [← mul_assoc, mul_comm _ N, ← count]
    exact mul_le_mul_of_nonneg_right e hd
  rw [Nat.cast_sub (by omega : 2 ≤ k),Nat.cast_ofNat] at est
  apply sharp_sparse (by omega) hv
  simp only [if_pos hk]
  change q * (2*((k:ℝ)-2)*(d-z) + (q-1)*z) + (2*q+1)*d ≤ N
  have hk2 : 0 ≤ (k:ℝ)-2 := by
    have : (4:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  linarith only [est,mul_le_mul_of_nonneg_left small hq,
    mul_nonneg hq hz, mul_nonneg (mul_nonneg hq hk2) hz]

/-- In particular, one edge is optimal on triples from v = 15 on. -/
lemma triples {v : ℕ} (hv : 15 ≤ v) :
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment 3 2 (twoClass A a b) ∧
      IsLeast (admissible v 3) (moment 3 4 (twoClass A a b) / moment 3 2 (twoClass A a b)^2) := by
  apply sharp_sparse (by decide) (by omega)
  norm_num [show Nat.choose 3 2 = 3 by decide]
  exact_mod_cast (show 13 ≤ v-2 by omega)

/-- Only nine triple slices remain. The constant need only be
certified as an upper bound since the proposed array realizes it. -/
def H1 : Prop :=
  ∀ v : ℕ, 6 ≤ v → v ≤ 14 →
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment 3 2 (twoClass A a b) ∧
      ∀ w : Finset (Fin v) → ℝ, moment 3 4 w * moment 3 2 (twoClass A a b)^2 ≤
        moment 3 4 (twoClass A a b) * moment 3 2 w ^ 2

/-- Larger blocks only need consideration below the polynomial cutoff
and where the exact row sum test fails. -/
def H2 : Prop :=
  ∀ v k : ℕ, 4 ≤ k → 2*k ≤ v →
    v-2 < (k-2) * ((k.choose 2) * (2*(k-2)+3) + 1) →
    let d : ℝ := (v-3).choose (k-3)
    let z : ℝ := (v-4).choose (k-4)
    let q : ℝ := k.choose 2
    ((v-2).choose (k-2) : ℝ) < q * (2*((k:ℝ)-2)*(d-z) + (q-1)*z) + (2*q+1)*d →
    ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      ∀ w : Finset (Fin v) → ℝ, moment k 4 w * moment k 2 (twoClass A a b)^2 ≤
        moment k 4 (twoClass A a b) * moment k 2 w ^ 2

theorem main : H1 → H2 → OMA.R_mo_506044_R3.H1 := by
  intro small dense v k hk hv side
  by_cases edge : k = 2 ∨ v ≤ k+2
  · obtain ⟨A,a,b,hp,eq⟩ := boundary v k hk hv edge
    refine ⟨A,a,b,hp,finish A a b hp ?_⟩
    rw [eq,div_self (sq_pos_of_pos hp).ne']
    intro w
    rw [one_mul]
    let B := (univ : Finset (Fin v)).powersetCard k
    let x := fun t : Finset (Fin v) => (∑ e ∈ t.powersetCard 2, w e) ^ 2
    have h := sum_nonneg (s := B.offDiag) (f := fun p => x p.1 * x p.2)
      (fun p _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [off_sq B x] at h
    simpa only [moment,B,x,← pow_mul] using sub_nonneg.mp h
  have promote (test : ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      ∀ w : Finset (Fin v) → ℝ, moment k 4 w * moment k 2 (twoClass A a b)^2 ≤
        moment k 4 (twoClass A a b) * moment k 2 w ^ 2) :
      ∃ (A : Finset (Fin v)) (a b : ℝ), 0 < moment k 2 (twoClass A a b) ∧
      IsLeast (admissible v k) (moment k 4 (twoClass A a b) / moment k 2 (twoClass A a b)^2) := by
    obtain ⟨A,a,b,hp,h⟩ := test
    refine ⟨A,a,b,hp,finish A a b hp ?_⟩
    intro w
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hp)]
    exact h w
  by_cases three : k = 3
  · subst k
    by_cases h : v ≤ 14
    · exact promote (small v (by omega) h)
    exact triples (by omega)
  have h4 : 4 ≤ k := by omega
  by_cases big : (k-2) * ((k.choose 2) * (2*(k-2)+3) + 1) ≤ v-2
  · exact polynomial_range h4 hv big
  let d : ℝ := (v-3).choose (k-3)
  let z : ℝ := (v-4).choose (k-4)
  let q : ℝ := k.choose 2
  rcases lt_or_ge ((v-2).choose (k-2) : ℝ)
      (q * (2*((k:ℝ)-2)*(d-z) + (q-1)*z) + (2*q+1)*d) with h | h
  · exact promote (dense v k h4 (by omega) (lt_of_not_ge big) h)
  apply sharp_sparse (by omega) hv
  simp only [if_pos h4]
  exact h

end OMA.R_mo_506044_R3_H1_R2
