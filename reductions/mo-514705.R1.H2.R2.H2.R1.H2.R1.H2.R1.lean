import OMAReductions.R_mo_514705_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction mo-514705.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step mo-514705.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
# Codimension six, cube case: a certificate of degree six removes the weights

Let `D` be the family of complements of the members of `F`, let `R` contain one point from each atom
of `D`, and for a six-point set `Q` and `k ∈ Q` let `e Q k` be the number of members of `D` inside `Q`
without `k` minus the number with `k`. The excess of `k` is the sum of `x^(Qᶜ) * e Q k` over the
six-point sets `Q` that contain `k`. Constant weights on the points cannot work: in the projective
plane of order five each point is the centre of a cube with negative total.

Use the weight `w k = ∑ Q', x^(Q'ᶜ) * u Q' k`. Here `u Q' k = 2`, except that `u Q' k = 1` if the
total of `e Q'` over `R` is negative and `e Q' k < 0`. Then `∑ k ∈ R, w k * excess k` is a sum over
ordered pairs `(Q, Q')`. The monomial of a pair depends only on `Q ∩ Q'` and `Q ∪ Q'` (`cert`).
So it is sufficient that the local total over the pairs with a given intersection and union is
nonnegative. If no six-point set with these data has a negative total, then all the factors are two and
the claim is clear. So one of the two sets can be assumed negative. What is left has no weights `x`,
no degree `m`, and at most twelve active points.

* `H1`: the two sets have at least five common points (at most seven active points).
* `H2`: they have four common points (eight active points).
* `H3`: they have at most three common points (nine to twelve active points).

All three remain open here. A simulated annealing search over closed families found no negative
total; the minimum was zero, and it was positive when a set with negative total occurs.
-/

namespace OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1

open Finset

private theorem sum_out {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∈ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ A.powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  have e : (F.filter fun A => k ∉ A ∧ B ⊆ A) = F.filter fun A => Aᶜ ⊆ Bᶜ ∧ k ∈ Aᶜ := by
    ext A
    simp only [mem_filter, compl_subset_compl, mem_compl]
    tauto
  rw [e]
  split_ifs with h
  · rfl
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (h'.1 h'.2)

private theorem sum_in {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) (c : Finset (Fin n) → ℝ) (k : Fin n) :
    (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if k ∈ Bᶜ then
        (((F.image compl).filter (fun T => T ⊆ Bᶜ ∧ k ∉ T)).card : ℝ) * c B else 0 := by
  have h1 (A : Finset (Fin n)) : ∑ B ∈ (A.erase k).powersetCard m, c B =
      ∑ B ∈ (univ : Finset (Fin n)).powersetCard m, if B ⊆ A.erase k then c B else 0 := by
    rw [← sum_filter]
    congr 1
    ext B
    simp [mem_powersetCard, and_comm]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_filter, filter_image,
    card_image_of_injective _ compl_injective]
  split_ifs with h
  · congr 3
    ext A
    rw [mem_compl] at h
    simp only [mem_filter, compl_subset_compl, mem_compl, subset_erase, not_not]
    tauto
  · rw [filter_eq_empty_iff.mpr, card_empty, Nat.cast_zero, zero_mul]
    intro A _ h'
    exact h (mem_compl.mpr (subset_erase.mp h'.2).2)


/-- The certificate: nonnegative local totals over pairs with the same intersection and union
give a point with nonnegative excess. -/
private theorem cert {n : ℕ} (hn : 6 ≤ n) (R : Finset (Fin n)) (hR : R.Nonempty)
    (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) (e u : Finset (Fin n) → Fin n → ℤ) (hu : ∀ Q k, 0 < u Q k)
    (h : ∀ P P' : Finset (Fin n), P.card = 6 → P'.card = 6 →
      0 ≤ ∑ q ∈ ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
          (fun q : Finset (Fin n) × Finset (Fin n) => q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P'),
        ∑ k ∈ q.1.filter (· ∈ R), u q.2 k * e q.1 k) :
    ∃ k ∈ R, 0 ≤ ∑ Q ∈ (univ : Finset (Fin n)).powersetCard 6,
      if k ∈ Q then (∏ i ∈ Qᶜ, x i) * (e Q k : ℝ) else 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set S := (univ : Finset (Fin n)).powersetCard 6 with hS
  let y : Finset (Fin n) → ℝ := fun Q => ∏ i ∈ Qᶜ, x i
  have hy (Q) : 0 < y Q := prod_pos fun i _ => hx i
  have hSne : S.Nonempty := powersetCard_nonempty.mpr (by simpa using hn)
  let E : Fin n → ℝ := fun k => ∑ Q ∈ S, if k ∈ Q then y Q * (e Q k : ℝ) else 0
  let w : Fin n → ℝ := fun k => ∑ Q ∈ S, y Q * (u Q k : ℝ)
  have hw (k) : 0 < w k := sum_pos (fun Q _ => mul_pos (hy Q) (by exact_mod_cast hu Q k)) hSne
  have hneg : ∑ k ∈ R, w k * E k < 0 :=
    sum_neg (fun k hk => mul_neg_of_pos_of_neg (hw k) (hcon k hk)) hR
  have key : ∑ k ∈ R, w k * E k = ∑ q ∈ S ×ˢ S, y q.1 * y q.2 *
      ((∑ k ∈ q.1.filter (· ∈ R), u q.2 k * e q.1 k : ℤ) : ℝ) := by
    have h1 : ∑ k ∈ R, w k * E k = ∑ k ∈ R, ∑ Q ∈ S, ∑ Q' ∈ S,
        if k ∈ Q then y Q * y Q' * ((u Q' k : ℝ) * (e Q k : ℝ)) else 0 := by
      refine sum_congr rfl fun k _ => ?_
      change (∑ Q ∈ S, y Q * (u Q k : ℝ)) * (∑ Q ∈ S, if k ∈ Q then y Q * (e Q k : ℝ) else 0) = _
      rw [mul_comm, sum_mul]
      refine sum_congr rfl fun Q _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun Q' _ => ?_
      split_ifs
      · ring
      · ring
    rw [h1, sum_comm, sum_product]
    refine sum_congr rfl fun Q _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun Q' _ => ?_
    have h2 : Q.filter (· ∈ R) = R.filter (· ∈ Q) := by
      ext k
      simp only [mem_filter]
      tauto
    rw [← sum_filter, h2]
    push_cast
    rw [mul_sum]
  have hpos : 0 ≤ ∑ q ∈ S ×ˢ S, y q.1 * y q.2 *
      ((∑ k ∈ q.1.filter (· ∈ R), u q.2 k * e q.1 k : ℤ) : ℝ) := by
    let g : Finset (Fin n) × Finset (Fin n) → Finset (Fin n) × Finset (Fin n) :=
      fun q => (q.1 ∩ q.2, q.1 ∪ q.2)
    rw [← sum_fiberwise_of_maps_to (g := g) (t := (S ×ˢ S).image g)
      (fun q hq => mem_image_of_mem g hq)]
    refine sum_nonneg fun t ht => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    have hmon (q : Finset (Fin n) × Finset (Fin n)) :
        y q.1 * y q.2 = (∏ i ∈ (g q).1ᶜ, x i) * ∏ i ∈ (g q).2ᶜ, x i := by
      change (∏ i ∈ q.1ᶜ, x i) * (∏ i ∈ q.2ᶜ, x i) =
        (∏ i ∈ (q.1 ∩ q.2)ᶜ, x i) * ∏ i ∈ (q.1 ∪ q.2)ᶜ, x i
      rw [compl_inter, compl_union, prod_union_inter]
    have h3 := h p.1 p.2 (mem_powersetCard.mp hp1).2 (mem_powersetCard.mp hp2).2
    have h4 : (S ×ˢ S).filter (fun q => g q = g p) = (S ×ˢ S).filter
        (fun q => q.1 ∩ q.2 = p.1 ∩ p.2 ∧ q.1 ∪ q.2 = p.1 ∪ p.2) :=
      filter_congr fun q _ => Prod.ext_iff
    rw [sum_congr rfl (g := fun q => (∏ i ∈ (g p).1ᶜ, x i) * (∏ i ∈ (g p).2ᶜ, x i) *
      ((∑ k ∈ q.1.filter (· ∈ R), u q.2 k * e q.1 k : ℤ) : ℝ))
      (fun q hq => by rw [hmon q, (mem_filter.mp hq).2]), ← mul_sum, h4, ← Int.cast_sum]
    exact mul_nonneg (mul_nonneg (prod_nonneg fun i _ => (hx i).le)
      (prod_nonneg fun i _ => (hx i).le)) (by exact_mod_cast h3)
  rw [key] at hneg
  exact absurd hpos (not_le.mpr hneg)

/-- Local totals, at least five common points. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Finset (Finset (Fin n))) (R : Finset (Fin n)) (e u : Finset (Fin n) → Fin n → ℤ),
    ∅ ∈ D → (∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) → (∀ T ∈ D, T.card ≤ 6) →
    (∀ k, ∃ V ∈ D, k ∈ V ∧ ∀ T ∈ D, T ⊆ V → T.Nonempty → T = V) →
    (∀ k, ∃ r ∈ R, ∀ T ∈ D, k ∈ T ↔ r ∈ T) →
    (∀ r ∈ R, ∀ s ∈ R, (∀ T ∈ D, r ∈ T ↔ s ∈ T) → r = s) →
    (∀ Q k, e Q k = ((D.filter fun T => T ⊆ Q ∧ k ∉ T).card : ℤ) -
      ((D.filter fun T => T ⊆ Q ∧ k ∈ T).card : ℤ)) →
    (∀ Q k, u Q k = if ∑ j ∈ Q.filter (· ∈ R), e Q j < 0 ∧ e Q k < 0 then 1 else 2) →
    ∀ P P' : Finset (Fin n), P.card = 6 → P'.card = 6 → 5 ≤ (P ∩ P').card →
      ∑ k ∈ P.filter (· ∈ R), e P k < 0 →
      0 ≤ ∑ q ∈ ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
          (fun q : Finset (Fin n) × Finset (Fin n) => q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P'),
        ∑ k ∈ q.1.filter (· ∈ R), u q.2 k * e q.1 k

/-- Local totals, four common points. -/
def H2 : Prop :=
  ∀ (n : ℕ) (D : Finset (Finset (Fin n))) (R : Finset (Fin n)) (e u : Finset (Fin n) → Fin n → ℤ),
    ∅ ∈ D → (∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) → (∀ T ∈ D, T.card ≤ 6) →
    (∀ k, ∃ V ∈ D, k ∈ V ∧ ∀ T ∈ D, T ⊆ V → T.Nonempty → T = V) →
    (∀ k, ∃ r ∈ R, ∀ T ∈ D, k ∈ T ↔ r ∈ T) →
    (∀ r ∈ R, ∀ s ∈ R, (∀ T ∈ D, r ∈ T ↔ s ∈ T) → r = s) →
    (∀ Q k, e Q k = ((D.filter fun T => T ⊆ Q ∧ k ∉ T).card : ℤ) -
      ((D.filter fun T => T ⊆ Q ∧ k ∈ T).card : ℤ)) →
    (∀ Q k, u Q k = if ∑ j ∈ Q.filter (· ∈ R), e Q j < 0 ∧ e Q k < 0 then 1 else 2) →
    ∀ P P' : Finset (Fin n), P.card = 6 → P'.card = 6 → (P ∩ P').card = 4 →
      ∑ k ∈ P.filter (· ∈ R), e P k < 0 →
      0 ≤ ∑ q ∈ ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
          (fun q : Finset (Fin n) × Finset (Fin n) => q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P'),
        ∑ k ∈ q.1.filter (· ∈ R), u q.2 k * e q.1 k

/-- Local totals, at most three common points. -/
def H3 : Prop :=
  ∀ (n : ℕ) (D : Finset (Finset (Fin n))) (R : Finset (Fin n)) (e u : Finset (Fin n) → Fin n → ℤ),
    ∅ ∈ D → (∀ S ∈ D, ∀ T ∈ D, S ∩ T ∈ D) → (∀ T ∈ D, T.card ≤ 6) →
    (∀ k, ∃ V ∈ D, k ∈ V ∧ ∀ T ∈ D, T ⊆ V → T.Nonempty → T = V) →
    (∀ k, ∃ r ∈ R, ∀ T ∈ D, k ∈ T ↔ r ∈ T) →
    (∀ r ∈ R, ∀ s ∈ R, (∀ T ∈ D, r ∈ T ↔ s ∈ T) → r = s) →
    (∀ Q k, e Q k = ((D.filter fun T => T ⊆ Q ∧ k ∉ T).card : ℤ) -
      ((D.filter fun T => T ⊆ Q ∧ k ∈ T).card : ℤ)) →
    (∀ Q k, u Q k = if ∑ j ∈ Q.filter (· ∈ R), e Q j < 0 ∧ e Q k < 0 then 1 else 2) →
    ∀ P P' : Finset (Fin n), P.card = 6 → P'.card = 6 → (P ∩ P').card ≤ 3 →
      ∑ k ∈ P.filter (· ∈ R), e P k < 0 →
      0 ≤ ∑ q ∈ ((univ.powersetCard 6) ×ˢ (univ.powersetCard 6)).filter
          (fun q : Finset (Fin n) × Finset (Fin n) => q.1 ∩ q.2 = P ∩ P' ∧ q.1 ∪ q.2 = P ∪ P'),
        ∑ k ∈ q.1.filter (· ∈ R), u q.2 k * e q.1 k

theorem main : H1 → H2 → H3 → OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro l₁ l₂ l₃ n m F x hm hn hU hF hsize hx _ hlevel _ _ _ hna _
  subst hn
  have hcc (A : Finset (Fin (m + 6))) : Aᶜ.card + A.card = m + 6 := by
    have := card_compl_add_card A
    rwa [Fintype.card_fin] at this
  have h0 : ∅ ∈ F.image compl := mem_image.mpr ⟨univ, hU, compl_univ⟩
  have hD : ∀ S ∈ F.image compl, ∀ T ∈ F.image compl, S ∩ T ∈ F.image compl := by
    intro S hS T hT
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hT
    exact mem_image.mpr ⟨A ∪ C, hF A hA C hC, compl_union A C⟩
  have memD (T : Finset (Fin (m + 6))) : T ∈ F.image compl ↔ Tᶜ ∈ F := by
    constructor
    · intro hT
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
      rwa [compl_compl]
    · exact fun hT => mem_image.mpr ⟨Tᶜ, hT, compl_compl T⟩
  -- Each point is in an atom.
  have top (k : Fin (m + 6)) : ∃ V ∈ F, k ∉ V ∧ ∀ A ∈ F, k ∉ A → A ⊆ V := by
    obtain ⟨A, hA, hkA, _⟩ := hlevel k
    obtain ⟨V, hV, hmax⟩ := (F.filter (k ∉ ·)).exists_max_image card
      ⟨A, mem_filter.mpr ⟨hA, hkA⟩⟩
    obtain ⟨hVF, hkV⟩ := mem_filter.mp hV
    refine ⟨V, hVF, hkV, fun B hB hkB => ?_⟩
    have h := eq_of_subset_of_card_le (subset_union_right (s₁ := B) (s₂ := V))
      (hmax (B ∪ V) (mem_filter.mpr ⟨hF B hB V hVF, by simp [hkB, hkV]⟩))
    exact h.symm ▸ subset_union_left
  have atom (k : Fin (m + 6)) : ∃ V ∈ F.image compl, k ∈ V ∧
      ∀ T ∈ F.image compl, T ⊆ V → T.Nonempty → T = V := by
    obtain ⟨A, hA, hkA, hmax⟩ := top k
    refine ⟨Aᶜ, mem_image_of_mem _ hA, mem_compl.mpr hkA, fun T hT hTA hTne => ?_⟩
    by_contra hne'
    have hT' := (memD T).mp hT
    have h1 : A ⊂ Tᶜ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun e => hne' (by rw [e, compl_compl])⟩
      have := compl_subset_compl.mpr hTA
      rwa [compl_compl] at this
    exact hna ⟨k, A, hA, hkA, hmax, Tᶜ, hT', h1, fun e =>
      hTne.ne_empty (by rw [← compl_compl T, e, compl_univ])⟩
  choose V hVD hkV hVatom using atom
  have hmin (k : Fin (m + 6)) (T) (hT : T ∈ F.image compl) (hkT : k ∈ T) : V k ⊆ T := by
    have h := hVatom k (V k ∩ T) (hD _ (hVD k) T hT) inter_subset_left
      ⟨k, mem_inter.mpr ⟨hkV k, hkT⟩⟩
    exact h ▸ inter_subset_right
  have hsame (j k : Fin (m + 6)) (hj : j ∈ V k) : V j = V k :=
    hVatom k (V j) (hVD j) (hmin j _ (hVD k) hj) ⟨j, hkV j⟩
  let rep : Fin (m + 6) → Fin (m + 6) := fun k => (V k).min' ⟨k, hkV k⟩
  have hrep (k : Fin (m + 6)) : rep k ∈ V k := min'_mem _ _
  have hrepc (j k : Fin (m + 6)) (h : V j = V k) : rep j = rep k := by
    simp only [rep, h]
  let R : Finset (Fin (m + 6)) := univ.filter fun k => rep k = k
  have hrr (k) : rep (rep k) = rep k := hrepc _ _ (hsame _ _ (hrep k))
  let e : Finset (Fin (m + 6)) → Fin (m + 6) → ℤ := fun Q k =>
    (((F.image compl).filter fun T => T ⊆ Q ∧ k ∉ T).card : ℤ) -
      (((F.image compl).filter fun T => T ⊆ Q ∧ k ∈ T).card : ℤ)
  let u : Finset (Fin (m + 6)) → Fin (m + 6) → ℤ := fun Q k =>
    if ∑ j ∈ Q.filter (· ∈ R), e Q j < 0 ∧ e Q k < 0 then 1 else 2
  have hu (Q k) : 0 < u Q k := by
    change 0 < if _ then (1 : ℤ) else 2
    split_ifs <;> norm_num
  have c6 : ∀ T ∈ F.image compl, T.card ≤ 6 := by
    intro T hT
    have h1 := (hsize _ ((memD T).mp hT)).2
    have h2 := hcc T
    omega
  have a1 : ∀ k, ∃ W ∈ F.image compl, k ∈ W ∧
      ∀ T ∈ F.image compl, T ⊆ W → T.Nonempty → T = W :=
    fun k => ⟨V k, hVD k, hkV k, hVatom k⟩
  have a2 : ∀ k, ∃ r ∈ R, ∀ T ∈ F.image compl, k ∈ T ↔ r ∈ T := by
    refine fun k => ⟨rep k, mem_filter.mpr ⟨mem_univ _, hrr k⟩, fun T hT => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact hmin k T hT h (hrep k)
    · exact (hsame _ _ (hrep k) ▸ hmin (rep k) T hT h) (hkV k)
  have a3 : ∀ r ∈ R, ∀ s ∈ R, (∀ T ∈ F.image compl, r ∈ T ↔ s ∈ T) → r = s := by
    intro r hr s hs h
    have h1 := hrepc _ _ (hsame s r ((h _ (hVD r)).mp (hkV r)))
    rw [(mem_filter.mp hr).2, (mem_filter.mp hs).2] at h1
    exact h1.symm
  obtain ⟨k, _, hk⟩ := cert (by omega) R ⟨rep 0, mem_filter.mpr ⟨mem_univ _, hrr 0⟩⟩ x hx e u hu
    fun P P' hP hP' => by
      by_cases hn : ∃ p : Finset (Fin (m + 6)) × Finset (Fin (m + 6)), p.1.card = 6 ∧ p.2.card = 6 ∧
          p.1 ∩ p.2 = P ∩ P' ∧ p.1 ∪ p.2 = P ∪ P' ∧ ∑ k ∈ p.1.filter (· ∈ R), e p.1 k < 0
      · obtain ⟨p, hp1, hp2, hp3, hp4, hp5⟩ := hn
        rw [← hp3, ← hp4]
        have hc : 5 ≤ (p.1 ∩ p.2).card ∨ (p.1 ∩ p.2).card = 4 ∨ (p.1 ∩ p.2).card ≤ 3 := by omega
        rcases hc with hc | hc | hc
        · exact l₁ _ _ R e u h0 hD c6 a1 a2 a3 (fun _ _ => rfl) (fun _ _ => rfl) _ _ hp1 hp2 hc hp5
        · exact l₂ _ _ R e u h0 hD c6 a1 a2 a3 (fun _ _ => rfl) (fun _ _ => rfl) _ _ hp1 hp2 hc hp5
        · exact l₃ _ _ R e u h0 hD c6 a1 a2 a3 (fun _ _ => rfl) (fun _ _ => rfl) _ _ hp1 hp2 hc hp5
      · -- Without a negative set all the factors are two.
        refine sum_nonneg fun q hq => ?_
        obtain ⟨hq1, hq2, hq3⟩ := mem_filter.mp hq
        obtain ⟨hq4, hq5⟩ := mem_product.mp hq1
        have c1 := (mem_powersetCard.mp hq4).2
        have c2 := (mem_powersetCard.mp hq5).2
        have n1 : 0 ≤ ∑ k ∈ q.1.filter (· ∈ R), e q.1 k :=
          not_lt.mp fun h => hn ⟨q, c1, c2, hq2, hq3, h⟩
        have n2 : ¬ ∑ k ∈ q.2.filter (· ∈ R), e q.2 k < 0 := fun h =>
          hn ⟨(q.2, q.1), c2, c1, (inter_comm _ _).trans hq2, (union_comm _ _).trans hq3, h⟩
        have h2 (k) : u q.2 k = 2 := if_neg fun h => n2 h.1
        simp only [h2]
        rw [← mul_sum]
        exact mul_nonneg (by norm_num) n1
  refine ⟨k, ?_⟩
  rw [sum_out F m (fun B => ∏ i ∈ B, x i) k, sum_in F m (fun B => ∏ i ∈ B, x i) k, ← sub_nonneg,
    ← sum_sub_distrib]
  refine hk.trans_eq (sum_nbij' compl compl ?_ ?_ ?_ ?_ ?_)
  · intro Q hQ
    have h1 := (mem_powersetCard.mp hQ).2
    have h2 := hcc Q
    exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩
  · intro B hB
    have h1 := (mem_powersetCard.mp hB).2
    have h2 := hcc B
    exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩
  · intro Q _
    exact compl_compl Q
  · intro B _
    exact compl_compl B
  · intro Q _
    simp only [compl_compl]
    split_ifs
    · simp only [e]
      push_cast
      ring
    · ring

end OMA.R_mo_514705_R1_H2_R2_H2_R1_H2_R1_H2_R1
