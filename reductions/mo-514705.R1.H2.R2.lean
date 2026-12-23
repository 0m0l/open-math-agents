import OMAReductions.R_mo_514705_R1
import Mathlib

-- Reduction mo-514705.R1.H2.R2 of step mo-514705.R1.H2
-- Credit: @bigdegenenergy

/-!
# Integral normal form of the weighted union-closed inequality

The real weights are replaced by positive integers and the family is normalized.

* Discretization. If every coordinate has strictly negative excess at a real weight vector `x`,
  then by continuity the same holds near `x`. Approximate `x` by `(⌊j xᵢ⌋ + 1) / j` and clear the
  denominator `j`, using that the excess is homogeneous of degree `m`.
* Truncation. For `m > 0` a member with fewer than `m` points contributes nothing to either side.
  The remaining members still form a union-closed family.
* Top. The family is transported to `Fin N`, with `N` the number of points of its greatest member.

`H1` is the degree zero assertion (Frankl's conjecture without singleton members), with the empty set
and the whole ground set present. `H2` is the positive degree assertion with positive integer
weights, for families containing the ground set and whose members have at least `m` points.
Both remain open; this is a normal form, not progress on Frankl's conjecture.
-/

namespace OMA.R_mo_514705_R1_H2_R2

open Finset

/-- The left side minus the right side at the coordinate `k`. -/
private noncomputable def excess {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (m : ℕ)
    (x : α → ℝ) (k : α) : ℝ :=
  (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i) -
    ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i

private lemma excess_continuous {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (m : ℕ)
    (k : α) : Continuous fun x : α → ℝ => excess F m x k := by
  unfold excess
  fun_prop

private lemma layer_smul {α : Type*} [DecidableEq α] (A : Finset α) (m : ℕ) (x : α → ℝ) (c : ℝ) :
    (∑ B ∈ A.powersetCard m, ∏ i ∈ B, c * x i) = c ^ m * ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i := by
  rw [mul_sum]
  refine sum_congr rfl fun B hB => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hB).2]

private lemma excess_smul {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (m : ℕ)
    (x : α → ℝ) (c : ℝ) (k : α) : excess F m (fun i => c * x i) k = c ^ m * excess F m x k := by
  simp only [excess, layer_smul, ← mul_sum, mul_sub]

/-- It suffices to treat positive integer weights. -/
private lemma discretize {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ)
    (h : ∀ y : Fin n → ℕ, (∀ i, 0 < y i) → ∃ k, 0 ≤ excess F m (fun i => (y i : ℝ)) k)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) : ∃ k, 0 ≤ excess F m x k := by
  by_contra! hneg
  have lim : Filter.Tendsto
      (fun j : ℕ => fun i : Fin n => ((j : ℝ) + 1)⁻¹ * ((⌊((j : ℝ) + 1) * x i⌋₊ + 1 : ℕ) : ℝ))
      Filter.atTop (nhds x) := by
    rw [tendsto_pi_nhds]
    intro i
    have h0 : Filter.Tendsto (fun j : ℕ => x i + 1 / ((j : ℝ) + 1)) Filter.atTop (nhds (x i)) := by
      have h1 : Filter.Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := x i)).add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 ?_ ?_
    · intro j
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.lt_floor_add_one (((j : ℝ) + 1) * x i)
      simp only
      rw [inv_mul_eq_div, le_div_iff₀ hj]
      push_cast
      linarith
    · intro j
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have := Nat.floor_le (mul_nonneg hj.le (hx i))
      simp only
      have e1 : (x i + 1 / ((j : ℝ) + 1)) * ((j : ℝ) + 1) = ((j : ℝ) + 1) * x i + 1 := by
        field_simp
      rw [inv_mul_eq_div, div_le_iff₀ hj, e1]
      push_cast
      linarith
  have ev : ∀ᶠ j : ℕ in Filter.atTop, ∀ k, excess F m
      (fun i : Fin n => ((j : ℝ) + 1)⁻¹ * ((⌊((j : ℝ) + 1) * x i⌋₊ + 1 : ℕ) : ℝ)) k < 0 := by
    rw [Filter.eventually_all]
    intro k
    exact (((excess_continuous F m k).tendsto x).comp lim).eventually (gt_mem_nhds (hneg k))
  obtain ⟨j, hj⟩ := ev.exists
  obtain ⟨k, hk⟩ := h (fun i => ⌊((j : ℝ) + 1) * x i⌋₊ + 1) (fun i => Nat.succ_pos _)
  have hjk := hj k
  rw [excess_smul] at hjk
  have hpos : (0 : ℝ) ≤ (((j : ℝ) + 1)⁻¹) ^ m := by positivity
  exact absurd (mul_nonneg hpos hk) (not_le.mpr hjk)

/-- Members with fewer than `m` points do not contribute. -/
private lemma excess_truncate {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (m : ℕ)
    (x : α → ℝ) (k : α) : excess (F.filter (m ≤ ·.card)) m x k = excess F m x k := by
  unfold excess
  congr 1
  · refine sum_subset (filter_subset_filter _ (filter_subset _ _)) fun A hA hA' => ?_
    have hc : A.card < m := by
      by_contra! hc
      exact hA' (by simp_all)
    rw [powersetCard_eq_empty.mpr ((card_erase_le).trans_lt hc), sum_empty]
  · refine sum_subset (filter_subset_filter _ (filter_subset _ _)) fun A hA hA' => ?_
    have hc : A.card < m := by
      by_contra! hc
      exact hA' (by simp_all)
    rw [powersetCard_eq_empty.mpr hc, sum_empty]

/-- The excess is invariant under an embedding of the ground set. -/
private lemma excess_map {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ↪ β)
    (G : Finset (Finset α)) (m : ℕ) (x : β → ℝ) (k : α) :
    excess (G.map (mapEmbedding e).toEmbedding) m x (e k) = excess G m (x ∘ e) k := by
  simp only [excess, sum_filter, sum_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
    mem_map', ← map_erase, powersetCard_map, prod_map, Function.comp_apply]

/-- Degree zero: Frankl's conjecture for families containing the empty set and the ground set,
and without singleton members. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    0 < n → ∅ ∈ F → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ k : Fin n, {k} ∉ F) →
    ∃ k : Fin n, (F.filter (k ∉ ·)).card ≤ (F.filter (k ∈ ·)).card

/-- Positive degree: positive integer weights, the ground set is a member, there is no singleton
member, and each member has at least `m` points. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (y : Fin n → ℕ),
    0 < m → m < n → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ k : Fin n, {k} ∉ F) →
    (∀ A ∈ F, m ≤ A.card) → (∀ i, 0 < y i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, y i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, y i

theorem main : H1 → H2 → OMA.R_mo_514705_R1.H2 := by
  classical
  intro h1 h2 n m F x _ huc hne hx hsing
  suffices h : ∃ k, 0 ≤ excess F m x k by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, sub_nonneg.mp hk⟩
  obtain ⟨A₀, hA₀, hA₀ne⟩ := hne
  obtain ⟨U, hU, hmax⟩ := F.exists_max_image Finset.card ⟨A₀, hA₀⟩
  have covers (B) (hB : B ∈ F) : B ⊆ U := by
    have eq := eq_of_subset_of_card_le (subset_union_right (s₁ := B) (s₂ := U))
      (hmax (B ∪ U) (huc B hB U hU))
    exact eq.symm ▸ subset_union_left
  have hUne : U.Nonempty := hA₀ne.mono (covers A₀ hA₀)
  let e : Fin U.card ↪ Fin n := (U.orderEmbOfFin rfl).toEmbedding
  have he : univ.map e = U := by
    ext i
    have := Set.ext_iff.mp (range_orderEmbOfFin U rfl) i
    simpa [e] using this
  let G : Finset (Finset (Fin U.card)) := univ.filter fun A => A.map e ∈ F
  have memG (A) : A ∈ G ↔ A.map e ∈ F := by simp [G]
  have hGF : G.map (mapEmbedding e).toEmbedding = F := by
    ext A
    simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, memG]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact hB
    · intro hA
      obtain ⟨B, -, hB⟩ := subset_map_iff.mp (he.symm ▸ covers A hA : A ⊆ univ.map e)
      exact ⟨B, hB ▸ hA, hB.symm⟩
  have hGuc : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G := by
    intro A hA B hB
    rw [memG, map_union]
    exact huc _ ((memG A).mp hA) _ ((memG B).mp hB)
  have hGtop : univ ∈ G := by rw [memG, he]; exact hU
  have hGsing (k) : {k} ∉ G := by
    rw [memG, map_singleton]
    exact hsing (e k)
  suffices h : ∃ k, 0 ≤ excess G m (x ∘ e) k by
    obtain ⟨k, hk⟩ := h
    refine ⟨e k, ?_⟩
    rw [← excess_map, hGF] at hk
    exact hk
  have hpos : 0 < U.card := hUne.card_pos
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨k, hk⟩ := h1 U.card (insert ∅ G) hpos (mem_insert_self _ _)
      (mem_insert_of_mem hGtop)
      (by
        intro A hA B hB
        rcases mem_insert.mp hA with rfl | hA
        · simpa using hB
        rcases mem_insert.mp hB with rfl | hB
        · simpa using Or.inr hA
        exact mem_insert_of_mem (hGuc A hA B hB))
      (by
        intro k hk
        rcases mem_insert.mp hk with h | h
        · exact singleton_ne_empty k h
        · exact hGsing k h)
    refine ⟨k, ?_⟩
    have h₁ : (G.filter (k ∉ ·)).card ≤ ((insert ∅ G).filter (k ∉ ·)).card :=
      card_le_card (filter_subset_filter _ (subset_insert _ _))
    have h₂ : (insert ∅ G).filter (k ∈ ·) = G.filter (k ∈ ·) := by
      rw [filter_insert, if_neg (notMem_empty k)]
    rw [h₂] at hk
    have h₃ : ((G.filter (k ∉ ·)).card : ℝ) ≤ (G.filter (k ∈ ·)).card :=
      Nat.cast_le.mpr (h₁.trans hk)
    simpa [excess] using h₃
  by_cases hmU : m < U.card
  · refine discretize G m (fun y hy => ?_) (x ∘ e) fun i => hx (e i)
    obtain ⟨k, hk⟩ := h2 U.card m (G.filter (m ≤ ·.card)) y hm hmU
      (mem_filter.mpr ⟨hGtop, by simpa using hmU.le⟩)
      (by
        intro A hA B hB
        obtain ⟨hA, hAc⟩ := mem_filter.mp hA
        exact mem_filter.mpr ⟨hGuc A hA B (mem_filter.mp hB).1,
          hAc.trans (card_le_card subset_union_left)⟩)
      (fun k hk => hGsing k (mem_filter.mp hk).1)
      (fun A hA => (mem_filter.mp hA).2) hy
    refine ⟨k, ?_⟩
    rw [← excess_truncate]
    refine sub_nonneg.mpr ?_
    beta_reduce
    exact_mod_cast hk
  · refine ⟨⟨0, hpos⟩, ?_⟩
    have hz : ∑ A ∈ G.filter ((⟨0, hpos⟩ : Fin U.card) ∉ ·),
        ∑ B ∈ A.powersetCard m, ∏ i ∈ B, (x ∘ e) i = 0 := by
      refine sum_eq_zero fun A hA => ?_
      have hlt : A.card < U.card := by
        have := card_lt_univ_of_notMem (mem_filter.mp hA).2
        simpa using this
      rw [powersetCard_eq_empty.mpr (by omega), sum_empty]
    unfold excess
    rw [hz, sub_zero]
    exact sum_nonneg fun A _ => sum_nonneg fun B _ => prod_nonneg fun i _ => hx (e i)

end OMA.R_mo_514705_R1_H2_R2
