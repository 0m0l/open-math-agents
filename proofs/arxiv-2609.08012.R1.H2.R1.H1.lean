-- Credit: @longvvy
import OMAReductions.R_arxiv_2609_08012_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_arxiv_2609_08012_R1_H2_R1.H1`:
Sidorenko-type labelled-copy lower bound for `3`-edge `r`-uniform tight trees
(`3 ≤ r`, `r + 2 ≤ n`, `2 < d`).

Proof outline:
1. Classify every `3`-edge `r`-uniform tight tree on `Fin (3 + r - 1)` as either:
   - a `3`-star around an `(r - 1)`-shadow `A₀`, or
   - a `3`-edge tight path around an `(r - 2)`-core `C₀`.
2. In the `3`-star case, embed `(r - 1)!` orderings of each `(r - 1)`-shadow `A` together with
   `deg(A) * (deg(A) - 1) * (deg(A) - 2)` distinct triples of extensions, and apply the tangent
   bound `x(x - 1)(x - 2) ≥ d(d - 1)(d - 2) + (3d² - 6d + 2)(x - d)` for `d > 2`.
3. In the `3`-path case, prove the `r = 2` graph bound `labelledCopies P₄ G ≥ N d̄(d̄ - 1)(d̄ - 2)`
   for `d̄ > 2` (by deleting degree `≤ 1` vertices and bounding `A - C` via Cauchy–Schwarz),
   and sum it over all `(r - 2)`-link graphs `linkHost C` using the same tangent bound.
-/

namespace OMA.P_arxiv_2609_08012_R1_H2_R1_H1

open OMA.S_arxiv_2609_08012
open scoped BigOperators

/-! ### Part 1: Algebraic tangent bounds -/

private lemma cubic_tangent_le_nat (d : ℝ) (hd : 2 < d) (k : ℕ) :
    d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * ((k : ℝ) - d) ≤
      ((k * (k - 1) * (k - 2) : ℕ) : ℝ) := by
  by_cases hk : 2 ≤ k
  · have hk1 : 1 ≤ k := by omega
    have hcast : ((k * (k - 1) * (k - 2) : ℕ) : ℝ) =
        (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_sub hk, Nat.cast_one]
      push_cast
      ring
    rw [hcast]
    have hdiff : (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) -
        (d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * ((k : ℝ) - d)) =
        ((k : ℝ) - d) ^ 2 * ((k : ℝ) + 2 * d - 3) := by ring
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hpos : 0 ≤ ((k : ℝ) - d) ^ 2 * ((k : ℝ) + 2 * d - 3) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  · have hk_le : k ≤ 1 := by omega
    have hzero : k * (k - 1) * (k - 2) = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl <;> simp
    rw [hzero, Nat.cast_zero]
    have hslope : 0 ≤ 3 * d ^ 2 - 6 * d + 2 := by nlinarith
    have hkr : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
    have hle : d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * ((k : ℝ) - d) ≤
        d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * (2 - d) := by
      nlinarith
    have hval : d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * (2 - d) =
        -(d - 2) ^ 2 * (2 * d - 1) := by ring
    have hneg : -(d - 2) ^ 2 * (2 * d - 1) ≤ 0 := by nlinarith
    linarith

private lemma cubic_tangent_branch (d x val : ℝ) (hd : 2 < d) (hval_nn : 0 ≤ val)
    (hgt : 2 < x → x * (x - 1) * (x - 2) ≤ val) :
    d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * (x - d) ≤ val := by
  by_cases hx : 2 < x
  · have hdiff : x * (x - 1) * (x - 2) -
        (d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * (x - d)) =
        (x - d) ^ 2 * (x + 2 * d - 3) := by ring
    have hnn : 0 ≤ (x - d) ^ 2 * (x + 2 * d - 3) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith [hgt hx]
  · have hx_le : x ≤ 2 := le_of_not_gt hx
    have hslope : 0 ≤ 3 * d ^ 2 - 6 * d + 2 := by nlinarith
    have hle : d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * (x - d) ≤
        d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * (2 - d) := by nlinarith
    have hval_eq : d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * (2 - d) =
        -(d - 2) ^ 2 * (2 * d - 1) := by ring
    have hneg : -(d - 2) ^ 2 * (2 * d - 1) ≤ 0 := by nlinarith
    linarith

/-! ### Part 2: Classification of 3-edge r-uniform tight trees -/

private lemma t3_tree_shape (r : ℕ) (hr : 3 ≤ r)
    (tree : Finset (Finset (Fin (3 + r - 1)))) (htree : IsTightTree r 3 tree) :
    (∃ (x₀ x₁ x₂ : Fin (3 + r - 1)) (A₀ : Finset (Fin (3 + r - 1))),
      x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
      x₀ ∉ A₀ ∧ x₁ ∉ A₀ ∧ x₂ ∉ A₀ ∧
      A₀.card = r - 1 ∧
      tree = {insert x₀ A₀, insert x₁ A₀, insert x₂ A₀}) ∨
    (∃ (v₀ v₁ v₂ v₃ : Fin (3 + r - 1)) (C₀ : Finset (Fin (3 + r - 1))),
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      v₀ ∉ C₀ ∧ v₁ ∉ C₀ ∧ v₂ ∉ C₀ ∧ v₃ ∉ C₀ ∧
      C₀.card = r - 2 ∧
      tree = {insert v₀ (insert v₁ C₀), insert v₁ (insert v₂ C₀), insert v₂ (insert v₃ C₀)}) := by
  obtain ⟨hunif, _, order, hmap, htight⟩ := htree
  let i₀ : Fin 3 := ⟨0, by decide⟩
  let i₁ : Fin 3 := ⟨1, by decide⟩
  let i₂ : Fin 3 := ⟨2, by decide⟩
  have huniv3 : (Finset.univ : Finset (Fin 3)) = {i₀, i₁, i₂} := by
    ext x; fin_cases x <;> rfl
  have htree_eq : tree = {order i₀, order i₁, order i₂} := by
    rw [← hmap, huniv3]
    ext e
    simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hi with rfl | rfl | rfl <;> simp
    · intro he
      rcases he with rfl | rfl | rfl
      · exact ⟨i₀, Or.inl rfl, rfl⟩
      · exact ⟨i₁, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨i₂, Or.inr (Or.inr rfl), rfl⟩
  have h0_mem : order i₀ ∈ tree := by rw [htree_eq]; simp
  have h1_mem : order i₁ ∈ tree := by rw [htree_eq]; simp
  have h2_mem : order i₂ ∈ tree := by rw [htree_eq]; simp
  have h0_card : (order i₀).card = r := hunif _ h0_mem
  have h1_card : (order i₁).card = r := hunif _ h1_mem
  have h2_card : (order i₂).card = r := hunif _ h2_mem
  -- Step i₁
  obtain ⟨z₁, hz₁_in, p₁, hp₁_lt, hz₁_not_prev, hS₁_sub⟩ := htight i₁ (by decide)
  have hp₁_eq : p₁ = i₀ := by fin_cases p₁ <;> simp [i₀, i₁] at hp₁_lt ⊢
  subst hp₁_eq
  have hz₁_not₀ : z₁ ∉ order i₀ := hz₁_not_prev i₀ hp₁_lt
  let S₁ := (order i₁).erase z₁
  have hS₁_card : S₁.card = r - 1 := by rw [Finset.card_erase_of_mem hz₁_in, h1_card]
  have h1_eq : order i₁ = insert z₁ S₁ := (Finset.insert_erase hz₁_in).symm
  have hz₁_not_S₁ : z₁ ∉ S₁ := Finset.notMem_erase z₁ (order i₁)
  have hdiff0_card : (order i₀ \ S₁).card = 1 := by
    rw [Finset.card_sdiff_of_subset hS₁_sub, h0_card, hS₁_card]; omega
  obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hdiff0_card
  have hx₀_mem_diff : x₀ ∈ order i₀ \ S₁ := hx₀_eq ▸ Finset.mem_singleton_self x₀
  have hx₀_in₀ : x₀ ∈ order i₀ := (Finset.mem_sdiff.mp hx₀_mem_diff).1
  have hx₀_not_S₁ : x₀ ∉ S₁ := (Finset.mem_sdiff.mp hx₀_mem_diff).2
  have hx₀_ne_z₁ : x₀ ≠ z₁ := fun h => hz₁_not₀ (h ▸ hx₀_in₀)
  have h0_eq : order i₀ = insert x₀ S₁ := by
    rw [← Finset.sdiff_union_of_subset hS₁_sub, hx₀_eq, Finset.singleton_union]
  -- Step i₂
  obtain ⟨z₂, hz₂_in, p₂, hp₂_lt, hz₂_not_prev, hS₂_sub⟩ := htight i₂ (by decide)
  have hz₂_not₀ : z₂ ∉ order i₀ := hz₂_not_prev i₀ (by decide)
  have hz₂_not₁ : z₂ ∉ order i₁ := hz₂_not_prev i₁ (by decide)
  have hz₂_ne_x₀ : z₂ ≠ x₀ := fun h => hz₂_not₀ (h ▸ hx₀_in₀)
  have hz₂_ne_z₁ : z₂ ≠ z₁ := fun h => hz₂_not₁ (h ▸ hz₁_in)
  have hz₂_not_S₁ : z₂ ∉ S₁ := fun h => hz₂_not₁ (h1_eq ▸ Finset.mem_insert_of_mem h)
  let S₂ := (order i₂).erase z₂
  have hS₂_card : S₂.card = r - 1 := by rw [Finset.card_erase_of_mem hz₂_in, h2_card]
  have h2_eq : order i₂ = insert z₂ S₂ := (Finset.insert_erase hz₂_in).symm
  fin_cases p₂
  · -- p₂ = i₀
    have hdiff_card : (order i₀ \ S₂).card = 1 := by
      rw [Finset.card_sdiff_of_subset hS₂_sub, h0_card, hS₂_card]; omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hy_mem_diff : y ∈ order i₀ \ S₂ := hy_eq ▸ Finset.mem_singleton_self y
    have hy_in₀ : y ∈ order i₀ := (Finset.mem_sdiff.mp hy_mem_diff).1
    have hy_not_S₂ : y ∉ S₂ := (Finset.mem_sdiff.mp hy_mem_diff).2
    have h0_eq_y : order i₀ = insert y S₂ := by
      rw [← Finset.sdiff_union_of_subset hS₂_sub, hy_eq, Finset.singleton_union]
    by_cases hyx : y = x₀
    · subst hyx
      have hS₂_eq_S₁ : S₂ = S₁ := by
        have h1 : S₂ = (order i₀).erase y := by rw [h0_eq_y, Finset.erase_insert hy_not_S₂]
        have h2 : S₁ = (order i₀).erase y := by rw [h0_eq, Finset.erase_insert hx₀_not_S₁]
        exact h1.trans h2.symm
      left
      refine ⟨y, z₁, z₂, S₁, hx₀_ne_z₁, hz₂_ne_x₀.symm, hz₂_ne_z₁.symm,
        hx₀_not_S₁, hz₁_not_S₁, hz₂_not_S₁, hS₁_card, ?_⟩
      rw [htree_eq, h0_eq, h1_eq, h2_eq, hS₂_eq_S₁]
    · have hy_in_S₁ : y ∈ S₁ := by
        rw [h0_eq] at hy_in₀
        exact (Finset.mem_insert.mp hy_in₀).resolve_left hyx
      let C₀ := S₁.erase y
      have hC₀_card : C₀.card = r - 2 := by
        rw [Finset.card_erase_of_mem hy_in_S₁, hS₁_card]; omega
      have hS₁_eq_yC : S₁ = insert y C₀ := (Finset.insert_erase hy_in_S₁).symm
      have hy_not_C₀ : y ∉ C₀ := Finset.notMem_erase y S₁
      have hx₀_not_C₀ : x₀ ∉ C₀ := fun h => hx₀_not_S₁ (Finset.erase_subset y S₁ h)
      have hz₁_not_C₀ : z₁ ∉ C₀ := fun h => hz₁_not_S₁ (Finset.erase_subset y S₁ h)
      have hz₂_not_C₀ : z₂ ∉ C₀ := fun h => hz₂_not_S₁ (Finset.erase_subset y S₁ h)
      have hS₂_eq_xC : S₂ = insert x₀ C₀ := by
        have hs1 : S₂ = (order i₀).erase y := by rw [h0_eq_y, Finset.erase_insert hy_not_S₂]
        rw [hs1, h0_eq, hS₁_eq_yC, Finset.erase_insert_of_ne (Ne.symm hyx),
          Finset.erase_insert hy_not_C₀]
      have hy_ne_z₁ : y ≠ z₁ := fun h => hz₁_not_S₁ (h ▸ hy_in_S₁)
      have hy_ne_z₂ : y ≠ z₂ := fun h => hz₂_not_S₁ (h ▸ hy_in_S₁)
      right
      refine ⟨z₁, y, x₀, z₂, C₀, hy_ne_z₁.symm, hx₀_ne_z₁.symm, hz₂_ne_z₁.symm,
        hyx, hy_ne_z₂, hz₂_ne_x₀.symm, hz₁_not_C₀, hy_not_C₀, hx₀_not_C₀, hz₂_not_C₀,
        hC₀_card, ?_⟩
      rw [htree_eq, h0_eq, h1_eq, h2_eq, hS₁_eq_yC, hS₂_eq_xC]
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [Finset.insert_comm x₀ y C₀, Finset.insert_comm z₂ x₀ C₀]
      tauto
  · -- p₂ = i₁
    have hdiff_card : (order i₁ \ S₂).card = 1 := by
      rw [Finset.card_sdiff_of_subset hS₂_sub, h1_card, hS₂_card]; omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hy_mem_diff : y ∈ order i₁ \ S₂ := hy_eq ▸ Finset.mem_singleton_self y
    have hy_in₁ : y ∈ order i₁ := (Finset.mem_sdiff.mp hy_mem_diff).1
    have hy_not_S₂ : y ∉ S₂ := (Finset.mem_sdiff.mp hy_mem_diff).2
    have h1_eq_y : order i₁ = insert y S₂ := by
      rw [← Finset.sdiff_union_of_subset hS₂_sub, hy_eq, Finset.singleton_union]
    by_cases hyz : y = z₁
    · subst hyz
      have hS₂_eq_S₁ : S₂ = S₁ := by
        have h1 : S₂ = (order i₁).erase y := by rw [h1_eq_y, Finset.erase_insert hy_not_S₂]
        have h2 : S₁ = (order i₁).erase y := by rw [h1_eq, Finset.erase_insert hz₁_not_S₁]
        exact h1.trans h2.symm
      left
      refine ⟨x₀, y, z₂, S₁, hx₀_ne_z₁, hz₂_ne_x₀.symm, hz₂_ne_z₁.symm,
        hx₀_not_S₁, hz₁_not_S₁, hz₂_not_S₁, hS₁_card, ?_⟩
      rw [htree_eq, h0_eq, h1_eq, h2_eq, hS₂_eq_S₁]
    · have hy_in_S₁ : y ∈ S₁ := by
        rw [h1_eq] at hy_in₁
        exact (Finset.mem_insert.mp hy_in₁).resolve_left hyz
      let C₀ := S₁.erase y
      have hC₀_card : C₀.card = r - 2 := by
        rw [Finset.card_erase_of_mem hy_in_S₁, hS₁_card]; omega
      have hS₁_eq_yC : S₁ = insert y C₀ := (Finset.insert_erase hy_in_S₁).symm
      have hy_not_C₀ : y ∉ C₀ := Finset.notMem_erase y S₁
      have hx₀_not_C₀ : x₀ ∉ C₀ := fun h => hx₀_not_S₁ (Finset.erase_subset y S₁ h)
      have hz₁_not_C₀ : z₁ ∉ C₀ := fun h => hz₁_not_S₁ (Finset.erase_subset y S₁ h)
      have hz₂_not_C₀ : z₂ ∉ C₀ := fun h => hz₂_not_S₁ (Finset.erase_subset y S₁ h)
      have hS₂_eq_zC : S₂ = insert z₁ C₀ := by
        have hs1 : S₂ = (order i₁).erase y := by rw [h1_eq_y, Finset.erase_insert hy_not_S₂]
        rw [hs1, h1_eq, hS₁_eq_yC, Finset.erase_insert_of_ne (Ne.symm hyz),
          Finset.erase_insert hy_not_C₀]
      have hx₀_ne_y : x₀ ≠ y := fun h => hx₀_not_S₁ (h ▸ hy_in_S₁)
      have hy_ne_z₂ : y ≠ z₂ := fun h => hz₂_not_S₁ (h ▸ hy_in_S₁)
      right
      refine ⟨x₀, y, z₁, z₂, C₀, hx₀_ne_y, hx₀_ne_z₁, hz₂_ne_x₀.symm,
        hyz, hy_ne_z₂, hz₂_ne_z₁.symm, hx₀_not_C₀, hy_not_C₀, hz₁_not_C₀, hz₂_not_C₀,
        hC₀_card, ?_⟩
      rw [htree_eq, h0_eq, h1_eq, h2_eq, hS₁_eq_yC, hS₂_eq_zC]
      ext e
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [Finset.insert_comm z₁ y C₀, Finset.insert_comm z₂ z₁ C₀]
  · exact absurd hp₂_lt (lt_irrefl _)

/-! ### Part 3: The 3-star case -/

private lemma star_labelledCopies_ge {n r : ℕ} (hr : 3 ≤ r)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (tree : Finset (Finset (Fin (3 + r - 1))))
    (x₀ x₁ x₂ : Fin (3 + r - 1)) (A₀ : Finset (Fin (3 + r - 1)))
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₁₂ : x₁ ≠ x₂)
    (hx₀A : x₀ ∉ A₀) (hx₁A : x₁ ∉ A₀) (hx₂A : x₂ ∉ A₀)
    (hA₀_card : A₀.card = r - 1)
    (htree_eq : tree = {insert x₀ A₀, insert x₁ A₀, insert x₂ A₀}) :
    (r - 1).factorial *
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 1),
        (host.filter (fun e => A ⊆ e)).card *
          ((host.filter (fun e => A ⊆ e)).card - 1) *
          ((host.filter (fun e => A ⊆ e)).card - 2) ≤
      labelledCopies tree host := by
  classical
  let k : ℕ := r - 1
  have hlen : k + 3 = 3 + r - 1 := by dsimp only [k]; omega
  let eA₀ : Fin k ≃ A₀ :=
    ((Fintype.equivFin A₀).trans (finCongr (Fintype.card_coe A₀ |>.trans hA₀_card))).symm
  let φ : Fin (k + 3) → Fin (3 + r - 1) := fun i =>
    if i.val = 0 then x₀
    else if i.val = 1 then x₁
    else if i.val = 2 then x₂
    else (eA₀ ⟨i.val - 3, by omega⟩).1
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    dsimp only [φ] at hab
    by_cases ha0 : a.val = 0
    · rw [if_pos ha0] at hab
      by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · rw [if_neg hb0] at hab
        by_cases hb1 : b.val = 1
        · rw [if_pos hb1] at hab; exact absurd hab hx₀₁
        · rw [if_neg hb1] at hab
          by_cases hb2 : b.val = 2
          · rw [if_pos hb2] at hab; exact absurd hab hx₀₂
          · rw [if_neg hb2] at hab; exact absurd (hab ▸ (eA₀ ⟨b.val - 3, by omega⟩).2) hx₀A
    · rw [if_neg ha0] at hab
      by_cases ha1 : a.val = 1
      · rw [if_pos ha1] at hab
        by_cases hb0 : b.val = 0
        · rw [if_pos hb0] at hab; exact absurd hab.symm hx₀₁
        · rw [if_neg hb0] at hab
          by_cases hb1 : b.val = 1
          · exact Fin.ext (by omega)
          · rw [if_neg hb1] at hab
            by_cases hb2 : b.val = 2
            · rw [if_pos hb2] at hab; exact absurd hab hx₁₂
            · rw [if_neg hb2] at hab; exact absurd (hab ▸ (eA₀ ⟨b.val - 3, by omega⟩).2) hx₁A
      · rw [if_neg ha1] at hab
        by_cases ha2 : a.val = 2
        · rw [if_pos ha2] at hab
          by_cases hb0 : b.val = 0
          · rw [if_pos hb0] at hab; exact absurd hab.symm hx₀₂
          · rw [if_neg hb0] at hab
            by_cases hb1 : b.val = 1
            · rw [if_pos hb1] at hab; exact absurd hab.symm hx₁₂
            · rw [if_neg hb1] at hab
              by_cases hb2 : b.val = 2
              · exact Fin.ext (by omega)
              · rw [if_neg hb2] at hab; exact absurd (hab ▸ (eA₀ ⟨b.val - 3, by omega⟩).2) hx₂A
        · rw [if_neg ha2] at hab
          by_cases hb0 : b.val = 0
          · rw [if_pos hb0] at hab; exact absurd (hab.symm ▸ (eA₀ ⟨a.val - 3, by omega⟩).2) hx₀A
          · rw [if_neg hb0] at hab
            by_cases hb1 : b.val = 1
            · rw [if_pos hb1] at hab; exact absurd (hab.symm ▸ (eA₀ ⟨a.val - 3, by omega⟩).2) hx₁A
            · rw [if_neg hb1] at hab
              by_cases hb2 : b.val = 2
              · rw [if_pos hb2] at hab; exact absurd (hab.symm ▸ (eA₀ ⟨a.val - 3, by omega⟩).2) hx₂A
              · rw [if_neg hb2] at hab
                have hv := congrArg (Fin.val : Fin k → ℕ) (eA₀.injective (Subtype.ext hab))
                dsimp only at hv; exact Fin.ext (by omega)
  let eT : Fin (k + 3) ≃ Fin (3 + r - 1) :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hlen]⟩)
  let j₀ : Fin (k + 3) := ⟨0, by omega⟩
  let j₁ : Fin (k + 3) := ⟨1, by omega⟩
  let j₂ : Fin (k + 3) := ⟨2, by omega⟩
  let tailFn : Fin k → Fin (k + 3) := fun j => ⟨j.val + 3, by omega⟩
  have htail_inj : Function.Injective tailFn := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp only [tailFn] at this; omega)
  let tailEmb : Fin k ↪ Fin (k + 3) := ⟨tailFn, htail_inj⟩
  have heT_0 : eT j₀ = x₀ := rfl
  have heT_1 : eT j₁ = x₁ := rfl
  have heT_2 : eT j₂ = x₂ := rfl
  have heT_tail : ∀ j : Fin k, eT (tailEmb j) = (eA₀ j).1 := by
    intro j
    change φ ⟨j.val + 3, _⟩ = (eA₀ j).1
    dsimp only [φ]
    have h0 : j.val + 3 ≠ 0 := by omega
    have h1 : j.val + 3 ≠ 1 := by omega
    have h2 : j.val + 3 ≠ 2 := by omega
    rw [if_neg h0, if_neg h1, if_neg h2]
    congr 2
  have hmap_A₀ : (Finset.univ : Finset (Fin k)).map (tailEmb.trans eT.toEmbedding) = A₀ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, true_and]
    constructor
    · rintro ⟨j, rfl⟩; rw [heT_tail]; exact (eA₀ j).2
    · intro hx; refine ⟨eA₀.symm ⟨x, hx⟩, ?_⟩
      rw [heT_tail]; exact congrArg Subtype.val (eA₀.apply_symm_apply ⟨x, hx⟩)
  let N : Finset (Fin n) → Finset (Fin n) :=
    fun A => Finset.univ.filter (fun u => u ∉ A ∧ insert u A ∈ host)
  let Triples : Finset (Fin n) → Finset (Σ _ : Fin n × Fin n, Fin n) :=
    fun A => (N A).offDiag.sigma (fun uv => ((N A).erase uv.1).erase uv.2)
  let SigmaStar : Finset (Σ _ : Fin k ↪ Fin n, Σ _ : Fin n × Fin n, Fin n) :=
    Finset.univ.sigma (fun g' => Triples (Finset.univ.map g'))
  let mkFn : (Fin k ↪ Fin n) → Fin n → Fin n → Fin n → Fin (k + 3) → Fin n :=
    fun g' u₀ u₁ u₂ i =>
      if i.val = 0 then u₀
      else if i.val = 1 then u₁
      else if i.val = 2 then u₂
      else g' ⟨i.val - 3, by omega⟩
  have hmkFn_inj : ∀ (g' : Fin k ↪ Fin n) (u₀ u₁ u₂ : Fin n),
      u₀ ∉ Finset.univ.map g' → u₁ ∉ Finset.univ.map g' → u₂ ∉ Finset.univ.map g' →
      u₀ ≠ u₁ → u₀ ≠ u₂ → u₁ ≠ u₂ →
      Function.Injective (mkFn g' u₀ u₁ u₂) := by
    intro g' u₀ u₁ u₂ h0 h1 h2 h01 h02 h12 a b hab
    dsimp only [mkFn] at hab
    by_cases ha0 : a.val = 0
    · rw [if_pos ha0] at hab
      by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · rw [if_neg hb0] at hab
        by_cases hb1 : b.val = 1
        · rw [if_pos hb1] at hab; exact absurd hab h01
        · rw [if_neg hb1] at hab
          by_cases hb2 : b.val = 2
          · rw [if_pos hb2] at hab; exact absurd hab h02
          · rw [if_neg hb2] at hab
            exact absurd (hab ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _)) h0
    · rw [if_neg ha0] at hab
      by_cases ha1 : a.val = 1
      · rw [if_pos ha1] at hab
        by_cases hb0 : b.val = 0
        · rw [if_pos hb0] at hab; exact absurd hab.symm h01
        · rw [if_neg hb0] at hab
          by_cases hb1 : b.val = 1
          · exact Fin.ext (by omega)
          · rw [if_neg hb1] at hab
            by_cases hb2 : b.val = 2
            · rw [if_pos hb2] at hab; exact absurd hab h12
            · rw [if_neg hb2] at hab
              exact absurd (hab ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _)) h1
      · rw [if_neg ha1] at hab
        by_cases ha2 : a.val = 2
        · rw [if_pos ha2] at hab
          by_cases hb0 : b.val = 0
          · rw [if_pos hb0] at hab; exact absurd hab.symm h02
          · rw [if_neg hb0] at hab
            by_cases hb1 : b.val = 1
            · rw [if_pos hb1] at hab; exact absurd hab.symm h12
            · rw [if_neg hb1] at hab
              by_cases hb2 : b.val = 2
              · exact Fin.ext (by omega)
              · rw [if_neg hb2] at hab
                exact absurd (hab ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _)) h2
        · rw [if_neg ha2] at hab
          by_cases hb0 : b.val = 0
          · rw [if_pos hb0] at hab
            exact absurd (hab.symm ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _)) h0
          · rw [if_neg hb0] at hab
            by_cases hb1 : b.val = 1
            · rw [if_pos hb1] at hab
              exact absurd (hab.symm ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _)) h1
            · rw [if_neg hb1] at hab
              by_cases hb2 : b.val = 2
              · rw [if_pos hb2] at hab
                exact absurd (hab.symm ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _)) h2
              · rw [if_neg hb2] at hab
                have hv := congrArg (Fin.val : Fin k → ℕ) (g'.injective hab)
                dsimp only at hv; exact Fin.ext (by omega)
  let toCopy : SigmaStar → {f : Fin (3 + r - 1) ↪ Fin n // ∀ e ∈ tree, e.map f ∈ host} :=
    fun ⟨⟨g', ⟨⟨u₀, u₁⟩, u₂⟩⟩, hp⟩ => by
      have hp_tri := (Finset.mem_sigma.mp hp).2
      have hp_sig := Finset.mem_sigma.mp hp_tri
      have huv := Finset.mem_offDiag.mp hp_sig.1
      have hu₀_mem := Finset.mem_filter.mp huv.1
      have hu₁_mem := Finset.mem_filter.mp huv.2.1
      have hu₂_er := Finset.mem_erase.mp hp_sig.2
      have hu₂_er1 := Finset.mem_erase.mp hu₂_er.2
      have hu₂_mem := Finset.mem_filter.mp hu₂_er1.2
      let embG : Fin (k + 3) ↪ Fin n :=
        ⟨mkFn g' u₀ u₁ u₂, hmkFn_inj g' u₀ u₁ u₂
          hu₀_mem.2.1 hu₁_mem.2.1 hu₂_mem.2.1 huv.2.2 hu₂_er1.1.symm hu₂_er.1.symm⟩
      refine ⟨eT.symm.toEmbedding.trans embG, ?_⟩
      have hmap_sub : ∀ f : Fin (3 + r - 1) ↪ Fin n,
          A₀.map f = (Finset.univ : Finset (Fin k)).map (tailEmb.trans (eT.toEmbedding.trans f)) := by
        intro f; rw [← hmap_A₀, Finset.map_map]; rfl
      have hcan : eT.toEmbedding.trans (eT.symm.toEmbedding.trans embG) = embG := by
        apply Function.Embedding.ext; intro i; simp
      have htail_embG : tailEmb.trans embG = g' := by
        apply Function.Embedding.ext; intro j
        change mkFn g' u₀ u₁ u₂ ⟨j.val + 3, by omega⟩ = g' j
        dsimp only [mkFn]
        have hn0 : j.val + 3 ≠ 0 := by omega
        have hn1 : j.val + 3 ≠ 1 := by omega
        have hn2 : j.val + 3 ≠ 2 := by omega
        rw [if_neg hn0, if_neg hn1, if_neg hn2]
        exact congrArg g' (Fin.ext (by dsimp only; omega))
      intro e he
      rw [htree_eq] at he
      rcases Finset.mem_insert.mp he with rfl | he'
      · rw [Finset.map_insert, hmap_sub _, hcan, htail_embG]
        have h0 : (eT.symm.toEmbedding.trans embG) x₀ = u₀ := by
          simp [eT.symm_apply_eq.mpr heT_0.symm, embG, mkFn, j₀]
        rw [h0]; exact hu₀_mem.2.2
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · rw [Finset.map_insert, hmap_sub _, hcan, htail_embG]
          have h1 : (eT.symm.toEmbedding.trans embG) x₁ = u₁ := by
            simp [eT.symm_apply_eq.mpr heT_1.symm, embG, mkFn, j₁]
          rw [h1]; exact hu₁_mem.2.2
        · rw [Finset.mem_singleton.mp he'', Finset.map_insert, hmap_sub _, hcan, htail_embG]
          have h2 : (eT.symm.toEmbedding.trans embG) x₂ = u₂ := by
            simp [eT.symm_apply_eq.mpr heT_2.symm, embG, mkFn, j₂]
          rw [h2]; exact hu₂_mem.2.2
  have htoCopy_inj : Function.Injective toCopy := by
    rintro ⟨⟨g₁, ⟨⟨u₀, u₁⟩, u₂⟩⟩, hp₁⟩ ⟨⟨g₂, ⟨⟨v₀, v₁⟩, v₂⟩⟩, hp₂⟩ h
    have hf_eq := congrArg Subtype.val h
    have hu₀ : u₀ = v₀ := by
      have := congrArg (fun f : Fin (3 + r - 1) ↪ Fin n => f x₀) hf_eq
      dsimp only [toCopy] at this
      rw [← heT_0] at this
      simpa [j₀, mkFn] using this
    have hu₁ : u₁ = v₁ := by
      have := congrArg (fun f : Fin (3 + r - 1) ↪ Fin n => f x₁) hf_eq
      dsimp only [toCopy] at this
      rw [← heT_1] at this
      simpa [j₁, mkFn] using this
    have hu₂ : u₂ = v₂ := by
      have := congrArg (fun f : Fin (3 + r - 1) ↪ Fin n => f x₂) hf_eq
      dsimp only [toCopy] at this
      rw [← heT_2] at this
      simpa [j₂, mkFn] using this
    have hg : g₁ = g₂ := by
      apply Function.Embedding.ext; intro j
      have := congrArg (fun f : Fin (3 + r - 1) ↪ Fin n => f (eT (tailEmb j))) hf_eq
      dsimp only [toCopy] at this
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at this
      change mkFn g₁ u₀ u₁ u₂ ⟨j.val + 3, by omega⟩ = mkFn g₂ v₀ v₁ v₂ ⟨j.val + 3, by omega⟩ at this
      dsimp only [mkFn] at this
      have hn0 : j.val + 3 ≠ 0 := by omega
      have hn1 : j.val + 3 ≠ 1 := by omega
      have hn2 : j.val + 3 ≠ 2 := by omega
      rw [if_neg hn0, if_neg hn1, if_neg hn2] at this
      simpa [Fin.ext_iff] using this
    subst hu₀ hu₁ hu₂ hg; rfl
  have hle_copies : Fintype.card SigmaStar ≤ labelledCopies tree host := by
    unfold labelledCopies
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective toCopy htoCopy_inj
  have htri_card : ∀ A : Finset (Fin n),
      (Triples A).card = (N A).card * ((N A).card - 1) * ((N A).card - 2) := by
    intro A
    dsimp only [Triples]
    rw [Finset.card_sigma]
    have hconst : ∀ uv ∈ (N A).offDiag, (((N A).erase uv.1).erase uv.2).card = (N A).card - 2 := by
      intro uv huv
      have hu1 : uv.1 ∈ N A := (Finset.mem_offDiag.mp huv).1
      have hu2 : uv.2 ∈ N A := (Finset.mem_offDiag.mp huv).2.1
      have hne : uv.1 ≠ uv.2 := (Finset.mem_offDiag.mp huv).2.2
      have h2_er : uv.2 ∈ (N A).erase uv.1 := Finset.mem_erase.mpr ⟨hne.symm, hu2⟩
      rw [Finset.card_erase_of_mem h2_er, Finset.card_erase_of_mem hu1]
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      Finset.offDiag_card, Nat.mul_sub_one]
  have hsigma_card : Fintype.card SigmaStar =
      k.factorial * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (host.filter (fun e => A ⊆ e)).card *
          ((host.filter (fun e => A ⊆ e)).card - 1) *
          ((host.filter (fun e => A ⊆ e)).card - 2) := by
    rw [Fintype.card_coe]
    dsimp only [SigmaStar]
    rw [Finset.card_sigma]
    simp_rw [htri_card]
    let Uk := (Finset.univ : Finset (Fin n)).powersetCard k
    have hmaps : ∀ g' ∈ (Finset.univ : Finset (Fin k ↪ Fin n)), Finset.univ.map g' ∈ Uk := by
      intro g' _
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hA_card : A.card = k := (Finset.mem_powersetCard.mp hA).2
    have hcongr : ∀ g' ∈ Finset.univ.filter (fun g' : Fin k ↪ Fin n => Finset.univ.map g' = A),
        (N (Finset.univ.map g')).card * ((N (Finset.univ.map g')).card - 1) *
          ((N (Finset.univ.map g')).card - 2) =
        (N A).card * ((N A).card - 1) * ((N A).card - 2) := by
      intro g' hg'; rw [(Finset.mem_filter.mp hg').2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      OMA.R_arxiv_2609_08012_R1_H2_R1.card_emb_image_eq_factorial n k A hA_card, smul_eq_mul]
    have hNA_eq : (N A).card = (host.filter (fun e => A ⊆ e)).card := by
      have himg : (N A).image (fun u => insert u A) = host.filter (fun e => A ⊆ e) := by
        ext e
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, N]
        constructor
        · rintro ⟨u, ⟨_, hins⟩, rfl⟩; exact ⟨hins, Finset.subset_insert u A⟩
        · rintro ⟨he_host, hAe⟩
          have hdiff : (e \ A).card = 1 := by
            rw [Finset.card_sdiff_of_subset hAe, hhost e he_host, hA_card]; dsimp only [k]; omega
          obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdiff
          have hu_mem : u ∈ e \ A := hu_eq ▸ Finset.mem_singleton_self u
          have hu_not_A : u ∉ A := (Finset.mem_sdiff.mp hu_mem).2
          have hins_eq : insert u A = e := by
            rw [← Finset.singleton_union, ← hu_eq, Finset.sdiff_union_of_subset hAe]
          exact ⟨u, ⟨hu_not_A, hins_eq.symm ▸ he_host⟩, hins_eq⟩
      have hinj : Set.InjOn (fun u : Fin n => insert u A) (N A) := by
        intro u₁ hu₁ u₂ hu₂ hins_eq
        dsimp only at hins_eq
        have hu₁_not : u₁ ∉ A := (Finset.mem_filter.mp hu₁).2.1
        have hu₁_in : u₁ ∈ insert u₂ A := hins_eq ▸ Finset.mem_insert_self u₁ A
        exact (Finset.mem_insert.mp hu₁_in).resolve_right hu₁_not
      rw [← himg, Finset.card_image_of_injOn hinj]
    rw [hNA_eq]
  linarith

private lemma star_case (n r : ℕ) (hr : 3 ≤ r)
    (d : ℝ) (hd : 2 < d)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (hcard : d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ))
    (tree : Finset (Finset (Fin (3 + r - 1))))
    (x₀ x₁ x₂ : Fin (3 + r - 1)) (A₀ : Finset (Fin (3 + r - 1)))
    (hx₀₁ : x₀ ≠ x₁) (hx₀₂ : x₀ ≠ x₂) (hx₁₂ : x₁ ≠ x₂)
    (hx₀A : x₀ ∉ A₀) (hx₁A : x₁ ∉ A₀) (hx₂A : x₂ ∉ A₀)
    (hA₀_card : A₀.card = r - 1)
    (htree_eq : tree = {insert x₀ A₀, insert x₁ A₀, insert x₂ A₀}) :
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d 3 ≤
      (labelledCopies tree host : ℝ) := by
  have hcopies_nat := star_labelledCopies_ge hr host hhost tree x₀ x₁ x₂ A₀
    hx₀₁ hx₀₂ hx₁₂ hx₀A hx₁A hx₂A hA₀_card htree_eq
  have hcopies_real : ((r - 1).factorial : ℝ) *
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (r - 1),
        (((host.filter (fun e => A ⊆ e)).card *
          ((host.filter (fun e => A ⊆ e)).card - 1) *
          ((host.filter (fun e => A ⊆ e)).card - 2) : ℕ) : ℝ) ≤
      (labelledCopies tree host : ℝ) := by
    exact_mod_cast hcopies_nat
  have hff3 : fallingFactorial d 3 = d * (d - 1) * (d - 2) := by
    unfold fallingFactorial
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero]
    push_cast; ring
  rw [hff3]
  let Uk := (Finset.univ : Finset (Fin n)).powersetCard (r - 1)
  have hUk_card : Uk.card = n.choose (r - 1) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let deg : Finset (Fin n) → ℕ := fun A => (host.filter (fun e => A ⊆ e)).card
  have hdouble : (∑ A ∈ Uk, deg A) = r * host.card := by
    calc
      (∑ A ∈ Uk, deg A) = ∑ A ∈ Uk, (host.filter (fun e => A ⊆ e)).card := rfl
      _ = ∑ e ∈ host, (Uk.filter (fun A => A ⊆ e)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ _e ∈ host, r := by
            refine Finset.sum_congr rfl fun e he => ?_
            have he_eq : Uk.filter (fun A => A ⊆ e) = e.powersetCard (r - 1) := by
              ext A; simp only [Uk, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.subset_univ, true_and]
              exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
            rw [he_eq, Finset.card_powersetCard, hhost e he]
            have hr1 : r = (r - 1) + 1 := by omega
            have hch := Nat.choose_succ_self_right (r - 1)
            rwa [← hr1] at hch
      _ = r * host.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hr_pos : (0 : ℝ) < r := by positivity
  have hS_ge : d * (Uk.card : ℝ) ≤ ∑ A ∈ Uk, (deg A : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hcard hr_pos.le
    have hlhs : (r : ℝ) * (d / (r : ℝ) * (n.choose (r - 1) : ℝ)) =
        d * (n.choose (r - 1) : ℝ) := by field_simp [hr_pos.ne']
    have hrhs : (r : ℝ) * (host.card : ℝ) = ∑ A ∈ Uk, (deg A : ℝ) := by
      have hcast : ((r * host.card : ℕ) : ℝ) = ((∑ A ∈ Uk, deg A : ℕ) : ℝ) :=
        congrArg Nat.cast hdouble.symm
      push_cast at hcast; exact hcast
    rw [hUk_card]; linarith
  have hterm : ∀ A ∈ Uk,
      d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * ((deg A : ℝ) - d) ≤
        ((deg A * (deg A - 1) * (deg A - 2) : ℕ) : ℝ) :=
    fun A _ => cubic_tangent_le_nat d hd (deg A)
  have hsum_le := Finset.sum_le_sum hterm
  have hsum_lhs :
      (∑ A ∈ Uk, (d * (d - 1) * (d - 2) + (3 * d ^ 2 - 6 * d + 2) * ((deg A : ℝ) - d))) =
        (Uk.card : ℝ) * (d * (d - 1) * (d - 2)) +
          (3 * d ^ 2 - 6 * d + 2) * ((∑ A ∈ Uk, (deg A : ℝ)) - d * (Uk.card : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hextra : 0 ≤ (3 * d ^ 2 - 6 * d + 2) * ((∑ A ∈ Uk, (deg A : ℝ)) - d * (Uk.card : ℝ)) :=
    mul_nonneg (by nlinarith) (by linarith)
  have hcore : (n.choose (r - 1) : ℝ) * (d * (d - 1) * (d - 2)) ≤
      ∑ A ∈ Uk, ((deg A * (deg A - 1) * (deg A - 2) : ℕ) : ℝ) := by
    rw [← hUk_card]; linarith
  have hmul_fact := mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg (r - 1).factorial)
  dsimp only [Uk, deg] at hmul_fact
  linarith

/-! ### Part 4: Graph (r = 2) 3-path bound -/

private lemma card_filter_add_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_filter]; intro _ _ hp hnp; exact hnp hp
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private def gAdj {n : ℕ} (host : Finset (Finset (Fin n))) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ({u, v} : Finset (Fin n)) ∈ host)

private def gDeg {n : ℕ} (host : Finset (Finset (Fin n))) (u : Fin n) : ℕ :=
  (gAdj host u).card

private def gCommon {n : ℕ} (host : Finset (Finset (Fin n))) (u v : Fin n) : ℕ :=
  (gAdj host u ∩ gAdj host v).card

private def gDirEdges {n : ℕ} (host : Finset (Finset (Fin n))) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n => ({p.1, p.2} : Finset (Fin n)) ∈ host)

private lemma gNoLoop {n : ℕ} {host : Finset (Finset (Fin n))} (hhost : IsUniform 2 host) (v : Fin n) :
    ({v, v} : Finset (Fin n)) ∉ host := by
  intro h
  have hc := hhost {v, v} h
  rw [Finset.pair_eq_singleton, Finset.card_singleton] at hc
  omega

private lemma gDirEdges_card {n : ℕ} (host : Finset (Finset (Fin n))) (hhost : IsUniform 2 host) :
    (gDirEdges host).card = 2 * host.card := by
  classical
  let proj : Fin n × Fin n → Finset (Fin n) := fun p => {p.1, p.2}
  have hmaps : ∀ p ∈ gDirEdges host, proj p ∈ host := fun p hp => (Finset.mem_filter.mp hp).2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ e ∈ host, ((gDirEdges host).filter (fun p => proj p = e)).card = 2 := by
    intro e he
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (hhost e he)
    have hset : (gDirEdges host).filter (fun p => proj p = ({u, v} : Finset (Fin n))) =
        {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [gDirEdges, Finset.mem_filter, Finset.mem_univ, true_and, proj,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hab⟩
        have ha : a ∈ ({u, v} : Finset (Fin n)) := hab ▸ Finset.mem_insert_self a {b}
        have hb : b ∈ ({u, v} : Finset (Fin n)) := hab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exfalso
          have := congrArg Finset.card hab
          rw [Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair huv] at this; omega
        · left; exact ⟨rfl, Finset.mem_singleton.mp hb'⟩
        · right; exact ⟨Finset.mem_singleton.mp ha', rfl⟩
        · exfalso
          have := congrArg Finset.card hab
          rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb',
            Finset.pair_eq_singleton, Finset.card_singleton, Finset.card_pair huv] at this; omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨he, rfl⟩
        · exact ⟨by simpa [Finset.pair_comm] using he, Finset.pair_comm _ _⟩
    rw [hset, Finset.card_pair (by intro h; exact huv (congrArg Prod.fst h))]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma gSum_inv_deg_fst {n : ℕ} (host : Finset (Finset (Fin n)))
    (hpos : ∀ v : Fin n, 0 < gDeg host v) :
    (∑ p ∈ gDirEdges host, (1 / (gDeg host p.1 : ℝ))) = (n : ℝ) := by
  classical
  have hfib : (∑ p ∈ gDirEdges host, (1 / (gDeg host p.1 : ℝ))) =
      ∑ v ∈ (Finset.univ : Finset (Fin n)),
        ∑ p ∈ (gDirEdges host).filter (fun p => p.1 = v), (1 / (gDeg host p.1 : ℝ)) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hfib]
  have hterm : ∀ v : Fin n,
      (∑ p ∈ (gDirEdges host).filter (fun p => p.1 = v), (1 / (gDeg host p.1 : ℝ))) = 1 := by
    intro v
    have hcongr : ∀ p ∈ (gDirEdges host).filter (fun p => p.1 = v),
        (1 / (gDeg host p.1 : ℝ)) = 1 / (gDeg host v : ℝ) := by
      intro p hp; rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((gDirEdges host).filter (fun p => p.1 = v)).card = gDeg host v := by
      unfold gDeg gAdj gDirEdges
      refine Finset.card_bij' (fun p _ => p.2) (fun w _ => (v, w)) ?_ ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨hmem, rfl⟩; exact hmem
      · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact ⟨hw, trivial⟩
      · rintro ⟨a, b⟩ hp; simp only [Finset.mem_filter] at hp; exact Prod.ext hp.2.symm rfl
      · intro _ _; rfl
    rw [hcard]
    have hv_pos : (0 : ℝ) < (gDeg host v : ℝ) := by exact_mod_cast hpos v
    field_simp [hv_pos.ne']
  rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma gSum_inv_deg_snd {n : ℕ} (host : Finset (Finset (Fin n)))
    (hpos : ∀ v : Fin n, 0 < gDeg host v) :
    (∑ p ∈ gDirEdges host, (1 / (gDeg host p.2 : ℝ))) = (n : ℝ) := by
  have heq : (∑ p ∈ gDirEdges host, (1 / (gDeg host p.2 : ℝ))) =
      ∑ p ∈ gDirEdges host, (1 / (gDeg host p.1 : ℝ)) := by
    refine Finset.sum_bij' (fun p _ => (p.2, p.1)) (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [gDirEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [Finset.pair_comm] using hp
    · intro p hp; simp only [gDirEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simpa [Finset.pair_comm] using hp
    · rintro ⟨a, b⟩ _; rfl
    · rintro ⟨a, b⟩ _; rfl
    · intro _ _; rfl
  rw [heq, gSum_inv_deg_fst host hpos]

private lemma harmonic_sq_le_mul {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (1 / ((1 / (x + 1) + 1 / (y + 1)) / 2) - 1) ^ 2 ≤ x * y := by
  have hx1 : (0 : ℝ) < x + 1 := by linarith
  have hy1 : (0 : ℝ) < y + 1 := by linarith
  have hxy2 : (0 : ℝ) < x + y + 2 := by linarith
  have hdiff : x * y - (1 / ((1 / (x + 1) + 1 / (y + 1)) / 2) - 1) ^ 2 =
      (x - y) ^ 2 * (x * y - 1) / (x + y + 2) ^ 2 := by
    field_simp [hx1.ne', hy1.ne', hxy2.ne']; ring
  have hxy_ge1 : (1 : ℝ) ≤ x * y := by nlinarith
  have hnonneg : (0 : ℝ) ≤ (x - y) ^ 2 * (x * y - 1) / (x + y + 2) ^ 2 :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (sq_nonneg _)
  linarith

private lemma phi_tangent_le {w w0 : ℝ} (hw : 0 < w) (hw0 : 0 < w0) (hw0_le : w0 ≤ 1) :
    (1 / w0 - 1) ^ 2 + (2 * (w0 - 1) / w0 ^ 3) * (w - w0) ≤ (1 / w - 1) ^ 2 := by
  have hdiff : (1 / w - 1) ^ 2 -
      ((1 / w0 - 1) ^ 2 + (2 * (w0 - 1) / w0 ^ 3) * (w - w0)) =
      (w - w0) ^ 2 * (2 * w * (1 - w0) + w0) / (w ^ 2 * w0 ^ 3) := by
    field_simp [hw.ne', hw0.ne']; ring
  have hnum : (0 : ℝ) ≤ (w - w0) ^ 2 * (2 * w * (1 - w0) + w0) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  have hden : (0 : ℝ) < w ^ 2 * w0 ^ 3 := by positivity
  have hnonneg : 0 ≤ (w - w0) ^ 2 * (2 * w * (1 - w0) + w0) / (w ^ 2 * w0 ^ 3) :=
    div_nonneg hnum hden.le
  linarith

private lemma labelledCopies_path4_add_common {n : ℕ}
    (host : Finset (Finset (Fin n))) (hhost : IsUniform 2 host)
    (path4 : Finset (Finset (Fin 4)))
    (hpath4 : path4 = {{0, 1}, {1, 2}, {2, 3}}) :
    labelledCopies (r := 2) (t := 3) path4 host + ∑ p ∈ gDirEdges host, gCommon host p.1 p.2 =
      ∑ p ∈ gDirEdges host, (gDeg host p.1 - 1) * (gDeg host p.2 - 1) := by
  classical
  let Valid := Σ p : gDirEdges host,
    {q : Fin n × Fin n // q.1 ∈ (gAdj host p.1.1).erase p.1.2 ∧
      q.2 ∈ (gAdj host p.1.2).erase p.1.1 ∧ q.1 ≠ q.2}
  have hequiv : {f : Fin 4 ↪ Fin n // ∀ e ∈ path4, e.map f ∈ host} ≃ Valid :=
    { toFun := fun fp =>
        let f := fp.1
        let hf := fp.2
        let e01 : ({f 1, f 2} : Finset (Fin n)) ∈ host := by
          have h := hf {1, 2} (by rw [hpath4]; simp)
          simpa [Finset.map_insert, Finset.map_singleton] using h
        let e0 : ({f 1, f 0} : Finset (Fin n)) ∈ host := by
          have h := hf {0, 1} (by rw [hpath4]; simp)
          simpa [Finset.map_insert, Finset.map_singleton, Finset.pair_comm] using h
        let e23 : ({f 2, f 3} : Finset (Fin n)) ∈ host := by
          have h := hf {2, 3} (by rw [hpath4]; simp)
          simpa [Finset.map_insert, Finset.map_singleton] using h
        ⟨⟨(f 1, f 2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, e01⟩⟩,
         ⟨(f 0, f 3),
          Finset.mem_erase.mpr ⟨fun h => by have := f.injective h; omega,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, e0⟩⟩,
          Finset.mem_erase.mpr ⟨fun h => by have := f.injective h; omega,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, e23⟩⟩,
          fun h => by have := f.injective h; omega⟩⟩
      invFun := fun x =>
        let b := x.1.1.1
        let c := x.1.1.2
        let hbc := x.1.2
        let a := x.2.1.1
        let d := x.2.1.2
        let ha := x.2.2.1
        let hd := x.2.2.2.1
        let had := x.2.2.2.2
        have hbc' := (Finset.mem_filter.mp hbc).2
        have hne_bc : b ≠ c := fun h => gNoLoop hhost b (by simpa [b, c, h] using hbc')
        have ha_ne_c : a ≠ c := (Finset.mem_erase.mp ha).1
        have ha_mem : a ∈ gAdj host b := (Finset.mem_erase.mp ha).2
        have ha_ne_b : a ≠ b := fun h => gNoLoop hhost b (h ▸ (Finset.mem_filter.mp ha_mem).2)
        have hd_ne_b : d ≠ b := (Finset.mem_erase.mp hd).1
        have hd_mem : d ∈ gAdj host c := (Finset.mem_erase.mp hd).2
        have hd_ne_c : d ≠ c := fun h => gNoLoop hhost c (h ▸ (Finset.mem_filter.mp hd_mem).2)
        let fn : Fin 4 → Fin n := ![a, b, c, d]
        have hinj : Function.Injective fn := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp [fn] at hij ⊢ <;>
            first | rfl | exact absurd hij had | exact absurd hij.symm had |
              exact absurd hij ha_ne_b | exact absurd hij.symm ha_ne_b |
              exact absurd hij ha_ne_c | exact absurd hij.symm ha_ne_c |
              exact absurd hij hne_bc | exact absurd hij.symm hne_bc |
              exact absurd hij hd_ne_b | exact absurd hij.symm hd_ne_b |
              exact absurd hij hd_ne_c | exact absurd hij.symm hd_ne_c
        ⟨⟨fn, hinj⟩, fun e he => by
          rw [hpath4] at he
          rcases Finset.mem_insert.mp he with rfl | he1
          · simpa [Finset.map_insert, Finset.map_singleton, fn, Finset.pair_comm] using
              (Finset.mem_filter.mp ha_mem).2
          · rcases Finset.mem_insert.mp he1 with rfl | he2
            · simpa [Finset.map_insert, Finset.map_singleton, fn] using hbc'
            · rw [Finset.mem_singleton.mp he2]
              simpa [Finset.map_insert, Finset.map_singleton, fn] using
                (Finset.mem_filter.mp hd_mem).2⟩
      left_inv := fun ⟨f, _⟩ => by
        apply Subtype.ext; apply Function.Embedding.ext; intro i
        fin_cases i <;> rfl
      right_inv := fun ⟨⟨⟨b, c⟩, _⟩, ⟨⟨a, d⟩, _⟩⟩ => by
        dsimp
        refine Sigma.ext (Subtype.ext (Prod.ext rfl rfl)) ?_
        exact (Subtype.heq_iff_coe_eq (fun _ => Iff.rfl)).mpr (Prod.ext rfl rfl) }
  have hlc : labelledCopies (r := 2) (t := 3) path4 host =
      ∑ p ∈ gDirEdges host,
        (((gAdj host p.1).erase p.2 ×ˢ (gAdj host p.2).erase p.1).filter
          (fun q : Fin n × Fin n => q.1 ≠ q.2)).card := by
    unfold labelledCopies
    rw [Nat.card_eq_fintype_card, Fintype.card_congr hequiv, Fintype.card_sigma,
      Finset.sum_coe_sort (gDirEdges host) (fun p => Fintype.card
        {q : Fin n × Fin n // q.1 ∈ (gAdj host p.1).erase p.2 ∧
          q.2 ∈ (gAdj host p.2).erase p.1 ∧ q.1 ≠ q.2})]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.card_subtype]
    congr 1; ext ⟨x, y⟩; simp [Finset.mem_product, and_assoc]
  rw [hlc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_e : ({p.1, p.2} : Finset (Fin n)) ∈ host := (Finset.mem_filter.mp hp).2
  have hp2_in : p.2 ∈ gAdj host p.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_e⟩
  have hp1_in : p.1 ∈ gAdj host p.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Finset.pair_comm] using hp_e⟩
  let S1 := (gAdj host p.1).erase p.2
  let S2 := (gAdj host p.2).erase p.1
  have hpart := card_filter_add_not (s := S1 ×ˢ S2) (p := fun q : Fin n × Fin n => q.1 ≠ q.2)
  have hdiag : ((S1 ×ˢ S2).filter (fun q : Fin n × Fin n => ¬ q.1 ≠ q.2)).card =
      gCommon host p.1 p.2 := by
    unfold gCommon
    refine Finset.card_bij' (fun q _ => q.1) (fun w _ => (w, w)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, not_not] at hq
      rcases hq with ⟨⟨hx, hy⟩, rfl⟩
      exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx, Finset.mem_of_mem_erase hy⟩
    · intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
      have hw_ne2 : w ≠ p.2 := fun h => gNoLoop hhost p.2 (h ▸ (Finset.mem_filter.mp hw2).2)
      have hw_ne1 : w ≠ p.1 := fun h => gNoLoop hhost p.1 (h ▸ (Finset.mem_filter.mp hw1).2)
      simp only [Finset.mem_filter, Finset.mem_product, not_not]
      exact ⟨⟨Finset.mem_erase.mpr ⟨hw_ne2, hw1⟩, Finset.mem_erase.mpr ⟨hw_ne1, hw2⟩⟩, trivial⟩
    · rintro ⟨x, y⟩ hq; simp only [Finset.mem_filter, not_not] at hq; ext <;> simp [hq.2]
    · intro _ _; rfl
  rw [hdiag, Finset.card_product] at hpart
  have hS1 : S1.card = gDeg host p.1 - 1 := Finset.card_erase_of_mem hp2_in
  have hS2 : S2.card = gDeg host p.2 - 1 := Finset.card_erase_of_mem hp1_in
  rw [hS1, hS2] at hpart
  exact hpart

private lemma min_deg2_path4_bound {n : ℕ} (hn : 2 ≤ n)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform 2 host)
    (hcard : n < host.card) (hdeg2 : ∀ v : Fin n, 2 ≤ gDeg host v)
    (path4 : Finset (Finset (Fin 4))) (hpath4 : path4 = {{0, 1}, {1, 2}, {2, 3}}) :
    let dbar : ℝ := 2 * (host.card : ℝ) / (n : ℝ)
    (n : ℝ) * dbar * (dbar - 1) * (dbar - 2) ≤ (labelledCopies (r := 2) (t := 3) path4 host : ℝ) := by
  intro dbar
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hM_nat : (gDirEdges host).card = 2 * host.card := gDirEdges_card host hhost
  let M : ℝ := ((gDirEdges host).card : ℝ)
  have hM_eq : M = 2 * (host.card : ℝ) := by dsimp only [M]; exact_mod_cast hM_nat
  have hM_gt : 2 * (n : ℝ) < M := by
    rw [hM_eq]
    have : (n : ℝ) < (host.card : ℝ) := by exact_mod_cast hcard
    linarith
  have hM_pos : (0 : ℝ) < M := by linarith
  have hdbar_eq : dbar = M / (n : ℝ) := by dsimp only [dbar]; rw [hM_eq]
  have hdbar_gt2 : (2 : ℝ) < dbar := by rw [hdbar_eq, lt_div_iff₀ hn_pos]; linarith
  have hnat := labelledCopies_path4_add_common host hhost path4 hpath4
  let A : ℝ := ∑ p ∈ gDirEdges host, ((gDeg host p.1 : ℝ) - 1) * ((gDeg host p.2 : ℝ) - 1)
  let C : ℝ := ∑ p ∈ gDirEdges host, (gCommon host p.1 p.2 : ℝ)
  have hAC_eq : (labelledCopies (r := 2) (t := 3) path4 host : ℝ) + C = A := by
    have hcast : ((labelledCopies (r := 2) (t := 3) path4 host + ∑ p ∈ gDirEdges host, gCommon host p.1 p.2 : ℕ) : ℝ) =
        ((∑ p ∈ gDirEdges host, (gDeg host p.1 - 1) * (gDeg host p.2 - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum] at hcast
    have hA_eq : (∑ p ∈ gDirEdges host, (((gDeg host p.1 - 1) * (gDeg host p.2 - 1) : ℕ) : ℝ)) = A := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : 1 ≤ gDeg host p.1 := by have := hdeg2 p.1; omega
      have h2 : 1 ≤ gDeg host p.2 := by have := hdeg2 p.2; omega
      rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
    rw [hA_eq] at hcast; exact hcast
  let w : Fin n × Fin n → ℝ := fun p => (1 / (gDeg host p.1 : ℝ) + 1 / (gDeg host p.2 : ℝ)) / 2
  let w0 : ℝ := (n : ℝ) / M
  have hw0_pos : 0 < w0 := div_pos hn_pos hM_pos
  have hw0_le1 : w0 ≤ 1 := by dsimp only [w0]; rw [div_le_one hM_pos]; linarith
  have hsum_w : (∑ p ∈ gDirEdges host, w p) = (n : ℝ) := by
    have h1 := gSum_inv_deg_fst host (fun v => by have := hdeg2 v; omega)
    have h2 := gSum_inv_deg_snd host (fun v => by have := hdeg2 v; omega)
    have hadd : (∑ p ∈ gDirEdges host, (1 / (gDeg host p.1 : ℝ) + 1 / (gDeg host p.2 : ℝ))) =
        2 * (n : ℝ) := by rw [Finset.sum_add_distrib, h1, h2]; ring
    have hdiv : (∑ p ∈ gDirEdges host, w p) =
        (∑ p ∈ gDirEdges host, (1 / (gDeg host p.1 : ℝ) + 1 / (gDeg host p.2 : ℝ))) / 2 := by
      simp only [w, Finset.sum_div]
    rw [hdiv, hadd]; ring
  have hsum_w_sub : (∑ p ∈ gDirEdges host, (w p - w0)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_w, Finset.sum_const, nsmul_eq_mul]
    change (n : ℝ) - M * ((n : ℝ) / M) = 0
    field_simp [hM_pos.ne']; ring
  have hA_ge : M * (dbar - 1) ^ 2 ≤ A := by
    have hsum_le :
        (∑ p ∈ gDirEdges host, ((1 / w0 - 1) ^ 2 + (2 * (w0 - 1) / w0 ^ 3) * (w p - w0))) ≤ A := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hd1 : (2 : ℝ) ≤ (gDeg host p.1 : ℝ) := by exact_mod_cast hdeg2 p.1
      have hd2 : (2 : ℝ) ≤ (gDeg host p.2 : ℝ) := by exact_mod_cast hdeg2 p.2
      have hwp_pos : 0 < w p := by
        dsimp only [w]
        have : (0 : ℝ) < (gDeg host p.1 : ℝ) := by linarith
        have : (0 : ℝ) < (gDeg host p.2 : ℝ) := by linarith
        positivity
      have hstep1 := phi_tangent_le hwp_pos hw0_pos hw0_le1
      have hstep2 : (1 / w p - 1) ^ 2 ≤ ((gDeg host p.1 : ℝ) - 1) * ((gDeg host p.2 : ℝ) - 1) := by
        have hw_rw : w p = (1 / (((gDeg host p.1 : ℝ) - 1) + 1) +
            1 / (((gDeg host p.2 : ℝ) - 1) + 1)) / 2 := by dsimp only [w]; ring_nf
        rw [hw_rw]; exact harmonic_sq_le_mul (by linarith) (by linarith)
      exact le_trans hstep1 hstep2
    have hlhs_eval :
        (∑ p ∈ gDirEdges host, ((1 / w0 - 1) ^ 2 + (2 * (w0 - 1) / w0 ^ 3) * (w p - w0))) =
          M * (dbar - 1) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
        hsum_w_sub, mul_zero, add_zero]
      have hinv : 1 / w0 = dbar := by dsimp only [w0]; rw [hdbar_eq, one_div_div]
      rw [hinv]
    linarith
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun p _ => Nat.cast_nonneg _
  have hC_sq : C ^ 2 ≤ M * A := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := gDirEdges host)
      (f := fun p => (gCommon host p.1 p.2 : ℝ))
    have hsum_sq : (∑ p ∈ gDirEdges host, (gCommon host p.1 p.2 : ℝ) ^ 2) ≤ A := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_e : ({p.1, p.2} : Finset (Fin n)) ∈ host := (Finset.mem_filter.mp hp).2
      have hp2_in : p.2 ∈ gAdj host p.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_e⟩
      have hp1_in : p.1 ∈ gAdj host p.2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Finset.pair_comm] using hp_e⟩
      have hc_le1 : gCommon host p.1 p.2 ≤ gDeg host p.1 - 1 := by
        have hsub : gAdj host p.1 ∩ gAdj host p.2 ⊆ (gAdj host p.1).erase p.2 := by
          intro w hw; rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          refine Finset.mem_erase.mpr ⟨fun h => gNoLoop hhost p.2 (h ▸ (Finset.mem_filter.mp hw2).2), hw1⟩
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hp2_in)
      have hc_le2 : gCommon host p.1 p.2 ≤ gDeg host p.2 - 1 := by
        have hsub : gAdj host p.1 ∩ gAdj host p.2 ⊆ (gAdj host p.2).erase p.1 := by
          intro w hw; rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
          refine Finset.mem_erase.mpr ⟨fun h => gNoLoop hhost p.1 (h ▸ (Finset.mem_filter.mp hw1).2), hw2⟩
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hp1_in)
      have h1 : 1 ≤ gDeg host p.1 := by have := hdeg2 p.1; omega
      have h2 : 1 ≤ gDeg host p.2 := by have := hdeg2 p.2; omega
      have hc1_r : (gCommon host p.1 p.2 : ℝ) ≤ (gDeg host p.1 : ℝ) - 1 := by
        have : (gCommon host p.1 p.2 : ℝ) ≤ ((gDeg host p.1 - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le1
        rwa [Nat.cast_sub h1, Nat.cast_one] at this
      have hc2_r : (gCommon host p.1 p.2 : ℝ) ≤ (gDeg host p.2 : ℝ) - 1 := by
        have : (gCommon host p.1 p.2 : ℝ) ≤ ((gDeg host p.2 - 1 : ℕ) : ℝ) := by exact_mod_cast hc_le2
        rwa [Nat.cast_sub h2, Nat.cast_one] at this
      have hc0 : (0 : ℝ) ≤ (gCommon host p.1 p.2 : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact le_trans hcs (mul_le_mul_of_nonneg_left hsum_sq hM_pos.le)
  let s : ℝ := Real.sqrt (A / M)
  have hA_nonneg : 0 ≤ A := by
    have : 0 ≤ M * (dbar - 1) ^ 2 := by positivity
    linarith
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = A / M := Real.sq_sqrt (div_nonneg hA_nonneg hM_pos.le)
  have hA_eq_s : A = M * s ^ 2 := by rw [hs_sq]; field_simp [hM_pos.ne']
  have hs_ge : dbar - 1 ≤ s := by
    have hsq : (dbar - 1) ^ 2 ≤ s ^ 2 := by rw [hs_sq, le_div_iff₀ hM_pos]; linarith
    nlinarith
  have hC_le : C ≤ M * s := by
    have hsq : C ^ 2 ≤ (M * s) ^ 2 := by
      calc C ^ 2 ≤ M * A := hC_sq
        _ = M * (M * s ^ 2) := by rw [hA_eq_s]
        _ = (M * s) ^ 2 := by ring
    have hMs_nonneg : 0 ≤ M * s := mul_nonneg hM_pos.le hs_nonneg
    nlinarith
  have hpoly : (dbar - 1) * (dbar - 2) ≤ s ^ 2 - s := by
    have : (s ^ 2 - s) - (dbar - 1) * (dbar - 2) = (s - (dbar - 1)) * (s + dbar - 2) := by ring
    nlinarith
  have htarget_M : M * (dbar - 1) * (dbar - 2) ≤ A - C := by
    calc M * (dbar - 1) * (dbar - 2)
        = M * ((dbar - 1) * (dbar - 2)) := by ring
      _ ≤ M * (s ^ 2 - s) := mul_le_mul_of_nonneg_left hpoly hM_pos.le
      _ = M * s ^ 2 - M * s := by ring
      _ ≤ A - C := by linarith
  have hnd : (n : ℝ) * dbar = M := by rw [hdbar_eq]; field_simp [hn_pos.ne']
  rw [hnd]; linarith

private lemma uniform2_card_le_one_of_n2 (host : Finset (Finset (Fin 2)))
    (hhost : IsUniform 2 host) : host.card ≤ 1 := by
  have hsub : host ⊆ {Finset.univ} := fun e he =>
    Finset.mem_singleton.mpr (Finset.eq_univ_of_card e (by simpa using hhost e he))
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma path4_graph_bound (path4 : Finset (Finset (Fin 4)))
    (hpath4 : path4 = {{0, 1}, {1, 2}, {2, 3}}) :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (host : Finset (Finset (Fin n))), IsUniform 2 host → n < host.card →
      let dbar : ℝ := 2 * (host.card : ℝ) / (n : ℝ)
      (n : ℝ) * dbar * (dbar - 1) * (dbar - 2) ≤ (labelledCopies (r := 2) (t := 3) path4 host : ℝ) := by
  classical
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm1 host hhost hcard
    by_cases hdeg2 : ∀ v : Fin (m + 1), 2 ≤ gDeg host v
    · exact min_deg2_path4_bound hm1 host hhost hcard hdeg2 path4 hpath4
    · push Not at hdeg2
      obtain ⟨v, hv_lt⟩ := hdeg2
      have hm_ge2 : 2 ≤ m := by
        by_contra hlt
        have hm_eq1 : m = 1 := by omega
        subst hm_eq1
        have := uniform2_card_le_one_of_n2 host hhost
        omega
      let emb : Fin m ↪ Fin (m + 1) := v.succAboveEmb
      let host' : Finset (Finset (Fin m)) := Finset.univ.filter (fun e => e.map emb ∈ host)
      have hhost' : IsUniform 2 host' := fun e he => by
        have hm := hhost (e.map emb) (Finset.mem_filter.mp he).2
        rwa [Finset.card_map] at hm
      have hcard_split : host'.card + gDeg host v = host.card := by
        have hpart := card_filter_add_not (s := host) (p := fun e : Finset (Fin (m + 1)) => v ∉ e)
        have hno_v : (host.filter (fun e => v ∉ e)).card = host'.card := by
          refine Finset.card_bij'
            (fun e _ => e.preimage emb (emb.injective.injOn))
            (fun e _ => e.map emb) ?_ ?_ ?_ ?_
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨he_host, hv_not⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hmp : (e.preimage emb (emb.injective.injOn)).map emb = e := by
              ext x; simp only [Finset.mem_map, Finset.mem_preimage]
              constructor
              · rintro ⟨y, hy, rfl⟩; exact hy
              · intro hx
                obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (show x ≠ v from fun h => hv_not (by rw [← h]; exact hx))
                exact ⟨y, by rwa [show emb y = x from hy], hy⟩
            rwa [hmp]
          · intro e he
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).2, ?_⟩
            simp only [Finset.mem_map, not_exists, not_and]
            intro y _ hy; exact Fin.succAbove_ne v y hy
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨_, hv_not⟩
            ext x; simp only [Finset.mem_map, Finset.mem_preimage]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hx
              obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (show x ≠ v from fun h => hv_not (by rw [← h]; exact hx))
              exact ⟨y, by rwa [show emb y = x from hy], hy⟩
          · intro e _; ext y; simp
        have hwith_v : (host.filter (fun e => ¬ v ∉ e)).card = gDeg host v := by
          unfold gDeg gAdj
          refine Finset.card_bij'
            (fun e _ => if h : (e.erase v).Nonempty then h.choose else v)
            (fun w _ => ({v, w} : Finset (Fin (m + 1)))) ?_ ?_ ?_ ?_
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨he_host, hvn⟩
            have hv_in : v ∈ e := not_not.mp hvn
            have hne : (e.erase v).Nonempty := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem hv_in, hhost e he_host]; omega)
            rw [dif_pos hne]
            have hw_in : hne.choose ∈ e.erase v := hne.choose_spec
            have he_eq : ({v, hne.choose} : Finset (Fin (m + 1))) = e := by
              have h1 : (e.erase v).card = 1 := by
                rw [Finset.card_erase_of_mem hv_in, hhost e he_host]
              obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
              have hch : hne.choose = w := Finset.mem_singleton.mp (hw_eq ▸ hw_in)
              rw [hch, ← Finset.insert_erase hv_in, hw_eq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_eq.symm ▸ he_host⟩
          · intro w hw
            have hw_mem := (Finset.mem_filter.mp hw).2
            exact Finset.mem_filter.mpr ⟨hw_mem, not_not.mpr (Finset.mem_insert_self v {w})⟩
          · intro e he
            rcases Finset.mem_filter.mp he with ⟨he_host, hvn⟩
            have hv_in : v ∈ e := not_not.mp hvn
            have hne : (e.erase v).Nonempty := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem hv_in, hhost e he_host]; omega)
            rw [dif_pos hne]
            have h1 : (e.erase v).card = 1 := by
              rw [Finset.card_erase_of_mem hv_in, hhost e he_host]
            obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp h1
            have hch : hne.choose = w := Finset.mem_singleton.mp (hw_eq ▸ hne.choose_spec)
            rw [hch, ← Finset.insert_erase hv_in, hw_eq]
          · intro w hw
            have hw_mem := (Finset.mem_filter.mp hw).2
            have hw_ne : w ≠ v := fun h => gNoLoop hhost v (h ▸ hw_mem)
            have hne : (({v, w} : Finset (Fin (m + 1))).erase v).Nonempty :=
              ⟨w, Finset.mem_erase.mpr ⟨hw_ne, Finset.mem_insert_of_mem (Finset.mem_singleton_self w)⟩⟩
            rw [dif_pos hne]
            have hmem := hne.choose_spec
            rw [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with ⟨hne_v, h1 | h1⟩
            · exact absurd h1 hne_v
            · exact h1
        rw [hno_v, hwith_v] at hpart; exact hpart
      have hcard' : m < host'.card := by omega
      have hih := ih hm_ge2 host' hhost' hcard'
      dsimp only at hih
      have hcopies_le : labelledCopies (r := 2) (t := 3) path4 host' ≤ labelledCopies (r := 2) (t := 3) path4 host := by
        unfold labelledCopies
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        refine Fintype.card_le_of_injective
          (fun ⟨f, hf⟩ => ⟨f.trans emb, fun e he => by
            rw [← Finset.map_map]
            exact (Finset.mem_filter.mp (hf e he)).2⟩)
          (fun ⟨f1, _⟩ ⟨f2, _⟩ h => by
            apply Subtype.ext; apply Function.Embedding.ext; intro x
            exact emb.injective (congrArg (fun p : {f : Fin 4 ↪ Fin (m + 1) // _} => p.1 x) h))
      set nR : ℝ := (m : ℝ) + 1
      set mR : ℝ := (m : ℝ)
      set E : ℝ := (host.card : ℝ)
      set E' : ℝ := (host'.card : ℝ)
      set dbar : ℝ := 2 * E / nR
      set dbar' : ℝ := 2 * E' / mR
      have hnR_pos : 0 < nR := by positivity
      have hmR_pos : 0 < mR := by dsimp only [mR]; exact_mod_cast (show 0 < m by omega)
      have hE_split : E' + (gDeg host v : ℝ) = E := by dsimp only [E', E]; exact_mod_cast hcard_split
      have hv_le1 : (gDeg host v : ℝ) ≤ 1 := by exact_mod_cast (show gDeg host v ≤ 1 by omega)
      have hE_gt : nR < E := by dsimp only [nR, E]; exact_mod_cast hcard
      have hE'_gt : mR < E' := by dsimp only [mR, E']; exact_mod_cast hcard'
      have hdbar_gt2 : 2 < dbar := by dsimp only [dbar]; rw [lt_div_iff₀ hnR_pos]; linarith
      have hdbar'_gt2 : 2 < dbar' := by dsimp only [dbar']; rw [lt_div_iff₀ hmR_pos]; linarith
      have hdbar_le : dbar ≤ dbar' := by
        dsimp only [dbar, dbar']; rw [div_le_div_iff₀ hnR_pos hmR_pos]; nlinarith
      have hfac1 : 2 * E - 2 * nR ≤ 2 * E' - 2 * mR := by linarith
      have hfac1_pos : 0 < 2 * E - 2 * nR := by linarith
      have hrewrite1 : nR * dbar * (dbar - 1) * (dbar - 2) =
          (2 * E - 2 * nR) * dbar * (dbar - 1) := by
        dsimp only [dbar]; field_simp [hnR_pos.ne']
      have hrewrite2 : mR * dbar' * (dbar' - 1) * (dbar' - 2) =
          (2 * E' - 2 * mR) * dbar' * (dbar' - 1) := by
        dsimp only [dbar']; field_simp [hmR_pos.ne']
      have hmono : nR * dbar * (dbar - 1) * (dbar - 2) ≤
          mR * dbar' * (dbar' - 1) * (dbar' - 2) := by
        rw [hrewrite1, hrewrite2]
        have hprod1 : (2 * E - 2 * nR) * dbar ≤ (2 * E' - 2 * mR) * dbar' := by nlinarith
        have hprod1_nonneg : 0 ≤ (2 * E' - 2 * mR) * dbar' := by nlinarith
        exact mul_le_mul hprod1 (by linarith) (by linarith) hprod1_nonneg
      have hcopies_r : (labelledCopies (r := 2) (t := 3) path4 host' : ℝ) ≤ (labelledCopies (r := 2) (t := 3) path4 host : ℝ) := by
        exact_mod_cast hcopies_le
      have htarget := le_trans hmono (le_trans hih hcopies_r)
      dsimp only [nR, dbar, E] at htarget ⊢
      push_cast at htarget ⊢
      exact htarget

/-! ### Part 5: The 3-path case for r ≥ 3 -/

private lemma path_case (n r : ℕ) (hr : 3 ≤ r) (hrn : r + 2 ≤ n)
    (d : ℝ) (hd : 2 < d)
    (host : Finset (Finset (Fin n))) (hhost : IsUniform r host)
    (hcard : d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (host.card : ℝ))
    (tree : Finset (Finset (Fin (3 + r - 1))))
    (v₀ v₁ v₂ v₃ : Fin (3 + r - 1)) (C₀ : Finset (Fin (3 + r - 1)))
    (hv₀₁ : v₀ ≠ v₁) (hv₀₂ : v₀ ≠ v₂) (hv₀₃ : v₀ ≠ v₃)
    (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hv₀C : v₀ ∉ C₀) (hv₁C : v₁ ∉ C₀) (hv₂C : v₂ ∉ C₀) (hv₃C : v₃ ∉ C₀)
    (hC₀_card : C₀.card = r - 2)
    (htree_eq : tree = {insert v₀ (insert v₁ C₀), insert v₁ (insert v₂ C₀), insert v₂ (insert v₃ C₀)}) :
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d 3 ≤
      (labelledCopies tree host : ℝ) := by
  classical
  let k : ℕ := r - 2
  let N : ℕ := n - k
  have hN_ge4 : 4 ≤ N := by dsimp only [N, k]; omega
  have hlen : k + 4 = 3 + r - 1 := by dsimp only [k]; omega
  let Uk : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hUk_card : Uk.card = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let diffCard (C : Finset (Fin n)) (hC : C.card = k) :
      ((Finset.univ : Finset (Fin n)) \ C).card = N := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin, hC]
  let compEmb (C : Finset (Fin n)) (hC : C.card = k) : Fin N ↪ Fin n :=
    (((Finset.univ : Finset (Fin n)) \ C).orderEmbOfFin (diffCard C hC)).toEmbedding
  have hcompEmb_not : ∀ C (hC : C.card = k) (i : Fin N), compEmb C hC i ∉ C := by
    intro C hC i
    have hmem := Finset.orderEmbOfFin_mem ((Finset.univ : Finset (Fin n)) \ C) (diffCard C hC) i
    exact (Finset.mem_sdiff.mp hmem).2
  let linkHost (C : Finset (Fin n)) : Finset (Finset (Fin N)) :=
    if hC : C.card = k then
      ((Finset.univ : Finset (Fin N)).powersetCard 2).filter
        (fun e => C ∪ e.map (compEmb C hC) ∈ host)
    else ∅
  have hlink_unif : ∀ C : Finset (Fin n), IsUniform 2 (linkHost C) := by
    intro C e he
    by_cases hC : C.card = k
    · simp only [linkHost, dif_pos hC, Finset.mem_filter, Finset.mem_powersetCard] at he
      exact he.1.2
    · simp only [linkHost, dif_neg hC, Finset.notMem_empty] at he
  let path4 : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {2, 3}}
  -- Embed (Fin k ↪ Fin n) × (path4 copy in linkHost) into (tree copy in host)
  let eC₀ : Fin k ≃ C₀ :=
    ((Fintype.equivFin C₀).trans (finCongr (Fintype.card_coe C₀ |>.trans hC₀_card))).symm
  let vec4 : Fin 4 → Fin (3 + r - 1) := ![v₀, v₁, v₂, v₃]
  have hvec4_inj : Function.Injective vec4 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [vec4] at hij ⊢ <;>
      first | rfl | exact absurd hij hv₀₁ | exact absurd hij.symm hv₀₁ |
        exact absurd hij hv₀₂ | exact absurd hij.symm hv₀₂ |
        exact absurd hij hv₀₃ | exact absurd hij.symm hv₀₃ |
        exact absurd hij hv₁₂ | exact absurd hij.symm hv₁₂ |
        exact absurd hij hv₁₃ | exact absurd hij.symm hv₁₃ |
        exact absurd hij hv₂₃ | exact absurd hij.symm hv₂₃
  have hvec4_notC : ∀ q : Fin 4, vec4 q ∉ C₀ := by
    intro q; fin_cases q <;> simp [vec4, hv₀C, hv₁C, hv₂C, hv₃C]
  let φ : Fin (k + 4) → Fin (3 + r - 1) := fun i =>
    if hlt : i.val < 4 then vec4 ⟨i.val, hlt⟩ else (eC₀ ⟨i.val - 4, by omega⟩).1
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    dsimp only [φ] at hab
    by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4
    · rw [dif_pos ha, dif_pos hb] at hab
      have hq := congrArg Fin.val (hvec4_inj hab)
      exact Fin.ext (by simpa using hq)
    · rw [dif_pos ha, dif_neg hb] at hab
      exact absurd (hab ▸ (eC₀ ⟨b.val - 4, by omega⟩).2) (hvec4_notC ⟨a.val, ha⟩)
    · rw [dif_neg ha, dif_pos hb] at hab
      exact absurd (hab.symm ▸ (eC₀ ⟨a.val - 4, by omega⟩).2) (hvec4_notC ⟨b.val, hb⟩)
    · rw [dif_neg ha, dif_neg hb] at hab
      have hv := congrArg (Fin.val : Fin k → ℕ) (eC₀.injective (Subtype.ext hab))
      dsimp only at hv; exact Fin.ext (by omega)
  let eT : Fin (k + 4) ≃ Fin (3 + r - 1) :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hlen]⟩)
  let j₀ : Fin (k + 4) := ⟨0, by omega⟩
  let j₁ : Fin (k + 4) := ⟨1, by omega⟩
  let j₂ : Fin (k + 4) := ⟨2, by omega⟩
  let j₃ : Fin (k + 4) := ⟨3, by omega⟩
  let tailFn : Fin k → Fin (k + 4) := fun j => ⟨j.val + 4, by omega⟩
  have htail_inj : Function.Injective tailFn := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp only [tailFn] at this; omega)
  let tailEmb : Fin k ↪ Fin (k + 4) := ⟨tailFn, htail_inj⟩
  have heT_0 : eT j₀ = v₀ := rfl
  have heT_1 : eT j₁ = v₁ := rfl
  have heT_2 : eT j₂ = v₂ := rfl
  have heT_3 : eT j₃ = v₃ := rfl
  have heT_tail : ∀ j : Fin k, eT (tailEmb j) = (eC₀ j).1 := by
    intro j; change φ ⟨j.val + 4, _⟩ = (eC₀ j).1; dsimp only [φ]
    rw [dif_neg (by omega)]
    congr 2
  have hmap_C₀ : (Finset.univ : Finset (Fin k)).map (tailEmb.trans eT.toEmbedding) = C₀ := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, true_and]
    constructor
    · rintro ⟨j, rfl⟩; rw [heT_tail]; exact (eC₀ j).2
    · intro hx; refine ⟨eC₀.symm ⟨x, hx⟩, ?_⟩
      rw [heT_tail]; exact congrArg Subtype.val (eC₀.apply_symm_apply ⟨x, hx⟩)
  let SigmaPath : Finset (Σ _ : Fin k ↪ Fin n, Fin 4 ↪ Fin N) :=
    Finset.univ.sigma (fun g' => Finset.univ.filter
      (fun h : Fin 4 ↪ Fin N => ∀ e ∈ path4, e.map h ∈ linkHost (Finset.univ.map g')))
  let mkPathFn : (Fin k ↪ Fin n) → (Fin 4 ↪ Fin N) → Fin (k + 4) → Fin n :=
    fun g' h i =>
      let hg' : (Finset.univ.map g').card = k := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      let emb := compEmb (Finset.univ.map g') hg'
      if hlt : i.val < 4 then emb (h ⟨i.val, hlt⟩)
      else g' ⟨i.val - 4, by omega⟩
  have hmkPathFn_inj : ∀ (g' : Fin k ↪ Fin n) (h : Fin 4 ↪ Fin N),
      Function.Injective (mkPathFn g' h) := by
    intro g' h a b hab
    let hg' : (Finset.univ.map g').card = k := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    let emb := compEmb (Finset.univ.map g') hg'
    have hnot : ∀ q : Fin 4, emb (h q) ∉ Finset.univ.map g' := fun q => hcompEmb_not _ hg' (h q)
    dsimp only [mkPathFn] at hab
    by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4
    · rw [dif_pos ha, dif_pos hb] at hab
      have hq := congrArg Fin.val (h.injective (emb.injective hab))
      exact Fin.ext (by simpa using hq)
    · rw [dif_pos ha, dif_neg hb] at hab
      exact absurd (hab ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _)) (hnot ⟨a.val, ha⟩)
    · rw [dif_neg ha, dif_pos hb] at hab
      exact absurd (hab.symm ▸ Finset.mem_map_of_mem g' (Finset.mem_univ _)) (hnot ⟨b.val, hb⟩)
    · rw [dif_neg ha, dif_neg hb] at hab
      have hv := congrArg (Fin.val : Fin k → ℕ) (g'.injective hab)
      dsimp only at hv; exact Fin.ext (by omega)
  let toCopy : SigmaPath → {f : Fin (3 + r - 1) ↪ Fin n // ∀ e ∈ tree, e.map f ∈ host} :=
    fun ⟨⟨g', h⟩, hp⟩ => by
      have hh := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      let hg' : (Finset.univ.map g').card = k := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      let emb := compEmb (Finset.univ.map g') hg'
      let embG : Fin (k + 4) ↪ Fin n := ⟨mkPathFn g' h, hmkPathFn_inj g' h⟩
      refine ⟨eT.symm.toEmbedding.trans embG, ?_⟩
      have hmap_sub : ∀ f : Fin (3 + r - 1) ↪ Fin n,
          C₀.map f = (Finset.univ : Finset (Fin k)).map (tailEmb.trans (eT.toEmbedding.trans f)) := by
        intro f; rw [← hmap_C₀, Finset.map_map]; rfl
      have hcan : eT.toEmbedding.trans (eT.symm.toEmbedding.trans embG) = embG := by
        apply Function.Embedding.ext; intro i; simp
      have htail_embG : tailEmb.trans embG = g' := by
        apply Function.Embedding.ext; intro j
        change mkPathFn g' h ⟨j.val + 4, by omega⟩ = g' j
        dsimp only [mkPathFn]
        rw [dif_neg (by omega)]
        exact congrArg g' (Fin.ext (by dsimp only; omega))
      have hv0 : (eT.symm.toEmbedding.trans embG) v₀ = emb (h 0) := by
        simp [eT.symm_apply_eq.mpr heT_0.symm, embG, mkPathFn, j₀, emb]
      have hv1 : (eT.symm.toEmbedding.trans embG) v₁ = emb (h 1) := by
        simp [eT.symm_apply_eq.mpr heT_1.symm, embG, mkPathFn, j₁, emb]
      have hv2 : (eT.symm.toEmbedding.trans embG) v₂ = emb (h 2) := by
        simp [eT.symm_apply_eq.mpr heT_2.symm, embG, mkPathFn, j₂, emb]
      have hv3 : (eT.symm.toEmbedding.trans embG) v₃ = emb (h 3) := by
        simp [eT.symm_apply_eq.mpr heT_3.symm, embG, mkPathFn, j₃, emb]
      have hmem_link : ∀ a b : Fin 4, ({a, b} : Finset (Fin 4)) ∈ path4 →
          insert (emb (h a)) (insert (emb (h b)) (Finset.univ.map g')) ∈ host := by
        intro a b hab
        have h1 := hh {a, b} hab
        simp only [linkHost, dif_pos hg', Finset.mem_filter] at h1
        have h2 := h1.2
        have heq_set : Finset.univ.map g' ∪ (({a, b} : Finset (Fin 4)).map h).map emb =
            insert (emb (h a)) (insert (emb (h b)) (Finset.univ.map g')) := by
          rw [Finset.map_insert, Finset.map_singleton, Finset.map_insert, Finset.map_singleton,
            Finset.union_comm, Finset.insert_union, Finset.singleton_union]
        rwa [← heq_set]
      intro e he
      rw [htree_eq] at he
      rcases Finset.mem_insert.mp he with rfl | he'
      · rw [Finset.map_insert, Finset.map_insert, hmap_sub _, hcan, htail_embG, hv0, hv1]
        exact hmem_link 0 1 (by simp [path4])
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · rw [Finset.map_insert, Finset.map_insert, hmap_sub _, hcan, htail_embG, hv1, hv2]
          exact hmem_link 1 2 (by simp [path4])
        · rw [Finset.mem_singleton.mp he'', Finset.map_insert, Finset.map_insert,
            hmap_sub _, hcan, htail_embG, hv2, hv3]
          exact hmem_link 2 3 (by simp [path4])
  have htoCopy_inj : Function.Injective toCopy := by
    rintro ⟨⟨g₁, h₁⟩, hp₁⟩ ⟨⟨g₂, h₂⟩, hp₂⟩ heq
    have hf_eq := congrArg Subtype.val heq
    have hg : g₁ = g₂ := by
      apply Function.Embedding.ext; intro j
      have := congrArg (fun f : Fin (3 + r - 1) ↪ Fin n => f (eT (tailEmb j))) hf_eq
      dsimp only [toCopy] at this
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at this
      change mkPathFn g₁ h₁ ⟨j.val + 4, by omega⟩ = mkPathFn g₂ h₂ ⟨j.val + 4, by omega⟩ at this
      dsimp only [mkPathFn] at this
      rw [dif_neg (by omega)] at this
      simpa [Fin.ext_iff] using this
    subst hg
    have hh : h₁ = h₂ := by
      apply Function.Embedding.ext; intro q
      let hg₁ : (Finset.univ.map g₁).card = k := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      let emb := compEmb (Finset.univ.map g₁) hg₁
      fin_cases q
      · have := congrArg (fun f : Fin (3 + r - 1) ↪ Fin n => f v₀) hf_eq
        dsimp only [toCopy] at this
        rw [← heT_0] at this
        exact emb.injective (by simpa [j₀, mkPathFn] using this)
      · have := congrArg (fun f : Fin (3 + r - 1) ↪ Fin n => f v₁) hf_eq
        dsimp only [toCopy] at this
        rw [← heT_1] at this
        exact emb.injective (by simpa [j₁, mkPathFn] using this)
      · have := congrArg (fun f : Fin (3 + r - 1) ↪ Fin n => f v₂) hf_eq
        dsimp only [toCopy] at this
        rw [← heT_2] at this
        exact emb.injective (by simpa [j₂, mkPathFn] using this)
      · have := congrArg (fun f : Fin (3 + r - 1) ↪ Fin n => f v₃) hf_eq
        dsimp only [toCopy] at this
        rw [← heT_3] at this
        exact emb.injective (by simpa [j₃, mkPathFn] using this)
    subst hh; rfl
  have hle_copies : Fintype.card SigmaPath ≤ labelledCopies tree host := by
    unfold labelledCopies
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective toCopy htoCopy_inj
  have hsigma_card : Fintype.card SigmaPath =
      k.factorial * ∑ C ∈ Uk, labelledCopies (r := 2) (t := 3) path4 (linkHost C) := by
    rw [Fintype.card_coe]
    dsimp only [SigmaPath]
    rw [Finset.card_sigma]
    have hmaps : ∀ g' ∈ (Finset.univ : Finset (Fin k ↪ Fin n)), Finset.univ.map g' ∈ Uk := by
      intro g' _
      exact Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    have hC_card : C.card = k := (Finset.mem_powersetCard.mp hC).2
    have hcongr : ∀ g' ∈ Finset.univ.filter (fun g' : Fin k ↪ Fin n => Finset.univ.map g' = C),
        (Finset.univ.filter (fun h : Fin 4 ↪ Fin N =>
          ∀ e ∈ path4, e.map h ∈ linkHost (Finset.univ.map g'))).card =
        labelledCopies (r := 2) (t := 3) path4 (linkHost C) := by
      intro g' hg'
      rw [(Finset.mem_filter.mp hg').2]
      unfold labelledCopies
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      OMA.R_arxiv_2609_08012_R1_H2_R1.card_emb_image_eq_factorial n k C hC_card, smul_eq_mul]
  -- Double counting linkHost sizes
  have hlink_eq_deg : ∀ C ∈ Uk, (linkHost C).card = (host.filter (fun e => C ⊆ e)).card := by
    intro C hC
    have hC_card : C.card = k := (Finset.mem_powersetCard.mp hC).2
    let emb := compEmb C hC_card
    simp only [linkHost, dif_pos hC_card]
    refine Finset.card_bij'
      (fun e' _ => C ∪ e'.map emb)
      (fun e _ => (e \ C).preimage emb emb.injective.injOn) ?_ ?_ ?_ ?_
    · intro e' he'
      have he'_mem := Finset.mem_filter.mp he'
      exact Finset.mem_filter.mpr ⟨he'_mem.2, Finset.subset_union_left⟩
    · intro e he
      have he_mem := Finset.mem_filter.mp he
      have he_host := he_mem.1
      have hCe : C ⊆ e := he_mem.2
      have hrange : Set.range emb = (Finset.univ \ C : Finset (Fin n)) := by
        exact Finset.range_orderEmbOfFin ((Finset.univ : Finset (Fin n)) \ C) (diffCard C hC_card)
      have hsub_diff : (e \ C : Finset (Fin n)) ⊆ (Finset.univ \ C : Finset (Fin n)) :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ e) Finset.Subset.rfl
      have hmap_pre : ((e \ C).preimage emb emb.injective.injOn).map emb = e \ C := by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx
          have hx_range : x ∈ Set.range emb := by
            rw [hrange]; exact Finset.mem_coe.mpr (hsub_diff hx)
          obtain ⟨y, hy⟩ := hx_range
          exact ⟨y, hy ▸ hx, hy⟩
      have hcard_pre : ((e \ C).preimage emb emb.injective.injOn).card = 2 := by
        have h1 : ((e \ C).preimage emb emb.injective.injOn).card = (e \ C).card := by
          rw [← Finset.card_map emb, hmap_pre]
        rw [h1, Finset.card_sdiff_of_subset hCe, hhost e he_host, hC_card]
        dsimp only [k]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_pre⟩, ?_⟩
      rw [hmap_pre, Finset.union_sdiff_of_subset hCe]
      exact he_host
    · intro e' he'
      have hdisj : Disjoint C (e'.map emb) := by
        rw [Finset.disjoint_right]
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
        exact hcompEmb_not C hC_card y
      ext y
      simp only [Finset.mem_preimage, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, _⟩
        · exact absurd h1 (hcompEmb_not C hC_card y)
        · rcases Finset.mem_map.mp h2 with ⟨z, hz, hzy⟩
          rwa [← emb.injective hzy]
      · intro hy
        exact ⟨Or.inr (Finset.mem_map_of_mem emb hy), hcompEmb_not C hC_card y⟩
    · intro e he
      have hCe := (Finset.mem_filter.mp he).2
      have hrange : Set.range emb = (Finset.univ \ C : Finset (Fin n)) := by
        exact Finset.range_orderEmbOfFin ((Finset.univ : Finset (Fin n)) \ C) (diffCard C hC_card)
      have hsub_diff : (e \ C : Finset (Fin n)) ⊆ (Finset.univ \ C : Finset (Fin n)) :=
        Finset.sdiff_subset_sdiff (Finset.subset_univ e) Finset.Subset.rfl
      have hmap_pre : ((e \ C).preimage emb emb.injective.injOn).map emb = e \ C := by
        ext x; simp only [Finset.mem_map, Finset.mem_preimage]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hx
          obtain ⟨y, hy⟩ := (hrange ▸ Finset.mem_coe.mpr (hsub_diff hx) : x ∈ Set.range emb)
          exact ⟨y, hy ▸ hx, hy⟩
      rw [hmap_pre, Finset.union_sdiff_of_subset hCe]
  have hdouble : (∑ C ∈ Uk, (linkHost C).card) = r.choose k * host.card := by
    calc
      (∑ C ∈ Uk, (linkHost C).card)
          = ∑ C ∈ Uk, (host.filter (fun e => C ⊆ e)).card := Finset.sum_congr rfl hlink_eq_deg
      _ = ∑ e ∈ host, (Uk.filter (fun C => C ⊆ e)).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ _e ∈ host, r.choose k := by
            refine Finset.sum_congr rfl fun e he => ?_
            have he_eq : Uk.filter (fun C => C ⊆ e) = e.powersetCard k := by
              ext C; simp only [Uk, Finset.mem_filter, Finset.mem_powersetCard,
                Finset.subset_univ, true_and]
              exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
            rw [he_eq, Finset.card_powersetCard, hhost e he]
      _ = r.choose k * host.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hchoose_r2 : 2 * r.choose k = r * (r - 1) := by
    have hsymm : r.choose k = r.choose 2 := by
      have hk_le : k ≤ r := by dsimp only [k]; omega
      rw [← Nat.choose_symm hk_le]
      congr 1; dsimp only [k]; omega
    rw [hsymm, Nat.choose_two_right, mul_comm 2, Nat.div_mul_cancel]
    exact even_iff_two_dvd.mp (Nat.even_mul_pred_self r)
  have hdouble2 : (∑ C ∈ Uk, 2 * (linkHost C).card) = r * (r - 1) * host.card := by
    rw [← Finset.mul_sum, hdouble, ← mul_assoc, hchoose_r2]
  -- Apply graph bound per C
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hperC : ∀ C ∈ Uk,
      (N : ℝ) * (d * (d - 1) * (d - 2) +
        (3 * d ^ 2 - 6 * d + 2) * (2 * ((linkHost C).card : ℝ) / (N : ℝ) - d)) ≤
      (labelledCopies (r := 2) (t := 3) path4 (linkHost C) : ℝ) := by
    intro C hC
    let dC : ℝ := 2 * ((linkHost C).card : ℝ) / (N : ℝ)
    let val : ℝ := (labelledCopies (r := 2) (t := 3) path4 (linkHost C) : ℝ) / (N : ℝ)
    have hval_nn : 0 ≤ val := by positivity
    have hbranch := cubic_tangent_branch d dC val hd hval_nn (fun hdC => by
      have hlt_N : N < (linkHost C).card := by
        have h1 : 2 * (N : ℝ) < 2 * ((linkHost C).card : ℝ) := by
          dsimp only [dC] at hdC; rwa [lt_div_iff₀ hN_pos] at hdC
        exact_mod_cast (by linarith : (N : ℝ) < ((linkHost C).card : ℝ))
      have hgb := path4_graph_bound path4 rfl N (by omega) (linkHost C) (hlink_unif C) hlt_N
      dsimp only at hgb
      rw [le_div_iff₀ hN_pos]
      have hgb' : (N : ℝ) * (dC * (dC - 1) * (dC - 2)) ≤ (labelledCopies (r := 2) (t := 3) path4 (linkHost C) : ℝ) := by
        linarith
      linarith)
    have hmul := mul_le_mul_of_nonneg_left hbranch hN_pos.le
    have hval_eq : (N : ℝ) * val = (labelledCopies (r := 2) (t := 3) path4 (linkHost C) : ℝ) := by
      dsimp only [val]; field_simp [hN_pos.ne']
    linarith
  have hsum_perC := Finset.sum_le_sum hperC
  -- Evaluate LHS sum
  have hsum_lhs_eval :
      (∑ C ∈ Uk, (N : ℝ) * (d * (d - 1) * (d - 2) +
        (3 * d ^ 2 - 6 * d + 2) * (2 * ((linkHost C).card : ℝ) / (N : ℝ) - d))) =
      ((N : ℝ) * (Uk.card : ℝ)) * (d * (d - 1) * (d - 2)) +
        (3 * d ^ 2 - 6 * d + 2) *
          ((∑ C ∈ Uk, (2 * ((linkHost C).card : ℝ))) - d * ((N : ℝ) * (Uk.card : ℝ))) := by
    have hterm_rw : ∀ C ∈ Uk,
        (N : ℝ) * (d * (d - 1) * (d - 2) +
          (3 * d ^ 2 - 6 * d + 2) * (2 * ((linkHost C).card : ℝ) / (N : ℝ) - d)) =
        (N : ℝ) * (d * (d - 1) * (d - 2)) +
          (3 * d ^ 2 - 6 * d + 2) * (2 * ((linkHost C).card : ℝ) - d * (N : ℝ)) := by
      intro C _; field_simp [hN_pos.ne']
    rw [Finset.sum_congr rfl hterm_rw, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hN_Uk_eq : N * Uk.card = (r - 1) * n.choose (r - 1) := by
    rw [hUk_card]
    have hr1 : r - 1 = k + 1 := by dsimp only [k]; omega
    have hch := Nat.choose_succ_right_eq n k
    rw [← hr1] at hch
    have hN_eq : n - k = N := rfl
    rw [hN_eq] at hch
    linarith
  have hS_diff_nn : 0 ≤ (∑ C ∈ Uk, (2 * ((linkHost C).card : ℝ))) - d * ((N : ℝ) * (Uk.card : ℝ)) := by
    have hr_pos : (0 : ℝ) < r := by positivity
    have hmul_r := mul_le_mul_of_nonneg_left hcard hr_pos.le
    have hlhs_r : (r : ℝ) * (d / (r : ℝ) * (n.choose (r - 1) : ℝ)) = d * (n.choose (r - 1) : ℝ) := by
      field_simp [hr_pos.ne']
    have hr1_nn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul_r1 := mul_le_mul_of_nonneg_left (show d * (n.choose (r - 1) : ℝ) ≤ (r : ℝ) * (host.card : ℝ) by linarith) hr1_nn
    have hsum_cast : (∑ C ∈ Uk, (2 * ((linkHost C).card : ℝ))) =
        (r : ℝ) * ((r - 1 : ℕ) : ℝ) * (host.card : ℝ) := by
      have hc : ((∑ C ∈ Uk, 2 * (linkHost C).card : ℕ) : ℝ) = ((r * (r - 1) * host.card : ℕ) : ℝ) :=
        congrArg Nat.cast hdouble2
      push_cast at hc
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
    have hNU_cast : (N : ℝ) * (Uk.card : ℝ) = ((r - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) := by
      exact_mod_cast hN_Uk_eq
    have h1 : d * ((N : ℝ) * (Uk.card : ℝ)) = ((r - 1 : ℕ) : ℝ) * (d * (n.choose (r - 1) : ℝ)) := by
      rw [hNU_cast]; ring
    have h2 : (∑ C ∈ Uk, (2 * ((linkHost C).card : ℝ))) = ((r - 1 : ℕ) : ℝ) * ((r : ℝ) * (host.card : ℝ)) := by
      rw [hsum_cast]; ring
    linarith
  have hextra_nn : 0 ≤ (3 * d ^ 2 - 6 * d + 2) *
      ((∑ C ∈ Uk, (2 * ((linkHost C).card : ℝ))) - d * ((N : ℝ) * (Uk.card : ℝ))) :=
    mul_nonneg (by nlinarith) hS_diff_nn
  have hcore : ((N : ℝ) * (Uk.card : ℝ)) * (d * (d - 1) * (d - 2)) ≤
      ∑ C ∈ Uk, (labelledCopies (r := 2) (t := 3) path4 (linkHost C) : ℝ) := by
    linarith
  have hfact_eq : (r - 1).factorial = k.factorial * (r - 1) := by
    have hr1 : r - 1 = k + 1 := by dsimp only [k]; omega
    rw [hr1, Nat.factorial_succ, mul_comm]
  have hcopies_real : (k.factorial : ℝ) * ∑ C ∈ Uk, (labelledCopies (r := 2) (t := 3) path4 (linkHost C) : ℝ) ≤
      (labelledCopies tree host : ℝ) := by
    have hc : ((k.factorial * ∑ C ∈ Uk, labelledCopies (r := 2) (t := 3) path4 (linkHost C) : ℕ) : ℝ) ≤
        (labelledCopies tree host : ℝ) := by
      exact_mod_cast (hsigma_card ▸ hle_copies)
    push_cast at hc; exact hc
  have hff3 : fallingFactorial d 3 = d * (d - 1) * (d - 2) := by
    unfold fallingFactorial
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_zero]
    push_cast; ring
  rw [hff3]
  have hmul_k := mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg k.factorial)
  have hlhs_fin : (k.factorial : ℝ) * (((N : ℝ) * (Uk.card : ℝ)) * (d * (d - 1) * (d - 2))) =
      ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * (d * (d - 1) * (d - 2)) := by
    have hNU_cast : (N : ℝ) * (Uk.card : ℝ) = ((r - 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) := by
      exact_mod_cast hN_Uk_eq
    have hfact_cast : ((r - 1).factorial : ℝ) = (k.factorial : ℝ) * ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast hfact_eq
    rw [hNU_cast, hfact_cast]; ring
  linarith

end OMA.P_arxiv_2609_08012_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2609_08012_R1_H2_R1.H1 := by
  intro n r hr hrn d hd host hhost hcard tree htree
  rcases OMA.P_arxiv_2609_08012_R1_H2_R1_H1.t3_tree_shape r hr tree htree with
    ⟨x₀, x₁, x₂, A₀, hx₀₁, hx₀₂, hx₁₂, hx₀A, hx₁A, hx₂A, hA₀_card, htree_eq⟩ |
    ⟨v₀, v₁, v₂, v₃, C₀, hv₀₁, hv₀₂, hv₀₃, hv₁₂, hv₁₃, hv₂₃, hv₀C, hv₁C, hv₂C, hv₃C, hC₀_card, htree_eq⟩
  · exact OMA.P_arxiv_2609_08012_R1_H2_R1_H1.star_case n r hr d hd host hhost hcard tree
      x₀ x₁ x₂ A₀ hx₀₁ hx₀₂ hx₁₂ hx₀A hx₁A hx₂A hA₀_card htree_eq
  · exact OMA.P_arxiv_2609_08012_R1_H2_R1_H1.path_case n r hr hrn d hd host hhost hcard tree
      v₀ v₁ v₂ v₃ C₀ hv₀₁ hv₀₂ hv₀₃ hv₁₂ hv₁₃ hv₂₃ hv₀C hv₁C hv₂C hv₃C hC₀_card htree_eq
