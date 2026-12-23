import OMAStatements.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension

-- Reduction wp-dissection-into-orthoschemes-is-it-possible-for-simplices-of-every-dimension.R1
-- Source: https://en.wikipedia.org/wiki/Dissection_into_orthoschemes

-- Preserved upstream attribution:
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Hadwiger Orthoscheme Dissection Conjecture on dissecting `d`-simplices in `ℝ^d` into finitely many
orthoschemes (path-simplices), step R1: unconditional affine independence of orthoscheme vertex
paths, Euclidean similarity equivariance (`x ↦ c • g x + b`, `c ≠ 0`), complete unconditional
orthoscheme dissections for dimensions `d = 0`, `d = 1`, and `d = 2` (longest-side altitude drop
into `1` or `2` right triangles), and the dimensional split between proved low dimensions
(`3 ≤ d ≤ 5`, Hadwiger–Debrunner–Tschirpke) and open high dimensions (`6 ≤ d`).

What this file proves unconditionally:
1. Orthoscheme Affine Independence & Euclidean Similarity Equivariance:
   - `orthoscheme_witness_affineIndependent`: any path `w : Fin (d + 1) → ℝ^d` whose consecutive
     edge vectors `w i.succ - w i.castSucc` are nonzero and pairwise orthogonal has linearly
     independent edge vectors (`linearIndependent_of_ne_zero_of_inner_eq_zero`), and telescoping
     summation by parts forces `AffineIndependent ℝ w`.
   - `similarity_image_convexHull`, `isOrthoscheme_similarity_image`, and
     `dissection_similarity_image`: `IsOrthoscheme` and finite interior-disjoint orthoscheme
     dissections are preserved by every Euclidean similarity `x ↦ c • g x + b` (`c ≠ 0`,
     `g : ℝ^d ≃ₗᵢ[ℝ] ℝ^d`).
2. Complete Unconditional Proofs for `d = 0`, `d = 1`, and `d = 2`:
   - `orthoscheme_dissection_zero` & `orthoscheme_dissection_one`: every `0`-simplex and `1`-simplex
     is already a single orthoscheme (`k = 1`).
   - `exists_longest_edge_perm`, `isOrthoscheme_triangle`, `segment_union_of_add_smul`,
     `disjoint_interior_altitude_split`, and `orthoscheme_dissection_two`: permuting the vertices of
     any nondegenerate planar triangle so `[w 0, w 2]` is a longest side ensures the orthogonal
     projection `p = w 0 + t • (w 2 - w 0)` of `w 1` satisfies `0 ≤ t ≤ 1`; if `t = 0` or `t = 1`
     the triangle is already a single right triangle (`k = 1`), and if `0 < t < 1` the altitude
     splits it into `k = 2` right triangles with union `convexHull ℝ (Set.range v)` and disjoint
     interiors separated by `inner ℝ (x - p) (w 2 - w 0) = 0`.
3. Dimensional Split for `3 ≤ d`:
   - `H1`: Proved low-dimensional theorems (`3 ≤ d ∧ d ≤ 5`: Hadwiger 1956 for `d = 3`, Debrunner
     1980 for `d = 4`, Tschirpke 1994 for `d = 5`).
   - `H2`: Open high-dimensional Hadwiger Orthoscheme Conjecture (`6 ≤ d`).
-/

namespace OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1

open Classical
open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension

/-- Every vertex path witnessing `IsOrthoscheme` is affinely independent over `ℝ`. -/
private lemma orthoscheme_witness_affineIndependent {d : ℕ}
    {w : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    (hne : ∀ i : Fin d, w i.succ - w i.castSucc ≠ 0)
    (horth : ∀ i j : Fin d, i ≠ j →
      inner ℝ (w i.succ - w i.castSucc) (w j.succ - w j.castSucc) = 0) :
    AffineIndependent ℝ w := by
  let u : Fin d → EuclideanSpace ℝ (Fin d) := fun j => w j.succ - w j.castSucc
  have hli : LinearIndependent ℝ u :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hne horth
  have htel : ∀ (k : ℕ) (hk : k < d + 1),
      w ⟨k, hk⟩ = w 0 + ∑ j : Fin d, (if (j : ℕ) < k then (1 : ℝ) else 0) • u j := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : (⟨0, hk⟩ : Fin (d + 1)) = 0 := rfl
      simp [h0]
    | succ m ih =>
      intro hm
      have hm_lt : m < d := by omega
      have hstep : w ⟨m + 1, hm⟩ = w ⟨m, by omega⟩ + u ⟨m, hm_lt⟩ := by
        dsimp only [u]
        have hs : (⟨m, hm_lt⟩ : Fin d).succ = ⟨m + 1, hm⟩ := rfl
        have hc : (⟨m, hm_lt⟩ : Fin d).castSucc = ⟨m, by omega⟩ := rfl
        rw [hs, hc]
        abel
      rw [hstep, ih (by omega), add_assoc]
      congr 1
      have hsplit : ∀ j : Fin d,
          (if (j : ℕ) < m + 1 then (1 : ℝ) else 0) • u j =
            (if (j : ℕ) < m then (1 : ℝ) else 0) • u j +
              (if j = ⟨m, hm_lt⟩ then u j else 0) := by
        intro j
        by_cases hj : j = ⟨m, hm_lt⟩
        · subst hj
          simp
        · have hj_val : (j : ℕ) ≠ m := fun h => hj (Fin.ext h)
          have hiff : ((j : ℕ) < m + 1) ↔ ((j : ℕ) < m) := by omega
          simp [hj, hiff]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [affineIndependent_iff_of_fintype]
  intro c hc_sum hc_comb i
  rw [Finset.univ.weightedVSub_eq_linear_combination hc_sum] at hc_comb
  have hexpand :
      (∑ x : Fin (d + 1), c x • w x) =
        ∑ j : Fin d, (∑ x : Fin (d + 1), if (j : ℕ) < (x : ℕ) then c x else 0) • u j := by
    have hpt : ∀ x : Fin (d + 1),
        w x = w 0 + ∑ j : Fin d, (if (j : ℕ) < (x : ℕ) then (1 : ℝ) else 0) • u j :=
      fun x => htel x.1 x.2
    calc
      (∑ x : Fin (d + 1), c x • w x)
          = ∑ x : Fin (d + 1),
              (c x • w 0 + c x • ∑ j : Fin d, (if (j : ℕ) < (x : ℕ) then (1 : ℝ) else 0) • u j) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← smul_add, ← hpt x]
      _ = (∑ x : Fin (d + 1), c x) • w 0 +
            ∑ x : Fin (d + 1), ∑ j : Fin d,
              (if (j : ℕ) < (x : ℕ) then c x else 0) • u j := by
            rw [Finset.sum_add_distrib, ← Finset.sum_smul]
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
      _ = ∑ j : Fin d, (∑ x : Fin (d + 1), if (j : ℕ) < (x : ℕ) then c x else 0) • u j := by
            rw [hc_sum, zero_smul, zero_add, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_smul]
  rw [hexpand] at hc_comb
  have htail : ∀ j : Fin d, (∑ x : Fin (d + 1), if (j : ℕ) < (x : ℕ) then c x else 0) = 0 :=
    Fintype.linearIndependent_iff.mp hli _ hc_comb
  let S : ℕ → ℝ := fun m => ∑ x : Fin (d + 1), if m ≤ (x : ℕ) then c x else 0
  have hS_zero : ∀ m : ℕ, m ≤ d + 1 → S m = 0 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      simpa [S] using hc_sum
    · by_cases hmd : m = d + 1
      · subst hmd
        refine Finset.sum_eq_zero fun x _ => ?_
        have hx : ¬ d + 1 ≤ (x : ℕ) := by omega
        simp [hx]
      · have hj_lt : m - 1 < d := by omega
        have heq : S m = ∑ x : Fin (d + 1), if (⟨m - 1, hj_lt⟩ : Fin d).1 < (x : ℕ) then c x else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hiff : (m ≤ (x : ℕ)) ↔ (m - 1 < (x : ℕ)) := by omega
          simp [hiff]
        rw [heq, htail ⟨m - 1, hj_lt⟩]
  have hdiff : c i = S (i : ℕ) - S ((i : ℕ) + 1) := by
    dsimp only [S]
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ x : Fin (d + 1),
        (if (i : ℕ) ≤ (x : ℕ) then c x else 0) - (if (i : ℕ) + 1 ≤ (x : ℕ) then c x else 0) =
          if x = i then c x else 0 := by
      intro x
      by_cases hxi : x = i
      · subst hxi
        simp
      · have hne_val : (x : ℕ) ≠ (i : ℕ) := fun h => hxi (Fin.ext h)
        have hiff : ((i : ℕ) ≤ (x : ℕ)) ↔ ((i : ℕ) + 1 ≤ (x : ℕ)) := by omega
        simp [hxi, hiff]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hdiff, hS_zero (i : ℕ) (by omega), hS_zero ((i : ℕ) + 1) (by omega), sub_zero]

/-- Image of `convexHull ℝ (Set.range w)` under any similarity `x ↦ c • g x + b`. -/
private lemma similarity_image_convexHull {d : ℕ} {ι : Type}
    (c : ℝ) (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (w : ι → EuclideanSpace ℝ (Fin d)) :
    (fun x => c • g x + b) '' convexHull ℝ (Set.range w) =
      convexHull ℝ (Set.range (fun i => c • g (w i) + b)) := by
  let A : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (c • g.toLinearMap).toAffineMap + AffineMap.const ℝ (EuclideanSpace ℝ (Fin d)) b
  have hA : (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = fun x => c • g x + b := by
    ext x
    simp [A]
  rw [← hA, A.image_convexHull, ← Set.range_comp]
  rfl

/-- `IsOrthoscheme` is invariant under every Euclidean similarity `x ↦ c • g x + b` with `c ≠ 0`. -/
private lemma isOrthoscheme_similarity_image {d : ℕ}
    {c : ℝ} (hc : c ≠ 0) (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsOrthoscheme S) :
    IsOrthoscheme ((fun x => c • g x + b) '' S) := by
  rcases hS with ⟨w, hne, horth, rfl⟩
  refine ⟨fun i => c • g (w i) + b, ?_, ?_, similarity_image_convexHull c g b w⟩
  · intro i
    have hdiff : (c • g (w i.succ) + b) - (c • g (w i.castSucc) + b) =
        c • g (w i.succ - w i.castSucc) := by
      rw [add_sub_add_right_eq_sub, ← smul_sub, ← map_sub]
    rw [hdiff]
    exact smul_ne_zero hc ((map_ne_zero_iff g g.injective).mpr (hne i))
  · intro i j hij
    have hdiff₁ : (c • g (w i.succ) + b) - (c • g (w i.castSucc) + b) =
        c • g (w i.succ - w i.castSucc) := by
      rw [add_sub_add_right_eq_sub, ← smul_sub, ← map_sub]
    have hdiff₂ : (c • g (w j.succ) + b) - (c • g (w j.castSucc) + b) =
        c • g (w j.succ - w j.castSucc) := by
      rw [add_sub_add_right_eq_sub, ← smul_sub, ← map_sub]
    rw [hdiff₁, hdiff₂, real_inner_smul_left, real_inner_smul_right, g.inner_map_map,
      horth i j hij, mul_zero, mul_zero]

/-- Any orthoscheme dissection pushes forward under Euclidean similarities `x ↦ c • g x + b` (`c ≠ 0`). -/
private lemma dissection_similarity_image {d k : ℕ}
    {c : ℝ} (hc : c ≠ 0) (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin d)) (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (T : Fin k → Set (EuclideanSpace ℝ (Fin d)))
    (horth : ∀ i, IsOrthoscheme (T i))
    (hunion : (⋃ i, T i) = convexHull ℝ (Set.range v))
    (hdisj : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) :
    (∀ i, IsOrthoscheme ((fun x => c • g x + b) '' T i)) ∧
      (⋃ i, (fun x => c • g x + b) '' T i) =
        convexHull ℝ (Set.range (fun i => c • g (v i) + b)) ∧
      ∀ i j, i ≠ j →
        Disjoint (interior ((fun x => c • g x + b) '' T i))
          (interior ((fun x => c • g x + b) '' T j)) := by
  let hφ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x => c • g x + b
      invFun := fun y => g.symm (c⁻¹ • (y - b))
      left_inv := fun x => by simp [inv_smul_smul₀ hc]
      right_inv := fun y => by simp [smul_inv_smul₀ hc]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨fun i => isOrthoscheme_similarity_image hc g b (horth i), ?_, ?_⟩
  · rw [← Set.image_iUnion, hunion, similarity_image_convexHull]
  · intro i j hij
    change Disjoint (interior (hφ '' T i)) (interior (hφ '' T j))
    rw [← hφ.image_interior (T i), ← hφ.image_interior (T j)]
    exact (Set.disjoint_image_iff hφ.injective).mpr (hdisj i j hij)

/-- Complete unconditional proof of Hadwiger's conjecture in dimension `d = 0`. -/
private lemma orthoscheme_dissection_zero (v : Fin 1 → EuclideanSpace ℝ (Fin 0)) :
    ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin 0))),
      (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)) := by
  refine ⟨1, fun _ => convexHull ℝ (Set.range v), ?_, ?_, ?_⟩
  · intro _
    exact ⟨v, fun j => Fin.elim0 j, fun j => Fin.elim0 j, rfl⟩
  · ext x
    simp
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))

/-- Complete unconditional proof of Hadwiger's conjecture in dimension `d = 1`. -/
private lemma orthoscheme_dissection_one (v : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (hv : AffineIndependent ℝ v) :
    ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin 1))),
      (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)) := by
  refine ⟨1, fun _ => convexHull ℝ (Set.range v), ?_, ?_, ?_⟩
  · intro _
    refine ⟨v, ?_, ?_, rfl⟩
    · intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      intro hsub
      have heq : v 1 = v 0 := sub_eq_zero.mp hsub
      exact (by decide : (1 : Fin 2) ≠ 0) (hv.injective heq)
    · intro i j hij
      exact False.elim (hij (Subsingleton.elim i j))
  · ext x
    simp
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))

/-- Every planar triangle can have its vertices permuted so that `[w 0, w 2]` is a longest side. -/
private lemma exists_longest_edge_perm (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hv : AffineIndependent ℝ v) :
    ∃ w : Fin 3 → EuclideanSpace ℝ (Fin 2),
      AffineIndependent ℝ w ∧ Set.range w = Set.range v ∧
      ‖w 1 - w 0‖ ≤ ‖w 2 - w 0‖ ∧ ‖w 2 - w 1‖ ≤ ‖w 2 - w 0‖ := by
  have hrange_perm : ∀ σ : Equiv.Perm (Fin 3), Set.range (v ∘ σ) = Set.range v := by
    intro σ
    ext x
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩
  rcases le_total ‖v 1 - v 0‖ ‖v 2 - v 0‖ with h01_02 | h02_01
  · rcases le_total ‖v 2 - v 1‖ ‖v 2 - v 0‖ with h12_02 | h02_12
    · exact ⟨v, hv, rfl, h01_02, h12_02⟩
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      refine ⟨v ∘ σ, hv.comp_embedding σ.toEmbedding, hrange_perm σ, ?_, ?_⟩
      · have h0 : σ 0 = 1 := by decide
        have h1 : σ 1 = 0 := by decide
        have h2 : σ 2 = 2 := by decide
        simp only [Function.comp_apply, h0, h1, h2]
        rw [norm_sub_rev (v 0) (v 1)]
        exact h01_02.trans h02_12
      · have h0 : σ 0 = 1 := by decide
        have h1 : σ 1 = 0 := by decide
        have h2 : σ 2 = 2 := by decide
        simp only [Function.comp_apply, h0, h1, h2]
        exact h02_12
  · rcases le_total ‖v 2 - v 1‖ ‖v 1 - v 0‖ with h12_01 | h01_12
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
      refine ⟨v ∘ σ, hv.comp_embedding σ.toEmbedding, hrange_perm σ, ?_, ?_⟩
      · have h0 : σ 0 = 0 := by decide
        have h1 : σ 1 = 2 := by decide
        have h2 : σ 2 = 1 := by decide
        simp only [Function.comp_apply, h0, h1, h2]
        exact h02_01
      · have h0 : σ 0 = 0 := by decide
        have h1 : σ 1 = 2 := by decide
        have h2 : σ 2 = 1 := by decide
        simp only [Function.comp_apply, h0, h1, h2]
        rw [norm_sub_rev (v 1) (v 2)]
        exact h12_01
    · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      refine ⟨v ∘ σ, hv.comp_embedding σ.toEmbedding, hrange_perm σ, ?_, ?_⟩
      · have h0 : σ 0 = 1 := by decide
        have h1 : σ 1 = 0 := by decide
        have h2 : σ 2 = 2 := by decide
        simp only [Function.comp_apply, h0, h1, h2]
        rw [norm_sub_rev (v 0) (v 1)]
        exact h01_12
      · have h0 : σ 0 = 1 := by decide
        have h1 : σ 1 = 0 := by decide
        have h2 : σ 2 = 2 := by decide
        simp only [Function.comp_apply, h0, h1, h2]
        exact h02_01.trans h01_12

/-- Any right triangle `conv{a, b, c}` in `ℝ²` with right angle at `b` and `b ≠ a`, `c ≠ b` is
a `2`-orthoscheme. -/
private lemma isOrthoscheme_triangle {a b c : EuclideanSpace ℝ (Fin 2)}
    (hba : b - a ≠ 0) (hcb : c - b ≠ 0) (horth : inner ℝ (b - a) (c - b) = 0) :
    IsOrthoscheme (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let q : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![a, b, c]
  have hrange : Set.range q = ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl⟩
      fin_cases y <;> simp [q]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  refine ⟨q, ?_, ?_, hrange.symm ▸ rfl⟩
  · intro i
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨hba, hcb⟩
  · intro i j
    revert i j
    simp only [Fin.forall_fin_two]
    refine ⟨⟨fun h => False.elim (h rfl), fun _ => horth⟩,
      ⟨fun _ => by rw [real_inner_comm]; exact horth, fun h => False.elim (h rfl)⟩⟩

/-- Splitting a line segment `[x, y]` at an interior point `x + t • (y - x)` (`0 < t < 1`). -/
private lemma segment_union_of_add_smul {x y : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    segment ℝ x (x + t • (y - x)) ∪ segment ℝ (x + t • (y - x)) y = segment ℝ x y := by
  let p : EuclideanSpace ℝ (Fin 2) := x + t • (y - x)
  have hp_mem : p ∈ segment ℝ x y := by
    refine ⟨1 - t, t, by linarith, ht0.le, by ring, ?_⟩
    dsimp only [p]
    module
  apply Set.Subset.antisymm
  · apply Set.union_subset
    · exact (convex_segment x y).segment_subset (left_mem_segment ℝ x y) hp_mem
    · exact (convex_segment x y).segment_subset hp_mem (right_mem_segment ℝ x y)
  · rintro z ⟨a, b, ha, hb, hab, rfl⟩
    rcases le_or_gt b t with hbt | htb
    · left
      have hbt1 : b / t ≤ 1 := div_le_one_of_le₀ hbt ht0.le
      refine ⟨1 - b / t, b / t, by linarith, div_nonneg hb ht0.le, by ring, ?_⟩
      have ha_eq : a = 1 - b := by linarith
      rw [ha_eq, smul_add, smul_smul, div_mul_cancel₀ b ht0.ne']
      module
    · right
      have h1t_pos : 0 < 1 - t := by linarith
      have hat1 : a / (1 - t) ≤ 1 := div_le_one_of_le₀ (by linarith) h1t_pos.le
      refine ⟨a / (1 - t), 1 - a / (1 - t), div_nonneg ha h1t_pos.le, by linarith, by ring, ?_⟩
      have hp_eq : x + t • (y - x) = (1 - t) • x + t • y := by module
      have hb_eq : b = 1 - a := by linarith
      rw [hp_eq, hb_eq, smul_add, smul_smul, smul_smul, div_mul_cancel₀ a h1t_pos.ne']
      have hty : (a / (1 - t) * t) • y + (1 - a / (1 - t)) • y = (1 - a) • y := by
        rw [← add_smul]
        congr 1
        field_simp [h1t_pos.ne']
        ring
      rw [add_assoc, hty]

/-- Open interiors of the two altitude-split right triangles `conv{w₀, p, w₁}` and `conv{w₂, p, w₁}`
are disjoint, separated by the hyperplane `{z | inner ℝ (z - p) (w₂ - w₀) = 0}`. -/
private lemma disjoint_interior_altitude_split {w₀ w₁ w₂ : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hu_ne : w₂ - w₀ ≠ 0)
    (horth : inner ℝ (w₁ - (w₀ + t • (w₂ - w₀))) (w₂ - w₀) = 0) :
    Disjoint (interior (convexHull ℝ ({w₀, w₀ + t • (w₂ - w₀), w₁} : Set (EuclideanSpace ℝ (Fin 2)))))
      (interior (convexHull ℝ ({w₂, w₀ + t • (w₂ - w₀), w₁} : Set (EuclideanSpace ℝ (Fin 2))))) := by
  let u : EuclideanSpace ℝ (Fin 2) := w₂ - w₀
  let p : EuclideanSpace ℝ (Fin 2) := w₀ + t • u
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hu_sq : inner ℝ u u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have hconv_le : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | inner ℝ (z - p) u ≤ 0} := by
    intro x hx y hy a b ha hb hab
    change inner ℝ (x - p) u ≤ 0 at hx
    change inner ℝ (y - p) u ≤ 0 at hy
    change inner ℝ (a • x + b • y - p) u ≤ 0
    have hcomb : a • x + b • y - p = a • (x - p) + b • (y - p) := by
      have hp1 : p = (a + b) • p := by rw [hab, one_smul]
      nth_rw 1 [hp1]
      module
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  have hconv_ge : Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ inner ℝ (z - p) u} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ inner ℝ (x - p) u at hx
    change 0 ≤ inner ℝ (y - p) u at hy
    change 0 ≤ inner ℝ (a • x + b • y - p) u
    have hcomb : a • x + b • y - p = a • (x - p) + b • (y - p) := by
      have hp1 : p = (a + b) • p := by rw [hab, one_smul]
      nth_rw 1 [hp1]
      module
    rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith
  have hsub₀ :
      convexHull ℝ ({w₀, p, w₁} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {z : EuclideanSpace ℝ (Fin 2) | inner ℝ (z - p) u ≤ 0} := by
    refine convexHull_min ?_ hconv_le
    rintro z (rfl | rfl | rfl)
    · change inner ℝ (z - p) u ≤ 0
      have hw₀p : z - p = (-t) • u := by
        dsimp only [p]
        module
      rw [hw₀p, real_inner_smul_left, hu_sq]
      nlinarith [sq_pos_of_pos hu_pos]
    · simp
    · exact le_of_eq horth
  have hsub₁ :
      convexHull ℝ ({w₂, p, w₁} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ inner ℝ (z - p) u} := by
    refine convexHull_min ?_ hconv_ge
    rintro z (rfl | rfl | rfl)
    · change 0 ≤ inner ℝ (z - p) u
      have hw₂p : z - p = (1 - t) • u := by
        dsimp only [p, u]
        module
      rw [hw₂p, real_inner_smul_left, hu_sq]
      nlinarith [sq_pos_of_pos hu_pos]
    · simp
    · exact le_of_eq horth.symm
  rw [Set.disjoint_left]
  intro x hx₀ hx₁
  have hx_ge : 0 ≤ inner ℝ (x - p) u := hsub₁ (interior_subset hx₁)
  rcases Metric.isOpen_iff.mp isOpen_interior x hx₀ with ⟨r, hr_pos, hball⟩
  let c : ℝ := r / (2 * ‖u‖)
  have hc_pos : 0 < c := div_pos hr_pos (mul_pos zero_lt_two hu_pos)
  let y : EuclideanSpace ℝ (Fin 2) := x + c • u
  have hy_ball : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc_pos]
    have hcu : c * ‖u‖ = r / 2 := by
      dsimp only [c]
      field_simp [hu_pos.ne']
    linarith
  have hy_le : inner ℝ (y - p) u ≤ 0 := hsub₀ (interior_subset (hball hy_ball))
  have hy_eq : inner ℝ (y - p) u = inner ℝ (x - p) u + c * ‖u‖ ^ 2 := by
    have hsub : y - p = (x - p) + c • u := by
      dsimp only [y]
      abel
    rw [hsub, inner_add_left, real_inner_smul_left, hu_sq]
  nlinarith [sq_pos_of_pos hu_pos]

/-- Complete unconditional proof of Hadwiger's conjecture in dimension `d = 2`: every planar
triangle dissects into `1` or `2` right triangles (`2`-orthoschemes). -/
private lemma orthoscheme_dissection_two (v : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hv : AffineIndependent ℝ v) :
    ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin 2))),
      (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)) := by
  obtain ⟨w, hw, hrange_wv, h01, h12⟩ := exists_longest_edge_perm v hv
  let u : EuclideanSpace ℝ (Fin 2) := w 2 - w 0
  have hu_ne : u ≠ 0 := by
    intro h0
    have heq : w 2 = w 0 := sub_eq_zero.mp h0
    exact (by decide : (2 : Fin 3) ≠ 0) (hw.injective heq)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
  let t : ℝ := inner ℝ (w 1 - w 0) u / ‖u‖ ^ 2
  let p : EuclideanSpace ℝ (Fin 2) := w 0 + t • u
  have horth : inner ℝ (w 1 - p) u = 0 := by
    have hsub : w 1 - p = (w 1 - w 0) - t • u := by
      dsimp only [p]
      abel
    rw [hsub, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hu_sq_pos.ne', sub_self]
  have hw1_ne_p : w 1 - p ≠ 0 := by
    intro h0
    have hw1_eq : w 1 = (1 - t) • w 0 + t • w 2 := by
      have hp0 : w 1 = p := sub_eq_zero.mp h0
      rw [hp0]
      dsimp only [p, u]
      module
    let c : Fin 3 → ℝ := fun i => if i = 0 then 1 - t else if i = 1 then -1 else t
    have hsum0 : (∑ i ∈ Finset.univ, c i) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [c, Fin.isValue, ↓reduceIte, one_ne_zero,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      ring
    have hcomb0 : (∑ i ∈ Finset.univ, c i • w i) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [c, Fin.isValue, ↓reduceIte, one_ne_zero,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, hw1_eq]
      module
    have hc1 := hw.eq_zero_of_sum_eq_zero hsum0 hcomb0 1 (Finset.mem_univ 1)
    simp only [c, Fin.isValue, ↓reduceIte, one_ne_zero] at hc1
    norm_num at hc1
  have hnorm_sub : ‖w 1 - w 2‖ ^ 2 = ‖w 1 - w 0‖ ^ 2 - 2 * inner ℝ (w 1 - w 0) u + ‖u‖ ^ 2 := by
    have hdiff : w 1 - w 2 = (w 1 - w 0) - u := by
      dsimp only [u]
      abel
    rw [hdiff, norm_sub_sq_real]
  have h01_sq : ‖w 1 - w 0‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hnn := norm_nonneg (w 1 - w 0)
    nlinarith [h01]
  have h12_sq : ‖w 1 - w 2‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sub_rev (w 1) (w 2)]
    have hnn := norm_nonneg (w 2 - w 1)
    nlinarith [h12]
  have ht_nn : 0 ≤ t := by
    apply div_nonneg _ hu_sq_pos.le
    nlinarith [sq_nonneg ‖w 1 - w 0‖]
  have ht_le1 : t ≤ 1 := by
    apply div_le_one_of_le₀ _ hu_sq_pos.le
    nlinarith [sq_nonneg ‖w 1 - w 2‖]
  have hrange_w : Set.range w = ({w 0, w 1, w 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl⟩
      fin_cases y <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rcases eq_or_lt_of_le ht_nn with ht0_eq | ht_pos
  · refine ⟨1, fun _ => convexHull ℝ (Set.range v), ?_, ?_, ?_⟩
    · intro _
      have hp_eq : p = w 0 := by simp [p, ← ht0_eq]
      have hset : Set.range v = ({w 2, w 0, w 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
        rw [← hrange_wv, hrange_w]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hset]
      refine isOrthoscheme_triangle ?_ (hp_eq ▸ hw1_ne_p) ?_
      · have h20 : w 0 - w 2 = -u := by
          dsimp only [u]
          abel
        rw [h20]
        exact neg_ne_zero.mpr hu_ne
      · have h20 : w 0 - w 2 = -u := by
          dsimp only [u]
          abel
        rw [h20, ← hp_eq, inner_neg_left, real_inner_comm, horth, neg_zero]
    · ext x
      simp
    · intro i j hij
      exact False.elim (hij (Subsingleton.elim i j))
  · rcases eq_or_lt_of_le ht_le1 with ht1_eq | ht_lt1
    · refine ⟨1, fun _ => convexHull ℝ (Set.range v), ?_, ?_, ?_⟩
      · intro _
        have hp_eq : p = w 2 := by
          dsimp only [p, u]
          rw [ht1_eq, one_smul, add_sub_cancel]
        have hset : Set.range v = ({w 0, w 2, w 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [← hrange_wv, hrange_w]
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        rw [hset]
        refine isOrthoscheme_triangle hu_ne (hp_eq ▸ hw1_ne_p) ?_
        change inner ℝ u (w 1 - w 2) = 0
        rw [← hp_eq, real_inner_comm]
        exact horth
      · ext x
        simp
      · intro i j hij
        exact False.elim (hij (Subsingleton.elim i j))
    · let T : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) :=
        ![convexHull ℝ ({w 0, p, w 1} : Set (EuclideanSpace ℝ (Fin 2))),
          convexHull ℝ ({w 2, p, w 1} : Set (EuclideanSpace ℝ (Fin 2)))]
      refine ⟨2, T, ?_, ?_, ?_⟩
      · intro i
        revert i
        rw [Fin.forall_fin_two]
        constructor
        · dsimp only [T, Matrix.cons_val_zero]
          refine isOrthoscheme_triangle ?_ hw1_ne_p ?_
          · have hp0 : p - w 0 = t • u := by
              dsimp only [p]
              abel
            rw [hp0]
            exact smul_ne_zero ht_pos.ne' hu_ne
          · have hp0 : p - w 0 = t • u := by
              dsimp only [p]
              abel
            rw [hp0, real_inner_smul_left, real_inner_comm (w 1 - p) u, horth, mul_zero]
        · dsimp only [T, Matrix.cons_val_one, Matrix.head_cons]
          refine isOrthoscheme_triangle ?_ hw1_ne_p ?_
          · have hp2 : p - w 2 = (t - 1) • u := by
              dsimp only [p, u]
              module
            rw [hp2]
            exact smul_ne_zero (by linarith) hu_ne
          · have hp2 : p - w 2 = (t - 1) • u := by
              dsimp only [p, u]
              module
            rw [hp2, real_inner_smul_left, real_inner_comm (w 1 - p) u, horth, mul_zero]
      · have hiunion : (⋃ i : Fin 2, T i) = T 0 ∪ T 1 := by
          ext x
          simp only [Set.mem_iUnion, Fin.exists_fin_two, Set.mem_union]
        rw [hiunion]
        dsimp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have hs0 : ({w 0, p, w 1} : Set (EuclideanSpace ℝ (Fin 2))) = {w 1, w 0, p} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hs1 : ({w 2, p, w 1} : Set (EuclideanSpace ℝ (Fin 2))) = {w 1, p, w 2} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hsv : Set.range v = ({w 1, w 0, w 2} : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [← hrange_wv, hrange_w]
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hs0, hs1, hsv,
          ← convexJoin_singleton_segment (𝕜 := ℝ) (w 1) (w 0) p,
          ← convexJoin_singleton_segment (𝕜 := ℝ) (w 1) p (w 2),
          ← convexJoin_union_right,
          segment_union_of_add_smul ht_pos ht_lt1,
          convexJoin_singleton_segment (𝕜 := ℝ)]
      · have hdisj01 : Disjoint (interior (T 0)) (interior (T 1)) := by
          dsimp only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, p, u]
          exact disjoint_interior_altitude_split ht_pos ht_lt1 hu_ne horth
        intro i j
        revert i j
        simp only [Fin.forall_fin_two]
        exact ⟨⟨fun h => False.elim (h rfl), fun _ => hdisj01⟩,
          ⟨fun _ => hdisj01.symm, fun h => False.elim (h rfl)⟩⟩

/-- Proved low-dimensional Hadwiger–Debrunner–Tschirpke orthoscheme dissection theorems
(`3 ≤ d ∧ d ≤ 5`). -/
def H1 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → d ≤ 5 →
    ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ v →
      ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
        ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

/-- Open high-dimensional Hadwiger Orthoscheme Conjecture (`6 ≤ d`). -/
def H2 : Prop :=
  ∀ (d : ℕ), 6 ≤ d →
    ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)), AffineIndependent ℝ v →
      ∃ (k : ℕ) (T : Fin k → Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
        ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))

theorem main :
    H1 → H2 →
      type_of% @OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension.main := by
  intro h1 h2 d v hv
  match d with
  | 0 => exact orthoscheme_dissection_zero v
  | 1 => exact orthoscheme_dissection_one v hv
  | 2 => exact orthoscheme_dissection_two v hv
  | d' + 3 =>
    by_cases hd5 : d' + 3 ≤ 5
    · exact h1 (d' + 3) (by omega) hd5 v hv
    · exact h2 (d' + 3) (by omega) v hv

end OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1
