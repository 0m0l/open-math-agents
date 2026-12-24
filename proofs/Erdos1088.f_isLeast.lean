import FormalConjectures.ErdosProblems.«1088»

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/184806
-- Credit: @JHFYZ for the dimension induction and geometric bounds.

/-
A greedy extension avoids the bisectors and spheres determined by the old points.
Consequently the new distances form a disjoint set of exactly the old cardinality.
Counting them by Pascal's identity avoids a case analysis on pairs of edges.
-/

open Finset Erdos1088
open scoped RealInnerProductSpace EuclideanGeometry

theorem OMA.solution : type_of% @Erdos1088.f_isLeast := by
  intro d n
  suffices h : (cardSet d n).Nonempty from ⟨Nat.sInf_mem h, fun _ => Nat.sInf_le⟩
  classical
  have hg {T : Finset (ℝ^d)} {M B}
      (hb : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (T.filter fun y => dist y a = dist y b).card ≤ M)
      (hs : ∀ a ∈ T, ∀ r > 0, (T.filter fun y => dist y a = r).card ≤ B) :
      ∀ m, m + m ^ 3 * (M + B) ≤ T.card → ∃ u ⊆ T, u.card = m ∧ PairwiseDistancesDistinct u := fun m => by
    induction m with
    | zero => exact fun _ => ⟨∅, empty_subset _, rfl, by simp [PairwiseDistancesDistinct, distinctDistances, distanceSet]⟩
    | succ m ih =>
      intro hT
      have hlt : m + m ^ 3 * (M + B) < T.card := by
        have := Nat.mul_le_mul_right (M + B) (Nat.pow_le_pow_left (by omega : m ≤ m + 1) 3); omega
      obtain ⟨u, hu, huc, hup⟩ := ih hlt.le
      let F (p : ℝ^d × ℝ^d × ℝ^d) :=
        (if p.1 ≠ p.2.1 then T.filter fun y => dist y p.1 = dist y p.2.1 else ∅) ∪
        (if p.2.1 ≠ p.2.2 then T.filter fun y => dist y p.1 = dist p.2.1 p.2.2 else ∅)
      have hF : ((u ×ˢ (u ×ˢ u)).biUnion F).card ≤ m ^ 3 * (M + B) :=
        (card_biUnion_le.trans (sum_le_card_nsmul _ _ (M + B) fun ⟨a, b, c⟩ hp => by
          simp only [mem_product] at hp
          refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
          · split_ifs with e; exact hb a (hu hp.1) b (hu hp.2.1) e; simp
          · split_ifs with e; exact hs a (hu hp.1) _ (dist_pos.mpr e); simp)).trans_eq
          (by simp [huc, pow_succ, mul_assoc])
      obtain ⟨y, hyT, hyb⟩ := exists_mem_notMem_of_card_lt_card
        ((card_union_le u _).trans_lt (by omega) : (u ∪ (u ×ˢ (u ×ˢ u)).biUnion F).card < T.card)
      have hy : y ∉ u := fun h => hyb (mem_union_left _ h)
      have hinj : Set.InjOn (dist y) u := fun a ha b hb h =>
        by_contra fun e => hyb (mem_union_right _ (mem_biUnion.mpr
          ⟨(a, b, a), mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, ha⟩⟩,
            mem_union_left _ (by simp [e, hyT, h])⟩))
      have hd : Disjoint (distanceSet u) (u.image (dist y)) := by
        refine disjoint_right.mpr ?_
        rintro _ hx hz
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨⟨b, c⟩, hbc, eq⟩ := mem_image.mp hz
        obtain ⟨hb, hc, e⟩ := mem_offDiag.mp hbc
        exact hyb (mem_union_right _ (mem_biUnion.mpr
          ⟨(a, b, c), by simp [ha, hb, hc], mem_union_right _ (by simp [e, hyT, ← eq])⟩))
      have hnew : distanceSet (insert y u) = distanceSet u ∪ u.image (dist y) := by
        simp [distanceSet, offDiag_insert hy, image_union, singleton_product, product_singleton,
          map_eq_image, image_image, Function.comp_def, union_assoc,
          show (fun a => dist a y) = dist y from
            funext fun a => dist_comm a y]
      refine ⟨insert y u, insert_subset hyT hu, by rw [card_insert_of_notMem hy, huc], ?_⟩
      unfold PairwiseDistancesDistinct distinctDistances at hup ⊢
      rw [hnew, card_union_of_disjoint hd, card_image_of_injOn hinj, hup, card_insert_of_notMem hy,
        Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

  -- Subtract the two sphere equations to get a hyperplane equation.
  have heq {a b y : ℝ^d} {r₁ r₂} (h1 : dist y a = r₁) (h2 : dist y b = r₂) :
      ⟪b - a, y⟫ = (‖b‖ ^ 2 - ‖a‖ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / 2 := by
    have e1 := congrArg (· ^ 2) (dist_eq_norm y a ▸ h1)
    have e2 := congrArg (· ^ 2) (dist_eq_norm y b ▸ h2)
    rw [norm_sub_sq_real, real_inner_comm] at e1 e2; rw [inner_sub_left]; linarith

  -- If too many points lie in a forbidden hyperplane, drop one dimension.
  have hd : ∀ k, ∃ N, ∀ (U : Submodule ℝ (ℝ^d)), Module.finrank ℝ U ≤ k →
      ∀ S : Finset (ℝ^d), (∀ x ∈ S, ∀ y ∈ S, x - y ∈ U) → N ≤ S.card → ∃ u ⊆ S, u.card = n ∧ PairwiseDistancesDistinct u := fun k => by
    induction k with
    | zero =>
      exact ⟨max n 2, fun U hU S hS hc => by
        have : S.card ≤ 1 := card_le_one.mpr fun x hx y hy =>
          sub_eq_zero.mp (by simpa [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hU)] using hS x hx y hy)
        omega⟩
    | succ k ih =>
      obtain ⟨M, hM⟩ := ih
      let B := n + n ^ 3 * (M + M)
      refine ⟨n + n ^ 3 * (M + B), fun U hU S hS hc => ?_⟩
      by_contra hn
      have hp {T : Finset (ℝ^d)} (hTS : T ⊆ S) {a b} (ha : a ∈ S) (hb : b ∈ S) (e : a ≠ b) (c : ℝ)
          (hT : ∀ y ∈ T, ⟪b - a, y⟫ = c) : T.card ≤ M := by
        by_contra! hgt
        have hlt : U ⊓ (innerSL ℝ (b - a)).ker < U := lt_of_le_of_ne inf_le_left fun h =>
          sub_ne_zero.mpr e.symm (inner_self_eq_zero.mp (show ⟪b - a, b - a⟫ = 0 from (h ▸ hS b hb a ha).2))
        obtain ⟨u, hu, huc, hup⟩ := hM _ (Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le hU))
          T (fun x hx y hy => ⟨hS x (hTS hx) y (hTS hy),
            show ⟪b - a, x - y⟫ = 0 by rw [inner_sub_right, hT x hx, hT y hy, sub_self]⟩) hgt.le
        exact hn ⟨u, hu.trans hTS, huc, hup⟩
      have hb {T : Finset (ℝ^d)} (hTS : T ⊆ S) a (ha : a ∈ T) b (hb : b ∈ T) (e : a ≠ b) :
          (T.filter fun y => dist y a = dist y b).card ≤ M :=
        hp ((filter_subset _ _).trans hTS) (hTS ha) (hTS hb) e ((‖b‖ ^ 2 - ‖a‖ ^ 2) / 2) fun y hy => by
          simpa using heq (b := b) (mem_filter.mp hy).2 rfl
      refine hn (hg (hb Subset.rfl) (fun a ha r hr => by_contra fun hgt => ?_) n hc)
      obtain ⟨u, hu, huc, hup⟩ := hg (hb (filter_subset _ _)) (fun x hx r' _ =>
        hp ((filter_subset _ _).trans (filter_subset _ _)) (filter_subset _ _ hx) ha
          (fun h => hr.ne (by simpa [h] using (mem_filter.mp hx).2)) _ fun y hy =>
            heq (mem_filter.mp hy).2 (mem_filter.mp (mem_filter.mp hy).1).2) n (by omega)
      exact hn ⟨u, hu.trans (filter_subset _ _), huc, hup⟩
  obtain ⟨N, hN⟩ := hd d
  refine ⟨max n N, le_max_left _ _, fun S hS => ?_⟩
  exact hN ⊤ (by simp) S (fun _ _ _ _ => trivial) (by omega)
