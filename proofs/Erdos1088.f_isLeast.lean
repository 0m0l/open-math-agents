import FormalConjectures.ErdosProblems.«1088»

/-! Shorter Ramsey-free geometric proof of Erdos1088.f_isLeast by dimension induction. -/

open Finset Erdos1088
open scoped RealInnerProductSpace EuclideanGeometry

theorem OMA.solution : type_of% @Erdos1088.f_isLeast := by
  intro d n
  suffices h : (cardSet d n).Nonempty from ⟨Nat.sInf_mem h, fun _ => Nat.sInf_le⟩
  classical
  let P (u : Finset (ℝ^d)) :=
    ∀ a ∈ u, ∀ b ∈ u, ∀ c ∈ u, ∀ g ∈ u, a ≠ b → c ≠ g → dist a b = dist c g → s(a, b) = s(c, g)
  have hg {T : Finset (ℝ^d)} {M B}
      (hb : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (T.filter fun y => dist y a = dist y b).card ≤ M)
      (hs : ∀ a ∈ T, ∀ r > 0, (T.filter fun y => dist y a = r).card ≤ B) :
      ∀ m, m + m ^ 3 * (M + B) ≤ T.card → ∃ u ⊆ T, u.card = m ∧ P u := fun m => by
    induction m with
    | zero => exact fun _ => ⟨∅, empty_subset _, rfl, by simp [P]⟩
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
      have h1 {a b} (ha : a ∈ u) (hb : b ∈ u) (h : dist y a = dist y b) : a = b :=
        by_contra fun e => hyb (mem_union_right _ (mem_biUnion.mpr
          ⟨(a, b, a), by simp [ha, hb], mem_union_left _ (by simp [e, hyT, h])⟩))
      have h2 {a b c} (ha : a ∈ u) (hb : b ∈ u) (hc : c ∈ u) (e : b ≠ c) (h : dist y a = dist b c) : False :=
        hyb (mem_union_right _ (mem_biUnion.mpr
          ⟨(a, b, c), by simp [ha, hb, hc], mem_union_right _ (by simp [e, hyT, h])⟩))
      have st {b c g} (hb : b ∈ u) (hc : c ∈ insert y u) (hg : g ∈ insert y u)
          (e : c ≠ g) (h : dist y b = dist c g) : s(y, b) = s(c, g) := by
        rcases mem_insert.mp hc with _ | hc
        · subst c; rw [h1 hb ((mem_insert.mp hg).resolve_left e.symm) h]
        · rcases mem_insert.mp hg with _ | hg
          · subst g; rw [h1 hb hc (dist_comm c y ▸ h), Sym2.eq_swap]
          · exact (h2 hb hc hg e h).elim
      refine ⟨insert y u, insert_subset hyT hu, by rw [card_insert_of_notMem fun h => hyb (mem_union_left _ h), huc], ?_⟩
      intro a ha b hb c hc g hg e1 e2 h
      rcases mem_insert.mp ha with _ | ha
      · subst a; exact st ((mem_insert.mp hb).resolve_left e1.symm) hc hg e2 h
      rcases mem_insert.mp hb with _ | hb
      · subst b; exact Sym2.eq_swap.trans (st ha hc hg e2 (by rwa [dist_comm]))
      rcases mem_insert.mp hc with _ | hc
      · subst c; exact (h2 ((mem_insert.mp hg).resolve_left e2.symm) ha hb e1 h.symm).elim
      rcases mem_insert.mp hg with _ | hg
      · subst g; exact (h2 hc ha hb e1 (dist_comm y c ▸ h.symm)).elim
      exact hup a ha b hb c hc g hg e1 e2 h
  have heq {a b y : ℝ^d} {r₁ r₂} (h1 : dist y a = r₁) (h2 : dist y b = r₂) :
      ⟪b - a, y⟫ = (‖b‖ ^ 2 - ‖a‖ ^ 2 + r₁ ^ 2 - r₂ ^ 2) / 2 := by
    have e1 := congrArg (· ^ 2) (dist_eq_norm y a ▸ h1)
    have e2 := congrArg (· ^ 2) (dist_eq_norm y b ▸ h2)
    rw [norm_sub_sq_real, real_inner_comm] at e1 e2; rw [inner_sub_left]; linarith
  have hd : ∀ k, ∃ N, ∀ (U : Submodule ℝ (ℝ^d)), Module.finrank ℝ U ≤ k →
      ∀ S : Finset (ℝ^d), (∀ x ∈ S, ∀ y ∈ S, x - y ∈ U) → N ≤ S.card → ∃ u ⊆ S, u.card = n ∧ P u := fun k => by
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
  obtain ⟨u, hu, huc, hp⟩ := hN ⊤ (by simp) S (fun _ _ _ _ => trivial) (by omega)
  refine ⟨u, hu, huc, ?_⟩
  rw [PairwiseDistancesDistinct, distinctDistances, ← Sym2.card_image_offDiag,
    show distanceSet u = (u.offDiag.image (Function.uncurry Sym2.mk)).image (Sym2.lift ⟨dist, dist_comm⟩)
      by rw [distanceSet, image_image]; rfl, card_image_of_injOn]
  rintro _ h1 _ h2 h
  simp only [mem_coe, mem_image, mem_offDiag, Prod.exists, Function.uncurry] at h1 h2
  rcases h1 with ⟨a, b, ⟨ha, hb, e1⟩, rfl⟩; rcases h2 with ⟨c, g, ⟨hc, hg, e2⟩, rfl⟩
  exact hp a ha b hb c hc g hg e1 e2 h
