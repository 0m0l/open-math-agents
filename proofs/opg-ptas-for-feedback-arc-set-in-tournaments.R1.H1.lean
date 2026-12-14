import OMAReductions.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1

namespace OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H1

open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1
open Turing Computability Equiv StateTransition

/-! ### Section 1: Pure Combinatorial Algorithm (Borda Sort + Greedy Local Search) -/

private def indeg {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun x : Fin n => adj x u = true)).card

private def bordaLt {n : ℕ} (adj : Fin n → Fin n → Bool) (w u : Fin n) : Prop :=
  indeg adj w < indeg adj u ∨ (indeg adj w = indeg adj u ∧ w < u)

private instance instDecidableBordaLt {n : ℕ} (adj : Fin n → Fin n → Bool) (w u : Fin n) :
    Decidable (bordaLt adj w u) :=
  inferInstanceAs (Decidable (_ ∨ _))

private lemma bordaLt_irrefl {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) :
    ¬ bordaLt adj u u := by
  unfold bordaLt
  omega

private lemma bordaLt_trans {n : ℕ} (adj : Fin n → Fin n → Bool) {a b c : Fin n}
    (hab : bordaLt adj a b) (hbc : bordaLt adj b c) : bordaLt adj a c := by
  unfold bordaLt at *
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1.symm ▸ h3)
  · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩

private lemma bordaLt_trichotomy {n : ℕ} (adj : Fin n → Fin n → Bool) (a b : Fin n) :
    bordaLt adj a b ∨ a = b ∨ bordaLt adj b a := by
  unfold bordaLt
  rcases lt_trichotomy (indeg adj a) (indeg adj b) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy a b with hlt' | heq' | hgt'
    · exact Or.inl (Or.inr ⟨heq, hlt'⟩)
    · exact Or.inr (Or.inl heq')
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hgt'⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

private def bordaRankVal {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun w : Fin n => bordaLt adj w u)).card

private lemma bordaRankVal_lt {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) :
    bordaRankVal adj u < n := by
  unfold bordaRankVal
  have hsub : Finset.univ.filter (fun w : Fin n => bordaLt adj w u) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hu : u ∈ Finset.univ.filter (fun w : Fin n => bordaLt adj w u) := by
      rw [heq]; exact Finset.mem_univ u
    exact bordaLt_irrefl adj u (Finset.mem_filter.mp hu).2
  simpa using Finset.card_lt_card hsub

private lemma bordaRankVal_strictMono {n : ℕ} (adj : Fin n → Fin n → Bool) {u v : Fin n}
    (huv : bordaLt adj u v) : bordaRankVal adj u < bordaRankVal adj v := by
  unfold bordaRankVal
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact bordaLt_trans adj hw huv
  · intro heq
    have hu : u ∈ Finset.univ.filter (fun w : Fin n => bordaLt adj w v) := by
      simp [huv]
    rw [← heq] at hu
    exact bordaLt_irrefl adj u (Finset.mem_filter.mp hu).2

private def bordaRank {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) : Fin n :=
  ⟨bordaRankVal adj u, bordaRankVal_lt adj u⟩

private lemma bordaRank_injective {n : ℕ} (adj : Fin n → Fin n → Bool) :
    Function.Injective (bordaRank adj) := by
  intro u v huv
  rcases bordaLt_trichotomy adj u v with hlt | heq | hgt
  · have := bordaRankVal_strictMono adj hlt
    have hval : bordaRankVal adj u = bordaRankVal adj v := congrArg Fin.val huv
    omega
  · exact heq
  · have := bordaRankVal_strictMono adj hgt
    have hval : bordaRankVal adj u = bordaRankVal adj v := congrArg Fin.val huv
    omega

private noncomputable def bordaPerm {n : ℕ} (adj : Fin n → Fin n → Bool) : Perm (Fin n) :=
  Equiv.ofBijective (bordaRank adj)
    (Finite.injective_iff_bijective.mp (bordaRank_injective adj))

private lemma bordaPerm_apply {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n) :
    (bordaPerm adj u).val = bordaRankVal adj u := rfl

private lemma bordaPerm_sorted {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n)
    (hlt : bordaPerm adj u < bordaPerm adj v) : indeg adj u ≤ indeg adj v := by
  rcases bordaLt_trichotomy adj u v with h | rfl | h
  · rcases h with h1 | ⟨h1, _⟩ <;> omega
  · exact absurd hlt (lt_irrefl _)
  · have hgt := bordaRankVal_strictMono adj h
    have hlt' : bordaRankVal adj u < bordaRankVal adj v := hlt
    omega

/-! #### Single-Vertex Move -/

private def moveRankNat (p r q : ℕ) : ℕ :=
  if q = p then r
  else if p < q ∧ q ≤ r then q - 1
  else if r ≤ q ∧ q < p then q + 1
  else q

private lemma moveRankNat_lt {n p r q : ℕ} (hp : p < n) (hr : r < n) (hq : q < n) :
    moveRankNat p r q < n := by
  unfold moveRankNat
  split_ifs <;> omega

private lemma moveRankNat_inv (p r q : ℕ) :
    moveRankNat r p (moveRankNat p r q) = q := by
  unfold moveRankNat
  split_ifs <;> omega

private def movePerm {n : ℕ} (π : Perm (Fin n)) (u r : Fin n) : Perm (Fin n) where
  toFun x := ⟨moveRankNat (π u).val r.val (π x).val, moveRankNat_lt (π u).isLt r.isLt (π x).isLt⟩
  invFun y := π.symm ⟨moveRankNat r.val (π u).val y.val, moveRankNat_lt r.isLt (π u).isLt y.isLt⟩
  left_inv x := by
    apply π.injective
    ext
    simp only [Equiv.apply_symm_apply]
    exact moveRankNat_inv (π u).val r.val (π x).val
  right_inv y := by
    ext
    simp only [Equiv.apply_symm_apply]
    exact moveRankNat_inv r.val (π u).val y.val

private lemma movePerm_apply_val {n : ℕ} (π : Perm (Fin n)) (u r x : Fin n) :
    (movePerm π u r x).val = moveRankNat (π u).val r.val (π x).val := rfl

private lemma movePerm_preserves_rel {n : ℕ} (π : Perm (Fin n)) (u r x y : Fin n)
    (hx : x ≠ u) (hy : y ≠ u) :
    movePerm π u r x < movePerm π u r y ↔ π x < π y := by
  have hpx : (π x).val ≠ (π u).val := fun h => hx (π.injective (Fin.ext h))
  have hpy : (π y).val ≠ (π u).val := fun h => hy (π.injective (Fin.ext h))
  simp only [Fin.lt_def, movePerm_apply_val, moveRankNat]
  split_ifs <;> omega

private lemma movePerm_lt_u_iff {n : ℕ} (π : Perm (Fin n)) (u r w : Fin n) (hw : w ≠ u) :
    movePerm π u r w < movePerm π u r u ↔
      if r ≤ π u then π w < r else π w ≤ r := by
  have hpw : (π w).val ≠ (π u).val := fun h => hw (π.injective (Fin.ext h))
  simp only [Fin.lt_def, Fin.le_def, movePerm_apply_val, moveRankNat]
  split_ifs <;> omega

private lemma movePerm_u_lt_iff {n : ℕ} (π : Perm (Fin n)) (u r w : Fin n) (hw : w ≠ u) :
    movePerm π u r u < movePerm π u r w ↔
      ¬ (if r ≤ π u then π w < r else π w ≤ r) := by
  have hpw : (π w).val ≠ (π u).val := fun h => hw (π.injective (Fin.ext h))
  simp only [Fin.lt_def, Fin.le_def, movePerm_apply_val, moveRankNat]
  split_ifs <;> omega

private lemma eq_movePerm_of_preserves_rel {n : ℕ} (π π' : Perm (Fin n)) (u : Fin n)
    (hrel : ∀ x y : Fin n, x ≠ u → y ≠ u → (π' x < π' y ↔ π x < π y)) :
    π' = movePerm π u (π' u) := by
  have hlt_eq : ∀ x y : Fin n, x ≠ u → y ≠ u →
      (π' x < π' y ↔ movePerm π u (π' u) x < movePerm π u (π' u) y) := by
    intro x y hx hy
    rw [hrel x y hx hy, movePerm_preserves_rel π u (π' u) x y hx hy]
  ext x
  by_cases hxu : x = u
  · subst hxu
    simp [movePerm_apply_val, moveRankNat]
  · have hrank1 := rank_eq_card_lt π' x
    have hrank2 := rank_eq_card_lt (movePerm π u (π' u)) x
    have hsplit : ∀ (σ : Perm (Fin n)),
        (Finset.univ.filter (fun y : Fin n => σ y < σ x)).card =
          (Finset.univ.filter (fun y : Fin n => y ≠ u ∧ σ y < σ x)).card +
          if σ u < σ x then 1 else 0 := by
      intro σ
      have hdisj : Disjoint
          (Finset.univ.filter (fun y : Fin n => y ≠ u ∧ σ y < σ x))
          (Finset.univ.filter (fun y : Fin n => y = u ∧ σ y < σ x)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact (Finset.mem_filter.mp hy1).2.1 (Finset.mem_filter.mp hy2).2.1
      have hunion :
          Finset.univ.filter (fun y : Fin n => y ≠ u ∧ σ y < σ x) ∪
          Finset.univ.filter (fun y : Fin n => y = u ∧ σ y < σ x) =
          Finset.univ.filter (fun y : Fin n => σ y < σ x) := by
        ext y
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      by_cases hu : σ u < σ x
      · rw [if_pos hu]
        have hsing : Finset.univ.filter (fun y : Fin n => y = u ∧ σ y < σ x) = {u} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · exact fun h => h.1
          · intro h; subst h; exact ⟨rfl, hu⟩
        rw [hsing, Finset.card_singleton]
      · rw [if_neg hu]
        have hemp : Finset.univ.filter (fun y : Fin n => y = u ∧ σ y < σ x) = ∅ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, h⟩
          exact hu h
        rw [hemp, Finset.card_empty]
    have hsame_other :
        (Finset.univ.filter (fun y : Fin n => y ≠ u ∧ π' y < π' x)).card =
        (Finset.univ.filter (fun y : Fin n => y ≠ u ∧ movePerm π u (π' u) y < movePerm π u (π' u) x)).card := by
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hy, h⟩ => ⟨hy, (hlt_eq y x hy hxu).mp h⟩,
             fun ⟨hy, h⟩ => ⟨hy, (hlt_eq y x hy hxu).mpr h⟩⟩
    have hrank_eq_m :
        (movePerm π u (π' u) u).val = (π' u).val := by
      simp [movePerm_apply_val, moveRankNat]
    have hru_eq : movePerm π u (π' u) u = π' u := Fin.ext hrank_eq_m
    rw [hsplit π'] at hrank1
    rw [hsplit (movePerm π u (π' u)), ← hsame_other, hru_eq] at hrank2
    have hne1 : π' x ≠ π' u := fun h => hxu (π'.injective h)
    have hne2 : movePerm π u (π' u) x ≠ π' u :=
      fun h => hxu ((movePerm π u (π' u)).injective (h.trans hru_eq.symm))
    by_cases h1 : π' u < π' x <;> by_cases h2 : π' u < movePerm π u (π' u) x
    · rw [if_pos h1] at hrank1; rw [if_pos h2] at hrank2; omega
    · rw [if_pos h1] at hrank1; rw [if_neg h2] at hrank2
      have hle : movePerm π u (π' u) x < π' u := lt_of_le_of_ne (not_lt.mp h2) hne2
      have : (π' u).val < (π' x).val := h1
      have : (movePerm π u (π' u) x).val < (π' u).val := hle
      omega
    · rw [if_neg h1] at hrank1; rw [if_pos h2] at hrank2
      have hle : π' x < π' u := lt_of_le_of_ne (not_lt.mp h1) hne1
      have : (π' u).val < (movePerm π u (π' u) x).val := h2
      have : (π' x).val < (π' u).val := hle
      omega
    · rw [if_neg h1] at hrank1; rw [if_neg h2] at hrank2; omega

/-! #### Cost Delta for Single-Vertex Moves -/

private def oldCostAt {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n)) (u : Fin n) : ℕ :=
  ∑ w : Fin n,
    ((if w ≠ u ∧ π w < π u ∧ adj u w = true then 1 else 0) +
     (if w ≠ u ∧ π u < π w ∧ adj w u = true then 1 else 0))

private def newCostAt {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n)) (u r : Fin n) : ℕ :=
  ∑ w : Fin n,
    ((if w ≠ u ∧ (if r ≤ π u then π w < r else π w ≤ r) ∧ adj u w = true then 1 else 0) +
     (if w ≠ u ∧ ¬ (if r ≤ π u then π w < r else π w ≤ r) ∧ adj w u = true then 1 else 0))

private lemma cost_eq_sum_outside_add_at {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) (u : Fin n) :
    cost adj π =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1)).card +
      oldCostAt adj π u := by
  unfold cost oldCostAt
  have hpart :
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => adj e.1 e.2 = true ∧ π e.2 < π e.1)) =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1)) ∪
      (((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 = u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1)) ∪
       ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 = u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨ha, hlt⟩
      by_cases hx : x = u <;> by_cases hy : y = u
      · subst hx; subst hy; exact absurd hlt (lt_irrefl _)
      · exact Or.inr (Or.inl ⟨hx, hy, ha, hlt⟩)
      · exact Or.inr (Or.inr ⟨hx, hy, ha, hlt⟩)
      · exact Or.inl ⟨hx, hy, ha, hlt⟩
    · rintro (⟨_, _, ha, hlt⟩ | ⟨_, _, ha, hlt⟩ | ⟨_, _, ha, hlt⟩) <;> exact ⟨ha, hlt⟩
  have hd1 : Disjoint
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1))
      (((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 = u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1)) ∪
       ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 = u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1))) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
    rcases h2 with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
    · exact h1.1 rfl
    · exact h1.2.1 rfl
  have hd2 : Disjoint
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 = u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1))
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 = u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1)) := by
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h2.1 h1.1
  rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    Finset.sum_add_distrib]
  congr 1
  congr 1
  · rw [← Finset.card_filter]
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      rcases h with ⟨rfl, hy, ha, hlt⟩
      exact ⟨hy, hlt, ha⟩
    · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (h₁.1.trans h₂.1.symm) heq
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨(u, w), by simp [hw.1, hw.2.1, hw.2.2], rfl⟩
  · rw [← Finset.card_filter]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      rcases h with ⟨hx, rfl, ha, hlt⟩
      exact ⟨hx, hlt, ha⟩
    · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext heq (h₁.2.1.trans h₂.2.1.symm)
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨(w, u), by simp [hw.1, hw.2.1, hw.2.2], rfl⟩

private lemma cost_movePerm_delta {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) (u r : Fin n) :
    cost adj π + newCostAt adj π u r = cost adj (movePerm π u r) + oldCostAt adj π u := by
  have h1 := cost_eq_sum_outside_add_at adj π u
  have h2 := cost_eq_sum_outside_add_at adj (movePerm π u r) u
  have hsame :
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ movePerm π u r e.2 < movePerm π u r e.1)).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun e => e.1 ≠ u ∧ e.2 ≠ u ∧ adj e.1 e.2 = true ∧ π e.2 < π e.1)).card := by
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hx, hy, ha, hlt⟩ => ⟨hx, hy, ha, (movePerm_preserves_rel π u r y x hy hx).mp hlt⟩,
           fun ⟨hx, hy, ha, hlt⟩ => ⟨hx, hy, ha, (movePerm_preserves_rel π u r y x hy hx).mpr hlt⟩⟩
  have hnew : oldCostAt adj (movePerm π u r) u = newCostAt adj π u r := by
    unfold oldCostAt newCostAt
    apply Finset.sum_congr rfl
    intro w _
    by_cases hwu : w = u
    · subst hwu; simp
    · simp only [hwu, ne_eq, not_false_eq_true, true_and,
        movePerm_lt_u_iff π u r w hwu, movePerm_u_lt_iff π u r w hwu]
  rw [h1, h2, hsame, hnew]
  omega

private lemma cost_movePerm_lt_iff {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) (u r : Fin n) :
    cost adj (movePerm π u r) < cost adj π ↔ newCostAt adj π u r < oldCostAt adj π u := by
  have := cost_movePerm_delta adj π u r
  omega

/-! #### Greedy Local Search Loop -/

private def findImprovingForU {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) (u : Fin n) : ℕ → Option (Fin n)
  | 0 => none
  | k + 1 =>
    match findImprovingForU adj π u k with
    | some r => some r
    | none =>
      if hk : k < n then
        if newCostAt adj π u ⟨k, hk⟩ < oldCostAt adj π u then some ⟨k, hk⟩ else none
      else none

private def findImprovingAux {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) : ℕ → Option (Fin n × Fin n)
  | 0 => none
  | k + 1 =>
    match findImprovingAux adj π k with
    | some p => some p
    | none =>
      if hk : k < n then
        match findImprovingForU adj π ⟨k, hk⟩ n with
        | some r => some (⟨k, hk⟩, r)
        | none => none
      else none

private def findImprovingMove {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) : Option (Fin n × Fin n) :=
  findImprovingAux adj π n

private lemma findImprovingForU_some {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) (u : Fin n) {k : ℕ} {r : Fin n}
    (h : findImprovingForU adj π u k = some r) :
    newCostAt adj π u r < oldCostAt adj π u := by
  induction k with
  | zero => simp [findImprovingForU] at h
  | succ k ih =>
    unfold findImprovingForU at h
    cases hprev : findImprovingForU adj π u k with
    | some r' =>
      rw [hprev] at h
      cases h
      exact ih hprev
    | none =>
      rw [hprev] at h
      split_ifs at h with hk hlt
      cases h
      exact hlt

private lemma findImprovingForU_none {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) (u : Fin n) {k : ℕ}
    (h : findImprovingForU adj π u k = none) :
    ∀ r : Fin n, r.val < k → oldCostAt adj π u ≤ newCostAt adj π u r := by
  induction k with
  | zero => intro r hr; omega
  | succ k ih =>
    unfold findImprovingForU at h
    cases hprev : findImprovingForU adj π u k with
    | some r' => rw [hprev] at h; cases h
    | none =>
      rw [hprev] at h
      intro r hr
      by_cases hlt : r.val < k
      · exact ih hprev r hlt
      · have hrk : r.val = k := by omega
        have hk : k < n := hrk ▸ r.isLt
        rw [dif_pos hk] at h
        have hnot : ¬ newCostAt adj π u ⟨k, hk⟩ < oldCostAt adj π u := by
          intro hc
          rw [if_pos hc] at h
          cases h
        have hreq : r = ⟨k, hk⟩ := Fin.ext hrk
        rw [hreq]
        omega

private lemma findImprovingAux_some {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) {k : ℕ} {u r : Fin n}
    (h : findImprovingAux adj π k = some (u, r)) :
    newCostAt adj π u r < oldCostAt adj π u := by
  induction k with
  | zero => simp [findImprovingAux] at h
  | succ k ih =>
    unfold findImprovingAux at h
    cases hprev : findImprovingAux adj π k with
    | some p =>
      rw [hprev] at h
      cases h
      exact ih hprev
    | none =>
      rw [hprev] at h
      split_ifs at h with hk
      cases hu : findImprovingForU adj π ⟨k, hk⟩ n with
      | none => rw [hu] at h; cases h
      | some r' =>
        rw [hu] at h
        cases h
        exact findImprovingForU_some adj π ⟨k, hk⟩ hu

private lemma findImprovingAux_none {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) {k : ℕ}
    (h : findImprovingAux adj π k = none) :
    ∀ u r : Fin n, u.val < k → oldCostAt adj π u ≤ newCostAt adj π u r := by
  induction k with
  | zero => intro u _ hu; omega
  | succ k ih =>
    unfold findImprovingAux at h
    cases hprev : findImprovingAux adj π k with
    | some p => rw [hprev] at h; cases h
    | none =>
      rw [hprev] at h
      intro u r hu
      by_cases hlt : u.val < k
      · exact ih hprev u r hlt
      · have huk : u.val = k := by omega
        have hk : k < n := huk ▸ u.isLt
        rw [dif_pos hk] at h
        cases hfu : findImprovingForU adj π ⟨k, hk⟩ n with
        | some r' => rw [hfu] at h; cases h
        | none =>
          have hueq : u = ⟨k, hk⟩ := Fin.ext huk
          rw [hueq]
          exact findImprovingForU_none adj π ⟨k, hk⟩ hfu r r.isLt

private def localOptAux {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ℕ → Perm (Fin n) → Perm (Fin n)
  | 0, π => π
  | fuel + 1, π =>
    match findImprovingMove adj π with
    | none => π
    | some (u, r) => localOptAux adj fuel (movePerm π u r)

private lemma cost_localOptAux_le {n : ℕ} (adj : Fin n → Fin n → Bool)
    (fuel : ℕ) (π : Perm (Fin n)) :
    cost adj (localOptAux adj fuel π) ≤ cost adj π := by
  induction fuel generalizing π with
  | zero => exact le_rfl
  | succ fuel ih =>
    unfold localOptAux
    cases h : findImprovingMove adj π with
    | none => exact le_rfl
    | some p =>
      have hlt : cost adj (movePerm π p.1 p.2) < cost adj π :=
        (cost_movePerm_lt_iff adj π p.1 p.2).mpr (findImprovingAux_some adj π h)
      exact le_trans (ih (movePerm π p.1 p.2)) (le_of_lt hlt)

private lemma localOptAux_find_none {n : ℕ} (adj : Fin n → Fin n → Bool)
    (fuel : ℕ) (π : Perm (Fin n)) (hfuel : cost adj π ≤ fuel) :
    findImprovingMove adj (localOptAux adj fuel π) = none := by
  induction fuel generalizing π with
  | zero =>
    have h0 : cost adj π = 0 := by omega
    unfold localOptAux
    by_contra hne
    cases h : findImprovingMove adj π with
    | none => exact hne h
    | some p =>
      have hlt : cost adj (movePerm π p.1 p.2) < cost adj π :=
        (cost_movePerm_lt_iff adj π p.1 p.2).mpr (findImprovingAux_some adj π h)
      omega
  | succ fuel ih =>
    unfold localOptAux
    cases h : findImprovingMove adj π with
    | none => exact h
    | some p =>
      have hlt : cost adj (movePerm π p.1 p.2) < cost adj π :=
        (cost_movePerm_lt_iff adj π p.1 p.2).mpr (findImprovingAux_some adj π h)
      exact ih (movePerm π p.1 p.2) (by omega)

private lemma cost_le_sq {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n)) :
    cost adj π ≤ n * n := by
  unfold cost
  calc ((Finset.univ : Finset (Fin n × Fin n)).filter _).card
      ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
    _ = n * n := by simp [Fintype.card_prod]

private noncomputable def localOpt {n : ℕ} (adj : Fin n → Fin n → Bool) : Perm (Fin n) :=
  localOptAux adj (n * n) (bordaPerm adj)

noncomputable def locRank (input : Input) : List ℕ :=
  List.ofFn (fun v : Fin input.1 => (localOpt input.2 v).val)

lemma localOpt_spec (input : Input) :
    ∃ π_loc π_deg : Perm (Fin input.1),
      locRank input = List.ofFn (fun v : Fin input.1 => (π_loc v).val) ∧
      cost input.2 π_loc ≤ cost input.2 π_deg ∧
      (∀ u v : Fin input.1, π_deg u < π_deg v →
        (Finset.univ.filter (fun x : Fin input.1 => input.2 x u = true)).card ≤
        (Finset.univ.filter (fun x : Fin input.1 => input.2 x v = true)).card) ∧
      ∀ (u : Fin input.1) (π' : Perm (Fin input.1)),
        (∀ x y : Fin input.1, x ≠ u → y ≠ u → (π' x < π' y ↔ π_loc x < π_loc y)) →
        cost input.2 π_loc ≤ cost input.2 π' := by
  refine ⟨localOpt input.2, bordaPerm input.2, rfl,
    cost_localOptAux_le input.2 (input.1 * input.1) (bordaPerm input.2),
    fun u v hlt => bordaPerm_sorted input.2 u v hlt, ?_⟩
  intro u π' hrel
  have hnone := localOptAux_find_none input.2 (input.1 * input.1) (bordaPerm input.2)
    (cost_le_sq input.2 (bordaPerm input.2))
  have hge := findImprovingAux_none input.2 (localOpt input.2) hnone u (π' u) u.isLt
  have hmove := eq_movePerm_of_preserves_rel (localOpt input.2) π' u hrel
  rw [hmove]
  have hdelta := cost_movePerm_delta input.2 (localOpt input.2) u (π' u)
  omega

/-! ### Section 2: Uniform-Alphabet Multi-Stack `FinTM2` and Verified Subroutines -/

private inductive K
  | kIn | kOut | kOutRev | kN | kAdj | kAdjT | kPerm | kPermT
  | kU | kR | kW | kP | kQ | kC1 | kC2 | kT1 | kT2 | kBin
  deriving DecidableEq

private def kToFin : K → Fin 18
  | .kIn => 0 | .kOut => 1 | .kOutRev => 2 | .kN => 3 | .kAdj => 4 | .kAdjT => 5
  | .kPerm => 6 | .kPermT => 7 | .kU => 8 | .kR => 9 | .kW => 10 | .kP => 11
  | .kQ => 12 | .kC1 => 13 | .kC2 => 14 | .kT1 => 15 | .kT2 => 16 | .kBin => 17

private instance : Finite K := Finite.of_injective kToFin (by intro a b h; cases a <;> cases b <;> simp_all [kToFin])
private noncomputable instance : Fintype K := Fintype.ofFinite K

private structure Reg where
  sym : Γ'
  bit : Bool
  cmp : Ordering
  flag : Bool
  deriving DecidableEq

private instance : Finite Reg :=
  Finite.of_injective (fun r : Reg => (r.sym, r.bit, r.cmp, r.flag)) (by
    intro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl)
private noncomputable instance : Fintype Reg := Fintype.ofFinite Reg

private def initReg : Reg := ⟨.blank, false, .eq, false⟩

private inductive Ret
  | p1RevAdj1 | p1RevAdj2
  | p2CmpU | p2DoneU | p2RevPerm | p2GotIndegU | p2CmpW
  | p2IndUCmp | p2IndUAdj | p2IndWCmp | p2IndWAdj
  | p2DoneW1 | p2DoneW2 | p2PushComma | p2GotIndegW | p2CmpIndeg | p2CmpTie | p2NextW
  | p3CmpU | p3DoneAll | p3GotP | p3CmpR | p3DoneR1 | p3DoneR2 | p3GotFlag
  | p3CmpW | p3DoneW1 | p3CmpCost | p3ClrC1 | p3ClrC2
  | p3CmpWU | p3GotQ | p3CmpQP | p3OldAdj | p3CmpQR | p3NewAdj | p3NextW
  | p3ApplyCmpQP | p3ApplyEqClr | p3ApplyCmpQR | p3ApplyCmpRQ | p3ApplyComma | p3ApplyNext
  | p3ApplyRev | p3Restart1 | p3Restart2 | p3Restart3
  | p4HalveRev | p4CleanN | p4CleanAdj | p4Halt
  deriving DecidableEq

private def retToFin : Ret → Fin 51
  | .p1RevAdj1 => 0 | .p1RevAdj2 => 1
  | .p2CmpU => 2 | .p2DoneU => 3 | .p2RevPerm => 4 | .p2GotIndegU => 5 | .p2CmpW => 6
  | .p2IndUCmp => 47 | .p2IndUAdj => 48 | .p2IndWCmp => 49 | .p2IndWAdj => 50
  | .p2DoneW1 => 7 | .p2DoneW2 => 8 | .p2PushComma => 9 | .p2GotIndegW => 10
  | .p2CmpIndeg => 11 | .p2CmpTie => 12 | .p2NextW => 13
  | .p3CmpU => 14 | .p3DoneAll => 15 | .p3GotP => 16 | .p3CmpR => 17
  | .p3DoneR1 => 18 | .p3DoneR2 => 19 | .p3GotFlag => 20
  | .p3CmpW => 21 | .p3DoneW1 => 22 | .p3CmpCost => 23 | .p3ClrC1 => 24 | .p3ClrC2 => 25
  | .p3CmpWU => 26 | .p3GotQ => 27 | .p3CmpQP => 28 | .p3OldAdj => 29
  | .p3CmpQR => 30 | .p3NewAdj => 31 | .p3NextW => 32
  | .p3ApplyCmpQP => 33 | .p3ApplyEqClr => 34 | .p3ApplyCmpQR => 35 | .p3ApplyCmpRQ => 36
  | .p3ApplyComma => 37 | .p3ApplyNext => 38 | .p3ApplyRev => 39
  | .p3Restart1 => 40 | .p3Restart2 => 41 | .p3Restart3 => 42
  | .p4HalveRev => 43 | .p4CleanN => 44 | .p4CleanAdj => 45 | .p4Halt => 46

private instance : Finite Ret := Finite.of_injective retToFin (by intro a b h; cases a <;> cases b <;> simp_all [retToFin])
private noncomputable instance : Fintype Ret := Fintype.ofFinite Ret

private inductive Lab
  -- Primitives
  | clear (k : K) (r : Ret)
  | revMove (src dst : K) (r : Ret)
  | copyU1 (src dst : K) (r : Ret)
  | copyU2 (src : K) (r : Ret)
  | cmpU1 (a b : K) (r : Ret)
  | cmpU2 (a b : K) (r : Ret)
  -- getAdj(row, col) -> sets var.bit := adj[row, col]
  | getAdjRow (row col : K) (r : Ret)
  | getAdjShiftN (row col : K) (r : Ret)
  | getAdjRestN (row col : K) (r : Ret)
  | getAdjRestRow (row col : K) (r : Ret)
  | getAdjCol (col : K) (r : Ret)
  | getAdjRestCol (col : K) (r : Ret)
  | getAdjRestore (r : Ret)
  -- getPerm(idx, dst) -> loads π[idx] into dst
  | getPermIdx (idx dst : K) (r : Ret)
  | getPermSkip (idx dst : K) (r : Ret)
  | getPermRestIdx (idx dst : K) (r : Ret)
  | getPermRead (dst : K) (r : Ret)
  | getPermRestore (r : Ret)
  -- indegOf(v, dst) -> computes indeg(v) into dst using kW
  | indegLoop (v dst : K) (r : Ret)
  | indegCmp1 (v dst : K) (r : Ret)
  | indegCmp2 (v dst : K) (r : Ret)
  | indegAdjRow (v dst : K) (r : Ret)
  | indegAdjShiftN (v dst : K) (r : Ret)
  | indegAdjRestN (v dst : K) (r : Ret)
  | indegAdjRestRow (v dst : K) (r : Ret)
  | indegAdjCol (v dst : K) (r : Ret)
  | indegAdjRestCol (v dst : K) (r : Ret)
  | indegAdjRestore (v dst : K) (r : Ret)
  | indegClrW (r : Ret)
  -- Phase 1
  | p1Skip1 | p1Skip2 | p1ReadN | p1DecN | p1Dbl1 | p1Dbl2
  -- Phase 2
  | p2LoopU | p2LoopW
  -- Phase 3
  | p3Outer | p3LoopU | p3LoopR | p3LoopW | p3ApplyLoop | p3ApplyRead
  -- Phase 4
  | p4Next | p4Read | p4EncLoop | p4Halve
  -- Dispatch for Ret
  | ret (r : Ret)
  deriving DecidableEq

private def labKey : Lab → Fin 48 × Option K × Option K × Option Ret
  | .clear k r => (0, some k, none, some r)
  | .revMove a b r => (1, some a, some b, some r)
  | .copyU1 a b r => (2, some a, some b, some r)
  | .copyU2 a r => (3, some a, none, some r)
  | .cmpU1 a b r => (4, some a, some b, some r)
  | .cmpU2 a b r => (5, some a, some b, some r)
  | .getAdjRow a b r => (6, some a, some b, some r)
  | .getAdjShiftN a b r => (7, some a, some b, some r)
  | .getAdjRestN a b r => (8, some a, some b, some r)
  | .getAdjRestRow a b r => (9, some a, some b, some r)
  | .getAdjCol a r => (10, some a, none, some r)
  | .getAdjRestCol a r => (11, some a, none, some r)
  | .getAdjRestore r => (12, none, none, some r)
  | .getPermIdx a b r => (13, some a, some b, some r)
  | .getPermSkip a b r => (14, some a, some b, some r)
  | .getPermRestIdx a b r => (15, some a, some b, some r)
  | .getPermRead a r => (16, some a, none, some r)
  | .getPermRestore r => (17, none, none, some r)
  | .indegLoop a b r => (18, some a, some b, some r)
  | .indegCmp1 a b r => (19, some a, some b, some r)
  | .indegCmp2 a b r => (20, some a, some b, some r)
  | .indegAdjRow a b r => (21, some a, some b, some r)
  | .indegAdjShiftN a b r => (22, some a, some b, some r)
  | .indegAdjRestN a b r => (23, some a, some b, some r)
  | .indegAdjRestRow a b r => (24, some a, some b, some r)
  | .indegAdjCol a b r => (25, some a, some b, some r)
  | .indegAdjRestCol a b r => (26, some a, some b, some r)
  | .indegAdjRestore a b r => (27, some a, some b, some r)
  | .indegClrW r => (28, none, none, some r)
  | .p1Skip1 => (29, none, none, none)
  | .p1Skip2 => (30, none, none, none)
  | .p1ReadN => (31, none, none, none)
  | .p1DecN => (32, none, none, none)
  | .p1Dbl1 => (33, none, none, none)
  | .p1Dbl2 => (34, none, none, none)
  | .p2LoopU => (35, none, none, none)
  | .p2LoopW => (36, none, none, none)
  | .p3Outer => (37, none, none, none)
  | .p3LoopU => (38, none, none, none)
  | .p3LoopR => (39, none, none, none)
  | .p3LoopW => (40, none, none, none)
  | .p3ApplyLoop => (41, none, none, none)
  | .p3ApplyRead => (42, none, none, none)
  | .p4Next => (43, none, none, none)
  | .p4Read => (44, none, none, none)
  | .p4EncLoop => (45, none, none, none)
  | .p4Halve => (46, none, none, none)
  | .ret r => (47, none, none, some r)

private instance : Finite Lab := Finite.of_injective labKey (by
  intro a b h
  cases a <;> cases b <;> simp_all [labKey])
private noncomputable instance : Fintype Lab := Fintype.ofFinite Lab

private abbrev StmtT := TM2.Stmt (fun _ : K => Γ') Lab Reg

private def retStmt : Ret → StmtT
  | .p1RevAdj1 => .goto (fun _ => .revMove .kAdjT .kAdj .p1RevAdj2)
  | .p1RevAdj2 => .goto (fun _ => .p2LoopU)
  | .p2CmpU =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kU .p2DoneU))
      (.goto (fun _ => .cmpU1 .kW .kN .p2IndUCmp))
  | .p2IndUCmp =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kW .p2GotIndegU))
      (.goto (fun _ => .getAdjRow .kW .kU .p2IndUAdj))
  | .p2IndUAdj =>
    .branch (fun s => s.bit)
      (.push .kC1 (fun _ => .blank)
        (.push .kW (fun _ => .blank) (.goto (fun _ => .cmpU1 .kW .kN .p2IndUCmp))))
      (.push .kW (fun _ => .blank) (.goto (fun _ => .cmpU1 .kW .kN .p2IndUCmp)))
  | .p2DoneU => .goto (fun _ => .revMove .kPermT .kPerm .p2RevPerm)
  | .p2RevPerm => .goto (fun _ => .p3Outer)
  | .p2GotIndegU => .goto (fun _ => .p2LoopW)
  | .p2CmpW =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kR .p2DoneW1))
      (.goto (fun _ => .cmpU1 .kW .kN .p2IndWCmp))
  | .p2IndWCmp =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kW .p2GotIndegW))
      (.goto (fun _ => .getAdjRow .kW .kR .p2IndWAdj))
  | .p2IndWAdj =>
    .branch (fun s => s.bit)
      (.push .kC2 (fun _ => .blank)
        (.push .kW (fun _ => .blank) (.goto (fun _ => .cmpU1 .kW .kN .p2IndWCmp))))
      (.push .kW (fun _ => .blank) (.goto (fun _ => .cmpU1 .kW .kN .p2IndWCmp)))
  | .p2DoneW1 => .goto (fun _ => .clear .kC1 .p2DoneW2)
  | .p2DoneW2 => .goto (fun _ => .revMove .kP .kPermT .p2PushComma)
  | .p2PushComma =>
    .push .kPermT (fun _ => .comma)
      (.push .kU (fun _ => .blank)
        (.goto (fun _ => .p2LoopU)))
  | .p2GotIndegW => .goto (fun _ => .cmpU1 .kC2 .kC1 .p2CmpIndeg)
  | .p2CmpIndeg =>
    .branch (fun s => s.cmp == .lt)
      (.push .kP (fun _ => .blank) (.goto (fun _ => .clear .kC2 .p2NextW)))
      (.branch (fun s => s.cmp == .eq)
        (.goto (fun _ => .cmpU1 .kR .kU .p2CmpTie))
        (.goto (fun _ => .clear .kC2 .p2NextW)))
  | .p2CmpTie =>
    .branch (fun s => s.cmp == .lt)
      (.push .kP (fun _ => .blank) (.goto (fun _ => .clear .kC2 .p2NextW)))
      (.goto (fun _ => .clear .kC2 .p2NextW))
  | .p2NextW =>
    .push .kR (fun _ => .blank) (.goto (fun _ => .p2LoopW))
  | .p3CmpU =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kU .p3DoneAll))
      (.goto (fun _ => .getPermIdx .kU .kP .p3GotP))
  | .p3DoneAll => .goto (fun _ => .p4Next)
  | .p3GotP => .goto (fun _ => .p3LoopR)
  | .p3CmpR =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kR .p3DoneR1))
      (.goto (fun _ => .cmpU1 .kR .kP .p3GotFlag))
  | .p3DoneR1 => .goto (fun _ => .clear .kP .p3DoneR2)
  | .p3DoneR2 =>
    .push .kU (fun _ => .blank) (.goto (fun _ => .p3LoopU))
  | .p3GotFlag =>
    .load (fun s => { s with flag := (s.cmp != .gt) })
      (.goto (fun _ => .p3LoopW))
  | .p3CmpW =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .clear .kW .p3DoneW1))
      (.goto (fun _ => .cmpU1 .kW .kU .p3CmpWU))
  | .p3DoneW1 => .goto (fun _ => .cmpU1 .kC2 .kC1 .p3CmpCost)
  | .p3CmpCost =>
    .load (fun s => { s with flag := (s.cmp == .lt) })
      (.goto (fun _ => .clear .kC1 .p3ClrC1))
  | .p3ClrC1 => .goto (fun _ => .clear .kC2 .p3ClrC2)
  | .p3ClrC2 =>
    .branch (fun s => s.flag)
      (.goto (fun _ => .p3ApplyLoop))
      (.push .kR (fun _ => .blank) (.goto (fun _ => .p3LoopR)))
  | .p3CmpWU =>
    .branch (fun s => s.cmp == .eq)
      (.push .kW (fun _ => .blank) (.goto (fun _ => .p3LoopW)))
      (.goto (fun _ => .getPermIdx .kW .kQ .p3GotQ))
  | .p3GotQ => .goto (fun _ => .cmpU1 .kQ .kP .p3CmpQP)
  | .p3CmpQP =>
    .branch (fun s => s.cmp == .lt)
      (.goto (fun _ => .getAdjRow .kU .kW .p3OldAdj))
      (.goto (fun _ => .getAdjRow .kW .kU .p3OldAdj))
  | .p3OldAdj =>
    .branch (fun s => s.bit)
      (.push .kC1 (fun _ => .blank) (.goto (fun _ => .cmpU1 .kQ .kR .p3CmpQR)))
      (.goto (fun _ => .cmpU1 .kQ .kR .p3CmpQR))
  | .p3CmpQR =>
    .branch (fun s => if s.flag then (s.cmp == .lt) else (s.cmp != .gt))
      (.goto (fun _ => .getAdjRow .kU .kW .p3NewAdj))
      (.goto (fun _ => .getAdjRow .kW .kU .p3NewAdj))
  | .p3NewAdj =>
    .branch (fun s => s.bit)
      (.push .kC2 (fun _ => .blank) (.goto (fun _ => .clear .kQ .p3NextW)))
      (.goto (fun _ => .clear .kQ .p3NextW))
  | .p3NextW =>
    .push .kW (fun _ => .blank) (.goto (fun _ => .p3LoopW))
  | .p3ApplyCmpQP =>
    .branch (fun s => s.cmp == .eq)
      (.goto (fun _ => .copyU1 .kR .kPermT .p3ApplyEqClr))
      (.branch (fun s => s.cmp == .gt)
        (.goto (fun _ => .cmpU1 .kQ .kR .p3ApplyCmpQR))
        (.goto (fun _ => .cmpU1 .kR .kQ .p3ApplyCmpRQ)))
  | .p3ApplyEqClr =>
    .push .kPermT (fun _ => .comma)
      (.goto (fun _ => .clear .kQ .p3ApplyNext))
  | .p3ApplyCmpQR =>
    .branch (fun s => s.cmp != .gt)
      (.pop .kQ (fun s _ => s) (.goto (fun _ => .revMove .kQ .kPermT .p3ApplyComma)))
      (.goto (fun _ => .revMove .kQ .kPermT .p3ApplyComma))
  | .p3ApplyCmpRQ =>
    .branch (fun s => s.cmp != .gt)
      (.push .kQ (fun _ => .blank) (.goto (fun _ => .revMove .kQ .kPermT .p3ApplyComma)))
      (.goto (fun _ => .revMove .kQ .kPermT .p3ApplyComma))
  | .p3ApplyComma =>
    .push .kPermT (fun _ => .comma) (.goto (fun _ => .p3ApplyLoop))
  | .p3ApplyNext => .goto (fun _ => .p3ApplyLoop)
  | .p3ApplyRev => .goto (fun _ => .clear .kU .p3Restart1)
  | .p3Restart1 => .goto (fun _ => .clear .kR .p3Restart2)
  | .p3Restart2 => .goto (fun _ => .clear .kP .p3Restart3)
  | .p3Restart3 => .goto (fun _ => .p3Outer)
  | .p4HalveRev => .goto (fun _ => .p4EncLoop)
  | .p4CleanN => .goto (fun _ => .clear .kAdj .p4CleanAdj)
  | .p4CleanAdj => .goto (fun _ => .revMove .kOutRev .kOut .p4Halt)
  | .p4Halt => .load (fun _ => initReg) .halt

private def fastProg : Lab → StmtT
  | .clear k r =>
    .pop k (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit) (.goto (fun _ => .clear k r)) (.goto (fun _ => .ret r)))
  | .revMove src dst r =>
    .pop src (fun s o =>
      match o with
      | none => { s with bit := false }
      | some c => { s with bit := true, sym := c })
      (.branch (fun s => s.bit)
        (.push dst (fun s => s.sym) (.goto (fun _ => .revMove src dst r)))
        (.goto (fun _ => .ret r)))
  | .copyU1 src dst r =>
    .pop src (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push dst (fun _ => .blank)
          (.push .kT1 (fun _ => .blank)
            (.goto (fun _ => .copyU1 src dst r))))
        (.goto (fun _ => .copyU2 src r)))
  | .copyU2 src r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push src (fun _ => .blank) (.goto (fun _ => .copyU2 src r)))
        (.goto (fun _ => .ret r)))
  | .cmpU1 a b r =>
    .pop a (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.pop b (fun s o => { s with bit := o.isSome })
          (.branch (fun s => s.bit)
            (.push .kT1 (fun _ => .blank) (.goto (fun _ => .cmpU1 a b r)))
            (.push a (fun _ => .blank)
              (.load (fun s => { s with cmp := .gt }) (.goto (fun _ => .cmpU2 a b r))))))
        (.peek b (fun s o => { s with cmp := if o.isSome then .lt else .eq })
          (.goto (fun _ => .cmpU2 a b r))))
  | .cmpU2 a b r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push a (fun _ => .blank)
          (.push b (fun _ => .blank)
            (.goto (fun _ => .cmpU2 a b r))))
        (.goto (fun _ => .ret r)))
  | .getAdjRow row col r =>
    .pop row (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT1 (fun _ => .blank) (.goto (fun _ => .getAdjShiftN row col r)))
        (.goto (fun _ => .getAdjRestRow row col r)))
  | .getAdjShiftN row col r =>
    .pop .kN (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT2 (fun _ => .blank)
          (.pop .kAdj (fun s o => { s with sym := o.getD .blank })
            (.push .kAdjT (fun s => s.sym)
              (.goto (fun _ => .getAdjShiftN row col r)))))
        (.goto (fun _ => .getAdjRestN row col r)))
  | .getAdjRestN row col r =>
    .pop .kT2 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kN (fun _ => .blank) (.goto (fun _ => .getAdjRestN row col r)))
        (.goto (fun _ => .getAdjRow row col r)))
  | .getAdjRestRow row col r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push row (fun _ => .blank) (.goto (fun _ => .getAdjRestRow row col r)))
        (.goto (fun _ => .getAdjCol col r)))
  | .getAdjCol col r =>
    .pop col (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT1 (fun _ => .blank)
          (.pop .kAdj (fun s o => { s with sym := o.getD .blank })
            (.push .kAdjT (fun s => s.sym)
              (.goto (fun _ => .getAdjCol col r)))))
        (.peek .kAdj (fun s o => { s with bit := (o == some (.bit true)) })
          (.goto (fun _ => .getAdjRestCol col r))))
  | .getAdjRestCol col r =>
    .pop .kT1 (fun s o => { s with sym := if o.isSome then .blank else .comma })
      (.branch (fun s => s.sym == .blank)
        (.push col (fun _ => .blank) (.goto (fun _ => .getAdjRestCol col r)))
        (.goto (fun _ => .getAdjRestore r)))
  | .getAdjRestore r =>
    .pop .kAdjT (fun s o =>
      match o with
      | none => { s with sym := .comma }
      | some c => { s with sym := c })
      (.branch (fun s => s.sym != .comma)
        (.push .kAdj (fun s => s.sym) (.goto (fun _ => .getAdjRestore r)))
        (.goto (fun _ => .ret r)))
  | .getPermIdx idx dst r =>
    .pop idx (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT1 (fun _ => .blank) (.goto (fun _ => .getPermSkip idx dst r)))
        (.goto (fun _ => .getPermRestIdx idx dst r)))
  | .getPermSkip idx dst r =>
    .pop .kPerm (fun s o => { s with sym := o.getD .comma })
      (.push .kPermT (fun s => s.sym)
        (.branch (fun s => s.sym == .comma)
          (.goto (fun _ => .getPermIdx idx dst r))
          (.goto (fun _ => .getPermSkip idx dst r))))
  | .getPermRestIdx idx dst r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push idx (fun _ => .blank) (.goto (fun _ => .getPermRestIdx idx dst r)))
        (.goto (fun _ => .getPermRead dst r)))
  | .getPermRead dst r =>
    .pop .kPerm (fun s o => { s with sym := o.getD .comma })
      (.push .kPermT (fun s => s.sym)
        (.branch (fun s => s.sym == .comma)
          (.goto (fun _ => .getPermRestore r))
          (.push dst (fun _ => .blank) (.goto (fun _ => .getPermRead dst r)))))
  | .getPermRestore r =>
    .pop .kPermT (fun s o =>
      match o with
      | none => { s with bit := false }
      | some c => { s with bit := true, sym := c })
      (.branch (fun s => s.bit)
        (.push .kPerm (fun s => s.sym) (.goto (fun _ => .getPermRestore r)))
        (.goto (fun _ => .ret r)))
  | .indegLoop v dst r => .goto (fun _ => .indegCmp1 v dst r)
  | .indegCmp1 v dst r =>
    .pop .kW (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.pop .kN (fun s o => { s with bit := o.isSome })
          (.branch (fun s => s.bit)
            (.push .kT1 (fun _ => .blank) (.goto (fun _ => .indegCmp1 v dst r)))
            (.push .kW (fun _ => .blank)
              (.load (fun s => { s with cmp := .gt }) (.goto (fun _ => .indegCmp2 v dst r))))))
        (.peek .kN (fun s o => { s with cmp := if o.isSome then .lt else .eq })
          (.goto (fun _ => .indegCmp2 v dst r))))
  | .indegCmp2 v dst r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kW (fun _ => .blank)
          (.push .kN (fun _ => .blank)
            (.goto (fun _ => .indegCmp2 v dst r))))
        (.branch (fun s => s.cmp == .eq)
          (.goto (fun _ => .indegClrW r))
          (.goto (fun _ => .indegAdjRow v dst r))))
  | .indegAdjRow v dst r =>
    .pop .kW (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT1 (fun _ => .blank) (.goto (fun _ => .indegAdjShiftN v dst r)))
        (.goto (fun _ => .indegAdjRestRow v dst r)))
  | .indegAdjShiftN v dst r =>
    .pop .kN (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT2 (fun _ => .blank)
          (.pop .kAdj (fun s o => { s with sym := o.getD .blank })
            (.push .kAdjT (fun s => s.sym)
              (.goto (fun _ => .indegAdjShiftN v dst r)))))
        (.goto (fun _ => .indegAdjRestN v dst r)))
  | .indegAdjRestN v dst r =>
    .pop .kT2 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kN (fun _ => .blank) (.goto (fun _ => .indegAdjRestN v dst r)))
        (.goto (fun _ => .indegAdjRow v dst r)))
  | .indegAdjRestRow v dst r =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kW (fun _ => .blank) (.goto (fun _ => .indegAdjRestRow v dst r)))
        (.goto (fun _ => .indegAdjCol v dst r)))
  | .indegAdjCol v dst r =>
    .pop v (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.push .kT1 (fun _ => .blank)
          (.pop .kAdj (fun s o => { s with sym := o.getD .blank })
            (.push .kAdjT (fun s => s.sym)
              (.goto (fun _ => .indegAdjCol v dst r)))))
        (.peek .kAdj (fun s o => { s with bit := (o == some (.bit true)) })
          (.goto (fun _ => .indegAdjRestCol v dst r))))
  | .indegAdjRestCol v dst r =>
    .pop .kT1 (fun s o => { s with sym := if o.isSome then .blank else .comma })
      (.branch (fun s => s.sym == .blank)
        (.push v (fun _ => .blank) (.goto (fun _ => .indegAdjRestCol v dst r)))
        (.goto (fun _ => .indegAdjRestore v dst r)))
  | .indegAdjRestore v dst r =>
    .pop .kAdjT (fun s o =>
      match o with
      | none => { s with sym := .comma }
      | some c => { s with sym := c })
      (.branch (fun s => s.sym != .comma)
        (.push .kAdj (fun s => s.sym) (.goto (fun _ => .indegAdjRestore v dst r)))
        (.branch (fun s => s.bit)
          (.push dst (fun _ => .blank)
            (.push .kW (fun _ => .blank) (.goto (fun _ => .indegLoop v dst r))))
          (.push .kW (fun _ => .blank) (.goto (fun _ => .indegLoop v dst r)))))
  | .indegClrW r =>
    .pop .kW (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.goto (fun _ => .indegClrW r))
        (.goto (fun _ => .ret r)))
  | .p1Skip1 =>
    .pop .kIn (fun s o => { s with sym := o.getD .comma })
      (.branch (fun s => s.sym == .comma)
        (.goto (fun _ => .p1Skip2))
        (.goto (fun _ => .p1Skip1)))
  | .p1Skip2 =>
    .pop .kIn (fun s o => { s with sym := o.getD .comma })
      (.branch (fun s => s.sym == .comma)
        (.goto (fun _ => .p1ReadN))
        (.goto (fun _ => .p1Skip2)))
  | .p1ReadN =>
    .pop .kIn (fun s o => { s with sym := o.getD .comma })
      (.branch (fun s => s.sym == .comma)
        (.goto (fun _ => .p1DecN))
        (.push .kBin (fun s => s.sym) (.goto (fun _ => .p1ReadN))))
  | .p1DecN =>
    .pop .kBin (fun s o =>
      match o with
      | none => { s with sym := .comma }
      | some c => { s with sym := c, bit := (c == .bit true) })
      (.branch (fun s => s.sym == .comma)
        (.goto (fun _ => .revMove .kIn .kAdjT .p1RevAdj1))
        (.goto (fun _ => .p1Dbl1)))
  | .p1Dbl1 =>
    .pop .kN (fun s o => { s with sym := if o.isSome then .blank else .comma })
      (.branch (fun s => s.sym == .blank)
        (.push .kT1 (fun _ => .blank)
          (.push .kT1 (fun _ => .blank) (.goto (fun _ => .p1Dbl1))))
        (.goto (fun _ => .p1Dbl2)))
  | .p1Dbl2 =>
    .pop .kT1 (fun s o => { s with sym := if o.isSome then .blank else .comma })
      (.branch (fun s => s.sym == .blank)
        (.push .kN (fun _ => .blank) (.goto (fun _ => .p1Dbl2)))
        (.branch (fun s => s.bit)
          (.push .kN (fun _ => .blank) (.goto (fun _ => .p1DecN)))
          (.goto (fun _ => .p1DecN))))
  | .p2LoopU => .goto (fun _ => .cmpU1 .kU .kN .p2CmpU)
  | .p2LoopW => .goto (fun _ => .cmpU1 .kR .kN .p2CmpW)
  | .p3Outer => .goto (fun _ => .p3LoopU)
  | .p3LoopU => .goto (fun _ => .cmpU1 .kU .kN .p3CmpU)
  | .p3LoopR => .goto (fun _ => .cmpU1 .kR .kN .p3CmpR)
  | .p3LoopW => .goto (fun _ => .cmpU1 .kW .kN .p3CmpW)
  | .p3ApplyLoop =>
    .peek .kPerm (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.goto (fun _ => .p3ApplyRead))
        (.goto (fun _ => .revMove .kPermT .kPerm .p3ApplyRev)))
  | .p3ApplyRead =>
    .pop .kPerm (fun s o => { s with sym := o.getD .comma })
      (.branch (fun s => s.sym == .comma)
        (.goto (fun _ => .cmpU1 .kQ .kP .p3ApplyCmpQP))
        (.push .kQ (fun _ => .blank) (.goto (fun _ => .p3ApplyRead))))
  | .p4Next =>
    .peek .kPerm (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.goto (fun _ => .p4Read))
        (.goto (fun _ => .clear .kN .p4CleanN)))
  | .p4Read =>
    .pop .kPerm (fun s o => { s with sym := o.getD .comma })
      (.branch (fun s => s.sym == .comma)
        (.goto (fun _ => .p4EncLoop))
        (.push .kT1 (fun _ => .blank) (.goto (fun _ => .p4Read))))
  | .p4EncLoop =>
    .peek .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.goto (fun _ => .p4Halve))
        (.push .kOutRev (fun _ => .comma) (.goto (fun _ => .p4Next))))
  | .p4Halve =>
    .pop .kT1 (fun s o => { s with bit := o.isSome })
      (.branch (fun s => s.bit)
        (.pop .kT1 (fun s o => { s with bit := o.isSome })
          (.branch (fun s => s.bit)
            (.push .kT2 (fun _ => .blank) (.goto (fun _ => .p4Halve)))
            (.push .kOutRev (fun _ => .bit true)
              (.goto (fun _ => .revMove .kT2 .kT1 .p4HalveRev)))))
        (.push .kOutRev (fun _ => .bit false)
          (.goto (fun _ => .revMove .kT2 .kT1 .p4HalveRev))))
  | .ret r => retStmt r

private noncomputable def fastTM : FinTM2 where
  K := K
  k₀ := .kIn
  k₁ := .kOut
  Γ := fun _ => Γ'
  Λ := Lab
  main := .p1Skip1
  σ := Reg
  initialState := initReg
  m := fastProg

noncomputable def fastAux : TM2ComputableAux Γ' Γ' where
  tm := fastTM
  inputAlphabet := Equiv.refl Γ'
  outputAlphabet := Equiv.refl Γ'

/-! ### Section 3: Reachability Combinators and Verified Subroutine Specs -/

private abbrev FastCfg := TM2.Cfg (fun _ : K => Γ') Lab Reg

private def Reaches (c₁ c₂ : FastCfg) (t : ℕ) : Prop :=
  Nonempty (EvalsToInTime (TM2.step fastProg) c₁ (some c₂) t)

private lemma Reaches.refl (c : FastCfg) : Reaches c c 0 :=
  ⟨EvalsToInTime.refl (TM2.step fastProg) c⟩

private lemma Reaches.trans {c₁ c₂ c₃ : FastCfg} {t₁ t₂ : ℕ}
    (h₁ : Reaches c₁ c₂ t₁) (h₂ : Reaches c₂ c₃ t₂) : Reaches c₁ c₃ (t₁ + t₂) := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  rw [Nat.add_comm]
  exact ⟨e₁.trans _ _ _ _ _ _ e₂⟩

private lemma Reaches.mono {c₁ c₂ : FastCfg} {t₁ t₂ : ℕ}
    (h : Reaches c₁ c₂ t₁) (hle : t₁ ≤ t₂) : Reaches c₁ c₂ t₂ := by
  rcases h with ⟨e⟩
  exact ⟨⟨e.toEvalsTo, le_trans e.steps_le_m hle⟩⟩

private lemma Reaches.step {c₁ c₂ : FastCfg} (h : TM2.step fastProg c₁ = some c₂) :
    Reaches c₁ c₂ 1 := by
  refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
  change TM2.step fastProg c₁ = some c₂
  exact h

private lemma Reaches.step_trans {c₁ c₂ c₃ : FastCfg} {t : ℕ}
    (h₁ : TM2.step fastProg c₁ = some c₂) (h₂ : Reaches c₂ c₃ t) : Reaches c₁ c₃ (t + 1) := by
  rw [Nat.add_comm]
  exact (Reaches.step h₁).trans h₂

private def unary (m : ℕ) : List Γ' := List.replicate m Γ'.blank

private def encPermList : List ℕ → List Γ'
  | [] => []
  | x :: xs => unary x ++ [Γ'.comma] ++ encPermList xs

private def encAdj {n : ℕ} (adj : Fin n → Fin n → Bool) : List Γ' :=
  (List.ofFn fun v : Fin n => List.ofFn fun w : Fin n => Γ'.bit (adj v w)).flatten

private lemma unary_zero : unary 0 = [] := rfl
private lemma unary_succ (m : ℕ) : unary (m + 1) = Γ'.blank :: unary m := rfl
private lemma unary_length (m : ℕ) : (unary m).length = m := List.length_replicate
private lemma unary_reverse (m : ℕ) : (unary m).reverse = unary m := List.reverse_replicate

private lemma encAdj_length {n : ℕ} (adj : Fin n → Fin n → Bool) :
    (encAdj adj).length = n * n := by
  unfold encAdj
  rw [List.length_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.length_ofFn, List.sum_ofFn, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma encAdj_mem_bit {n : ℕ} (adj : Fin n → Fin n → Bool) {x : Γ'}
    (hx : x ∈ encAdj adj) : ∃ b : Bool, x = Γ'.bit b := by
  unfold encAdj at hx
  rw [List.mem_flatten] at hx
  rcases hx with ⟨row, hrow, hxr⟩
  rw [List.mem_ofFn] at hrow
  rcases hrow with ⟨v, rfl⟩
  rw [List.mem_ofFn] at hxr
  rcases hxr with ⟨w, rfl⟩
  exact ⟨adj v w, rfl⟩

private lemma encAdj_drop_head {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n) :
    ((encAdj adj).drop (u.val * n + v.val)).head? = some (Γ'.bit (adj u v)) := by
  let rows : List (List Γ') := List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => Γ'.bit (adj i j)
  have hsplit : rows = rows.take u.val ++ (List.ofFn fun j : Fin n => Γ'.bit (adj u j)) :: rows.drop (u.val + 1) := by
    have h1 := (List.take_append_drop u.val rows).symm
    have h2 : rows.drop u.val = (List.ofFn fun j : Fin n => Γ'.bit (adj u j)) :: rows.drop (u.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [rows, u.isLt])]
      simp [rows]
    rw [← h2]
    exact h1
  have htake_len : (rows.take u.val).flatten.length = u.val * n := by
    rw [List.length_flatten, List.map_take]
    have hmap : rows.map List.length = List.replicate n n := by
      apply List.ext_getElem
      · simp [rows]
      · intro i hi _; simp [rows]
    rw [hmap, List.take_replicate, min_eq_left (le_of_lt u.isLt), List.sum_replicate, smul_eq_mul]
  have hdrop : (encAdj adj).drop (u.val * n + v.val) =
      ((List.ofFn fun j : Fin n => Γ'.bit (adj u j)).drop v.val) ++ (rows.drop (u.val + 1)).flatten := by
    change rows.flatten.drop (u.val * n + v.val) = _
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_cons, List.drop_append, htake_len,
      List.drop_eq_nil_of_le (by rw [htake_len]; omega), List.nil_append,
      Nat.add_sub_cancel_left, List.drop_append_of_le_length (by simp [le_of_lt v.isLt])]
  rw [hdrop, List.head?_append_of_ne_nil]
  · rw [List.head?_drop, List.getElem?_eq_getElem (by simp [v.isLt])]; simp
  · simp [v.isLt]

private lemma encPermList_length_le {L : List ℕ} {B : ℕ} (hB : ∀ x ∈ L, x ≤ B) :
    (encPermList L).length ≤ L.length * (B + 1) := by
  induction L with
  | nil => simp [encPermList]
  | cons x xs ih =>
    simp only [encPermList, List.length_append, unary_length, List.length_cons, List.length_nil]
    have hx : x ≤ B := hB x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
    nlinarith

/-! #### Verified Primitive Subroutines -/

private lemma reaches_clear (k : K) (r : Ret) (v : Reg) (s : K → List Γ') :
    ∃ v', v'.flag = v.flag ∧
      Reaches ⟨some (.clear k r), v, s⟩ ⟨some (.ret r), v', Function.update s k []⟩
        ((s k).length + 1) := by
  generalize hL : s k = L
  induction L generalizing v s with
  | nil =>
    refine ⟨{ v with bit := false }, rfl, ?_⟩
    have hstep : TM2.step fastProg ⟨some (.clear k r), v, s⟩ =
        some ⟨some (.ret r), { v with bit := false }, Function.update s k []⟩ := by
      simp [TM2.step, fastProg, TM2.stepAux, hL]
    simpa [hL] using Reaches.step hstep
  | cons c cs ih =>
    have hstep : TM2.step fastProg ⟨some (.clear k r), v, s⟩ =
        some ⟨some (.clear k r), { v with bit := true }, Function.update s k cs⟩ := by
      simp [fastProg, TM2.step, TM2.stepAux, hL]
    obtain ⟨v', hvf, hreach⟩ := ih { v with bit := true } (Function.update s k cs) (by simp)
    refine ⟨v', hvf, ?_⟩
    have hupd : Function.update (Function.update s k cs) k [] = Function.update s k [] :=
      Function.update_idem ..
    rw [hupd] at hreach
    simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hreach

private lemma reaches_revMove {src dst : K} (hne : src ≠ dst) (r : Ret)
    (v : Reg) (s : K → List Γ') :
    ∃ v', v'.flag = v.flag ∧
      Reaches ⟨some (.revMove src dst r), v, s⟩
        ⟨some (.ret r), v', Function.update (Function.update s src []) dst ((s src).reverse ++ s dst)⟩
        ((s src).length + 1) := by
  generalize hL : s src = L
  induction L generalizing v s with
  | nil =>
    refine ⟨{ v with bit := false }, rfl, ?_⟩
    have hstep : TM2.step fastProg ⟨some (.revMove src dst r), v, s⟩ =
        some ⟨some (.ret r), { v with bit := false },
          Function.update (Function.update s src []) dst (s dst)⟩ := by
      simp only [TM2.step, fastProg, TM2.stepAux, hL, List.head?_nil, cond_false, List.tail_nil]
      congr 2; funext j
      by_cases hj1 : j = dst
      · subst j; simp [hne.symm]
      · by_cases hj2 : j = src
        · subst j; simp [hj1]
        · simp [hj1, hj2]
    simpa [hL] using Reaches.step hstep
  | cons c cs ih =>
    let s1 := Function.update (Function.update s src cs) dst (c :: s dst)
    have hstep : TM2.step fastProg ⟨some (.revMove src dst r), v, s⟩ =
        some ⟨some (.revMove src dst r), { v with bit := true, sym := c }, s1⟩ := by
      simp [fastProg, TM2.step, TM2.stepAux, hL, s1, hne.symm]
    have hs1_src : s1 src = cs := by simp [s1, hne]
    obtain ⟨v', hvf, hreach⟩ := ih { v with bit := true, sym := c } s1 hs1_src
    refine ⟨v', hvf, ?_⟩
    have hupd : Function.update (Function.update s1 src []) dst (cs.reverse ++ s1 dst) =
        Function.update (Function.update s src []) dst ((c :: cs).reverse ++ s dst) := by
      funext k
      by_cases hk1 : k = dst
      · subst k; simp [s1]
      · by_cases hk2 : k = src
        · subst k; simp [s1, hk1]
        · simp [s1, hk1, hk2]
    rw [hupd] at hreach
    simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hreach

private lemma reaches_copyU2 {src : K} (hne : src ≠ .kT1) (r : Ret)
    (v : Reg) (s : K → List Γ') (m : ℕ) (hT1 : s .kT1 = unary m) :
    ∃ v', v'.flag = v.flag ∧
      Reaches ⟨some (.copyU2 src r), v, s⟩
        ⟨some (.ret r), v', Function.update (Function.update s .kT1 []) src (unary m ++ s src)⟩
        (m + 1) := by
  induction m generalizing v s with
  | zero =>
    refine ⟨{ v with bit := false }, rfl, ?_⟩
    have hstep : TM2.step fastProg ⟨some (.copyU2 src r), v, s⟩ =
        some ⟨some (.ret r), { v with bit := false },
          Function.update (Function.update s .kT1 []) src (unary 0 ++ s src)⟩ := by
      simp only [TM2.step, fastProg, TM2.stepAux, hT1, unary, List.replicate_zero,
        List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, List.nil_append]
      congr 2; funext j
      by_cases hj1 : j = src
      · subst j; simp [hne]
      · by_cases hj2 : j = .kT1
        · subst j; simp [hj1]
        · simp [hj1, hj2]
    simpa using Reaches.step hstep
  | succ m ih =>
    let s1 := Function.update (Function.update s .kT1 (unary m)) src (Γ'.blank :: s src)
    have hstep : TM2.step fastProg ⟨some (.copyU2 src r), v, s⟩ =
        some ⟨some (.copyU2 src r), { v with bit := true }, s1⟩ := by
      simp [fastProg, TM2.step, TM2.stepAux, hT1, unary_succ, s1, hne]
    have hs1_T1 : s1 .kT1 = unary m := by simp [s1, hne.symm]
    obtain ⟨v', hvf, hreach⟩ := ih { v with bit := true } s1 hs1_T1
    refine ⟨v', hvf, ?_⟩
    have hupd : Function.update (Function.update s1 .kT1 []) src (unary m ++ s1 src) =
        Function.update (Function.update s .kT1 []) src (unary (m + 1) ++ s src) := by
      funext k
      by_cases hk1 : k = src
      · subst k
        simp only [Function.update_self, s1, unary]
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      · by_cases hk2 : k = .kT1
        · subst k; simp [s1, hk1]
        · simp [s1, hk1, hk2]
    rw [hupd] at hreach
    simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hreach

private lemma reaches_copyU {src dst : K} (h1 : src ≠ dst) (h2 : src ≠ .kT1) (h3 : dst ≠ .kT1)
    (r : Ret) (v : Reg) (s : K → List Γ') (m : ℕ)
    (hsrc : s src = unary m) (hT1 : s .kT1 = []) :
    ∃ v', v'.flag = v.flag ∧
      Reaches ⟨some (.copyU1 src dst r), v, s⟩
        ⟨some (.ret r), v', Function.update s dst (unary m ++ s dst)⟩
        (2 * m + 2) := by
  have hloop : ∀ (k a : ℕ) (v : Reg) (s : K → List Γ'),
      s src = unary k → s .kT1 = unary a →
      ∃ v', v'.flag = v.flag ∧
        Reaches ⟨some (.copyU1 src dst r), v, s⟩
          ⟨some (.copyU2 src r), v',
            Function.update (Function.update (Function.update s src []) dst (unary k ++ s dst)) .kT1 (unary (k + a))⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro a v s hs hta
      refine ⟨{ v with bit := false }, rfl, ?_⟩
      have hstep : TM2.step fastProg ⟨some (.copyU1 src dst r), v, s⟩ =
          some ⟨some (.copyU2 src r), { v with bit := false },
            Function.update (Function.update (Function.update s src []) dst (unary 0 ++ s dst)) .kT1 (unary (0 + a))⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hs, unary, List.replicate_zero,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
          List.nil_append, Nat.zero_add]
        congr 2; funext j
        by_cases hj1 : j = .kT1
        · subst j; simp [hta, unary, h2.symm]
        · by_cases hj2 : j = dst
          · subst j; simp [h1.symm, hj1]
          · by_cases hj3 : j = src
            · subst j; simp [hj1, hj2]
            · simp [hj1, hj2, hj3]
      simpa using Reaches.step hstep
    | succ k ih =>
      intro a v s hs hta
      let s1 := Function.update (Function.update (Function.update s src (unary k)) dst (Γ'.blank :: s dst)) .kT1 (Γ'.blank :: s .kT1)
      have hstep : TM2.step fastProg ⟨some (.copyU1 src dst r), v, s⟩ =
          some ⟨some (.copyU1 src dst r), { v with bit := true }, s1⟩ := by
        simp [fastProg, TM2.step, TM2.stepAux, hs, unary_succ, s1, h1.symm, h2.symm, h3.symm]
      have hs1_src : s1 src = unary k := by simp [s1, h1, h2]
      have hs1_T1 : s1 .kT1 = unary (a + 1) := by simp [s1, hta, unary_succ]
      obtain ⟨v', hvf, hreach⟩ := ih (a + 1) { v with bit := true } s1 hs1_src hs1_T1
      refine ⟨v', hvf, ?_⟩
      have hupd :
          Function.update (Function.update (Function.update s1 src []) dst (unary k ++ s1 dst)) .kT1 (unary (k + (a + 1))) =
          Function.update (Function.update (Function.update s src []) dst (unary (k + 1) ++ s dst)) .kT1 (unary (k + 1 + a)) := by
        funext j
        by_cases hj1 : j = .kT1
        · subst j; simp only [Function.update_self]; congr 1; omega
        · by_cases hj2 : j = dst
          · subst j
            simp only [Function.update_of_ne hj1, Function.update_self, s1, unary]
            rw [List.replicate_succ', List.append_assoc, List.singleton_append]
          · by_cases hj3 : j = src
            · subst j; simp [hj1, hj2]
            · simp [s1, hj1, hj2, hj3]
      rw [hupd] at hreach
      simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hreach
  obtain ⟨v1, hvf1, hr1⟩ := hloop m 0 v s hsrc hT1
  let sMid := Function.update (Function.update (Function.update s src []) dst (unary m ++ s dst)) .kT1 (unary (m + 0))
  obtain ⟨v2, hvf2, hr2⟩ := reaches_copyU2 h2 r v1 sMid m (by simp [sMid])
  refine ⟨v2, hvf2.trans hvf1, ?_⟩
  have hfin : Function.update (Function.update sMid .kT1 []) src (unary m ++ sMid src) =
      Function.update s dst (unary m ++ s dst) := by
    funext j
    by_cases hj1 : j = src
    · subst j; simp [sMid, h1, h2, hsrc]
    · by_cases hj2 : j = .kT1
      · subst j; simp [hT1, h3.symm, hj1]
      · by_cases hj3 : j = dst
        · subst j; simp [sMid, hj1, hj2]
        · simp [sMid, hj1, hj2, hj3]
  rw [hfin] at hr2
  exact (hr1.trans hr2).mono (by omega)

private lemma reaches_cmpU2 {a b : K} (hab : a ≠ b) (ha : a ≠ .kT1) (hb : b ≠ .kT1)
    (r : Ret) (v : Reg) (s : K → List Γ') (m : ℕ) (hT1 : s .kT1 = unary m) :
    ∃ v', v'.flag = v.flag ∧ v'.cmp = v.cmp ∧
      Reaches ⟨some (.cmpU2 a b r), v, s⟩
        ⟨some (.ret r), v',
          Function.update (Function.update (Function.update s .kT1 []) a (unary m ++ s a)) b (unary m ++ s b)⟩
        (m + 1) := by
  induction m generalizing v s with
  | zero =>
    refine ⟨{ v with bit := false }, rfl, rfl, ?_⟩
    have hstep : TM2.step fastProg ⟨some (.cmpU2 a b r), v, s⟩ =
        some ⟨some (.ret r), { v with bit := false },
          Function.update (Function.update (Function.update s .kT1 []) a (unary 0 ++ s a)) b (unary 0 ++ s b)⟩ := by
      simp only [TM2.step, fastProg, TM2.stepAux, hT1, unary, List.replicate_zero,
        List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, List.nil_append]
      congr 2; funext j
      by_cases hj1 : j = b
      · subst j; simp [hb]
      · by_cases hj2 : j = a
        · subst j; simp [ha, hj1]
        · by_cases hj3 : j = .kT1
          · subst j; simp [hj1, hj2]
          · simp [hj1, hj2, hj3]
    simpa using Reaches.step hstep
  | succ m ih =>
    let s1 := Function.update (Function.update (Function.update s .kT1 (unary m)) a (Γ'.blank :: s a)) b (Γ'.blank :: s b)
    have hstep : TM2.step fastProg ⟨some (.cmpU2 a b r), v, s⟩ =
        some ⟨some (.cmpU2 a b r), { v with bit := true }, s1⟩ := by
      simp [fastProg, TM2.step, TM2.stepAux, hT1, unary_succ, s1, ha, hb, hab.symm]
    have hs1_T1 : s1 .kT1 = unary m := by simp [s1, ha.symm, hb.symm]
    obtain ⟨v', hvf, hvc, hreach⟩ := ih { v with bit := true } s1 hs1_T1
    refine ⟨v', hvf, hvc, ?_⟩
    have hupd :
        Function.update (Function.update (Function.update s1 .kT1 []) a (unary m ++ s1 a)) b (unary m ++ s1 b) =
        Function.update (Function.update (Function.update s .kT1 []) a (unary (m + 1) ++ s a)) b (unary (m + 1) ++ s b) := by
      funext j
      by_cases hj1 : j = b
      · subst j
        simp only [Function.update_self, s1, unary]
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      · by_cases hj2 : j = a
        · subst j
          simp only [Function.update_of_ne hj1, Function.update_self, s1, Function.update_of_ne hab, unary]
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        · by_cases hj3 : j = .kT1
          · subst j; simp [hj1, hj2]
          · simp [s1, hj1, hj2, hj3]
    rw [hupd] at hreach
    simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hreach

private lemma reaches_cmpU {a b : K} (hab : a ≠ b) (ha : a ≠ .kT1) (hb : b ≠ .kT1)
    (r : Ret) (v : Reg) (s : K → List Γ') (m₁ m₂ : ℕ)
    (h1 : s a = unary m₁) (h2 : s b = unary m₂) (hT1 : s .kT1 = []) :
    ∃ v', v'.flag = v.flag ∧ v'.cmp = compare m₁ m₂ ∧
      Reaches ⟨some (.cmpU1 a b r), v, s⟩ ⟨some (.ret r), v', s⟩
        (2 * min m₁ m₂ + 2) := by
  have hloop : ∀ (k₁ k₂ c : ℕ) (v : Reg) (s : K → List Γ'),
      s a = unary k₁ → s b = unary k₂ → s .kT1 = unary c →
      ∃ v', v'.flag = v.flag ∧ v'.cmp = compare k₁ k₂ ∧
        Reaches ⟨some (.cmpU1 a b r), v, s⟩
          ⟨some (.cmpU2 a b r), v',
            Function.update (Function.update (Function.update s a (unary (k₁ - min k₁ k₂)))
              b (unary (k₂ - min k₁ k₂))) .kT1 (unary (c + min k₁ k₂))⟩
          (min k₁ k₂ + 1) := by
    intro k₁
    induction k₁ with
    | zero =>
      intro k₂ c v s ha1 hb1 ht1
      cases k₂ with
      | zero =>
        refine ⟨{ v with bit := false, cmp := .eq }, rfl, rfl, ?_⟩
        have hstep : TM2.step fastProg ⟨some (.cmpU1 a b r), v, s⟩ =
            some ⟨some (.cmpU2 a b r), { v with bit := false, cmp := .eq },
              Function.update (Function.update (Function.update s a (unary 0)) b (unary 0)) .kT1 (unary (c + 0))⟩ := by
          simp only [TM2.step, fastProg, TM2.stepAux, ha1, unary, List.replicate_zero,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
            Function.update_of_ne hab.symm, hb1, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          congr 2; funext j
          by_cases hj1 : j = .kT1
          · subst j; simp [ht1, unary, ha.symm]
          · by_cases hj2 : j = b
            · subst j; simp [hb1, unary, List.replicate_succ, hj1, hab.symm]
            · by_cases hj3 : j = a
              · subst j; simp [hj1, hj2]
              · simp [hj1, hj2, hj3]
        simpa using Reaches.step hstep
      | succ k₂ =>
        refine ⟨{ v with bit := false, cmp := .lt }, rfl, rfl, ?_⟩
        have hstep : TM2.step fastProg ⟨some (.cmpU1 a b r), v, s⟩ =
            some ⟨some (.cmpU2 a b r), { v with bit := false, cmp := .lt },
              Function.update (Function.update (Function.update s a (unary 0)) b (unary (k₂ + 1))) .kT1 (unary (c + 0))⟩ := by
          simp only [TM2.step, fastProg, TM2.stepAux, ha1, unary, List.replicate_zero,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
            Function.update_of_ne hab.symm, hb1, List.replicate_succ, List.head?_cons,
            Option.isSome_some, ↓reduceIte, Nat.add_zero]
          congr 2; funext j
          by_cases hj1 : j = .kT1
          · subst j; simp [ht1, unary, ha.symm]
          · by_cases hj2 : j = b
            · subst j; simp [hb1, unary, List.replicate_succ, hj1, hab.symm]
            · by_cases hj3 : j = a
              · subst j; simp [hj1, hj2]
              · simp [hj1, hj2, hj3]
        simpa using Reaches.step hstep
    | succ k₁ ih =>
      intro k₂ c v s ha1 hb1 ht1
      cases k₂ with
      | zero =>
        refine ⟨{ v with bit := false, cmp := .gt }, rfl, rfl, ?_⟩
        have hstep : TM2.step fastProg ⟨some (.cmpU1 a b r), v, s⟩ =
            some ⟨some (.cmpU2 a b r), { v with bit := false, cmp := .gt },
              Function.update (Function.update (Function.update s a (unary (k₁ + 1))) b (unary 0)) .kT1 (unary (c + 0))⟩ := by
          simp only [TM2.step, fastProg, TM2.stepAux, ha1, unary, List.replicate_succ,
            List.head?_cons, Option.isSome_some, cond_true, List.tail_cons,
            Function.update_of_ne hab.symm, hb1, List.replicate_zero, List.head?_nil,
            Option.isSome_none, cond_false, List.tail_nil, Function.update_of_ne hab,
            Function.update_self, Nat.add_zero]
          congr 2; funext j
          by_cases hj1 : j = .kT1
          · subst j; simp [ht1, unary, ha.symm, hb.symm]
          · by_cases hj2 : j = b
            · subst j; simp [hj1, hab.symm]
            · by_cases hj3 : j = a
              · subst j; simp [hj1, hj2]
              · simp [hj1, hj2, hj3]
        simpa using Reaches.step hstep
      | succ k₂ =>
        let s1 := Function.update (Function.update (Function.update s a (unary k₁)) b (unary k₂)) .kT1 (unary (c + 1))
        have hstep : TM2.step fastProg ⟨some (.cmpU1 a b r), v, s⟩ =
            some ⟨some (.cmpU1 a b r), { v with bit := true }, s1⟩ := by
          simp only [TM2.step, fastProg, TM2.stepAux, ha1, unary, List.replicate_succ,
            List.head?_cons, Option.isSome_some, cond_true, List.tail_cons,
            Function.update_of_ne hab.symm, hb1, Function.update_of_ne hb.symm,
            Function.update_of_ne ha.symm, ht1, s1]
        have hs1_a : s1 a = unary k₁ := by simp [s1, hab, ha]
        have hs1_b : s1 b = unary k₂ := by simp [s1, hb]
        have hs1_t : s1 .kT1 = unary (c + 1) := by simp [s1]
        obtain ⟨v', hvf, hvc, hreach⟩ := ih k₂ (c + 1) { v with bit := true } s1 hs1_a hs1_b hs1_t
        have hcmp_succ : compare (k₁ + 1) (k₂ + 1) = compare k₁ k₂ := by
          simp [compare, compareOfLessAndEq]
        refine ⟨v', hvf, hvc.trans hcmp_succ.symm, ?_⟩
        have hmin : min (k₁ + 1) (k₂ + 1) = min k₁ k₂ + 1 := Nat.succ_min_succ k₁ k₂
        have hupd :
            Function.update (Function.update (Function.update s1 a (unary (k₁ - min k₁ k₂)))
              b (unary (k₂ - min k₁ k₂))) .kT1 (unary (c + 1 + min k₁ k₂)) =
            Function.update (Function.update (Function.update s a (unary (k₁ + 1 - min (k₁ + 1) (k₂ + 1))))
              b (unary (k₂ + 1 - min (k₁ + 1) (k₂ + 1)))) .kT1 (unary (c + min (k₁ + 1) (k₂ + 1))) := by
          rw [hmin]
          funext j
          by_cases hj1 : j = .kT1
          · subst j; simp only [Function.update_self]; congr 1; omega
          · by_cases hj2 : j = b
            · subst j; simp [hj1]
            · by_cases hj3 : j = a
              · subst j; simp [hj1, hj2]
              · simp [s1, hj1, hj2, hj3]
        rw [hupd] at hreach
        rw [hmin]
        simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hreach
  obtain ⟨v1, hvf1, hvc1, hr1⟩ := hloop m₁ m₂ 0 v s h1 h2 hT1
  let sMid := Function.update (Function.update (Function.update s a (unary (m₁ - min m₁ m₂)))
    b (unary (m₂ - min m₁ m₂))) .kT1 (unary (0 + min m₁ m₂))
  obtain ⟨v2, hvf2, hvc2, hr2⟩ := reaches_cmpU2 hab ha hb r v1 sMid (min m₁ m₂) (by simp [sMid])
  refine ⟨v2, hvf2.trans hvf1, hvc2.trans hvc1, ?_⟩
  have hfin :
      Function.update (Function.update (Function.update sMid .kT1 []) a (unary (min m₁ m₂) ++ sMid a))
        b (unary (min m₁ m₂) ++ sMid b) = s := by
    funext j
    by_cases hj1 : j = b
    · subst j
      have hmb : sMid b = unary (m₂ - min m₁ m₂) := by simp [sMid, hb]
      simp only [Function.update_self, hmb, unary, h2]
      rw [← List.replicate_add]; congr 1; omega
    · by_cases hj2 : j = a
      · subst j
        have hma : sMid a = unary (m₁ - min m₁ m₂) := by simp [sMid, hab, ha]
        simp only [Function.update_of_ne hj1, Function.update_self, hma, unary, h1]
        rw [← List.replicate_add]; congr 1; omega
      · by_cases hj3 : j = .kT1
        · subst j; simp [hT1, hj1, hj2]
        · simp [sMid, hj1, hj2, hj3]
  rw [hfin] at hr2
  exact (hr1.trans hr2).mono (by omega)

/-! #### Verified `getAdj`, `getPerm`, and `indegOf` Subroutines -/

private lemma reaches_getAdjRestore (r : Ret) (v : Reg) (s : K → List Γ')
    (L : List Γ') (hL : s .kAdjT = L) (hno : ∀ c ∈ L, c ≠ Γ'.comma) :
    ∃ v', v'.flag = v.flag ∧ v'.bit = v.bit ∧
      Reaches ⟨some (.getAdjRestore r), v, s⟩
        ⟨some (.ret r), v', Function.update (Function.update s .kAdjT []) .kAdj (L.reverse ++ s .kAdj)⟩
        (L.length + 1) := by
  induction L generalizing v s with
  | nil =>
    refine ⟨{ v with sym := .comma }, rfl, rfl, ?_⟩
    have hstep : TM2.step fastProg ⟨some (.getAdjRestore r), v, s⟩ =
        some ⟨some (.ret r), { v with sym := .comma },
          Function.update (Function.update s .kAdjT []) .kAdj (s .kAdj)⟩ := by
      simp only [TM2.step, fastProg, TM2.stepAux, hL, List.head?_nil, bne_self_eq_false,
        cond_false, List.tail_nil]
      congr 2; funext j
      by_cases hj1 : j = .kAdj
      · subst j; simp
      · by_cases hj2 : j = .kAdjT
        · subst j; simp [hj1]
        · simp [hj1, hj2]
    simpa using Reaches.step hstep
  | cons c cs ih =>
    have hc : c ≠ Γ'.comma := hno c (List.mem_cons_self ..)
    have hcbne : (c != Γ'.comma) = true := by simp [hc]
    let s1 := Function.update (Function.update s .kAdjT cs) .kAdj (c :: s .kAdj)
    have hstep : TM2.step fastProg ⟨some (.getAdjRestore r), v, s⟩ =
        some ⟨some (.getAdjRestore r), { v with sym := c }, s1⟩ := by
      simp [TM2.step, fastProg, TM2.stepAux, hL, hcbne, s1]
    obtain ⟨v', hvf, hvb, hr⟩ := ih { v with sym := c } s1 (by simp [s1])
      (fun x hx => hno x (List.mem_cons_of_mem _ hx))
    refine ⟨v', hvf, hvb, ?_⟩
    have hupd : Function.update (Function.update s1 .kAdjT []) .kAdj (cs.reverse ++ s1 .kAdj) =
        Function.update (Function.update s .kAdjT []) .kAdj ((c :: cs).reverse ++ s .kAdj) := by
      funext j
      by_cases hj1 : j = .kAdj
      · subst j; simp [s1]
      · by_cases hj2 : j = .kAdjT
        · subst j; simp [s1, hj1]
        · simp [s1, hj1, hj2]
    rw [hupd] at hr
    simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr

private lemma reaches_getAdj {row col : K}
    (hrow : row ≠ .kN ∧ row ≠ .kAdj ∧ row ≠ .kAdjT ∧ row ≠ .kT1 ∧ row ≠ .kT2)
    (hcol : col ≠ .kN ∧ col ≠ .kAdj ∧ col ≠ .kAdjT ∧ col ≠ .kT1 ∧ col ≠ .kT2)
    (hrc : row ≠ col) (r : Ret) (v0 : Reg) (s : K → List Γ')
    {n : ℕ} (adj : Fin n → Fin n → Bool) (u v : Fin n)
    (hN : s .kN = unary n) (hAdj : s .kAdj = encAdj adj) (hAdjT : s .kAdjT = [])
    (hR : s row = unary u.val) (hC : s col = unary v.val)
    (hT1 : s .kT1 = []) (hT2 : s .kT2 = []) :
    ∃ v', v'.flag = v0.flag ∧ v'.bit = adj u v ∧
      Reaches ⟨some (.getAdjRow row col r), v0, s⟩ ⟨some (.ret r), v', s⟩
        (6 * (n + 1) ^ 2 + 10) := by
  have hshiftN : ∀ (k a : ℕ) (vr : Reg) (st : K → List Γ') (L : List Γ'),
      st .kN = unary k → st .kT2 = unary a → st .kAdj = L → k ≤ L.length →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getAdjShiftN row col r), vr, st⟩
          ⟨some (.getAdjRestN row col r), vr',
            Function.update (Function.update (Function.update (Function.update st .kN [])
              .kT2 (unary (k + a))) .kAdj (L.drop k)) .kAdjT ((L.take k).reverse ++ st .kAdjT)⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro a vr st L hNk hT2a hAL _
      refine ⟨{ vr with bit := false }, rfl, ?_⟩
      have hstep : TM2.step fastProg ⟨some (.getAdjShiftN row col r), vr, st⟩ =
          some ⟨some (.getAdjRestN row col r), { vr with bit := false },
            Function.update (Function.update (Function.update (Function.update st .kN [])
              .kT2 (unary (0 + a))) .kAdj (L.drop 0)) .kAdjT ((L.take 0).reverse ++ st .kAdjT)⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hNk, unary, List.replicate_zero,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Nat.zero_add,
          List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append]
        congr 2; funext j
        by_cases hj1 : j = .kAdjT
        · subst j; simp
        · by_cases hj2 : j = .kAdj
          · subst j; simp [hAL, hj1]
          · by_cases hj3 : j = .kT2
            · subst j; simp [hT2a, unary, hj1, hj2]
            · by_cases hj4 : j = .kN
              · subst j; simp [hj1, hj2, hj3]
              · simp [hj1, hj2, hj3, hj4]
      simpa using Reaches.step hstep
    | succ k ih =>
      intro a vr st L hNk hT2a hAL hkle
      cases L with
      | nil => simp at hkle
      | cons c cs =>
        let st1 := Function.update (Function.update (Function.update (Function.update st .kN (unary k))
          .kT2 (unary (a + 1))) .kAdj cs) .kAdjT (c :: st .kAdjT)
        have hstep : TM2.step fastProg ⟨some (.getAdjShiftN row col r), vr, st⟩ =
            some ⟨some (.getAdjShiftN row col r), { vr with bit := true, sym := c }, st1⟩ := by
          simp [TM2.step, fastProg, TM2.stepAux, hNk, hT2a, hAL, unary_succ, st1]
        obtain ⟨vr', hvf, hr⟩ := ih (a + 1) { vr with bit := true, sym := c } st1 cs
          (by simp [st1]) (by simp [st1]) (by simp [st1]) (by simp at hkle; omega)
        refine ⟨vr', hvf, ?_⟩
        have hupd :
            Function.update (Function.update (Function.update (Function.update st1 .kN [])
              .kT2 (unary (k + (a + 1)))) .kAdj (cs.drop k)) .kAdjT ((cs.take k).reverse ++ st1 .kAdjT) =
            Function.update (Function.update (Function.update (Function.update st .kN [])
              .kT2 (unary (k + 1 + a))) .kAdj ((c :: cs).drop (k + 1))) .kAdjT (((c :: cs).take (k + 1)).reverse ++ st .kAdjT) := by
          funext j
          by_cases hj1 : j = .kAdjT
          · subst j; simp [st1]
          · by_cases hj2 : j = .kAdj
            · subst j; simp [hj1]
            · by_cases hj3 : j = .kT2
              · subst j; simp only [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_self]; congr 1; omega
              · by_cases hj4 : j = .kN
                · subst j; simp [hj1, hj2, hj3]
                · simp [st1, hj1, hj2, hj3, hj4]
        rw [hupd] at hr
        simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr
  have hrestN : ∀ (k : ℕ) (vr : Reg) (st : K → List Γ'),
      st .kT2 = unary k →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getAdjRestN row col r), vr, st⟩
          ⟨some (.getAdjRow row col r), vr',
            Function.update (Function.update st .kT2 []) .kN (unary k ++ st .kN)⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro vr st hT2k
      refine ⟨{ vr with bit := false }, rfl, ?_⟩
      have hstep : TM2.step fastProg ⟨some (.getAdjRestN row col r), vr, st⟩ =
          some ⟨some (.getAdjRow row col r), { vr with bit := false },
            Function.update (Function.update st .kT2 []) .kN (unary 0 ++ st .kN)⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hT2k, unary, List.replicate_zero,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, List.nil_append]
        congr 2; funext j
        by_cases hj1 : j = .kN
        · subst j; simp
        · by_cases hj2 : j = .kT2
          · subst j; simp [hj1]
          · simp [hj1, hj2]
      simpa using Reaches.step hstep
    | succ k ih =>
      intro vr st hT2k
      let st1 := Function.update (Function.update st .kT2 (unary k)) .kN (Γ'.blank :: st .kN)
      have hstep : TM2.step fastProg ⟨some (.getAdjRestN row col r), vr, st⟩ =
          some ⟨some (.getAdjRestN row col r), { vr with bit := true }, st1⟩ := by
        simp [TM2.step, fastProg, TM2.stepAux, hT2k, unary_succ, st1]
      obtain ⟨vr', hvf, hr⟩ := ih { vr with bit := true } st1 (by simp [st1])
      refine ⟨vr', hvf, ?_⟩
      have hupd :
          Function.update (Function.update st1 .kT2 []) .kN (unary k ++ st1 .kN) =
          Function.update (Function.update st .kT2 []) .kN (unary (k + 1) ++ st .kN) := by
        funext j
        by_cases hj1 : j = .kN
        · subst j; simp only [Function.update_self, st1, unary]
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        · by_cases hj2 : j = .kT2
          · subst j; simp [st1, hj1]
          · simp [st1, hj1, hj2]
      rw [hupd] at hr
      simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr
  have hrowLoop : ∀ (k a : ℕ) (vr : Reg) (st : K → List Γ') (L : List Γ'),
      st row = unary k → st .kT1 = unary a → st .kN = unary n → st .kT2 = [] →
      st .kAdj = L → k * n ≤ L.length →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getAdjRow row col r), vr, st⟩
          ⟨some (.getAdjRestRow row col r), vr',
            Function.update (Function.update (Function.update (Function.update st row [])
              .kT1 (unary (k + a))) .kAdj (L.drop (k * n))) .kAdjT ((L.take (k * n)).reverse ++ st .kAdjT)⟩
          (k * (2 * n + 3) + 1) := by
    intro k
    induction k with
    | zero =>
      intro a vr st L hRk hT1a _ _ hAL _
      refine ⟨{ vr with bit := false }, rfl, ?_⟩
      have hstep : TM2.step fastProg ⟨some (.getAdjRow row col r), vr, st⟩ =
          some ⟨some (.getAdjRestRow row col r), { vr with bit := false },
            Function.update (Function.update (Function.update (Function.update st row [])
              .kT1 (unary (0 + a))) .kAdj (L.drop (0 * n))) .kAdjT ((L.take (0 * n)).reverse ++ st .kAdjT)⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hRk, unary, List.replicate_zero,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Nat.zero_add,
          Nat.zero_mul, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append]
        congr 2; funext j
        by_cases hj1 : j = .kAdjT
        · subst j; simp [hrow.2.2.1.symm]
        · by_cases hj2 : j = .kAdj
          · subst j; simp [hAL, hj1, hrow.2.1.symm]
          · by_cases hj3 : j = .kT1
            · subst j; simp [hT1a, unary, hj1, hj2, hrow.2.2.2.1.symm]
            · by_cases hj4 : j = row
              · subst j; simp [hj1, hj2, hj3]
              · simp [hj1, hj2, hj3, hj4]
      simpa using Reaches.step hstep
    | succ k ih =>
      intro a vr st L hRk hT1a hNn hT2e hAL hkn
      let st1 := Function.update (Function.update st row (unary k)) .kT1 (unary (a + 1))
      have hstep1 : TM2.step fastProg ⟨some (.getAdjRow row col r), vr, st⟩ =
          some ⟨some (.getAdjShiftN row col r), { vr with bit := true }, st1⟩ := by
        simp [TM2.step, fastProg, TM2.stepAux, hRk, hT1a, unary_succ, hrow.2.2.2.1.symm, st1]
      have hnle : n ≤ L.length := by nlinarith
      obtain ⟨vr1, hvf1, hr1⟩ := hshiftN n 0 { vr with bit := true } st1 L
        (by simp [st1, hrow.1.symm, hNn]) (by simp [st1, hrow.2.2.2.2.symm, hT2e, unary])
        (by simp [st1, hrow.2.1.symm, hAL]) hnle
      let st2 := Function.update (Function.update (Function.update (Function.update st1 .kN [])
        .kT2 (unary (n + 0))) .kAdj (L.drop n)) .kAdjT ((L.take n).reverse ++ st1 .kAdjT)
      obtain ⟨vr2, hvf2, hr2⟩ := hrestN n vr1 st2 (by simp [st2])
      let st3 := Function.update (Function.update st2 .kT2 []) .kN (unary n ++ st2 .kN)
      have hst3_row : st3 row = unary k := by
        simp [st3, st2, st1, hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1, hrow.2.2.2.2]
      have hst3_T1 : st3 .kT1 = unary (a + 1) := by simp [st3, st2, st1]
      have hst3_N : st3 .kN = unary n := by simp [st3, st2]
      have hst3_T2 : st3 .kT2 = [] := by simp [st3]
      have hst3_Adj : st3 .kAdj = L.drop n := by simp [st3, st2]
      have hkn' : k * n ≤ (L.drop n).length := by
        rw [List.length_drop]
        have hmul : (k + 1) * n = k * n + n := by ring
        omega
      obtain ⟨vr3, hvf3, hr3⟩ := ih (a + 1) vr2 st3 (L.drop n)
        hst3_row hst3_T1 hst3_N hst3_T2 hst3_Adj hkn'
      refine ⟨vr3, hvf3.trans (hvf2.trans hvf1), ?_⟩
      have hupd :
          Function.update (Function.update (Function.update (Function.update st3 row [])
            .kT1 (unary (k + (a + 1)))) .kAdj ((L.drop n).drop (k * n)))
            .kAdjT (((L.drop n).take (k * n)).reverse ++ st3 .kAdjT) =
          Function.update (Function.update (Function.update (Function.update st row [])
            .kT1 (unary (k + 1 + a))) .kAdj (L.drop ((k + 1) * n)))
            .kAdjT ((L.take ((k + 1) * n)).reverse ++ st .kAdjT) := by
        have hmul : (k + 1) * n = n + k * n := by ring
        funext j
        by_cases hj1 : j = .kAdjT
        · subst j
          have hst3_AT : st3 .kAdjT = (L.take n).reverse ++ st .kAdjT := by
            simp [st3, st2, st1, hrow.2.2.1.symm]
          rw [Function.update_self, Function.update_self, hst3_AT, hmul,
            List.take_add, List.reverse_append, List.append_assoc]
        · by_cases hj2 : j = .kAdj
          · subst j
            simp only [Function.update_of_ne hj1, Function.update_self, List.drop_drop, hmul]
          · by_cases hj3 : j = .kT1
            · subst j
              simp only [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_self]
              congr 1; omega
            · by_cases hj4 : j = row
              · subst j; simp [hj1, hj2, hj3]
              · by_cases hj5 : j = .kN
                · subst j; simp [st3, st2, st1, hNn, hj1, hj2, hj3, hj4]
                · by_cases hj6 : j = .kT2
                  · subst j; simp [st3, hT2e, hj1, hj2, hj3, hj4, hj5]
                  · simp [st3, st2, st1, hj1, hj2, hj3, hj4, hj5, hj6]
      rw [hupd] at hr3
      exact ((Reaches.step hstep1).trans ((hr1.trans hr2).trans hr3)).mono (by nlinarith)
  have hrestRow : ∀ (k : ℕ) (vr : Reg) (st : K → List Γ'),
      st .kT1 = unary k →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getAdjRestRow row col r), vr, st⟩
          ⟨some (.getAdjCol col r), vr',
            Function.update (Function.update st .kT1 []) row (unary k ++ st row)⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro vr st hT1k
      refine ⟨{ vr with bit := false }, rfl, ?_⟩
      have hstep : TM2.step fastProg ⟨some (.getAdjRestRow row col r), vr, st⟩ =
          some ⟨some (.getAdjCol col r), { vr with bit := false },
            Function.update (Function.update st .kT1 []) row (unary 0 ++ st row)⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hT1k, unary, List.replicate_zero,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, List.nil_append]
        congr 2; funext j
        by_cases hj1 : j = row
        · subst j; simp [hrow.2.2.2.1]
        · by_cases hj2 : j = .kT1
          · subst j; simp [hj1]
          · simp [hj1, hj2]
      simpa using Reaches.step hstep
    | succ k ih =>
      intro vr st hT1k
      let st1 := Function.update (Function.update st .kT1 (unary k)) row (Γ'.blank :: st row)
      have hstep : TM2.step fastProg ⟨some (.getAdjRestRow row col r), vr, st⟩ =
          some ⟨some (.getAdjRestRow row col r), { vr with bit := true }, st1⟩ := by
        simp [TM2.step, fastProg, TM2.stepAux, hT1k, unary_succ, hrow.2.2.2.1, st1]
      obtain ⟨vr', hvf, hr⟩ := ih { vr with bit := true } st1 (by simp [st1, hrow.2.2.2.1.symm])
      refine ⟨vr', hvf, ?_⟩
      have hupd : Function.update (Function.update st1 .kT1 []) row (unary k ++ st1 row) =
          Function.update (Function.update st .kT1 []) row (unary (k + 1) ++ st row) := by
        funext j
        by_cases hj1 : j = row
        · subst j; simp only [Function.update_self, st1, unary]
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        · by_cases hj2 : j = .kT1
          · subst j; simp [st1, hj1]
          · simp [st1, hj1, hj2]
      rw [hupd] at hr
      simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr
  have hcolLoop : ∀ (k a : ℕ) (vr : Reg) (st : K → List Γ') (L : List Γ'),
      st col = unary k → st .kT1 = unary a → st .kAdj = L → k < L.length →
      ∃ vr', vr'.flag = vr.flag ∧ vr'.bit = ((L.drop k).head? == some (.bit true)) ∧
        Reaches ⟨some (.getAdjCol col r), vr, st⟩
          ⟨some (.getAdjRestCol col r), vr',
            Function.update (Function.update (Function.update (Function.update st col [])
              .kT1 (unary (k + a))) .kAdj (L.drop k)) .kAdjT ((L.take k).reverse ++ st .kAdjT)⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro a vr st L hCk hT1a hAL _
      refine ⟨{ vr with bit := (L.head? == some (.bit true)) }, rfl, rfl, ?_⟩
      have hstep : TM2.step fastProg ⟨some (.getAdjCol col r), vr, st⟩ =
          some ⟨some (.getAdjRestCol col r), { vr with bit := (L.head? == some (.bit true)) },
            Function.update (Function.update (Function.update (Function.update st col [])
              .kT1 (unary (0 + a))) .kAdj (L.drop 0)) .kAdjT ((L.take 0).reverse ++ st .kAdjT)⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hCk, unary, List.replicate_zero,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
          Function.update_of_ne hcol.2.1.symm, hAL, Nat.zero_add, List.drop_zero,
          List.take_zero, List.reverse_nil, List.nil_append]
        congr 2; funext j
        by_cases hj1 : j = .kAdjT
        · subst j; simp [hcol.2.2.1.symm]
        · by_cases hj2 : j = .kAdj
          · subst j; simp [hAL, hj1, hcol.2.1.symm]
          · by_cases hj3 : j = .kT1
            · subst j; simp [hT1a, unary, hj1, hj2, hcol.2.2.2.1.symm]
            · by_cases hj4 : j = col
              · subst j; simp [hj1, hj2, hj3]
              · simp [hj1, hj2, hj3, hj4]
      simpa using Reaches.step hstep
    | succ k ih =>
      intro a vr st L hCk hT1a hAL hklt
      cases L with
      | nil => simp at hklt
      | cons c cs =>
        let st1 := Function.update (Function.update (Function.update (Function.update st col (unary k))
          .kT1 (unary (a + 1))) .kAdj cs) .kAdjT (c :: st .kAdjT)
        have hstep : TM2.step fastProg ⟨some (.getAdjCol col r), vr, st⟩ =
            some ⟨some (.getAdjCol col r), { vr with bit := true, sym := c }, st1⟩ := by
          simp [TM2.step, fastProg, TM2.stepAux, hCk, hT1a, hAL, unary_succ,
            hcol.2.1.symm, hcol.2.2.1.symm, hcol.2.2.2.1.symm, st1]
        obtain ⟨vr', hvf, hvb, hr⟩ := ih (a + 1) { vr with bit := true, sym := c } st1 cs
          (by simp [st1, hcol.2.1, hcol.2.2.1, hcol.2.2.2.1]) (by simp [st1]) (by simp [st1])
          (by simp at hklt; omega)
        refine ⟨vr', hvf, hvb, ?_⟩
        have hupd :
            Function.update (Function.update (Function.update (Function.update st1 col [])
              .kT1 (unary (k + (a + 1)))) .kAdj (cs.drop k)) .kAdjT ((cs.take k).reverse ++ st1 .kAdjT) =
            Function.update (Function.update (Function.update (Function.update st col [])
              .kT1 (unary (k + 1 + a))) .kAdj ((c :: cs).drop (k + 1))) .kAdjT (((c :: cs).take (k + 1)).reverse ++ st .kAdjT) := by
          funext j
          by_cases hj1 : j = .kAdjT
          · subst j; simp [st1]
          · by_cases hj2 : j = .kAdj
            · subst j; simp [hj1]
            · by_cases hj3 : j = .kT1
              · subst j; simp only [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_self]; congr 1; omega
              · by_cases hj4 : j = col
                · subst j; simp [hj1, hj2, hj3]
                · simp [st1, hj1, hj2, hj3, hj4]
        rw [hupd] at hr
        simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr
  have hrestCol : ∀ (k : ℕ) (vr : Reg) (st : K → List Γ'),
      st .kT1 = unary k →
      ∃ vr', vr'.flag = vr.flag ∧ vr'.bit = vr.bit ∧
        Reaches ⟨some (.getAdjRestCol col r), vr, st⟩
          ⟨some (.getAdjRestore r), vr',
            Function.update (Function.update st .kT1 []) col (unary k ++ st col)⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro vr st hT1k
      refine ⟨{ vr with sym := .comma }, rfl, rfl, ?_⟩
      have hstep : TM2.step fastProg ⟨some (.getAdjRestCol col r), vr, st⟩ =
          some ⟨some (.getAdjRestore r), { vr with sym := .comma },
            Function.update (Function.update st .kT1 []) col (unary 0 ++ st col)⟩ := by
        have hcb : (Γ'.comma == Γ'.blank) = false := rfl
        simp [TM2.step, fastProg, TM2.stepAux, hT1k, unary, hcb, hcol.2.2.2.1]
      simpa using Reaches.step hstep
    | succ k ih =>
      intro vr st hT1k
      let st1 := Function.update (Function.update st .kT1 (unary k)) col (Γ'.blank :: st col)
      have hstep : TM2.step fastProg ⟨some (.getAdjRestCol col r), vr, st⟩ =
          some ⟨some (.getAdjRestCol col r), { vr with sym := .blank }, st1⟩ := by
        simp [TM2.step, fastProg, TM2.stepAux, hT1k, unary_succ, hcol.2.2.2.1, st1]
      obtain ⟨vr', hvf, hvb, hr⟩ := ih { vr with sym := .blank } st1 (by simp [st1, hcol.2.2.2.1.symm])
      refine ⟨vr', hvf, hvb, ?_⟩
      have hupd : Function.update (Function.update st1 .kT1 []) col (unary k ++ st1 col) =
          Function.update (Function.update st .kT1 []) col (unary (k + 1) ++ st col) := by
        funext j
        by_cases hj1 : j = col
        · subst j; simp only [Function.update_self, st1, unary]
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        · by_cases hj2 : j = .kT1
          · subst j; simp [st1, hj1]
          · simp [st1, hj1, hj2]
      rw [hupd] at hr
      simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr
  -- Chain all 5 stages of getAdj:
  have hun : u.val * n ≤ (encAdj adj).length := by
    rw [encAdj_length]; exact Nat.mul_le_mul_right n (le_of_lt u.isLt)
  obtain ⟨v1, hvf1, hr1⟩ := hrowLoop u.val 0 v0 s (encAdj adj) hR hT1 hN hT2 hAdj hun
  let s1 := Function.update (Function.update (Function.update (Function.update s row [])
    .kT1 (unary (u.val + 0))) .kAdj ((encAdj adj).drop (u.val * n)))
    .kAdjT (((encAdj adj).take (u.val * n)).reverse ++ s .kAdjT)
  obtain ⟨v2, hvf2, hr2⟩ := hrestRow u.val v1 s1 (by simp [s1])
  let s2 := Function.update (Function.update s1 .kT1 []) row (unary u.val ++ s1 row)
  have hs2_col : s2 col = unary v.val := by
    simp [s2, s1, hrc.symm, hcol.2.1, hcol.2.2.1, hcol.2.2.2.1, hC]
  have hs2_T1 : s2 .kT1 = unary 0 := by simp [s2, hrow.2.2.2.1.symm, unary]
  have hs2_Adj : s2 .kAdj = (encAdj adj).drop (u.val * n) := by
    simp [s2, s1, hrow.2.1.symm]
  have hvlt : v.val < ((encAdj adj).drop (u.val * n)).length := by
    simp only [List.length_drop, encAdj_length]
    have hmul : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
    have hmul2 : (u.val + 1) * n = u.val * n + n := by ring
    have hv := v.isLt
    omega
  obtain ⟨v3, hvf3, hvb3, hr3⟩ := hcolLoop v.val 0 v2 s2 ((encAdj adj).drop (u.val * n))
    hs2_col hs2_T1 hs2_Adj hvlt
  let s3 := Function.update (Function.update (Function.update (Function.update s2 col [])
    .kT1 (unary (v.val + 0))) .kAdj (((encAdj adj).drop (u.val * n)).drop v.val))
    .kAdjT ((((encAdj adj).drop (u.val * n)).take v.val).reverse ++ s2 .kAdjT)
  obtain ⟨v4, hvf4, hvb4, hr4⟩ := hrestCol v.val v3 s3 (by simp [s3])
  let s4 := Function.update (Function.update s3 .kT1 []) col (unary v.val ++ s3 col)
  have hs4_AdjT : s4 .kAdjT = ((encAdj adj).take (u.val * n + v.val)).reverse := by
    simp only [s4, s3, s2, s1, Function.update_of_ne hcol.2.2.1.symm,
      Function.update_of_ne hrow.2.2.1.symm,
      Function.update_of_ne (by decide : K.kAdjT ≠ K.kT1), Function.update_self, hAdjT,
      List.append_nil]
    rw [List.take_add, List.reverse_append]
  have hno_comma : ∀ c ∈ ((encAdj adj).take (u.val * n + v.val)).reverse, c ≠ Γ'.comma := by
    intro c hc
    rw [List.mem_reverse] at hc
    obtain ⟨b, rfl⟩ := encAdj_mem_bit adj (List.mem_of_mem_take hc)
    intro h; cases h
  obtain ⟨v5, hvf5, hvb5, hr5⟩ := reaches_getAdjRestore r v4 s4
    ((encAdj adj).take (u.val * n + v.val)).reverse hs4_AdjT hno_comma
  have hbit_eq : v5.bit = adj u v := by
    rw [hvb5, hvb4, hvb3, List.drop_drop, encAdj_drop_head adj u v]
    cases adj u v <;> rfl
  have hfin : Function.update (Function.update s4 .kAdjT []) .kAdj
      (((encAdj adj).take (u.val * n + v.val)).reverse.reverse ++ s4 .kAdj) = s := by
    funext j
    by_cases hj1 : j = .kAdj
    · subst j
      have hs4_a : s4 .kAdj = (encAdj adj).drop (u.val * n + v.val) := by
        simp only [s4, s3, Function.update_of_ne hcol.2.1.symm,
          Function.update_of_ne (by decide : K.kAdj ≠ K.kT1),
          Function.update_of_ne (by decide : K.kAdj ≠ K.kAdjT),
          Function.update_self, List.drop_drop]
      rw [Function.update_self, hs4_a, List.reverse_reverse, List.take_append_drop, hAdj]
    · by_cases hj2 : j = .kAdjT
      · subst j; simp [hAdjT, hj1]
      · by_cases hj3 : j = col
        · subst j; simp [s4, s3, hj1, hj2, hcol.2.2.2.1, hC]
        · by_cases hj4 : j = .kT1
          · subst j; simp [s4, hT1, hj1, hj2, hj3]
          · by_cases hj5 : j = row
            · subst j; simp [s4, s3, s2, s1, hj1, hj2, hj3, hj4, hR]
            · simp [s4, s3, s2, s1, hj1, hj2, hj3, hj4, hj5]
  rw [hfin] at hr5
  refine ⟨v5, hvf5.trans (hvf4.trans (hvf3.trans (hvf2.trans hvf1))), hbit_eq, ?_⟩
  have htot := (((hr1.trans hr2).trans hr3).trans hr4).trans hr5
  have htake_le : ((encAdj adj).take (u.val * n + v.val)).reverse.length ≤ n * n := by
    rw [List.length_reverse, List.length_take, encAdj_length]
    exact min_le_right _ _
  have hu := u.isLt; have hv := v.isLt
  exact htot.mono (by nlinarith)

private lemma reaches_getPerm {idx dst : K}
    (hidx : idx ≠ .kPerm ∧ idx ≠ .kPermT ∧ idx ≠ .kT1)
    (hdst : dst ≠ .kPerm ∧ dst ≠ .kPermT ∧ dst ≠ .kT1)
    (hid : idx ≠ dst) (r : Ret) (v0 : Reg) (s : K → List Γ')
    (L : List ℕ) (i : ℕ) (hi : i < L.length)
    (hP : s .kPerm = encPermList L) (hPT : s .kPermT = [])
    (hI : s idx = unary i) (hD : s dst = []) (hT1 : s .kT1 = []) :
    ∃ v', v'.flag = v0.flag ∧
      Reaches ⟨some (.getPermIdx idx dst r), v0, s⟩
        ⟨some (.ret r), v', Function.update s dst (unary L[i])⟩
        (4 * ((encPermList L).length + i + 1)) := by
  have hskipOne : ∀ (x : ℕ) (rest : List Γ') (vr : Reg) (st : K → List Γ'),
      st .kPerm = unary x ++ [Γ'.comma] ++ rest →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getPermSkip idx dst r), vr, st⟩
          ⟨some (.getPermIdx idx dst r), vr',
            Function.update (Function.update st .kPerm rest) .kPermT
              ((unary x ++ [Γ'.comma]).reverse ++ st .kPermT)⟩
          (x + 1) := by
    intro x
    induction x with
    | zero =>
      intro rest vr st hPm
      refine ⟨{ vr with sym := .comma }, rfl, ?_⟩
      have hstep : TM2.step fastProg ⟨some (.getPermSkip idx dst r), vr, st⟩ =
          some ⟨some (.getPermIdx idx dst r), { vr with sym := .comma },
            Function.update (Function.update st .kPerm rest) .kPermT
              ((unary 0 ++ [Γ'.comma]).reverse ++ st .kPermT)⟩ := by
        simp [TM2.step, fastProg, TM2.stepAux, hPm, unary]
      simpa using Reaches.step hstep
    | succ x ih =>
      intro rest vr st hPm
      let st1 := Function.update (Function.update st .kPerm (unary x ++ [Γ'.comma] ++ rest))
        .kPermT (Γ'.blank :: st .kPermT)
      have hstep : TM2.step fastProg ⟨some (.getPermSkip idx dst r), vr, st⟩ =
          some ⟨some (.getPermSkip idx dst r), { vr with sym := .blank }, st1⟩ := by
        have hbc : (Γ'.blank == Γ'.comma) = false := rfl
        simp [TM2.step, fastProg, TM2.stepAux, hPm, unary_succ, hbc, st1]
      obtain ⟨vr', hvf, hr⟩ := ih rest { vr with sym := .blank } st1 (by simp [st1])
      refine ⟨vr', hvf, ?_⟩
      have hupd :
          Function.update (Function.update st1 .kPerm rest) .kPermT
            ((unary x ++ [Γ'.comma]).reverse ++ st1 .kPermT) =
          Function.update (Function.update st .kPerm rest) .kPermT
            ((unary (x + 1) ++ [Γ'.comma]).reverse ++ st .kPermT) := by
        funext j
        by_cases hj1 : j = .kPermT
        · subst j
          simp only [Function.update_self, st1, unary]
          rw [List.replicate_succ, List.cons_append, List.reverse_cons, List.append_assoc,
            List.singleton_append]
        · by_cases hj2 : j = .kPerm
          · subst j; simp [st1, hj1]
          · simp [st1, hj1, hj2]
      rw [hupd] at hr
      simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr
  have hskipLoop : ∀ (k a : ℕ) (M : List ℕ) (vr : Reg) (st : K → List Γ'),
      k ≤ M.length → st idx = unary k → st .kT1 = unary a → st .kPerm = encPermList M →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getPermIdx idx dst r), vr, st⟩
          ⟨some (.getPermRestIdx idx dst r), vr',
            Function.update (Function.update (Function.update (Function.update st idx [])
              .kT1 (unary (k + a))) .kPerm (encPermList (M.drop k)))
              .kPermT ((encPermList (M.take k)).reverse ++ st .kPermT)⟩
          ((encPermList (M.take k)).length + k + 1) := by
    intro k
    induction k with
    | zero =>
      intro a M vr st _ hIk hT1a hPm
      refine ⟨{ vr with bit := false }, rfl, ?_⟩
      have hstep : TM2.step fastProg ⟨some (.getPermIdx idx dst r), vr, st⟩ =
          some ⟨some (.getPermRestIdx idx dst r), { vr with bit := false },
            Function.update (Function.update (Function.update (Function.update st idx [])
              .kT1 (unary (0 + a))) .kPerm (encPermList (M.drop 0)))
              .kPermT ((encPermList (M.take 0)).reverse ++ st .kPermT)⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hIk, unary, List.replicate_zero,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, Nat.zero_add,
          List.drop_zero, List.take_zero, encPermList, List.reverse_nil, List.nil_append]
        congr 2; funext j
        by_cases hj1 : j = .kPermT
        · subst j; simp [hidx.2.1.symm]
        · by_cases hj2 : j = .kPerm
          · subst j; simp [hPm, hj1, hidx.1.symm]
          · by_cases hj3 : j = .kT1
            · subst j; simp [hT1a, unary, hj1, hj2, hidx.2.2.symm]
            · by_cases hj4 : j = idx
              · subst j; simp [hj1, hj2, hj3]
              · simp [hj1, hj2, hj3, hj4]
      simpa [encPermList] using Reaches.step hstep
    | succ k ih =>
      intro a M vr st hkle hIk hT1a hPm
      cases M with
      | nil => simp at hkle
      | cons x xs =>
        let st1 := Function.update (Function.update st idx (unary k)) .kT1 (unary (a + 1))
        have hstep1 : TM2.step fastProg ⟨some (.getPermIdx idx dst r), vr, st⟩ =
            some ⟨some (.getPermSkip idx dst r), { vr with bit := true }, st1⟩ := by
          simp [TM2.step, fastProg, TM2.stepAux, hIk, hT1a, unary_succ, hidx.2.2.symm, st1]
        have hst1_P : st1 .kPerm = unary x ++ [Γ'.comma] ++ encPermList xs := by
          simpa [st1, hidx.1.symm, encPermList] using hPm
        obtain ⟨vr1, hvf1, hr1⟩ := hskipOne x (encPermList xs) { vr with bit := true } st1 hst1_P
        let st2 := Function.update (Function.update st1 .kPerm (encPermList xs)) .kPermT
          ((unary x ++ [Γ'.comma]).reverse ++ st1 .kPermT)
        obtain ⟨vr2, hvf2, hr2⟩ := ih (a + 1) xs vr1 st2 (by simp at hkle; omega)
          (by simp [st2, st1, hidx.1, hidx.2.1, hidx.2.2]) (by simp [st2, st1]) (by simp [st2])
        refine ⟨vr2, hvf2.trans hvf1, ?_⟩
        have hupd :
            Function.update (Function.update (Function.update (Function.update st2 idx [])
              .kT1 (unary (k + (a + 1)))) .kPerm (encPermList (xs.drop k)))
              .kPermT ((encPermList (xs.take k)).reverse ++ st2 .kPermT) =
            Function.update (Function.update (Function.update (Function.update st idx [])
              .kT1 (unary (k + 1 + a))) .kPerm (encPermList ((x :: xs).drop (k + 1))))
              .kPermT ((encPermList ((x :: xs).take (k + 1))).reverse ++ st .kPermT) := by
          funext j
          by_cases hj1 : j = .kPermT
          · subst j
            have hst2_PT : st2 .kPermT = (unary x ++ [Γ'.comma]).reverse ++ st .kPermT := by
              simp [st2, st1, hidx.2.1.symm]
            rw [Function.update_self, Function.update_self, hst2_PT]
            simp only [List.take_succ_cons, encPermList, List.reverse_append, List.append_assoc]
          · by_cases hj2 : j = .kPerm
            · subst j; simp [hj1]
            · by_cases hj3 : j = .kT1
              · subst j; simp only [Function.update_of_ne hj1, Function.update_of_ne hj2, Function.update_self]
                congr 1; omega
              · by_cases hj4 : j = idx
                · subst j; simp [hj1, hj2, hj3]
                · simp [st2, st1, hj1, hj2, hj3, hj4]
        rw [hupd] at hr2
        have hlen : (encPermList ((x :: xs).take (k + 1))).length =
            x + 1 + (encPermList (xs.take k)).length := by
          simp [encPermList, unary_length]; omega
        exact ((Reaches.step hstep1).trans (hr1.trans hr2)).mono (by omega)
  have hrestIdx : ∀ (k : ℕ) (vr : Reg) (st : K → List Γ'),
      st .kT1 = unary k →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getPermRestIdx idx dst r), vr, st⟩
          ⟨some (.getPermRead dst r), vr',
            Function.update (Function.update st .kT1 []) idx (unary k ++ st idx)⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro vr st hT1k
      refine ⟨{ vr with bit := false }, rfl, ?_⟩
      have hstep : TM2.step fastProg ⟨some (.getPermRestIdx idx dst r), vr, st⟩ =
          some ⟨some (.getPermRead dst r), { vr with bit := false },
            Function.update (Function.update st .kT1 []) idx (unary 0 ++ st idx)⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hT1k, unary, List.replicate_zero,
          List.head?_nil, Option.isSome_none, cond_false, List.tail_nil, List.nil_append]
        congr 2; funext j
        by_cases hj1 : j = idx
        · subst j; simp [hidx.2.2]
        · by_cases hj2 : j = .kT1
          · subst j; simp [hj1]
          · simp [hj1, hj2]
      simpa using Reaches.step hstep
    | succ k ih =>
      intro vr st hT1k
      let st1 := Function.update (Function.update st .kT1 (unary k)) idx (Γ'.blank :: st idx)
      have hstep : TM2.step fastProg ⟨some (.getPermRestIdx idx dst r), vr, st⟩ =
          some ⟨some (.getPermRestIdx idx dst r), { vr with bit := true }, st1⟩ := by
        simp [TM2.step, fastProg, TM2.stepAux, hT1k, unary_succ, hidx.2.2, st1]
      obtain ⟨vr', hvf, hr⟩ := ih { vr with bit := true } st1 (by simp [st1, hidx.2.2.symm])
      refine ⟨vr', hvf, ?_⟩
      have hupd : Function.update (Function.update st1 .kT1 []) idx (unary k ++ st1 idx) =
          Function.update (Function.update st .kT1 []) idx (unary (k + 1) ++ st idx) := by
        funext j
        by_cases hj1 : j = idx
        · subst j; simp only [Function.update_self, st1, unary]
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        · by_cases hj2 : j = .kT1
          · subst j; simp [st1, hj1]
          · simp [st1, hj1, hj2]
      rw [hupd] at hr
      simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr
  have hread : ∀ (x : ℕ) (rest : List Γ') (vr : Reg) (st : K → List Γ'),
      st .kPerm = unary x ++ [Γ'.comma] ++ rest →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getPermRead dst r), vr, st⟩
          ⟨some (.getPermRestore r), vr',
            Function.update (Function.update (Function.update st .kPerm rest)
              .kPermT ((unary x ++ [Γ'.comma]).reverse ++ st .kPermT))
              dst (unary x ++ st dst)⟩
          (x + 1) := by
    intro x
    induction x with
    | zero =>
      intro rest vr st hPm
      refine ⟨{ vr with sym := .comma }, rfl, ?_⟩
      have hstep : TM2.step fastProg ⟨some (.getPermRead dst r), vr, st⟩ =
          some ⟨some (.getPermRestore r), { vr with sym := .comma },
            Function.update (Function.update (Function.update st .kPerm rest)
              .kPermT ((unary 0 ++ [Γ'.comma]).reverse ++ st .kPermT))
              dst (unary 0 ++ st dst)⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hPm, unary, List.replicate_zero,
          List.nil_append, List.cons_append, List.head?_cons, Option.getD_some,
          Function.update_of_ne (by decide : K.kPermT ≠ K.kPerm), beq_self_eq_true, cond_true,
          List.tail_cons, List.reverse_cons, List.reverse_nil]
        congr 2; funext j
        by_cases hj1 : j = dst
        · subst j; simp [hdst.1, hdst.2.1]
        · by_cases hj2 : j = .kPermT
          · subst j; simp [hj1]
          · by_cases hj3 : j = .kPerm
            · subst j; simp [hj1, hj2]
            · simp [hj1, hj2, hj3]
      simpa using Reaches.step hstep
    | succ x ih =>
      intro rest vr st hPm
      let st1 := Function.update (Function.update (Function.update st .kPerm
        (unary x ++ [Γ'.comma] ++ rest)) .kPermT (Γ'.blank :: st .kPermT))
        dst (Γ'.blank :: st dst)
      have hstep : TM2.step fastProg ⟨some (.getPermRead dst r), vr, st⟩ =
          some ⟨some (.getPermRead dst r), { vr with sym := .blank }, st1⟩ := by
        have hbc : (Γ'.blank == Γ'.comma) = false := rfl
        simp [TM2.step, fastProg, TM2.stepAux, hPm, unary_succ, hbc, hdst.1, hdst.2.1, st1]
      obtain ⟨vr', hvf, hr⟩ := ih rest { vr with sym := .blank } st1 (by simp [st1, hdst.1.symm])
      refine ⟨vr', hvf, ?_⟩
      have hupd :
          Function.update (Function.update (Function.update st1 .kPerm rest)
            .kPermT ((unary x ++ [Γ'.comma]).reverse ++ st1 .kPermT))
            dst (unary x ++ st1 dst) =
          Function.update (Function.update (Function.update st .kPerm rest)
            .kPermT ((unary (x + 1) ++ [Γ'.comma]).reverse ++ st .kPermT))
            dst (unary (x + 1) ++ st dst) := by
        funext j
        by_cases hj1 : j = dst
        · subst j; simp only [Function.update_self, st1, unary]
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        · by_cases hj2 : j = .kPermT
          · subst j
            simp only [Function.update_of_ne hj1, Function.update_self, st1,
              Function.update_of_ne hdst.2.1.symm, unary]
            rw [List.replicate_succ, List.cons_append, List.reverse_cons, List.append_assoc,
              List.singleton_append]
          · by_cases hj3 : j = .kPerm
            · subst j; simp [hj1, hj2]
            · simp [st1, hj1, hj2, hj3]
      rw [hupd] at hr
      simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr
  have hrestore : ∀ (M : List Γ') (vr : Reg) (st : K → List Γ'),
      st .kPermT = M →
      ∃ vr', vr'.flag = vr.flag ∧
        Reaches ⟨some (.getPermRestore r), vr, st⟩
          ⟨some (.ret r), vr',
            Function.update (Function.update st .kPermT []) .kPerm (M.reverse ++ st .kPerm)⟩
          (M.length + 1) := by
    intro M
    induction M with
    | nil =>
      intro vr st hPTm
      refine ⟨{ vr with bit := false }, rfl, ?_⟩
      have hstep : TM2.step fastProg ⟨some (.getPermRestore r), vr, st⟩ =
          some ⟨some (.ret r), { vr with bit := false },
            Function.update (Function.update st .kPermT []) .kPerm (st .kPerm)⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hPTm, List.head?_nil, cond_false, List.tail_nil]
        congr 2; funext j
        by_cases hj1 : j = .kPerm
        · subst j; simp
        · by_cases hj2 : j = .kPermT
          · subst j; simp [hj1]
          · simp [hj1, hj2]
      simpa using Reaches.step hstep
    | cons c cs ih =>
      intro vr st hPTm
      let st1 := Function.update (Function.update st .kPermT cs) .kPerm (c :: st .kPerm)
      have hstep : TM2.step fastProg ⟨some (.getPermRestore r), vr, st⟩ =
          some ⟨some (.getPermRestore r), { vr with bit := true, sym := c }, st1⟩ := by
        simp [TM2.step, fastProg, TM2.stepAux, hPTm, st1]
      obtain ⟨vr', hvf, hr⟩ := ih { vr with bit := true, sym := c } st1 (by simp [st1])
      refine ⟨vr', hvf, ?_⟩
      have hupd :
          Function.update (Function.update st1 .kPermT []) .kPerm (cs.reverse ++ st1 .kPerm) =
          Function.update (Function.update st .kPermT []) .kPerm ((c :: cs).reverse ++ st .kPerm) := by
        funext j
        by_cases hj1 : j = .kPerm
        · subst j; simp [st1]
        · by_cases hj2 : j = .kPermT
          · subst j; simp [st1, hj1]
          · simp [st1, hj1, hj2]
      rw [hupd] at hr
      simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr
  -- Chain all 4 stages of getPerm:
  obtain ⟨v1, hvf1, hr1⟩ := hskipLoop i 0 L v0 s (le_of_lt hi) hI hT1 hP
  let s1 := Function.update (Function.update (Function.update (Function.update s idx [])
    .kT1 (unary (i + 0))) .kPerm (encPermList (L.drop i)))
    .kPermT ((encPermList (L.take i)).reverse ++ s .kPermT)
  obtain ⟨v2, hvf2, hr2⟩ := hrestIdx i v1 s1 (by simp [s1])
  let s2 := Function.update (Function.update s1 .kT1 []) idx (unary i ++ s1 idx)
  have hdrop_eq : L.drop i = L[i] :: L.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hs2_P : s2 .kPerm = unary L[i] ++ [Γ'.comma] ++ encPermList (L.drop (i + 1)) := by
    simp only [s2, s1, Function.update_of_ne hidx.1.symm,
      Function.update_of_ne (by decide : K.kPerm ≠ K.kT1),
      Function.update_of_ne (by decide : K.kPerm ≠ K.kPermT), Function.update_self,
      hdrop_eq, encPermList]
  obtain ⟨v3, hvf3, hr3⟩ := hread L[i] (encPermList (L.drop (i + 1))) v2 s2 hs2_P
  let s3 := Function.update (Function.update (Function.update s2 .kPerm (encPermList (L.drop (i + 1))))
    .kPermT ((unary L[i] ++ [Γ'.comma]).reverse ++ s2 .kPermT)) dst (unary L[i] ++ s2 dst)
  have henc_split : encPermList L =
      encPermList (L.take i) ++ (unary L[i] ++ [Γ'.comma]) ++ encPermList (L.drop (i + 1)) := by
    have hL : L = L.take i ++ L[i] :: L.drop (i + 1) := by
      rw [← hdrop_eq, List.take_append_drop]
    have hmap : ∀ A B : List ℕ, encPermList (A ++ B) = encPermList A ++ encPermList B := by
      intro A B; induction A with
      | nil => simp [encPermList]
      | cons a as ih => simp [encPermList, ih, List.append_assoc]
    conv_lhs => rw [hL]
    rw [hmap, encPermList]
    simp [List.append_assoc]
  have hs3_PT : s3 .kPermT = (encPermList (L.take i) ++ (unary L[i] ++ [Γ'.comma])).reverse := by
    simp only [s3, s2, s1, Function.update_of_ne hdst.2.1.symm,
      Function.update_of_ne hidx.2.1.symm,
      Function.update_of_ne (by decide : K.kPermT ≠ K.kT1), Function.update_self, hPT,
      List.append_nil, List.reverse_append]
  obtain ⟨v4, hvf4, hr4⟩ := hrestore _ v3 s3 hs3_PT
  have hfin : Function.update (Function.update s3 .kPermT []) .kPerm
      ((encPermList (L.take i) ++ (unary L[i] ++ [Γ'.comma])).reverse.reverse ++ s3 .kPerm) =
      Function.update s dst (unary L[i]) := by
    funext j
    by_cases hj1 : j = .kPerm
    · subst j
      have hs3_P : s3 .kPerm = encPermList (L.drop (i + 1)) := by
        simp [s3, hdst.1.symm]
      rw [Function.update_self, Function.update_of_ne hdst.1.symm, hs3_P,
        List.reverse_reverse, hP, henc_split]
    · by_cases hj2 : j = .kPermT
      · subst j; simp [hPT, hdst.2.1.symm, hj1]
      · by_cases hj3 : j = dst
        · subst j; simp [s3, s2, s1, hid.symm, hdst.1, hdst.2.1, hdst.2.2, hD, hj1, hj2]
        · by_cases hj4 : j = idx
          · subst j; simp [s3, s2, s1, hidx.1, hidx.2.1, hidx.2.2, hI, hj1, hj2, hj3]
          · by_cases hj5 : j = .kT1
            · subst j; simp [s3, s2, hT1, hj1, hj2, hj3, hj4]
            · simp [s3, s2, s1, hj1, hj2, hj3, hj4, hj5]
  rw [hfin] at hr4
  refine ⟨v4, hvf4.trans (hvf3.trans (hvf2.trans hvf1)), ?_⟩
  have htot := ((hr1.trans hr2).trans hr3).trans hr4
  have hlen_tot : (encPermList L).length =
      (encPermList (L.take i)).length + L[i] + 1 + (encPermList (L.drop (i + 1))).length := by
    rw [henc_split]; simp [unary_length]; omega
  have hrev_len : (encPermList (L.take i) ++ (unary L[i] ++ [Γ'.comma])).reverse.length =
      (encPermList (L.take i)).length + L[i] + 1 := by
    simp [unary_length]; omega
  exact htot.mono (by omega)

/-! ### Section 4: Phase 1 (Input Parsing) and Phase 4 (Output Encoding) -/

private def evalBits : List Bool → ℕ → ℕ
  | [], acc => acc
  | b :: bs, acc => evalBits bs (2 * acc + if b then 1 else 0)

private lemma evalBits_append (bs cs : List Bool) (acc : ℕ) :
    evalBits (bs ++ cs) acc = evalBits cs (evalBits bs acc) := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih => exact ih (2 * acc + if b then 1 else 0)

private lemma evalBits_posNum (p : PosNum) :
    evalBits (encodePosNum p).reverse 0 = (p : ℕ) := by
  induction p with
  | one => rfl
  | bit0 p ih =>
    simp only [encodePosNum, List.reverse_cons, evalBits_append, ih, evalBits,
      Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    change 2 * (p : ℕ) = (p : ℕ) + (p : ℕ)
    omega
  | bit1 p ih =>
    simp only [encodePosNum, List.reverse_cons, evalBits_append, ih, evalBits, ↓reduceIte]
    change 2 * (p : ℕ) + 1 = (p : ℕ) + (p : ℕ) + 1
    omega

private lemma evalBits_encodeNat (n : ℕ) :
    evalBits (encodeNat n).reverse 0 = n := by
  unfold encodeNat
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) h
      simpa using this
    subst hn; rfl
  | pos p =>
    have hn : (p : ℕ) = n := by
      have := congrArg (fun x : Num => (x : ℕ)) h
      simpa using this.symm
    rw [encodeNum, evalBits_posNum, hn]

private lemma posNum_toNat_inj : ∀ a b : PosNum, (a : ℕ) = (b : ℕ) → a = b
  | .one, .one, _ => rfl
  | .one, .bit0 q, h => by
    have : (PosNum.bit0 q : ℕ) = (q : ℕ) + (q : ℕ) := rfl
    have : 0 < (q : ℕ) := PosNum.cast_pos q
    change 1 = _ at h; omega
  | .one, .bit1 q, h => by
    have : (PosNum.bit1 q : ℕ) = (q : ℕ) + (q : ℕ) + 1 := rfl
    have : 0 < (q : ℕ) := PosNum.cast_pos q
    change 1 = _ at h; omega
  | .bit0 p, .one, h => by
    have : (PosNum.bit0 p : ℕ) = (p : ℕ) + (p : ℕ) := rfl
    have : 0 < (p : ℕ) := PosNum.cast_pos p
    change _ = 1 at h; omega
  | .bit1 p, .one, h => by
    have : (PosNum.bit1 p : ℕ) = (p : ℕ) + (p : ℕ) + 1 := rfl
    have : 0 < (p : ℕ) := PosNum.cast_pos p
    change _ = 1 at h; omega
  | .bit0 p, .bit0 q, h => by
    have hp : (PosNum.bit0 p : ℕ) = (p : ℕ) + (p : ℕ) := rfl
    have hq : (PosNum.bit0 q : ℕ) = (q : ℕ) + (q : ℕ) := rfl
    exact congrArg PosNum.bit0 (posNum_toNat_inj p q (by omega))
  | .bit0 p, .bit1 q, h => by
    have hp : (PosNum.bit0 p : ℕ) = (p : ℕ) + (p : ℕ) := rfl
    have hq : (PosNum.bit1 q : ℕ) = (q : ℕ) + (q : ℕ) + 1 := rfl
    omega
  | .bit1 p, .bit0 q, h => by
    have hp : (PosNum.bit1 p : ℕ) = (p : ℕ) + (p : ℕ) + 1 := rfl
    have hq : (PosNum.bit0 q : ℕ) = (q : ℕ) + (q : ℕ) := rfl
    omega
  | .bit1 p, .bit1 q, h => by
    have hp : (PosNum.bit1 p : ℕ) = (p : ℕ) + (p : ℕ) + 1 := rfl
    have hq : (PosNum.bit1 q : ℕ) = (q : ℕ) + (q : ℕ) + 1 := rfl
    exact congrArg PosNum.bit1 (posNum_toNat_inj p q (by omega))

private lemma num_toNat_inj : ∀ a b : Num, (a : ℕ) = (b : ℕ) → a = b
  | .zero, .zero, _ => rfl
  | .zero, .pos q, h => by
    have : 0 < (q : ℕ) := PosNum.cast_pos q
    change 0 = (q : ℕ) at h; omega
  | .pos p, .zero, h => by
    have : 0 < (p : ℕ) := PosNum.cast_pos p
    change (p : ℕ) = 0 at h; omega
  | .pos p, .pos q, h => congrArg Num.pos (posNum_toNat_inj p q h)

private lemma natCast_posNum (q : PosNum) : ((q : ℕ) : Num) = Num.pos q :=
  num_toNat_inj _ _ (by simp)

private lemma encodeNat_pos_eq (m : ℕ) (hm : 0 < m) :
    encodeNat m = decide (m % 2 = 1) :: encodeNat (m / 2) := by
  unfold encodeNat
  cases h : (m : Num) with
  | zero =>
    have hm0 : m = 0 := by
      have := congrArg (fun x : Num => (x : ℕ)) h
      simpa using this
    omega
  | pos p =>
    have hmp : (p : ℕ) = m := by
      have := congrArg (fun x : Num => (x : ℕ)) h
      simpa using this.symm
    cases p with
    | one =>
      have hm1 : m = 1 := by simpa using hmp.symm
      subst hm1; rfl
    | bit0 q =>
      have hq_nat : (PosNum.bit0 q : ℕ) = (q : ℕ) + (q : ℕ) := rfl
      have hm2 : m = 2 * (q : ℕ) := by omega
      have hdiv : ((m / 2 : ℕ) : Num) = Num.pos q := by
        have hq : m / 2 = (q : ℕ) := by omega
        rw [hq]; exact natCast_posNum q
      rw [hdiv]
      simp [encodeNum, encodePosNum, hm2]
    | bit1 q =>
      have hq_nat : (PosNum.bit1 q : ℕ) = (q : ℕ) + (q : ℕ) + 1 := rfl
      have hm2 : m = 2 * (q : ℕ) + 1 := by omega
      have hdiv : ((m / 2 : ℕ) : Num) = Num.pos q := by
        have hq : m / 2 = (q : ℕ) := by omega
        rw [hq]; exact natCast_posNum q
      rw [hdiv]
      simp [encodeNum, encodePosNum, hm2]

private lemma encodeNat_length_le (n : ℕ) : (encodeNat n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; rfl
    · rw [encodeNat_pos_eq n (Nat.pos_of_ne_zero h0), List.length_cons]
      have hsub := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide))
      omega

private lemma reaches_skipField (l lNext : Lab)
    (hprog : fastProg l =
      .pop .kIn (fun s o => { s with sym := o.getD .comma })
        (.branch (fun s => s.sym == .comma) (.goto (fun _ => lNext)) (.goto (fun _ => l))))
    (bs : List Bool) (rest : List Γ') (v : Reg) (s : K → List Γ')
    (hIn : s .kIn = bs.map Γ'.bit ++ [Γ'.comma] ++ rest) :
    ∃ v', Reaches ⟨some l, v, s⟩ ⟨some lNext, v', Function.update s .kIn rest⟩ (bs.length + 1) := by
  induction bs generalizing v s with
  | nil =>
    refine ⟨{ v with sym := .comma }, ?_⟩
    have hstep : TM2.step fastProg ⟨some l, v, s⟩ =
        some ⟨some lNext, { v with sym := .comma }, Function.update s .kIn rest⟩ := by
      simp [TM2.step, hprog, TM2.stepAux, hIn]
    simpa using Reaches.step hstep
  | cons b bs ih =>
    have hbc : (Γ'.bit b == Γ'.comma) = false := rfl
    have hstep : TM2.step fastProg ⟨some l, v, s⟩ =
        some ⟨some l, { v with sym := .bit b }, Function.update s .kIn (bs.map Γ'.bit ++ [Γ'.comma] ++ rest)⟩ := by
      simp [TM2.step, hprog, TM2.stepAux, hIn, hbc]
    obtain ⟨v', hr⟩ := ih { v with sym := .bit b } (Function.update s .kIn (bs.map Γ'.bit ++ [Γ'.comma] ++ rest)) (by simp)
    refine ⟨v', ?_⟩
    have hupd : Function.update (Function.update s .kIn (bs.map Γ'.bit ++ [Γ'.comma] ++ rest)) .kIn rest =
        Function.update s .kIn rest := Function.update_idem ..
    rw [hupd] at hr
    simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr

private lemma reaches_p1ReadN (bs : List Bool) (rest : List Γ') (v : Reg) (s : K → List Γ')
    (hIn : s .kIn = bs.map Γ'.bit ++ [Γ'.comma] ++ rest) :
    ∃ v', Reaches ⟨some .p1ReadN, v, s⟩
      ⟨some .p1DecN, v', Function.update (Function.update s .kIn rest) .kBin (bs.reverse.map Γ'.bit ++ s .kBin)⟩
      (bs.length + 1) := by
  induction bs generalizing v s with
  | nil =>
    refine ⟨{ v with sym := .comma }, ?_⟩
    have hstep : TM2.step fastProg ⟨some .p1ReadN, v, s⟩ =
        some ⟨some .p1DecN, { v with sym := .comma },
          Function.update (Function.update s .kIn rest) .kBin (s .kBin)⟩ := by
      simp only [TM2.step, fastProg, TM2.stepAux, hIn, List.map_nil, List.nil_append,
        List.cons_append, List.head?_cons, Option.getD_some, beq_self_eq_true, cond_true,
        List.tail_cons]
      congr 2; funext j
      by_cases hj1 : j = .kBin
      · subst j; simp
      · by_cases hj2 : j = .kIn
        · subst j; simp [hj1]
        · simp [hj1, hj2]
    simpa using Reaches.step hstep
  | cons b bs ih =>
    have hbc : (Γ'.bit b == Γ'.comma) = false := rfl
    let s1 := Function.update (Function.update s .kIn (bs.map Γ'.bit ++ [Γ'.comma] ++ rest))
      .kBin (Γ'.bit b :: s .kBin)
    have hstep : TM2.step fastProg ⟨some .p1ReadN, v, s⟩ =
        some ⟨some .p1ReadN, { v with sym := .bit b }, s1⟩ := by
      simp [TM2.step, fastProg, TM2.stepAux, hIn, hbc, s1]
    obtain ⟨v', hr⟩ := ih { v with sym := .bit b } s1 (by simp [s1])
    refine ⟨v', ?_⟩
    have hupd :
        Function.update (Function.update s1 .kIn rest) .kBin (bs.reverse.map Γ'.bit ++ s1 .kBin) =
        Function.update (Function.update s .kIn rest) .kBin ((b :: bs).reverse.map Γ'.bit ++ s .kBin) := by
      funext j
      by_cases hj1 : j = .kBin
      · subst j; simp [s1]
      · by_cases hj2 : j = .kIn
        · subst j; simp [s1, hj1]
        · simp [s1, hj1, hj2]
    rw [hupd] at hr
    simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr

private lemma reaches_p1DecN (bs : List Bool) (acc : ℕ) (v : Reg) (s : K → List Γ')
    (hBin : s .kBin = bs.map Γ'.bit) (hN : s .kN = unary acc) (hT1 : s .kT1 = []) :
    ∃ v', Reaches ⟨some .p1DecN, v, s⟩
      ⟨some (.revMove .kIn .kAdjT .p1RevAdj1), v',
        Function.update (Function.update s .kBin []) .kN (unary (evalBits bs acc))⟩
      ((bs.length + 1) * (4 * evalBits bs acc + 5)) := by
  have hdbl1 : ∀ (k a : ℕ) (vr : Reg) (st : K → List Γ'),
      st .kN = unary k → st .kT1 = unary a →
      ∃ vr', vr'.bit = vr.bit ∧
        Reaches ⟨some .p1Dbl1, vr, st⟩
          ⟨some .p1Dbl2, vr', Function.update (Function.update st .kN []) .kT1 (unary (2 * k + a))⟩
          (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro a vr st hNk hT1a
      refine ⟨{ vr with sym := .comma }, rfl, ?_⟩
      have hcb : (Γ'.comma == Γ'.blank) = false := rfl
      have hstep : TM2.step fastProg ⟨some .p1Dbl1, vr, st⟩ =
          some ⟨some .p1Dbl2, { vr with sym := .comma },
            Function.update (Function.update st .kN []) .kT1 (unary (2 * 0 + a))⟩ := by
        simp [TM2.step, fastProg, TM2.stepAux, hNk, hT1a, unary, hcb]
      simpa using Reaches.step hstep
    | succ k ih =>
      intro a vr st hNk hT1a
      let st1 := Function.update (Function.update st .kN (unary k)) .kT1 (unary (a + 2))
      have hstep : TM2.step fastProg ⟨some .p1Dbl1, vr, st⟩ =
          some ⟨some .p1Dbl1, { vr with sym := .blank }, st1⟩ := by
        simp [TM2.step, fastProg, TM2.stepAux, hNk, hT1a, unary_succ, st1]
      obtain ⟨vr', hvb, hr⟩ := ih (a + 2) { vr with sym := .blank } st1 (by simp [st1]) (by simp [st1])
      refine ⟨vr', hvb, ?_⟩
      have hupd : Function.update (Function.update st1 .kN []) .kT1 (unary (2 * k + (a + 2))) =
          Function.update (Function.update st .kN []) .kT1 (unary (2 * (k + 1) + a)) := by
        funext j
        by_cases hj1 : j = .kT1
        · subst j; simp only [Function.update_self]; congr 1; omega
        · by_cases hj2 : j = .kN
          · subst j; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hupd] at hr
      simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr
  have hdbl2 : ∀ (k : ℕ) (vr : Reg) (st : K → List Γ'),
      st .kT1 = unary k →
      ∃ vr', Reaches ⟨some .p1Dbl2, vr, st⟩
        ⟨some .p1DecN, vr',
          Function.update (Function.update st .kT1 []) .kN
            (unary (k + if vr.bit then 1 else 0) ++ st .kN)⟩
        (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro vr st hT1k
      refine ⟨{ vr with sym := .comma }, ?_⟩
      have hcb : (Γ'.comma == Γ'.blank) = false := rfl
      cases hb : vr.bit with
      | false =>
        have hstep : TM2.step fastProg ⟨some .p1Dbl2, vr, st⟩ =
            some ⟨some .p1DecN, { vr with sym := .comma },
              Function.update (Function.update st .kT1 []) .kN (unary 0 ++ st .kN)⟩ := by
          simp [TM2.step, fastProg, TM2.stepAux, hT1k, unary, hcb, hb]
        simpa [hb] using Reaches.step hstep
      | true =>
        have hstep : TM2.step fastProg ⟨some .p1Dbl2, vr, st⟩ =
            some ⟨some .p1DecN, { vr with sym := .comma },
              Function.update (Function.update st .kT1 []) .kN (unary 1 ++ st .kN)⟩ := by
          simp [TM2.step, fastProg, TM2.stepAux, hT1k, unary, hcb, hb]
        simpa [hb] using Reaches.step hstep
    | succ k ih =>
      intro vr st hT1k
      let st1 := Function.update (Function.update st .kT1 (unary k)) .kN (Γ'.blank :: st .kN)
      have hstep : TM2.step fastProg ⟨some .p1Dbl2, vr, st⟩ =
          some ⟨some .p1Dbl2, { vr with sym := .blank }, st1⟩ := by
        simp [TM2.step, fastProg, TM2.stepAux, hT1k, unary_succ, st1]
      obtain ⟨vr', hr⟩ := ih { vr with sym := .blank } st1 (by simp [st1])
      refine ⟨vr', ?_⟩
      have hupd :
          Function.update (Function.update st1 .kT1 []) .kN
            (unary (k + if vr.bit then 1 else 0) ++ st1 .kN) =
          Function.update (Function.update st .kT1 []) .kN
            (unary (k + 1 + if vr.bit then 1 else 0) ++ st .kN) := by
        funext j
        by_cases hj1 : j = .kN
        · subst j
          simp only [Function.update_self, st1, unary]
          rw [show k + 1 + (if vr.bit then 1 else 0) = (k + if vr.bit then 1 else 0) + 1 by omega,
            List.replicate_succ', List.append_assoc, List.singleton_append]
        · by_cases hj2 : j = .kT1
          · subst j; simp [st1, hj1]
          · simp [st1, hj1, hj2]
      rw [hupd] at hr
      simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr
  have heval_ge : ∀ (l : List Bool) (a : ℕ), a ≤ evalBits l a := by
    intro l
    induction l with
    | nil => intro a; exact le_rfl
    | cons b l ih => intro a; exact le_trans (by omega) (ih _)
  induction bs generalizing acc v s with
  | nil =>
    refine ⟨{ v with sym := .comma }, ?_⟩
    have hstep : TM2.step fastProg ⟨some .p1DecN, v, s⟩ =
        some ⟨some (.revMove .kIn .kAdjT .p1RevAdj1), { v with sym := .comma },
          Function.update (Function.update s .kBin []) .kN (unary acc)⟩ := by
      simp [TM2.step, fastProg, TM2.stepAux, hBin, hN]
    exact (Reaches.step hstep).mono (by simp [evalBits])
  | cons b bs ih =>
    have hbc : (Γ'.bit b == Γ'.comma) = false := rfl
    have hbb : (Γ'.bit b == Γ'.bit true) = b := by cases b <;> rfl
    let s1 := Function.update s .kBin (bs.map Γ'.bit)
    have hstep1 : TM2.step fastProg ⟨some .p1DecN, v, s⟩ =
        some ⟨some .p1Dbl1, { v with sym := .bit b, bit := b }, s1⟩ := by
      simp [TM2.step, fastProg, TM2.stepAux, hBin, hbc, hbb, s1]
    obtain ⟨v1, hvb1, hr1⟩ := hdbl1 acc 0 { v with sym := .bit b, bit := b } s1
      (by simp [s1, hN]) (by simp [s1, hT1, unary])
    let s2 := Function.update (Function.update s1 .kN []) .kT1 (unary (2 * acc + 0))
    obtain ⟨v2, hr2⟩ := hdbl2 (2 * acc) v1 s2 (by simp [s2])
    let s3 := Function.update (Function.update s2 .kT1 []) .kN
      (unary (2 * acc + if v1.bit then 1 else 0) ++ s2 .kN)
    have hacc' : 2 * acc + (if v1.bit then 1 else 0) = 2 * acc + if b then 1 else 0 := by rw [hvb1]
    have hs3_Bin : s3 .kBin = bs.map Γ'.bit := by simp [s3, s2, s1]
    have hs3_N : s3 .kN = unary (2 * acc + if b then 1 else 0) := by
      simp [s3, s2, hacc']
    have hs3_T1 : s3 .kT1 = [] := by simp [s3]
    obtain ⟨v3, hr3⟩ := ih (2 * acc + if b then 1 else 0) v2 s3 hs3_Bin hs3_N hs3_T1
    refine ⟨v3, ?_⟩
    have hupd : Function.update (Function.update s3 .kBin []) .kN
        (unary (evalBits bs (2 * acc + if b then 1 else 0))) =
        Function.update (Function.update s .kBin []) .kN
          (unary (evalBits (b :: bs) acc)) := by
      funext j
      by_cases hj1 : j = .kN
      · subst j; rfl
      · by_cases hj2 : j = .kBin
        · subst j; simp [hj1]
        · by_cases hj3 : j = .kT1
          · subst j; simp [s3, hT1, hj1, hj2]
          · simp [s3, s2, s1, hj1, hj2, hj3]
    rw [hupd] at hr3
    have hev_cons : evalBits (b :: bs) acc = evalBits bs (2 * acc + if b then 1 else 0) := rfl
    have hge : 2 * acc + (if b then 1 else 0) ≤ evalBits bs (2 * acc + if b then 1 else 0) :=
      heval_ge bs _
    have hacc_le : acc ≤ evalBits bs (2 * acc + if b then 1 else 0) := by omega
    have htot := ((Reaches.step hstep1).trans (hr1.trans hr2)).trans hr3
    rw [hev_cons]
    exact htot.mono (by simp only [List.length_cons]; nlinarith)

private lemma reaches_phase1 (ε : Tolerance) (input : Input) :
    let w := encodeInput ε input
    let s0 : K → List Γ' := fun k => match k with
      | .kN => unary input.1
      | .kAdj => encAdj input.2
      | _ => []
    ∃ v', Reaches (initList fastTM w) ⟨some .p2LoopU, v', s0⟩
      (4 * w.length + 10 * (input.1 + 1) ^ 2 + 20) := by
  intro w s0
  have hinit : initList fastTM w =
      ⟨some .p1Skip1, initReg, Function.update (fun _ => []) .kIn w⟩ := by
    dsimp only [initList, fastTM]
    congr 1; funext k
    by_cases hk : k = .kIn
    · subst k; rfl
    · simp only [hk, ↓reduceDIte]
      exact (Function.update_of_ne hk w (fun _ => [])).symm
  rw [hinit]
  let r2 := (encodeNat input.1).map Γ'.bit ++ [Γ'.comma] ++ encAdj input.2
  let r1 := (encodeNat ε.val.den).map Γ'.bit ++ [Γ'.comma] ++ r2
  have hw_eq : w = (encodeNat ε.val.num.natAbs).map Γ'.bit ++ [Γ'.comma] ++ r1 := by
    simp only [w, r1, r2, encodeInput, encodeNatural, encAdj, List.append_assoc]
  let sBase : K → List Γ' := Function.update (fun _ => []) .kIn w
  obtain ⟨v1, hr1⟩ := reaches_skipField .p1Skip1 .p1Skip2 rfl (encodeNat ε.val.num.natAbs) r1 initReg sBase
    (by simp [sBase, hw_eq])
  let s1 := Function.update sBase .kIn r1
  obtain ⟨v2, hr2⟩ := reaches_skipField .p1Skip2 .p1ReadN rfl (encodeNat ε.val.den) r2 v1 s1 (by simp [s1, r1])
  let s2 := Function.update s1 .kIn r2
  obtain ⟨v3, hr3⟩ := reaches_p1ReadN (encodeNat input.1) (encAdj input.2) v2 s2 (by simp [s2, r2])
  let s3 := Function.update (Function.update s2 .kIn (encAdj input.2)) .kBin
    ((encodeNat input.1).reverse.map Γ'.bit ++ s2 .kBin)
  have hs3_Bin : s3 .kBin = (encodeNat input.1).reverse.map Γ'.bit := by
    simp [s3, s2, s1, sBase]
  obtain ⟨v4, hr4⟩ := reaches_p1DecN (encodeNat input.1).reverse 0 v3 s3 hs3_Bin
    (by simp [s3, s2, s1, sBase, unary]) (by simp [s3, s2, s1, sBase])
  let s4 := Function.update (Function.update s3 .kBin []) .kN
    (unary (evalBits (encodeNat input.1).reverse 0))
  obtain ⟨v5, _, hr5⟩ := reaches_revMove (by decide : K.kIn ≠ K.kAdjT) .p1RevAdj1 v4 s4
  let s5 := Function.update (Function.update s4 .kIn []) .kAdjT ((s4 .kIn).reverse ++ s4 .kAdjT)
  have hstep5 : TM2.step fastProg ⟨some (.ret .p1RevAdj1), v5, s5⟩ =
      some ⟨some (.revMove .kAdjT .kAdj .p1RevAdj2), v5, s5⟩ := rfl
  obtain ⟨v6, _, hr6⟩ := reaches_revMove (by decide : K.kAdjT ≠ K.kAdj) .p1RevAdj2 v5 s5
  let s6 := Function.update (Function.update s5 .kAdjT []) .kAdj ((s5 .kAdjT).reverse ++ s5 .kAdj)
  have hstep6 : TM2.step fastProg ⟨some (.ret .p1RevAdj2), v6, s6⟩ =
      some ⟨some .p2LoopU, v6, s6⟩ := rfl
  have hs6_eq : s6 = s0 := by
    funext k
    cases k <;> simp [s6, s5, s4, s3, s2, s1, sBase, s0, evalBits_encodeNat]
  refine ⟨v6, ?_⟩
  have htot := (((((hr1.trans hr2).trans hr3).trans hr4).trans hr5).trans (Reaches.step hstep5)).trans
    (hr6.trans (Reaches.step hstep6))
  rw [hs6_eq] at htot
  have hw_len : w.length = (encodeNat ε.val.num.natAbs).length + 1 +
      ((encodeNat ε.val.den).length + 1) + ((encodeNat input.1).length + 1) +
      (encAdj input.2).length := by
    rw [hw_eq]; simp [r1, r2]; omega
  have h4in : (s4 .kIn).length = input.1 * input.1 := by
    simp [s4, s3, encAdj_length]
  have h5at : (s5 .kAdjT).length = input.1 * input.1 := by
    simp [s5, s4, s3, s2, s1, sBase, encAdj_length]
  have hnlen : (encodeNat input.1).length ≤ input.1 := encodeNat_length_le input.1
  have hev : evalBits (encodeNat input.1).reverse 0 = input.1 := evalBits_encodeNat input.1
  rw [hev, List.length_reverse] at htot
  rw [h4in] at htot
  rw [h5at] at htot
  exact htot.mono (by nlinarith)

/-! #### Phase 4: Output Encoding & Clean Halt -/

private lemma reaches_p4Halve (x : ℕ) (v : Reg) (s : K → List Γ')
    (hT1 : s .kT1 = unary x) (hT2 : s .kT2 = []) :
    ∃ v', Reaches ⟨some .p4Halve, v, s⟩
      ⟨some .p4EncLoop, v',
        Function.update (Function.update s .kT1 (unary (x / 2))) .kOutRev
          (Γ'.bit (decide (x % 2 = 1)) :: s .kOutRev)⟩
      (x + 3) := by
  have hloop : ∀ (k a : ℕ) (vr : Reg) (st : K → List Γ'),
      st .kT1 = unary k → st .kT2 = unary a →
      ∃ vr', Reaches ⟨some .p4Halve, vr, st⟩
        ⟨some (.revMove .kT2 .kT1 .p4HalveRev), vr',
          Function.update (Function.update (Function.update st .kT1 []) .kT2 (unary (k / 2 + a)))
            .kOutRev (Γ'.bit (decide (k % 2 = 1)) :: st .kOutRev)⟩
        (k / 2 + 1) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a vr st hT1k hT2a
      match k with
      | 0 =>
        refine ⟨{ vr with bit := false }, ?_⟩
        have hstep : TM2.step fastProg ⟨some .p4Halve, vr, st⟩ =
            some ⟨some (.revMove .kT2 .kT1 .p4HalveRev), { vr with bit := false },
              Function.update (Function.update (Function.update st .kT1 []) .kT2 (unary (0 / 2 + a)))
                .kOutRev (Γ'.bit false :: st .kOutRev)⟩ := by
          simp only [TM2.step, fastProg, TM2.stepAux, hT1k, unary, List.replicate_zero,
            List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
            Function.update_of_ne (by decide : K.kOutRev ≠ K.kT1), Nat.zero_div, Nat.zero_add]
          congr 2; funext j
          by_cases hj1 : j = .kOutRev
          · subst j; simp
          · by_cases hj2 : j = .kT2
            · subst j; simp [hT2a, unary, hj1]
            · by_cases hj3 : j = .kT1
              · subst j; simp [hj1, hj2]
              · simp [hj1, hj2, hj3]
        simpa using Reaches.step hstep
      | 1 =>
        refine ⟨{ vr with bit := false }, ?_⟩
        have hstep : TM2.step fastProg ⟨some .p4Halve, vr, st⟩ =
            some ⟨some (.revMove .kT2 .kT1 .p4HalveRev), { vr with bit := false },
              Function.update (Function.update (Function.update st .kT1 []) .kT2 (unary (1 / 2 + a)))
                .kOutRev (Γ'.bit true :: st .kOutRev)⟩ := by
          simp only [TM2.step, fastProg, TM2.stepAux, hT1k, unary, List.replicate_succ,
            List.replicate_zero, List.head?_cons, Option.isSome_some, cond_true, List.tail_cons,
            Function.update_self, List.head?_nil, Option.isSome_none, cond_false, List.tail_nil,
            Function.update_of_ne (by decide : K.kOutRev ≠ K.kT1), Nat.zero_add]
          congr 2; funext j
          by_cases hj1 : j = .kOutRev
          · subst j; simp
          · by_cases hj2 : j = .kT2
            · subst j; simp [hT2a, unary, hj1]
            · by_cases hj3 : j = .kT1
              · subst j; simp [hj1, hj2]
              · simp [hj1, hj2, hj3]
        simpa using Reaches.step hstep
      | k + 2 =>
        let st1 := Function.update (Function.update st .kT1 (unary k)) .kT2 (unary (a + 1))
        have hstep : TM2.step fastProg ⟨some .p4Halve, vr, st⟩ =
            some ⟨some .p4Halve, { vr with bit := true }, st1⟩ := by
          simp [TM2.step, fastProg, TM2.stepAux, hT1k, hT2a, unary_succ, st1]
        obtain ⟨vr', hr⟩ := ih k (by omega) (a + 1) { vr with bit := true } st1 (by simp [st1]) (by simp [st1])
        refine ⟨vr', ?_⟩
        have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
        have hmod : (k + 2) % 2 = k % 2 := by omega
        have hupd :
            Function.update (Function.update (Function.update st1 .kT1 []) .kT2 (unary (k / 2 + (a + 1))))
              .kOutRev (Γ'.bit (decide (k % 2 = 1)) :: st1 .kOutRev) =
            Function.update (Function.update (Function.update st .kT1 []) .kT2 (unary ((k + 2) / 2 + a)))
              .kOutRev (Γ'.bit (decide ((k + 2) % 2 = 1)) :: st .kOutRev) := by
          funext j
          by_cases hj1 : j = .kOutRev
          · subst j; simp [st1, hmod]
          · by_cases hj2 : j = .kT2
            · subst j; simp only [Function.update_of_ne hj1, Function.update_self]; congr 1; omega
            · by_cases hj3 : j = .kT1
              · subst j; simp [hj1, hj2]
              · simp [st1, hj1, hj2, hj3]
        rw [hupd] at hr
        exact (Reaches.step_trans hstep hr).mono (by omega)
  obtain ⟨v1, hr1⟩ := hloop x 0 v s hT1 hT2
  let s1 := Function.update (Function.update (Function.update s .kT1 []) .kT2 (unary (x / 2 + 0)))
    .kOutRev (Γ'.bit (decide (x % 2 = 1)) :: s .kOutRev)
  obtain ⟨v2, _, hr2⟩ := reaches_revMove (by decide : K.kT2 ≠ K.kT1) .p4HalveRev v1 s1
  let s2 := Function.update (Function.update s1 .kT2 []) .kT1 ((s1 .kT2).reverse ++ s1 .kT1)
  have hstep2 : TM2.step fastProg ⟨some (.ret .p4HalveRev), v2, s2⟩ =
      some ⟨some .p4EncLoop, v2, s2⟩ := rfl
  have hs2_eq : s2 = Function.update (Function.update s .kT1 (unary (x / 2))) .kOutRev
      (Γ'.bit (decide (x % 2 = 1)) :: s .kOutRev) := by
    funext j
    by_cases hj1 : j = .kOutRev
    · subst j; simp [s2, s1]
    · by_cases hj2 : j = .kT1
      · subst j; simp [s2, s1, unary_reverse]
      · by_cases hj3 : j = .kT2
        · subst j; simp [s2, hT2, hj1, hj2]
        · simp [s2, s1, hj1, hj2, hj3]
  refine ⟨v2, ?_⟩
  have htot := (hr1.trans hr2).trans (Reaches.step hstep2)
  rw [hs2_eq] at htot
  have hlen : (s1 .kT2).length = x / 2 := by simp [s1, unary_length]
  rw [hlen] at htot
  exact htot.mono (by omega)

private lemma flatMap_encodeNatural_length_le {n : ℕ} (M : List ℕ) (hB : ∀ x ∈ M, x ≤ n) :
    (M.flatMap encodeNatural).length ≤ M.length * (n + 1) := by
  induction M with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have hx : (encodeNatural x).length ≤ n + 1 := by
      simp only [encodeNatural, List.length_append, List.length_map, List.length_cons, List.length_nil]
      have := encodeNat_length_le x
      have := hB x (List.mem_cons_self ..)
      omega
    have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
    nlinarith

private lemma reaches_p4EncLoop (x : ℕ) (v : Reg) (s : K → List Γ')
    (hT1 : s .kT1 = unary x) (hT2 : s .kT2 = []) :
    ∃ v', Reaches ⟨some .p4EncLoop, v, s⟩
      ⟨some .p4Next, v',
        Function.update (Function.update s .kT1 []) .kOutRev ((encodeNatural x).reverse ++ s .kOutRev)⟩
      (8 * x + 2) := by
  induction x using Nat.strongRecOn generalizing v s with
  | ind x ih =>
    by_cases h0 : x = 0
    · subst h0
      refine ⟨{ v with bit := false }, ?_⟩
      have hstep : TM2.step fastProg ⟨some .p4EncLoop, v, s⟩ =
          some ⟨some .p4Next, { v with bit := false },
            Function.update (Function.update s .kT1 []) .kOutRev ((encodeNatural 0).reverse ++ s .kOutRev)⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hT1, unary, List.replicate_zero,
          List.head?_nil, Option.isSome_none, cond_false, encodeNatural, encodeNat, encodeNum,
          List.map_nil, List.nil_append, List.reverse_cons, List.reverse_nil, List.cons_append]
        congr 2; funext j
        by_cases hj1 : j = .kOutRev
        · subst j; simp
        · by_cases hj2 : j = .kT1
          · subst j; simp [hT1, unary, hj1]
          · simp [hj1, hj2]
      exact (Reaches.step hstep).mono (by omega)
    · have hpos : 0 < x := Nat.pos_of_ne_zero h0
      have hstep1 : TM2.step fastProg ⟨some .p4EncLoop, v, s⟩ =
          some ⟨some .p4Halve, { v with bit := true }, s⟩ := by
        cases x with
        | zero => omega
        | succ k => simp [TM2.step, fastProg, TM2.stepAux, hT1, unary_succ]
      obtain ⟨v1, hr1⟩ := reaches_p4Halve x { v with bit := true } s hT1 hT2
      let s1 := Function.update (Function.update s .kT1 (unary (x / 2))) .kOutRev
        (Γ'.bit (decide (x % 2 = 1)) :: s .kOutRev)
      obtain ⟨v2, hr2⟩ := ih (x / 2) (Nat.div_lt_self hpos (by decide)) v1 s1
        (by simp [s1]) (by simp [s1, hT2])
      refine ⟨v2, ?_⟩
      have henc : (encodeNatural x).reverse =
          (encodeNatural (x / 2)).reverse ++ [Γ'.bit (decide (x % 2 = 1))] := by
        simp only [encodeNatural, encodeNat_pos_eq x hpos, List.map_cons, List.cons_append,
          List.reverse_cons]
      have hupd :
          Function.update (Function.update s1 .kT1 []) .kOutRev ((encodeNatural (x / 2)).reverse ++ s1 .kOutRev) =
          Function.update (Function.update s .kT1 []) .kOutRev ((encodeNatural x).reverse ++ s .kOutRev) := by
        funext j
        by_cases hj1 : j = .kOutRev
        · subst j; simp [s1, henc]
        · by_cases hj2 : j = .kT1
          · subst j; simp [hj1]
          · simp [s1, hj1, hj2]
      rw [hupd] at hr2
      exact ((Reaches.step hstep1).trans (hr1.trans hr2)).mono (by omega)

private lemma reaches_phase4 (n : ℕ) (adj : Fin n → Fin n → Bool) (L : List ℕ)
    (v : Reg) (s : K → List Γ')
    (hs : s = fun k => match k with
      | .kN => unary n
      | .kAdj => encAdj adj
      | .kPerm => encPermList L
      | _ => [])
    (hB : ∀ x ∈ L, x ≤ n) :
    Reaches ⟨some .p4Next, v, s⟩ (haltList fastTM (L.flatMap encodeNatural))
      (12 * (L.length + 1) * (n + 1) + 4 * n * n + 20) := by
  have hread : ∀ (x : ℕ) (rest : List Γ') (vr : Reg) (st : K → List Γ'),
      st .kPerm = unary x ++ [Γ'.comma] ++ rest → st .kT1 = [] →
      ∃ vr', Reaches ⟨some .p4Read, vr, st⟩
        ⟨some .p4EncLoop, vr', Function.update (Function.update st .kPerm rest) .kT1 (unary x)⟩
        (x + 1) := by
    intro x rest vr st hPm hT1e
    have hloop : ∀ (k a : ℕ) (vr : Reg) (st : K → List Γ'),
        st .kPerm = unary k ++ [Γ'.comma] ++ rest → st .kT1 = unary a →
        ∃ vr', Reaches ⟨some .p4Read, vr, st⟩
          ⟨some .p4EncLoop, vr', Function.update (Function.update st .kPerm rest) .kT1 (unary (k + a))⟩
          (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro a vr st hPk hT1a
        refine ⟨{ vr with sym := .comma }, ?_⟩
        have hstep : TM2.step fastProg ⟨some .p4Read, vr, st⟩ =
            some ⟨some .p4EncLoop, { vr with sym := .comma },
              Function.update (Function.update st .kPerm rest) .kT1 (unary (0 + a))⟩ := by
          simp only [TM2.step, fastProg, TM2.stepAux, hPk, unary, List.replicate_zero,
            List.nil_append, List.cons_append, List.head?_cons, Option.getD_some,
            beq_self_eq_true, cond_true, List.tail_cons, Nat.zero_add]
          congr 2; funext j
          by_cases hj1 : j = .kT1
          · subst j; simp [hT1a, unary]
          · by_cases hj2 : j = .kPerm
            · subst j; simp [hj1]
            · simp [hj1, hj2]
        simpa using Reaches.step hstep
      | succ k ih =>
        intro a vr st hPk hT1a
        have hbc : (Γ'.blank == Γ'.comma) = false := rfl
        let st1 := Function.update (Function.update st .kPerm (unary k ++ [Γ'.comma] ++ rest))
          .kT1 (unary (a + 1))
        have hstep : TM2.step fastProg ⟨some .p4Read, vr, st⟩ =
            some ⟨some .p4Read, { vr with sym := .blank }, st1⟩ := by
          simp [TM2.step, fastProg, TM2.stepAux, hPk, hT1a, unary_succ, hbc, st1]
        obtain ⟨vr', hr⟩ := ih (a + 1) { vr with sym := .blank } st1 (by simp [st1]) (by simp [st1])
        refine ⟨vr', ?_⟩
        have hupd : Function.update (Function.update st1 .kPerm rest) .kT1 (unary (k + (a + 1))) =
            Function.update (Function.update st .kPerm rest) .kT1 (unary (k + 1 + a)) := by
          funext j
          by_cases hj1 : j = .kT1
          · subst j; simp only [Function.update_self]; congr 1; omega
          · by_cases hj2 : j = .kPerm
            · subst j; simp [hj1]
            · simp [st1, hj1, hj2]
        rw [hupd] at hr
        simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr
    simpa using hloop x 0 vr st hPm hT1e
  have hlist : ∀ (M : List ℕ) (vr : Reg) (st : K → List Γ'),
      (∀ x ∈ M, x ≤ n) → st .kPerm = encPermList M → st .kT1 = [] → st .kT2 = [] →
      ∃ vr', Reaches ⟨some .p4Next, vr, st⟩
        ⟨some (.clear .kN .p4CleanN), vr',
          Function.update (Function.update st .kPerm []) .kOutRev
            ((M.flatMap encodeNatural).reverse ++ st .kOutRev)⟩
        (M.length * (9 * n + 4) + 1) := by
    intro M
    induction M with
    | nil =>
      intro vr st _ hPm _ _
      refine ⟨{ vr with bit := false }, ?_⟩
      have hstep : TM2.step fastProg ⟨some .p4Next, vr, st⟩ =
          some ⟨some (.clear .kN .p4CleanN), { vr with bit := false },
            Function.update (Function.update st .kPerm []) .kOutRev (st .kOutRev)⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hPm, encPermList, List.head?_nil,
          Option.isSome_none, cond_false]
        congr 2; funext j
        by_cases hj1 : j = .kOutRev
        · subst j; simp
        · by_cases hj2 : j = .kPerm
          · subst j; simp [hPm, encPermList, hj1]
          · simp [hj1, hj2]
      simpa using Reaches.step hstep
    | cons x xs ih =>
      intro vr st hBM hPm hT1e hT2e
      have hne : (encPermList (x :: xs)).head?.isSome = true := by
        cases x <;> simp [encPermList, unary]
      have hstep1 : TM2.step fastProg ⟨some .p4Next, vr, st⟩ =
          some ⟨some .p4Read, { vr with bit := true }, st⟩ := by
        simp [TM2.step, fastProg, TM2.stepAux, hPm, hne]
      obtain ⟨v1, hr1⟩ := hread x (encPermList xs) { vr with bit := true } st hPm hT1e
      let st1 := Function.update (Function.update st .kPerm (encPermList xs)) .kT1 (unary x)
      obtain ⟨v2, hr2⟩ := reaches_p4EncLoop x v1 st1 (by simp [st1]) (by simp [st1, hT2e])
      let st2 := Function.update (Function.update st1 .kT1 []) .kOutRev
        ((encodeNatural x).reverse ++ st1 .kOutRev)
      obtain ⟨v3, hr3⟩ := ih v2 st2 (fun y hy => hBM y (List.mem_cons_of_mem _ hy))
        (by simp [st2, st1]) (by simp [st2]) (by simp [st2, st1, hT2e])
      refine ⟨v3, ?_⟩
      have hupd :
          Function.update (Function.update st2 .kPerm []) .kOutRev
            ((xs.flatMap encodeNatural).reverse ++ st2 .kOutRev) =
          Function.update (Function.update st .kPerm []) .kOutRev
            (((x :: xs).flatMap encodeNatural).reverse ++ st .kOutRev) := by
        funext j
        by_cases hj1 : j = .kOutRev
        · subst j
          simp only [Function.update_self, st2, st1, List.flatMap_cons, List.reverse_append,
            List.append_assoc, Function.update_of_ne (by decide : K.kOutRev ≠ K.kT1),
            Function.update_of_ne (by decide : K.kOutRev ≠ K.kPerm)]
        · by_cases hj2 : j = .kPerm
          · subst j; simp [hj1]
          · by_cases hj3 : j = .kT1
            · subst j; simp [st2, hT1e, hj1, hj2]
            · simp [st2, st1, hj1, hj2, hj3]
      rw [hupd] at hr3
      have hx : x ≤ n := hBM x (List.mem_cons_self ..)
      have htot := (Reaches.step hstep1).trans ((hr1.trans hr2).trans hr3)
      exact htot.mono (by simp only [List.length_cons]; nlinarith)
  obtain ⟨v1, hr1⟩ := hlist L v s hB (by simp [hs]) (by simp [hs]) (by simp [hs])
  let s1 := Function.update (Function.update s .kPerm []) .kOutRev
    ((L.flatMap encodeNatural).reverse ++ s .kOutRev)
  obtain ⟨v2, _, hr2⟩ := reaches_clear .kN .p4CleanN v1 s1
  let s2 := Function.update s1 .kN []
  have hstep2 : TM2.step fastProg ⟨some (.ret .p4CleanN), v2, s2⟩ =
      some ⟨some (.clear .kAdj .p4CleanAdj), v2, s2⟩ := rfl
  obtain ⟨v3, _, hr3⟩ := reaches_clear .kAdj .p4CleanAdj v2 s2
  let s3 := Function.update s2 .kAdj []
  have hstep3 : TM2.step fastProg ⟨some (.ret .p4CleanAdj), v3, s3⟩ =
      some ⟨some (.revMove .kOutRev .kOut .p4Halt), v3, s3⟩ := rfl
  obtain ⟨v4, _, hr4⟩ := reaches_revMove (by decide : K.kOutRev ≠ K.kOut) .p4Halt v3 s3
  let s4 := Function.update (Function.update s3 .kOutRev []) .kOut ((s3 .kOutRev).reverse ++ s3 .kOut)
  have hstep4 : TM2.step fastProg ⟨some (.ret .p4Halt), v4, s4⟩ =
      some (haltList fastTM (L.flatMap encodeNatural)) := by
    dsimp only [TM2.step, fastProg, retStmt, TM2.stepAux, haltList, fastTM]
    congr 2; funext k
    by_cases hk : k = .kOut
    · subst k; simp [s4, s3, s2, s1, hs]
    · cases k <;> simp [s4, s3, s2, s1, hs] at hk ⊢
  have htot := ((((hr1.trans hr2).trans (Reaches.step hstep2)).trans hr3).trans
    (Reaches.step hstep3)).trans (hr4.trans (Reaches.step hstep4))
  have hlen_out : (s3 .kOutRev).length ≤ L.length * (n + 1) := by
    have h1 : s3 .kOutRev = (L.flatMap encodeNatural).reverse := by simp [s3, s2, s1, hs]
    rw [h1, List.length_reverse]
    exact flatMap_encodeNatural_length_le L hB
  have hlen_N : (s1 .kN).length = n := by simp [s1, hs, unary_length]
  have hlen_A : (s2 .kAdj).length = n * n := by simp [s2, s1, hs, encAdj_length]
  rw [hlen_N, hlen_A] at htot
  exact htot.mono (by nlinarith)

/-! ### Section 5: Phase 2 (Borda Sort) -/

private def countFrom {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin n => k ≤ x.val ∧ P x)).card

private lemma countFrom_zero {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    countFrom P 0 = (Finset.univ.filter P).card := by
  unfold countFrom
  congr 1; ext x; simp

private lemma countFrom_ge {n : ℕ} (P : Fin n → Prop) [DecidablePred P] {k : ℕ} (hk : n ≤ k) :
    countFrom P k = 0 := by
  unfold countFrom
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ h
  have := x.isLt
  omega

private lemma countFrom_step {n : ℕ} (P : Fin n → Prop) [DecidablePred P] {k : ℕ} (hk : k < n) :
    countFrom P k = (if P ⟨k, hk⟩ then 1 else 0) + countFrom P (k + 1) := by
  unfold countFrom
  have hdisj : Disjoint
      (Finset.univ.filter (fun x : Fin n => x.val = k ∧ P x))
      (Finset.univ.filter (fun x : Fin n => k + 1 ≤ x.val ∧ P x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion :
      Finset.univ.filter (fun x : Fin n => x.val = k ∧ P x) ∪
      Finset.univ.filter (fun x : Fin n => k + 1 ≤ x.val ∧ P x) =
      Finset.univ.filter (fun x : Fin n => k ≤ x.val ∧ P x) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases heq : x.val = k
      · exact Or.inl ⟨heq, h2⟩
      · exact Or.inr ⟨by omega, h2⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  by_cases hp : P ⟨k, hk⟩
  · rw [if_pos hp]
    have hsing : Finset.univ.filter (fun x : Fin n => x.val = k ∧ P x) = {⟨k, hk⟩} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨hx, _⟩; exact Fin.ext hx
      · intro hx; subst hx; exact ⟨rfl, hp⟩
    rw [hsing, Finset.card_singleton]
  · rw [if_neg hp]
    have hemp : Finset.univ.filter (fun x : Fin n => x.val = k ∧ P x) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hx, hpx⟩
      have hxeq : x = ⟨k, hk⟩ := Fin.ext hx
      rw [hxeq] at hpx
      exact hp hpx
    rw [hemp, Finset.card_empty]

private lemma reaches_indegGen {vK dst : K} {rCmp rAdj rDone : Ret}
    (hvK : vK ≠ .kN ∧ vK ≠ .kAdj ∧ vK ≠ .kAdjT ∧ vK ≠ .kT1 ∧ vK ≠ .kT2 ∧ vK ≠ .kW)
    (hdst : dst ≠ .kN ∧ dst ≠ .kAdj ∧ dst ≠ .kAdjT ∧ dst ≠ .kT1 ∧ dst ≠ .kT2 ∧ dst ≠ .kW)
    (hvd : vK ≠ dst)
    (hCmp : retStmt rCmp =
      .branch (fun s => s.cmp == .eq)
        (.goto (fun _ => .clear .kW rDone))
        (.goto (fun _ => .getAdjRow .kW vK rAdj)))
    (hAdjS : retStmt rAdj =
      .branch (fun s => s.bit)
        (.push dst (fun _ => .blank)
          (.push .kW (fun _ => .blank) (.goto (fun _ => .cmpU1 .kW .kN rCmp))))
        (.push .kW (fun _ => .blank) (.goto (fun _ => .cmpU1 .kW .kN rCmp))))
    {n : ℕ} (adj : Fin n → Fin n → Bool) (u : Fin n)
    (v0 : Reg) (s : K → List Γ')
    (hN : s .kN = unary n) (hAdj : s .kAdj = encAdj adj) (hAdjT : s .kAdjT = [])
    (hV : s vK = unary u.val) (hD : s dst = []) (hW : s .kW = [])
    (hT1 : s .kT1 = []) (hT2 : s .kT2 = []) :
    ∃ v', Reaches ⟨some (.cmpU1 .kW .kN rCmp), v0, s⟩
      ⟨some (.ret rDone), v', Function.update s dst (unary (indeg adj u))⟩
      (10 * (n + 1) ^ 3 + 10) := by
  have hloop : ∀ (d k acc : ℕ) (vr : Reg) (st : K → List Γ'),
      k + d = n →
      st .kN = unary n → st .kAdj = encAdj adj → st .kAdjT = [] →
      st vK = unary u.val → st dst = unary acc → st .kW = unary k →
      st .kT1 = [] → st .kT2 = [] →
      ∃ vr', Reaches ⟨some (.cmpU1 .kW .kN rCmp), vr, st⟩
        ⟨some (.ret rDone), vr',
          Function.update (Function.update st .kW []) dst
            (unary (acc + countFrom (fun x : Fin n => adj x u = true) k))⟩
        (d * (6 * (n + 1) ^ 2 + 2 * n + 14) + (3 * n + 4)) := by
    intro d
    induction d with
    | zero =>
      intro k acc vr st hkd hNn _ _ _ hDa hWk hT1e _
      have hkn : k = n := by omega
      subst k
      obtain ⟨v1, _, hvc1, hr1⟩ := reaches_cmpU (by decide : K.kW ≠ K.kN)
        (by decide : K.kW ≠ K.kT1) (by decide : K.kN ≠ K.kT1) rCmp vr st n n hWk hNn hT1e
      have hcmp_eq : (v1.cmp == .eq) = true := by rw [hvc1]; simp
      have hstep1 : TM2.step fastProg ⟨some (.ret rCmp), v1, st⟩ =
          some ⟨some (.clear .kW rDone), v1, st⟩ := by
        simp [TM2.step, fastProg, hCmp, TM2.stepAux, hcmp_eq]
      obtain ⟨v2, _, hr2⟩ := reaches_clear .kW rDone v1 st
      refine ⟨v2, ?_⟩
      have hupd : Function.update st .kW [] =
          Function.update (Function.update st .kW []) dst
            (unary (acc + countFrom (fun x : Fin n => adj x u = true) n)) := by
        rw [countFrom_ge _ le_rfl, Nat.add_zero]
        funext j
        by_cases hj : j = dst
        · subst j; simp [hdst.2.2.2.2.2, hDa]
        · simp [hj]
      rw [hupd] at hr2
      have htot := (hr1.trans (Reaches.step hstep1)).trans hr2
      rw [hWk, unary_length] at htot
      exact htot.mono (by omega)
    | succ d ih =>
      intro k acc vr st hkd hNn hAe hATe hVu hDa hWk hT1e hT2e
      have hklt : k < n := by omega
      obtain ⟨v1, _, hvc1, hr1⟩ := reaches_cmpU (by decide : K.kW ≠ K.kN)
        (by decide : K.kW ≠ K.kT1) (by decide : K.kN ≠ K.kT1) rCmp vr st k n hWk hNn hT1e
      have hcmp_ne : (v1.cmp == .eq) = false := by
        rw [hvc1]
        have : compare k n = .lt := by simp [compare, compareOfLessAndEq, hklt]
        rw [this]; rfl
      have hstep1 : TM2.step fastProg ⟨some (.ret rCmp), v1, st⟩ =
          some ⟨some (.getAdjRow .kW vK rAdj), v1, st⟩ := by
        simp [TM2.step, fastProg, hCmp, TM2.stepAux, hcmp_ne]
      obtain ⟨v2, _, hvb2, hr2⟩ := reaches_getAdj
        (by decide) ⟨hvK.1, hvK.2.1, hvK.2.2.1, hvK.2.2.2.1, hvK.2.2.2.2.1⟩ hvK.2.2.2.2.2.symm
        rAdj v1 st adj ⟨k, hklt⟩ u hNn hAe hATe hWk hVu hT1e hT2e
      let acc' := acc + if adj ⟨k, hklt⟩ u = true then 1 else 0
      let st1 := Function.update (Function.update st dst (unary acc')) .kW (unary (k + 1))
      have hstep2 : TM2.step fastProg ⟨some (.ret rAdj), v2, st⟩ =
          some ⟨some (.cmpU1 .kW .kN rCmp), v2, st1⟩ := by
        cases hbit : adj ⟨k, hklt⟩ u with
        | false =>
          have hv2b : v2.bit = false := hvb2.trans hbit
          simp only [TM2.step, fastProg, hAdjS, TM2.stepAux, hv2b, cond_false, hWk, unary_succ]
          congr 2; funext j
          by_cases hj1 : j = .kW
          · subst j; simp [st1, unary_succ]
          · by_cases hj2 : j = dst
            · subst j; simp [st1, acc', hbit, hDa, hj1]
            · simp [st1, hj1, hj2]
        | true =>
          have hv2b : v2.bit = true := hvb2.trans hbit
          simp only [TM2.step, fastProg, hAdjS, TM2.stepAux, hv2b, cond_true, hDa,
            Function.update_of_ne hdst.2.2.2.2.2.symm, hWk, unary_succ]
          congr 2; funext j
          by_cases hj1 : j = .kW
          · subst j; simp [st1, unary_succ]
          · by_cases hj2 : j = dst
            · subst j; simp [st1, acc', hbit, unary_succ, hj1]
            · simp [st1, hj1, hj2]
      obtain ⟨v3, hr3⟩ := ih (k + 1) acc' v2 st1 (by omega)
        (by simp [st1, hdst.1.symm, hNn]) (by simp [st1, hdst.2.1.symm, hAe])
        (by simp [st1, hdst.2.2.1.symm, hATe]) (by simp [st1, hvK.2.2.2.2.2, hvd, hVu])
        (by simp [st1, hdst.2.2.2.2.2]) (by simp [st1])
        (by simp [st1, hdst.2.2.2.1.symm, hT1e]) (by simp [st1, hdst.2.2.2.2.1.symm, hT2e])
      refine ⟨v3, ?_⟩
      have hcnt : acc' + countFrom (fun x : Fin n => adj x u = true) (k + 1) =
          acc + countFrom (fun x : Fin n => adj x u = true) k := by
        rw [countFrom_step (fun x : Fin n => adj x u = true) hklt]; dsimp [acc']; omega
      have hupd :
          Function.update (Function.update st1 .kW []) dst
            (unary (acc' + countFrom (fun x : Fin n => adj x u = true) (k + 1))) =
          Function.update (Function.update st .kW []) dst
            (unary (acc + countFrom (fun x : Fin n => adj x u = true) k)) := by
        rw [hcnt]
        funext j
        by_cases hj1 : j = dst
        · subst j; simp
        · by_cases hj2 : j = .kW
          · subst j; simp [hj1]
          · simp [st1, hj1, hj2]
      rw [hupd] at hr3
      have htot := (((hr1.trans (Reaches.step hstep1)).trans hr2).trans (Reaches.step hstep2)).trans hr3
      have hmin : min k n ≤ n := min_le_right k n
      exact htot.mono (by nlinarith)
  obtain ⟨v', hr⟩ := hloop n 0 0 v0 s (by omega) hN hAdj hAdjT hV hD hW hT1 hT2
  refine ⟨v', ?_⟩
  have hupd : Function.update (Function.update s .kW []) dst
      (unary (0 + countFrom (fun x : Fin n => adj x u = true) 0)) =
      Function.update s dst (unary (indeg adj u)) := by
    rw [Nat.zero_add, countFrom_zero]
    funext j
    by_cases hj1 : j = dst
    · subst j; simp [indeg]
    · by_cases hj2 : j = .kW
      · subst j; simp [hW, hj1]
      · simp [hj1, hj2]
  rw [hupd] at hr
  exact hr.mono (by nlinarith)

private lemma reaches_phase2 {n : ℕ} (adj : Fin n → Fin n → Bool) (v0 : Reg)
    (s0 : K → List Γ')
    (hs0 : s0 = fun k => match k with
      | .kN => unary n
      | .kAdj => encAdj adj
      | _ => []) :
    let sBorda : K → List Γ' := fun k => match k with
      | .kN => unary n
      | .kAdj => encAdj adj
      | .kPerm => encPermList (List.ofFn fun i : Fin n => (bordaPerm adj i).val)
      | _ => []
    ∃ v', Reaches ⟨some .p2LoopU, v0, s0⟩ ⟨some .p3Outer, v', sBorda⟩
      (80 * (n + 1) ^ 5 + 30) := by
  intro sBorda
  have hloopW : ∀ (u : Fin n) (d k acc : ℕ) (vr : Reg) (st : K → List Γ'),
      k + d = n → acc ≤ k →
      st .kN = unary n → st .kAdj = encAdj adj → st .kAdjT = [] →
      st .kU = unary u.val → st .kR = unary k → st .kW = [] →
      st .kP = unary acc → st .kC1 = unary (indeg adj u) → st .kC2 = [] →
      st .kT1 = [] → st .kT2 = [] →
      ∃ vr', Reaches ⟨some .p2LoopW, vr, st⟩
        ⟨some .p2LoopU, vr',
          Function.update (Function.update (Function.update (Function.update (Function.update st
            .kR []) .kC1 []) .kP []) .kPermT
              (Γ'.comma :: unary (acc + countFrom (fun w : Fin n => bordaLt adj w u) k) ++ st .kPermT))
            .kU (unary (u.val + 1))⟩
        (d * (10 * (n + 1) ^ 3 + 10 * n + 30) + (6 * n + 20)) := by
    intro u d
    induction d with
    | zero =>
      intro k acc vr st hkd hacc hNn _ _ hUu hRk _ hPa hC1 _ hT1e _
      have hkn : k = n := by omega
      subst k
      have hstep0 : TM2.step fastProg ⟨some .p2LoopW, vr, st⟩ =
          some ⟨some (.cmpU1 .kR .kN .p2CmpW), vr, st⟩ := rfl
      obtain ⟨v1, _, hvc1, hr1⟩ := reaches_cmpU (by decide : K.kR ≠ K.kN)
        (by decide : K.kR ≠ K.kT1) (by decide : K.kN ≠ K.kT1) .p2CmpW vr st n n hRk hNn hT1e
      have hcmp_eq : (v1.cmp == .eq) = true := by rw [hvc1]; simp
      have hstep1 : TM2.step fastProg ⟨some (.ret .p2CmpW), v1, st⟩ =
          some ⟨some (.clear .kR .p2DoneW1), v1, st⟩ := by
        simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_eq]
      obtain ⟨v2, _, hr2⟩ := reaches_clear .kR .p2DoneW1 v1 st
      let st1 := Function.update st .kR []
      have hstep2 : TM2.step fastProg ⟨some (.ret .p2DoneW1), v2, st1⟩ =
          some ⟨some (.clear .kC1 .p2DoneW2), v2, st1⟩ := rfl
      obtain ⟨v3, _, hr3⟩ := reaches_clear .kC1 .p2DoneW2 v2 st1
      let st2 := Function.update st1 .kC1 []
      have hstep3 : TM2.step fastProg ⟨some (.ret .p2DoneW2), v3, st2⟩ =
          some ⟨some (.revMove .kP .kPermT .p2PushComma), v3, st2⟩ := rfl
      obtain ⟨v4, _, hr4⟩ := reaches_revMove (by decide : K.kP ≠ K.kPermT) .p2PushComma v3 st2
      let st3 := Function.update (Function.update st2 .kP []) .kPermT ((st2 .kP).reverse ++ st2 .kPermT)
      let st4 := Function.update (Function.update st3 .kPermT (Γ'.comma :: st3 .kPermT)) .kU (Γ'.blank :: st3 .kU)
      have hstep4 : TM2.step fastProg ⟨some (.ret .p2PushComma), v4, st3⟩ =
          some ⟨some .p2LoopU, v4, st4⟩ := by
        simp [TM2.step, fastProg, retStmt, TM2.stepAux, st4]
      have hupd : st4 =
          Function.update (Function.update (Function.update (Function.update (Function.update st
            .kR []) .kC1 []) .kP []) .kPermT
              (Γ'.comma :: unary (acc + countFrom (fun w : Fin n => bordaLt adj w u) n) ++ st .kPermT))
            .kU (unary (u.val + 1)) := by
        rw [countFrom_ge _ le_rfl, Nat.add_zero]
        funext j
        cases j <;> simp [st4, st3, st2, st1, hPa, hUu, unary_reverse, unary_succ]
      refine ⟨v4, ?_⟩
      have htot := (((((Reaches.step hstep0).trans hr1).trans (Reaches.step hstep1)).trans hr2).trans
        ((Reaches.step hstep2).trans hr3)).trans (((Reaches.step hstep3).trans hr4).trans (Reaches.step hstep4))
      rw [hupd] at htot
      have hlenR : (st .kR).length = n := by simp [hRk, unary_length]
      have hlenC1 : (st1 .kC1).length ≤ n := by
        simp only [st1, Function.update_of_ne (by decide : K.kC1 ≠ K.kR), hC1, unary_length]
        unfold indeg; exact (Finset.card_filter_le _ _).trans (by simp)
      have hlenP : (st2 .kP).length = acc := by simp [st2, st1, hPa, unary_length]
      rw [hlenR, hlenP] at htot
      exact htot.mono (by omega)
    | succ d ih =>
      intro k acc vr st hkd hacc hNn hAe hATe hUu hRk hWe hPa hC1 hC2e hT1e hT2e
      have hklt : k < n := by omega
      let w : Fin n := ⟨k, hklt⟩
      have hstep0 : TM2.step fastProg ⟨some .p2LoopW, vr, st⟩ =
          some ⟨some (.cmpU1 .kR .kN .p2CmpW), vr, st⟩ := rfl
      obtain ⟨v1, _, hvc1, hr1⟩ := reaches_cmpU (by decide : K.kR ≠ K.kN)
        (by decide : K.kR ≠ K.kT1) (by decide : K.kN ≠ K.kT1) .p2CmpW vr st k n hRk hNn hT1e
      have hcmp_ne : (v1.cmp == .eq) = false := by
        rw [hvc1]; have : compare k n = .lt := by simp [compare, compareOfLessAndEq, hklt]
        rw [this]; rfl
      have hstep1 : TM2.step fastProg ⟨some (.ret .p2CmpW), v1, st⟩ =
          some ⟨some (.cmpU1 .kW .kN .p2IndWCmp), v1, st⟩ := by
        simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_ne]
      obtain ⟨v2, hr2⟩ := reaches_indegGen (vK := .kR) (dst := .kC2)
        (rCmp := .p2IndWCmp) (rAdj := .p2IndWAdj) (rDone := .p2GotIndegW)
        (by decide) (by decide) (by decide) rfl rfl adj w v1 st
        hNn hAe hATe hRk hC2e hWe hT1e hT2e
      let st1 := Function.update st .kC2 (unary (indeg adj w))
      have hstep2 : TM2.step fastProg ⟨some (.ret .p2GotIndegW), v2, st1⟩ =
          some ⟨some (.cmpU1 .kC2 .kC1 .p2CmpIndeg), v2, st1⟩ := rfl
      obtain ⟨v3, _, hvc3, hr3⟩ := reaches_cmpU (by decide : K.kC2 ≠ K.kC1)
        (by decide : K.kC2 ≠ K.kT1) (by decide : K.kC1 ≠ K.kT1) .p2CmpIndeg v2 st1
        (indeg adj w) (indeg adj u) (by simp [st1]) (by simp [st1, hC1]) (by simp [st1, hT1e])
      let acc' := acc + if bordaLt adj w u then 1 else 0
      let st2 := Function.update st1 .kP (unary acc')
      have hcmp_branch : ∃ v4, Reaches ⟨some (.ret .p2CmpIndeg), v3, st1⟩
          ⟨some (.clear .kC2 .p2NextW), v4, st2⟩ (2 * n + 5) := by
        rcases lt_trichotomy (indeg adj w) (indeg adj u) with hlt | heq | hgt
        · have hborda : bordaLt adj w u := Or.inl hlt
          have hcmp_lt : v3.cmp = .lt := by rw [hvc3]; simp [compare, compareOfLessAndEq, hlt]
          have hs : TM2.step fastProg ⟨some (.ret .p2CmpIndeg), v3, st1⟩ =
              some ⟨some (.clear .kC2 .p2NextW), v3, st2⟩ := by
            simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_lt, beq_self_eq_true, cond_true]
            congr 2; funext j
            by_cases hj : j = .kP
            · subst j; simp [st2, st1, acc', hborda, hPa, unary_succ]
            · simp [st2, hj]
          exact ⟨v3, (Reaches.step hs).mono (by omega)⟩
        · have hcmp_eq : v3.cmp = .eq := by rw [hvc3, heq]; simp
          have hs1 : TM2.step fastProg ⟨some (.ret .p2CmpIndeg), v3, st1⟩ =
              some ⟨some (.cmpU1 .kR .kU .p2CmpTie), v3, st1⟩ := by
            simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_eq]
          obtain ⟨v4, _, hvc4, hr4⟩ := reaches_cmpU (by decide : K.kR ≠ K.kU)
            (by decide : K.kR ≠ K.kT1) (by decide : K.kU ≠ K.kT1) .p2CmpTie v3 st1
            k u.val (by simp [st1, hRk]) (by simp [st1, hUu]) (by simp [st1, hT1e])
          by_cases hwu : w < u
          · have hborda : bordaLt adj w u := Or.inr ⟨heq, hwu⟩
            have hlt_val : k < u.val := hwu
            have hcmp4 : v4.cmp = .lt := by rw [hvc4]; simp [compare, compareOfLessAndEq, hlt_val]
            have hs2 : TM2.step fastProg ⟨some (.ret .p2CmpTie), v4, st1⟩ =
                some ⟨some (.clear .kC2 .p2NextW), v4, st2⟩ := by
              simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp4, beq_self_eq_true, cond_true]
              congr 2; funext j
              by_cases hj : j = .kP
              · subst j; simp [st2, st1, acc', hborda, hPa, unary_succ]
              · simp [st2, hj]
            have hmin : min k u.val ≤ n := le_trans (min_le_left _ _) (le_of_lt hklt)
            exact ⟨v4, (((Reaches.step hs1).trans hr4).trans (Reaches.step hs2)).mono (by omega)⟩
          · have hborda : ¬ bordaLt adj w u := by unfold bordaLt; omega
            have hge_val : ¬ k < u.val := hwu
            have hcmp4 : (v4.cmp == .lt) = false := by
              rw [hvc4]; simp only [compare, compareOfLessAndEq, hge_val, ↓reduceIte]
              split_ifs <;> rfl
            have hs2 : TM2.step fastProg ⟨some (.ret .p2CmpTie), v4, st1⟩ =
                some ⟨some (.clear .kC2 .p2NextW), v4, st2⟩ := by
              simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp4, cond_false]
              congr 2; funext j
              by_cases hj : j = .kP
              · subst j; simp [st2, st1, acc', hborda, hPa]
              · simp [st2, hj]
            have hmin : min k u.val ≤ n := le_trans (min_le_left _ _) (le_of_lt hklt)
            exact ⟨v4, (((Reaches.step hs1).trans hr4).trans (Reaches.step hs2)).mono (by omega)⟩
        · have hborda : ¬ bordaLt adj w u := by unfold bordaLt; omega
          have hcmp_gt : v3.cmp = .gt := by
            rw [hvc3]; simp [compare, compareOfLessAndEq, not_lt_of_gt hgt, ne_of_gt hgt]
          have hs : TM2.step fastProg ⟨some (.ret .p2CmpIndeg), v3, st1⟩ =
              some ⟨some (.clear .kC2 .p2NextW), v3, st2⟩ := by
            simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_gt]
            have h1 : (Ordering.gt == Ordering.lt) = false := rfl
            have h2 : (Ordering.gt == Ordering.eq) = false := rfl
            simp only [h1, h2, cond_false]
            congr 2; funext j
            by_cases hj : j = .kP
            · subst j; simp [st2, st1, acc', hborda, hPa]
            · simp [st2, hj]
          exact ⟨v3, (Reaches.step hs).mono (by omega)⟩
      obtain ⟨v4, hr4⟩ := hcmp_branch
      obtain ⟨v5, _, hr5⟩ := reaches_clear .kC2 .p2NextW v4 st2
      let st3 := Function.update st2 .kC2 []
      let st4 := Function.update st3 .kR (unary (k + 1))
      have hstep5 : TM2.step fastProg ⟨some (.ret .p2NextW), v5, st3⟩ =
          some ⟨some .p2LoopW, v5, st4⟩ := by
        simp [TM2.step, fastProg, retStmt, TM2.stepAux, st4, st3, st2, st1, hRk, unary_succ]
      obtain ⟨v6, hr6⟩ := ih (k + 1) acc' v5 st4 (by omega) (by dsimp [acc']; split_ifs <;> omega)
        (by simp [st4, st3, st2, st1, hNn]) (by simp [st4, st3, st2, st1, hAe])
        (by simp [st4, st3, st2, st1, hATe]) (by simp [st4, st3, st2, st1, hUu])
        (by simp [st4]) (by simp [st4, st3, st2, st1, hWe])
        (by simp [st4, st3, st2]) (by simp [st4, st3, st2, st1, hC1])
        (by simp [st4, st3]) (by simp [st4, st3, st2, st1, hT1e])
        (by simp [st4, st3, st2, st1, hT2e])
      refine ⟨v6, ?_⟩
      have hcnt : acc' + countFrom (fun x : Fin n => bordaLt adj x u) (k + 1) =
          acc + countFrom (fun x : Fin n => bordaLt adj x u) k := by
        rw [countFrom_step (fun x : Fin n => bordaLt adj x u) hklt]; dsimp [acc', w]; omega
      have hupd :
          Function.update (Function.update (Function.update (Function.update (Function.update st4
            .kR []) .kC1 []) .kP []) .kPermT
              (Γ'.comma :: unary (acc' + countFrom (fun x : Fin n => bordaLt adj x u) (k + 1)) ++ st4 .kPermT))
            .kU (unary (u.val + 1)) =
          Function.update (Function.update (Function.update (Function.update (Function.update st
            .kR []) .kC1 []) .kP []) .kPermT
              (Γ'.comma :: unary (acc + countFrom (fun x : Fin n => bordaLt adj x u) k) ++ st .kPermT))
            .kU (unary (u.val + 1)) := by
        rw [hcnt]
        funext j
        cases j <;> simp [st4, st3, st2, st1, hC2e]
      rw [hupd] at hr6
      have htot := ((((((Reaches.step hstep0).trans hr1).trans (Reaches.step hstep1)).trans hr2).trans
        ((Reaches.step hstep2).trans hr3)).trans (hr4.trans hr5)).trans ((Reaches.step hstep5).trans hr6)
      have hmin1 : min k n ≤ n := min_le_right _ _
      have hindw : indeg adj w ≤ n := by unfold indeg; exact (Finset.card_filter_le _ _).trans (by simp)
      have hmin2 : min (indeg adj w) (indeg adj u) ≤ n := le_trans (min_le_left _ _) hindw
      have hlenC2 : (st2 .kC2).length ≤ n := by simp [st2, st1, unary_length, hindw]
      exact htot.mono (by nlinarith)
  -- Outer loop over u = 0 .. n:
  have hloopU : ∀ (d k : ℕ) (hkd : k + d = n) (vr : Reg) (st : K → List Γ'),
      st = (fun j => match j with
        | .kN => unary n
        | .kAdj => encAdj adj
        | .kU => unary k
        | .kPermT => (encPermList (List.ofFn fun i : Fin k => (bordaPerm adj ⟨i.val, by omega⟩).val)).reverse
        | _ => []) →
      ∃ vr', Reaches ⟨some .p2LoopU, vr, st⟩ ⟨some .p3Outer, vr', sBorda⟩
        (d * (10 * (n + 1) ^ 4 + 20 * (n + 1) ^ 3 + 40 * (n + 1)) + (n + 1) ^ 2 + 5 * n + 10) := by
    intro d
    induction d with
    | zero =>
      intro k hkd vr st hst
      have hkn : k = n := by omega
      subst k
      have hstep0 : TM2.step fastProg ⟨some .p2LoopU, vr, st⟩ =
          some ⟨some (.cmpU1 .kU .kN .p2CmpU), vr, st⟩ := rfl
      obtain ⟨v1, _, hvc1, hr1⟩ := reaches_cmpU (by decide : K.kU ≠ K.kN)
        (by decide : K.kU ≠ K.kT1) (by decide : K.kN ≠ K.kT1) .p2CmpU vr st n n
        (by rw [hst]) (by rw [hst]) (by rw [hst])
      have hcmp_eq : (v1.cmp == .eq) = true := by rw [hvc1]; simp
      have hstep1 : TM2.step fastProg ⟨some (.ret .p2CmpU), v1, st⟩ =
          some ⟨some (.clear .kU .p2DoneU), v1, st⟩ := by
        simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_eq]
      obtain ⟨v2, _, hr2⟩ := reaches_clear .kU .p2DoneU v1 st
      let st1 := Function.update st .kU []
      have hstep2 : TM2.step fastProg ⟨some (.ret .p2DoneU), v2, st1⟩ =
          some ⟨some (.revMove .kPermT .kPerm .p2RevPerm), v2, st1⟩ := rfl
      obtain ⟨v3, _, hr3⟩ := reaches_revMove (by decide : K.kPermT ≠ K.kPerm) .p2RevPerm v2 st1
      let st2 := Function.update (Function.update st1 .kPermT []) .kPerm ((st1 .kPermT).reverse ++ st1 .kPerm)
      have hstep3 : TM2.step fastProg ⟨some (.ret .p2RevPerm), v3, st2⟩ =
          some ⟨some .p3Outer, v3, st2⟩ := rfl
      have hst2_eq : st2 = sBorda := by
        funext j
        cases j <;> simp [st2, st1, hst, sBorda]
      refine ⟨v3, ?_⟩
      have htot := ((((Reaches.step hstep0).trans hr1).trans (Reaches.step hstep1)).trans hr2).trans
        (((Reaches.step hstep2).trans hr3).trans (Reaches.step hstep3))
      rw [hst2_eq] at htot
      have hlenU : (st .kU).length = n := by rw [hst]; exact unary_length n
      have hlenPT : (st1 .kPermT).length ≤ n * (n + 1) := by
        simp only [st1, Function.update_of_ne (by decide : K.kPermT ≠ K.kU), hst, List.length_reverse]
        have h1 := encPermList_length_le (B := n) (L := List.ofFn fun i : Fin n => (bordaPerm adj i).val)
          (fun x hx => by
            rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact le_of_lt (bordaPerm adj i).isLt)
        simpa using h1
      have hmin : min n n = n := min_self n
      rw [hlenU, hmin] at htot
      exact htot.mono (by nlinarith)
    | succ d ih =>
      intro k hkd vr st hst
      have hklt : k < n := by omega
      let u : Fin n := ⟨k, hklt⟩
      have hstep0 : TM2.step fastProg ⟨some .p2LoopU, vr, st⟩ =
          some ⟨some (.cmpU1 .kU .kN .p2CmpU), vr, st⟩ := rfl
      obtain ⟨v1, _, hvc1, hr1⟩ := reaches_cmpU (by decide : K.kU ≠ K.kN)
        (by decide : K.kU ≠ K.kT1) (by decide : K.kN ≠ K.kT1) .p2CmpU vr st k n
        (by rw [hst]) (by rw [hst]) (by rw [hst])
      have hcmp_ne : (v1.cmp == .eq) = false := by
        rw [hvc1]; have : compare k n = .lt := by simp [compare, compareOfLessAndEq, hklt]
        rw [this]; rfl
      have hstep1 : TM2.step fastProg ⟨some (.ret .p2CmpU), v1, st⟩ =
          some ⟨some (.cmpU1 .kW .kN .p2IndUCmp), v1, st⟩ := by
        simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_ne]
      obtain ⟨v2, hr2⟩ := reaches_indegGen (vK := .kU) (dst := .kC1)
        (rCmp := .p2IndUCmp) (rAdj := .p2IndUAdj) (rDone := .p2GotIndegU)
        (by decide) (by decide) (by decide) rfl rfl adj u v1 st
        (by rw [hst]) (by rw [hst]) (by rw [hst]) (by rw [hst])
        (by rw [hst]) (by rw [hst]) (by rw [hst]) (by rw [hst])
      let st1 := Function.update st .kC1 (unary (indeg adj u))
      have hstep2 : TM2.step fastProg ⟨some (.ret .p2GotIndegU), v2, st1⟩ =
          some ⟨some .p2LoopW, v2, st1⟩ := rfl
      obtain ⟨v3, hr3⟩ := hloopW u n 0 0 v2 st1 (by omega) le_rfl
        (by simp [st1, hst]) (by simp [st1, hst]) (by simp [st1, hst])
        (by simp [st1, hst]; rfl) (by simp [st1, hst, unary]) (by simp [st1, hst])
        (by simp [st1, hst, unary]) (by simp [st1]) (by simp [st1, hst])
        (by simp [st1, hst]) (by simp [st1, hst])
      let st2 := Function.update (Function.update (Function.update (Function.update (Function.update st1
        .kR []) .kC1 []) .kP []) .kPermT
          (Γ'.comma :: unary (0 + countFrom (fun w : Fin n => bordaLt adj w u) 0) ++ st1 .kPermT))
        .kU (unary (u.val + 1))
      have hst2_eq : st2 = (fun j => match j with
        | .kN => unary n
        | .kAdj => encAdj adj
        | .kU => unary (k + 1)
        | .kPermT => (encPermList (List.ofFn fun i : Fin (k + 1) => (bordaPerm adj ⟨i.val, by omega⟩).val)).reverse
        | _ => []) := by
        have hfn : List.ofFn (fun i : Fin (k + 1) => (bordaPerm adj ⟨i.val, by omega⟩).val) =
            List.ofFn (fun i : Fin k => (bordaPerm adj ⟨i.val, by omega⟩).val) ++ [(bordaPerm adj u).val] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.getElem_ofFn]
            by_cases hik : i < k
            · rw [List.getElem_append_left (by simp [hik])]; simp
            · have heq : i = k := by simp at hi1; omega
              subst heq
              rw [List.getElem_append_right (by simp)]; simp [u]
        have hmap : ∀ A B : List ℕ, encPermList (A ++ B) = encPermList A ++ encPermList B := by
          intro A B; induction A with
          | nil => simp [encPermList]
          | cons a as iha => simp [encPermList, iha, List.append_assoc]
        funext j
        by_cases hj : j = .kPermT
        · subst j
          have hst2_PT : st2 .kPermT =
              Γ'.comma :: unary (0 + countFrom (fun w : Fin n => bordaLt adj w u) 0) ++
                (encPermList (List.ofFn fun i : Fin k => (bordaPerm adj ⟨i.val, by omega⟩).val)).reverse := by
            simp [st2, st1, hst]
          rw [hst2_PT]
          dsimp only
          rw [hfn, hmap, encPermList]
          simp [encPermList, unary_reverse, countFrom_zero, bordaPerm_apply, bordaRankVal]
        · cases j <;> simp [st2, st1, hst] at hj ⊢; rfl
      obtain ⟨v4, hr4⟩ := ih (k + 1) (by omega) v3 st2 hst2_eq
      refine ⟨v4, ?_⟩
      have htot := ((((Reaches.step hstep0).trans hr1).trans (Reaches.step hstep1)).trans hr2).trans
        (((Reaches.step hstep2).trans hr3).trans hr4)
      have hmin : min k n ≤ n := min_le_right _ _
      exact htot.mono (by nlinarith)
  obtain ⟨v', hr⟩ := hloopU n 0 (by omega) v0 s0 (by funext j; cases j <;> simp [hs0, unary, encPermList])
  have hp1 : (n + 1) ^ 1 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp3 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hmul : n * (n + 1) ^ 4 ≤ (n + 1) ^ 5 := by
    calc n * (n + 1) ^ 4 ≤ (n + 1) * (n + 1) ^ 4 := Nat.mul_le_mul_right _ (Nat.le_succ n)
      _ = (n + 1) ^ 5 := by ring
  have hmul3 : n * (n + 1) ^ 3 ≤ (n + 1) ^ 5 := by
    calc n * (n + 1) ^ 3 ≤ n * (n + 1) ^ 4 := Nat.mul_le_mul_left _ hp3
      _ ≤ (n + 1) ^ 5 := hmul
  have hmul1 : n * (n + 1) ≤ (n + 1) ^ 5 := by
    calc n * (n + 1) ≤ n * (n + 1) ^ 4 := Nat.mul_le_mul_left _ (by simpa using hp1)
      _ ≤ (n + 1) ^ 5 := hmul
  exact ⟨v', hr.mono (by nlinarith)⟩

/-! ### Section 6: Phase 3 (Greedy Single-Vertex-Move Local Search) -/

private def sumFrom {n : ℕ} (f : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ w ∈ Finset.univ.filter (fun x : Fin n => k ≤ x.val), f w

private lemma sumFrom_zero {n : ℕ} (f : Fin n → ℕ) :
    sumFrom f 0 = ∑ w : Fin n, f w := by
  unfold sumFrom
  congr 1; ext x; simp

private lemma sumFrom_ge {n : ℕ} (f : Fin n → ℕ) {k : ℕ} (hk : n ≤ k) :
    sumFrom f k = 0 := by
  unfold sumFrom
  have hemp : Finset.univ.filter (fun x : Fin n => k ≤ x.val) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := x.isLt; omega
  rw [hemp, Finset.sum_empty]

private lemma sumFrom_step {n : ℕ} (f : Fin n → ℕ) {k : ℕ} (hk : k < n) :
    sumFrom f k = f ⟨k, hk⟩ + sumFrom f (k + 1) := by
  unfold sumFrom
  have hdisj : Disjoint ({⟨k, hk⟩} : Finset (Fin n))
      (Finset.univ.filter (fun x : Fin n => k + 1 ≤ x.val)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_singleton] at h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    subst h1; simp only [Fin.val_mk] at h2; omega
  have hunion : ({⟨k, hk⟩} : Finset (Fin n)) ∪
      Finset.univ.filter (fun x : Fin n => k + 1 ≤ x.val) =
      Finset.univ.filter (fun x : Fin n => k ≤ x.val) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | h); exact le_rfl; omega
    · intro h
      by_cases heq : x.val = k
      · exact Or.inl (Fin.ext heq)
      · exact Or.inr (by omega)
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]

private def findImpRFrom {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n)) (u : Fin n) :
    ℕ → ℕ → Option (Fin n)
  | 0, _ => none
  | d + 1, k =>
    if hk : k < n then
      if newCostAt adj π u ⟨k, hk⟩ < oldCostAt adj π u then some ⟨k, hk⟩
      else findImpRFrom adj π u d (k + 1)
    else none

private def findImpUFrom {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n)) :
    ℕ → ℕ → Option (Fin n × Fin n)
  | 0, _ => none
  | d + 1, k =>
    if hk : k < n then
      match findImpRFrom adj π ⟨k, hk⟩ n 0 with
      | some r => some (⟨k, hk⟩, r)
      | none => findImpUFrom adj π d (k + 1)
    else none

private lemma findImpRFrom_eq_findImprovingForU {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) (u : Fin n) :
    findImpRFrom adj π u n 0 = findImprovingForU adj π u n := by
  have hgen : ∀ (d k : ℕ), k + d = n →
      match findImprovingForU adj π u k with
      | some r => findImprovingForU adj π u n = some r
      | none => findImprovingForU adj π u n = findImpRFrom adj π u d k := by
    intro d
    induction d with
    | zero =>
      intro k hkd
      have hkn : k = n := by omega
      subst k
      cases h : findImprovingForU adj π u n <;> simp [findImpRFrom]
    | succ d ih =>
      intro k hkd
      have hk : k < n := by omega
      have hstep := ih (k + 1) (by omega)
      cases hprev : findImprovingForU adj π u k with
      | some r =>
        have hsucc : findImprovingForU adj π u (k + 1) = some r := by
          simp [findImprovingForU, hprev]
        rw [hsucc] at hstep
        exact hstep
      | none =>
        by_cases hlt : newCostAt adj π u ⟨k, hk⟩ < oldCostAt adj π u
        · have hsucc : findImprovingForU adj π u (k + 1) = some ⟨k, hk⟩ := by
            simp [findImprovingForU, hprev, hk, hlt]
          rw [hsucc] at hstep
          simpa [findImpRFrom, hk, hlt] using hstep
        · have hsucc : findImprovingForU adj π u (k + 1) = none := by
            simp [findImprovingForU, hprev, hk, hlt]
          rw [hsucc] at hstep
          simpa [findImpRFrom, hk, hlt] using hstep
  have h0 := hgen n 0 (by omega)
  simpa [findImprovingForU] using h0.symm

private lemma findImpUFrom_eq_findImprovingMove {n : ℕ} (adj : Fin n → Fin n → Bool)
    (π : Perm (Fin n)) :
    findImpUFrom adj π n 0 = findImprovingMove adj π := by
  unfold findImprovingMove
  have hgen : ∀ (d k : ℕ), k + d = n →
      match findImprovingAux adj π k with
      | some p => findImprovingAux adj π n = some p
      | none => findImprovingAux adj π n = findImpUFrom adj π d k := by
    intro d
    induction d with
    | zero =>
      intro k hkd
      have hkn : k = n := by omega
      subst k
      cases h : findImprovingAux adj π n <;> simp [findImpUFrom]
    | succ d ih =>
      intro k hkd
      have hk : k < n := by omega
      have hstep := ih (k + 1) (by omega)
      cases hprev : findImprovingAux adj π k with
      | some p =>
        have hsucc : findImprovingAux adj π (k + 1) = some p := by
          simp [findImprovingAux, hprev]
        rw [hsucc] at hstep
        exact hstep
      | none =>
        have hreq := findImpRFrom_eq_findImprovingForU adj π ⟨k, hk⟩
        cases hr : findImpRFrom adj π ⟨k, hk⟩ n 0 with
        | some r =>
          have hsucc : findImprovingAux adj π (k + 1) = some (⟨k, hk⟩, r) := by
            simp [findImprovingAux, hprev, hk, ← hreq, hr]
          rw [hsucc] at hstep
          simpa [findImpUFrom, hk, hr] using hstep
        | none =>
          have hsucc : findImprovingAux adj π (k + 1) = none := by
            simp [findImprovingAux, hprev, hk, ← hreq, hr]
          rw [hsucc] at hstep
          simpa [findImpUFrom, hk, hr] using hstep
  have h0 := hgen n 0 (by omega)
  simpa [findImprovingAux] using h0.symm

private lemma reaches_p3Apply (n p r : ℕ) (M : List ℕ) (v0 : Reg) (s : K → List Γ')
    (hp : p ≤ n) (hr : r ≤ n) (hM : ∀ x ∈ M, x ≤ n)
    (hPerm : s .kPerm = encPermList M) (hPermT : s .kPermT = [])
    (hP : s .kP = unary p) (hR : s .kR = unary r)
    (hQ : s .kQ = []) (hT1 : s .kT1 = []) :
    ∃ v', Reaches ⟨some .p3ApplyLoop, v0, s⟩
      ⟨some (.ret .p3ApplyRev), v', Function.update s .kPerm (encPermList (M.map (moveRankNat p r)))⟩
      (18 * (M.length + 1) * (n + 1) + 10) := by
  have hread : ∀ (x : ℕ) (rest : List Γ') (vr : Reg) (st : K → List Γ'),
      st .kPerm = unary x ++ [Γ'.comma] ++ rest → st .kQ = [] →
      ∃ vr', Reaches ⟨some .p3ApplyRead, vr, st⟩
        ⟨some (.cmpU1 .kQ .kP .p3ApplyCmpQP), vr',
          Function.update (Function.update st .kPerm rest) .kQ (unary x)⟩
        (x + 1) := by
    intro x rest vr st hPm hQe
    have hloop : ∀ (k a : ℕ) (vr : Reg) (st : K → List Γ'),
        st .kPerm = unary k ++ [Γ'.comma] ++ rest → st .kQ = unary a →
        ∃ vr', Reaches ⟨some .p3ApplyRead, vr, st⟩
          ⟨some (.cmpU1 .kQ .kP .p3ApplyCmpQP), vr',
            Function.update (Function.update st .kPerm rest) .kQ (unary (k + a))⟩
          (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro a vr st hPk hQa
        refine ⟨{ vr with sym := .comma }, ?_⟩
        have hstep : TM2.step fastProg ⟨some .p3ApplyRead, vr, st⟩ =
            some ⟨some (.cmpU1 .kQ .kP .p3ApplyCmpQP), { vr with sym := .comma },
              Function.update (Function.update st .kPerm rest) .kQ (unary (0 + a))⟩ := by
          simp only [TM2.step, fastProg, TM2.stepAux, hPk, unary, List.replicate_zero,
            List.nil_append, List.cons_append, List.head?_cons, Option.getD_some,
            beq_self_eq_true, cond_true, List.tail_cons, Nat.zero_add]
          congr 2; funext j
          by_cases hj1 : j = .kQ
          · subst j; simp [hQa, unary]
          · by_cases hj2 : j = .kPerm
            · subst j; simp [hj1]
            · simp [hj1, hj2]
        simpa using Reaches.step hstep
      | succ k ih =>
        intro a vr st hPk hQa
        have hbc : (Γ'.blank == Γ'.comma) = false := rfl
        let st1 := Function.update (Function.update st .kPerm (unary k ++ [Γ'.comma] ++ rest))
          .kQ (unary (a + 1))
        have hstep : TM2.step fastProg ⟨some .p3ApplyRead, vr, st⟩ =
            some ⟨some .p3ApplyRead, { vr with sym := .blank }, st1⟩ := by
          simp [TM2.step, fastProg, TM2.stepAux, hPk, hQa, unary_succ, hbc, st1]
        obtain ⟨vr', hr1⟩ := ih (a + 1) { vr with sym := .blank } st1 (by simp [st1]) (by simp [st1])
        refine ⟨vr', ?_⟩
        have hupd : Function.update (Function.update st1 .kPerm rest) .kQ (unary (k + (a + 1))) =
            Function.update (Function.update st .kPerm rest) .kQ (unary (k + 1 + a)) := by
          funext j
          by_cases hj1 : j = .kQ
          · subst j; simp only [Function.update_self]; congr 1; omega
          · by_cases hj2 : j = .kPerm
            · subst j; simp [hj1]
            · simp [st1, hj1, hj2]
        rw [hupd] at hr1
        simpa [Nat.add_assoc, Nat.add_comm] using Reaches.step_trans hstep hr1
    simpa using hloop x 0 vr st hPm hQe
  have hloop : ∀ (L : List ℕ) (acc : List Γ') (vr : Reg) (st : K → List Γ'),
      (∀ x ∈ L, x ≤ n) →
      st .kPerm = encPermList L → st .kPermT = acc →
      st .kP = unary p → st .kR = unary r → st .kQ = [] → st .kT1 = [] →
      ∃ vr', Reaches ⟨some .p3ApplyLoop, vr, st⟩
        ⟨some (.revMove .kPermT .kPerm .p3ApplyRev), vr',
          Function.update (Function.update st .kPerm []) .kPermT
            ((encPermList (L.map (moveRankNat p r))).reverse ++ acc)⟩
        (L.length * (12 * n + 15) + 1) := by
    intro L
    induction L with
    | nil =>
      intro acc vr st _ hPm hPT _ _ _ _
      refine ⟨{ vr with bit := false }, ?_⟩
      have hstep : TM2.step fastProg ⟨some .p3ApplyLoop, vr, st⟩ =
          some ⟨some (.revMove .kPermT .kPerm .p3ApplyRev), { vr with bit := false },
            Function.update (Function.update st .kPerm []) .kPermT acc⟩ := by
        simp only [TM2.step, fastProg, TM2.stepAux, hPm, encPermList, List.head?_nil,
          Option.isSome_none, cond_false]
        congr 2; funext j
        by_cases hj1 : j = .kPermT
        · subst j; simp [hPT]
        · by_cases hj2 : j = .kPerm
          · subst j; simp [hPm, encPermList, hj1]
          · simp [hj1, hj2]
      simpa [encPermList] using Reaches.step hstep
    | cons x xs ih =>
      intro acc vr st hBL hPm hPT hPp hRr hQe hT1e
      have hx : x ≤ n := hBL x (List.mem_cons_self ..)
      have hne : (encPermList (x :: xs)).head?.isSome = true := by
        cases x <;> simp [encPermList, unary]
      have hstep1 : TM2.step fastProg ⟨some .p3ApplyLoop, vr, st⟩ =
          some ⟨some .p3ApplyRead, { vr with bit := true }, st⟩ := by
        simp [TM2.step, fastProg, TM2.stepAux, hPm, hne]
      obtain ⟨v1, hr1⟩ := hread x (encPermList xs) { vr with bit := true } st hPm hQe
      let st1 := Function.update (Function.update st .kPerm (encPermList xs)) .kQ (unary x)
      obtain ⟨v2, _, hvc2, hr2⟩ := reaches_cmpU (by decide : K.kQ ≠ K.kP)
        (by decide : K.kQ ≠ K.kT1) (by decide : K.kP ≠ K.kT1) .p3ApplyCmpQP v1 st1 x p
        (by simp [st1]) (by simp [st1, hPp]) (by simp [st1, hT1e])
      let stNext := Function.update (Function.update st1 .kQ []) .kPermT
        (Γ'.comma :: unary (moveRankNat p r x) ++ acc)
      have hone : ∃ v3, Reaches ⟨some (.ret .p3ApplyCmpQP), v2, st1⟩
          ⟨some .p3ApplyLoop, v3, stNext⟩ (8 * n + 10) := by
        rcases lt_trichotomy x p with hlt | heq | hgt
        · -- x < p
          have hcmp : v2.cmp = .lt := by rw [hvc2]; simp [compare, compareOfLessAndEq, hlt]
          have hs1 : TM2.step fastProg ⟨some (.ret .p3ApplyCmpQP), v2, st1⟩ =
              some ⟨some (.cmpU1 .kR .kQ .p3ApplyCmpRQ), v2, st1⟩ := by
            have h1 : (Ordering.lt == Ordering.eq) = false := rfl
            have h2 : (Ordering.lt == Ordering.gt) = false := rfl
            simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp, h1, h2]
          obtain ⟨v3, _, hvc3, hr3⟩ := reaches_cmpU (by decide : K.kR ≠ K.kQ)
            (by decide : K.kR ≠ K.kT1) (by decide : K.kQ ≠ K.kT1) .p3ApplyCmpRQ v2 st1 r x
            (by simp [st1, hRr]) (by simp [st1]) (by simp [st1, hT1e])
          by_cases hrx : r ≤ x
          · have hmr : moveRankNat p r x = x + 1 := by unfold moveRankNat; split_ifs <;> omega
            have hcmp3 : (v3.cmp != .gt) = true := by
              rw [hvc3]; simp only [compare, compareOfLessAndEq]
              split_ifs <;> first | rfl | omega
            let st2 := Function.update st1 .kQ (unary (x + 1))
            have hs2 : TM2.step fastProg ⟨some (.ret .p3ApplyCmpRQ), v3, st1⟩ =
                some ⟨some (.revMove .kQ .kPermT .p3ApplyComma), v3, st2⟩ := by
              simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp3, st2, st1, unary_succ]
            obtain ⟨v4, _, hr4⟩ := reaches_revMove (by decide : K.kQ ≠ K.kPermT) .p3ApplyComma v3 st2
            let st3 := Function.update (Function.update st2 .kQ []) .kPermT ((st2 .kQ).reverse ++ st2 .kPermT)
            have hs3 : TM2.step fastProg ⟨some (.ret .p3ApplyComma), v4, st3⟩ =
                some ⟨some .p3ApplyLoop, v4, stNext⟩ := by
              simp only [TM2.step, fastProg, retStmt, TM2.stepAux]
              congr 2; funext j
              cases j <;> simp [st3, st2, st1, stNext, hPT, hmr, unary_reverse]
            have hmin : min r x ≤ n := le_trans (min_le_right _ _) hx
            have hlenQ : (st2 .kQ).length = x + 1 := by simp [st2, unary_length]
            have htot := (((Reaches.step hs1).trans hr3).trans (Reaches.step hs2)).trans (hr4.trans (Reaches.step hs3))
            rw [hlenQ] at htot
            exact ⟨v4, htot.mono (by omega)⟩
          · have hmr : moveRankNat p r x = x := by unfold moveRankNat; split_ifs <;> omega
            have hcmp3 : (v3.cmp != .gt) = false := by
              rw [hvc3]; simp only [compare, compareOfLessAndEq]
              split_ifs <;> first | rfl | omega
            have hs2 : TM2.step fastProg ⟨some (.ret .p3ApplyCmpRQ), v3, st1⟩ =
                some ⟨some (.revMove .kQ .kPermT .p3ApplyComma), v3, st1⟩ := by
              simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp3]
            obtain ⟨v4, _, hr4⟩ := reaches_revMove (by decide : K.kQ ≠ K.kPermT) .p3ApplyComma v3 st1
            let st3 := Function.update (Function.update st1 .kQ []) .kPermT ((st1 .kQ).reverse ++ st1 .kPermT)
            have hs3 : TM2.step fastProg ⟨some (.ret .p3ApplyComma), v4, st3⟩ =
                some ⟨some .p3ApplyLoop, v4, stNext⟩ := by
              simp only [TM2.step, fastProg, retStmt, TM2.stepAux]
              congr 2; funext j
              cases j <;> simp [st3, st1, stNext, hPT, hmr, unary_reverse]
            have hmin : min r x ≤ n := le_trans (min_le_right _ _) hx
            have hlenQ : (st1 .kQ).length = x := by simp [st1, unary_length]
            have htot := (((Reaches.step hs1).trans hr3).trans (Reaches.step hs2)).trans (hr4.trans (Reaches.step hs3))
            rw [hlenQ] at htot
            exact ⟨v4, htot.mono (by omega)⟩
        · -- x = p
          have hmr : moveRankNat p r x = r := by unfold moveRankNat; simp [heq]
          have hcmp : v2.cmp = .eq := by rw [hvc2, heq]; simp
          have hs1 : TM2.step fastProg ⟨some (.ret .p3ApplyCmpQP), v2, st1⟩ =
              some ⟨some (.copyU1 .kR .kPermT .p3ApplyEqClr), v2, st1⟩ := by
            simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp]
          obtain ⟨v3, _, hr3⟩ := reaches_copyU (by decide : K.kR ≠ K.kPermT)
            (by decide : K.kR ≠ K.kT1) (by decide : K.kPermT ≠ K.kT1) .p3ApplyEqClr v2 st1 r
            (by simp [st1, hRr]) (by simp [st1, hT1e])
          let st2 := Function.update st1 .kPermT (unary r ++ st1 .kPermT)
          let st3 := Function.update st2 .kPermT (Γ'.comma :: st2 .kPermT)
          have hs2 : TM2.step fastProg ⟨some (.ret .p3ApplyEqClr), v3, st2⟩ =
              some ⟨some (.clear .kQ .p3ApplyNext), v3, st3⟩ := by
            simp [TM2.step, fastProg, retStmt, TM2.stepAux, st3]
          obtain ⟨v4, _, hr4⟩ := reaches_clear .kQ .p3ApplyNext v3 st3
          let st4 := Function.update st3 .kQ []
          have hs3 : TM2.step fastProg ⟨some (.ret .p3ApplyNext), v4, st4⟩ =
              some ⟨some .p3ApplyLoop, v4, stNext⟩ := by
            simp only [TM2.step, fastProg, retStmt, TM2.stepAux]
            congr 2; funext j
            cases j <;> simp [st4, st3, st2, st1, stNext, hPT, hmr]
          have hlenQ : (st3 .kQ).length = x := by simp [st3, st2, st1, unary_length]
          have htot := (((Reaches.step hs1).trans hr3).trans (Reaches.step hs2)).trans (hr4.trans (Reaches.step hs3))
          rw [hlenQ] at htot
          exact ⟨v4, htot.mono (by omega)⟩
        · -- p < x
          have hcmp : v2.cmp = .gt := by
            rw [hvc2]; simp [compare, compareOfLessAndEq, not_lt_of_gt hgt, ne_of_gt hgt]
          have hs1 : TM2.step fastProg ⟨some (.ret .p3ApplyCmpQP), v2, st1⟩ =
              some ⟨some (.cmpU1 .kQ .kR .p3ApplyCmpQR), v2, st1⟩ := by
            have h1 : (Ordering.gt == Ordering.eq) = false := rfl
            simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp, h1]
          obtain ⟨v3, _, hvc3, hr3⟩ := reaches_cmpU (by decide : K.kQ ≠ K.kR)
            (by decide : K.kQ ≠ K.kT1) (by decide : K.kR ≠ K.kT1) .p3ApplyCmpQR v2 st1 x r
            (by simp [st1]) (by simp [st1, hRr]) (by simp [st1, hT1e])
          by_cases hxr : x ≤ r
          · have hmr : moveRankNat p r x = x - 1 := by unfold moveRankNat; split_ifs <;> omega
            have hcmp3 : (v3.cmp != .gt) = true := by
              rw [hvc3]; simp only [compare, compareOfLessAndEq]
              split_ifs <;> first | rfl | omega
            let st2 := Function.update st1 .kQ (unary (x - 1))
            have hs2 : TM2.step fastProg ⟨some (.ret .p3ApplyCmpQR), v3, st1⟩ =
                some ⟨some (.revMove .kQ .kPermT .p3ApplyComma), v3, st2⟩ := by
              have hxpos : 1 ≤ x := by omega
              obtain ⟨x', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
              simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp3, st2, st1, unary_succ]
            obtain ⟨v4, _, hr4⟩ := reaches_revMove (by decide : K.kQ ≠ K.kPermT) .p3ApplyComma v3 st2
            let st3 := Function.update (Function.update st2 .kQ []) .kPermT ((st2 .kQ).reverse ++ st2 .kPermT)
            have hs3 : TM2.step fastProg ⟨some (.ret .p3ApplyComma), v4, st3⟩ =
                some ⟨some .p3ApplyLoop, v4, stNext⟩ := by
              simp only [TM2.step, fastProg, retStmt, TM2.stepAux]
              congr 2; funext j
              cases j <;> simp [st3, st2, st1, stNext, hPT, hmr, unary_reverse]
            have hmin : min x r ≤ n := le_trans (min_le_left _ _) hx
            have hlenQ : (st2 .kQ).length = x - 1 := by simp [st2, unary_length]
            have htot := (((Reaches.step hs1).trans hr3).trans (Reaches.step hs2)).trans (hr4.trans (Reaches.step hs3))
            rw [hlenQ] at htot
            exact ⟨v4, htot.mono (by omega)⟩
          · have hmr : moveRankNat p r x = x := by unfold moveRankNat; split_ifs <;> omega
            have hcmp3 : (v3.cmp != .gt) = false := by
              rw [hvc3]; simp only [compare, compareOfLessAndEq]
              split_ifs <;> first | rfl | omega
            have hs2 : TM2.step fastProg ⟨some (.ret .p3ApplyCmpQR), v3, st1⟩ =
                some ⟨some (.revMove .kQ .kPermT .p3ApplyComma), v3, st1⟩ := by
              simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp3]
            obtain ⟨v4, _, hr4⟩ := reaches_revMove (by decide : K.kQ ≠ K.kPermT) .p3ApplyComma v3 st1
            let st3 := Function.update (Function.update st1 .kQ []) .kPermT ((st1 .kQ).reverse ++ st1 .kPermT)
            have hs3 : TM2.step fastProg ⟨some (.ret .p3ApplyComma), v4, st3⟩ =
                some ⟨some .p3ApplyLoop, v4, stNext⟩ := by
              simp only [TM2.step, fastProg, retStmt, TM2.stepAux]
              congr 2; funext j
              cases j <;> simp [st3, st1, stNext, hPT, hmr, unary_reverse]
            have hmin : min x r ≤ n := le_trans (min_le_left _ _) hx
            have hlenQ : (st1 .kQ).length = x := by simp [st1, unary_length]
            have htot := (((Reaches.step hs1).trans hr3).trans (Reaches.step hs2)).trans (hr4.trans (Reaches.step hs3))
            rw [hlenQ] at htot
            exact ⟨v4, htot.mono (by omega)⟩
      obtain ⟨v3, hr3⟩ := hone
      obtain ⟨v4, hr4⟩ := ih (Γ'.comma :: unary (moveRankNat p r x) ++ acc) v3 stNext
        (fun y hy => hBL y (List.mem_cons_of_mem _ hy))
        (by simp [stNext, st1]) (by simp [stNext]) (by simp [stNext, st1, hPp])
        (by simp [stNext, st1, hRr]) (by simp [stNext]) (by simp [stNext, st1, hT1e])
      refine ⟨v4, ?_⟩
      have hupd :
          Function.update (Function.update stNext .kPerm []) .kPermT
            ((encPermList (xs.map (moveRankNat p r))).reverse ++
              (Γ'.comma :: unary (moveRankNat p r x) ++ acc)) =
          Function.update (Function.update st .kPerm []) .kPermT
            ((encPermList ((x :: xs).map (moveRankNat p r))).reverse ++ acc) := by
        funext j
        by_cases hj1 : j = .kPermT
        · subst j
          simp only [Function.update_self, List.map_cons, encPermList, List.reverse_append,
            unary_reverse, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.append_assoc, List.singleton_append, List.cons_append]
        · by_cases hj2 : j = .kPerm
          · subst j; simp [hj1]
          · by_cases hj3 : j = .kQ
            · subst j; simp [stNext, hQe, hj1, hj2]
            · simp [stNext, st1, hj1, hj2, hj3]
      rw [hupd] at hr4
      have hmin : min x p ≤ n := le_trans (min_le_left _ _) hx
      have htot := (((Reaches.step hstep1).trans hr1).trans hr2).trans (hr3.trans hr4)
      exact htot.mono (by simp only [List.length_cons]; nlinarith)
  obtain ⟨v1, hr1⟩ := hloop M [] v0 s hM hPerm hPermT hP hR hQ hT1
  let s1 := Function.update (Function.update s .kPerm []) .kPermT
    ((encPermList (M.map (moveRankNat p r))).reverse ++ [])
  obtain ⟨v2, _, hr2⟩ := reaches_revMove (by decide : K.kPermT ≠ K.kPerm) .p3ApplyRev v1 s1
  have hfin : Function.update (Function.update s1 .kPermT []) .kPerm
      ((s1 .kPermT).reverse ++ s1 .kPerm) =
      Function.update s .kPerm (encPermList (M.map (moveRankNat p r))) := by
    funext j
    cases j <;> simp [s1, hPermT]
  rw [hfin] at hr2
  refine ⟨v2, ?_⟩
  have hlen : (s1 .kPermT).length ≤ M.length * (n + 1) := by
    simp only [s1, Function.update_self, List.append_nil, List.length_reverse]
    have h1 := encPermList_length_le (B := n) (L := M.map (moveRankNat p r)) (fun y hy => by
      rw [List.mem_map] at hy; rcases hy with ⟨x, hx, rfl⟩
      have hxn := hM x hx; unfold moveRankNat; split_ifs <;> omega)
    simpa using h1
  exact (hr1.trans hr2).mono (by nlinarith)

private lemma reaches_p3LoopW {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n))
    (u r : Fin n) (d k c1 c2 : ℕ) (vr : Reg) (st : K → List Γ')
    (hkd : k + d = n) (hc1 : c1 ≤ 2 * k) (hc2 : c2 ≤ 2 * k)
    (hflg : vr.flag = decide (r ≤ π u))
    (hst : st = (fun j => match j with
      | .kN => unary n
      | .kAdj => encAdj adj
      | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
      | .kU => unary u.val
      | .kR => unary r.val
      | .kP => unary (π u).val
      | .kW => unary k
      | .kC1 => unary c1
      | .kC2 => unary c2
      | _ => [])) :
    ∃ vr', vr'.flag = decide (c2 + sumFrom (fun w : Fin n =>
        (if w ≠ u ∧ (if r ≤ π u then π w < r else π w ≤ r) ∧ adj u w = true then 1 else 0) +
        (if w ≠ u ∧ ¬ (if r ≤ π u then π w < r else π w ≤ r) ∧ adj w u = true then 1 else 0)) k <
        c1 + sumFrom (fun w : Fin n =>
        (if w ≠ u ∧ π w < π u ∧ adj u w = true then 1 else 0) +
        (if w ≠ u ∧ π u < π w ∧ adj w u = true then 1 else 0)) k) ∧
      Reaches ⟨some .p3LoopW, vr, st⟩
        ⟨some (.ret .p3ClrC2), vr', (fun j => match j with
          | .kN => unary n
          | .kAdj => encAdj adj
          | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
          | .kU => unary u.val
          | .kR => unary r.val
          | .kP => unary (π u).val
          | _ => [])⟩
        (d * (25 * (n + 1) ^ 2 + 50) + (15 * n + 20)) := by
  induction d generalizing k c1 c2 vr st with
  | zero =>
    have hkn : k = n := by omega
    subst k
    have hstep0 : TM2.step fastProg ⟨some .p3LoopW, vr, st⟩ =
        some ⟨some (.cmpU1 .kW .kN .p3CmpW), vr, st⟩ := rfl
    obtain ⟨v1, _, hvc1, hr1⟩ := reaches_cmpU (by decide : K.kW ≠ K.kN)
      (by decide : K.kW ≠ K.kT1) (by decide : K.kN ≠ K.kT1) .p3CmpW vr st n n
      (by rw [hst]) (by rw [hst]) (by rw [hst])
    have hcmp_eq : (v1.cmp == .eq) = true := by rw [hvc1]; simp
    have hstep1 : TM2.step fastProg ⟨some (.ret .p3CmpW), v1, st⟩ =
        some ⟨some (.clear .kW .p3DoneW1), v1, st⟩ := by
      simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_eq]
    obtain ⟨v2, _, hr2⟩ := reaches_clear .kW .p3DoneW1 v1 st
    let st1 := Function.update st .kW []
    have hstep2 : TM2.step fastProg ⟨some (.ret .p3DoneW1), v2, st1⟩ =
        some ⟨some (.cmpU1 .kC2 .kC1 .p3CmpCost), v2, st1⟩ := rfl
    obtain ⟨v3, _, hvc3, hr3⟩ := reaches_cmpU (by decide : K.kC2 ≠ K.kC1)
      (by decide : K.kC2 ≠ K.kT1) (by decide : K.kC1 ≠ K.kT1) .p3CmpCost v2 st1 c2 c1
      (by simp [st1, hst]) (by simp [st1, hst]) (by simp [st1, hst])
    let v4 : Reg := { v3 with flag := (v3.cmp == .lt) }
    have hstep3 : TM2.step fastProg ⟨some (.ret .p3CmpCost), v3, st1⟩ =
        some ⟨some (.clear .kC1 .p3ClrC1), v4, st1⟩ := rfl
    obtain ⟨v5, hvf5, hr4⟩ := reaches_clear .kC1 .p3ClrC1 v4 st1
    let st2 := Function.update st1 .kC1 []
    have hstep4 : TM2.step fastProg ⟨some (.ret .p3ClrC1), v5, st2⟩ =
        some ⟨some (.clear .kC2 .p3ClrC2), v5, st2⟩ := rfl
    obtain ⟨v6, hvf6, hr5⟩ := reaches_clear .kC2 .p3ClrC2 v5 st2
    have hflag : v6.flag = decide (c2 < c1) := by
      rw [hvf6, hvf5]; dsimp [v4]; rw [hvc3]
      simp only [compare, compareOfLessAndEq]
      by_cases hlt : c2 < c1
      · simp [hlt]
      · simp only [hlt, ↓reduceIte, decide_false]
        split_ifs <;> rfl
    have hfin : Function.update st2 .kC2 [] = (fun j => match j with
      | .kN => unary n
      | .kAdj => encAdj adj
      | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
      | .kU => unary u.val
      | .kR => unary r.val
      | .kP => unary (π u).val
      | _ => []) := by
      funext j; cases j <;> simp [st2, st1, hst]
    rw [hfin] at hr5
    refine ⟨v6, by rw [sumFrom_ge _ le_rfl, sumFrom_ge _ le_rfl, Nat.add_zero, Nat.add_zero]; exact hflag, ?_⟩
    have htot := (((((Reaches.step hstep0).trans hr1).trans (Reaches.step hstep1)).trans hr2).trans
      (((Reaches.step hstep2).trans hr3).trans (Reaches.step hstep3))).trans
      ((hr4.trans (Reaches.step hstep4)).trans hr5)
    have hlenW : (st .kW).length = n := by rw [hst]; exact unary_length n
    have hlenC1 : (st1 .kC1).length = c1 := by simp [st1, hst, unary_length]
    have hlenC2 : (st2 .kC2).length = c2 := by simp [st2, st1, hst, unary_length]
    have hmin : min c2 c1 ≤ 2 * n := le_trans (min_le_left _ _) hc2
    rw [hlenW, hlenC1, hlenC2] at htot
    exact htot.mono (by omega)
  | succ d ih =>
    have hklt : k < n := by omega
    let w : Fin n := ⟨k, hklt⟩
    have hstep0 : TM2.step fastProg ⟨some .p3LoopW, vr, st⟩ =
        some ⟨some (.cmpU1 .kW .kN .p3CmpW), vr, st⟩ := rfl
    obtain ⟨v1, hvf1, hvc1, hr1⟩ := reaches_cmpU (by decide : K.kW ≠ K.kN)
      (by decide : K.kW ≠ K.kT1) (by decide : K.kN ≠ K.kT1) .p3CmpW vr st k n
      (by rw [hst]) (by rw [hst]) (by rw [hst])
    have hcmp_ne : (v1.cmp == .eq) = false := by
      rw [hvc1]; have : compare k n = .lt := by simp [compare, compareOfLessAndEq, hklt]
      rw [this]; rfl
    have hstep1 : TM2.step fastProg ⟨some (.ret .p3CmpW), v1, st⟩ =
        some ⟨some (.cmpU1 .kW .kU .p3CmpWU), v1, st⟩ := by
      simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_ne]
    obtain ⟨v2, hvf2, hvc2, hr2⟩ := reaches_cmpU (by decide : K.kW ≠ K.kU)
      (by decide : K.kW ≠ K.kT1) (by decide : K.kU ≠ K.kT1) .p3CmpWU v1 st k u.val
      (by rw [hst]) (by rw [hst]) (by rw [hst])
    let oldAdd := (if w ≠ u ∧ π w < π u ∧ adj u w = true then 1 else 0) +
      (if w ≠ u ∧ π u < π w ∧ adj w u = true then 1 else 0)
    let newAdd := (if w ≠ u ∧ (if r ≤ π u then π w < r else π w ≤ r) ∧ adj u w = true then 1 else 0) +
      (if w ≠ u ∧ ¬ (if r ≤ π u then π w < r else π w ≤ r) ∧ adj w u = true then 1 else 0)
    let stNext : K → List Γ' := fun j => match j with
      | .kN => unary n
      | .kAdj => encAdj adj
      | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
      | .kU => unary u.val
      | .kR => unary r.val
      | .kP => unary (π u).val
      | .kW => unary (k + 1)
      | .kC1 => unary (c1 + oldAdd)
      | .kC2 => unary (c2 + newAdd)
      | _ => []
    have hstepW : ∃ v3, v3.flag = vr.flag ∧
        Reaches ⟨some (.ret .p3CmpWU), v2, st⟩ ⟨some .p3LoopW, v3, stNext⟩
          (20 * (n + 1) ^ 2 + 40) := by
      by_cases hwu : w = u
      · have hku : k = u.val := congrArg Fin.val hwu
        have hcmp_eq : (v2.cmp == .eq) = true := by rw [hvc2, hku]; simp
        have hs : TM2.step fastProg ⟨some (.ret .p3CmpWU), v2, st⟩ =
            some ⟨some .p3LoopW, v2, stNext⟩ := by
          simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_eq, cond_true]
          congr 2; funext j
          cases j <;> simp [stNext, hst, oldAdd, newAdd, hwu, unary_succ]
        exact ⟨v2, hvf2.trans hvf1, (Reaches.step hs).mono (by omega)⟩
      · have hku : k ≠ u.val := fun h => hwu (Fin.ext h)
        have hcmp_ne2 : (v2.cmp == .eq) = false := by
          rw [hvc2]; simp only [compare, compareOfLessAndEq]
          split_ifs <;> first | rfl | omega
        have hs1 : TM2.step fastProg ⟨some (.ret .p3CmpWU), v2, st⟩ =
            some ⟨some (.getPermIdx .kW .kQ .p3GotQ), v2, st⟩ := by
          simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_ne2]
        let Lπ := List.ofFn fun i : Fin n => (π i).val
        have hLk : k < Lπ.length := by simp [Lπ, hklt]
        obtain ⟨v3, hvf3, hr3⟩ := reaches_getPerm (idx := .kW) (dst := .kQ)
          (by decide) (by decide) (by decide) .p3GotQ v2 st Lπ k hLk
          (by rw [hst]) (by rw [hst]) (by rw [hst]) (by rw [hst]) (by rw [hst])
        let st1 := Function.update st .kQ (unary (π w).val)
        have hLget : Lπ[k] = (π w).val := by simp [Lπ, w]
        rw [hLget] at hr3
        have hs2 : TM2.step fastProg ⟨some (.ret .p3GotQ), v3, st1⟩ =
            some ⟨some (.cmpU1 .kQ .kP .p3CmpQP), v3, st1⟩ := rfl
        obtain ⟨v4, hvf4, hvc4, hr4⟩ := reaches_cmpU (by decide : K.kQ ≠ K.kP)
          (by decide : K.kQ ≠ K.kT1) (by decide : K.kP ≠ K.kT1) .p3CmpQP v3 st1
          (π w).val (π u).val (by simp [st1]) (by simp [st1, hst]) (by simp [st1, hst])
        have hpw_ne : (π w).val ≠ (π u).val := fun h => hwu (π.injective (Fin.ext h))
        -- Old adjacency lookup
        have hold : ∃ v5, v5.flag = vr.flag ∧
            Reaches ⟨some (.ret .p3CmpQP), v4, st1⟩
              ⟨some (.cmpU1 .kQ .kR .p3CmpQR), v5, Function.update st1 .kC1 (unary (c1 + oldAdd))⟩
              (6 * (n + 1) ^ 2 + 15) := by
          by_cases hlt_p : π w < π u
          · have hltv : (π w).val < (π u).val := hlt_p
            have hcmp_lt : (v4.cmp == .lt) = true := by
              rw [hvc4]; simp [compare, compareOfLessAndEq, hltv]
            have hsa : TM2.step fastProg ⟨some (.ret .p3CmpQP), v4, st1⟩ =
                some ⟨some (.getAdjRow .kU .kW .p3OldAdj), v4, st1⟩ := by
              simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_lt]
            obtain ⟨v5, hvf5, hvb5, hra⟩ := reaches_getAdj (row := .kU) (col := .kW)
              (by decide) (by decide) (by decide) .p3OldAdj v4 st1 adj u w
              (by simp [st1, hst]) (by simp [st1, hst]) (by simp [st1, hst])
              (by simp [st1, hst]) (by simp [st1, hst]; rfl) (by simp [st1, hst]) (by simp [st1, hst])
            have hsb : TM2.step fastProg ⟨some (.ret .p3OldAdj), v5, st1⟩ =
                some ⟨some (.cmpU1 .kQ .kR .p3CmpQR), v5, Function.update st1 .kC1 (unary (c1 + oldAdd))⟩ := by
              cases hb : adj u w with
              | false =>
                have hv5b : v5.bit = false := hvb5.trans hb
                have ho0 : oldAdd = 0 := by
                  dsimp [oldAdd]; simp [hwu, hb, not_lt_of_gt hlt_p]
                simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hv5b, cond_false]
                congr 2; funext j; by_cases hj : j = .kC1
                · subst j; simp [st1, hst, ho0]
                · simp [hj]
              | true =>
                have hv5b : v5.bit = true := hvb5.trans hb
                have ho1 : oldAdd = 1 := by
                  dsimp [oldAdd]; simp [hwu, hb, hlt_p, not_lt_of_gt hlt_p]
                simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hv5b, cond_true]
                congr 2; funext j; by_cases hj : j = .kC1
                · subst j; simp [st1, hst, ho1, unary_succ]
                · simp [hj]
            exact ⟨v5, hvf5.trans (hvf4.trans (hvf3.trans (hvf2.trans hvf1))),
              (((Reaches.step hsa).trans hra).trans (Reaches.step hsb)).mono (by omega)⟩
          · have hgt_p : π u < π w := lt_of_le_of_ne (not_lt.mp hlt_p) (fun h => hpw_ne (congrArg Fin.val h).symm)
            have hcmp_nlt : (v4.cmp == .lt) = false := by
              rw [hvc4]; simp only [compare, compareOfLessAndEq, show ¬ (π w).val < (π u).val from hlt_p, ↓reduceIte]
              split_ifs <;> rfl
            have hsa : TM2.step fastProg ⟨some (.ret .p3CmpQP), v4, st1⟩ =
                some ⟨some (.getAdjRow .kW .kU .p3OldAdj), v4, st1⟩ := by
              simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_nlt]
            obtain ⟨v5, hvf5, hvb5, hra⟩ := reaches_getAdj (row := .kW) (col := .kU)
              (by decide) (by decide) (by decide) .p3OldAdj v4 st1 adj w u
              (by simp [st1, hst]) (by simp [st1, hst]) (by simp [st1, hst])
              (by simp [st1, hst]; rfl) (by simp [st1, hst]) (by simp [st1, hst]) (by simp [st1, hst])
            have hsb : TM2.step fastProg ⟨some (.ret .p3OldAdj), v5, st1⟩ =
                some ⟨some (.cmpU1 .kQ .kR .p3CmpQR), v5, Function.update st1 .kC1 (unary (c1 + oldAdd))⟩ := by
              cases hb : adj w u with
              | false =>
                have hv5b : v5.bit = false := hvb5.trans hb
                have ho0 : oldAdd = 0 := by
                  dsimp [oldAdd]; simp [hwu, hb, hlt_p]
                simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hv5b, cond_false]
                congr 2; funext j; by_cases hj : j = .kC1
                · subst j; simp [st1, hst, ho0]
                · simp [hj]
              | true =>
                have hv5b : v5.bit = true := hvb5.trans hb
                have ho1 : oldAdd = 1 := by
                  dsimp [oldAdd]; simp [hwu, hb, hlt_p, hgt_p]
                simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hv5b, cond_true]
                congr 2; funext j; by_cases hj : j = .kC1
                · subst j; simp [st1, hst, ho1, unary_succ]
                · simp [hj]
            exact ⟨v5, hvf5.trans (hvf4.trans (hvf3.trans (hvf2.trans hvf1))),
              (((Reaches.step hsa).trans hra).trans (Reaches.step hsb)).mono (by omega)⟩
        obtain ⟨v5, hvf5, hr5⟩ := hold
        let st2 := Function.update st1 .kC1 (unary (c1 + oldAdd))
        obtain ⟨v6, hvf6, hvc6, hr6⟩ := reaches_cmpU (by decide : K.kQ ≠ K.kR)
          (by decide : K.kQ ≠ K.kT1) (by decide : K.kR ≠ K.kT1) .p3CmpQR v5 st2
          (π w).val r.val (by simp [st2, st1]) (by simp [st2, st1, hst]) (by simp [st2, st1, hst])
        -- New adjacency lookup
        have hcond_eq : (if v6.flag then (v6.cmp == .lt) else (v6.cmp != .gt)) =
            decide (if r ≤ π u then π w < r else π w ≤ r) := by
          rw [hvf6, hvf5, hflg, hvc6]
          by_cases hru : r ≤ π u
          · simp only [hru, decide_true, ↓reduceIte, compare, compareOfLessAndEq, Fin.lt_def]
            by_cases hwr : (π w).val < r.val
            · simp [hwr]
            · simp only [hwr, ↓reduceIte, decide_false]; split_ifs <;> rfl
          · simp only [hru, decide_false, Bool.false_eq_true, ↓reduceIte, compare, compareOfLessAndEq, Fin.le_def]
            by_cases hwr : (π w).val ≤ r.val
            · simp only [hwr, decide_true]; split_ifs <;> first | rfl | omega
            · simp only [hwr, decide_false]; split_ifs <;> first | rfl | omega
        have hnew : ∃ v7, v7.flag = vr.flag ∧
            Reaches ⟨some (.ret .p3CmpQR), v6, st2⟩
              ⟨some (.clear .kQ .p3NextW), v7, Function.update st2 .kC2 (unary (c2 + newAdd))⟩
              (6 * (n + 1) ^ 2 + 15) := by
          by_cases hlt_new : if r ≤ π u then π w < r else π w ≤ r
          · have hcond : (if v6.flag then (v6.cmp == .lt) else (v6.cmp != .gt)) = true := by
              rw [hcond_eq]; exact decide_eq_true hlt_new
            have hsa : TM2.step fastProg ⟨some (.ret .p3CmpQR), v6, st2⟩ =
                some ⟨some (.getAdjRow .kU .kW .p3NewAdj), v6, st2⟩ := by
              simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcond]
            obtain ⟨v7, hvf7, hvb7, hra⟩ := reaches_getAdj (row := .kU) (col := .kW)
              (by decide) (by decide) (by decide) .p3NewAdj v6 st2 adj u w
              (by simp [st2, st1, hst]) (by simp [st2, st1, hst]) (by simp [st2, st1, hst])
              (by simp [st2, st1, hst]) (by simp [st2, st1, hst]; rfl)
              (by simp [st2, st1, hst]) (by simp [st2, st1, hst])
            have hsb : TM2.step fastProg ⟨some (.ret .p3NewAdj), v7, st2⟩ =
                some ⟨some (.clear .kQ .p3NextW), v7, Function.update st2 .kC2 (unary (c2 + newAdd))⟩ := by
              cases hb : adj u w with
              | false =>
                have hv7b : v7.bit = false := hvb7.trans hb
                have hn0 : newAdd = 0 := by dsimp [newAdd]; simp [hwu, hlt_new, hb]
                simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hv7b, cond_false]
                congr 2; funext j; by_cases hj : j = .kC2
                · subst j; simp [st2, st1, hst, hn0]
                · simp [hj]
              | true =>
                have hv7b : v7.bit = true := hvb7.trans hb
                have hn1 : newAdd = 1 := by dsimp [newAdd]; simp [hwu, hlt_new, hb]
                simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hv7b, cond_true]
                congr 2; funext j; by_cases hj : j = .kC2
                · subst j; simp [st2, st1, hst, hn1, unary_succ]
                · simp [hj]
            exact ⟨v7, hvf7.trans (hvf6.trans hvf5),
              (((Reaches.step hsa).trans hra).trans (Reaches.step hsb)).mono (by omega)⟩
          · have hcond : (if v6.flag then (v6.cmp == .lt) else (v6.cmp != .gt)) = false := by
              rw [hcond_eq]; exact decide_eq_false hlt_new
            have hsa : TM2.step fastProg ⟨some (.ret .p3CmpQR), v6, st2⟩ =
                some ⟨some (.getAdjRow .kW .kU .p3NewAdj), v6, st2⟩ := by
              simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcond]
            obtain ⟨v7, hvf7, hvb7, hra⟩ := reaches_getAdj (row := .kW) (col := .kU)
              (by decide) (by decide) (by decide) .p3NewAdj v6 st2 adj w u
              (by simp [st2, st1, hst]) (by simp [st2, st1, hst]) (by simp [st2, st1, hst])
              (by simp [st2, st1, hst]; rfl) (by simp [st2, st1, hst])
              (by simp [st2, st1, hst]) (by simp [st2, st1, hst])
            have hsb : TM2.step fastProg ⟨some (.ret .p3NewAdj), v7, st2⟩ =
                some ⟨some (.clear .kQ .p3NextW), v7, Function.update st2 .kC2 (unary (c2 + newAdd))⟩ := by
              cases hb : adj w u with
              | false =>
                have hv7b : v7.bit = false := hvb7.trans hb
                have hn0 : newAdd = 0 := by dsimp [newAdd]; simp [hwu, hlt_new, hb]
                simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hv7b, cond_false]
                congr 2; funext j; by_cases hj : j = .kC2
                · subst j; simp [st2, st1, hst, hn0]
                · simp [hj]
              | true =>
                have hv7b : v7.bit = true := hvb7.trans hb
                have hn1 : newAdd = 1 := by dsimp [newAdd]; simp [hwu, hlt_new, hb]
                simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hv7b, cond_true]
                congr 2; funext j; by_cases hj : j = .kC2
                · subst j; simp [st2, st1, hst, hn1, unary_succ]
                · simp [hj]
            exact ⟨v7, hvf7.trans (hvf6.trans hvf5),
              (((Reaches.step hsa).trans hra).trans (Reaches.step hsb)).mono (by omega)⟩
        obtain ⟨v7, hvf7, hr7⟩ := hnew
        let st3 := Function.update st2 .kC2 (unary (c2 + newAdd))
        obtain ⟨v8, hvf8, hr8⟩ := reaches_clear .kQ .p3NextW v7 st3
        let st4 := Function.update st3 .kQ []
        have hs3 : TM2.step fastProg ⟨some (.ret .p3NextW), v8, st4⟩ =
            some ⟨some .p3LoopW, v8, stNext⟩ := by
          simp only [TM2.step, fastProg, retStmt, TM2.stepAux]
          congr 2; funext j
          cases j <;> simp [st4, st3, st2, st1, stNext, hst, unary_succ]
        refine ⟨v8, hvf8.trans hvf7, ?_⟩
        have htot := ((((((Reaches.step hs1).trans hr3).trans (Reaches.step hs2)).trans hr4).trans hr5).trans
          (hr6.trans hr7)).trans (hr8.trans (Reaches.step hs3))
        have hLlen : (encPermList Lπ).length ≤ n * (n + 1) := by
          have h1 := encPermList_length_le (B := n) (L := Lπ) (fun y hy => by
            rw [List.mem_ofFn] at hy; rcases hy with ⟨i, rfl⟩; exact le_of_lt (π i).isLt)
          simpa [Lπ] using h1
        have hlenQ : (st3 .kQ).length ≤ n := by
          simp [st3, st2, st1, unary_length, le_of_lt (π w).isLt]
        have hmin1 : min (π w).val (π u).val ≤ n := le_trans (min_le_left _ _) (le_of_lt (π w).isLt)
        have hmin2 : min (π w).val r.val ≤ n := le_trans (min_le_left _ _) (le_of_lt (π w).isLt)
        exact htot.mono (by nlinarith)
    obtain ⟨v3, hvf3, hr3⟩ := hstepW
    have ho_le : oldAdd ≤ 2 := by dsimp [oldAdd]; split_ifs <;> omega
    have hn_le : newAdd ≤ 2 := by dsimp [newAdd]; split_ifs <;> omega
    obtain ⟨v4, hvf4, hr4⟩ := ih (k + 1) (c1 + oldAdd) (c2 + newAdd) v3 stNext
      (by omega) (by omega) (by omega) (hvf3.trans hflg) rfl
    refine ⟨v4, ?_, ?_⟩
    · rw [sumFrom_step _ hklt, sumFrom_step _ hklt]
      simpa only [oldAdd, newAdd, w, Nat.add_assoc] using hvf4
    · have htot := ((((Reaches.step hstep0).trans hr1).trans (Reaches.step hstep1)).trans hr2).trans
        (hr3.trans hr4)
      have hmin1 : min k n ≤ n := min_le_right _ _
      have hmin2 : min k u.val ≤ n := le_trans (min_le_left _ _) (le_of_lt hklt)
      exact htot.mono (by nlinarith)

private lemma reaches_p3LoopR {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n))
    (u : Fin n) (d r₀ : ℕ) (vr : Reg) (st : K → List Γ')
    (hrd : r₀ + d = n)
    (hst : st = (fun j => match j with
      | .kN => unary n
      | .kAdj => encAdj adj
      | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
      | .kU => unary u.val
      | .kR => unary r₀
      | .kP => unary (π u).val
      | _ => [])) :
    match findImpRFrom adj π u d r₀ with
    | some r =>
      ∃ vr', Reaches ⟨some .p3LoopR, vr, st⟩
        ⟨some .p3Outer, vr', (fun j => match j with
          | .kN => unary n
          | .kAdj => encAdj adj
          | .kPerm => encPermList (List.ofFn fun i : Fin n => (movePerm π u r i).val)
          | _ => [])⟩
        (d * (30 * (n + 1) ^ 3 + 120 * (n + 1) + 60) + (20 * (n + 1) ^ 2 + 50))
    | none =>
      ∃ vr', Reaches ⟨some .p3LoopR, vr, st⟩
        ⟨some .p3LoopU, vr', (fun j => match j with
          | .kN => unary n
          | .kAdj => encAdj adj
          | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
          | .kU => unary (u.val + 1)
          | _ => [])⟩
        (d * (30 * (n + 1) ^ 3 + 120 * (n + 1) + 60) + (10 * n + 20)) := by
  induction d generalizing r₀ vr st with
  | zero =>
    have hrn : r₀ = n := by omega
    subst r₀
    simp only [findImpRFrom]
    have hstep0 : TM2.step fastProg ⟨some .p3LoopR, vr, st⟩ =
        some ⟨some (.cmpU1 .kR .kN .p3CmpR), vr, st⟩ := rfl
    obtain ⟨v1, _, hvc1, hr1⟩ := reaches_cmpU (by decide : K.kR ≠ K.kN)
      (by decide : K.kR ≠ K.kT1) (by decide : K.kN ≠ K.kT1) .p3CmpR vr st n n
      (by rw [hst]) (by rw [hst]) (by rw [hst])
    have hcmp_eq : (v1.cmp == .eq) = true := by rw [hvc1]; simp
    have hstep1 : TM2.step fastProg ⟨some (.ret .p3CmpR), v1, st⟩ =
        some ⟨some (.clear .kR .p3DoneR1), v1, st⟩ := by
      simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_eq]
    obtain ⟨v2, _, hr2⟩ := reaches_clear .kR .p3DoneR1 v1 st
    let st1 := Function.update st .kR []
    have hstep2 : TM2.step fastProg ⟨some (.ret .p3DoneR1), v2, st1⟩ =
        some ⟨some (.clear .kP .p3DoneR2), v2, st1⟩ := rfl
    obtain ⟨v3, _, hr3⟩ := reaches_clear .kP .p3DoneR2 v2 st1
    let st2 := Function.update st1 .kP []
    have hstep3 : TM2.step fastProg ⟨some (.ret .p3DoneR2), v3, st2⟩ =
        some ⟨some .p3LoopU, v3, (fun j => match j with
          | .kN => unary n
          | .kAdj => encAdj adj
          | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
          | .kU => unary (u.val + 1)
          | _ => [])⟩ := by
      simp only [TM2.step, fastProg, retStmt, TM2.stepAux]
      congr 2; funext j
      cases j <;> simp [st2, st1, hst, unary_succ]
    refine ⟨v3, ?_⟩
    have htot := ((((Reaches.step hstep0).trans hr1).trans (Reaches.step hstep1)).trans hr2).trans
      (((Reaches.step hstep2).trans hr3).trans (Reaches.step hstep3))
    have hlenR : (st .kR).length = n := by rw [hst]; exact unary_length n
    have hlenP : (st1 .kP).length ≤ n := by simp [st1, hst, unary_length, le_of_lt (π u).isLt]
    rw [hlenR] at htot
    exact htot.mono (by omega)
  | succ d ih =>
    have hrlt : r₀ < n := by omega
    let r : Fin n := ⟨r₀, hrlt⟩
    have hstep0 : TM2.step fastProg ⟨some .p3LoopR, vr, st⟩ =
        some ⟨some (.cmpU1 .kR .kN .p3CmpR), vr, st⟩ := rfl
    obtain ⟨v1, _, hvc1, hr1⟩ := reaches_cmpU (by decide : K.kR ≠ K.kN)
      (by decide : K.kR ≠ K.kT1) (by decide : K.kN ≠ K.kT1) .p3CmpR vr st r₀ n
      (by rw [hst]) (by rw [hst]) (by rw [hst])
    have hcmp_ne : (v1.cmp == .eq) = false := by
      rw [hvc1]; have : compare r₀ n = .lt := by simp [compare, compareOfLessAndEq, hrlt]
      rw [this]; rfl
    have hstep1 : TM2.step fastProg ⟨some (.ret .p3CmpR), v1, st⟩ =
        some ⟨some (.cmpU1 .kR .kP .p3GotFlag), v1, st⟩ := by
      simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_ne]
    obtain ⟨v2, _, hvc2, hr2⟩ := reaches_cmpU (by decide : K.kR ≠ K.kP)
      (by decide : K.kR ≠ K.kT1) (by decide : K.kP ≠ K.kT1) .p3GotFlag v1 st r₀ (π u).val
      (by rw [hst]) (by rw [hst]) (by rw [hst])
    let v3 : Reg := { v2 with flag := (v2.cmp != .gt) }
    have hstep2 : TM2.step fastProg ⟨some (.ret .p3GotFlag), v2, st⟩ =
        some ⟨some .p3LoopW, v3, st⟩ := rfl
    have hv3_flag : v3.flag = decide (r ≤ π u) := by
      dsimp [v3]; rw [hvc2]
      simp only [compare, compareOfLessAndEq, Fin.le_def, r]
      by_cases hle : r₀ ≤ (π u).val
      · simp only [hle, decide_true]; split_ifs <;> first | rfl | omega
      · simp only [hle, decide_false]; split_ifs <;> first | rfl | omega
    obtain ⟨v4, hvf4, hr3⟩ := reaches_p3LoopW adj π u r n 0 0 0 v3 st (by omega) le_rfl le_rfl hv3_flag
      (by funext j; cases j <;> simp [hst, unary]; rfl)
    have hv4_flag : v4.flag = decide (newCostAt adj π u r < oldCostAt adj π u) := by
      simpa [sumFrom_zero, oldCostAt, newCostAt] using hvf4
    have hst_back : (fun j => match j with
      | .kN => unary n
      | .kAdj => encAdj adj
      | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
      | .kU => unary u.val
      | .kR => unary r.val
      | .kP => unary (π u).val
      | _ => []) = st := by
      funext j; cases j <;> simp [hst]; rfl
    rw [hst_back] at hr3
    simp only [findImpRFrom, hrlt, ↓reduceDIte]
    by_cases himp : newCostAt adj π u r < oldCostAt adj π u
    · rw [if_pos himp]
      have hf_t : v4.flag = true := hv4_flag.trans (decide_eq_true himp)
      have hstep3 : TM2.step fastProg ⟨some (.ret .p3ClrC2), v4, st⟩ =
          some ⟨some .p3ApplyLoop, v4, st⟩ := by
        simp [TM2.step, fastProg, retStmt, TM2.stepAux, hf_t]
      let Lπ := List.ofFn fun i : Fin n => (π i).val
      obtain ⟨v5, hr4⟩ := reaches_p3Apply n (π u).val r₀ Lπ v4 st
        (le_of_lt (π u).isLt) (le_of_lt hrlt)
        (fun x hx => by rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact le_of_lt (π i).isLt)
        (by rw [hst]) (by rw [hst]) (by rw [hst]) (by rw [hst]) (by rw [hst]) (by rw [hst])
      let st1 := Function.update st .kPerm (encPermList (Lπ.map (moveRankNat (π u).val r₀)))
      have hstep4 : TM2.step fastProg ⟨some (.ret .p3ApplyRev), v5, st1⟩ =
          some ⟨some (.clear .kU .p3Restart1), v5, st1⟩ := rfl
      obtain ⟨v6, _, hr5⟩ := reaches_clear .kU .p3Restart1 v5 st1
      let st2 := Function.update st1 .kU []
      have hstep5 : TM2.step fastProg ⟨some (.ret .p3Restart1), v6, st2⟩ =
          some ⟨some (.clear .kR .p3Restart2), v6, st2⟩ := rfl
      obtain ⟨v7, _, hr6⟩ := reaches_clear .kR .p3Restart2 v6 st2
      let st3 := Function.update st2 .kR []
      have hstep6 : TM2.step fastProg ⟨some (.ret .p3Restart2), v7, st3⟩ =
          some ⟨some (.clear .kP .p3Restart3), v7, st3⟩ := rfl
      obtain ⟨v8, _, hr7⟩ := reaches_clear .kP .p3Restart3 v7 st3
      let st4 := Function.update st3 .kP []
      have hstep7 : TM2.step fastProg ⟨some (.ret .p3Restart3), v8, st4⟩ =
          some ⟨some .p3Outer, v8, st4⟩ := rfl
      have hmap_eq : Lπ.map (moveRankNat (π u).val r₀) =
          List.ofFn fun i : Fin n => (movePerm π u r i).val := by
        simp [Lπ, List.map_ofFn, Function.comp_def, movePerm_apply_val, r]
      have hst4_eq : st4 = (fun j => match j with
        | .kN => unary n
        | .kAdj => encAdj adj
        | .kPerm => encPermList (List.ofFn fun i : Fin n => (movePerm π u r i).val)
        | _ => []) := by
        funext j; cases j <;> simp [st4, st3, st2, st1, hst, hmap_eq]
      refine ⟨v8, ?_⟩
      have htot := ((((((Reaches.step hstep0).trans hr1).trans (Reaches.step hstep1)).trans hr2).trans
        ((Reaches.step hstep2).trans hr3)).trans ((Reaches.step hstep3).trans hr4)).trans
        ((((Reaches.step hstep4).trans hr5).trans ((Reaches.step hstep5).trans hr6)).trans
          (((Reaches.step hstep6).trans hr7).trans (Reaches.step hstep7)))
      rw [hst4_eq] at htot
      have hmin1 : min r₀ n ≤ n := min_le_right _ _
      have hmin2 : min r₀ (π u).val ≤ n := le_trans (min_le_left _ _) (le_of_lt hrlt)
      have hLlen : Lπ.length = n := by simp [Lπ]
      have hlenU : (st1 .kU).length ≤ n := by simp [st1, hst, unary_length, le_of_lt u.isLt]
      have hlenR : (st2 .kR).length ≤ n := by simp [st2, st1, hst, unary_length, le_of_lt hrlt]
      have hlenP : (st3 .kP).length ≤ n := by simp [st3, st2, st1, hst, unary_length, le_of_lt (π u).isLt]
      rw [hLlen] at htot
      have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hnm : n * (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by
        calc n * (n + 1) ^ 2 ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ n)
          _ = (n + 1) ^ 3 := by ring
      exact htot.mono (by nlinarith)
    · rw [if_neg himp]
      have hf_f : v4.flag = false := hv4_flag.trans (decide_eq_false himp)
      let st1 : K → List Γ' := fun j => match j with
        | .kN => unary n
        | .kAdj => encAdj adj
        | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
        | .kU => unary u.val
        | .kR => unary (r₀ + 1)
        | .kP => unary (π u).val
        | _ => []
      have hstep3 : TM2.step fastProg ⟨some (.ret .p3ClrC2), v4, st⟩ =
          some ⟨some .p3LoopR, v4, st1⟩ := by
        simp only [TM2.step, fastProg, retStmt, TM2.stepAux, hf_f, cond_false]
        congr 2; funext j
        cases j <;> simp [st1, hst, unary_succ]
      have hpre := ((((Reaches.step hstep0).trans hr1).trans (Reaches.step hstep1)).trans hr2).trans
        (((Reaches.step hstep2).trans hr3).trans (Reaches.step hstep3))
      have hmin1 : min r₀ n ≤ n := min_le_right _ _
      have hmin2 : min r₀ (π u).val ≤ n := le_trans (min_le_left _ _) (le_of_lt hrlt)
      have hnm : n * (n + 1) ^ 2 ≤ (n + 1) ^ 3 := by
        calc n * (n + 1) ^ 2 ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ n)
          _ = (n + 1) ^ 3 := by ring
      have hrec := ih (r₀ + 1) v4 st1 (by omega) rfl
      cases hfi : findImpRFrom adj π u d (r₀ + 1) with
      | some r' =>
        rw [hfi] at hrec
        obtain ⟨v5, hr4⟩ := hrec
        exact ⟨v5, (hpre.trans hr4).mono (by nlinarith)⟩
      | none =>
        rw [hfi] at hrec
        obtain ⟨v5, hr4⟩ := hrec
        exact ⟨v5, (hpre.trans hr4).mono (by nlinarith)⟩

private lemma reaches_p3LoopU {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Perm (Fin n))
    (d u₀ : ℕ) (vr : Reg) (st : K → List Γ')
    (hud : u₀ + d = n)
    (hst : st = (fun j => match j with
      | .kN => unary n
      | .kAdj => encAdj adj
      | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
      | .kU => unary u₀
      | _ => [])) :
    match findImpUFrom adj π d u₀ with
    | some (u, r) =>
      ∃ vr', Reaches ⟨some .p3LoopU, vr, st⟩
        ⟨some .p3Outer, vr', (fun j => match j with
          | .kN => unary n
          | .kAdj => encAdj adj
          | .kPerm => encPermList (List.ofFn fun i : Fin n => (movePerm π u r i).val)
          | _ => [])⟩
        (d * (40 * (n + 1) ^ 4 + 200 * (n + 1) ^ 2 + 120) + (25 * (n + 1) ^ 2 + 60))
    | none =>
      ∃ vr', Reaches ⟨some .p3LoopU, vr, st⟩
        ⟨some .p4Next, vr', (fun j => match j with
          | .kN => unary n
          | .kAdj => encAdj adj
          | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
          | _ => [])⟩
        (d * (40 * (n + 1) ^ 4 + 200 * (n + 1) ^ 2 + 120) + (5 * n + 10)) := by
  induction d generalizing u₀ vr st with
  | zero =>
    have hun : u₀ = n := by omega
    subst u₀
    simp only [findImpUFrom]
    have hstep0 : TM2.step fastProg ⟨some .p3LoopU, vr, st⟩ =
        some ⟨some (.cmpU1 .kU .kN .p3CmpU), vr, st⟩ := rfl
    obtain ⟨v1, _, hvc1, hr1⟩ := reaches_cmpU (by decide : K.kU ≠ K.kN)
      (by decide : K.kU ≠ K.kT1) (by decide : K.kN ≠ K.kT1) .p3CmpU vr st n n
      (by rw [hst]) (by rw [hst]) (by rw [hst])
    have hcmp_eq : (v1.cmp == .eq) = true := by rw [hvc1]; simp
    have hstep1 : TM2.step fastProg ⟨some (.ret .p3CmpU), v1, st⟩ =
        some ⟨some (.clear .kU .p3DoneAll), v1, st⟩ := by
      simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_eq]
    obtain ⟨v2, _, hr2⟩ := reaches_clear .kU .p3DoneAll v1 st
    let st1 := Function.update st .kU []
    have hstep2 : TM2.step fastProg ⟨some (.ret .p3DoneAll), v2, st1⟩ =
        some ⟨some .p4Next, v2, st1⟩ := rfl
    have hst1_eq : st1 = (fun j => match j with
      | .kN => unary n
      | .kAdj => encAdj adj
      | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
      | _ => []) := by
      funext j; cases j <;> simp [st1, hst]
    refine ⟨v2, ?_⟩
    have htot := (((Reaches.step hstep0).trans hr1).trans (Reaches.step hstep1)).trans
      (hr2.trans (Reaches.step hstep2))
    rw [hst1_eq] at htot
    have hlenU : (st .kU).length = n := by rw [hst]; exact unary_length n
    rw [hlenU] at htot
    exact htot.mono (by omega)
  | succ d ih =>
    have hult : u₀ < n := by omega
    let u : Fin n := ⟨u₀, hult⟩
    have hstep0 : TM2.step fastProg ⟨some .p3LoopU, vr, st⟩ =
        some ⟨some (.cmpU1 .kU .kN .p3CmpU), vr, st⟩ := rfl
    obtain ⟨v1, _, hvc1, hr1⟩ := reaches_cmpU (by decide : K.kU ≠ K.kN)
      (by decide : K.kU ≠ K.kT1) (by decide : K.kN ≠ K.kT1) .p3CmpU vr st u₀ n
      (by rw [hst]) (by rw [hst]) (by rw [hst])
    have hcmp_ne : (v1.cmp == .eq) = false := by
      rw [hvc1]; have : compare u₀ n = .lt := by simp [compare, compareOfLessAndEq, hult]
      rw [this]; rfl
    have hstep1 : TM2.step fastProg ⟨some (.ret .p3CmpU), v1, st⟩ =
        some ⟨some (.getPermIdx .kU .kP .p3GotP), v1, st⟩ := by
      simp [TM2.step, fastProg, retStmt, TM2.stepAux, hcmp_ne]
    let Lπ := List.ofFn fun i : Fin n => (π i).val
    have hLu : u₀ < Lπ.length := by simp [Lπ, hult]
    obtain ⟨v2, _, hr2⟩ := reaches_getPerm (idx := .kU) (dst := .kP)
      (by decide) (by decide) (by decide) .p3GotP v1 st Lπ u₀ hLu
      (by rw [hst]) (by rw [hst]) (by rw [hst]) (by rw [hst]) (by rw [hst])
    have hLget : Lπ[u₀] = (π u).val := by simp [Lπ, u]
    rw [hLget] at hr2
    let st1 := Function.update st .kP (unary (π u).val)
    have hstep2 : TM2.step fastProg ⟨some (.ret .p3GotP), v2, st1⟩ =
        some ⟨some .p3LoopR, v2, st1⟩ := rfl
    have hst1_eq : st1 = (fun j => match j with
      | .kN => unary n
      | .kAdj => encAdj adj
      | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
      | .kU => unary u.val
      | .kR => unary 0
      | .kP => unary (π u).val
      | _ => []) := by
      funext j; cases j <;> simp [st1, hst, unary]; rfl
    have hpre := (((Reaches.step hstep0).trans hr1).trans (Reaches.step hstep1)).trans
      (hr2.trans (Reaches.step hstep2))
    have hmin : min u₀ n ≤ n := min_le_right _ _
    have hLlen : (encPermList Lπ).length ≤ n * (n + 1) := by
      have h1 := encPermList_length_le (B := n) (L := Lπ) (fun y hy => by
        rw [List.mem_ofFn] at hy; rcases hy with ⟨i, rfl⟩; exact le_of_lt (π i).isLt)
      simpa [Lπ] using h1
    have hrecR := reaches_p3LoopR adj π u n 0 v2 st1 (by omega) hst1_eq
    have hnm3 : n * (n + 1) ^ 3 ≤ (n + 1) ^ 4 := by
      calc n * (n + 1) ^ 3 ≤ (n + 1) * (n + 1) ^ 3 := Nat.mul_le_mul_right _ (Nat.le_succ n)
        _ = (n + 1) ^ 4 := by ring
    have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    simp only [findImpUFrom, hult, ↓reduceDIte]
    cases hfr : findImpRFrom adj π u n 0 with
    | some r =>
      rw [hfr] at hrecR
      obtain ⟨v3, hr3⟩ := hrecR
      exact ⟨v3, (hpre.trans hr3).mono (by nlinarith)⟩
    | none =>
      rw [hfr] at hrecR
      obtain ⟨v3, hr3⟩ := hrecR
      let st2 : K → List Γ' := fun j => match j with
        | .kN => unary n
        | .kAdj => encAdj adj
        | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
        | .kU => unary (u₀ + 1)
        | _ => []
      have hrecU := ih (u₀ + 1) v3 st2 (by omega) rfl
      cases hfu : findImpUFrom adj π d (u₀ + 1) with
      | some p =>
        rw [hfu] at hrecU
        obtain ⟨v4, hr4⟩ := hrecU
        exact ⟨v4, ((hpre.trans hr3).trans hr4).mono (by nlinarith)⟩
      | none =>
        rw [hfu] at hrecU
        obtain ⟨v4, hr4⟩ := hrecU
        exact ⟨v4, ((hpre.trans hr3).trans hr4).mono (by nlinarith)⟩

private lemma reaches_phase3 {n : ℕ} (adj : Fin n → Fin n → Bool) (fuel : ℕ)
    (π : Perm (Fin n)) (hfuel : cost adj π ≤ fuel) (v0 : Reg) (s0 : K → List Γ')
    (hs0 : s0 = fun k => match k with
      | .kN => unary n
      | .kAdj => encAdj adj
      | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
      | _ => []) :
    let sLoc : K → List Γ' := fun k => match k with
      | .kN => unary n
      | .kAdj => encAdj adj
      | .kPerm => encPermList (List.ofFn fun i : Fin n => (localOptAux adj fuel π i).val)
      | _ => []
    ∃ v', Reaches ⟨some .p3Outer, v0, s0⟩ ⟨some .p4Next, v', sLoc⟩
      ((fuel + 1) * (400 * (n + 1) ^ 5 + 200)) := by
  intro sLoc
  have hnm4 : n * (n + 1) ^ 4 ≤ (n + 1) ^ 5 := by
    calc n * (n + 1) ^ 4 ≤ (n + 1) * (n + 1) ^ 4 := Nat.mul_le_mul_right _ (Nat.le_succ n)
      _ = (n + 1) ^ 5 := by ring
  have hnm2 : n * (n + 1) ^ 2 ≤ (n + 1) ^ 5 := by
    calc n * (n + 1) ^ 2 ≤ n * (n + 1) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
      _ ≤ (n + 1) ^ 5 := hnm4
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hp1 : n ≤ (n + 1) ^ 5 := le_trans (Nat.le_succ n)
    (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (by decide : 1 ≤ 5))
  induction fuel generalizing π v0 s0 with
  | zero =>
    have hnone : findImprovingMove adj π = none := by
      have := localOptAux_find_none adj 0 π hfuel
      simpa [localOptAux] using this
    have hstep0 : TM2.step fastProg ⟨some .p3Outer, v0, s0⟩ =
        some ⟨some .p3LoopU, v0, s0⟩ := rfl
    have hU := reaches_p3LoopU adj π n 0 v0 s0 (by omega) (by funext j; cases j <;> simp [hs0, unary])
    rw [findImpUFrom_eq_findImprovingMove, hnone] at hU
    obtain ⟨v1, hr1⟩ := hU
    refine ⟨v1, ?_⟩
    exact ((Reaches.step hstep0).trans hr1).mono (by nlinarith)
  | succ fuel ih =>
    have hstep0 : TM2.step fastProg ⟨some .p3Outer, v0, s0⟩ =
        some ⟨some .p3LoopU, v0, s0⟩ := rfl
    have hU := reaches_p3LoopU adj π n 0 v0 s0 (by omega) (by funext j; cases j <;> simp [hs0, unary])
    rw [findImpUFrom_eq_findImprovingMove] at hU
    cases hf : findImprovingMove adj π with
    | none =>
      rw [hf] at hU
      obtain ⟨v1, hr1⟩ := hU
      have hloc : localOptAux adj (fuel + 1) π = π := by simp [localOptAux, hf]
      have hsLoc_eq : sLoc = (fun j => match j with
        | .kN => unary n
        | .kAdj => encAdj adj
        | .kPerm => encPermList (List.ofFn fun i : Fin n => (π i).val)
        | _ => []) := by
        funext j; cases j <;> simp [sLoc, hloc]
      rw [← hsLoc_eq] at hr1
      exact ⟨v1, ((Reaches.step hstep0).trans hr1).mono (by nlinarith)⟩
    | some p =>
      rw [hf] at hU
      obtain ⟨v1, hr1⟩ := hU
      have hlt : cost adj (movePerm π p.1 p.2) < cost adj π :=
        (cost_movePerm_lt_iff adj π p.1 p.2).mpr (findImprovingAux_some adj π hf)
      obtain ⟨v2, hr2⟩ := ih (movePerm π p.1 p.2) (by omega) v1 _ rfl
      have hloc : localOptAux adj (fuel + 1) π = localOptAux adj fuel (movePerm π p.1 p.2) := by
        simp [localOptAux, hf]
      have hsLoc_eq : (fun j => match j with
        | .kN => unary n
        | .kAdj => encAdj adj
        | .kPerm => encPermList (List.ofFn fun i : Fin n => (localOptAux adj fuel (movePerm π p.1 p.2) i).val)
        | _ => []) = sLoc := by
        funext j; cases j <;> simp [sLoc, hloc]
      rw [hsLoc_eq] at hr2
      exact ⟨v2, (((Reaches.step hstep0).trans hr1).trans hr2).mono (by nlinarith)⟩

/-! ### Section 7: Final Polynomial Time Bound and `OMA.solution` -/

private lemma pow7_le_sq_add_three_pow4 (n : ℕ) : (n + 1) ^ 7 ≤ (n ^ 2 + 3) ^ 4 := by
  have h1 : (n + 1) ^ 7 = n ^ 7 + 7 * n ^ 6 + 21 * n ^ 5 + 35 * n ^ 4 +
      35 * n ^ 3 + 21 * n ^ 2 + 7 * n + 1 := by ring
  have h2 : (n ^ 2 + 3) ^ 4 = n ^ 8 + 12 * n ^ 6 + 54 * n ^ 4 + 108 * n ^ 2 + 81 := by ring
  rw [h1, h2]
  by_cases hn : n ≤ 6
  · interval_cases n <;> omega
  · have h7 : 7 ≤ n := by omega
    have h6 : n ^ 6 ≤ n ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
    have h5 : n ^ 5 ≤ n ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have h3 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have h8 : 7 * n ^ 7 ≤ n ^ 8 := by
      calc 7 * n ^ 7 ≤ n * n ^ 7 := Nat.mul_le_mul_right _ h7
        _ = n ^ 8 := by ring
    have h7' : 7 * n ^ 6 ≤ n ^ 7 := by
      calc 7 * n ^ 6 ≤ n * n ^ 6 := Nat.mul_le_mul_right _ h7
        _ = n ^ 7 := by ring
    have h5' : 7 * n ^ 5 ≤ n ^ 6 := by
      calc 7 * n ^ 5 ≤ n * n ^ 5 := Nat.mul_le_mul_right _ h7
        _ = n ^ 6 := by ring
    have h3' : 7 * n ^ 3 ≤ n ^ 4 := by
      calc 7 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ h7
        _ = n ^ 4 := by ring
    have h1' : 7 * n ≤ n ^ 2 := by
      calc 7 * n ≤ n * n := Nat.mul_le_mul_right _ h7
        _ = n ^ 2 := by ring
    nlinarith

lemma fastTM_outputs_in_time (ε : Tolerance) (input : Input) :
    let w := encodeInput ε input
    let r := (locRank input).flatMap encodeNatural
    Nonempty (TM2OutputsInTime fastAux.tm
      (w.map fastAux.inputAlphabet.symm) (some (r.map fastAux.outputAlphabet.symm))
      ((Polynomial.C 900 * (Polynomial.X + 1) ^ 4).eval w.length)) := by
  intro w r
  have hmap_w : w.map fastAux.inputAlphabet.symm = w := List.map_id w
  have hmap_r : r.map fastAux.outputAlphabet.symm = r := List.map_id r
  rw [hmap_w, hmap_r]
  obtain ⟨v1, hr1⟩ := reaches_phase1 ε input
  obtain ⟨v2, hr2⟩ := reaches_phase2 input.2 v1 _ rfl
  obtain ⟨v3, hr3⟩ := reaches_phase3 input.2 (input.1 * input.1) (bordaPerm input.2)
    (cost_le_sq input.2 (bordaPerm input.2)) v2 _ rfl
  have hr4 := reaches_phase4 input.1 input.2 (locRank input) v3 _ rfl
    (fun x hx => by
      simp only [locRank, List.mem_ofFn] at hx
      rcases hx with ⟨i, rfl⟩
      exact le_of_lt (localOpt input.2 i).isLt)
  have htot : Reaches (initList fastTM w) (haltList fastTM r)
      ((4 * w.length + 10 * (input.1 + 1) ^ 2 + 20) +
       (80 * (input.1 + 1) ^ 5 + 30) +
       ((input.1 * input.1 + 1) * (400 * (input.1 + 1) ^ 5 + 200)) +
       (12 * ((locRank input).length + 1) * (input.1 + 1) + 4 * input.1 * input.1 + 20)) :=
    ((hr1.trans hr2).trans hr3).trans hr4
  have hw_ge : input.1 ^ 2 + 3 ≤ w.length := encodeInput_length_ge ε input
  have hpow7 : (input.1 + 1) ^ 7 ≤ (w.length + 1) ^ 4 :=
    le_trans (pow7_le_sq_add_three_pow4 input.1)
      (Nat.pow_le_pow_left (by omega) 4)
  have hLlen : (locRank input).length = input.1 := by simp [locRank]
  have h1 : (input.1 + 1) ^ 2 ≤ (input.1 + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : (input.1 + 1) ^ 5 ≤ (input.1 + 1) ^ 7 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 : (input.1 * input.1 + 1) * (input.1 + 1) ^ 5 ≤ (input.1 + 1) ^ 7 := by
    have : input.1 * input.1 + 1 ≤ (input.1 + 1) ^ 2 := by nlinarith
    calc (input.1 * input.1 + 1) * (input.1 + 1) ^ 5
        ≤ (input.1 + 1) ^ 2 * (input.1 + 1) ^ 5 := Nat.mul_le_mul_right _ this
      _ = (input.1 + 1) ^ 7 := by ring
  have h4 : w.length ≤ (w.length + 1) ^ 4 := by
    calc w.length ≤ w.length + 1 := Nat.le_succ _
      _ = (w.length + 1) ^ 1 := (pow_one _).symm
      _ ≤ (w.length + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h5 : 1 ≤ (w.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have hpoly : (Polynomial.C 900 * (Polynomial.X + 1) ^ 4).eval w.length =
      900 * (w.length + 1) ^ 4 := by
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add]
  rw [hpoly]
  rw [hLlen] at htot
  exact htot.mono (by nlinarith)

end OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H1

theorem OMA.solution : OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1.H1 := by
  refine ⟨OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H1.fastAux,
    OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H1.locRank,
    Polynomial.C 900 * (Polynomial.X + 1) ^ 4, fun ε input => ?_⟩
  exact ⟨OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H1.fastTM_outputs_in_time ε input,
    fun _ => OMA.P_opg_ptas_for_feedback_arc_set_in_tournaments_R1_H1.localOpt_spec input⟩
