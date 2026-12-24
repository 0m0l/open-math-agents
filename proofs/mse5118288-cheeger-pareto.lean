import OMAStatements.S_mse5118288_cheeger_pareto
import Mathlib

/-!
# Disproof of the Cheeger lower bound on Pareto-efficient graph weights

Counterexample on `V = Fin 10` (21 edges):
- A universal apex vertex `0` adjacent to all nine vertices `1, ..., 9`;
- Three vertex-disjoint triangles `T₀ = {1, 2, 3}`, `T₁ = {4, 5, 6}`, `T₂ = {7, 8, 9}`;
- A fourth triangle `H = {1, 4, 7}` joining one hub vertex from each `Tᵢ`.

With `x = (8, 0, ..., 0)` (total mass `∑ v, x v = 8`):
- For every `S ⊆ V` with `|S| ≤ ⌊10/2⌋ = 5`, if `0 ∈ S` then `|∂S| ≥ 8`, so `x ∈ P_G`.
- The three sets `{0} ∪ Tᵢ` each have size `4 ≤ 5`, boundary `|∂({0} ∪ Tᵢ)| = 8 = x({0} ∪ Tᵢ)`,
  and cover `V`, so `x` is Pareto-efficient.
- For every nonempty `S ⊆ V` with `|S| ≤ 5`, `5 |S| ≤ 3 |∂S|`, so `h(G) ≥ 5/3`
  (attained at `S = T₀`, where `|∂T₀| = 5`, `|T₀| = 3`).
- Thus `⌊10/2⌋ · h(G) ≥ 5 · (5/3) = 25/3 > 8 = ∑ v, x v`.
-/

namespace OMA.S_mse5118288_cheeger_pareto

private def T0 : Finset (Fin 10) := {1, 2, 3}
private def T1 : Finset (Fin 10) := {4, 5, 6}
private def T2 : Finset (Fin 10) := {7, 8, 9}
private def H0 : Finset (Fin 10) := {1, 4, 7}

private def ceAdj (u v : Fin 10) : Prop :=
  u ≠ v ∧ (
    u = 0 ∨ v = 0 ∨
    (u ∈ T0 ∧ v ∈ T0) ∨
    (u ∈ T1 ∧ v ∈ T1) ∨
    (u ∈ T2 ∧ v ∈ T2) ∨
    (u ∈ H0 ∧ v ∈ H0)
  )

private instance : DecidableRel ceAdj := fun u v => by
  unfold ceAdj
  infer_instance

private def ceG : SimpleGraph (Fin 10) where
  Adj := ceAdj
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))⟩
  loopless := ⟨fun v h => h.1 rfl⟩

private def ceX : Fin 10 → ℝ := fun v => if v = 0 then 8 else 0

private def cross (S : Finset (Fin 10)) : Finset (Fin 10 × Fin 10) :=
  (S ×ˢ Sᶜ).filter (fun p => ceAdj p.1 p.2)

private lemma edgeBoundary_ncard_eq_cross_card (S : Finset (Fin 10)) :
    (edgeBoundary ceG S).ncard = (cross S).card := by
  have himg : (fun p : Fin 10 × Fin 10 => s(p.1, p.2)) '' (cross S : Set (Fin 10 × Fin 10)) =
      edgeBoundary ceG S := by
    ext e
    constructor
    · rintro ⟨⟨u, v⟩, hp, rfl⟩
      simp only [Finset.mem_coe, cross, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp
      rcases hp with ⟨⟨hu, hv⟩, hadj⟩
      refine ⟨by simpa [SimpleGraph.mem_edgeSet, ceG] using hadj, u, ⟨by simp, hu⟩, ?_⟩
      intro w ⟨hw, hwS⟩
      simp only [Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact (hv hwS).elim
    · rintro ⟨he, w, ⟨hw_mem, hwS⟩, hw_uniq⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [SimpleGraph.mem_edgeSet, ceG] at he
        simp only [Sym2.mem_iff] at hw_mem
        rcases hw_mem with hw | hw
        · rw [hw] at hwS hw_uniq
          have hb : b ∉ S := fun hbS => he.1 (hw_uniq b ⟨by simp, hbS⟩).symm
          exact ⟨(a, b), by simp [cross, hb, hwS]; exact he, rfl⟩
        · rw [hw] at hwS hw_uniq
          have ha : a ∉ S := fun haS => he.1 (hw_uniq a ⟨by simp, haS⟩)
          have hba : ceAdj b a := ceG.symm.symm _ _ he
          exact ⟨(b, a), by simp [cross, ha, hwS]; exact hba, Sym2.eq_swap⟩
  have hinj : Set.InjOn (fun p : Fin 10 × Fin 10 => s(p.1, p.2)) (cross S : Set (Fin 10 × Fin 10)) := by
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc heq
    simp only [Finset.mem_coe, cross, Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at ha hc
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (ha.1.2 hc.1.1).elim
  rw [← himg, hinj.ncard_image, Set.ncard_coe_finset]

private lemma clique_cross_card (S K : Finset (Fin 10)) :
    ((S ×ˢ Sᶜ).filter (fun p => p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2)).card =
      (S ∩ K).card * (K.card - (S ∩ K).card) := by
  have heq : (S ×ˢ Sᶜ).filter (fun p => p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2) =
      (S ∩ K) ×ˢ (K \ (S ∩ K)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hu, hv⟩, huK, hvK, _⟩
      exact ⟨⟨hu, huK⟩, ⟨hvK, fun h => hv h.1⟩⟩
    · rintro ⟨⟨hu, huK⟩, ⟨hvK, hvnot⟩⟩
      have hv : v ∉ S := fun hvS => hvnot ⟨hvS, hvK⟩
      exact ⟨⟨hu, hv⟩, huK, hvK, fun h => hv (h ▸ hu)⟩
  rw [heq, Finset.card_product, Finset.card_sdiff_of_subset Finset.inter_subset_right]

private lemma mem_T_partition (v : Fin 10) :
    v = 0 ∨ v ∈ T0 ∨ v ∈ T1 ∨ v ∈ T2 := by
  decide +revert

private lemma T_disj_01 (v : Fin 10) : ¬ (v ∈ T0 ∧ v ∈ T1) := by
  decide +revert

private lemma T_disj_02 (v : Fin 10) : ¬ (v ∈ T0 ∧ v ∈ T2) := by
  decide +revert

private lemma T_disj_12 (v : Fin 10) : ¬ (v ∈ T1 ∧ v ∈ T2) := by
  decide +revert

private lemma zero_not_mem_T (v : Fin 10) (hv : v = 0) : v ∉ T0 ∧ v ∉ T1 ∧ v ∉ T2 ∧ v ∉ H0 := by
  subst hv; decide

private lemma H0_inter_T_eq (u v : Fin 10) (hu : u ∈ H0) (hv : v ∈ H0) :
    (u ∈ T0 ∧ v ∈ T0) ∨ (u ∈ T1 ∧ v ∈ T1) ∨ (u ∈ T2 ∧ v ∈ T2) → u = v := by
  decide +revert

private lemma S_card_formula (S : Finset (Fin 10)) :
    S.card = (if (0 : Fin 10) ∈ S then 1 else 0) +
      ((S ∩ T0).card + (S ∩ T1).card + (S ∩ T2).card) := by
  have huniv : S = (S ∩ {0}) ∪ (S ∩ T0) ∪ (S ∩ T1) ∪ (S ∩ T2) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton]
    rcases mem_T_partition v with hv | hv | hv | hv <;> tauto
  have hd01 : Disjoint (S ∩ {0}) (S ∩ T0) := by
    rw [Finset.disjoint_left]; intro v h0 h1
    simp only [Finset.mem_inter, Finset.mem_singleton] at h0 h1
    exact (zero_not_mem_T v h0.2).1 h1.2
  have hd02 : Disjoint (S ∩ {0}) (S ∩ T1) := by
    rw [Finset.disjoint_left]; intro v h0 h1
    simp only [Finset.mem_inter, Finset.mem_singleton] at h0 h1
    exact (zero_not_mem_T v h0.2).2.1 h1.2
  have hd03 : Disjoint (S ∩ {0}) (S ∩ T2) := by
    rw [Finset.disjoint_left]; intro v h0 h1
    simp only [Finset.mem_inter, Finset.mem_singleton] at h0 h1
    exact (zero_not_mem_T v h0.2).2.2.1 h1.2
  have hd12 : Disjoint (S ∩ T0) (S ∩ T1) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_inter] at h1 h2
    exact T_disj_01 v ⟨h1.2, h2.2⟩
  have hd13 : Disjoint (S ∩ T0) (S ∩ T2) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_inter] at h1 h2
    exact T_disj_02 v ⟨h1.2, h2.2⟩
  have hd23 : Disjoint (S ∩ T1) (S ∩ T2) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_inter] at h1 h2
    exact T_disj_12 v ⟨h1.2, h2.2⟩
  conv_lhs => rw [huniv]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩)]
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)]
  rw [Finset.card_union_of_disjoint hd01]
  have h0c : (S ∩ {0}).card = if (0 : Fin 10) ∈ S then 1 else 0 := by
    by_cases h0 : (0 : Fin 10) ∈ S <;> simp [h0]
  omega

private lemma cross_card_formula (S : Finset (Fin 10)) :
    let t0 := (S ∩ T0).card
    let t1 := (S ∩ T1).card
    let t2 := (S ∩ T2).card
    let a  := (S ∩ H0).card
    (edgeBoundary ceG S).ncard =
      (if (0 : Fin 10) ∈ S then 9 - (t0 + t1 + t2) else t0 + t1 + t2) +
      t0 * (3 - t0) + t1 * (3 - t1) + t2 * (3 - t2) + a * (3 - a) := by
  intro t0 t1 t2 a
  rw [edgeBoundary_ncard_eq_cross_card]
  let E0 := (S ×ˢ Sᶜ).filter (fun p => p.1 ≠ p.2 ∧ (p.1 = 0 ∨ p.2 = 0))
  let E1 := (S ×ˢ Sᶜ).filter (fun p => p.1 ∈ T0 ∧ p.2 ∈ T0 ∧ p.1 ≠ p.2)
  let E2 := (S ×ˢ Sᶜ).filter (fun p => p.1 ∈ T1 ∧ p.2 ∈ T1 ∧ p.1 ≠ p.2)
  let E3 := (S ×ˢ Sᶜ).filter (fun p => p.1 ∈ T2 ∧ p.2 ∈ T2 ∧ p.1 ≠ p.2)
  let E4 := (S ×ˢ Sᶜ).filter (fun p => p.1 ∈ H0 ∧ p.2 ∈ H0 ∧ p.1 ≠ p.2)
  have hcov : cross S = E0 ∪ E1 ∪ E2 ∪ E3 ∪ E4 := by
    ext ⟨u, v⟩
    simp only [cross, E0, E1, E2, E3, E4, Finset.mem_union, Finset.mem_filter]
    simp only [ceAdj]
    constructor
    · intro h
      have hmem := h.1
      rcases h.2 with ⟨hne, h' | h' | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hmem, hne, Or.inl h'⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hmem, hne, Or.inr h'⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hmem, h1, h2, hne⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hmem, h1, h2, hne⟩))
      · exact Or.inl (Or.inr ⟨hmem, h1, h2, hne⟩)
      · exact Or.inr ⟨hmem, h1, h2, hne⟩
    · intro h
      rcases h with (((h | h) | h) | h) | h
      · exact ⟨h.1, h.2.1, h.2.2.elim Or.inl (Or.inr ∘ Or.inl)⟩
      · exact ⟨h.1, h.2.2.2, Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2.1⟩))⟩
      · exact ⟨h.1, h.2.2.2, Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2.1⟩)))⟩
      · exact ⟨h.1, h.2.2.2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2.1, h.2.2.1⟩))))⟩
      · exact ⟨h.1, h.2.2.2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2.1, h.2.2.1⟩))))⟩
  have hdisj01 : Disjoint E0 E1 := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h0 h1
    simp only [E0, E1, Finset.mem_filter] at h0 h1
    rcases h0.2.2 with rfl | rfl
    · exact (zero_not_mem_T 0 rfl).1 h1.2.1
    · exact (zero_not_mem_T 0 rfl).1 h1.2.2.1
  have hdisj02 : Disjoint E0 E2 := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h0 h2
    simp only [E0, E2, Finset.mem_filter] at h0 h2
    rcases h0.2.2 with rfl | rfl
    · exact (zero_not_mem_T 0 rfl).2.1 h2.2.1
    · exact (zero_not_mem_T 0 rfl).2.1 h2.2.2.1
  have hdisj03 : Disjoint E0 E3 := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h0 h3
    simp only [E0, E3, Finset.mem_filter] at h0 h3
    rcases h0.2.2 with rfl | rfl
    · exact (zero_not_mem_T 0 rfl).2.2.1 h3.2.1
    · exact (zero_not_mem_T 0 rfl).2.2.1 h3.2.2.1
  have hdisj04 : Disjoint E0 E4 := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h0 h4
    simp only [E0, E4, Finset.mem_filter] at h0 h4
    rcases h0.2.2 with rfl | rfl
    · exact (zero_not_mem_T 0 rfl).2.2.2 h4.2.1
    · exact (zero_not_mem_T 0 rfl).2.2.2 h4.2.2.1
  have hdisj12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1 h2
    simp only [E1, E2, Finset.mem_filter] at h1 h2
    exact T_disj_01 u ⟨h1.2.1, h2.2.1⟩
  have hdisj13 : Disjoint E1 E3 := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1 h3
    simp only [E1, E3, Finset.mem_filter] at h1 h3
    exact T_disj_02 u ⟨h1.2.1, h3.2.1⟩
  have hdisj23 : Disjoint E2 E3 := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h2 h3
    simp only [E2, E3, Finset.mem_filter] at h2 h3
    exact T_disj_12 u ⟨h2.2.1, h3.2.1⟩
  have hdisj14 : Disjoint E1 E4 := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1 h4
    simp only [E1, E4, Finset.mem_filter] at h1 h4
    exact h4.2.2.2 (H0_inter_T_eq u v h4.2.1 h4.2.2.1 (Or.inl ⟨h1.2.1, h1.2.2.1⟩))
  have hdisj24 : Disjoint E2 E4 := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h2 h4
    simp only [E2, E4, Finset.mem_filter] at h2 h4
    exact h4.2.2.2 (H0_inter_T_eq u v h4.2.1 h4.2.2.1 (Or.inr (Or.inl ⟨h2.2.1, h2.2.2.1⟩)))
  have hdisj34 : Disjoint E3 E4 := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h3 h4
    simp only [E3, E4, Finset.mem_filter] at h3 h4
    exact h4.2.2.2 (H0_inter_T_eq u v h4.2.1 h4.2.2.1 (Or.inr (Or.inr ⟨h3.2.1, h3.2.2.1⟩)))
  have hcard_union : (cross S).card = E0.card + E1.card + E2.card + E3.card + E4.card := by
    rw [hcov]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj04, hdisj14⟩, hdisj24⟩, hdisj34⟩)]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdisj03, hdisj13⟩, hdisj23⟩)]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩)]
    rw [Finset.card_union_of_disjoint hdisj01]
  have hS_card := S_card_formula S
  have hE0 : E0.card = if (0 : Fin 10) ∈ S then 9 - (t0 + t1 + t2) else t0 + t1 + t2 := by
    by_cases h0 : (0 : Fin 10) ∈ S
    · simp only [h0, ↓reduceIte]
      have heq : E0 = ({0} : Finset (Fin 10)) ×ˢ Sᶜ := by
        ext ⟨u, v⟩
        simp only [E0, Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hu, hv⟩, _, rfl | rfl⟩
          · exact ⟨rfl, hv⟩
          · exact (hv h0).elim
        · rintro ⟨rfl, hv⟩
          exact ⟨⟨h0, hv⟩, fun h => hv (h ▸ h0), Or.inl rfl⟩
      rw [heq, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_compl, Fintype.card_fin]
      simp only [h0, ↓reduceIte] at hS_card
      omega
    · simp only [h0, ↓reduceIte]
      have heq : E0 = S ×ˢ ({0} : Finset (Fin 10)) := by
        ext ⟨u, v⟩
        simp only [E0, Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hu, hv⟩, _, rfl | rfl⟩
          · exact (h0 hu).elim
          · exact ⟨hu, rfl⟩
        · rintro ⟨hu, rfl⟩
          exact ⟨⟨hu, h0⟩, fun h => h0 (h ▸ hu), Or.inr rfl⟩
      rw [heq, Finset.card_product, Finset.card_singleton, mul_one]
      simp only [h0, ↓reduceIte] at hS_card
      omega
  have hE1 : E1.card = t0 * (3 - t0) := by
    have := clique_cross_card S T0
    have hT0 : T0.card = 3 := by decide
    simpa [E1, t0, hT0] using this
  have hE2 : E2.card = t1 * (3 - t1) := by
    have := clique_cross_card S T1
    have hT1 : T1.card = 3 := by decide
    simpa [E2, t1, hT1] using this
  have hE3 : E3.card = t2 * (3 - t2) := by
    have := clique_cross_card S T2
    have hT2 : T2.card = 3 := by decide
    simpa [E3, t2, hT2] using this
  have hE4 : E4.card = a * (3 - a) := by
    have := clique_cross_card S H0
    have hH0 : H0.card = 3 := by decide
    simpa [E4, a, hH0] using this
  rw [hcard_union, hE0, hE1, hE2, hE3, hE4]

private lemma tri_cut (t : ℕ) (ht : t ≤ 3) :
    t * (3 - t) = if t = 0 ∨ t = 3 then 0 else 2 := by
  interval_cases t <;> rfl

private lemma full_T_implies_hub (S : Finset (Fin 10)) :
    ((S ∩ T0).card = 3 → 1 ≤ (S ∩ H0).card) ∧
    ((S ∩ T1).card = 3 → 1 ≤ (S ∩ H0).card) ∧
    ((S ∩ T2).card = 3 → 1 ≤ (S ∩ H0).card) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hsub : S ∩ T0 = T0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h]; decide)
    have h1 : (1 : Fin 10) ∈ S ∩ T0 := by rw [hsub]; decide
    exact Finset.card_pos.mpr ⟨1, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h1).1, by decide⟩⟩
  · intro h
    have hsub : S ∩ T1 = T1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h]; decide)
    have h4 : (4 : Fin 10) ∈ S ∩ T1 := by rw [hsub]; decide
    exact Finset.card_pos.mpr ⟨4, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h4).1, by decide⟩⟩
  · intro h
    have hsub : S ∩ T2 = T2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h]; decide)
    have h7 : (7 : Fin 10) ∈ S ∩ T2 := by rw [hsub]; decide
    exact Finset.card_pos.mpr ⟨7, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp h7).1, by decide⟩⟩

private lemma hub_full_implies_nonempty (S : Finset (Fin 10)) (ha : (S ∩ H0).card = 3) :
    1 ≤ (S ∩ T0).card ∧ 1 ≤ (S ∩ T1).card ∧ 1 ≤ (S ∩ T2).card := by
  have hsub : S ∩ H0 = H0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [ha]; decide)
  have h1 : (1 : Fin 10) ∈ S := (Finset.mem_inter.mp (by rw [hsub]; decide : (1 : Fin 10) ∈ S ∩ H0)).1
  have h4 : (4 : Fin 10) ∈ S := (Finset.mem_inter.mp (by rw [hsub]; decide : (4 : Fin 10) ∈ S ∩ H0)).1
  have h7 : (7 : Fin 10) ∈ S := (Finset.mem_inter.mp (by rw [hsub]; decide : (7 : Fin 10) ∈ S ∩ H0)).1
  exact ⟨Finset.card_pos.mpr ⟨1, Finset.mem_inter.mpr ⟨h1, by decide⟩⟩,
         Finset.card_pos.mpr ⟨4, Finset.mem_inter.mpr ⟨h4, by decide⟩⟩,
         Finset.card_pos.mpr ⟨7, Finset.mem_inter.mpr ⟨h7, by decide⟩⟩⟩

private lemma card_le_five_of_real {S : Finset (Fin 10)}
    (hS : (S.card : ℝ) ≤ (Fintype.card (Fin 10) : ℝ) / 2) : S.card ≤ 5 := by
  simp only [Fintype.card_fin] at hS
  have : (S.card : ℝ) ≤ (5 : ℝ) := by linarith
  exact_mod_cast this

private lemma cut_ge_eight_of_mem_zero (S : Finset (Fin 10)) (h0 : (0 : Fin 10) ∈ S)
    (hcard : S.card ≤ 5) : 8 ≤ (edgeBoundary ceG S).ncard := by
  have hform := cross_card_formula S
  simp only [h0, ↓reduceIte] at hform
  have hSc := S_card_formula S
  simp only [h0, ↓reduceIte] at hSc
  set t0 := (S ∩ T0).card
  set t1 := (S ∩ T1).card
  set t2 := (S ∩ T2).card
  set a := (S ∩ H0).card
  have ht0 : t0 ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have ht1 : t1 ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have ht2 : t2 ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have ha : a ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have ⟨hf0, hf1, hf2⟩ := full_T_implies_hub S
  have hha : a = 3 → 1 ≤ t0 ∧ 1 ≤ t1 ∧ 1 ≤ t2 := hub_full_implies_nonempty S
  rw [hform, tri_cut t0 ht0, tri_cut t1 ht1, tri_cut t2 ht2, tri_cut a ha]
  split_ifs <;> omega

private lemma five_card_le_three_cut (S : Finset (Fin 10)) (hpos : 1 ≤ S.card)
    (hcard : S.card ≤ 5) : 5 * S.card ≤ 3 * (edgeBoundary ceG S).ncard := by
  have hform := cross_card_formula S
  have hSc := S_card_formula S
  set t0 := (S ∩ T0).card
  set t1 := (S ∩ T1).card
  set t2 := (S ∩ T2).card
  set a := (S ∩ H0).card
  have ht0 : t0 ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have ht1 : t1 ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have ht2 : t2 ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have ha : a ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have ⟨hf0, hf1, hf2⟩ := full_T_implies_hub S
  have hha : a = 3 → 1 ≤ t0 ∧ 1 ≤ t1 ∧ 1 ≤ t2 := hub_full_implies_nonempty S
  rw [hform, tri_cut t0 ht0, tri_cut t1 ht1, tri_cut t2 ht2, tri_cut a ha]
  by_cases h0 : (0 : Fin 10) ∈ S
  · simp only [h0, ↓reduceIte] at hSc ⊢
    split_ifs <;> omega
  · simp only [h0, ↓reduceIte] at hSc ⊢
    split_ifs <;> omega

private lemma tight_sets_eval :
    let S0 : Finset (Fin 10) := {0, 1, 2, 3}
    let S1 : Finset (Fin 10) := {0, 4, 5, 6}
    let S2 : Finset (Fin 10) := {0, 7, 8, 9}
    (S0.card = 4 ∧ (edgeBoundary ceG S0).ncard = 8) ∧
    (S1.card = 4 ∧ (edgeBoundary ceG S1).ncard = 8) ∧
    (S2.card = 4 ∧ (edgeBoundary ceG S2).ncard = 8) := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · rw [cross_card_formula]; decide
  · rw [cross_card_formula]; decide
  · rw [cross_card_formula]; decide

private lemma ceX_mem_polytope : ceX ∈ polytope ceG := by
  refine ⟨fun v => by unfold ceX; split_ifs <;> norm_num, fun S hS => ?_⟩
  have hcard : S.card ≤ 5 := card_le_five_of_real hS
  by_cases h0 : (0 : Fin 10) ∈ S
  · have hsum : ∑ v ∈ S, ceX v = 8 := by
      unfold ceX
      simp [Finset.sum_ite_eq', h0]
    rw [hsum]
    exact_mod_cast cut_ge_eight_of_mem_zero S h0 hcard
  · have hsum : ∑ v ∈ S, ceX v = 0 := by
      unfold ceX
      simp [Finset.sum_ite_eq', h0]
    rw [hsum]
    positivity

private lemma ceX_pareto : IsParetoEfficient ceG ceX := by
  refine ⟨ceX_mem_polytope, ?_⟩
  rintro ⟨y, hyP, hge, hne⟩
  have htight := tight_sets_eval
  have heq_on : ∀ S : Finset (Fin 10), (0 : Fin 10) ∈ S → S.card = 4 →
      (edgeBoundary ceG S).ncard = 8 → ∀ v ∈ S, y v = ceX v := by
    intro S h0 hSc hcut
    have hSle : (S.card : ℝ) ≤ (Fintype.card (Fin 10) : ℝ) / 2 := by
      simp [hSc]; norm_num
    have hy_sum_le : ∑ v ∈ S, y v ≤ 8 := by
      have := hyP.2 S hSle
      rw [hcut] at this
      exact_mod_cast this
    have hx_sum : ∑ v ∈ S, ceX v = 8 := by
      unfold ceX
      simp [Finset.sum_ite_eq', h0]
    have hdiff_nonneg : ∀ v ∈ S, 0 ≤ y v - ceX v := fun v _ => by linarith [hge v]
    have hdiff_sum_le : ∑ v ∈ S, (y v - ceX v) ≤ 0 := by
      rw [Finset.sum_sub_distrib, hx_sum]
      linarith
    have hdiff_sum_zero : ∑ v ∈ S, (y v - ceX v) = 0 :=
      le_antisymm hdiff_sum_le (Finset.sum_nonneg hdiff_nonneg)
    intro v hv
    have := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hdiff_sum_zero v hv
    linarith
  apply hne
  funext v
  rcases mem_T_partition v with rfl | hv | hv | hv
  · exact heq_on {0, 1, 2, 3} (by decide) htight.1.1 htight.1.2 0 (by decide)
  · have hv' : v ∈ ({0, 1, 2, 3} : Finset (Fin 10)) := by
      simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      tauto
    exact heq_on {0, 1, 2, 3} (by decide) htight.1.1 htight.1.2 v hv'
  · have hv' : v ∈ ({0, 4, 5, 6} : Finset (Fin 10)) := by
      simp only [T1, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      tauto
    exact heq_on {0, 4, 5, 6} (by decide) htight.2.1.1 htight.2.1.2 v hv'
  · have hv' : v ∈ ({0, 7, 8, 9} : Finset (Fin 10)) := by
      simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      tauto
    exact heq_on {0, 7, 8, 9} (by decide) htight.2.2.1 htight.2.2.2 v hv'

private lemma cheeger_ge_five_thirds : (5 : ℝ) / 3 ≤ cheegerConstant ceG := by
  unfold cheegerConstant
  have : Nonempty {S : Finset (Fin 10) // S.Nonempty ∧ (S.card : ℝ) ≤ (Fintype.card (Fin 10) : ℝ) / 2} :=
    ⟨⟨{0}, Finset.singleton_nonempty 0, by simp; norm_num⟩⟩
  apply le_ciInf
  rintro ⟨S, hne, hSle⟩
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr hne
  have hcard : S.card ≤ 5 := card_le_five_of_real hSle
  have hnat := five_card_le_three_cut S hpos hcard
  have hpos_r : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
  rw [le_div_iff₀ hpos_r]
  have hreal : (5 : ℝ) * (S.card : ℝ) ≤ 3 * ((edgeBoundary ceG S).ncard : ℝ) := by
    exact_mod_cast hnat
  linarith

end OMA.S_mse5118288_cheeger_pareto

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse5118288_cheeger_pareto.main) := by
  intro h
  have hbound := h (Fin 10) OMA.S_mse5118288_cheeger_pareto.ceG
    OMA.S_mse5118288_cheeger_pareto.ceX OMA.S_mse5118288_cheeger_pareto.ceX_pareto
  have hsum : ∑ v : Fin 10, OMA.S_mse5118288_cheeger_pareto.ceX v = 8 := by
    unfold OMA.S_mse5118288_cheeger_pareto.ceX
    simp
  have hfloor : (⌊(Fintype.card (Fin 10) : ℝ) / 2⌋ : ℝ) = 5 := by
    simp [Fintype.card_fin]
    norm_num
  have hch := OMA.S_mse5118288_cheeger_pareto.cheeger_ge_five_thirds
  rw [hfloor, hsum] at hbound
  linarith
