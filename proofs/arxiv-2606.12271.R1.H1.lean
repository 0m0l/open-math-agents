import OMAReductions.R_arxiv_2606_12271_R1

-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

/-!
Proof of `OMA.R_arxiv_2606_12271_R1.H1` (Chen, Ma, Su, and Wang, arXiv:2606.12271,
Theorem 1.2 for `3 ≤ Δ ≤ 8`):
- Pillar I: Kempe `(α, β)`-chain switching, depth-1 multi-fans, 4-vertex Kierstead paths
  with `deg y < Δ` (Lemma 2.2(a)), and Corollary 2.4.
- Pillar II: Section 4 discharging for `Δ ∈ {3, 4, 5, 6, 8}` (uniform rule) and `Δ = 7`
  (two-step rule), proving `M'(x) ≥ (2Δ + 2) / 3` for every vertex `x`.
-/

namespace CriticalAvgDegLow

open OMA.S_arxiv_2606_12271
noncomputable section

/-! ### 1. Basic multigraph helpers -/

private def incEdges {n m : ℕ} (ends : Ends n m) (v : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun e => Incident ends e v

private def deg {n m : ℕ} (ends : Ends n m) (v : Fin n) : ℕ :=
  (incEdges ends v).card

private def edgesBetween {n m : ℕ} (ends : Ends n m) (u v : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun e =>
    ((ends e).1 = u ∧ (ends e).2 = v) ∨ ((ends e).1 = v ∧ (ends e).2 = u)

private def mult {n m : ℕ} (ends : Ends n m) (u v : Fin n) : ℕ :=
  (edgesBetween ends u v).card

private def nbrs {n m : ℕ} (ends : Ends n m) (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u => 0 < mult ends v u

private def otherEnd {n m : ℕ} (ends : Ends n m) (e : Fin m) (v : Fin n) : Fin n :=
  if (ends e).1 = v then (ends e).2 else (ends e).1

private def edgesTo {n m : ℕ} (ends : Ends n m) (v : Fin n) (Z : Finset (Fin n)) : Finset (Fin m) :=
  (incEdges ends v).filter fun e => otherEnd ends e v ∈ Z

private lemma mem_incEdges {n m : ℕ} {ends : Ends n m} {v : Fin n} {e : Fin m} :
    e ∈ incEdges ends v ↔ Incident ends e v := by
  classical
  simp [incEdges]

private lemma mem_edgesBetween {n m : ℕ} {ends : Ends n m} {u v : Fin n} {e : Fin m} :
    e ∈ edgesBetween ends u v ↔
      ((ends e).1 = u ∧ (ends e).2 = v) ∨ ((ends e).1 = v ∧ (ends e).2 = u) := by
  classical
  simp [edgesBetween]

private lemma mem_nbrs {n m : ℕ} {ends : Ends n m} {u v : Fin n} :
    u ∈ nbrs ends v ↔ 0 < mult ends v u := by
  classical
  simp [nbrs]

private lemma edgesBetween_comm {n m : ℕ} (ends : Ends n m) (u v : Fin n) :
    edgesBetween ends u v = edgesBetween ends v u := by
  ext e
  simp only [mem_edgesBetween]
  tauto

private lemma mult_comm {n m : ℕ} (ends : Ends n m) (u v : Fin n) :
    mult ends u v = mult ends v u := by
  simp [mult, edgesBetween_comm]

private lemma mult_self {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (v : Fin n) :
    mult ends v v = 0 := by
  unfold mult
  rw [Finset.card_eq_zero]
  ext e
  simp only [mem_edgesBetween, Finset.notMem_empty, iff_false]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact hloop e (h1.trans h2.symm)

private lemma otherEnd_ne {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {e : Fin m} {v : Fin n}
    (hv : Incident ends e v) : otherEnd ends e v ≠ v := by
  unfold otherEnd
  split_ifs with h
  · exact fun h2 => hloop e (h.trans h2.symm)
  · rcases hv with h1 | h2
    · exact absurd h1 h
    · exact fun h1 => hloop e (h1.trans h2.symm)

private lemma incident_otherEnd {n m : ℕ} {ends : Ends n m}
    {e : Fin m} {v : Fin n} (_hv : Incident ends e v) :
    Incident ends e (otherEnd ends e v) := by
  unfold otherEnd
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma mem_edgesBetween_iff_incident_otherEnd {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {u v : Fin n} {e : Fin m} :
    e ∈ edgesBetween ends u v ↔ Incident ends e u ∧ otherEnd ends e u = v := by
  rw [mem_edgesBetween]
  unfold Incident otherEnd
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inl h1, by simp [h1, h2]⟩
    · have hne : (ends e).1 ≠ u := fun h => hloop e (h.trans h2.symm)
      exact ⟨Or.inr h2, by rw [if_neg hne, h1]⟩
  · rintro ⟨h1 | h2, ho⟩
    · simp only [h1, ↓reduceIte] at ho
      exact Or.inl ⟨h1, ho⟩
    · have hne : (ends e).1 ≠ u := fun h => hloop e (h.trans h2.symm)
      simp only [hne, ↓reduceIte] at ho
      exact Or.inr ⟨ho, h2⟩

private lemma otherEnd_otherEnd {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {e : Fin m} {v : Fin n}
    (hv : Incident ends e v) : otherEnd ends e (otherEnd ends e v) = v := by
  have h1 := (mem_edgesBetween_iff_incident_otherEnd hloop).mpr ⟨hv, rfl⟩
  rw [edgesBetween_comm, mem_edgesBetween_iff_incident_otherEnd hloop] at h1
  exact h1.2

private lemma card_edgesTo_eq_sum_mult {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (v : Fin n) (Z : Finset (Fin n)) :
    (edgesTo ends v Z).card = ∑ u ∈ Z, mult ends v u := by
  have hbi : edgesTo ends v Z = Z.biUnion (fun u => edgesBetween ends v u) := by
    ext e
    simp only [edgesTo, Finset.mem_filter, mem_incEdges, Finset.mem_biUnion,
      mem_edgesBetween_iff_incident_otherEnd hloop]
    constructor
    · rintro ⟨hv, ho⟩; exact ⟨otherEnd ends e v, ho, hv, rfl⟩
    · rintro ⟨u, hu, hv, rfl⟩; exact ⟨hv, hu⟩
  rw [hbi, Finset.card_biUnion]
  · rfl
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [mem_edgesBetween_iff_incident_otherEnd hloop] at h1 h2
    exact hne (h1.2.symm.trans h2.2)

private lemma deg_eq_sum_mult_univ {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (v : Fin n) :
    deg ends v = ∑ u : Fin n, mult ends v u := by
  rw [← card_edgesTo_eq_sum_mult hloop v Finset.univ]
  unfold deg edgesTo
  congr 1
  ext e
  simp

private lemma deg_eq_sum_mult_nbrs {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (v : Fin n) :
    deg ends v = ∑ u ∈ nbrs ends v, mult ends v u := by
  rw [deg_eq_sum_mult_univ hloop v]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro u _ hu
  rw [mem_nbrs] at hu
  omega

private lemma deg_eq_ncard {n m : ℕ} (ends : Ends n m) (v : Fin n) :
    deg ends v = Set.ncard {f : Fin m | Incident ends f v} := by
  unfold deg
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  exact mem_incEdges

private lemma mult_eq_ncard {n m : ℕ} (ends : Ends n m) (u v : Fin n) :
    mult ends u v = Set.ncard {f : Fin m |
      ((ends f).1 = u ∧ (ends f).2 = v) ∨ ((ends f).1 = v ∧ (ends f).2 = u)} := by
  unfold mult
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  exact mem_edgesBetween

private lemma deg_le_maxDegree {n m : ℕ} (ends : Ends n m) (v : Fin n) :
    deg ends v ≤ maxDegree ends := by
  classical
  unfold deg incEdges maxDegree
  have h := Finset.le_sup (s := (Finset.univ : Finset (Fin n)))
    (f := fun w => (Finset.univ.filter fun e => Incident ends e w).card) (Finset.mem_univ v)
  convert h

private lemma deg_ge_two {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends) (v : Fin n) :
    2 ≤ deg ends v := by
  rw [deg_eq_ncard]
  exact CriticalMinDegree.vertex_min_degree hcrit
    (CriticalEdgeLocal.criticalEdge_degree hloop hcrit) v

private lemma sum_deg_eq_two_mul {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) :
    ∑ v : Fin n, deg ends v = 2 * m := by
  simp_rw [deg_eq_ncard]
  exact CriticalMinDegree.degree_sum hloop

private lemma crit_deg_sum {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    {u v : Fin n} (huv : 0 < mult ends u v) :
    maxDegree ends + mult ends u v + 1 ≤ deg ends u + deg ends v := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp huv
  have hloc := CriticalEdgeLocal.criticalEdge_degree hloop hcrit e
  rw [← deg_eq_ncard, ← deg_eq_ncard, ← mult_eq_ncard] at hloc
  rw [mem_edgesBetween] at he
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [h1, h2] at hloc
  · rw [h1, h2, mult_comm] at hloc
    omega

/-! ### 2. Partial Δ-edge-colorings and Kempe `(α, β)`-chain switching -/

private def ValidCol {n m : ℕ} (ends : Ends n m) (Δ : ℕ) (e₀ : Fin m)
    (φ : Fin m → Option (Fin Δ)) : Prop :=
  φ e₀ = none ∧
  (∀ e, e ≠ e₀ → (φ e).isSome) ∧
  ∀ e f v c, e ≠ f → Incident ends e v → Incident ends f v →
    φ e = some c → φ f ≠ some c

private def Missing {n m Δ : ℕ} (ends : Ends n m) (φ : Fin m → Option (Fin Δ))
    (v : Fin n) (c : Fin Δ) : Prop :=
  ∀ e, Incident ends e v → φ e ≠ some c

private def missingSet {n m Δ : ℕ} (ends : Ends n m) (φ : Fin m → Option (Fin Δ))
    (v : Fin n) : Finset (Fin Δ) := by
  classical
  exact Finset.univ.filter fun c => Missing ends φ v c

private lemma mem_missingSet {n m Δ : ℕ} {ends : Ends n m} {φ : Fin m → Option (Fin Δ)}
    {v : Fin n} {c : Fin Δ} : c ∈ missingSet ends φ v ↔ Missing ends φ v c := by
  classical
  simp [missingSet]

private lemma exists_validCol {n m : ℕ} {ends : Ends n m} (hcrit : EdgeCritical ends)
    (e₀ : Fin m) : ∃ φ : Fin m → Option (Fin (maxDegree ends)),
      ValidCol ends (maxDegree ends) e₀ φ := by
  classical
  have hs : (Finset.univ.erase e₀ : Finset (Fin m)) ≠ Finset.univ := by
    intro h
    have : e₀ ∈ Finset.univ.erase e₀ := h.symm ▸ Finset.mem_univ e₀
    exact Finset.notMem_erase e₀ _ this
  obtain ⟨c, hc⟩ := hcrit.2.2 Finset.univ (Finset.univ.erase e₀) (by simp) (Or.inr hs)
  refine ⟨fun e => if h : e = e₀ then none else some (c ⟨e, Finset.mem_erase.mpr ⟨h, Finset.mem_univ e⟩⟩),
    ?_, ?_, ?_⟩
  · simp
  · intro e he; simp [he]
  · intro e f v col hef hev hfv hce hcf
    by_cases he : e = e₀
    · simp [he] at hce
    · by_cases hf : f = e₀
      · simp [hf] at hcf
      · simp only [he, hf, ↓reduceDIte, Option.some.injEq] at hce hcf
        exact hc ⟨e, Finset.mem_erase.mpr ⟨he, Finset.mem_univ e⟩⟩
          ⟨f, Finset.mem_erase.mpr ⟨hf, Finset.mem_univ f⟩⟩ v
          (fun h => hef (congrArg Subtype.val h)) hev hfv (hce.trans hcf.symm)

private lemma not_common_missing {n m : ℕ} {ends : Ends n m} (hcrit : EdgeCritical ends)
    {e₀ : Fin m} {φ : Fin m → Option (Fin (maxDegree ends))}
    (hφ : ValidCol ends (maxDegree ends) e₀ φ)
    {c : Fin (maxDegree ends)}
    (h1 : Missing ends φ (ends e₀).1 c) (h2 : Missing ends φ (ends e₀).2 c) : False := by
  apply hcrit.2.1
  let d : {e : Fin m // e ∈ (Finset.univ : Finset (Fin m))} → Fin (maxDegree ends) :=
    fun e =>
      if h : e.val = e₀ then c
      else (φ e.val).get (hφ.2.1 e.val h)
  refine ⟨d, ?_⟩
  intro e f v hef hev hfv hEq
  have hne : e.val ≠ f.val := fun h => hef (Subtype.ext h)
  by_cases he : e.val = e₀ <;> by_cases hf : f.val = e₀
  · exact hne (he.trans hf.symm)
  · dsimp only [d] at hEq
    rw [dif_pos he, dif_neg hf] at hEq
    have hfv' : φ f.val = some c := by rw [hEq]; exact (Option.some_get _).symm
    rw [he] at hev
    rcases hev with rfl | rfl
    · exact h1 f.val hfv hfv'
    · exact h2 f.val hfv hfv'
  · dsimp only [d] at hEq
    rw [dif_neg he, dif_pos hf] at hEq
    have hev' : φ e.val = some c := by rw [← hEq]; exact (Option.some_get _).symm
    rw [hf] at hfv
    rcases hfv with rfl | rfl
    · exact h1 e.val hev hev'
    · exact h2 e.val hev hev'
  · dsimp only [d] at hEq
    rw [dif_neg he, dif_neg hf] at hEq
    have hev' : φ e.val = some ((φ e.val).get (hφ.2.1 e.val he)) := (Option.some_get _).symm
    have hfv' : φ f.val = some ((φ e.val).get (hφ.2.1 e.val he)) := by
      rw [hEq]; exact (Option.some_get _).symm
    exact hφ.2.2 e.val f.val v _ hne hev hfv hev' hfv'

private lemma not_common_missing_pair {n m : ℕ} {ends : Ends n m}
    (hcrit : EdgeCritical ends) {e₀ : Fin m} {x y : Fin n}
    (he₀ : e₀ ∈ edgesBetween ends x y)
    {φ : Fin m → Option (Fin (maxDegree ends))}
    (hφ : ValidCol ends (maxDegree ends) e₀ φ)
    {c : Fin (maxDegree ends)} (hx : Missing ends φ x c) (hy : Missing ends φ y c) : False := by
  rw [mem_edgesBetween] at he₀
  rcases he₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact not_common_missing hcrit hφ (h1.symm ▸ hx) (h2.symm ▸ hy)
  · exact not_common_missing hcrit hφ (h1.symm ▸ hy) (h2.symm ▸ hx)

private lemma card_missingSet_of_not_inc {n m Δ : ℕ} {ends : Ends n m} {e₀ : Fin m}
    {φ : Fin m → Option (Fin Δ)} (hφ : ValidCol ends Δ e₀ φ)
    {v : Fin n} (hv : ¬ Incident ends e₀ v) :
    (missingSet ends φ v).card + deg ends v = Δ := by
  classical
  let present : Finset (Fin Δ) := Finset.univ.filter fun c => ¬ Missing ends φ v c
  have hsum : (missingSet ends φ v).card + present.card = Δ := by
    have hdisj : Disjoint (missingSet ends φ v) present := by
      rw [Finset.disjoint_left]; intro c h1 h2
      exact (Finset.mem_filter.mp h2).2 (mem_missingSet.mp h1)
    have hunion : missingSet ends φ v ∪ present = Finset.univ := by
      ext c; simp only [Finset.mem_union, mem_missingSet, present, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]; exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hpres : present.card = deg ends v := by
    let f : {e : Fin m // e ∈ incEdges ends v} → Fin Δ :=
      fun e => (φ e.val).get (hφ.2.1 e.val (fun h => hv (h ▸ mem_incEdges.mp e.property)))
    have hbij : present = (incEdges ends v).attach.image f := by
      ext c
      rw [Finset.mem_image]
      simp only [present, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach,
        Subtype.exists]
      constructor
      · intro hnot
        unfold Missing at hnot; push Not at hnot
        obtain ⟨e, hev, hce⟩ := hnot
        refine ⟨e, mem_incEdges.mpr hev, ?_⟩
        apply Option.some.inj
        dsimp [f]; rw [Option.some_get, hce]
      · rintro ⟨e, hev, rfl⟩
        unfold Missing; push Not
        refine ⟨e, mem_incEdges.mp hev, ?_⟩
        dsimp [f]; exact (Option.some_get _).symm
    have hinj : Function.Injective f := by
      intro e₁ e₂ hEq
      apply Subtype.ext
      by_contra hne
      have h1 : φ e₁.val = some (f e₁) := (Option.some_get _).symm
      have h2 : φ e₂.val = some (f e₁) := by rw [hEq]; exact (Option.some_get _).symm
      exact hφ.2.2 e₁.val e₂.val v (f e₁) hne (mem_incEdges.mp e₁.property)
        (mem_incEdges.mp e₂.property) h1 h2
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_attach]
    rfl
  omega

private lemma card_missingSet_of_inc {n m Δ : ℕ} {ends : Ends n m} {e₀ : Fin m}
    {φ : Fin m → Option (Fin Δ)} (hφ : ValidCol ends Δ e₀ φ)
    {v : Fin n} (hv : Incident ends e₀ v) :
    (missingSet ends φ v).card + deg ends v = Δ + 1 := by
  classical
  let present : Finset (Fin Δ) := Finset.univ.filter fun c => ¬ Missing ends φ v c
  have hsum : (missingSet ends φ v).card + present.card = Δ := by
    have hdisj : Disjoint (missingSet ends φ v) present := by
      rw [Finset.disjoint_left]; intro c h1 h2
      exact (Finset.mem_filter.mp h2).2 (mem_missingSet.mp h1)
    have hunion : missingSet ends φ v ∪ present = Finset.univ := by
      ext c; simp only [Finset.mem_union, mem_missingSet, present, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]; exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let E' := (incEdges ends v).erase e₀
  have hE' : E'.card + 1 = deg ends v := Finset.card_erase_add_one (mem_incEdges.mpr hv)
  have hpres : present.card = E'.card := by
    let f : {e : Fin m // e ∈ E'} → Fin Δ :=
      fun e => (φ e.val).get (hφ.2.1 e.val (Finset.mem_erase.mp e.property).1)
    have hbij : present = E'.attach.image f := by
      ext c
      rw [Finset.mem_image]
      simp only [present, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attach,
        Subtype.exists]
      constructor
      · intro hnot
        unfold Missing at hnot; push Not at hnot
        obtain ⟨e, hev, hce⟩ := hnot
        have hne : e ≠ e₀ := fun h => by rw [h, hφ.1] at hce; cases hce
        have hm : e ∈ E' := Finset.mem_erase.mpr ⟨hne, mem_incEdges.mpr hev⟩
        refine ⟨e, hm, ?_⟩
        apply Option.some.inj
        dsimp [f]; rw [Option.some_get, hce]
      · rintro ⟨e, hm, rfl⟩
        unfold Missing; push Not
        refine ⟨e, mem_incEdges.mp (Finset.mem_erase.mp hm).2, ?_⟩
        dsimp [f]; exact (Option.some_get _).symm
    have hinj : Function.Injective f := by
      intro e₁ e₂ hEq
      apply Subtype.ext
      by_contra hne
      have h1 : φ e₁.val = some (f e₁) := (Option.some_get _).symm
      have h2 : φ e₂.val = some (f e₁) := by rw [hEq]; exact (Option.some_get _).symm
      exact hφ.2.2 e₁.val e₂.val v (f e₁) hne
        (mem_incEdges.mp (Finset.mem_erase.mp e₁.property).2)
        (mem_incEdges.mp (Finset.mem_erase.mp e₂.property).2) h1 h2
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  omega

private lemma exists_missing_of_inc {n m : ℕ} {ends : Ends n m} {e₀ : Fin m}
    {φ : Fin m → Option (Fin (maxDegree ends))} (hφ : ValidCol ends (maxDegree ends) e₀ φ)
    {v : Fin n} (hv : Incident ends e₀ v) :
    ∃ c, Missing ends φ v c := by
  have hc := card_missingSet_of_inc hφ hv
  have hd := deg_le_maxDegree ends v
  have hpos : 0 < (missingSet ends φ v).card := by omega
  obtain ⟨c, hc'⟩ := Finset.card_pos.mp hpos
  exact ⟨c, mem_missingSet.mp hc'⟩

private def shiftCol {m Δ : ℕ} (φ : Fin m → Option (Fin Δ)) (e₀ e₁ : Fin m) (c : Fin Δ)
    (e : Fin m) : Option (Fin Δ) :=
  if e = e₀ then some c else if e = e₁ then none else φ e

private lemma validCol_shift {n m Δ : ℕ} {ends : Ends n m}
    {e₀ e₁ : Fin m} {x y z : Fin n}
    (he₀ : e₀ ∈ edgesBetween ends x y) (he₁ : e₁ ∈ edgesBetween ends y z) (hxz : x ≠ z)
    {φ : Fin m → Option (Fin Δ)} (hφ : ValidCol ends Δ e₀ φ)
    {c : Fin Δ} (hc₁ : φ e₁ = some c) (hmx : Missing ends φ x c) :
    ValidCol ends Δ e₁ (shiftCol φ e₀ e₁ c) := by
  have hne01 : e₀ ≠ e₁ := by
    intro h; rw [h] at he₀
    have h1 := mem_edgesBetween.mp he₀; have h2 := mem_edgesBetween.mp he₁
    exact hxz (by grind)
  have hne01' : e₁ ≠ e₀ := hne01.symm
  refine ⟨?_, ?_, ?_⟩
  · simp [shiftCol, hne01']
  · intro e he
    by_cases h0 : e = e₀
    · simp [shiftCol, h0]
    · simp [shiftCol, h0, he, hφ.2.1 e h0]
  · intro e f v col hef hev hfv hce hcf
    by_cases he0 : e = e₀
    · subst he0
      have hf0 : f ≠ e := hef.symm
      by_cases hf1 : f = e₁
      · subst hf1; simp [shiftCol, hne01'] at hcf
      · simp only [shiftCol, ↓reduceIte, Option.some.injEq] at hce
        simp only [shiftCol, hf0, hf1, ↓reduceIte] at hcf
        subst hce
        have hxy : v = x ∨ v = y := by
          rw [mem_edgesBetween] at he₀
          rcases hev with h | h <;> rcases he₀ with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
        rcases hxy with rfl | rfl
        · exact hmx f hfv hcf
        · have hy1 : Incident ends e₁ v := by
            rw [mem_edgesBetween] at he₁
            rcases he₁ with ⟨a, _⟩ | ⟨_, b⟩
            · exact Or.inl a
            · exact Or.inr b
          exact hφ.2.2 e₁ f v c (Ne.symm hf1) hy1 hfv hc₁ hcf
    · by_cases hf0 : f = e₀
      · subst hf0
        by_cases he1 : e = e₁
        · subst he1; simp [shiftCol, hne01'] at hce
        · simp only [shiftCol, ↓reduceIte, Option.some.injEq] at hcf
          simp only [shiftCol, he0, he1, ↓reduceIte] at hce
          subst hcf
          have hxy : v = x ∨ v = y := by
            rw [mem_edgesBetween] at he₀
            rcases hfv with h | h <;> rcases he₀ with ⟨a, b⟩ | ⟨a, b⟩ <;> simp_all
          rcases hxy with rfl | rfl
          · exact hmx e hev hce
          · have hy1 : Incident ends e₁ v := by
              rw [mem_edgesBetween] at he₁
              rcases he₁ with ⟨a, _⟩ | ⟨_, b⟩
              · exact Or.inl a
              · exact Or.inr b
            exact hφ.2.2 e₁ e v c (Ne.symm he1) hy1 hev hc₁ hce
      · by_cases he1 : e = e₁
        · subst he1; simp [shiftCol, he0] at hce
        · by_cases hf1 : f = e₁
          · subst hf1; simp [shiftCol, hf0] at hcf
          · simp only [shiftCol, he0, he1, hf0, hf1, ↓reduceIte] at hce hcf
            exact hφ.2.2 e f v col hef hev hfv hce hcf

private lemma missing_shift_y {n m Δ : ℕ} {ends : Ends n m}
    {e₀ e₁ : Fin m} {x y z : Fin n}
    (he₀ : e₀ ∈ edgesBetween ends x y) (he₁ : e₁ ∈ edgesBetween ends y z)
    {φ : Fin m → Option (Fin Δ)} (hφ : ValidCol ends Δ e₀ φ)
    {c d : Fin Δ} (hc₁ : φ e₁ = some c) :
    Missing ends (shiftCol φ e₀ e₁ c) y d ↔ Missing ends φ y d := by
  have hy0 : Incident ends e₀ y := by
    rw [mem_edgesBetween] at he₀; rcases he₀ with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]
  have hy1 : Incident ends e₁ y := by
    rw [mem_edgesBetween] at he₁; rcases he₁ with ⟨a, _⟩ | ⟨_, b⟩ <;> [exact Or.inl a; exact Or.inr b]
  constructor
  · intro hm e hev hce
    by_cases he0 : e = e₀
    · rw [he0, hφ.1] at hce; cases hce
    · by_cases he1 : e = e₁
      · rw [he1, hc₁] at hce
        have hcd : c = d := Option.some.inj hce
        exact hm e₀ hy0 (by simp [shiftCol, hcd])
      · exact hm e hev (by simp [shiftCol, he0, he1, hce])
  · intro hm e hev hce
    by_cases he0 : e = e₀
    · subst he0
      simp only [shiftCol, ↓reduceIte, Option.some.injEq] at hce
      exact hm e₁ hy1 (hce ▸ hc₁)
    · by_cases he1 : e = e₁
      · subst he1; simp [shiftCol, he0] at hce
      · simp only [shiftCol, he0, he1, ↓reduceIte] at hce
        exact hm e hev hce

private lemma missing_shift_z_self {n m Δ : ℕ} {ends : Ends n m}
    {e₀ e₁ : Fin m} {x y z : Fin n}
    (he₀ : e₀ ∈ edgesBetween ends x y) (he₁ : e₁ ∈ edgesBetween ends y z)
    (hxz : x ≠ z) (hyz : y ≠ z)
    {φ : Fin m → Option (Fin Δ)} (hφ : ValidCol ends Δ e₀ φ)
    {c : Fin Δ} (hc₁ : φ e₁ = some c) :
    Missing ends (shiftCol φ e₀ e₁ c) z c := by
  have hz0 : ¬ Incident ends e₀ z := by
    rw [mem_edgesBetween] at he₀
    rintro (h | h) <;> rcases he₀ with ⟨a, b⟩ | ⟨a, b⟩
    · exact hxz (a.symm.trans h)
    · exact hyz (a.symm.trans h)
    · exact hyz (b.symm.trans h)
    · exact hxz (b.symm.trans h)
  have hz1 : Incident ends e₁ z := by
    rw [mem_edgesBetween] at he₁; rcases he₁ with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]
  intro e hev hce
  have he0 : e ≠ e₀ := fun h => hz0 (h ▸ hev)
  by_cases he1 : e = e₁
  · subst he1; simp [shiftCol, he0] at hce
  · simp only [shiftCol, he0, he1, ↓reduceIte] at hce
    exact hφ.2.2 e₁ e z c (Ne.symm he1) hz1 hev hc₁ hce

private lemma missing_shift_other {n m Δ : ℕ} {ends : Ends n m}
    {e₀ e₁ : Fin m} {x y z u : Fin n}
    (he₀ : e₀ ∈ edgesBetween ends x y) (he₁ : e₁ ∈ edgesBetween ends y z)
    (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    {φ : Fin m → Option (Fin Δ)} {c d : Fin Δ} :
    Missing ends (shiftCol φ e₀ e₁ c) u d ↔ Missing ends φ u d := by
  have hu0 : ¬ Incident ends e₀ u := by
    rw [mem_edgesBetween] at he₀
    rintro (h | h) <;> rcases he₀ with ⟨a, b⟩ | ⟨a, b⟩
    · exact hux (h.symm.trans a)
    · exact huy (h.symm.trans a)
    · exact huy (h.symm.trans b)
    · exact hux (h.symm.trans b)
  have hu1 : ¬ Incident ends e₁ u := by
    rw [mem_edgesBetween] at he₁
    rintro (h | h) <;> rcases he₁ with ⟨a, b⟩ | ⟨a, b⟩
    · exact huy (h.symm.trans a)
    · exact huz (h.symm.trans a)
    · exact huz (h.symm.trans b)
    · exact huy (h.symm.trans b)
  constructor
  · intro hm e hev hce
    have he0 : e ≠ e₀ := fun h => hu0 (h ▸ hev)
    have he1 : e ≠ e₁ := fun h => hu1 (h ▸ hev)
    exact hm e hev (by simp [shiftCol, he0, he1, hce])
  · intro hm e hev hce
    have he0 : e ≠ e₀ := fun h => hu0 (h ▸ hev)
    have he1 : e ≠ e₁ := fun h => hu1 (h ▸ hev)
    simp only [shiftCol, he0, he1, ↓reduceIte] at hce
    exact hm e hev hce

/-! ### 3. Kempe `(α, β)`-component swapping -/

private def ABAdj {n m Δ : ℕ} (ends : Ends n m) (φ : Fin m → Option (Fin Δ))
    (α β : Fin Δ) (u v : Fin n) : Prop :=
  ∃ e : Fin m, e ∈ edgesBetween ends u v ∧ (φ e = some α ∨ φ e = some β)

private lemma abAdj_symm {n m Δ : ℕ} {ends : Ends n m} {φ : Fin m → Option (Fin Δ)}
    {α β : Fin Δ} {u v : Fin n} (h : ABAdj ends φ α β u v) : ABAdj ends φ α β v u := by
  obtain ⟨e, he, hc⟩ := h
  exact ⟨e, by rwa [edgesBetween_comm], hc⟩

private def ABReach {n m Δ : ℕ} (ends : Ends n m) (φ : Fin m → Option (Fin Δ))
    (α β : Fin Δ) : Fin n → Fin n → Prop :=
  Relation.ReflTransGen (ABAdj ends φ α β)

private lemma abReach_refl {n m Δ : ℕ} (ends : Ends n m) (φ : Fin m → Option (Fin Δ))
    (α β : Fin Δ) (u : Fin n) : ABReach ends φ α β u u :=
  Relation.ReflTransGen.refl

private lemma abReach_symm {n m Δ : ℕ} {ends : Ends n m} {φ : Fin m → Option (Fin Δ)}
    {α β : Fin Δ} {u v : Fin n} (h : ABReach ends φ α β u v) : ABReach ends φ α β v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (abAdj_symm hab) ih

private lemma abReach_trans {n m Δ : ℕ} {ends : Ends n m} {φ : Fin m → Option (Fin Δ)}
    {α β : Fin Δ} {u v w : Fin n}
    (h1 : ABReach ends φ α β u v) (h2 : ABReach ends φ α β v w) : ABReach ends φ α β u w :=
  Relation.ReflTransGen.trans h1 h2

private lemma abReach_edge_iff {n m Δ : ℕ} {ends : Ends n m} {φ : Fin m → Option (Fin Δ)}
    {α β : Fin Δ} (s : Fin n) {e : Fin m} (he : φ e = some α ∨ φ e = some β)
    {v : Fin n} (hv : Incident ends e v) :
    ABReach ends φ α β s (ends e).1 ↔ ABReach ends φ α β s v := by
  have hadj : ABAdj ends φ α β (ends e).1 (ends e).2 :=
    ⟨e, mem_edgesBetween.mpr (Or.inl ⟨rfl, rfl⟩), he⟩
  rcases hv with rfl | rfl
  · rfl
  · exact ⟨fun h => abReach_trans h (Relation.ReflTransGen.single hadj),
      fun h => abReach_trans h (Relation.ReflTransGen.single (abAdj_symm hadj))⟩

private noncomputable def swapComp {n m Δ : ℕ} (ends : Ends n m) (φ : Fin m → Option (Fin Δ))
    (α β : Fin Δ) (s : Fin n) (e : Fin m) : Option (Fin Δ) := by
  classical
  exact if ABReach ends φ α β s (ends e).1 then
    if φ e = some α then some β else if φ e = some β then some α else φ e
  else φ e

private lemma swapComp_eq_of_not_reach {n m Δ : ℕ} {ends : Ends n m} {φ : Fin m → Option (Fin Δ)}
    {α β : Fin Δ} {s v : Fin n} {e : Fin m} (hv : Incident ends e v)
    (hnot : ¬ ABReach ends φ α β s v) :
    swapComp ends φ α β s e = φ e := by
  classical
  unfold swapComp
  by_cases h1 : ABReach ends φ α β s (ends e).1
  · simp only [h1, ↓reduceIte]
    split_ifs with hα hβ
    · exfalso; exact hnot ((abReach_edge_iff s (Or.inl hα) hv).mp h1)
    · exfalso; exact hnot ((abReach_edge_iff s (Or.inr hβ) hv).mp h1)
    · rfl
  · simp [h1]

private lemma swapComp_eq_of_other_color {n m Δ : ℕ} {ends : Ends n m} {φ : Fin m → Option (Fin Δ)}
    {α β : Fin Δ} {s : Fin n} {e : Fin m} (hα : φ e ≠ some α) (hβ : φ e ≠ some β) :
    swapComp ends φ α β s e = φ e := by
  classical
  unfold swapComp
  split_ifs <;> simp_all

private lemma swapComp_at_reach_α {n m Δ : ℕ} {ends : Ends n m} {φ : Fin m → Option (Fin Δ)}
    {α β : Fin Δ} {s v : Fin n} {e : Fin m} (hv : Incident ends e v)
    (hreach : ABReach ends φ α β s v) (hα : φ e = some α) :
    swapComp ends φ α β s e = some β := by
  classical
  have h1 : ABReach ends φ α β s (ends e).1 := (abReach_edge_iff s (Or.inl hα) hv).mpr hreach
  simp [swapComp, h1, hα]

private lemma swapComp_at_reach_β {n m Δ : ℕ} {ends : Ends n m} {φ : Fin m → Option (Fin Δ)}
    {α β : Fin Δ} {s v : Fin n} {e : Fin m} (hv : Incident ends e v)
    (hreach : ABReach ends φ α β s v) (hβ : φ e = some β) (hne : α ≠ β) :
    swapComp ends φ α β s e = some α := by
  classical
  have h1 : ABReach ends φ α β s (ends e).1 := (abReach_edge_iff s (Or.inr hβ) hv).mpr hreach
  have hne' : some β ≠ some α := fun h => hne (Option.some.inj h).symm
  simp [swapComp, h1, hβ, hne']

private lemma validCol_swapComp {n m Δ : ℕ} {ends : Ends n m} {e₀ : Fin m}
    {φ : Fin m → Option (Fin Δ)} (hφ : ValidCol ends Δ e₀ φ)
    (α β : Fin Δ) (s : Fin n) :
    ValidCol ends Δ e₀ (swapComp ends φ α β s) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · unfold swapComp; rw [hφ.1]; simp
  · intro e he
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hφ.2.1 e he)
    unfold swapComp
    split_ifs <;> simp [hc]
  · intro e f v c hef hev hfv hce hcf
    by_cases hr : ABReach ends φ α β s v
    · by_cases hcα : c = α
      · by_cases hab : α = β
        · have he' : φ e = some c := by
            unfold swapComp at hce; split_ifs at hce <;> simp_all
          have hf' : φ f = some c := by
            unfold swapComp at hcf; split_ifs at hcf <;> simp_all
          exact hφ.2.2 e f v c hef hev hfv he' hf'
        · have hce' : swapComp ends φ α β s e = some α := hcα ▸ hce
          have hcf' : swapComp ends φ α β s f = some α := hcα ▸ hcf
          have he' : φ e = some β := by
            unfold swapComp at hce'
            by_cases h1 : ABReach ends φ α β s (ends e).1
            · rw [if_pos h1] at hce'
              split_ifs at hce' with ha hb
              · exact absurd (Option.some.inj hce') (Ne.symm hab)
              · exact hb
              · exact absurd hce' ha
            · rw [if_neg h1] at hce'
              exact absurd ((abReach_edge_iff s (Or.inl hce') hev).mpr hr) h1
          have hf' : φ f = some β := by
            unfold swapComp at hcf'
            by_cases h1 : ABReach ends φ α β s (ends f).1
            · rw [if_pos h1] at hcf'
              split_ifs at hcf' with ha hb
              · exact absurd (Option.some.inj hcf') (Ne.symm hab)
              · exact hb
              · exact absurd hcf' ha
            · rw [if_neg h1] at hcf'
              exact absurd ((abReach_edge_iff s (Or.inl hcf') hfv).mpr hr) h1
          exact hφ.2.2 e f v β hef hev hfv he' hf'
      · by_cases hcβ : c = β
        · have hce' : swapComp ends φ α β s e = some β := hcβ ▸ hce
          have hcf' : swapComp ends φ α β s f = some β := hcβ ▸ hcf
          have hne_ba : β ≠ α := fun h => hcα (hcβ.trans h)
          have he' : φ e = some α := by
            unfold swapComp at hce'
            by_cases h1 : ABReach ends φ α β s (ends e).1
            · rw [if_pos h1] at hce'
              split_ifs at hce' with ha hb
              · exact ha
              · exact absurd (Option.some.inj hce') hne_ba.symm
              · exact absurd hce' hb
            · rw [if_neg h1] at hce'
              exact absurd ((abReach_edge_iff s (Or.inr hce') hev).mpr hr) h1
          have hf' : φ f = some α := by
            unfold swapComp at hcf'
            by_cases h1 : ABReach ends φ α β s (ends f).1
            · rw [if_pos h1] at hcf'
              split_ifs at hcf' with ha hb
              · exact ha
              · exact absurd (Option.some.inj hcf') hne_ba.symm
              · exact absurd hcf' hb
            · rw [if_neg h1] at hcf'
              exact absurd ((abReach_edge_iff s (Or.inr hcf') hfv).mpr hr) h1
          exact hφ.2.2 e f v α hef hev hfv he' hf'
        · have he' : φ e = some c := by
            unfold swapComp at hce
            split_ifs at hce with h1 ha hb
            · exact absurd (Option.some.inj hce).symm hcβ
            · exact absurd (Option.some.inj hce).symm hcα
            · exact hce
            · exact hce
          have hf' : φ f = some c := by
            unfold swapComp at hcf
            split_ifs at hcf with h1 ha hb
            · exact absurd (Option.some.inj hcf).symm hcβ
            · exact absurd (Option.some.inj hcf).symm hcα
            · exact hcf
            · exact hcf
          exact hφ.2.2 e f v c hef hev hfv he' hf'
    · rw [swapComp_eq_of_not_reach hev hr] at hce
      rw [swapComp_eq_of_not_reach hfv hr] at hcf
      exact hφ.2.2 e f v c hef hev hfv hce hcf

private lemma missing_swapComp_of_not_reach {n m Δ : ℕ} {ends : Ends n m}
    {φ : Fin m → Option (Fin Δ)} {α β c : Fin Δ} {s v : Fin n}
    (hnot : ¬ ABReach ends φ α β s v) :
    Missing ends (swapComp ends φ α β s) v c ↔ Missing ends φ v c := by
  constructor <;> intro hm e hev hce
  · exact hm e hev (by rw [swapComp_eq_of_not_reach hev hnot]; exact hce)
  · rw [swapComp_eq_of_not_reach hev hnot] at hce; exact hm e hev hce

private lemma missing_swapComp_of_other_color {n m Δ : ℕ} {ends : Ends n m}
    {φ : Fin m → Option (Fin Δ)} {α β c : Fin Δ} {s v : Fin n}
    (hcα : c ≠ α) (hcβ : c ≠ β) :
    Missing ends (swapComp ends φ α β s) v c ↔ Missing ends φ v c := by
  classical
  constructor <;> intro hm e hev hce
  · have hneα : φ e ≠ some α := fun h => hcα (Option.some.inj (hce.symm.trans h))
    have hneβ : φ e ≠ some β := fun h => hcβ (Option.some.inj (hce.symm.trans h))
    exact hm e hev (by rw [swapComp_eq_of_other_color hneα hneβ]; exact hce)
  · unfold swapComp at hce
    split_ifs at hce with h1 ha hb
    · exact hcβ (Option.some.inj hce).symm
    · exact hcα (Option.some.inj hce).symm
    · exact hm e hev hce
    · exact hm e hev hce

private lemma missing_swapComp_at_reach_α {n m Δ : ℕ} {ends : Ends n m}
    {φ : Fin m → Option (Fin Δ)} {α β : Fin Δ} {s v : Fin n}
    (hreach : ABReach ends φ α β s v) :
    Missing ends (swapComp ends φ α β s) v α ↔ Missing ends φ v β := by
  classical
  constructor
  · intro hm e hev hβ
    by_cases hab : α = β
    · subst hab
      exact hm e hev (swapComp_at_reach_α hev hreach hβ)
    · exact hm e hev (swapComp_at_reach_β hev hreach hβ hab)
  · intro hm e hev hce
    by_cases hab : α = β
    · subst hab
      unfold swapComp at hce; split_ifs at hce <;> exact hm e hev (by simp_all)
    · unfold swapComp at hce
      by_cases h1 : ABReach ends φ α β s (ends e).1
      · simp only [h1, ↓reduceIte] at hce
        split_ifs at hce with ha hb
        · exact hab (Option.some.inj hce).symm
        · exact hm e hev hb
        · exact absurd hce ha
      · simp only [h1, ↓reduceIte] at hce
        exact h1 ((abReach_edge_iff s (Or.inl hce) hev).mpr hreach)

private lemma missing_swapComp_at_reach_β {n m Δ : ℕ} {ends : Ends n m}
    {φ : Fin m → Option (Fin Δ)} {α β : Fin Δ} {s v : Fin n}
    (hreach : ABReach ends φ α β s v) :
    Missing ends (swapComp ends φ α β s) v β ↔ Missing ends φ v α := by
  classical
  constructor
  · intro hm e hev hα
    exact hm e hev (swapComp_at_reach_α hev hreach hα)
  · intro hm e hev hce
    by_cases hab : α = β
    · subst hab
      unfold swapComp at hce; split_ifs at hce <;> exact hm e hev (by simp_all)
    · unfold swapComp at hce
      by_cases h1 : ABReach ends φ α β s (ends e).1
      · simp only [h1, ↓reduceIte] at hce
        split_ifs at hce with ha hb
        · exact hm e hev ha
        · exact hab (Option.some.inj hce)
        · exact absurd hce hb
      · simp only [h1, ↓reduceIte] at hce
        exact h1 ((abReach_edge_iff s (Or.inr hce) hev).mpr hreach)

/-! ### 4. Path loop erasure and `not_three_missing_in_comp` -/

private lemma exists_list_of_reflTransGen {α : Type*} {R : α → α → Prop} {u v : α}
    (h : Relation.ReflTransGen R u v) :
    ∃ p : List α, p.head? = some u ∧ p.getLast? = some v ∧ p.IsChain R := by
  induction h with
  | refl => exact ⟨[u], rfl, rfl, List.isChain_singleton u⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, hp_head, hp_last, hp_chain⟩ := ih
    have hex : ∃ pre, p = pre ++ [b] := by
      clear hp_head hp_chain
      induction p with
      | nil => simp at hp_last
      | cons a t iht =>
        cases t with
        | nil => simp at hp_last; exact ⟨[], by simp [hp_last]⟩
        | cons x r =>
          obtain ⟨pre, hpre⟩ := iht (by simpa using hp_last)
          exact ⟨a :: pre, by simp [hpre]⟩
    obtain ⟨pre, rfl⟩ := hex
    refine ⟨pre ++ [b, c], ?_, ?_, ?_⟩
    · cases pre with
      | nil => simpa using hp_head
      | cons a t => simpa using hp_head
    · rw [show pre ++ [b, c] = (pre ++ [b]) ++ [c] by simp,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c [])]
      rfl
    · clear hp_head hp_last
      induction pre with
      | nil => exact List.isChain_cons_cons.mpr ⟨hbc, List.isChain_singleton c⟩
      | cons a t ihp =>
        cases t with
        | nil =>
          rw [List.cons_append, List.nil_append, List.isChain_cons_cons] at hp_chain ⊢
          exact ⟨hp_chain.1, List.isChain_cons_cons.mpr ⟨hbc, List.isChain_singleton c⟩⟩
        | cons x r =>
          rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hp_chain ⊢
          exact ⟨hp_chain.1, ihp hp_chain.2⟩

private lemma exists_nodup_chain {α : Type*} {R : α → α → Prop} {u v : α} :
    ∀ {k : ℕ} {p : List α}, p.length ≤ k →
      p.head? = some u → p.getLast? = some v → p.IsChain R →
      ∃ q : List α, q.head? = some u ∧ q.getLast? = some v ∧ q.Nodup ∧ q.IsChain R := by
  intro k
  induction k with
  | zero =>
    intro p hlen hh
    have : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst this; simp at hh
  | succ k ih =>
    intro p hlen hh hl hc
    by_cases hnd : p.Nodup
    · exact ⟨p, hh, hl, hnd, hc⟩
    · have hsplit : ∃ l₁ w l₂ l₃, p = l₁ ++ w :: l₂ ++ w :: l₃ := by
        clear hlen hh hl hc
        induction p with
        | nil => exact absurd List.nodup_nil hnd
        | cons a t iht =>
          rw [List.nodup_cons] at hnd
          by_cases ha : a ∈ t
          · obtain ⟨l₂, l₃, rfl⟩ := List.mem_iff_append.mp ha
            exact ⟨[], a, l₂, l₃, by simp⟩
          · obtain ⟨l₁, w, l₂, l₃, rfl⟩ := iht (fun h => hnd ⟨ha, h⟩)
            exact ⟨a :: l₁, w, l₂, l₃, by simp⟩
      obtain ⟨l₁, w, l₂, l₃, rfl⟩ := hsplit
      let q := l₁ ++ w :: l₃
      have hlen' : q.length ≤ k := by
        simp only [q, List.length_append, List.length_cons] at hlen ⊢; omega
      have hh' : q.head? = some u := by
        cases l₁ with
        | nil => simpa [q] using hh
        | cons a t => simpa [q] using hh
      have hl' : q.getLast? = some v := by
        have h1 : (l₁ ++ w :: l₂ ++ w :: l₃).getLast? = (w :: l₃).getLast? := by
          rw [show l₁ ++ w :: l₂ ++ w :: l₃ = (l₁ ++ w :: l₂) ++ (w :: l₃) by simp]
          exact List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w l₃)
        have h2 : q.getLast? = (w :: l₃).getLast? :=
          List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil w l₃)
        rw [h2, ← h1]; exact hl
      have hc' : q.IsChain R := by
        have hleft : ∀ {a b : List α}, (a ++ b).IsChain R → a.IsChain R := by
          intro a; induction a with
          | nil => intro _ _; simp
          | cons x t iha =>
            intro b h
            cases t with
            | nil => simp
            | cons y t' =>
              rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
              exact List.isChain_cons_cons.mpr ⟨h.1, iha h.2⟩
        have hright : ∀ {a b : List α}, (a ++ b).IsChain R → b.IsChain R := by
          intro a; induction a with
          | nil => intro b h; simpa using h
          | cons x t iha =>
            intro b h
            cases t with
            | nil =>
              cases b with
              | nil => simp
              | cons y t' =>
                rw [List.cons_append, List.nil_append, List.isChain_cons_cons] at h
                exact h.2
            | cons y t' =>
              rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
              exact iha h.2
        have hsplice : ∀ {a b : List α}, (a ++ [w]).IsChain R → (w :: b).IsChain R →
            (a ++ w :: b).IsChain R := by
          intro a; induction a with
          | nil => intro b _ h2; simpa using h2
          | cons x t iha =>
            intro b h1 h2
            cases t with
            | nil =>
              rw [List.cons_append, List.nil_append, List.isChain_cons_cons] at h1 ⊢
              exact ⟨h1.1, h2⟩
            | cons y t' =>
              rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h1 ⊢
              exact ⟨h1.1, iha h1.2 h2⟩
        have hc1 : (l₁ ++ [w]).IsChain R :=
          hleft (show ((l₁ ++ [w]) ++ (l₂ ++ w :: l₃)).IsChain R by simpa using hc)
        have hc2 : (w :: l₃).IsChain R :=
          hright (show ((l₁ ++ w :: l₂) ++ (w :: l₃)).IsChain R by simpa using hc)
        exact hsplice hc1 hc2
      exact ih hlen' hh' hl' hc'

private lemma list_cons_eq_append_singleton {α : Type*} (a : α) (t : List α) :
    ∃ pre b, a :: t = pre ++ [b] := by
  induction t generalizing a with
  | nil => exact ⟨[], a, rfl⟩
  | cons x r ih =>
    obtain ⟨pre, b, h⟩ := ih x
    exact ⟨a :: pre, b, by simp [h]⟩

private lemma isChain_append_right {α : Type*} {R : α → α → Prop}
    {a b : List α} (h : (a ++ b).IsChain R) : b.IsChain R := by
  induction a with
  | nil => simpa using h
  | cons x t ih =>
    cases t with
    | nil =>
      cases b with
      | nil => simp
      | cons y r => rw [List.cons_append, List.nil_append, List.isChain_cons_cons] at h; exact h.2
    | cons y r => rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h; exact ih h.2

private lemma abAdj_unique_of_missing {n m Δ : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {e₀ : Fin m}
    {φ : Fin m → Option (Fin Δ)} (hφ : ValidCol ends Δ e₀ φ)
    {α β : Fin Δ} {u w₁ w₂ : Fin n}
    (hm : Missing ends φ u α ∨ Missing ends φ u β)
    (h1 : ABAdj ends φ α β u w₁) (h2 : ABAdj ends φ α β u w₂) : w₁ = w₂ := by
  obtain ⟨e₁, he₁, hc₁⟩ := h1
  obtain ⟨e₂, he₂, hc₂⟩ := h2
  rw [mem_edgesBetween_iff_incident_otherEnd hloop] at he₁ he₂
  have heq : e₁ = e₂ := by
    by_contra hne
    rcases hm with hα | hβ
    · rcases hc₁ with h | h
      · exact hα e₁ he₁.1 h
      · rcases hc₂ with h' | h'
        · exact hα e₂ he₂.1 h'
        · exact hφ.2.2 e₁ e₂ u β hne he₁.1 he₂.1 h h'
    · rcases hc₁ with h | h
      · rcases hc₂ with h' | h'
        · exact hφ.2.2 e₁ e₂ u α hne he₁.1 he₂.1 h h'
        · exact hβ e₂ he₂.1 h'
      · exact hβ e₁ he₁.1 h
  rw [← he₁.2, ← he₂.2, heq]

private lemma abAdj_two_of_distinct {n m Δ : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {e₀ : Fin m}
    {φ : Fin m → Option (Fin Δ)} (hφ : ValidCol ends Δ e₀ φ)
    {α β : Fin Δ} {u w₁ w₂ w₃ : Fin n} (hne : w₁ ≠ w₂)
    (h1 : ABAdj ends φ α β u w₁) (h2 : ABAdj ends φ α β u w₂) (h3 : ABAdj ends φ α β u w₃) :
    w₃ = w₁ ∨ w₃ = w₂ := by
  obtain ⟨e₁, he₁, hc₁⟩ := h1
  obtain ⟨e₂, he₂, hc₂⟩ := h2
  obtain ⟨e₃, he₃, hc₃⟩ := h3
  rw [mem_edgesBetween_iff_incident_otherEnd hloop] at he₁ he₂ he₃
  have hne12 : e₁ ≠ e₂ := fun h => hne (by rw [← he₁.2, ← he₂.2, h])
  by_cases h31 : e₃ = e₁
  · left; rw [← he₃.2, ← he₁.2, h31]
  · by_cases h32 : e₃ = e₂
    · right; rw [← he₃.2, ← he₂.2, h32]
    · exfalso
      rcases hc₁ with h1' | h1' <;> rcases hc₂ with h2' | h2' <;> rcases hc₃ with h3' | h3'
      · exact hφ.2.2 e₁ e₂ u α hne12 he₁.1 he₂.1 h1' h2'
      · exact hφ.2.2 e₁ e₂ u α hne12 he₁.1 he₂.1 h1' h2'
      · exact hφ.2.2 e₃ e₁ u α h31 he₃.1 he₁.1 h3' h1'
      · exact hφ.2.2 e₃ e₂ u β h32 he₃.1 he₂.1 h3' h2'
      · exact hφ.2.2 e₃ e₂ u α h32 he₃.1 he₂.1 h3' h2'
      · exact hφ.2.2 e₃ e₁ u β h31 he₃.1 he₁.1 h3' h1'
      · exact hφ.2.2 e₁ e₂ u β hne12 he₁.1 he₂.1 h1' h2'
      · exact hφ.2.2 e₁ e₂ u β hne12 he₁.1 he₂.1 h1' h2'

private lemma not_three_missing_in_comp {n m Δ : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {e₀ : Fin m}
    {φ : Fin m → Option (Fin Δ)} (hφ : ValidCol ends Δ e₀ φ)
    {α β : Fin Δ} {v₁ v₂ v₃ : Fin n}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hm1 : Missing ends φ v₁ α ∨ Missing ends φ v₁ β)
    (hm2 : Missing ends φ v₂ α ∨ Missing ends φ v₂ β)
    (hm3 : Missing ends φ v₃ α ∨ Missing ends φ v₃ β)
    (hr12 : ABReach ends φ α β v₁ v₂) (hr13 : ABReach ends φ α β v₁ v₃) : False := by
  obtain ⟨p0, hh0, hl0, hc0⟩ := exists_list_of_reflTransGen hr12
  obtain ⟨p, hh, hl, hnd, hc⟩ := exists_nodup_chain le_rfl hh0 hl0 hc0
  have hmem_head : v₁ ∈ p := List.mem_of_head? hh
  have hclosed : ∀ w ∈ p, ∀ w', ABAdj ends φ α β w w' → w' ∈ p := by
    intro w hw w' hadj
    obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp hw
    cases pre with
    | nil =>
      cases suf with
      | nil =>
        simp at hh hl
        exact absurd (hh.symm.trans hl) h12
      | cons b t =>
        simp only [List.nil_append] at hh hc ⊢
        have hwv : w = v₁ := by simpa using hh
        have hwb : ABAdj ends φ α β w b := (List.isChain_cons_cons.mp hc).1
        have heq : w' = b := abAdj_unique_of_missing hloop hφ (hwv ▸ hm1) hadj hwb
        simp [heq]
    | cons a pre' =>
      cases suf with
      | nil =>
        have hwv : w = v₂ := by
          have : ((a :: pre') ++ [w]).getLast? = some w :=
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w [])
          rw [this] at hl; exact Option.some.inj hl
        obtain ⟨pre0, b, hpre_eq⟩ := list_cons_eq_append_singleton a pre'
        have hbw : ABAdj ends φ α β b w := by
          rw [hpre_eq] at hc
          have h2 : [b, w].IsChain (ABAdj ends φ α β) :=
            isChain_append_right (show (pre0 ++ [b, w]).IsChain (ABAdj ends φ α β) by simpa using hc)
          exact (List.isChain_cons_cons.mp h2).1
        have heq : w' = b := abAdj_unique_of_missing hloop hφ (hwv ▸ hm2) hadj (abAdj_symm hbw)
        rw [hpre_eq, heq]; simp
      | cons c t =>
        obtain ⟨pre0, b, hpre_eq⟩ := list_cons_eq_append_singleton a pre'
        rw [hpre_eq] at hc hnd ⊢
        have h3 : (b :: w :: c :: t).IsChain (ABAdj ends φ α β) :=
          isChain_append_right (show (pre0 ++ b :: w :: c :: t).IsChain (ABAdj ends φ α β) by simpa using hc)
        have hbw : ABAdj ends φ α β b w := (List.isChain_cons_cons.mp h3).1
        have hwc : ABAdj ends φ α β w c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h3).2).1
        have hnd3 : (b :: w :: c :: t).Nodup :=
          (List.nodup_append.mp (show (pre0 ++ b :: w :: c :: t).Nodup by simpa using hnd)).2.1
        have hbc : b ≠ c := fun h => (List.nodup_cons.mp hnd3).1 (by simp [h])
        rcases abAdj_two_of_distinct hloop hφ hbc (abAdj_symm hbw) hwc hadj with rfl | rfl <;> simp
  have hv3_in : v₃ ∈ p := by
    have hreach_mem : ∀ {u}, ABReach ends φ α β v₁ u → u ∈ p := by
      intro u hu
      induction hu with
      | refl => exact hmem_head
      | tail _ hab ih => exact hclosed _ ih _ hab
    exact hreach_mem hr13
  obtain ⟨pre, suf, rfl⟩ := List.mem_iff_append.mp hv3_in
  cases pre with
  | nil =>
    simp at hh; exact h13 hh.symm
  | cons a pre' =>
    cases suf with
    | nil =>
      have : ((a :: pre') ++ [v₃]).getLast? = some v₃ :=
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v₃ [])
      rw [this] at hl; exact h23 (Option.some.inj hl).symm
    | cons c t =>
      obtain ⟨pre0, b, hpre_eq⟩ := list_cons_eq_append_singleton a pre'
      rw [hpre_eq] at hc hnd
      have h3 : (b :: v₃ :: c :: t).IsChain (ABAdj ends φ α β) :=
        isChain_append_right (show (pre0 ++ b :: v₃ :: c :: t).IsChain (ABAdj ends φ α β) by simpa using hc)
      have hbv : ABAdj ends φ α β b v₃ := (List.isChain_cons_cons.mp h3).1
      have hvc : ABAdj ends φ α β v₃ c := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h3).2).1
      have hnd3 : (b :: v₃ :: c :: t).Nodup :=
        (List.nodup_append.mp (show (pre0 ++ b :: v₃ :: c :: t).Nodup by simpa using hnd)).2.1
      have hbc : b ≠ c := fun h => (List.nodup_cons.mp hnd3).1 (by simp [h])
      exact hbc (abAdj_unique_of_missing hloop hφ hm3 (abAdj_symm hbv) hvc)

/-! ### 5. Fact P1, Depth-1 Fan Elementary, 4-Vertex Kierstead Path (Lemma 2.2(a)), Corollary 2.4 -/

private lemma abReach_of_missing {n m : ℕ} {ends : Ends n m}
    (hcrit : EdgeCritical ends) {e₀ : Fin m} {x y : Fin n}
    (he₀ : e₀ ∈ edgesBetween ends x y)
    {φ : Fin m → Option (Fin (maxDegree ends))}
    (hφ : ValidCol ends (maxDegree ends) e₀ φ)
    {α β : Fin (maxDegree ends)} (hx : Missing ends φ x α) (hy : Missing ends φ y β) :
    ABReach ends φ α β x y := by
  by_contra hnot
  have hnot' : ¬ ABReach ends φ α β y x := fun h => hnot (abReach_symm h)
  have hφ' := validCol_swapComp hφ α β y
  have hx' : Missing ends (swapComp ends φ α β y) x α :=
    (missing_swapComp_of_not_reach hnot').mpr hx
  have hy' : Missing ends (swapComp ends φ α β y) y α :=
    (missing_swapComp_at_reach_α (abReach_refl ends φ α β y)).mpr hy
  exact not_common_missing_pair hcrit he₀ hφ' hx' hy'

private lemma fan1_not_missing_yz {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    {e₀ f₁ : Fin m} {x y z : Fin n}
    (he₀ : e₀ ∈ edgesBetween ends x y) (hf₁ : f₁ ∈ edgesBetween ends y z) (hxz : x ≠ z)
    {φ : Fin m → Option (Fin (maxDegree ends))}
    (hφ : ValidCol ends (maxDegree ends) e₀ φ)
    {γ₁ β : Fin (maxDegree ends)}
    (hγ₁ : φ f₁ = some γ₁) (hmx : Missing ends φ x γ₁)
    (hmy : Missing ends φ y β) (hmz : Missing ends φ z β) : False := by
  have hψ := validCol_shift he₀ hf₁ hxz hφ hγ₁ hmx
  have hmy' : Missing ends (shiftCol φ e₀ f₁ γ₁) y β :=
    (missing_shift_y he₀ hf₁ hφ hγ₁).mpr hmy
  have hmz' : Missing ends (shiftCol φ e₀ f₁ γ₁) z β := by
    intro e hev hce
    have hz0 : ¬ Incident ends e₀ z := by
      have hyz : y ≠ z := by
        rw [mem_edgesBetween] at hf₁; rcases hf₁ with ⟨a, b⟩ | ⟨a, b⟩ <;>
          [exact fun h => hloop f₁ (a.trans (h.trans b.symm)); exact fun h => hloop f₁ (a.trans (h.symm.trans b.symm))]
      rw [mem_edgesBetween] at he₀
      rintro (h | h) <;> rcases he₀ with ⟨a, b⟩ | ⟨a, b⟩
      · exact hxz (a.symm.trans h)
      · exact hyz (a.symm.trans h)
      · exact hyz (b.symm.trans h)
      · exact hxz (b.symm.trans h)
    have he0 : e ≠ e₀ := fun h => hz0 (h ▸ hev)
    by_cases he1 : e = f₁
    · subst he1; simp [shiftCol, he0] at hce
    · simp only [shiftCol, he0, he1, ↓reduceIte] at hce
      exact hmz e hev hce
  exact not_common_missing_pair hcrit hf₁ hψ hmy' hmz'

private lemma fan1_not_missing_xz {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    {e₀ f₁ : Fin m} {x y z : Fin n}
    (he₀ : e₀ ∈ edgesBetween ends x y) (hf₁ : f₁ ∈ edgesBetween ends y z) (hxz : x ≠ z)
    {φ : Fin m → Option (Fin (maxDegree ends))}
    (hφ : ValidCol ends (maxDegree ends) e₀ φ)
    {γ₁ β : Fin (maxDegree ends)}
    (hγ₁ : φ f₁ = some γ₁) (hmx : Missing ends φ x γ₁)
    (hmxβ : Missing ends φ x β) (hmzβ : Missing ends φ z β) : False := by
  have hy0 : Incident ends e₀ y := by
    rw [mem_edgesBetween] at he₀; rcases he₀ with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]
  have hz1 : Incident ends f₁ z := by
    rw [mem_edgesBetween] at hf₁; rcases hf₁ with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]
  have hxy : x ≠ y := by
    rw [mem_edgesBetween] at he₀; rcases he₀ with ⟨a, b⟩ | ⟨a, b⟩ <;>
      [exact fun h => hloop e₀ (a.trans (h.trans b.symm)); exact fun h => hloop e₀ (a.trans (h.symm.trans b.symm))]
  have hyz : y ≠ z := by
    rw [mem_edgesBetween] at hf₁; rcases hf₁ with ⟨a, b⟩ | ⟨a, b⟩ <;>
      [exact fun h => hloop f₁ (a.trans (h.trans b.symm)); exact fun h => hloop f₁ (a.trans (h.symm.trans b.symm))]
  obtain ⟨α, hmyα⟩ := exists_missing_of_inc hφ hy0
  have hγ₁α : γ₁ ≠ α := fun h => not_common_missing_pair hcrit he₀ hφ hmx (h ▸ hmyα)
  have hγ₁β : γ₁ ≠ β := fun h => hmzβ f₁ hz1 (h ▸ hγ₁)
  have hreach_xy : ABReach ends φ β α x y := abReach_of_missing hcrit he₀ hφ hmxβ hmyα
  have hnot_yz : ¬ ABReach ends φ β α y z := fun hyz_r =>
    not_three_missing_in_comp hloop hφ hxy.symm hyz hxz (Or.inr hmyα) (Or.inl hmxβ) (Or.inl hmzβ)
      (abReach_symm hreach_xy) hyz_r
  have hφ' := validCol_swapComp hφ β α y
  have hmy' : Missing ends (swapComp ends φ β α y) y β :=
    (missing_swapComp_at_reach_α (abReach_refl ends φ β α y)).mpr hmyα
  have hmz' : Missing ends (swapComp ends φ β α y) z β :=
    (missing_swapComp_of_not_reach hnot_yz).mpr hmzβ
  have hmx' : Missing ends (swapComp ends φ β α y) x γ₁ :=
    (missing_swapComp_of_other_color hγ₁β hγ₁α).mpr hmx
  have hf₁' : swapComp ends φ β α y f₁ = some γ₁ :=
    (swapComp_eq_of_other_color (by simp [hγ₁, hγ₁β]) (by simp [hγ₁, hγ₁α])).trans hγ₁
  exact fan1_not_missing_yz hloop hcrit he₀ hf₁ hxz hφ' hf₁' hmx' hmy' hmz'

private lemma fan1_not_missing_z1z2 {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    {e₀ f₁ f₂ : Fin m} {x y z₁ z₂ : Fin n}
    (he₀ : e₀ ∈ edgesBetween ends x y)
    (hf₁ : f₁ ∈ edgesBetween ends y z₁) (hf₂ : f₂ ∈ edgesBetween ends y z₂)
    (hxz₁ : x ≠ z₁) (hxz₂ : x ≠ z₂) (hz12 : z₁ ≠ z₂)
    {φ : Fin m → Option (Fin (maxDegree ends))}
    (hφ : ValidCol ends (maxDegree ends) e₀ φ)
    {γ₁ γ₂ β : Fin (maxDegree ends)}
    (hγ₁ : φ f₁ = some γ₁) (hmx₁ : Missing ends φ x γ₁)
    (hγ₂ : φ f₂ = some γ₂) (hmx₂ : Missing ends φ x γ₂)
    (hmz₁ : Missing ends φ z₁ β) (hmz₂ : Missing ends φ z₂ β) : False := by
  have hy0 : Incident ends e₀ y := by
    rw [mem_edgesBetween] at he₀; rcases he₀ with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]
  have hz₁1 : Incident ends f₁ z₁ := by
    rw [mem_edgesBetween] at hf₁; rcases hf₁ with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]
  have hz₂1 : Incident ends f₂ z₂ := by
    rw [mem_edgesBetween] at hf₂; rcases hf₂ with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]
  have hyz₁ : y ≠ z₁ := by
    rw [mem_edgesBetween] at hf₁; rcases hf₁ with ⟨a, b⟩ | ⟨a, b⟩ <;>
      [exact fun h => hloop f₁ (a.trans (h.trans b.symm)); exact fun h => hloop f₁ (a.trans (h.symm.trans b.symm))]
  have hyz₂ : y ≠ z₂ := by
    rw [mem_edgesBetween] at hf₂; rcases hf₂ with ⟨a, b⟩ | ⟨a, b⟩ <;>
      [exact fun h => hloop f₂ (a.trans (h.trans b.symm)); exact fun h => hloop f₂ (a.trans (h.symm.trans b.symm))]
  obtain ⟨α, hmyα⟩ := exists_missing_of_inc hφ hy0
  have hγ₁α : γ₁ ≠ α := fun h => not_common_missing_pair hcrit he₀ hφ hmx₁ (h ▸ hmyα)
  have hγ₂α : γ₂ ≠ α := fun h => not_common_missing_pair hcrit he₀ hφ hmx₂ (h ▸ hmyα)
  have hγ₁β : γ₁ ≠ β := fun h => hmz₁ f₁ hz₁1 (h ▸ hγ₁)
  have hγ₂β : γ₂ ≠ β := fun h => hmz₂ f₂ hz₂1 (h ▸ hγ₂)
  by_cases hr1 : ABReach ends φ β α y z₁
  · have hnot2 : ¬ ABReach ends φ β α y z₂ := fun hr2 =>
      not_three_missing_in_comp hloop hφ hyz₁ hyz₂ hz12 (Or.inr hmyα) (Or.inl hmz₁) (Or.inl hmz₂)
        hr1 hr2
    have hφ' := validCol_swapComp hφ β α y
    have hmy' : Missing ends (swapComp ends φ β α y) y β :=
      (missing_swapComp_at_reach_α (abReach_refl ends φ β α y)).mpr hmyα
    have hmz₂' : Missing ends (swapComp ends φ β α y) z₂ β :=
      (missing_swapComp_of_not_reach hnot2).mpr hmz₂
    have hmx₂' : Missing ends (swapComp ends φ β α y) x γ₂ :=
      (missing_swapComp_of_other_color hγ₂β hγ₂α).mpr hmx₂
    have hf₂' : swapComp ends φ β α y f₂ = some γ₂ :=
      (swapComp_eq_of_other_color (by simp [hγ₂, hγ₂β]) (by simp [hγ₂, hγ₂α])).trans hγ₂
    exact fan1_not_missing_yz hloop hcrit he₀ hf₂ hxz₂ hφ' hf₂' hmx₂' hmy' hmz₂'
  · have hφ' := validCol_swapComp hφ β α y
    have hmy' : Missing ends (swapComp ends φ β α y) y β :=
      (missing_swapComp_at_reach_α (abReach_refl ends φ β α y)).mpr hmyα
    have hmz₁' : Missing ends (swapComp ends φ β α y) z₁ β :=
      (missing_swapComp_of_not_reach hr1).mpr hmz₁
    have hmx₁' : Missing ends (swapComp ends φ β α y) x γ₁ :=
      (missing_swapComp_of_other_color hγ₁β hγ₁α).mpr hmx₁
    have hf₁' : swapComp ends φ β α y f₁ = some γ₁ :=
      (swapComp_eq_of_other_color (by simp [hγ₁, hγ₁β]) (by simp [hγ₁, hγ₁α])).trans hγ₁
    exact fan1_not_missing_yz hloop hcrit he₀ hf₁ hxz₁ hφ' hf₁' hmx₁' hmy' hmz₁'

private lemma kierstead4_caseI {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    {e₀ f₁ f₂ : Fin m} {x y z u : Fin n}
    (he₀ : e₀ ∈ edgesBetween ends x y)
    (hf₁ : f₁ ∈ edgesBetween ends y z)
    (hf₂ : f₂ ∈ edgesBetween ends z u)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hyz : y ≠ z) (hyu : y ≠ u) (hzu : z ≠ u)
    (hdy : deg ends y < maxDegree ends)
    {φ : Fin m → Option (Fin (maxDegree ends))}
    (hφ : ValidCol ends (maxDegree ends) e₀ φ)
    {γ₁ γ₂ : Fin (maxDegree ends)}
    (hγ₁ : φ f₁ = some γ₁) (hmx₁ : Missing ends φ x γ₁)
    (hγ₂ : φ f₂ = some γ₂) (hmy₂ : Missing ends φ y γ₂) :
    ∀ c, Missing ends φ u c → ¬ (Missing ends φ x c ∨ Missing ends φ y c) := by
  have hstep1 : ∀ {ψ : Fin m → Option (Fin (maxDegree ends))},
      ValidCol ends (maxDegree ends) e₀ ψ →
      ∀ {c₁ c₂ : Fin (maxDegree ends)},
      ψ f₁ = some c₁ → Missing ends ψ x c₁ →
      ψ f₂ = some c₂ → Missing ends ψ y c₂ →
      (∀ d, Missing ends ψ u d → ¬ Missing ends ψ y d) ∧ ¬ Missing ends ψ u c₁ := by
    intro ψ hψ c₁ c₂ hc₁ hmx1 hc₂ hmy2
    have hsh := validCol_shift he₀ hf₁ hxz hψ hc₁ hmx1
    have hf₂_sh : shiftCol ψ e₀ f₁ c₁ f₂ = some c₂ := by
      have hne0 : f₂ ≠ e₀ := by
        intro h; rw [h] at hf₂
        have h1 := mem_edgesBetween.mp he₀; have h2 := mem_edgesBetween.mp hf₂; grind
      have hne1 : f₂ ≠ f₁ := by
        intro h; rw [h] at hf₂
        have h1 := mem_edgesBetween.mp hf₁; have h2 := mem_edgesBetween.mp hf₂; grind
      simp [shiftCol, hne0, hne1, hc₂]
    have hmy2' : Missing ends (shiftCol ψ e₀ f₁ c₁) y c₂ :=
      (missing_shift_y he₀ hf₁ hψ hc₁).mpr hmy2
    constructor
    · intro d hmu hmy
      have hmu' : Missing ends (shiftCol ψ e₀ f₁ c₁) u d :=
        (missing_shift_other he₀ hf₁ hxu.symm hyu.symm hzu.symm).mpr hmu
      have hmy' : Missing ends (shiftCol ψ e₀ f₁ c₁) y d :=
        (missing_shift_y he₀ hf₁ hψ hc₁).mpr hmy
      exact fan1_not_missing_xz hloop hcrit hf₁ hf₂ hyu hsh hf₂_sh hmy2' hmy' hmu'
    · intro hmu
      have hmu' : Missing ends (shiftCol ψ e₀ f₁ c₁) u c₁ :=
        (missing_shift_other he₀ hf₁ hxu.symm hyu.symm hzu.symm).mpr hmu
      have hmz' : Missing ends (shiftCol ψ e₀ f₁ c₁) z c₁ :=
        missing_shift_z_self he₀ hf₁ hxz hyz hψ hc₁
      exact fan1_not_missing_yz hloop hcrit hf₁ hf₂ hyu hsh hf₂_sh hmy2' hmz' hmu'
  obtain ⟨hno_y, hno_γ₁⟩ := hstep1 hφ hγ₁ hmx₁ hγ₂ hmy₂
  intro α hmuα hxyα
  rcases hxyα with hmxα | hmyα
  · have hy0 : Incident ends e₀ y := by
      rw [mem_edgesBetween] at he₀; rcases he₀ with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]
    have hcard_y : 2 ≤ (missingSet ends φ y).card := by
      have hc := card_missingSet_of_inc hφ hy0
      omega
    have hcard_erase : 0 < ((missingSet ends φ y).erase γ₂).card := by
      have hmem : γ₂ ∈ missingSet ends φ y := mem_missingSet.mpr hmy₂
      have := Finset.card_erase_add_one hmem
      omega
    obtain ⟨β, hβ_mem⟩ := Finset.card_pos.mp hcard_erase
    have hβ_ne_γ₂ : β ≠ γ₂ := (Finset.mem_erase.mp hβ_mem).1
    have hmyβ : Missing ends φ y β := mem_missingSet.mp (Finset.mem_erase.mp hβ_mem).2
    have hα_ne_γ₂ : α ≠ γ₂ := fun h => not_common_missing_pair hcrit he₀ hφ hmxα (h ▸ hmy₂)
    have hreach_xy : ABReach ends φ α β x y := abReach_of_missing hcrit he₀ hφ hmxα hmyβ
    have hnot_ux : ¬ ABReach ends φ α β u x := fun hux =>
      not_three_missing_in_comp hloop hφ hxy hxu hyu (Or.inl hmxα) (Or.inr hmyβ) (Or.inl hmuα)
        hreach_xy (abReach_symm hux)
    have hnot_uy : ¬ ABReach ends φ α β u y := fun huy =>
      not_three_missing_in_comp hloop hφ hxy.symm hyu hxu (Or.inr hmyβ) (Or.inl hmxα) (Or.inl hmuα)
        (abReach_symm hreach_xy) (abReach_symm huy)
    have hφ' := validCol_swapComp hφ α β u
    have hmx₁' : Missing ends (swapComp ends φ α β u) x γ₁ :=
      (missing_swapComp_of_not_reach hnot_ux).mpr hmx₁
    have hmy₂' : Missing ends (swapComp ends φ α β u) y γ₂ :=
      (missing_swapComp_of_not_reach hnot_uy).mpr hmy₂
    have hmyβ' : Missing ends (swapComp ends φ α β u) y β :=
      (missing_swapComp_of_not_reach hnot_uy).mpr hmyβ
    have hmuβ' : Missing ends (swapComp ends φ α β u) u β :=
      (missing_swapComp_at_reach_β (abReach_refl ends φ α β u)).mpr hmuα
    have hy1 : Incident ends f₁ y := by
      rw [mem_edgesBetween] at hf₁; rcases hf₁ with ⟨a, _⟩ | ⟨_, b⟩ <;> [exact Or.inl a; exact Or.inr b]
    have hf₁' : swapComp ends φ α β u f₁ = some γ₁ :=
      (swapComp_eq_of_not_reach hy1 hnot_uy).trans hγ₁
    have hf₂' : swapComp ends φ α β u f₂ = some γ₂ :=
      (swapComp_eq_of_other_color (by simp [hγ₂, hα_ne_γ₂.symm]) (by simp [hγ₂, hβ_ne_γ₂.symm])).trans hγ₂
    exact (hstep1 hφ' hf₁' hmx₁' hf₂' hmy₂').1 β hmuβ' hmyβ'
  · exact hno_y α hmuα hmyα

private lemma kierstead4_of_deg_y_lt {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    {e₀ f₁ f₂ : Fin m} {x y z u : Fin n}
    (he₀ : e₀ ∈ edgesBetween ends x y)
    (hf₁ : f₁ ∈ edgesBetween ends y z)
    (hf₂ : f₂ ∈ edgesBetween ends z u)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxu : x ≠ u) (hyz : y ≠ z) (hyu : y ≠ u) (hzu : z ≠ u)
    (hdy : deg ends y < maxDegree ends)
    {φ : Fin m → Option (Fin (maxDegree ends))}
    (hφ : ValidCol ends (maxDegree ends) e₀ φ)
    {γ₁ γ₂ : Fin (maxDegree ends)}
    (hγ₁ : φ f₁ = some γ₁) (hmx₁ : Missing ends φ x γ₁)
    (hγ₂ : φ f₂ = some γ₂) (hxy₂ : Missing ends φ x γ₂ ∨ Missing ends φ y γ₂) :
    ∀ c, Missing ends φ u c → ¬ (Missing ends φ x c ∨ Missing ends φ y c) := by
  rcases hxy₂ with hmx₂ | hmy₂
  · have hcaseIIA : ∀ {ψ : Fin m → Option (Fin (maxDegree ends))},
        ValidCol ends (maxDegree ends) e₀ ψ →
        ψ f₁ = some γ₁ → Missing ends ψ x γ₁ →
        ψ f₂ = some γ₂ → Missing ends ψ x γ₂ →
        ∀ β, Missing ends ψ u β → Missing ends ψ y β → False := by
      intro ψ hψ hc₁ hmx1 hc₂ hmx2 β hmuβ hmyβ
      have hreach_xy : ABReach ends ψ γ₂ β x y := abReach_of_missing hcrit he₀ hψ hmx2 hmyβ
      have hnot_ux : ¬ ABReach ends ψ γ₂ β u x := fun hux =>
        not_three_missing_in_comp hloop hψ hxy hxu hyu (Or.inl hmx2) (Or.inr hmyβ) (Or.inr hmuβ)
          hreach_xy (abReach_symm hux)
      have hnot_uy : ¬ ABReach ends ψ γ₂ β u y := fun huy =>
        not_three_missing_in_comp hloop hψ hxy.symm hyu hxu (Or.inr hmyβ) (Or.inl hmx2) (Or.inr hmuβ)
          (abReach_symm hreach_xy) (abReach_symm huy)
      have hψ' := validCol_swapComp hψ γ₂ β u
      have hmx1' : Missing ends (swapComp ends ψ γ₂ β u) x γ₁ :=
        (missing_swapComp_of_not_reach hnot_ux).mpr hmx1
      have hmx2' : Missing ends (swapComp ends ψ γ₂ β u) x γ₂ :=
        (missing_swapComp_of_not_reach hnot_ux).mpr hmx2
      have hmyβ' : Missing ends (swapComp ends ψ γ₂ β u) y β :=
        (missing_swapComp_of_not_reach hnot_uy).mpr hmyβ
      have hmuγ₂' : Missing ends (swapComp ends ψ γ₂ β u) u γ₂ :=
        (missing_swapComp_at_reach_α (abReach_refl ends ψ γ₂ β u)).mpr hmuβ
      have hy1 : Incident ends f₁ y := by
        rw [mem_edgesBetween] at hf₁; rcases hf₁ with ⟨a, _⟩ | ⟨_, b⟩ <;> [exact Or.inl a; exact Or.inr b]
      have hu2 : Incident ends f₂ u := by
        rw [mem_edgesBetween] at hf₂; rcases hf₂ with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]
      have hf₁' : swapComp ends ψ γ₂ β u f₁ = some γ₁ :=
        (swapComp_eq_of_not_reach hy1 hnot_uy).trans hc₁
      have hf₂' : swapComp ends ψ γ₂ β u f₂ = some β :=
        swapComp_at_reach_α hu2 (abReach_refl ends ψ γ₂ β u) hc₂
      exact kierstead4_caseI hloop hcrit he₀ hf₁ hf₂ hxy hxz hxu hyz hyu hzu hdy
        hψ' hf₁' hmx1' hf₂' hmyβ' γ₂ hmuγ₂' (Or.inl hmx2')
    intro α hmuα hxyα
    rcases hxyα with hmxα | hmyα
    · have hy0 : Incident ends e₀ y := by
        rw [mem_edgesBetween] at he₀; rcases he₀ with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]
      have hu2 : Incident ends f₂ u := by
        rw [mem_edgesBetween] at hf₂; rcases hf₂ with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]
      obtain ⟨β, hmyβ⟩ := exists_missing_of_inc hφ hy0
      have hγ₂α : γ₂ ≠ α := fun h => hmuα f₂ hu2 (h ▸ hγ₂)
      have hγ₂β : γ₂ ≠ β := fun h => not_common_missing_pair hcrit he₀ hφ hmx₂ (h ▸ hmyβ)
      have hreach_xy : ABReach ends φ α β x y := abReach_of_missing hcrit he₀ hφ hmxα hmyβ
      have hnot_ux : ¬ ABReach ends φ α β u x := fun hux =>
        not_three_missing_in_comp hloop hφ hxy hxu hyu (Or.inl hmxα) (Or.inr hmyβ) (Or.inl hmuα)
          hreach_xy (abReach_symm hux)
      have hnot_uy : ¬ ABReach ends φ α β u y := fun huy =>
        not_three_missing_in_comp hloop hφ hxy.symm hyu hxu (Or.inr hmyβ) (Or.inl hmxα) (Or.inl hmuα)
          (abReach_symm hreach_xy) (abReach_symm huy)
      have hφ' := validCol_swapComp hφ α β u
      have hmx₁' : Missing ends (swapComp ends φ α β u) x γ₁ :=
        (missing_swapComp_of_not_reach hnot_ux).mpr hmx₁
      have hmx₂' : Missing ends (swapComp ends φ α β u) x γ₂ :=
        (missing_swapComp_of_not_reach hnot_ux).mpr hmx₂
      have hmyβ' : Missing ends (swapComp ends φ α β u) y β :=
        (missing_swapComp_of_not_reach hnot_uy).mpr hmyβ
      have hmuβ' : Missing ends (swapComp ends φ α β u) u β :=
        (missing_swapComp_at_reach_β (abReach_refl ends φ α β u)).mpr hmuα
      have hy1 : Incident ends f₁ y := by
        rw [mem_edgesBetween] at hf₁; rcases hf₁ with ⟨a, _⟩ | ⟨_, b⟩ <;> [exact Or.inl a; exact Or.inr b]
      have hf₁' : swapComp ends φ α β u f₁ = some γ₁ :=
        (swapComp_eq_of_not_reach hy1 hnot_uy).trans hγ₁
      have hf₂' : swapComp ends φ α β u f₂ = some γ₂ :=
        (swapComp_eq_of_other_color (by simp [hγ₂, hγ₂α]) (by simp [hγ₂, hγ₂β])).trans hγ₂
      exact hcaseIIA hφ' hf₁' hmx₁' hf₂' hmx₂' β hmuβ' hmyβ'
    · exact hcaseIIA hφ hγ₁ hmx₁ hγ₂ hmx₂ α hmuα hmyα
  · exact kierstead4_caseI hloop hcrit he₀ hf₁ hf₂ hxy hxz hxu hyz hyu hzu hdy
      hφ hγ₁ hmx₁ hγ₂ hmy₂

/-! ### 6. Corollary 2.4 -/

private theorem corollary_2_4 {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    {x y : Fin n} (hxy_m : 0 < mult ends x y) :
    ∃ Z : Finset (Fin n),
      Z.Nonempty ∧
      Z ⊆ (nbrs ends y).erase x ∧
      maxDegree ends + 1 - deg ends x ≤ (edgesTo ends y Z).card ∧
      maxDegree ends * Z.card + maxDegree ends + 2 ≤
        (∑ z ∈ Z, deg ends z) + deg ends x + deg ends y ∧
      (deg ends y < maxDegree ends →
        ∀ z ∈ Z, ∃ Ez : Finset (Fin m),
          Ez ⊆ incEdges ends z ∧
          2 * maxDegree ends + 2 - deg ends x - deg ends y ≤ Ez.card ∧
          ∀ e ∈ Ez, otherEnd ends e z ≠ x → otherEnd ends e z ≠ y →
            2 * maxDegree ends + 2 ≤ deg ends (otherEnd ends e z) + deg ends x + deg ends y) := by
  classical
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hxy_m
  have hxy : x ≠ y := by
    rw [mem_edgesBetween] at he₀; rcases he₀ with ⟨a, b⟩ | ⟨a, b⟩ <;>
      [exact fun h => hloop e₀ (a.trans (h.trans b.symm)); exact fun h => hloop e₀ (a.trans (h.symm.trans b.symm))]
  have hx0 : Incident ends e₀ x := by
    rw [mem_edgesBetween] at he₀; rcases he₀ with ⟨a, _⟩ | ⟨_, b⟩ <;> [exact Or.inl a; exact Or.inr b]
  have hy0 : Incident ends e₀ y := by
    rw [mem_edgesBetween] at he₀; rcases he₀ with ⟨_, b⟩ | ⟨a, _⟩ <;> [exact Or.inr b; exact Or.inl a]
  obtain ⟨φ, hφ⟩ := exists_validCol hcrit e₀
  let Fy : Finset (Fin m) :=
    (incEdges ends y).filter fun f => ∃ c, φ f = some c ∧ Missing ends φ x c
  let Z : Finset (Fin n) := Fy.image (fun f => otherEnd ends f y)
  have hFy_not_xy : ∀ f ∈ Fy, otherEnd ends f y ≠ x := by
    intro f hf ho
    obtain ⟨hfy, c, hfc, hmx⟩ := Finset.mem_filter.mp hf
    have hfx : Incident ends f x := ho ▸ incident_otherEnd (mem_incEdges.mp hfy)
    exact hmx f hfx hfc
  have hZ_sub : Z ⊆ (nbrs ends y).erase x := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hz
    have hfy := mem_incEdges.mp (Finset.mem_filter.mp hf).1
    refine Finset.mem_erase.mpr ⟨hFy_not_xy f hf, mem_nbrs.mpr ?_⟩
    exact Finset.card_pos.mpr ⟨f, (mem_edgesBetween_iff_incident_otherEnd hloop).mpr ⟨hfy, rfl⟩⟩
  have hFy_sub_edgesTo : Fy ⊆ edgesTo ends y Z := by
    intro f hf
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, Finset.mem_image_of_mem _ hf⟩
  have hFy_card : Fy.card = (missingSet ends φ x).card := by
    have hbij : missingSet ends φ x = Fy.attach.image
        (fun f => (φ f.val).get (by
          obtain ⟨_, c, hfc, _⟩ := Finset.mem_filter.mp f.property
          simp [hfc])) := by
      ext c
      simp only [mem_missingSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hmx
        have hnot_my : ¬ Missing ends φ y c := fun hmy =>
          not_common_missing_pair hcrit he₀ hφ hmx hmy
        unfold Missing at hnot_my; push Not at hnot_my
        obtain ⟨f, hfy, hfc⟩ := hnot_my
        have hfFy : f ∈ Fy := Finset.mem_filter.mpr ⟨mem_incEdges.mpr hfy, c, hfc, hmx⟩
        refine ⟨f, hfFy, ?_⟩
        apply Option.some.inj
        rw [Option.some_get, hfc]
      · rintro ⟨f, hfFy, rfl⟩
        obtain ⟨_, c', hfc', hmx'⟩ := Finset.mem_filter.mp hfFy
        have heq : (φ f).get (by simp [hfc']) = c' := by
          apply Option.some.inj; rw [Option.some_get, hfc']
        rwa [heq]
    let gFy : {f : Fin m // f ∈ Fy} → Fin (maxDegree ends) := fun f =>
      (φ f.val).get (by obtain ⟨_, c, hfc, _⟩ := Finset.mem_filter.mp f.property; simp [hfc])
    have hinj : Function.Injective gFy := by
      intro f₁ f₂ hEq
      apply Subtype.ext
      by_contra hne
      have h1 : φ f₁.val = some (gFy f₁) := (Option.some_get _).symm
      have h2 : φ f₂.val = some (gFy f₁) := by rw [hEq]; exact (Option.some_get _).symm
      exact hφ.2.2 f₁.val f₂.val y (gFy f₁) hne
        (mem_incEdges.mp (Finset.mem_filter.mp f₁.property).1)
        (mem_incEdges.mp (Finset.mem_filter.mp f₂.property).1) h1 h2
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hcard_x := card_missingSet_of_inc hφ hx0
  have hcard_y := card_missingSet_of_inc hφ hy0
  have hdx := deg_le_maxDegree ends x
  have hdy_le := deg_le_maxDegree ends y
  have hE_ge : maxDegree ends + 1 - deg ends x ≤ (edgesTo ends y Z).card := by
    have h1 := Finset.card_le_card hFy_sub_edgesTo
    omega
  have hZ_ne : Z.Nonempty := by
    have hpos : 0 < (edgesTo ends y Z).card := by omega
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    exact ⟨otherEnd ends f y, (Finset.mem_filter.mp hf).2⟩
  have hZ_spec : ∀ z ∈ Z, z ≠ x ∧ z ≠ y ∧
      ∃ f₁ γ₁, f₁ ∈ edgesBetween ends y z ∧ φ f₁ = some γ₁ ∧ Missing ends φ x γ₁ := by
    intro z hz
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hfy, γ₁, hγ₁, hmx₁⟩ := Finset.mem_filter.mp hf₁
    exact ⟨hFy_not_xy f₁ hf₁, otherEnd_ne hloop (mem_incEdges.mp hfy), f₁, γ₁,
      (mem_edgesBetween_iff_incident_otherEnd hloop).mpr ⟨mem_incEdges.mp hfy, rfl⟩, hγ₁, hmx₁⟩
  have hdisj_zx : ∀ z ∈ Z, Disjoint (missingSet ends φ z) (missingSet ends φ x) := by
    intro z hz
    obtain ⟨hzx, _, f₁, γ₁, hf₁, hγ₁, hmx₁⟩ := hZ_spec z hz
    rw [Finset.disjoint_left]
    intro β hmz hmx
    exact fan1_not_missing_xz hloop hcrit he₀ hf₁ hzx.symm hφ hγ₁ hmx₁
      (mem_missingSet.mp hmx) (mem_missingSet.mp hmz)
  have hdisj_zy : ∀ z ∈ Z, Disjoint (missingSet ends φ z) (missingSet ends φ y) := by
    intro z hz
    obtain ⟨hzx, _, f₁, γ₁, hf₁, hγ₁, hmx₁⟩ := hZ_spec z hz
    rw [Finset.disjoint_left]
    intro β hmz hmy
    exact fan1_not_missing_yz hloop hcrit he₀ hf₁ hzx.symm hφ hγ₁ hmx₁
      (mem_missingSet.mp hmy) (mem_missingSet.mp hmz)
  have hdisj_xy : Disjoint (missingSet ends φ x) (missingSet ends φ y) := by
    rw [Finset.disjoint_left]
    intro c hx hy
    exact not_common_missing_pair hcrit he₀ hφ (mem_missingSet.mp hx) (mem_missingSet.mp hy)
  have hdisj_zz : Set.PairwiseDisjoint (Z : Set (Fin n)) (fun z => missingSet ends φ z) := by
    intro z₁ hz₁ z₂ hz₂ hne
    dsimp only [Function.onFun]
    obtain ⟨hz₁x, _, f₁, γ₁, hf₁, hγ₁, hmx₁⟩ := hZ_spec z₁ hz₁
    obtain ⟨hz₂x, _, f₂, γ₂, hf₂, hγ₂, hmx₂⟩ := hZ_spec z₂ hz₂
    rw [Finset.disjoint_left]
    intro β hm1 hm2
    exact fan1_not_missing_z1z2 hloop hcrit he₀ hf₁ hf₂ hz₁x.symm hz₂x.symm hne hφ
      hγ₁ hmx₁ hγ₂ hmx₂ (mem_missingSet.mp hm1) (mem_missingSet.mp hm2)
  have hpart_b : maxDegree ends * Z.card + maxDegree ends + 2 ≤
      (∑ z ∈ Z, deg ends z) + deg ends x + deg ends y := by
    have hZ_union_card : (Z.biUnion (fun z => missingSet ends φ z)).card =
        ∑ z ∈ Z, (missingSet ends φ z).card := Finset.card_biUnion hdisj_zz
    have hdisj_Z_xy : Disjoint (Z.biUnion (fun z => missingSet ends φ z))
        (missingSet ends φ x ∪ missingSet ends φ y) := by
      rw [Finset.disjoint_biUnion_left]
      intro z hz
      exact Finset.disjoint_union_right.mpr ⟨hdisj_zx z hz, hdisj_zy z hz⟩
    have htot : (Z.biUnion (fun z => missingSet ends φ z) ∪
        (missingSet ends φ x ∪ missingSet ends φ y)).card ≤ maxDegree ends :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    rw [Finset.card_union_of_disjoint hdisj_Z_xy, Finset.card_union_of_disjoint hdisj_xy,
        hZ_union_card] at htot
    have hsum_z : (∑ z ∈ Z, (missingSet ends φ z).card) + (∑ z ∈ Z, deg ends z) =
        maxDegree ends * Z.card := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ z ∈ Z, (missingSet ends φ z).card + deg ends z = maxDegree ends := by
        intro z hz
        obtain ⟨hzx, hzy, _⟩ := hZ_spec z hz
        have hnot_inc : ¬ Incident ends e₀ z := by
          rw [mem_edgesBetween] at he₀
          rintro (h | h) <;> rcases he₀ with ⟨a, b⟩ | ⟨a, b⟩
          · exact hzx (h.symm.trans a)
          · exact hzy (h.symm.trans a)
          · exact hzy (h.symm.trans b)
          · exact hzx (h.symm.trans b)
        exact card_missingSet_of_not_inc hφ hnot_inc
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  refine ⟨Z, hZ_ne, hZ_sub, hE_ge, hpart_b, ?_⟩
  intro hdy_lt z hz
  obtain ⟨hzx, hzy, f₁, γ₁, hf₁, hγ₁, hmx₁⟩ := hZ_spec z hz
  let Mxy := missingSet ends φ x ∪ missingSet ends φ y
  let Ez : Finset (Fin m) :=
    (incEdges ends z).filter fun e => ∃ c ∈ Mxy, φ e = some c
  have hEz_sub : Ez ⊆ incEdges ends z := Finset.filter_subset _ _
  have hEz_card : Ez.card = Mxy.card := by
    have hbij : Mxy = Ez.attach.image (fun e => (φ e.val).get (by
        obtain ⟨_, c, _, hce⟩ := Finset.mem_filter.mp e.property; simp [hce])) := by
      ext c
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hcM
        have hnot_mz : ¬ Missing ends φ z c := by
          intro hmz
          rcases Finset.mem_union.mp hcM with hcx | hcy
          · exact Finset.disjoint_left.mp (hdisj_zx z hz) (mem_missingSet.mpr hmz) hcx
          · exact Finset.disjoint_left.mp (hdisj_zy z hz) (mem_missingSet.mpr hmz) hcy
        unfold Missing at hnot_mz; push Not at hnot_mz
        obtain ⟨e, hez, hce⟩ := hnot_mz
        have heEz : e ∈ Ez := Finset.mem_filter.mpr ⟨mem_incEdges.mpr hez, c, hcM, hce⟩
        refine ⟨e, heEz, ?_⟩
        apply Option.some.inj; rw [Option.some_get, hce]
      · rintro ⟨e, heEz, rfl⟩
        obtain ⟨_, c', hc'M, hce'⟩ := Finset.mem_filter.mp heEz
        have heq : (φ e).get (by simp [hce']) = c' := by
          apply Option.some.inj; rw [Option.some_get, hce']
        rwa [heq]
    let gEz : {e : Fin m // e ∈ Ez} → Fin (maxDegree ends) := fun e =>
      (φ e.val).get (by obtain ⟨_, c, _, hce⟩ := Finset.mem_filter.mp e.property; simp [hce])
    have hinj : Function.Injective gEz := by
      intro e₁ e₂ hEq
      apply Subtype.ext
      by_contra hne
      have h1 : φ e₁.val = some (gEz e₁) := (Option.some_get _).symm
      have h2 : φ e₂.val = some (gEz e₁) := by rw [hEq]; exact (Option.some_get _).symm
      exact hφ.2.2 e₁.val e₂.val z (gEz e₁) hne
        (mem_incEdges.mp (Finset.mem_filter.mp e₁.property).1)
        (mem_incEdges.mp (Finset.mem_filter.mp e₂.property).1) h1 h2
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hMxy_card : Mxy.card + deg ends x + deg ends y = 2 * maxDegree ends + 2 := by
    rw [Finset.card_union_of_disjoint hdisj_xy]; omega
  refine ⟨Ez, hEz_sub, by omega, ?_⟩
  intro f₂ hf₂ hux huy
  obtain ⟨hf₂_inc, γ₂, hγ₂M, hγ₂⟩ := Finset.mem_filter.mp hf₂
  let u := otherEnd ends f₂ z
  have huz : u ≠ z := otherEnd_ne hloop (mem_incEdges.mp hf₂_inc)
  have hf₂_eb : f₂ ∈ edgesBetween ends z u :=
    (mem_edgesBetween_iff_incident_otherEnd hloop).mpr ⟨mem_incEdges.mp hf₂_inc, rfl⟩
  have hxy₂ : Missing ends φ x γ₂ ∨ Missing ends φ y γ₂ := by
    rcases Finset.mem_union.mp hγ₂M with h | h
    · exact Or.inl (mem_missingSet.mp h)
    · exact Or.inr (mem_missingSet.mp h)
  have hk4 := kierstead4_of_deg_y_lt hloop hcrit he₀ hf₁ hf₂_eb
    hxy hzx.symm hux.symm hzy.symm huy.symm huz.symm hdy_lt hφ hγ₁ hmx₁ hγ₂ hxy₂
  have hdisj_u : Disjoint (missingSet ends φ u) Mxy := by
    rw [Finset.disjoint_left]
    intro c hmu hcM
    rcases Finset.mem_union.mp hcM with hcx | hcy
    · exact hk4 c (mem_missingSet.mp hmu) (Or.inl (mem_missingSet.mp hcx))
    · exact hk4 c (mem_missingSet.mp hmu) (Or.inr (mem_missingSet.mp hcy))
  have hu_not_inc : ¬ Incident ends e₀ u := by
    rw [mem_edgesBetween] at he₀
    rintro (h | h) <;> rcases he₀ with ⟨a, b⟩ | ⟨a, b⟩
    · exact hux (h.symm.trans a)
    · exact huy (h.symm.trans a)
    · exact huy (h.symm.trans b)
    · exact hux (h.symm.trans b)
  have hcard_u := card_missingSet_of_not_inc hφ hu_not_inc
  have htot_u : (missingSet ends φ u ∪ Mxy).card ≤ maxDegree ends :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [Finset.card_union_of_disjoint hdisj_u] at htot_u
  change 2 * maxDegree ends + 2 ≤ deg ends u + deg ends x + deg ends y
  omega


/-! ### 7. Discharging framework and structural corollaries of Corollary 2.4 -/

private def qVal (Δ : ℕ) : ℚ := (2 * (Δ : ℚ) + 2) / 3

private def updateCharge {n : ℕ} (M : Fin n → ℚ) (send : Fin n → Fin n → ℚ) (x : Fin n) : ℚ :=
  M x + (∑ y : Fin n, send y x) - (∑ y : Fin n, send x y)

private lemma sum_updateCharge {n : ℕ} (M : Fin n → ℚ) (send : Fin n → Fin n → ℚ) :
    ∑ x : Fin n, updateCharge M send x = ∑ x : Fin n, M x := by
  simp only [updateCharge, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := send)]
  ring

private lemma final_bound_of_charges {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2)
    (M' : Fin n → ℚ)
    (hcons : ∑ v : Fin n, M' v = ∑ v : Fin n, (deg ends v : ℚ))
    (hge : ∀ v : Fin n, qVal (maxDegree ends) ≤ M' v) :
    (2 * maxDegree ends + 2) * n ≤ 6 * m := by
  have h1 : (n : ℚ) * qVal (maxDegree ends) ≤ ∑ v : Fin n, M' v := by
    have hsum : (∑ _v : Fin n, qVal (maxDegree ends)) ≤ ∑ v : Fin n, M' v :=
      Finset.sum_le_sum fun v _ => hge v
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  have h2 : ∑ v : Fin n, (deg ends v : ℚ) = (2 * m : ℚ) := by
    have := sum_deg_eq_two_mul hloop
    exact_mod_cast this
  rw [hcons, h2, qVal] at h1
  have h3 : ((2 * (maxDegree ends : ℚ) + 2) * (n : ℚ)) ≤ 6 * (m : ℚ) := by linarith
  exact_mod_cast h3

private lemma exists_min_deg_nbr {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends) (x : Fin n) :
    ∃ y ∈ nbrs ends x, ∀ z ∈ nbrs ends x, deg ends y ≤ deg ends z := by
  have hne : (nbrs ends x).Nonempty := by
    have hdeg : 0 < deg ends x := by have := deg_ge_two hloop hcrit x; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hdeg
    refine ⟨otherEnd ends e x, mem_nbrs.mpr ?_⟩
    exact Finset.card_pos.mpr ⟨e, (mem_edgesBetween_iff_incident_otherEnd hloop).mpr
      ⟨mem_incEdges.mp he, rfl⟩⟩
  exact Finset.exists_min_image (nbrs ends x) (deg ends) hne

private lemma deg_all_eq_max_of_sum_ge {n m : ℕ} {ends : Ends n m} {Z : Finset (Fin n)}
    (hsum : maxDegree ends * Z.card ≤ ∑ z ∈ Z, deg ends z) :
    ∀ z ∈ Z, deg ends z = maxDegree ends := by
  intro z hz
  have hle : deg ends z ≤ maxDegree ends := deg_le_maxDegree ends z
  by_contra hne
  have hlt : deg ends z < maxDegree ends := by omega
  have hrest : ∑ w ∈ Z.erase z, deg ends w ≤ ∑ _w ∈ Z.erase z, maxDegree ends :=
    Finset.sum_le_sum fun w _ => deg_le_maxDegree ends w
  have hcard : (Z.erase z).card + 1 = Z.card := Finset.card_erase_add_one hz
  have htot := Finset.add_sum_erase Z (deg ends) hz
  simp only [Finset.sum_const, smul_eq_mul] at hrest
  have : deg ends z + (Z.erase z).card * maxDegree ends < maxDegree ends * Z.card := by
    nlinarith
  omega

private lemma tight_edge_structure {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    {x y : Fin n} (hxy : 0 < mult ends x y)
    (hsum : deg ends x + deg ends y = maxDegree ends + 2) :
    mult ends x y = 1 ∧
    (∀ z ∈ (nbrs ends y).erase x, deg ends z = maxDegree ends) ∧
    (∀ z ∈ (nbrs ends x).erase y, deg ends z = maxDegree ends) ∧
    ((nbrs ends x).erase y).Nonempty ∧
    ((nbrs ends y).erase x).Nonempty ∧
    (deg ends x < maxDegree ends →
      ∀ z ∈ (nbrs ends x).erase y, ∀ u ∈ nbrs ends z, u ≠ x → u ≠ y →
        deg ends u = maxDegree ends) := by
  have hcrit_xy := crit_deg_sum hloop hcrit hxy
  have hmult1 : mult ends x y = 1 := by omega
  have hmult1' : mult ends y x = 1 := by rw [mult_comm]; exact hmult1
  -- Apply Corollary 2.4 to (x, y) to characterize nbrs y \ {x}
  obtain ⟨Zy, _, hZy_sub, hEy_ge, hZy_sum, _⟩ := corollary_2_4 hloop hcrit hxy
  have hEy_le : (edgesTo ends y Zy).card ≤ deg ends y - mult ends y x := by
    have hdisj : Disjoint (edgesTo ends y Zy) (edgesBetween ends y x) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := ((mem_edgesBetween_iff_incident_otherEnd hloop).mp h2).2
      rw [h2'] at h1'
      exact (Finset.mem_erase.mp (hZy_sub h1')).1 rfl
    have hsub : edgesTo ends y Zy ∪ edgesBetween ends y x ⊆ incEdges ends y := by
      intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · exact (Finset.mem_filter.mp h1).1
      · exact mem_incEdges.mpr ((mem_edgesBetween_iff_incident_otherEnd hloop).mp h2).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hcard
    change (edgesTo ends y Zy).card + mult ends y x ≤ deg ends y at hcard
    omega
  have hZy_eq : Zy = (nbrs ends y).erase x := by
    apply Finset.eq_of_subset_of_card_le hZy_sub
    by_contra hlt
    push Not at hlt
    have hssub : Zy ⊂ (nbrs ends y).erase x := Finset.ssubset_iff_subset_ne.mpr ⟨hZy_sub,
      fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩
    obtain ⟨w, hw_in, hw_not⟩ := Finset.exists_of_ssubset hssub
    have hmw : 0 < mult ends y w := mem_nbrs.mp (Finset.mem_erase.mp hw_in).2
    have hsum_er : ∑ u ∈ (nbrs ends y).erase x, mult ends y u = deg ends y - 1 := by
      have hx_in : x ∈ nbrs ends y := mem_nbrs.mpr (by omega)
      have htot := Finset.add_sum_erase (nbrs ends y) (mult ends y) hx_in
      rw [← deg_eq_sum_mult_nbrs hloop y] at htot
      omega
    have hle_sum : (edgesTo ends y Zy).card + mult ends y w ≤
        ∑ u ∈ (nbrs ends y).erase x, mult ends y u := by
      rw [card_edgesTo_eq_sum_mult hloop y Zy]
      have hsub_ins : insert w Zy ⊆ (nbrs ends y).erase x :=
        Finset.insert_subset hw_in hZy_sub
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => mult ends y u) hsub_ins (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert hw_not] at h1
      omega
    omega
  have hZy_max : ∀ z ∈ (nbrs ends y).erase x, deg ends z = maxDegree ends := by
    rw [← hZy_eq]
    exact deg_all_eq_max_of_sum_ge (by omega)
  -- Apply Corollary 2.4 to (y, x) to characterize nbrs x \ {y} and their neighbors
  obtain ⟨Zx, hZx_ne, hZx_sub, hEx_ge, hZx_sum, hZx_a⟩ :=
    corollary_2_4 hloop hcrit (by rw [mult_comm]; exact hxy)
  have hZx_eq : Zx = (nbrs ends x).erase y := by
    apply Finset.eq_of_subset_of_card_le hZx_sub
    by_contra hlt
    push Not at hlt
    have hssub : Zx ⊂ (nbrs ends x).erase y := Finset.ssubset_iff_subset_ne.mpr ⟨hZx_sub,
      fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt⟩
    obtain ⟨w, hw_in, hw_not⟩ := Finset.exists_of_ssubset hssub
    have hmw : 0 < mult ends x w := mem_nbrs.mp (Finset.mem_erase.mp hw_in).2
    have hsum_er : ∑ u ∈ (nbrs ends x).erase y, mult ends x u = deg ends x - 1 := by
      have hy_in : y ∈ nbrs ends x := mem_nbrs.mpr hxy
      have htot := Finset.add_sum_erase (nbrs ends x) (mult ends x) hy_in
      rw [← deg_eq_sum_mult_nbrs hloop x] at htot
      omega
    have hle_sum : (edgesTo ends x Zx).card + mult ends x w ≤
        ∑ u ∈ (nbrs ends x).erase y, mult ends x u := by
      rw [card_edgesTo_eq_sum_mult hloop x Zx]
      have hsub_ins : insert w Zx ⊆ (nbrs ends x).erase y :=
        Finset.insert_subset hw_in hZx_sub
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => mult ends x u) hsub_ins (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_insert hw_not] at h1
      omega
    omega
  have hZx_max : ∀ z ∈ (nbrs ends x).erase y, deg ends z = maxDegree ends := by
    rw [← hZx_eq]
    exact deg_all_eq_max_of_sum_ge (by omega)
  have hZy_ne : ((nbrs ends y).erase x).Nonempty := by
    have hdy2 := deg_ge_two hloop hcrit y
    have hpos : 0 < ∑ u ∈ (nbrs ends y).erase x, mult ends y u := by
      have hx_in : x ∈ nbrs ends y := mem_nbrs.mpr (by omega)
      have htot := Finset.add_sum_erase (nbrs ends y) (mult ends y) hx_in
      rw [← deg_eq_sum_mult_nbrs hloop y] at htot
      omega
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpos
  refine ⟨hmult1, hZy_max, hZx_max, hZx_eq ▸ hZx_ne, hZy_ne, ?_⟩
  intro hdx_lt z hz u hu hux huy
  have hz_in : z ∈ Zx := hZx_eq.symm ▸ hz
  obtain ⟨Ez, hEz_sub, hEz_card, hEz_deg⟩ := hZx_a hdx_lt z hz_in
  have hdz : deg ends z = maxDegree ends := hZx_max z hz
  have hEz_eq : Ez = incEdges ends z :=
    Finset.eq_of_subset_of_card_le hEz_sub (by change deg ends z ≤ Ez.card; omega)
  obtain ⟨e, he⟩ := Finset.card_pos.mp (mem_nbrs.mp hu)
  have he_inc : e ∈ incEdges ends z :=
    mem_incEdges.mpr ((mem_edgesBetween_iff_incident_otherEnd hloop).mp he).1
  have ho : otherEnd ends e z = u :=
    ((mem_edgesBetween_iff_incident_otherEnd hloop).mp he).2
  have hdu := hEz_deg e (hEz_eq.symm ▸ he_inc) (ho.symm ▸ huy) (ho.symm ▸ hux)
  rw [ho] at hdu
  have hle := deg_le_maxDegree ends u
  omega

private lemma kierstead_deg_of_mem_Z {n m : ℕ} {ends : Ends n m} {x z : Fin n}
    {Z : Finset (Fin n)}
    (hsum : maxDegree ends * Z.card + maxDegree ends + 2 ≤
      (∑ u ∈ Z, deg ends u) + deg ends x + deg ends z)
    {u : Fin n} (hu : u ∈ Z) :
    2 * maxDegree ends + 2 ≤ deg ends u + deg ends x + deg ends z := by
  have hrest : ∑ w ∈ Z.erase u, deg ends w ≤ ∑ _w ∈ Z.erase u, maxDegree ends :=
    Finset.sum_le_sum fun w _ => deg_le_maxDegree ends w
  have hcard : (Z.erase u).card + 1 = Z.card := Finset.card_erase_add_one hu
  have htot := Finset.add_sum_erase Z (deg ends) hu
  simp only [Finset.sum_const, smul_eq_mul] at hrest
  nlinarith

private def lowEdges {n m : ℕ} (ends : Ends n m) (P : Fin n → Prop) (v : Fin n) : Finset (Fin m) := by
  classical
  exact (incEdges ends v).filter fun e => P (otherEnd ends e v)

private lemma mem_lowEdges {n m : ℕ} {ends : Ends n m} {P : Fin n → Prop} {v : Fin n} {e : Fin m} :
    e ∈ lowEdges ends P v ↔ e ∈ incEdges ends v ∧ P (otherEnd ends e v) := by
  classical
  simp [lowEdges]

private lemma lowEdges_subset_incEdges {n m : ℕ} (ends : Ends n m) (P : Fin n → Prop) (v : Fin n) :
    lowEdges ends P v ⊆ incEdges ends v :=
  fun _ he => (mem_lowEdges.mp he).1

private lemma lowEdges_card_eq_sum {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (P : Fin n → Prop) [DecidablePred P] (v : Fin n) :
    (lowEdges ends P v).card = ∑ u ∈ (Finset.univ.filter fun u => P u), mult ends v u := by
  classical
  rw [← card_edgesTo_eq_sum_mult hloop v (Finset.univ.filter fun u => P u)]
  congr 1
  ext e
  simp [mem_lowEdges, edgesTo]

private lemma lowEdges_card_le_deg {n m : ℕ} (ends : Ends n m) (P : Fin n → Prop) (v : Fin n) :
    (lowEdges ends P v).card ≤ deg ends v :=
  Finset.card_le_card (lowEdges_subset_incEdges ends P v)

private lemma mult_le_lowEdges_card {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (P : Fin n → Prop) {v x : Fin n} (hx : P x) :
    mult ends v x ≤ (lowEdges ends P v).card := by
  classical
  rw [lowEdges_card_eq_sum hloop P v]
  exact Finset.single_le_sum (f := fun u => mult ends v u) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

private lemma lowEdges_card_le_of_adj {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    (P : Fin n → Prop) {x z : Fin n} (hxz : 0 < mult ends x z)
    (hP : ∀ u ∈ (nbrs ends z).erase x,
      2 * maxDegree ends + 2 ≤ deg ends u + deg ends x + deg ends z → ¬ P u) :
    (lowEdges ends P z).card + (maxDegree ends + 1 - deg ends x) ≤ deg ends z := by
  obtain ⟨Z, _, hZ_sub, hE_ge, hZ_sum, _⟩ := corollary_2_4 hloop hcrit hxz
  have hdisj : Disjoint (lowEdges ends P z) (edgesTo ends z Z) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    have hPu : P (otherEnd ends e z) := (mem_lowEdges.mp h1).2
    have huZ : otherEnd ends e z ∈ Z := (Finset.mem_filter.mp h2).2
    exact hP _ (hZ_sub huZ) (kierstead_deg_of_mem_Z hZ_sum huZ) hPu
  have hsub : lowEdges ends P z ∪ edgesTo ends z Z ⊆ incEdges ends z :=
    Finset.union_subset (lowEdges_subset_incEdges ends P z) (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  change (lowEdges ends P z).card + (edgesTo ends z Z).card ≤ deg ends z at hcard
  omega

/-! ### 8. Discharging for `Δ ∈ {3, 4, 5, 6, 8}` (Uniform Rule) -/

private def isLowUnif {n m : ℕ} (ends : Ends n m) (v : Fin n) : Prop :=
  (deg ends v : ℚ) < qVal (maxDegree ends)

private def mLowUnif {n m : ℕ} (ends : Ends n m) (v : Fin n) : ℕ :=
  (lowEdges ends (isLowUnif ends) v).card

private def sendUnif {n m : ℕ} (ends : Ends n m) (y x : Fin n) : ℚ := by
  classical
  exact if qVal (maxDegree ends) < (deg ends y : ℚ) ∧ isLowUnif ends x ∧ 0 < mLowUnif ends y then
    (mult ends y x : ℚ) * ((deg ends y : ℚ) - qVal (maxDegree ends)) / (mLowUnif ends y : ℚ)
  else 0

private lemma sendUnif_nonneg {n m : ℕ} (ends : Ends n m) (y x : Fin n) :
    0 ≤ sendUnif ends y x := by
  classical
  unfold sendUnif
  split_ifs with h
  · have : 0 ≤ (deg ends y : ℚ) - qVal (maxDegree ends) := by linarith [h.1]
    positivity
  · exact le_rfl

private lemma sendUnif_eq_zero_of_low {n m : ℕ} (ends : Ends n m) {x : Fin n}
    (hx : isLowUnif ends x) (y : Fin n) : sendUnif ends x y = 0 := by
  classical
  unfold sendUnif
  split_ifs with h
  · exfalso; unfold isLowUnif at hx; linarith [h.1]
  · rfl

private lemma sum_sendUnif_out {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (y : Fin n) :
    ∑ x : Fin n, sendUnif ends y x =
      if qVal (maxDegree ends) < (deg ends y : ℚ) ∧ 0 < mLowUnif ends y then
        (deg ends y : ℚ) - qVal (maxDegree ends)
      else 0 := by
  classical
  by_cases hy : qVal (maxDegree ends) < (deg ends y : ℚ) ∧ 0 < mLowUnif ends y
  · rw [if_pos hy]
    have hsum : ∑ x : Fin n, sendUnif ends y x =
        ∑ x ∈ Finset.univ.filter (fun x => isLowUnif ends x),
          (mult ends y x : ℚ) * ((deg ends y : ℚ) - qVal (maxDegree ends)) / (mLowUnif ends y : ℚ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => isLowUnif ends x)]
      have hzero : ∑ x ∈ Finset.univ.filter (fun x => ¬ isLowUnif ends x), sendUnif ends y x = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hnx : ¬ isLowUnif ends x := (Finset.mem_filter.mp hx).2
        simp [sendUnif, hnx]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro x hx
      have hx' : isLowUnif ends x := (Finset.mem_filter.mp hx).2
      simp [sendUnif, hy.1, hy.2, hx']
    rw [hsum]
    have hpull : (∑ x ∈ Finset.univ.filter (fun x => isLowUnif ends x),
        (mult ends y x : ℚ) * ((deg ends y : ℚ) - qVal (maxDegree ends)) / (mLowUnif ends y : ℚ)) =
        (∑ x ∈ Finset.univ.filter (fun x => isLowUnif ends x), (mult ends y x : ℚ)) *
          ((deg ends y : ℚ) - qVal (maxDegree ends)) / (mLowUnif ends y : ℚ) := by
      rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [hpull]
    have hm : (∑ x ∈ Finset.univ.filter (fun x => isLowUnif ends x), (mult ends y x : ℚ)) =
        (mLowUnif ends y : ℚ) := by
      have := lowEdges_card_eq_sum hloop (isLowUnif ends) y
      unfold mLowUnif
      exact_mod_cast this.symm
    rw [hm]
    have hpos : (mLowUnif ends y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy.2)
    field_simp
  · rw [if_neg hy]
    apply Finset.sum_eq_zero
    intro x _
    unfold sendUnif
    split_ifs with h
    · exfalso; exact hy ⟨h.1, h.2.2⟩
    · rfl

private lemma updateCharge_unif_ge_of_not_low {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {y : Fin n} (hy : ¬ isLowUnif ends y) :
    qVal (maxDegree ends) ≤ updateCharge (fun v => (deg ends v : ℚ)) (sendUnif ends) y := by
  unfold updateCharge
  rw [sum_sendUnif_out hloop y]
  have hin : 0 ≤ ∑ x : Fin n, sendUnif ends x y :=
    Finset.sum_nonneg fun x _ => sendUnif_nonneg ends x y
  unfold isLowUnif at hy; push Not at hy
  split_ifs <;> linarith

private lemma sendUnif_ge_of_mLow_le {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {x z : Fin n}
    (hx : isLowUnif ends x) (hxz : 0 < mult ends x z)
    (hz : qVal (maxDegree ends) < (deg ends z : ℚ))
    {B : ℕ} (_hB_pos : 0 < B) (hB : mLowUnif ends z ≤ B) :
    (mult ends x z : ℚ) * ((deg ends z : ℚ) - qVal (maxDegree ends)) / (B : ℚ) ≤
      sendUnif ends z x := by
  classical
  have hm_ge : mult ends z x ≤ mLowUnif ends z :=
    mult_le_lowEdges_card hloop (isLowUnif ends) hx
  have hm_pos : 0 < mLowUnif ends z := by rw [mult_comm] at hxz; omega
  unfold sendUnif
  rw [if_pos ⟨hz, hx, hm_pos⟩, mult_comm ends z x]
  have hnum : 0 ≤ (mult ends x z : ℚ) * ((deg ends z : ℚ) - qVal (maxDegree ends)) := by
    have : 0 ≤ (deg ends z : ℚ) - qVal (maxDegree ends) := by linarith
    positivity
  have hm_q : (0 : ℚ) < (mLowUnif ends z : ℚ) := Nat.cast_pos.mpr hm_pos
  have hle_q : (mLowUnif ends z : ℚ) ≤ (B : ℚ) := Nat.cast_le.mpr hB
  exact div_le_div_of_nonneg_left hnum hm_q hle_q

private lemma sendUnif_eq_full_of_unique {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {x z : Fin n}
    (hx : isLowUnif ends x) (hxz : 0 < mult ends x z)
    (hz : qVal (maxDegree ends) < (deg ends z : ℚ))
    (huniq : ∀ u ∈ nbrs ends z, isLowUnif ends u → u = x) :
    sendUnif ends z x = (deg ends z : ℚ) - qVal (maxDegree ends) := by
  classical
  have hm_eq : mLowUnif ends z = mult ends z x := by
    unfold mLowUnif
    rw [lowEdges_card_eq_sum hloop (isLowUnif ends) z]
    have hx_in : x ∈ Finset.univ.filter (fun u => isLowUnif ends u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    rw [← Finset.add_sum_erase _ (fun u => mult ends z u) hx_in]
    have hrest : ∑ u ∈ (Finset.univ.filter (fun u => isLowUnif ends u)).erase x, mult ends z u = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hne : u ≠ x := (Finset.mem_erase.mp hu).1
      have hlu : isLowUnif ends u := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
      by_contra hnz
      exact hne (huniq u (mem_nbrs.mpr (Nat.pos_of_ne_zero hnz)) hlu)
    omega
  have hm_pos : 0 < mLowUnif ends z := by rw [hm_eq, mult_comm]; exact hxz
  unfold sendUnif
  rw [if_pos ⟨hz, hx, hm_pos⟩, hm_eq]
  have hne : (mult ends z x : ℚ) ≠ 0 := by
    rw [mult_comm]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hxz)
  field_simp

private lemma claim_4_1_unif {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    (hΔ3 : 3 ≤ maxDegree ends) {x y : Fin n} (hxy : 0 < mult ends x y)
    (hsum : deg ends x + deg ends y = maxDegree ends + 2)
    (hxy_le : deg ends x ≤ deg ends y) (hy_ge : qVal (maxDegree ends) ≤ (deg ends y : ℚ)) :
    qVal (maxDegree ends) ≤ updateCharge (fun v => (deg ends v : ℚ)) (sendUnif ends) x := by
  have hq : qVal (maxDegree ends) = (2 * (maxDegree ends : ℚ) + 2) / 3 := rfl
  have hdx_lt : deg ends x < maxDegree ends := by omega
  have hx_low : isLowUnif ends x := by
    unfold isLowUnif; rw [hq]
    have h1 : (deg ends x : ℚ) + (deg ends y : ℚ) = (maxDegree ends : ℚ) + 2 := by exact_mod_cast hsum
    have h2 : (3 : ℚ) ≤ (maxDegree ends : ℚ) := by exact_mod_cast hΔ3
    linarith
  have hy_not_low : ¬ isLowUnif ends y := by unfold isLowUnif; linarith
  obtain ⟨hmult1, hZy_max, hZx_max, hZx_ne, _, hZx_nbrs⟩ :=
    tight_edge_structure hloop hcrit hxy hsum
  obtain ⟨z, hz⟩ := hZx_ne
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hxz : 0 < mult ends x z := mem_nbrs.mp (Finset.mem_erase.mp hz).2
  have hdz : deg ends z = maxDegree ends := hZx_max z hz
  have hΔ_gt_q : qVal (maxDegree ends) < (maxDegree ends : ℚ) := by
    rw [hq]
    have : (3 : ℚ) ≤ (maxDegree ends : ℚ) := by exact_mod_cast hΔ3
    linarith
  have hz_send : sendUnif ends z x = (maxDegree ends : ℚ) - qVal (maxDegree ends) := by
    have h := sendUnif_eq_full_of_unique hloop hx_low hxz (by rw [hdz]; exact hΔ_gt_q) (by
      intro u hu hlu
      by_contra hux
      by_cases huy : u = y
      · exact hy_not_low (huy ▸ hlu)
      · have hdu := hZx_nbrs hdx_lt z hz u hu hux huy
        unfold isLowUnif at hlu
        rw [hdu] at hlu
        linarith)
    rwa [hdz] at h
  have hy_send : (deg ends y : ℚ) - qVal (maxDegree ends) ≤ sendUnif ends y x := by
    by_cases hy_gt : qVal (maxDegree ends) < (deg ends y : ℚ)
    · have h := sendUnif_eq_full_of_unique hloop hx_low hxy hy_gt (by
        intro u hu hlu
        by_contra hux
        have hdu := hZy_max u (Finset.mem_erase.mpr ⟨hux, hu⟩)
        unfold isLowUnif at hlu; rw [hdu] at hlu; linarith)
      linarith
    · have : sendUnif ends y x ≥ 0 := sendUnif_nonneg ends y x
      linarith
  have hupd : updateCharge (fun v => (deg ends v : ℚ)) (sendUnif ends) x =
      (deg ends x : ℚ) + ∑ w : Fin n, sendUnif ends w x := by
    unfold updateCharge
    have h0 : ∑ w : Fin n, sendUnif ends x w = 0 :=
      Finset.sum_eq_zero fun w _ => sendUnif_eq_zero_of_low ends hx_low w
    linarith
  have hpair : sendUnif ends y x + sendUnif ends z x ≤ ∑ w : Fin n, sendUnif ends w x := by
    have hsub : ({y, z} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => sendUnif_nonneg ends w x)
    rw [Finset.sum_pair hzy.symm] at h1
    exact h1
  have hsum_q : (deg ends x : ℚ) + (deg ends y : ℚ) = (maxDegree ends : ℚ) + 2 := by
    exact_mod_cast hsum
  linarith

private lemma unif_deg2_ge {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    (hΔ3 : 3 ≤ maxDegree ends) {x : Fin n} (hdx : deg ends x = 2) :
    qVal (maxDegree ends) ≤ updateCharge (fun v => (deg ends v : ℚ)) (sendUnif ends) x := by
  obtain ⟨y, hy, _⟩ := exists_min_deg_nbr hloop hcrit x
  have hxy : 0 < mult ends x y := mem_nbrs.mp hy
  have hcrit_xy := crit_deg_sum hloop hcrit hxy
  have hdy_le := deg_le_maxDegree ends y
  have hdy : deg ends y = maxDegree ends := by omega
  have hq : qVal (maxDegree ends) ≤ (deg ends y : ℚ) := by
    rw [hdy, qVal]
    have : (3 : ℚ) ≤ (maxDegree ends : ℚ) := by exact_mod_cast hΔ3
    linarith
  exact claim_4_1_unif hloop hcrit hΔ3 hxy (by omega) (by omega) hq

private lemma unif_deg3_ge_of_ge5 {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    (hΔ5 : 5 ≤ maxDegree ends) (hΔ8 : maxDegree ends ≤ 8)
    {x : Fin n} (hdx : deg ends x = 3) :
    qVal (maxDegree ends) ≤ updateCharge (fun v => (deg ends v : ℚ)) (sendUnif ends) x := by
  have hq : qVal (maxDegree ends) = (2 * (maxDegree ends : ℚ) + 2) / 3 := rfl
  have hx_low : isLowUnif ends x := by
    unfold isLowUnif; rw [hdx, hq]
    have : (5 : ℚ) ≤ (maxDegree ends : ℚ) := by exact_mod_cast hΔ5
    linarith
  obtain ⟨y, hy, hy_min⟩ := exists_min_deg_nbr hloop hcrit x
  have hxy : 0 < mult ends x y := mem_nbrs.mp hy
  have hcrit_xy := crit_deg_sum hloop hcrit hxy
  have hdy_le := deg_le_maxDegree ends y
  have hdy_ge : maxDegree ends - 1 ≤ deg ends y := by omega
  by_cases hdy_eq : deg ends y = maxDegree ends - 1
  · have hy_ge_q : qVal (maxDegree ends) ≤ (deg ends y : ℚ) := by
      rw [hq]
      have h1 : (deg ends y : ℚ) = (maxDegree ends : ℚ) - 1 := by
        have : deg ends y + 1 = maxDegree ends := by omega
        have : (deg ends y : ℚ) + 1 = (maxDegree ends : ℚ) := by exact_mod_cast this
        linarith
      have h2 : (5 : ℚ) ≤ (maxDegree ends : ℚ) := by exact_mod_cast hΔ5
      linarith
    exact claim_4_1_unif hloop hcrit (by omega) hxy (by omega) (by omega) hy_ge_q
  · have hdy : deg ends y = maxDegree ends := by omega
    have hall : ∀ z ∈ nbrs ends x, deg ends z = maxDegree ends := by
      intro z hz
      have h1 := hy_min z hz
      have h2 := deg_le_maxDegree ends z
      omega
    have hΔ_gt_q : qVal (maxDegree ends) < (maxDegree ends : ℚ) := by
      rw [hq]
      have : (5 : ℚ) ≤ (maxDegree ends : ℚ) := by exact_mod_cast hΔ5
      linarith
    have hsend_z : ∀ z ∈ nbrs ends x,
        (mult ends x z : ℚ) * ((maxDegree ends : ℚ) - qVal (maxDegree ends)) / 2 ≤
          sendUnif ends z x := by
      intro z hz
      have hxz : 0 < mult ends x z := mem_nbrs.mp hz
      have hdz : deg ends z = maxDegree ends := hall z hz
      have hm2 : mLowUnif ends z ≤ 2 := by
        have hb := lowEdges_card_le_of_adj hloop hcrit (isLowUnif ends) hxz (by
          intro u _ hdu hlu
          unfold isLowUnif at hlu; rw [hq] at hlu
          have h1 : (2 * (maxDegree ends : ℚ) + 2) ≤ (deg ends u : ℚ) + (deg ends x : ℚ) + (deg ends z : ℚ) := by
            exact_mod_cast hdu
          have h2 : (deg ends x : ℚ) = 3 := by exact_mod_cast hdx
          have h3 : (deg ends z : ℚ) = (maxDegree ends : ℚ) := by exact_mod_cast hdz
          have h4 : (5 : ℚ) ≤ (maxDegree ends : ℚ) := by exact_mod_cast hΔ5
          linarith)
        change mLowUnif ends z + (maxDegree ends + 1 - deg ends x) ≤ deg ends z at hb
        omega
      have hs := sendUnif_ge_of_mLow_le hloop hx_low hxz (by rw [hdz]; exact hΔ_gt_q) (B := 2)
        (by omega) hm2
      simpa [hdz] using hs
    have hupd : updateCharge (fun v => (deg ends v : ℚ)) (sendUnif ends) x =
        (deg ends x : ℚ) + ∑ z : Fin n, sendUnif ends z x := by
      unfold updateCharge
      have h0 : ∑ w : Fin n, sendUnif ends x w = 0 :=
        Finset.sum_eq_zero fun w _ => sendUnif_eq_zero_of_low ends hx_low w
      linarith
    have hsum_ge : ∑ z ∈ nbrs ends x,
        (mult ends x z : ℚ) * ((maxDegree ends : ℚ) - qVal (maxDegree ends)) / 2 ≤
        ∑ z : Fin n, sendUnif ends z x := by
      calc ∑ z ∈ nbrs ends x, (mult ends x z : ℚ) * ((maxDegree ends : ℚ) - qVal (maxDegree ends)) / 2
          ≤ ∑ z ∈ nbrs ends x, sendUnif ends z x := Finset.sum_le_sum hsend_z
        _ ≤ ∑ z : Fin n, sendUnif ends z x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun w _ _ => sendUnif_nonneg ends w x)
    have hsum_m : (∑ z ∈ nbrs ends x, (mult ends x z : ℚ)) = 3 := by
      have := (deg_eq_sum_mult_nbrs hloop x).symm.trans hdx
      exact_mod_cast this
    have hsimp : (∑ z ∈ nbrs ends x,
        (mult ends x z : ℚ) * ((maxDegree ends : ℚ) - qVal (maxDegree ends)) / 2) =
        3 * ((maxDegree ends : ℚ) - qVal (maxDegree ends)) / 2 := by
      rw [← Finset.sum_div, ← Finset.sum_mul, hsum_m]
    have hdx_q : (deg ends x : ℚ) = 3 := by exact_mod_cast hdx
    have hΔ8_q : (maxDegree ends : ℚ) ≤ 8 := by exact_mod_cast hΔ8
    rw [hupd]; rw [hsimp] at hsum_ge; rw [hq] at hsum_ge ⊢
    linarith

private lemma unif_self_tight_ge {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    (hΔ3 : 3 ≤ maxDegree ends) {x y : Fin n} (hxy : 0 < mult ends x y)
    (hdxy : deg ends x = deg ends y)
    (hsum : deg ends x + deg ends y = maxDegree ends + 2)
    (hx_low : isLowUnif ends x) :
    qVal (maxDegree ends) ≤ updateCharge (fun v => (deg ends v : ℚ)) (sendUnif ends) x := by
  have hq : qVal (maxDegree ends) = (2 * (maxDegree ends : ℚ) + 2) / 3 := rfl
  obtain ⟨hmult1, _, hZx_max, _, _, _⟩ := tight_edge_structure hloop hcrit hxy hsum
  have hΔ_gt_q : qVal (maxDegree ends) < (maxDegree ends : ℚ) := by
    rw [hq]
    have : (3 : ℚ) ≤ (maxDegree ends : ℚ) := by exact_mod_cast hΔ3
    linarith
  have hsend_z : ∀ z ∈ (nbrs ends x).erase y,
      (mult ends x z : ℚ) * ((maxDegree ends : ℚ) - qVal (maxDegree ends)) / (maxDegree ends : ℚ) ≤
        sendUnif ends z x := by
    intro z hz
    have hxz : 0 < mult ends x z := mem_nbrs.mp (Finset.mem_erase.mp hz).2
    have hdz : deg ends z = maxDegree ends := hZx_max z hz
    have hm_le : mLowUnif ends z ≤ maxDegree ends :=
      (lowEdges_card_le_deg ends _ z).trans_eq hdz
    have hs := sendUnif_ge_of_mLow_le hloop hx_low hxz (by rw [hdz]; exact hΔ_gt_q)
      (B := maxDegree ends) (by omega) hm_le
    simpa [hdz] using hs
  have hupd : updateCharge (fun v => (deg ends v : ℚ)) (sendUnif ends) x =
      (deg ends x : ℚ) + ∑ z : Fin n, sendUnif ends z x := by
    unfold updateCharge
    have h0 : ∑ w : Fin n, sendUnif ends x w = 0 :=
      Finset.sum_eq_zero fun w _ => sendUnif_eq_zero_of_low ends hx_low w
    linarith
  have hsum_ge : ∑ z ∈ (nbrs ends x).erase y,
      (mult ends x z : ℚ) * ((maxDegree ends : ℚ) - qVal (maxDegree ends)) / (maxDegree ends : ℚ) ≤
      ∑ z : Fin n, sendUnif ends z x := by
    calc ∑ z ∈ (nbrs ends x).erase y,
            (mult ends x z : ℚ) * ((maxDegree ends : ℚ) - qVal (maxDegree ends)) / (maxDegree ends : ℚ)
        ≤ ∑ z ∈ (nbrs ends x).erase y, sendUnif ends z x := Finset.sum_le_sum hsend_z
      _ ≤ ∑ z : Fin n, sendUnif ends z x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun w _ _ => sendUnif_nonneg ends w x)
  have hsum_m : (∑ z ∈ (nbrs ends x).erase y, (mult ends x z : ℚ)) = (deg ends x : ℚ) - 1 := by
    have hy_in : y ∈ nbrs ends x := mem_nbrs.mpr hxy
    have htot := Finset.add_sum_erase (nbrs ends x) (mult ends x) hy_in
    rw [← deg_eq_sum_mult_nbrs hloop x, hmult1] at htot
    have h1 : 1 + (∑ z ∈ (nbrs ends x).erase y, (mult ends x z : ℚ)) = (deg ends x : ℚ) := by
      exact_mod_cast htot
    linarith
  have hsimp : (∑ z ∈ (nbrs ends x).erase y,
      (mult ends x z : ℚ) * ((maxDegree ends : ℚ) - qVal (maxDegree ends)) / (maxDegree ends : ℚ)) =
      ((deg ends x : ℚ) - 1) * ((maxDegree ends : ℚ) - qVal (maxDegree ends)) / (maxDegree ends : ℚ) := by
    rw [← Finset.sum_div, ← Finset.sum_mul, hsum_m]
  rw [hsimp] at hsum_ge
  have hdx_q : 2 * (deg ends x : ℚ) = (maxDegree ends : ℚ) + 2 := by
    have : 2 * deg ends x = maxDegree ends + 2 := by omega
    exact_mod_cast this
  have hΔ_pos : (0 : ℚ) < (maxDegree ends : ℚ) := by
    have : (3 : ℚ) ≤ (maxDegree ends : ℚ) := by exact_mod_cast hΔ3
    linarith
  have hcalc : (deg ends x : ℚ) + ((deg ends x : ℚ) - 1) *
      ((maxDegree ends : ℚ) - qVal (maxDegree ends)) / (maxDegree ends : ℚ) = qVal (maxDegree ends) := by
    rw [hq]; field_simp; nlinarith
  linarith

private lemma solve_delta_ne_7 {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    (hΔ3 : 3 ≤ maxDegree ends) (hΔ8 : maxDegree ends ≤ 8) (hΔ7 : maxDegree ends ≠ 7) :
    (2 * maxDegree ends + 2) * n ≤ 6 * m := by
  apply final_bound_of_charges hloop
    (updateCharge (fun v => (deg ends v : ℚ)) (sendUnif ends))
    (sum_updateCharge _ _)
  intro x
  by_cases hx_low : isLowUnif ends x
  swap
  · exact updateCharge_unif_ge_of_not_low hloop hx_low
  have hdx2 := deg_ge_two hloop hcrit x
  by_cases hx2 : deg ends x = 2
  · exact unif_deg2_ge hloop hcrit hΔ3 hx2
  have hupd : updateCharge (fun v => (deg ends v : ℚ)) (sendUnif ends) x =
      (deg ends x : ℚ) + ∑ z : Fin n, sendUnif ends z x := by
    unfold updateCharge
    have h0 : ∑ w : Fin n, sendUnif ends x w = 0 :=
      Finset.sum_eq_zero fun w _ => sendUnif_eq_zero_of_low ends hx_low w
    linarith
  have hcases : maxDegree ends = 3 ∨ maxDegree ends = 4 ∨ maxDegree ends = 5 ∨
      maxDegree ends = 6 ∨ maxDegree ends = 8 := by omega
  rcases hcases with hΔ | hΔ | hΔ | hΔ | hΔ
  · -- Δ = 3, q = 8/3
    exfalso; unfold isLowUnif qVal at hx_low
    have : (3 : ℚ) ≤ (deg ends x : ℚ) := by exact_mod_cast (show 3 ≤ deg ends x by omega)
    rw [hΔ] at hx_low; norm_num at hx_low; linarith
  · -- Δ = 4, q = 10/3, deg x = 3
    have hdx3 : deg ends x = 3 := by
      unfold isLowUnif qVal at hx_low; rw [hΔ] at hx_low
      have h1 : (deg ends x : ℚ) < 10 / 3 := by linarith
      have h4 : (deg ends x : ℚ) < 4 := by linarith
      have : deg ends x < 4 := by exact_mod_cast h4
      omega
    obtain ⟨y, hy, hy_min⟩ := exists_min_deg_nbr hloop hcrit x
    have hxy : 0 < mult ends x y := mem_nbrs.mp hy
    have hcrit_xy := crit_deg_sum hloop hcrit hxy
    have hdy_le := deg_le_maxDegree ends y
    by_cases hdy3 : deg ends y = 3
    · exact unif_self_tight_ge hloop hcrit hΔ3 hxy (by omega) (by omega) hx_low
    · have hall : ∀ z ∈ nbrs ends x, deg ends z = 4 := by
        intro z hz; have := hy_min z hz; have := deg_le_maxDegree ends z; omega
      have hsend_z : ∀ z ∈ nbrs ends x, (mult ends x z : ℚ) * (1 / 6) ≤ sendUnif ends z x := by
        intro z hz
        have hxz : 0 < mult ends x z := mem_nbrs.mp hz
        have hdz := hall z hz
        have hs := sendUnif_ge_of_mLow_le hloop hx_low hxz
          (by rw [hdz, qVal, hΔ]; norm_num) (B := 4) (by omega)
          ((lowEdges_card_le_deg ends _ z).trans_eq hdz)
        rw [hdz, qVal, hΔ] at hs; linarith
      have hsum_ge : ∑ z ∈ nbrs ends x, (mult ends x z : ℚ) * (1 / 6) ≤
          ∑ z : Fin n, sendUnif ends z x :=
        (Finset.sum_le_sum hsend_z).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun w _ _ => sendUnif_nonneg ends w x))
      have hsum_m : (∑ z ∈ nbrs ends x, (mult ends x z : ℚ)) = 3 := by
        have := (deg_eq_sum_mult_nbrs hloop x).symm.trans hdx3; exact_mod_cast this
      rw [← Finset.sum_mul, hsum_m] at hsum_ge
      rw [hupd, hdx3, qVal, hΔ]; norm_num at hsum_ge ⊢; linarith
  · -- Δ = 5, q = 4, deg x = 3
    have hdx3 : deg ends x = 3 := by
      unfold isLowUnif qVal at hx_low; rw [hΔ] at hx_low
      have h1 : (deg ends x : ℚ) < (4 : ℕ) := by norm_num at hx_low ⊢; linarith
      have : deg ends x < 4 := by exact_mod_cast h1
      omega
    exact unif_deg3_ge_of_ge5 hloop hcrit (by omega) hΔ8 hdx3
  · -- Δ = 6, q = 14/3, deg x ∈ {3, 4}
    by_cases hdx3 : deg ends x = 3
    · exact unif_deg3_ge_of_ge5 hloop hcrit (by omega) hΔ8 hdx3
    · have hdx4 : deg ends x = 4 := by
        unfold isLowUnif qVal at hx_low; rw [hΔ] at hx_low
        have h1 : (deg ends x : ℚ) < 5 := by norm_num at hx_low; linarith
        have : deg ends x < 5 := by exact_mod_cast h1
        omega
      obtain ⟨y, hy, hy_min⟩ := exists_min_deg_nbr hloop hcrit x
      have hxy : 0 < mult ends x y := mem_nbrs.mp hy
      have hcrit_xy := crit_deg_sum hloop hcrit hxy
      by_cases hdy4 : deg ends y = 4
      · exact unif_self_tight_ge hloop hcrit hΔ3 hxy (by omega) (by omega) hx_low
      · have hsend_z : ∀ z ∈ nbrs ends x, (mult ends x z : ℚ) * (1 / 6) ≤ sendUnif ends z x := by
          intro z hz
          have hxz : 0 < mult ends x z := mem_nbrs.mp hz
          have hdz_ge : 5 ≤ deg ends z := by have := hy_min z hz; omega
          have hdz_le := deg_le_maxDegree ends z
          by_cases hdz5 : deg ends z = 5
          · have hm2 : mLowUnif ends z ≤ 2 := by
              have hb := lowEdges_card_le_of_adj hloop hcrit (isLowUnif ends) hxz (by
                intro u _ hdu hlu
                unfold isLowUnif qVal at hlu; rw [hΔ] at hlu
                have : 5 ≤ deg ends u := by omega
                have : (5 : ℚ) ≤ (deg ends u : ℚ) := by exact_mod_cast this
                linarith)
              change mLowUnif ends z + (maxDegree ends + 1 - deg ends x) ≤ deg ends z at hb
              omega
            have hs := sendUnif_ge_of_mLow_le hloop hx_low hxz
              (by rw [hdz5, qVal, hΔ]; norm_num) (B := 2) (by omega) hm2
            rw [hdz5, qVal, hΔ] at hs; linarith
          · have hdz6 : deg ends z = 6 := by omega
            have hs := sendUnif_ge_of_mLow_le hloop hx_low hxz
              (by rw [hdz6, qVal, hΔ]; norm_num) (B := 6) (by omega)
              ((lowEdges_card_le_deg ends _ z).trans_eq hdz6)
            rw [hdz6, qVal, hΔ] at hs; linarith
        have hsum_ge : ∑ z ∈ nbrs ends x, (mult ends x z : ℚ) * (1 / 6) ≤
            ∑ z : Fin n, sendUnif ends z x :=
          (Finset.sum_le_sum hsend_z).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun w _ _ => sendUnif_nonneg ends w x))
        have hsum_m : (∑ z ∈ nbrs ends x, (mult ends x z : ℚ)) = 4 := by
          have := (deg_eq_sum_mult_nbrs hloop x).symm.trans hdx4; exact_mod_cast this
        rw [← Finset.sum_mul, hsum_m] at hsum_ge
        rw [hupd, hdx4, qVal, hΔ]; norm_num at hsum_ge ⊢; linarith
  · -- Δ = 8, q = 6, deg x ∈ {3, 4, 5}
    by_cases hdx3 : deg ends x = 3
    · exact unif_deg3_ge_of_ge5 hloop hcrit (by omega) hΔ8 hdx3
    · have hdx_le5 : deg ends x ≤ 5 := by
        unfold isLowUnif qVal at hx_low; rw [hΔ] at hx_low
        have h1 : (deg ends x : ℚ) < (6 : ℕ) := by norm_num at hx_low ⊢; linarith
        have : deg ends x < 6 := by exact_mod_cast h1
        omega
      obtain ⟨y, hy, hy_min⟩ := exists_min_deg_nbr hloop hcrit x
      have hxy : 0 < mult ends x y := mem_nbrs.mp hy
      have hcrit_xy := crit_deg_sum hloop hcrit hxy
      by_cases hdx4 : deg ends x = 4
      · by_cases hdy6 : deg ends y = 6
        · exact claim_4_1_unif hloop hcrit hΔ3 hxy (by omega) (by omega)
            (by rw [hdy6, qVal, hΔ]; norm_num)
        · have hsend_z : ∀ z ∈ nbrs ends x, (mult ends x z : ℚ) * (1 / 2) ≤ sendUnif ends z x := by
            intro z hz
            have hxz : 0 < mult ends x z := mem_nbrs.mp hz
            have hdz_ge : 7 ≤ deg ends z := by have := hy_min z hz; omega
            have hdz_le := deg_le_maxDegree ends z
            by_cases hdz7 : deg ends z = 7
            · have hm2 : mLowUnif ends z ≤ 2 := by
                have hb := lowEdges_card_le_of_adj hloop hcrit (isLowUnif ends) hxz (by
                  intro u _ hdu hlu
                  unfold isLowUnif qVal at hlu; rw [hΔ] at hlu
                  have : 7 ≤ deg ends u := by omega
                  have : (7 : ℚ) ≤ (deg ends u : ℚ) := by exact_mod_cast this
                  linarith)
                change mLowUnif ends z + (maxDegree ends + 1 - deg ends x) ≤ deg ends z at hb
                omega
              have hs := sendUnif_ge_of_mLow_le hloop hx_low hxz
                (by rw [hdz7, qVal, hΔ]; norm_num) (B := 2) (by omega) hm2
              rw [hdz7, qVal, hΔ] at hs; linarith
            · have hdz8 : deg ends z = 8 := by omega
              have hm3 : mLowUnif ends z ≤ 3 := by
                have hb := lowEdges_card_le_of_adj hloop hcrit (isLowUnif ends) hxz (by
                  intro u _ hdu hlu
                  unfold isLowUnif qVal at hlu; rw [hΔ] at hlu
                  have : 6 ≤ deg ends u := by omega
                  have : (6 : ℚ) ≤ (deg ends u : ℚ) := by exact_mod_cast this
                  linarith)
                change mLowUnif ends z + (maxDegree ends + 1 - deg ends x) ≤ deg ends z at hb
                omega
              have hs := sendUnif_ge_of_mLow_le hloop hx_low hxz
                (by rw [hdz8, qVal, hΔ]; norm_num) (B := 3) (by omega) hm3
              rw [hdz8, qVal, hΔ] at hs; linarith
          have hsum_ge : ∑ z ∈ nbrs ends x, (mult ends x z : ℚ) * (1 / 2) ≤
              ∑ z : Fin n, sendUnif ends z x :=
            (Finset.sum_le_sum hsend_z).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun w _ _ => sendUnif_nonneg ends w x))
          have hsum_m : (∑ z ∈ nbrs ends x, (mult ends x z : ℚ)) = 4 := by
            have := (deg_eq_sum_mult_nbrs hloop x).symm.trans hdx4; exact_mod_cast this
          rw [← Finset.sum_mul, hsum_m] at hsum_ge
          rw [hupd, hdx4, qVal, hΔ]; norm_num at hsum_ge ⊢; linarith
      · -- deg x = 5
        have hdx5 : deg ends x = 5 := by omega
        by_cases hdy5 : deg ends y = 5
        · exact unif_self_tight_ge hloop hcrit hΔ3 hxy (by omega) (by omega) hx_low
        · by_cases hdy6 : deg ends y = 6
          · -- Corollary 2.4 on (y, x): Zx nonempty, each z ∈ Zx sends ≥ 1 to x
            obtain ⟨Zx, hZx_ne, hZx_sub, _, _, hZx_a⟩ :=
              corollary_2_4 hloop hcrit (by rw [mult_comm]; exact hxy)
            obtain ⟨z, hz⟩ := hZx_ne
            have hxz : 0 < mult ends x z := mem_nbrs.mp (Finset.mem_erase.mp (hZx_sub hz)).2
            obtain ⟨Ez, hEz_sub, hEz_card, hEz_deg⟩ := hZx_a (by omega) z hz
            have hdz_ge7 : 7 ≤ deg ends z := by
              have h1 := Finset.card_le_card hEz_sub
              change Ez.card ≤ deg ends z at h1
              omega
            have hdz_le8 : deg ends z ≤ 8 := by have := deg_le_maxDegree ends z; omega
            -- Low edges of z outside E(z, x) must lie in incEdges z \ Ez, which has card ≤ deg z - 7
            have hlow_sub : lowEdges ends (isLowUnif ends) z \ edgesBetween ends z x ⊆
                incEdges ends z \ Ez := by
              intro e he
              rw [Finset.mem_sdiff] at he ⊢
              refine ⟨(mem_lowEdges.mp he.1).1, fun heEz => ?_⟩
              have hlu : isLowUnif ends (otherEnd ends e z) := (mem_lowEdges.mp he.1).2
              have hne_x : otherEnd ends e z ≠ x := fun ho =>
                he.2 ((mem_edgesBetween_iff_incident_otherEnd hloop).mpr
                  ⟨mem_incEdges.mp (mem_lowEdges.mp he.1).1, ho⟩)
              have hne_y : otherEnd ends e z ≠ y := by
                intro ho; rw [ho] at hlu
                unfold isLowUnif qVal at hlu; rw [hdy6, hΔ] at hlu; norm_num at hlu
              have hdu := hEz_deg e heEz hne_y hne_x
              unfold isLowUnif qVal at hlu; rw [hΔ] at hlu
              have : 7 ≤ deg ends (otherEnd ends e z) := by omega
              have : (7 : ℚ) ≤ (deg ends (otherEnd ends e z) : ℚ) := by exact_mod_cast this
              linarith
            have hm_le : mLowUnif ends z ≤ mult ends x z + (deg ends z - 7) := by
              have h1 := Finset.card_le_card hlow_sub
              rw [Finset.card_sdiff_of_subset hEz_sub] at h1
              have hsub_zx : edgesBetween ends z x ⊆ lowEdges ends (isLowUnif ends) z := by
                intro e he
                rw [mem_edgesBetween_iff_incident_otherEnd hloop] at he
                exact mem_lowEdges.mpr ⟨mem_incEdges.mpr he.1, he.2.symm ▸ hx_low⟩
              rw [Finset.card_sdiff_of_subset hsub_zx] at h1
              change mLowUnif ends z - mult ends z x ≤ deg ends z - Ez.card at h1
              rw [mult_comm] at h1
              omega
            have hsend1 : (1 : ℚ) ≤ sendUnif ends z x := by
              by_cases hdz7 : deg ends z = 7
              · have hs := sendUnif_ge_of_mLow_le hloop hx_low hxz
                  (by rw [hdz7, qVal, hΔ]; norm_num) (B := mult ends x z) hxz (by omega)
                rw [hdz7, qVal, hΔ] at hs
                have hpos : (mult ends x z : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hxz)
                have : (mult ends x z : ℚ) * (7 - (2 * 8 + 2) / 3) / (mult ends x z : ℚ) = 1 := by
                  field_simp; ring
                linarith
              · have hdz8 : deg ends z = 8 := by omega
                have hs := sendUnif_ge_of_mLow_le hloop hx_low hxz
                  (by rw [hdz8, qVal, hΔ]; norm_num) (B := mult ends x z + 1) (by omega) (by omega)
                rw [hdz8, qVal, hΔ] at hs
                have hm1 : (1 : ℚ) ≤ (mult ends x z : ℚ) := by exact_mod_cast hxz
                have hpos : (0 : ℚ) < (mult ends x z : ℚ) + 1 := by linarith
                have hle1 : (1 : ℚ) ≤ (mult ends x z : ℚ) * (8 - (2 * 8 + 2) / 3) /
                    ((mult ends x z + 1 : ℕ) : ℚ) := by
                  push_cast
                  rw [le_div_iff₀ hpos]
                  linarith
                linarith
            have hsingle : sendUnif ends z x ≤ ∑ w : Fin n, sendUnif ends w x :=
              Finset.single_le_sum (f := fun w => sendUnif ends w x)
                (fun w _ => sendUnif_nonneg ends w x) (Finset.mem_univ z)
            rw [hupd, hdx5, qVal, hΔ]; norm_num; linarith
          · -- deg y ≥ 7
            have hsend_z : ∀ z ∈ nbrs ends x, (mult ends x z : ℚ) * (1 / 4) ≤ sendUnif ends z x := by
              intro z hz
              have hxz : 0 < mult ends x z := mem_nbrs.mp hz
              have hdz_ge : 7 ≤ deg ends z := by have := hy_min z hz; omega
              have hdz_le := deg_le_maxDegree ends z
              by_cases hdz7 : deg ends z = 7
              · have hm3 : mLowUnif ends z ≤ 3 := by
                  have hb := lowEdges_card_le_of_adj hloop hcrit (isLowUnif ends) hxz (by
                    intro u _ hdu hlu
                    unfold isLowUnif qVal at hlu; rw [hΔ] at hlu
                    have : 6 ≤ deg ends u := by omega
                    have : (6 : ℚ) ≤ (deg ends u : ℚ) := by exact_mod_cast this
                    linarith)
                  change mLowUnif ends z + (maxDegree ends + 1 - deg ends x) ≤ deg ends z at hb
                  omega
                have hs := sendUnif_ge_of_mLow_le hloop hx_low hxz
                  (by rw [hdz7, qVal, hΔ]; norm_num) (B := 3) (by omega) hm3
                rw [hdz7, qVal, hΔ] at hs; linarith
              · have hdz8 : deg ends z = 8 := by omega
                have hs := sendUnif_ge_of_mLow_le hloop hx_low hxz
                  (by rw [hdz8, qVal, hΔ]; norm_num) (B := 8) (by omega)
                  ((lowEdges_card_le_deg ends _ z).trans_eq hdz8)
                rw [hdz8, qVal, hΔ] at hs; linarith
            have hsum_ge : ∑ z ∈ nbrs ends x, (mult ends x z : ℚ) * (1 / 4) ≤
                ∑ z : Fin n, sendUnif ends z x :=
              (Finset.sum_le_sum hsend_z).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun w _ _ => sendUnif_nonneg ends w x))
            have hsum_m : (∑ z ∈ nbrs ends x, (mult ends x z : ℚ)) = 5 := by
              have := (deg_eq_sum_mult_nbrs hloop x).symm.trans hdx5; exact_mod_cast this
            rw [← Finset.sum_mul, hsum_m] at hsum_ge
            rw [hupd, hdx5, qVal, hΔ]; norm_num at hsum_ge ⊢; linarith

/-! ### 9. Discharging for `Δ = 7` (Two-Step Rule, `q = 16 / 3`) -/

private lemma sum_sub_deg_le {n m : ℕ} {ends : Ends n m} {Z : Finset (Fin n)} {k : ℕ}
    (hsum : maxDegree ends * Z.card - k ≤ ∑ z ∈ Z, deg ends z) :
    ∑ z ∈ Z, (maxDegree ends - deg ends z) ≤ k := by
  have htot : (∑ z ∈ Z, (maxDegree ends - deg ends z)) + (∑ z ∈ Z, deg ends z) =
      maxDegree ends * Z.card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ z ∈ Z, (maxDegree ends - deg ends z + deg ends z)
        = ∑ _z ∈ Z, maxDegree ends := Finset.sum_congr rfl fun z _ =>
            Nat.sub_add_cancel (deg_le_maxDegree ends z)
      _ = maxDegree ends * Z.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma card_le_card_edgesTo {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {v : Fin n} {S : Finset (Fin n)}
    (hS : S ⊆ nbrs ends v) : S.card ≤ (edgesTo ends v S).card := by
  rw [card_edgesTo_eq_sum_mult hloop]
  calc S.card = ∑ _u ∈ S, 1 := by simp
    _ ≤ ∑ u ∈ S, mult ends v u := Finset.sum_le_sum fun u hu => mem_nbrs.mp (hS hu)

private lemma card_three_disjoint_sub {α : Type*} [DecidableEq α]
    {A B C U : Finset α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : A ⊆ U) (hB : B ⊆ U) (hC : C ⊆ U) :
    A.card + B.card + C.card ≤ U.card := by
  have hAB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hsub : (A ∪ B) ∪ C ⊆ U := Finset.union_subset (Finset.union_subset hA hB) hC
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hAB_C, Finset.card_union_of_disjoint hAB] at hc
  exact hc

private def nbrs5 {n m : ℕ} (ends : Ends n m) (v : Fin n) : Finset (Fin n) := by
  classical
  exact (nbrs ends v).filter (fun u => deg ends u = 5)

private def nbrs7 {n m : ℕ} (ends : Ends n m) (v : Fin n) : Finset (Fin n) := by
  classical
  exact (nbrs ends v).filter (fun u => deg ends u = 7)

private def send1 {n m : ℕ} (ends : Ends n m) (y x : Fin n) : ℚ := by
  classical
  exact if deg ends y = 7 ∧ deg ends x = 5 ∧ 0 < mult ends y x then (1 / 3 : ℚ) else 0

private def M1 {n m : ℕ} (ends : Ends n m) : Fin n → ℚ :=
  updateCharge (fun v => (deg ends v : ℚ)) (send1 ends)

private lemma M1_eq_deg {n m : ℕ} {ends : Ends n m} {v : Fin n}
    (h5 : deg ends v ≠ 5) (h7 : deg ends v ≠ 7) :
    M1 ends v = (deg ends v : ℚ) := by
  classical
  unfold M1 updateCharge
  have hin : ∑ y : Fin n, send1 ends y v = 0 := by
    apply Finset.sum_eq_zero; intro y _
    unfold send1; split_ifs with h
    · exact absurd h.2.1 h5
    · rfl
  have hout : ∑ y : Fin n, send1 ends v y = 0 := by
    apply Finset.sum_eq_zero; intro y _
    unfold send1; split_ifs with h
    · exact absurd h.1 h7
    · rfl
  rw [hin, hout]
  ring

private lemma M1_of_deg5 {n m : ℕ} {ends : Ends n m} {v : Fin n} (hv : deg ends v = 5) :
    M1 ends v = 5 + ((nbrs7 ends v).card : ℚ) / 3 := by
  classical
  unfold M1 updateCharge
  have hout : ∑ y : Fin n, send1 ends v y = 0 := by
    apply Finset.sum_eq_zero; intro y _
    unfold send1; split_ifs with h
    · omega
    · rfl
  have hin : ∑ y : Fin n, send1 ends y v = ((nbrs7 ends v).card : ℚ) / 3 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ nbrs7 ends v)]
    have hzero : ∑ y ∈ Finset.univ.filter (fun y => y ∉ nbrs7 ends v), send1 ends y v = 0 := by
      apply Finset.sum_eq_zero; intro y hy
      have hny : y ∉ nbrs7 ends v := (Finset.mem_filter.mp hy).2
      unfold send1; split_ifs with h
      · exfalso; apply hny
        exact Finset.mem_filter.mpr ⟨mem_nbrs.mpr (by rw [mult_comm]; exact h.2.2), h.1⟩
      · rfl
    have hpos : ∑ y ∈ Finset.univ.filter (fun y => y ∈ nbrs7 ends v), send1 ends y v =
        ∑ _y ∈ nbrs7 ends v, (1 / 3 : ℚ) := by
      have hfeq : Finset.univ.filter (fun y => y ∈ nbrs7 ends v) = nbrs7 ends v := by
        ext y; simp
      rw [hfeq]
      apply Finset.sum_congr rfl; intro y hy
      have hy' := Finset.mem_filter.mp hy
      unfold send1; split_ifs with h
      · rfl
      · exfalso; exact h ⟨hy'.2, hv, by rw [mult_comm]; exact mem_nbrs.mp hy'.1⟩
    rw [hzero, add_zero, hpos, Finset.sum_const, nsmul_eq_mul]
    ring
  dsimp only; rw [hv, hout, hin]
  norm_num

private lemma M1_of_deg7 {n m : ℕ} {ends : Ends n m} {v : Fin n} (hv : deg ends v = 7) :
    M1 ends v = 7 - ((nbrs5 ends v).card : ℚ) / 3 := by
  classical
  unfold M1 updateCharge
  have hin : ∑ y : Fin n, send1 ends y v = 0 := by
    apply Finset.sum_eq_zero; intro y _
    unfold send1; split_ifs with h
    · omega
    · rfl
  have hout : ∑ x : Fin n, send1 ends v x = ((nbrs5 ends v).card : ℚ) / 3 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ nbrs5 ends v)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x => x ∉ nbrs5 ends v), send1 ends v x = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hnx : x ∉ nbrs5 ends v := (Finset.mem_filter.mp hx).2
      unfold send1; split_ifs with h
      · exfalso; apply hnx
        exact Finset.mem_filter.mpr ⟨mem_nbrs.mpr h.2.2, h.2.1⟩
      · rfl
    have hpos : ∑ x ∈ Finset.univ.filter (fun x => x ∈ nbrs5 ends v), send1 ends v x =
        ∑ _x ∈ nbrs5 ends v, (1 / 3 : ℚ) := by
      have hfeq : Finset.univ.filter (fun x => x ∈ nbrs5 ends v) = nbrs5 ends v := by
        ext x; simp
      rw [hfeq]
      apply Finset.sum_congr rfl; intro x hx
      have hx' := Finset.mem_filter.mp hx
      unfold send1; split_ifs with h
      · rfl
      · exfalso; exact h ⟨hv, hx'.2, mem_nbrs.mp hx'.1⟩
    rw [hzero, add_zero, hpos, Finset.sum_const, nsmul_eq_mul]
    ring
  dsimp only; rw [hv, hin, hout]
  norm_num

private lemma nbrs5_card_le_five {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    (hΔ : maxDegree ends = 7) {v : Fin n} (hv : deg ends v = 7) :
    (nbrs5 ends v).card ≤ 5 := by
  classical
  by_cases h0 : (nbrs5 ends v).card = 0
  · omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
  have hy_nbr : y ∈ nbrs ends v := (Finset.mem_filter.mp hy).1
  have hdy : deg ends y = 5 := (Finset.mem_filter.mp hy).2
  have hyv : 0 < mult ends y v := by rw [mult_comm]; exact mem_nbrs.mp hy_nbr
  obtain ⟨Z, _, hZ_sub, hE_ge, hZ_sum, _⟩ := corollary_2_4 hloop hcrit hyv
  have hsub_le : ∑ z ∈ Z, (maxDegree ends - deg ends z) ≤ 3 := by
    have hZ_sum' : maxDegree ends * Z.card - 3 ≤ ∑ z ∈ Z, deg ends z := by omega
    exact sum_sub_deg_le hZ_sum'
  let S_in := nbrs5 ends v ∩ Z
  let S_out := nbrs5 ends v \ Z
  have hSin_le : S_in.card ≤ 1 := by
    have h2 : 2 * S_in.card ≤ ∑ z ∈ Z, (maxDegree ends - deg ends z) := by
      calc 2 * S_in.card = ∑ _z ∈ S_in, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ z ∈ S_in, (maxDegree ends - deg ends z) := Finset.sum_congr rfl fun z hz => by
            have hz5 : deg ends z = 5 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
            omega
        _ ≤ ∑ z ∈ Z, (maxDegree ends - deg ends z) :=
            Finset.sum_le_sum_of_subset Finset.inter_subset_right
    omega
  have hSout_sub : S_out ⊆ nbrs ends v := by
    intro u hu
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
  have hSout_edges := card_le_card_edgesTo hloop hSout_sub
  have hdisj : Disjoint (edgesTo ends v S_out) (edgesTo ends v Z) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2).2 (Finset.mem_filter.mp h2).2
  have hsub_inc : edgesTo ends v S_out ∪ edgesTo ends v Z ⊆ incEdges ends v :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard_inc := Finset.card_le_card hsub_inc
  rw [Finset.card_union_of_disjoint hdisj] at hcard_inc
  change (edgesTo ends v S_out).card + (edgesTo ends v Z).card ≤ deg ends v at hcard_inc
  have hSout_le : S_out.card ≤ 4 := by omega
  have hpart : S_in ∪ S_out = nbrs5 ends v := by
    ext u; simp only [S_in, S_out, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj_s : Disjoint S_in S_out := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have htot : (nbrs5 ends v).card = S_in.card + S_out.card := by
    rw [← hpart, Finset.card_union_of_disjoint hdisj_s]
  omega

private def isLow7 {n m : ℕ} (ends : Ends n m) (v : Fin n) : Prop :=
  M1 ends v < (16 / 3 : ℚ)

private def mLow7 {n m : ℕ} (ends : Ends n m) (v : Fin n) : ℕ :=
  (lowEdges ends (isLow7 ends) v).card

private def send2 {n m : ℕ} (ends : Ends n m) (y x : Fin n) : ℚ := by
  classical
  exact if (16 / 3 : ℚ) < M1 ends y ∧ isLow7 ends x ∧ 0 < mLow7 ends y then
    (mult ends y x : ℚ) * (M1 ends y - (16 / 3 : ℚ)) / (mLow7 ends y : ℚ)
  else 0

private def M7' {n m : ℕ} (ends : Ends n m) : Fin n → ℚ :=
  updateCharge (M1 ends) (send2 ends)

private lemma not_isLow7_of_deg_ge_6 {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    (hΔ : maxDegree ends = 7) {v : Fin n} (hv : 6 ≤ deg ends v) :
    ¬ isLow7 ends v := by
  have hle := deg_le_maxDegree ends v
  unfold isLow7
  by_cases hv6 : deg ends v = 6
  · rw [M1_eq_deg (by omega) (by omega), hv6]; norm_num
  · have hv7 : deg ends v = 7 := by omega
    rw [M1_of_deg7 hv7]
    have h5 : (nbrs5 ends v).card ≤ 5 := nbrs5_card_le_five hloop hcrit hΔ hv7
    have h5q : ((nbrs5 ends v).card : ℚ) ≤ 5 := by exact_mod_cast h5
    linarith

private lemma not_isLow7_of_deg5_adj_deg7 {n m : ℕ} {ends : Ends n m}
    {v w : Fin n} (hv : deg ends v = 5) (hw : w ∈ nbrs ends v) (hdw : deg ends w = 7) :
    ¬ isLow7 ends v := by
  classical
  unfold isLow7
  rw [M1_of_deg5 hv]
  have hw7 : w ∈ nbrs7 ends v := Finset.mem_filter.mpr ⟨hw, hdw⟩
  have hc : 1 ≤ (nbrs7 ends v).card := Finset.card_pos.mpr ⟨w, hw7⟩
  have hcq : (1 : ℚ) ≤ ((nbrs7 ends v).card : ℚ) := by exact_mod_cast hc
  linarith

private lemma not_isLow7_of_adj_deg7_of_deg_ge_5 {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    (hΔ : maxDegree ends = 7) {z u : Fin n}
    (hdz : deg ends z = 7) (hu : u ∈ nbrs ends z) (hdu : 5 ≤ deg ends u) :
    ¬ isLow7 ends u := by
  by_cases hu5 : deg ends u = 5
  · exact not_isLow7_of_deg5_adj_deg7 hu5
      (mem_nbrs.mpr (by rw [mult_comm]; exact mem_nbrs.mp hu)) hdz
  · exact not_isLow7_of_deg_ge_6 hloop hcrit hΔ (by omega)

private lemma send2_nonneg {n m : ℕ} (ends : Ends n m) (y x : Fin n) :
    0 ≤ send2 ends y x := by
  classical
  unfold send2
  split_ifs with h
  · have : 0 ≤ M1 ends y - (16 / 3 : ℚ) := by linarith [h.1]
    positivity
  · exact le_rfl

private lemma send2_eq_zero_of_low {n m : ℕ} (ends : Ends n m) {x : Fin n}
    (hx : isLow7 ends x) (y : Fin n) : send2 ends x y = 0 := by
  classical
  unfold send2
  split_ifs with h
  · exfalso; unfold isLow7 at hx; linarith [h.1]
  · rfl

private lemma sum_send2_out {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (y : Fin n) :
    ∑ x : Fin n, send2 ends y x =
      if (16 / 3 : ℚ) < M1 ends y ∧ 0 < mLow7 ends y then
        M1 ends y - (16 / 3 : ℚ)
      else 0 := by
  classical
  by_cases hy : (16 / 3 : ℚ) < M1 ends y ∧ 0 < mLow7 ends y
  · rw [if_pos hy]
    have hsum : ∑ x : Fin n, send2 ends y x =
        ∑ x ∈ Finset.univ.filter (fun x => isLow7 ends x),
          (mult ends y x : ℚ) * (M1 ends y - (16 / 3 : ℚ)) / (mLow7 ends y : ℚ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => isLow7 ends x)]
      have hzero : ∑ x ∈ Finset.univ.filter (fun x => ¬ isLow7 ends x), send2 ends y x = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hnx : ¬ isLow7 ends x := (Finset.mem_filter.mp hx).2
        simp [send2, hnx]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl; intro x hx
      have hx' : isLow7 ends x := (Finset.mem_filter.mp hx).2
      simp [send2, hy.1, hy.2, hx']
    rw [hsum, ← Finset.sum_div, ← Finset.sum_mul]
    have hm : (∑ x ∈ Finset.univ.filter (fun x => isLow7 ends x), (mult ends y x : ℚ)) =
        (mLow7 ends y : ℚ) := by
      have := lowEdges_card_eq_sum hloop (isLow7 ends) y
      unfold mLow7
      exact_mod_cast this.symm
    rw [hm]
    have hpos : (mLow7 ends y : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hy.2)
    field_simp
  · rw [if_neg hy]
    apply Finset.sum_eq_zero; intro x _
    unfold send2; split_ifs with h
    · exfalso; exact hy ⟨h.1, h.2.2⟩
    · rfl

private lemma M7'_ge_of_not_low7 {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {y : Fin n} (hy : ¬ isLow7 ends y) :
    (16 / 3 : ℚ) ≤ M7' ends y := by
  unfold M7' updateCharge
  rw [sum_send2_out hloop y]
  have hin : 0 ≤ ∑ x : Fin n, send2 ends x y :=
    Finset.sum_nonneg fun x _ => send2_nonneg ends x y
  unfold isLow7 at hy; push Not at hy
  split_ifs <;> linarith

private lemma send2_ge_of_mLow7_le {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {x z : Fin n}
    (hx : isLow7 ends x) (hxz : 0 < mult ends x z)
    (hz : (16 / 3 : ℚ) < M1 ends z)
    {B : ℕ} (_hB_pos : 0 < B) (hB : mLow7 ends z ≤ B) :
    (mult ends x z : ℚ) * (M1 ends z - (16 / 3 : ℚ)) / (B : ℚ) ≤ send2 ends z x := by
  classical
  have hm_ge : mult ends z x ≤ mLow7 ends z :=
    mult_le_lowEdges_card hloop (isLow7 ends) hx
  have hm_pos : 0 < mLow7 ends z := by rw [mult_comm] at hxz; omega
  unfold send2
  rw [if_pos ⟨hz, hx, hm_pos⟩, mult_comm ends z x]
  have hnum : 0 ≤ (mult ends x z : ℚ) * (M1 ends z - (16 / 3 : ℚ)) := by
    have : 0 ≤ M1 ends z - (16 / 3 : ℚ) := by linarith
    positivity
  have hm_q : (0 : ℚ) < (mLow7 ends z : ℚ) := Nat.cast_pos.mpr hm_pos
  have hle_q : (mLow7 ends z : ℚ) ≤ (B : ℚ) := Nat.cast_le.mpr hB
  exact div_le_div_of_nonneg_left hnum hm_q hle_q

private lemma send2_eq_full_of_unique {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) {x z : Fin n}
    (hx : isLow7 ends x) (hxz : 0 < mult ends x z)
    (hz : (16 / 3 : ℚ) < M1 ends z)
    (huniq : ∀ u ∈ nbrs ends z, isLow7 ends u → u = x) :
    send2 ends z x = M1 ends z - (16 / 3 : ℚ) := by
  classical
  have hm_eq : mLow7 ends z = mult ends z x := by
    unfold mLow7
    rw [lowEdges_card_eq_sum hloop (isLow7 ends) z]
    have hx_in : x ∈ Finset.univ.filter (fun u => isLow7 ends u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    rw [← Finset.add_sum_erase _ (fun u => mult ends z u) hx_in]
    have hrest : ∑ u ∈ (Finset.univ.filter (fun u => isLow7 ends u)).erase x, mult ends z u = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      have hne : u ≠ x := (Finset.mem_erase.mp hu).1
      have hlu : isLow7 ends u := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
      by_contra hnz
      exact hne (huniq u (mem_nbrs.mpr (Nat.pos_of_ne_zero hnz)) hlu)
    omega
  have hm_pos : 0 < mLow7 ends z := by rw [hm_eq, mult_comm]; exact hxz
  unfold send2
  rw [if_pos ⟨hz, hx, hm_pos⟩, hm_eq]
  have hne : (mult ends z x : ℚ) ≠ 0 := by
    rw [mult_comm]; exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hxz)
  field_simp

private lemma solve_delta_eq_7 {n m : ℕ} {ends : Ends n m}
    (hloop : ∀ e, (ends e).1 ≠ (ends e).2) (hcrit : EdgeCritical ends)
    (hΔ : maxDegree ends = 7) :
    (2 * maxDegree ends + 2) * n ≤ 6 * m := by
  classical
  have hcons : ∑ v : Fin n, M7' ends v = ∑ v : Fin n, (deg ends v : ℚ) := by
    unfold M7' M1
    rw [sum_updateCharge, sum_updateCharge]
  apply final_bound_of_charges hloop (M7' ends) hcons
  intro x
  rw [qVal, hΔ]
  have hq : (2 * ((7 : ℕ) : ℚ) + 2) / 3 = (16 / 3 : ℚ) := by norm_num
  rw [hq]
  by_cases hx_low : isLow7 ends x
  swap
  · exact M7'_ge_of_not_low7 hloop hx_low
  have hupd : M7' ends x = M1 ends x + ∑ w : Fin n, send2 ends w x := by
    unfold M7' updateCharge
    have h0 : ∑ w : Fin n, send2 ends x w = 0 :=
      Finset.sum_eq_zero fun w _ => send2_eq_zero_of_low ends hx_low w
    linarith
  have hdx2 := deg_ge_two hloop hcrit x
  have hdx_lt6 : deg ends x < 6 := by
    by_contra hge; push Not at hge
    exact not_isLow7_of_deg_ge_6 hloop hcrit hΔ hge hx_low
  obtain ⟨y, hy, hy_min⟩ := exists_min_deg_nbr hloop hcrit x
  have hxy : 0 < mult ends x y := mem_nbrs.mp hy
  have hcrit_xy := crit_deg_sum hloop hcrit hxy
  have hdy_le := deg_le_maxDegree ends y
  have hdx_cases : deg ends x = 2 ∨ deg ends x = 3 ∨ deg ends x = 4 ∨ deg ends x = 5 := by omega
  rcases hdx_cases with hdx2' | hdx3 | hdx4 | hdx5
  · -- deg x = 2: deg y = 7, tight edge gives two 7-neighbors y, z with M1 = 7 and unique low nbr x
    have hdy7 : deg ends y = 7 := by omega
    have hM1x : M1 ends x = 2 := by rw [M1_eq_deg (by omega) (by omega), hdx2']; norm_num
    obtain ⟨_, hZy_max, hZx_max, hZx_ne, _, hZx_nbrs⟩ :=
      tight_edge_structure hloop hcrit hxy (by omega)
    obtain ⟨z, hz⟩ := hZx_ne
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hxz : 0 < mult ends x z := mem_nbrs.mp (Finset.mem_erase.mp hz).2
    have hdz7 : deg ends z = 7 := by have := hZx_max z hz; omega
    have hM1y : M1 ends y = 7 := by
      rw [M1_of_deg7 hdy7]
      have hemp : nbrs5 ends y = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
        have hu' := Finset.mem_filter.mp hu
        by_cases hux : u = x
        · rw [hux] at hu'; omega
        · have := hZy_max u (Finset.mem_erase.mpr ⟨hux, hu'.1⟩); omega
      rw [hemp]; norm_num
    have hM1z : M1 ends z = 7 := by
      rw [M1_of_deg7 hdz7]
      have hemp : nbrs5 ends z = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
        have hu' := Finset.mem_filter.mp hu
        by_cases hux : u = x
        · rw [hux] at hu'; omega
        · by_cases huy : u = y
          · rw [huy] at hu'; omega
          · have := hZx_nbrs (by omega) z hz u hu'.1 hux huy; omega
      rw [hemp]; norm_num
    have hsy : send2 ends y x = 5 / 3 := by
      have h := send2_eq_full_of_unique hloop hx_low hxy (by linarith) (by
        intro u hu hlu; by_contra hux
        have hdu := hZy_max u (Finset.mem_erase.mpr ⟨hux, hu⟩)
        exact not_isLow7_of_deg_ge_6 hloop hcrit hΔ (by omega) hlu)
      linarith
    have hsz : send2 ends z x = 5 / 3 := by
      have h := send2_eq_full_of_unique hloop hx_low hxz (by linarith) (by
        intro u hu hlu; by_contra hux
        by_cases huy : u = y
        · exact not_isLow7_of_deg_ge_6 hloop hcrit hΔ (by rw [huy]; omega) hlu
        · have hdu := hZx_nbrs (by omega) z hz u hu hux huy
          exact not_isLow7_of_deg_ge_6 hloop hcrit hΔ (by omega) hlu)
      linarith
    have hpair : send2 ends y x + send2 ends z x ≤ ∑ w : Fin n, send2 ends w x := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({y, z} : Finset (Fin n)))
        (fun w _ _ => send2_nonneg ends w x)
      rwa [Finset.sum_pair hzy.symm] at h1
    linarith
  · -- deg x = 3: deg y ∈ {6, 7}
    have hM1x : M1 ends x = 3 := by rw [M1_eq_deg (by omega) (by omega), hdx3]; norm_num
    by_cases hdy6 : deg ends y = 6
    · -- deg y = 6: tight edge gives y sending 2/3 and z (deg 7) sending 5/3
      obtain ⟨_, hZy_max, hZx_max, hZx_ne, _, hZx_nbrs⟩ :=
        tight_edge_structure hloop hcrit hxy (by omega)
      obtain ⟨z, hz⟩ := hZx_ne
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hxz : 0 < mult ends x z := mem_nbrs.mp (Finset.mem_erase.mp hz).2
      have hdz7 : deg ends z = 7 := by have := hZx_max z hz; omega
      have hM1y : M1 ends y = 6 := by rw [M1_eq_deg (by omega) (by omega), hdy6]; norm_num
      have hM1z : M1 ends z = 7 := by
        rw [M1_of_deg7 hdz7]
        have hemp : nbrs5 ends z = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
          have hu' := Finset.mem_filter.mp hu
          by_cases hux : u = x
          · rw [hux] at hu'; omega
          · by_cases huy : u = y
            · rw [huy] at hu'; omega
            · have := hZx_nbrs (by omega) z hz u hu'.1 hux huy; omega
        rw [hemp]; norm_num
      have hsy : send2 ends y x = 2 / 3 := by
        have h := send2_eq_full_of_unique hloop hx_low hxy (by linarith) (by
          intro u hu hlu; by_contra hux
          have hdu := hZy_max u (Finset.mem_erase.mpr ⟨hux, hu⟩)
          exact not_isLow7_of_deg_ge_6 hloop hcrit hΔ (by omega) hlu)
        linarith
      have hsz : send2 ends z x = 5 / 3 := by
        have h := send2_eq_full_of_unique hloop hx_low hxz (by linarith) (by
          intro u hu hlu; by_contra hux
          by_cases huy : u = y
          · exact not_isLow7_of_deg_ge_6 hloop hcrit hΔ (by rw [huy]; omega) hlu
          · have hdu := hZx_nbrs (by omega) z hz u hu hux huy
            exact not_isLow7_of_deg_ge_6 hloop hcrit hΔ (by omega) hlu)
        linarith
      have hpair : send2 ends y x + send2 ends z x ≤ ∑ w : Fin n, send2 ends w x := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({y, z} : Finset (Fin n)))
          (fun w _ _ => send2_nonneg ends w x)
        rwa [Finset.sum_pair hzy.symm] at h1
      linarith
    · -- deg y = 7: every neighbor z of x has deg z = 7 and sends ≥ (5/6) * mult x z
      have hdy7 : deg ends y = 7 := by omega
      have hsend_z : ∀ z ∈ nbrs ends x, (mult ends x z : ℚ) * (5 / 6) ≤ send2 ends z x := by
        intro z hz
        have hxz : 0 < mult ends x z := mem_nbrs.mp hz
        have hdz7 : deg ends z = 7 := by
          have := hy_min z hz; have := deg_le_maxDegree ends z; omega
        obtain ⟨Z, _, hZ_sub, hE_ge, hZ_sum, _⟩ := corollary_2_4 hloop hcrit hxz
        have hsub_le : ∑ u ∈ Z, (maxDegree ends - deg ends u) ≤ 1 := by
          have hZ_sum' : maxDegree ends * Z.card - 1 ≤ ∑ u ∈ Z, deg ends u := by omega
          exact sum_sub_deg_le hZ_sum'
        have hZ_deg : ∀ u ∈ Z, 6 ≤ deg ends u := by
          intro u hu
          have h1 : maxDegree ends - deg ends u ≤ ∑ w ∈ Z, (maxDegree ends - deg ends w) :=
            Finset.single_le_sum (f := fun w => maxDegree ends - deg ends w) (fun _ _ => Nat.zero_le _) hu
          omega
        have hdisj1 : Disjoint (lowEdges ends (isLow7 ends) z) (edgesTo ends z (nbrs5 ends z)) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          have hlu : isLow7 ends (otherEnd ends e z) := (mem_lowEdges.mp h1).2
          have hu5 : otherEnd ends e z ∈ nbrs5 ends z := (Finset.mem_filter.mp h2).2
          have hu' := Finset.mem_filter.mp hu5
          exact not_isLow7_of_adj_deg7_of_deg_ge_5 hloop hcrit hΔ hdz7 hu'.1 (by omega) hlu
        have hdisj2 : Disjoint (lowEdges ends (isLow7 ends) z) (edgesTo ends z Z) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          have hlu : isLow7 ends (otherEnd ends e z) := (mem_lowEdges.mp h1).2
          have huZ : otherEnd ends e z ∈ Z := (Finset.mem_filter.mp h2).2
          exact not_isLow7_of_deg_ge_6 hloop hcrit hΔ (hZ_deg _ huZ) hlu
        have hdisj3 : Disjoint (edgesTo ends z (nbrs5 ends z)) (edgesTo ends z Z) := by
          rw [Finset.disjoint_left]; intro e h1 h2
          have hu5 : deg ends (otherEnd ends e z) = 5 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2
          have hu6 := hZ_deg _ (Finset.mem_filter.mp h2).2
          omega
        have h3 := card_three_disjoint_sub hdisj1 hdisj2 hdisj3
          (lowEdges_subset_incEdges ends _ z) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hn5_sub : nbrs5 ends z ⊆ nbrs ends z := fun u hu => (Finset.mem_filter.mp hu).1
        have hn5_le := card_le_card_edgesTo hloop hn5_sub
        have hm_pos : 1 ≤ mLow7 ends z := by
          have := mult_le_lowEdges_card hloop (isLow7 ends) (v := z) hx_low
          rw [mult_comm] at hxz; unfold mLow7; omega
        have hsum_le : mLow7 ends z + (nbrs5 ends z).card ≤ 2 := by
          change mLow7 ends z + (edgesTo ends z (nbrs5 ends z)).card + (edgesTo ends z Z).card ≤ deg ends z at h3
          omega
        have hM1z := M1_of_deg7 hdz7
        by_cases hk0 : (nbrs5 ends z).card = 0
        · have hs := send2_ge_of_mLow7_le hloop hx_low hxz
            (by rw [hM1z, hk0]; norm_num) (B := 2) (by omega) (by omega)
          rw [hM1z, hk0] at hs; norm_num at hs; linarith
        · have hk1 : (nbrs5 ends z).card = 1 := by omega
          have hm1 : mLow7 ends z ≤ 1 := by omega
          have hs := send2_ge_of_mLow7_le hloop hx_low hxz
            (by rw [hM1z, hk1]; norm_num) (B := 1) (by omega) hm1
          rw [hM1z, hk1] at hs; norm_num at hs
          have hmq : (0 : ℚ) ≤ (mult ends x z : ℚ) := Nat.cast_nonneg _
          linarith
      have hsum_ge : ∑ z ∈ nbrs ends x, (mult ends x z : ℚ) * (5 / 6) ≤
          ∑ w : Fin n, send2 ends w x :=
        (Finset.sum_le_sum hsend_z).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun w _ _ => send2_nonneg ends w x))
      have hsum_m : (∑ z ∈ nbrs ends x, (mult ends x z : ℚ)) = 3 := by
        have := (deg_eq_sum_mult_nbrs hloop x).symm.trans hdx3; exact_mod_cast this
      rw [← Finset.sum_mul, hsum_m] at hsum_ge
      linarith
  · -- deg x = 4: deg y ∈ {5, 6, 7}
    have hM1x : M1 ends x = 4 := by rw [M1_eq_deg (by omega) (by omega), hdx4]; norm_num
    by_cases hdy5 : deg ends y = 5
    · -- deg y = 5: tight edge gives ¬ isLow7 y and z (deg 7) with M1 z ≥ 20/3, unique low nbr x
      obtain ⟨_, hZy_max, hZx_max, hZx_ne, hZy_ne, hZx_nbrs⟩ :=
        tight_edge_structure hloop hcrit hxy (by omega)
      obtain ⟨w, hw⟩ := hZy_ne
      have hy_not_low : ¬ isLow7 ends y :=
        not_isLow7_of_deg5_adj_deg7 hdy5 (Finset.mem_erase.mp hw).2 (by have := hZy_max w hw; omega)
      obtain ⟨z, hz⟩ := hZx_ne
      have hxz : 0 < mult ends x z := mem_nbrs.mp (Finset.mem_erase.mp hz).2
      have hdz7 : deg ends z = 7 := by have := hZx_max z hz; omega
      have hn5_sub : nbrs5 ends z ⊆ ({y} : Finset (Fin n)) := by
        intro u hu
        have hu' := Finset.mem_filter.mp hu
        rw [Finset.mem_singleton]
        by_contra huy
        have hux : u ≠ x := by intro h; rw [h] at hu'; omega
        have := hZx_nbrs (by omega) z hz u hu'.1 hux huy
        omega
      have hn5_le1 : (nbrs5 ends z).card ≤ 1 :=
        (Finset.card_le_card hn5_sub).trans (by simp)
      have hM1z_ge : (20 / 3 : ℚ) ≤ M1 ends z := by
        rw [M1_of_deg7 hdz7]
        have : ((nbrs5 ends z).card : ℚ) ≤ 1 := by exact_mod_cast hn5_le1
        linarith
      have hsz : send2 ends z x = M1 ends z - 16 / 3 :=
        send2_eq_full_of_unique hloop hx_low hxz (by linarith) (by
          intro u hu hlu; by_contra hux
          by_cases huy : u = y
          · exact hy_not_low (huy ▸ hlu)
          · have hdu := hZx_nbrs (by omega) z hz u hu hux huy
            exact not_isLow7_of_deg_ge_6 hloop hcrit hΔ (by omega) hlu)
      have hsingle : send2 ends z x ≤ ∑ w : Fin n, send2 ends w x :=
        Finset.single_le_sum (f := fun w => send2 ends w x)
          (fun w _ => send2_nonneg ends w x) (Finset.mem_univ z)
      linarith
    · -- deg y ≥ 6: every neighbor z of x has deg z ∈ {6, 7} and sends ≥ (1/3) * mult x z
      have hdy6 : 6 ≤ deg ends y := by omega
      have hsend_z : ∀ z ∈ nbrs ends x, (mult ends x z : ℚ) * (1 / 3) ≤ send2 ends z x := by
        intro z hz
        have hxz : 0 < mult ends x z := mem_nbrs.mp hz
        have hdz_ge : 6 ≤ deg ends z := by have := hy_min z hz; omega
        have hdz_le := deg_le_maxDegree ends z
        by_cases hdz6 : deg ends z = 6
        · have hM1z : M1 ends z = 6 := by rw [M1_eq_deg (by omega) (by omega), hdz6]; norm_num
          have hm2 : mLow7 ends z ≤ 2 := by
            have hb := lowEdges_card_le_of_adj hloop hcrit (isLow7 ends) hxz (by
              intro u _ hdu hlu
              exact not_isLow7_of_deg_ge_6 hloop hcrit hΔ (by omega) hlu)
            change mLow7 ends z + (maxDegree ends + 1 - deg ends x) ≤ deg ends z at hb
            omega
          have hs := send2_ge_of_mLow7_le hloop hx_low hxz
            (by linarith) (B := 2) (by omega) hm2
          rw [hM1z] at hs; linarith
        · -- deg z = 7 (Table 1)
          have hdz7 : deg ends z = 7 := by omega
          obtain ⟨Z, _, hZ_sub, hE_ge, hZ_sum, _⟩ := corollary_2_4 hloop hcrit hxz
          have hsub_le : ∑ u ∈ Z, (maxDegree ends - deg ends u) ≤ 2 := by
            have hZ_sum' : maxDegree ends * Z.card - 2 ≤ ∑ u ∈ Z, deg ends u := by omega
            exact sum_sub_deg_le hZ_sum'
          have hZ_deg : ∀ u ∈ Z, 5 ≤ deg ends u := by
            intro u hu
            have h1 : maxDegree ends - deg ends u ≤ ∑ w ∈ Z, (maxDegree ends - deg ends w) :=
              Finset.single_le_sum (f := fun w => maxDegree ends - deg ends w) (fun _ _ => Nat.zero_le _) hu
            omega
          let S_in := nbrs5 ends z ∩ Z
          let S_out := nbrs5 ends z \ Z
          have hSin_le : S_in.card ≤ 1 := by
            have h2 : 2 * S_in.card ≤ ∑ u ∈ Z, (maxDegree ends - deg ends u) := by
              calc 2 * S_in.card = ∑ _u ∈ S_in, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
                _ = ∑ u ∈ S_in, (maxDegree ends - deg ends u) := Finset.sum_congr rfl fun u hu => by
                    have hu5 : deg ends u = 5 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
                    omega
                _ ≤ ∑ u ∈ Z, (maxDegree ends - deg ends u) :=
                    Finset.sum_le_sum_of_subset Finset.inter_subset_right
            omega
          have hSout_sub : S_out ⊆ nbrs ends z := fun u hu =>
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
          have hdisj1 : Disjoint (lowEdges ends (isLow7 ends) z) (edgesTo ends z S_out) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            have hlu : isLow7 ends (otherEnd ends e z) := (mem_lowEdges.mp h1).2
            have hu_out : otherEnd ends e z ∈ S_out := (Finset.mem_filter.mp h2).2
            have hu' := Finset.mem_filter.mp (Finset.mem_sdiff.mp hu_out).1
            exact not_isLow7_of_adj_deg7_of_deg_ge_5 hloop hcrit hΔ hdz7 hu'.1 (by omega) hlu
          have hdisj2 : Disjoint (lowEdges ends (isLow7 ends) z) (edgesTo ends z Z) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            have hlu : isLow7 ends (otherEnd ends e z) := (mem_lowEdges.mp h1).2
            have huZ : otherEnd ends e z ∈ Z := (Finset.mem_filter.mp h2).2
            exact not_isLow7_of_adj_deg7_of_deg_ge_5 hloop hcrit hΔ hdz7
              (Finset.mem_erase.mp (hZ_sub huZ)).2 (hZ_deg _ huZ) hlu
          have hdisj3 : Disjoint (edgesTo ends z S_out) (edgesTo ends z Z) := by
            rw [Finset.disjoint_left]; intro e h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).2).2 (Finset.mem_filter.mp h2).2
          have h3 := card_three_disjoint_sub hdisj1 hdisj2 hdisj3
            (lowEdges_subset_incEdges ends _ z) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have hSout_edges := card_le_card_edgesTo hloop hSout_sub
          have hm_pos : 1 ≤ mLow7 ends z := by
            have := mult_le_lowEdges_card hloop (isLow7 ends) (v := z) hx_low
            rw [mult_comm] at hxz; unfold mLow7; omega
          have hsum_le : mLow7 ends z + S_out.card ≤ 3 := by
            change mLow7 ends z + (edgesTo ends z S_out).card + (edgesTo ends z Z).card ≤ deg ends z at h3
            omega
          have hpart : S_in ∪ S_out = nbrs5 ends z := by
            ext u; simp only [S_in, S_out, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          have hdisj_s : Disjoint S_in S_out := by
            rw [Finset.disjoint_left]; intro u h1 h2
            exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have htot : (nbrs5 ends z).card = S_in.card + S_out.card := by
            rw [← hpart, Finset.card_union_of_disjoint hdisj_s]
          have hM1z := M1_of_deg7 hdz7
          have hmq : (0 : ℚ) ≤ (mult ends x z : ℚ) := Nat.cast_nonneg _
          have hk_cases : (nbrs5 ends z).card = 0 ∨ (nbrs5 ends z).card = 1 ∨
              (nbrs5 ends z).card = 2 ∨ (nbrs5 ends z).card = 3 := by omega
          rcases hk_cases with hk0 | hk1 | hk2 | hk3
          · have hs := send2_ge_of_mLow7_le hloop hx_low hxz
              (by rw [hM1z, hk0]; norm_num) (B := 3) (by omega) (by omega)
            rw [hM1z, hk0] at hs; linarith
          · have hs := send2_ge_of_mLow7_le hloop hx_low hxz
              (by rw [hM1z, hk1]; norm_num) (B := 3) (by omega) (by omega)
            rw [hM1z, hk1] at hs; linarith
          · have hs := send2_ge_of_mLow7_le hloop hx_low hxz
              (by rw [hM1z, hk2]; norm_num) (B := 2) (by omega) (by omega)
            rw [hM1z, hk2] at hs; linarith
          · have hs := send2_ge_of_mLow7_le hloop hx_low hxz
              (by rw [hM1z, hk3]; norm_num) (B := 1) (by omega) (by omega)
            rw [hM1z, hk3] at hs; linarith
      have hsum_ge : ∑ z ∈ nbrs ends x, (mult ends x z : ℚ) * (1 / 3) ≤
          ∑ w : Fin n, send2 ends w x :=
        (Finset.sum_le_sum hsend_z).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun w _ _ => send2_nonneg ends w x))
      have hsum_m : (∑ z ∈ nbrs ends x, (mult ends x z : ℚ)) = 4 := by
        have := (deg_eq_sum_mult_nbrs hloop x).symm.trans hdx4; exact_mod_cast this
      rw [← Finset.sum_mul, hsum_m] at hsum_ge
      linarith
  · -- deg x = 5 with isLow7 x: no 7-neighbor, M1 x = 5, deg y ∈ {4, 5, 6}
    have hno7 : ∀ w ∈ nbrs ends x, deg ends w ≠ 7 := by
      intro w hw hdw
      exact not_isLow7_of_deg5_adj_deg7 hdx5 hw hdw hx_low
    have hM1x : M1 ends x = 5 := by
      rw [M1_of_deg5 hdx5]
      have hemp : nbrs7 ends x = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
        have hw' := Finset.mem_filter.mp hw
        exact hno7 w hw'.1 hw'.2
      rw [hemp]; norm_num
    have hdy_ne7 : deg ends y ≠ 7 := hno7 y hy
    by_cases hdy4 : deg ends y = 4
    · -- Impossible: tight edge (x, y) forces a 7-neighbor of x
      obtain ⟨_, _, hZx_max, hZx_ne, _, _⟩ := tight_edge_structure hloop hcrit hxy (by omega)
      obtain ⟨z, hz⟩ := hZx_ne
      exact absurd (by have := hZx_max z hz; omega) (hno7 z (Finset.mem_erase.mp hz).2)
    · by_cases hdy5 : deg ends y = 5
      · -- deg y = 5: Corollary 2.4 on (y, x) forces unique 6-neighbor z with mult x z ≥ 3
        have hyx : 0 < mult ends y x := by rw [mult_comm]; exact hxy
        obtain ⟨Z, _, hZ_sub, hE_ge, hZ_sum, _⟩ := corollary_2_4 hloop hcrit hyx
        have hsub_le : ∑ z ∈ Z, (maxDegree ends - deg ends z) ≤ 1 := by
          have hZ_sum' : maxDegree ends * Z.card - 1 ≤ ∑ z ∈ Z, deg ends z := by omega
          exact sum_sub_deg_le hZ_sum'
        have hZ_card_le1 : Z.card ≤ 1 := by
          calc Z.card = ∑ _z ∈ Z, 1 := by simp
            _ ≤ ∑ z ∈ Z, (maxDegree ends - deg ends z) := Finset.sum_le_sum fun z hz => by
                have hz_nbr : z ∈ nbrs ends x := (Finset.mem_erase.mp (hZ_sub hz)).2
                have hne7 := hno7 z hz_nbr
                have hle7 := deg_le_maxDegree ends z
                omega
            _ ≤ 1 := hsub_le
        have hZ_ne : Z.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, card_edgesTo_eq_sum_mult hloop, Finset.sum_empty] at hE_ge
          omega
        have hZ_card1 : Z.card = 1 := by have := Finset.card_pos.mpr hZ_ne; omega
        obtain ⟨z, hZ_eq⟩ := Finset.card_eq_one.mp hZ_card1
        have hzZ : z ∈ Z := by rw [hZ_eq]; exact Finset.mem_singleton_self z
        have hz_nbr : z ∈ nbrs ends x := (Finset.mem_erase.mp (hZ_sub hzZ)).2
        have hxz : 0 < mult ends x z := mem_nbrs.mp hz_nbr
        have hdz6 : deg ends z = 6 := by
          have hne7 := hno7 z hz_nbr
          have hle7 := deg_le_maxDegree ends z
          rw [hZ_eq, Finset.sum_singleton] at hsub_le
          omega
        have hmult_ge3 : 3 ≤ mult ends x z := by
          rw [hZ_eq, card_edgesTo_eq_sum_mult hloop, Finset.sum_singleton] at hE_ge
          omega
        have hM1z : M1 ends z = 6 := by rw [M1_eq_deg (by omega) (by omega), hdz6]; norm_num
        have hs := send2_ge_of_mLow7_le hloop hx_low hxz (by linarith) (B := 6) (by omega)
          ((lowEdges_card_le_deg ends _ z).trans_eq hdz6)
        have hmult_q : (3 : ℚ) ≤ (mult ends x z : ℚ) := by exact_mod_cast hmult_ge3
        have hsingle : send2 ends z x ≤ ∑ w : Fin n, send2 ends w x :=
          Finset.single_le_sum (f := fun w => send2 ends w x)
            (fun w _ => send2_nonneg ends w x) (Finset.mem_univ z)
        rw [hM1z] at hs
        linarith
      · -- deg y = 6: every neighbor z of x has deg z = 6 and sends ≥ (1/9) * mult x z
        have hdy6 : deg ends y = 6 := by omega
        have hsend_z : ∀ z ∈ nbrs ends x, (mult ends x z : ℚ) * (1 / 9) ≤ send2 ends z x := by
          intro z hz
          have hxz : 0 < mult ends x z := mem_nbrs.mp hz
          have hdz6 : deg ends z = 6 := by
            have := hy_min z hz; have := deg_le_maxDegree ends z; have := hno7 z hz; omega
          have hM1z : M1 ends z = 6 := by rw [M1_eq_deg (by omega) (by omega), hdz6]; norm_num
          have hs := send2_ge_of_mLow7_le hloop hx_low hxz (by linarith) (B := 6) (by omega)
            ((lowEdges_card_le_deg ends _ z).trans_eq hdz6)
          rw [hM1z] at hs; linarith
        have hsum_ge : ∑ z ∈ nbrs ends x, (mult ends x z : ℚ) * (1 / 9) ≤
            ∑ w : Fin n, send2 ends w x :=
          (Finset.sum_le_sum hsend_z).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun w _ _ => send2_nonneg ends w x))
        have hsum_m : (∑ z ∈ nbrs ends x, (mult ends x z : ℚ)) = 5 := by
          have := (deg_eq_sum_mult_nbrs hloop x).symm.trans hdx5; exact_mod_cast this
        rw [← Finset.sum_mul, hsum_m] at hsum_ge
        linarith

end

end CriticalAvgDegLow

/-! ### 10. Main theorem -/

theorem OMA.solution : OMA.R_arxiv_2606_12271_R1.H1 := by
  intro n m ends hloop hΔ3 hΔ8 hcrit _
  by_cases h7 : OMA.S_arxiv_2606_12271.maxDegree ends = 7
  · exact CriticalAvgDegLow.solve_delta_eq_7 hloop hcrit h7
  · exact CriticalAvgDegLow.solve_delta_ne_7 hloop hcrit hΔ3 hΔ8 h7
