import OMAReductions.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1

/-!
# Proof of Bang-Jensen-Yeo k = 2 case for 2-arc-strong tournaments

Credit: @rongou
Reduction R1 credit: @kaitsbox37-pixel
Statement credit: @LAPRAI
Reference: J. Bang-Jensen and A. Yeo, Decomposing k-arc-strong tournaments into strong
spanning subdigraphs, Combinatorica 24 (2004), 331-349; L. Lovasz (1976) proof of Edmonds'
branching theorem.

We prove the stronger result that every 2-arc-strong semicomplete digraph on at least 5
vertices admits a strong arc decomposition, by strong induction on (|V|, |A(D)|):
1. Cut characterizations of IsStrong and IsKArcStrong, submodularity of cuts, and Lovasz's
   inductive proof of Edmonds' k = 2 branching theorem with two (possibly equal) roots.
2. Arc-minimality (deleting redundant 2-cycle arcs) and the non-trivial 2-arc-cut case
   (resolved directly via Edmonds k = 2 in/out-branchings and a 3-case coloring of Y -> X).
3. Base case |V| = 5 (forces the 2-regular 5-tournament R5, split into two 5-cycles).
4. |V| >= 6, 3-arc-strong tournament case (vertex deletion via 2x2 cut-quadrant counting).
5. |V| >= 6, degree-2 case (|O2|, |I2| <= 3 and vertex deletion or single-arc split-off).
-/

open OMA.S_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs

section BangJensenYeoTwo

open Classical

private def IsSemicomplete {V : Type} (D : Digraph V) : Prop :=
  (∀ v, ¬ D.Adj v v) ∧ ∀ u v, u ≠ v → D.Adj u v ∨ D.Adj v u

private def HasDecomp {V : Type} (D : Digraph V) : Prop :=
  ∃ col : V → V → Fin 2, ∀ i : Fin 2,
    IsStrong ({ Adj := fun u v => D.Adj u v ∧ col u v = i } : Digraph V)

private def revD {V : Type} (D : Digraph V) : Digraph V where
  Adj u v := D.Adj v u

private def indD {V : Type} (D : Digraph V) (P : V → Prop) : Digraph (Subtype P) where
  Adj u v := D.Adj u.1 v.1

private def delArc {V : Type} (D : Digraph V) (a b : V) : Digraph V where
  Adj u v := D.Adj u v ∧ ¬ (u = a ∧ v = b)

private def addArc {V : Type} (D : Digraph V) (a b : V) : Digraph V where
  Adj u v := D.Adj u v ∨ (u = a ∧ v = b)

private noncomputable def arcSet {V : Type} [Fintype V] (D : Digraph V) : Finset (V × V) :=
  (Finset.univ : Finset (V × V)).filter (fun e => D.Adj e.1 e.2)

private noncomputable def cutArcs {V : Type} [Fintype V] (D : Digraph V)
    (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter (fun e => D.Adj e.1 e.2)

private noncomputable def cutCard {V : Type} [Fintype V] (D : Digraph V)
    (S T : Finset V) : ℕ :=
  (cutArcs D S T).card

private noncomputable def outCut {V : Type} [Fintype V] (D : Digraph V) (S : Finset V) : ℕ :=
  cutCard D S Sᶜ

private noncomputable def inCut {V : Type} [Fintype V] (D : Digraph V) (S : Finset V) : ℕ :=
  cutCard D Sᶜ S

private noncomputable def outNbrs {V : Type} [Fintype V] (D : Digraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => D.Adj v w)

private noncomputable def inNbrs {V : Type} [Fintype V] (D : Digraph V) (v : V) : Finset V :=
  Finset.univ.filter (fun w => D.Adj w v)

private noncomputable def outDeg {V : Type} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  (outNbrs D v).card

private noncomputable def inDeg {V : Type} [Fintype V] (D : Digraph V) (v : V) : ℕ :=
  (inNbrs D v).card

private lemma isStrong_mono {V : Type} {D₁ D₂ : Digraph V}
    (hsub : ∀ u v, D₁.Adj u v → D₂.Adj u v) (hs : IsStrong D₁) : IsStrong D₂ := by
  intro u v
  exact Relation.ReflTransGen.mono hsub u v (hs u v)

private lemma isStrong_of_root {V : Type} {D : Digraph V} (r : V)
    (hout : ∀ v, Relation.ReflTransGen D.Adj r v)
    (hin : ∀ v, Relation.ReflTransGen D.Adj v r) : IsStrong D := by
  intro u v
  exact (hin u).trans (hout v)

private lemma hasDecomp_of_disjoint {V : Type} {D D₀ D₁ : Digraph V}
    (h₀ : ∀ u v, D₀.Adj u v → D.Adj u v)
    (h₁ : ∀ u v, D₁.Adj u v → D.Adj u v)
    (hdisj : ∀ u v, ¬ (D₀.Adj u v ∧ D₁.Adj u v))
    (hs₀ : IsStrong D₀) (hs₁ : IsStrong D₁) : HasDecomp D := by
  refine ⟨fun u v => if D₀.Adj u v then 0 else 1, fun i => ?_⟩
  fin_cases i
  · exact isStrong_mono (fun u v h => ⟨h₀ u v h, by simp [h]⟩) hs₀
  · exact isStrong_mono (fun u v h =>
      ⟨h₁ u v h, by have hn : ¬ D₀.Adj u v := fun h' => hdisj u v ⟨h', h⟩; simp [hn]⟩) hs₁

private lemma reflTransGen_revD {V : Type} {D : Digraph V} {u v : V} :
    Relation.ReflTransGen (revD D).Adj u v ↔ Relation.ReflTransGen D.Adj v u := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head hbc ih
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head hbc ih

private lemma isStrong_revD {V : Type} {D : Digraph V} :
    IsStrong (revD D) ↔ IsStrong D := by
  constructor
  · intro h u v; exact reflTransGen_revD.mp (h v u)
  · intro h u v; exact reflTransGen_revD.mpr (h v u)

private lemma isSemicomplete_revD {V : Type} {D : Digraph V} (h : IsSemicomplete D) :
    IsSemicomplete (revD D) := by
  refine ⟨h.1, fun u v huv => ?_⟩
  rcases h.2 u v huv with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

private lemma hasDecomp_of_revD {V : Type} {D : Digraph V} (h : HasDecomp (revD D)) :
    HasDecomp D := by
  rcases h with ⟨col, hcol⟩
  refine ⟨fun u v => col v u, fun i => ?_⟩
  have hi := isStrong_revD.mpr (hcol i)
  exact hi

private lemma cutCard_revD {V : Type} [Fintype V] (D : Digraph V) (S T : Finset V) :
    cutCard (revD D) S T = cutCard D T S := by
  unfold cutCard cutArcs
  refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter, Finset.mem_product] at he ⊢
    exact ⟨⟨he.1.2, he.1.1⟩, he.2⟩
  · intro a _ b _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro e he
    rw [Finset.mem_filter, Finset.mem_product] at he
    refine ⟨(e.2, e.1), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨he.1.2, he.1.1⟩, he.2⟩

private lemma inCut_eq_outCut_revD {V : Type} [Fintype V] (D : Digraph V) (S : Finset V) :
    inCut D S = outCut (revD D) S := by
  unfold inCut outCut
  exact (cutCard_revD D S Sᶜ).symm

private lemma outCut_revD {V : Type} [Fintype V] (D : Digraph V) (S : Finset V) :
    outCut (revD D) S = outCut D Sᶜ := by
  unfold outCut
  rw [cutCard_revD, compl_compl]

private lemma cutCard_union_left {V : Type} [Fintype V] (D : Digraph V)
    {S₁ S₂ T : Finset V} (h : Disjoint S₁ S₂) :
    cutCard D (S₁ ∪ S₂) T = cutCard D S₁ T + cutCard D S₂ T := by
  unfold cutCard cutArcs
  rw [Finset.union_product, Finset.filter_union]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro e he1 he2
  simp only [Finset.mem_filter, Finset.mem_product] at he1 he2
  exact Finset.disjoint_left.mp h he1.1.1 he2.1.1

private lemma cutCard_union_right {V : Type} [Fintype V] (D : Digraph V)
    {S T₁ T₂ : Finset V} (h : Disjoint T₁ T₂) :
    cutCard D S (T₁ ∪ T₂) = cutCard D S T₁ + cutCard D S T₂ := by
  unfold cutCard cutArcs
  rw [Finset.product_union, Finset.filter_union]
  apply Finset.card_union_of_disjoint
  rw [Finset.disjoint_left]
  intro e he1 he2
  simp only [Finset.mem_filter, Finset.mem_product] at he1 he2
  exact Finset.disjoint_left.mp h he1.1.2 he2.1.2

private lemma cutCard_mono_left {V : Type} [Fintype V] (D : Digraph V)
    {S₁ S₂ T : Finset V} (h : S₁ ⊆ S₂) :
    cutCard D S₁ T ≤ cutCard D S₂ T := by
  unfold cutCard cutArcs
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
  exact ⟨⟨h he.1.1, he.1.2⟩, he.2⟩

private lemma cutCard_mono_right {V : Type} [Fintype V] (D : Digraph V)
    {S T₁ T₂ : Finset V} (h : T₁ ⊆ T₂) :
    cutCard D S T₁ ≤ cutCard D S T₂ := by
  unfold cutCard cutArcs
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_filter, Finset.mem_product] at he ⊢
  exact ⟨⟨he.1.1, h he.1.2⟩, he.2⟩

private lemma cutCard_pos_iff {V : Type} [Fintype V] (D : Digraph V) (S T : Finset V) :
    0 < cutCard D S T ↔ ∃ u ∈ S, ∃ v ∈ T, D.Adj u v := by
  unfold cutCard cutArcs
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨u, v⟩, h⟩
    simp only [Finset.mem_filter, Finset.mem_product] at h
    exact ⟨u, h.1.1, v, h.1.2, h.2⟩
  · rintro ⟨u, hu, v, hv, hadj⟩
    exact ⟨(u, v), by simp [hu, hv, hadj]⟩

private lemma outCut_submod {V : Type} [Fintype V] (D : Digraph V) (A B : Finset V) :
    outCut D (A ∩ B) + outCut D (A ∪ B) ≤ outCut D A + outCut D B := by
  let I := A ∩ B
  let L := A \ B
  let R := B \ A
  let C := (A ∪ B)ᶜ
  have hIL : Disjoint I L := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [I, L, Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2; exact hx2.2 hx1.2
  have hIR : Disjoint I R := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [I, R, Finset.mem_inter, Finset.mem_sdiff] at hx1 hx2; exact hx2.2 hx1.1
  have hLR : Disjoint L R := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [L, R, Finset.mem_sdiff] at hx1 hx2; exact hx2.2 hx1.1
  have hLC : Disjoint L C := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [L, C, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union] at hx1 hx2
    exact hx2 (Or.inl hx1.1)
  have hRC : Disjoint R C := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [R, C, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union] at hx1 hx2
    exact hx2 (Or.inr hx1.1)
  have hA : A = I ∪ L := by ext x; simp [I, L]; tauto
  have hB : B = I ∪ R := by ext x; simp [I, R]; tauto
  have hAc : Aᶜ = R ∪ C := by ext x; simp [R, C]; tauto
  have hBc : Bᶜ = L ∪ C := by ext x; simp [L, C]; tauto
  have hIc : Iᶜ = L ∪ (R ∪ C) := by ext x; simp [I, L, R, C]; tauto
  have hAB : A ∪ B = I ∪ (L ∪ R) := by ext x; simp [I, L, R]; tauto
  have hL_RC : Disjoint L (R ∪ C) := Finset.disjoint_union_right.mpr ⟨hLR, hLC⟩
  have hI_LR : Disjoint I (L ∪ R) := Finset.disjoint_union_right.mpr ⟨hIL, hIR⟩
  have eA : outCut D A = cutCard D I R + cutCard D I C + cutCard D L R + cutCard D L C := by
    unfold outCut
    rw [hAc, hA, cutCard_union_left D hIL, cutCard_union_right D hRC, cutCard_union_right D hRC]
    omega
  have eB : outCut D B = cutCard D I L + cutCard D I C + cutCard D R L + cutCard D R C := by
    unfold outCut
    rw [hBc, hB, cutCard_union_left D hIR, cutCard_union_right D hLC, cutCard_union_right D hLC]
    omega
  have eI : outCut D I = cutCard D I L + cutCard D I R + cutCard D I C := by
    unfold outCut
    rw [hIc, cutCard_union_right D hL_RC, cutCard_union_right D hRC]
    omega
  have eU : outCut D (A ∪ B) = cutCard D I C + cutCard D L C + cutCard D R C := by
    unfold outCut
    rw [show (A ∪ B)ᶜ = C from rfl, hAB, cutCard_union_left D hI_LR, cutCard_union_left D hLR]
    omega
  change outCut D I + outCut D (A ∪ B) ≤ outCut D A + outCut D B
  omega

private lemma inCut_submod {V : Type} [Fintype V] (D : Digraph V) (A B : Finset V) :
    inCut D (A ∩ B) + inCut D (A ∪ B) ≤ inCut D A + inCut D B := by
  simp only [inCut_eq_outCut_revD]
  exact outCut_submod (revD D) A B

private lemma isStrong_iff_outCut {V : Type} [Fintype V] (D : Digraph V) :
    IsStrong D ↔ ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 1 ≤ outCut D S := by
  constructor
  · intro hs S hne hnu
    rcases hne with ⟨u, hu⟩
    have ⟨v, hv⟩ : ∃ v, v ∉ S := by
      by_contra hall
      push Not at hall
      exact hnu (Finset.eq_univ_iff_forall.mpr hall)
    have hpath := hs u v
    have hex : ∃ a ∈ S, ∃ b ∈ Sᶜ, D.Adj a b := by
      clear hs hnu
      induction hpath with
      | refl => exact absurd hu hv
      | @tail b c _ hbc ih =>
        by_cases hb : b ∈ S
        · exact ⟨b, hb, c, Finset.mem_compl.mpr hv, hbc⟩
        · exact ih hb
    exact Nat.succ_le_of_lt ((cutCard_pos_iff D S Sᶜ).mpr hex)
  · intro hcut u v
    let R : Finset V := Finset.univ.filter (fun w => Relation.ReflTransGen D.Adj u w)
    have huR : u ∈ R := by simp [R, Relation.ReflTransGen.refl]
    have hzero : outCut D R = 0 := by
      by_contra hnz
      have hpos : 0 < cutCard D R Rᶜ := Nat.pos_of_ne_zero hnz
      rcases (cutCard_pos_iff D R Rᶜ).mp hpos with ⟨a, ha, b, hb, hab⟩
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at ha hb
      exact hb (ha.tail hab)
    have hRu : R = Finset.univ := by
      by_contra hnu
      have h1 := hcut R ⟨u, huR⟩ hnu
      omega
    have hvR : v ∈ R := by rw [hRu]; exact Finset.mem_univ v
    simpa [R] using hvR

private lemma isKArcStrong_iff_outCut {V : Type} [Fintype V] (D : Digraph V) (k : ℕ) :
    IsKArcStrong D k ↔ ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → k ≤ outCut D S := by
  constructor
  · intro hk S hne hnu
    by_contra hlt
    push Not at hlt
    have hs := hk (cutArcs D S Sᶜ) hlt
    have h1 := (isStrong_iff_outCut (deleteArcs D (cutArcs D S Sᶜ))).mp hs S hne hnu
    rcases (cutCard_pos_iff _ S Sᶜ).mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1) with ⟨a, ha, b, hb, hab⟩
    exact hab.2 (by simp [cutArcs, ha, hb, hab.1])
  · intro hcut F hFk
    rw [isStrong_iff_outCut]
    intro S hne hnu
    have hle := hcut S hne hnu
    have hlt : F.card < (cutArcs D S Sᶜ).card := lt_of_lt_of_le hFk hle
    have hne' : (cutArcs D S Sᶜ \ F).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : cutArcs D S Sᶜ ⊆ F := Finset.sdiff_eq_empty_iff_subset.mp hempty
      exact not_lt_of_ge (Finset.card_le_card hsub) hlt
    rcases hne' with ⟨⟨a, b⟩, hab⟩
    simp only [Finset.mem_sdiff, cutArcs, Finset.mem_filter, Finset.mem_product] at hab
    exact Nat.succ_le_of_lt ((cutCard_pos_iff (deleteArcs D F) S Sᶜ).mpr
      ⟨a, hab.1.1.1, b, hab.1.1.2, ⟨hab.1.2, hab.2⟩⟩)

private lemma isKArcStrong_revD {V : Type} [Fintype V] (D : Digraph V) (k : ℕ) :
    IsKArcStrong (revD D) k ↔ IsKArcStrong D k := by
  simp only [isKArcStrong_iff_outCut, outCut_revD]
  constructor
  · intro h S hne hnu
    have h1 : Sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hc
      exact hnu (by simpa using congrArg compl hc)
    have h2 : Sᶜ ≠ Finset.univ := by
      intro hc
      rcases hne with ⟨u, hu⟩
      have : u ∈ Sᶜ := by rw [hc]; exact Finset.mem_univ u
      exact Finset.mem_compl.mp this hu
    simpa [compl_compl] using h Sᶜ h1 h2
  · intro h S hne hnu
    have h1 : Sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hc
      exact hnu (by simpa using congrArg compl hc)
    have h2 : Sᶜ ≠ Finset.univ := by
      intro hc
      rcases hne with ⟨u, hu⟩
      have : u ∈ Sᶜ := by rw [hc]; exact Finset.mem_univ u
      exact Finset.mem_compl.mp this hu
    exact h Sᶜ h1 h2

private lemma isKArcStrong_iff_inCut {V : Type} [Fintype V] (D : Digraph V) (k : ℕ) :
    IsKArcStrong D k ↔ ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → k ≤ inCut D S := by
  rw [← isKArcStrong_revD D k, isKArcStrong_iff_outCut]
  simp only [inCut_eq_outCut_revD]

private lemma outCut_singleton {V : Type} [Fintype V] (D : Digraph V) (v : V)
    (hirr : ¬ D.Adj v v) : outCut D {v} = outDeg D v := by
  unfold outCut cutCard cutArcs outDeg outNbrs
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.mem_compl] at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← he.1.1]; exact he.2
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at ha hb
    exact Prod.ext (ha.1.1.trans hb.1.1.symm) h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hne : w ≠ v := fun h => hirr (h ▸ hw)
    refine ⟨(v, w), ?_, rfl⟩
    simp [hne, hw]

private lemma inCut_singleton {V : Type} [Fintype V] (D : Digraph V) (v : V)
    (hirr : ¬ D.Adj v v) : inCut D {v} = inDeg D v := by
  rw [inCut_eq_outCut_revD, outCut_singleton (revD D) v hirr]
  rfl

private lemma outDeg_ge_of_isKArcStrong {V : Type} [Fintype V] (D : Digraph V) (k : ℕ)
    (hirr : ∀ v, ¬ D.Adj v v) (hk : IsKArcStrong D k) (hcard : 2 ≤ Fintype.card V) (v : V) :
    k ≤ outDeg D v := by
  rw [← outCut_singleton D v (hirr v)]
  apply (isKArcStrong_iff_outCut D k).mp hk {v} (Finset.singleton_nonempty v)
  intro huniv
  have h1 : ({v} : Finset V).card = Fintype.card V := by rw [huniv, Finset.card_univ]
  simp only [Finset.card_singleton] at h1
  omega

private lemma inDeg_ge_of_isKArcStrong {V : Type} [Fintype V] (D : Digraph V) (k : ℕ)
    (hirr : ∀ v, ¬ D.Adj v v) (hk : IsKArcStrong D k) (hcard : 2 ≤ Fintype.card V) (v : V) :
    k ≤ inDeg D v := by
  have hk' := (isKArcStrong_revD D k).mpr hk
  exact outDeg_ge_of_isKArcStrong (revD D) k hirr hk' hcard v

private lemma cutCard_delArc {V : Type} [Fintype V] (D : Digraph V) (a b : V)
    (S T : Finset V) (hab : D.Adj a b) :
    cutCard (delArc D a b) S T + (if a ∈ S ∧ b ∈ T then 1 else 0) = cutCard D S T := by
  unfold cutCard cutArcs
  by_cases hmem : a ∈ S ∧ b ∈ T
  · rw [if_pos hmem]
    have he : (a, b) ∈ (S ×ˢ T).filter (fun e => D.Adj e.1 e.2) := by
      simp [hmem.1, hmem.2, hab]
    have heq : (S ×ˢ T).filter (fun e => (delArc D a b).Adj e.1 e.2) =
        ((S ×ˢ T).filter (fun e => D.Adj e.1 e.2)).erase (a, b) := by
      ext ⟨u, v⟩
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter, Finset.mem_product, ne_eq,
        Prod.mk.injEq]
      dsimp only [delArc]
      tauto
    rw [heq, Finset.card_erase_add_one he]
  · rw [if_neg hmem, add_zero]
    congr 1
    ext ⟨u, v⟩
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
    dsimp only [delArc]
    constructor
    · intro h; exact ⟨h.1, h.2.1⟩
    · intro h
      refine ⟨h.1, h.2, ?_⟩
      rintro ⟨rfl, rfl⟩
      exact hmem h.1

private lemma inCut_delArc {V : Type} [Fintype V] (D : Digraph V) (a b : V)
    (S : Finset V) (hab : D.Adj a b) :
    inCut (delArc D a b) S + (if a ∉ S ∧ b ∈ S then 1 else 0) = inCut D S := by
  unfold inCut
  simpa [Finset.mem_compl] using cutCard_delArc D a b Sᶜ S hab

-- Lovasz's (1976) inductive proof of Edmonds' k = 2 out-branching theorem with two roots r₁, r₂
private lemma edmonds_two_out {W : Type} [Fintype W] (H : Digraph W) (r₁ r₂ : W)
    (hcut : ∀ S : Finset W, S.Nonempty →
      inCut H S + (if r₁ ∈ S then 1 else 0) + (if r₂ ∈ S then 1 else 0) ≥ 2) :
    ∃ (B₁ B₂ : Digraph W),
      (∀ u v, B₁.Adj u v → H.Adj u v) ∧
      (∀ u v, B₂.Adj u v → H.Adj u v) ∧
      (∀ u v, ¬ (B₁.Adj u v ∧ B₂.Adj u v)) ∧
      (∀ w, Relation.ReflTransGen B₁.Adj r₁ w) ∧
      (∀ w, Relation.ReflTransGen B₂.Adj r₂ w) := by
  suffices hstep : ∀ n : ℕ, ∀ (R₁ : Finset W) (F₁ H' : Digraph W),
      Fintype.card W - R₁.card = n →
      r₁ ∈ R₁ →
      (∀ u v, F₁.Adj u v → H.Adj u v) →
      (∀ u v, H'.Adj u v → H.Adj u v) →
      (∀ u v, ¬ (F₁.Adj u v ∧ H'.Adj u v)) →
      (∀ w ∈ R₁, Relation.ReflTransGen F₁.Adj r₁ w) →
      (∀ S : Finset W, S.Nonempty →
        inCut H' S + (if (R₁ ∩ S).Nonempty then 1 else 0) + (if r₂ ∈ S then 1 else 0) ≥ 2) →
      ∃ (B₁ B₂ : Digraph W),
        (∀ u v, B₁.Adj u v → H.Adj u v) ∧
        (∀ u v, B₂.Adj u v → H.Adj u v) ∧
        (∀ u v, ¬ (B₁.Adj u v ∧ B₂.Adj u v)) ∧
        (∀ w, Relation.ReflTransGen B₁.Adj r₁ w) ∧
        (∀ w, Relation.ReflTransGen B₂.Adj r₂ w) by
    refine hstep (Fintype.card W - ({r₁} : Finset W).card) {r₁} { Adj := fun _ _ => False } H
      rfl (Finset.mem_singleton_self r₁) (fun _ _ h => h.elim) (fun _ _ h => h)
      (fun _ _ h => h.1) (fun w hw => by rw [Finset.mem_singleton.mp hw]) ?_
    intro S hS
    have heq : (({r₁} ∩ S).Nonempty) ↔ r₁ ∈ S := by
      constructor
      · rintro ⟨x, hx⟩; rw [Finset.mem_inter, Finset.mem_singleton] at hx; exact hx.1 ▸ hx.2
      · intro hr; exact ⟨r₁, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self r₁, hr⟩⟩
    simpa [heq] using hcut S hS
  intro n
  induction n with
  | zero =>
    intro R₁ F₁ H' hcard _ hF₁ hH' hdisj hreach hinv
    have hR₁_univ : R₁ = Finset.univ := by
      have hle : R₁.card ≤ Fintype.card W := Finset.card_le_univ R₁
      have heq : R₁.card = Fintype.card W := by omega
      exact Finset.eq_univ_of_card R₁ heq
    refine ⟨F₁, H', hF₁, hH', hdisj, fun w => hreach w (hR₁_univ ▸ Finset.mem_univ w), ?_⟩
    intro w
    let Q : Finset W := Finset.univ.filter (fun x => Relation.ReflTransGen H'.Adj r₂ x)
    have hr₂Q : r₂ ∈ Q := by simp [Q, Relation.ReflTransGen.refl]
    by_contra hnot
    have hQc_ne : Qᶜ.Nonempty := ⟨w, by simp [Q, hnot]⟩
    have hr₂_not : r₂ ∉ Qᶜ := by simp [hr₂Q]
    have hmeet : (R₁ ∩ Qᶜ).Nonempty := by
      rw [hR₁_univ, Finset.univ_inter]; exact hQc_ne
    have h1 := hinv Qᶜ hQc_ne
    rw [if_pos hmeet, if_neg hr₂_not] at h1
    have hpos : 0 < cutCard H' (Qᶜ)ᶜ Qᶜ := by
      unfold inCut at h1; omega
    rcases (cutCard_pos_iff H' (Qᶜ)ᶜ Qᶜ).mp hpos with ⟨a, ha, b, hb, hab⟩
    rw [compl_compl] at ha
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at ha hb
    exact hb (ha.tail hab)
  | succ m ih =>
    intro R₁ F₁ H' hcard hr₁ hF₁ hH' hdisj hreach hinv
    have hR₁_lt : R₁.card < Fintype.card W := by
      have hle : R₁.card ≤ Fintype.card W := Finset.card_le_univ R₁
      omega
    have hR₁_nu : R₁ ≠ Finset.univ := by
      intro hu; rw [hu, Finset.card_univ] at hR₁_lt; exact lt_irrefl _ hR₁_lt
    -- Define tight sets T: T nonempty, T meets R₁, r₂ ∉ T, inCut H' T = 1, and T \ R₁ nonempty
    let isTight (T : Finset W) : Prop :=
      (R₁ ∩ T).Nonempty ∧ (T \ R₁).Nonempty ∧ r₂ ∉ T ∧ inCut H' T = 1
    -- Helper: once we find an arc (u, v) in H' with u ∈ R₁, v ∉ R₁ preserving hinv, we finish via ih
    have step_with_arc : ∀ u v : W, u ∈ R₁ → v ∉ R₁ → H'.Adj u v →
        (∀ S : Finset W, S.Nonempty → (R₁ ∩ S).Nonempty → r₂ ∉ S → u ∉ S → v ∈ S →
          2 ≤ inCut H' S) →
        ∃ (B₁ B₂ : Digraph W),
          (∀ x y, B₁.Adj x y → H.Adj x y) ∧
          (∀ x y, B₂.Adj x y → H.Adj x y) ∧
          (∀ x y, ¬ (B₁.Adj x y ∧ B₂.Adj x y)) ∧
          (∀ w, Relation.ReflTransGen B₁.Adj r₁ w) ∧
          (∀ w, Relation.ReflTransGen B₂.Adj r₂ w) := by
      intro u v hu hv huv hsafe
      let R₁' := insert v R₁
      let F₁' := addArc F₁ u v
      let H'' := delArc H' u v
      have hcard' : Fintype.card W - R₁'.card = m := by
        rw [Finset.card_insert_of_notMem hv]; omega
      refine ih R₁' F₁' H'' hcard' (Finset.mem_insert_of_mem hr₁) ?_ ?_ ?_ ?_ ?_
      · intro x y hxy
        rcases hxy with hxy | ⟨rfl, rfl⟩
        · exact hF₁ x y hxy
        · exact hH' x y huv
      · intro x y hxy; exact hH' x y hxy.1
      · intro x y ⟨h1, h2⟩
        rcases h1 with h1 | ⟨rfl, rfl⟩
        · exact hdisj x y ⟨h1, h2.1⟩
        · exact h2.2 ⟨rfl, rfl⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact (Relation.ReflTransGen.mono (fun x y h => Or.inl h) _ _ (hreach u hu)).tail
            (Or.inr ⟨rfl, rfl⟩)
        · exact Relation.ReflTransGen.mono (fun x y h => Or.inl h) _ _ (hreach w hw')
      · intro S hS
        dsimp only [H'']
        have hdel := inCut_delArc H' u v S huv
        have hbase := hinv S hS
        by_cases hcross : u ∉ S ∧ v ∈ S
        · rw [if_pos hcross] at hdel
          have hmeet' : (R₁' ∩ S).Nonempty :=
            ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v R₁, hcross.2⟩⟩
          rw [if_pos hmeet']
          by_cases hr₂S : r₂ ∈ S
          · rw [if_pos hr₂S]; omega
          · rw [if_neg hr₂S]
            by_cases hmeet : (R₁ ∩ S).Nonempty
            · have h2 := hsafe S hS hmeet hr₂S hcross.1 hcross.2
              omega
            · rw [if_neg hmeet, if_neg hr₂S] at hbase
              omega
        · rw [if_neg hcross, add_zero] at hdel
          rw [hdel]
          have hmono : (if (R₁ ∩ S).Nonempty then 1 else 0) ≤
              (if (R₁' ∩ S).Nonempty then 1 else 0) := by
            by_cases hmeet : (R₁ ∩ S).Nonempty
            · rcases hmeet with ⟨x, hx⟩
              rw [if_pos ⟨x, hx⟩, if_pos ⟨x, Finset.mem_inter.mpr
                ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩]
            · rw [if_neg hmeet]; exact Nat.zero_le _
          omega
    by_cases hex : ∃ T : Finset W, isTight T
    · -- Pick a tight set T of minimum cardinality
      let cands := (Finset.univ : Finset (Finset W)).filter isTight
      have hcne : cands.Nonempty := by
        rcases hex with ⟨T, hT⟩
        exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
      rcases Finset.exists_min_image cands Finset.card hcne with ⟨T, hTc, hTmin⟩
      have hT : isTight T := (Finset.mem_filter.mp hTc).2
      rcases hT with ⟨hTmeet, hTsdiff, hTr₂, hTcut⟩
      -- S₀ = T \ R₁ has inCut H' S₀ ≥ 2, while inCut H' T = 1, so some arc goes from R₁ ∩ T to T \ R₁
      let S₀ := T \ R₁
      have hS₀_disj : ¬ (R₁ ∩ S₀).Nonempty := by
        rintro ⟨x, hx⟩
        simp only [S₀, Finset.mem_inter, Finset.mem_sdiff] at hx
        exact hx.2.2 hx.1
      have hS₀_r₂ : r₂ ∉ S₀ := fun h => hTr₂ (Finset.mem_sdiff.mp h).1
      have hS₀_cut : 2 ≤ inCut H' S₀ := by
        have h := hinv S₀ hTsdiff
        rw [if_neg hS₀_disj, if_neg hS₀_r₂] at h
        omega
      have hS₀c : S₀ᶜ = Tᶜ ∪ (R₁ ∩ T) := by
        ext x; simp [S₀]; tauto
      have hdisj_c : Disjoint Tᶜ (R₁ ∩ T) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact (Finset.mem_compl.mp hx1) (Finset.mem_inter.mp hx2).2
      have hsplit : inCut H' S₀ = cutCard H' Tᶜ S₀ + cutCard H' (R₁ ∩ T) S₀ := by
        unfold inCut
        rw [hS₀c, cutCard_union_left H' hdisj_c]
      have hle1 : cutCard H' Tᶜ S₀ ≤ inCut H' T :=
        cutCard_mono_right H' Finset.sdiff_subset
      have hpos : 0 < cutCard H' (R₁ ∩ T) S₀ := by omega
      rcases (cutCard_pos_iff H' (R₁ ∩ T) S₀).mp hpos with ⟨u, hu, v, hv, huv⟩
      have huR : u ∈ R₁ := (Finset.mem_inter.mp hu).1
      have huT : u ∈ T := (Finset.mem_inter.mp hu).2
      have hvT : v ∈ T := (Finset.mem_sdiff.mp hv).1
      have hvR : v ∉ R₁ := (Finset.mem_sdiff.mp hv).2
      refine step_with_arc u v huR hvR huv ?_
      intro S _ hSmeet hSr₂ huS hvS
      by_contra hlt
      push Not at hlt
      have hS1 : inCut H' S = 1 := by
        have h := hinv S ⟨v, hvS⟩
        rw [if_pos hSmeet, if_neg hSr₂] at h
        omega
      have hsub := inCut_submod H' S T
      have hST_ne : (S ∩ T).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvS, hvT⟩⟩
      have hST_sdiff : ((S ∩ T) \ R₁).Nonempty :=
        ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvS, hvT⟩, hvR⟩⟩
      have hU_r₂ : r₂ ∉ S ∪ T := by
        intro h; rcases Finset.mem_union.mp h with h1 | h2
        · exact hSr₂ h1
        · exact hTr₂ h2
      have hU_meet : (R₁ ∩ (S ∪ T)).Nonempty := by
        rcases hTmeet with ⟨x, hx⟩
        exact ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
          Finset.mem_union_right S (Finset.mem_inter.mp hx).2⟩⟩
      have hU_cut : 1 ≤ inCut H' (S ∪ T) := by
        have h := hinv (S ∪ T) ⟨v, Finset.mem_union_left T hvS⟩
        rw [if_pos hU_meet, if_neg hU_r₂] at h
        omega
      have hI_r₂ : r₂ ∉ S ∩ T := fun h => hTr₂ (Finset.mem_inter.mp h).2
      have hI_le : inCut H' (S ∩ T) ≤ 1 := by omega
      have hI_meet : (R₁ ∩ (S ∩ T)).Nonempty := by
        by_contra hno
        have h := hinv (S ∩ T) hST_ne
        rw [if_neg hno, if_neg hI_r₂] at h
        omega
      have hI_ge : 1 ≤ inCut H' (S ∩ T) := by
        have h := hinv (S ∩ T) hST_ne
        rw [if_pos hI_meet, if_neg hI_r₂] at h
        omega
      have hI_tight : isTight (S ∩ T) := ⟨hI_meet, hST_sdiff, hI_r₂, by omega⟩
      have hcard_le := hTmin (S ∩ T) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_tight⟩)
      have hcard_lt : (S ∩ T).card < T.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_right, ?_⟩
        intro heq
        have : u ∈ S ∩ T := heq.symm ▸ huT
        exact huS (Finset.mem_inter.mp this).1
      omega
    · -- No tight set has T \ R₁ nonempty: any arc from R₁ to R₁ᶜ works!
      have hRc_ne : R₁ᶜ.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hc
        exact hR₁_nu (by simpa using congrArg compl hc)
      have hRc_disj : ¬ (R₁ ∩ R₁ᶜ).Nonempty := by simp
      have hRc_cut : 1 ≤ inCut H' R₁ᶜ := by
        have h := hinv R₁ᶜ hRc_ne
        rw [if_neg hRc_disj] at h
        by_cases hr₂ : r₂ ∈ R₁ᶜ
        · rw [if_pos hr₂] at h; omega
        · rw [if_neg hr₂] at h; omega
      have hpos : 0 < cutCard H' R₁ R₁ᶜ := by
        unfold inCut at hRc_cut; rw [compl_compl] at hRc_cut; omega
      rcases (cutCard_pos_iff H' R₁ R₁ᶜ).mp hpos with ⟨u, hu, v, hv, huv⟩
      have hvR : v ∉ R₁ := Finset.mem_compl.mp hv
      refine step_with_arc u v hu hvR huv ?_
      intro S _ hSmeet hSr₂ _ hvS
      by_contra hlt
      push Not at hlt
      have hS1 : inCut H' S = 1 := by
        have h := hinv S ⟨v, hvS⟩
        rw [if_pos hSmeet, if_neg hSr₂] at h
        omega
      exact hex ⟨S, hSmeet, ⟨v, Finset.mem_sdiff.mpr ⟨hvS, hvR⟩⟩, hSr₂, hS1⟩

private lemma edmonds_two_in {W : Type} [Fintype W] (H : Digraph W) (r₁ r₂ : W)
    (hcut : ∀ S : Finset W, S.Nonempty →
      outCut H S + (if r₁ ∈ S then 1 else 0) + (if r₂ ∈ S then 1 else 0) ≥ 2) :
    ∃ (B₁ B₂ : Digraph W),
      (∀ u v, B₁.Adj u v → H.Adj u v) ∧
      (∀ u v, B₂.Adj u v → H.Adj u v) ∧
      (∀ u v, ¬ (B₁.Adj u v ∧ B₂.Adj u v)) ∧
      (∀ w, Relation.ReflTransGen B₁.Adj w r₁) ∧
      (∀ w, Relation.ReflTransGen B₂.Adj w r₂) := by
  have hcut' : ∀ S : Finset W, S.Nonempty →
      inCut (revD H) S + (if r₁ ∈ S then 1 else 0) + (if r₂ ∈ S then 1 else 0) ≥ 2 := by
    intro S hS
    rw [inCut_eq_outCut_revD]
    simpa [revD] using hcut S hS
  rcases edmonds_two_out (revD H) r₁ r₂ hcut' with ⟨B₁, B₂, h1, h2, hdisj, hr1, hr2⟩
  refine ⟨revD B₁, revD B₂, fun u v h => h1 v u h, fun u v h => h2 v u h,
    fun u v ⟨ha, hb⟩ => hdisj v u ⟨ha, hb⟩,
    fun w => reflTransGen_revD.mp (hr1 w),
    fun w => reflTransGen_revD.mp (hr2 w)⟩

-- Degree and semicomplete counting helpers

private lemma cutCard_semicomplete {V : Type} [Fintype V] (D : Digraph V)
    (hS : IsSemicomplete D) {A B : Finset V} (hdisj : Disjoint A B) :
    A.card * B.card ≤ cutCard D A B + cutCard D B A := by
  have hsub : A ×ˢ B ⊆ cutArcs D A B ∪ (cutArcs D B A).image Prod.swap := by
    intro ⟨a, b⟩ hab
    rw [Finset.mem_product] at hab
    have hne : a ≠ b := fun h => Finset.disjoint_left.mp hdisj hab.1 (h ▸ hab.2)
    rcases hS.2 a b hne with h1 | h2
    · exact Finset.mem_union_left _ (by simp [cutArcs, hab.1, hab.2, h1])
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b, a), ?_, rfl⟩)
      simp [cutArcs, hab.1, hab.2, h2]
  calc A.card * B.card = (A ×ˢ B).card := (Finset.card_product A B).symm
    _ ≤ (cutArcs D A B ∪ (cutArcs D B A).image Prod.swap).card := Finset.card_le_card hsub
    _ ≤ (cutArcs D A B).card + ((cutArcs D B A).image Prod.swap).card := Finset.card_union_le _ _
    _ ≤ cutCard D A B + cutCard D B A :=
      Nat.add_le_add_left Finset.card_image_le _

private lemma cutCard_univ_right {V : Type} [Fintype V] (D : Digraph V) (S : Finset V) :
    ∑ v ∈ S, outDeg D v = cutCard D S Finset.univ := by
  unfold cutCard cutArcs outDeg outNbrs
  simp only [Finset.card_filter, Finset.sum_product]

private lemma sum_outDeg_eq {V : Type} [Fintype V] (D : Digraph V) (S : Finset V) :
    ∑ v ∈ S, outDeg D v = cutCard D S S + outCut D S := by
  rw [cutCard_univ_right]
  unfold outCut
  rw [← cutCard_union_right D disjoint_compl_right, Finset.union_compl]

private lemma sum_inDeg_eq {V : Type} [Fintype V] (D : Digraph V) (S : Finset V) :
    ∑ v ∈ S, inDeg D v = cutCard D S S + inCut D S := by
  have h := sum_outDeg_eq (revD D) S
  rw [cutCard_revD, ← inCut_eq_outCut_revD] at h
  exact h

private lemma outDeg_add_inDeg_ge {V : Type} [Fintype V] (D : Digraph V)
    (hS : IsSemicomplete D) (v : V) :
    Fintype.card V - 1 ≤ outDeg D v + inDeg D v := by
  have hsub : (Finset.univ.erase v) ⊆ outNbrs D v ∪ inNbrs D v := by
    intro w hw
    have hne : w ≠ v := (Finset.mem_erase.mp hw).1
    rcases hS.2 v w hne.symm with h1 | h2
    · exact Finset.mem_union_left _ (by simp [outNbrs, h1])
    · exact Finset.mem_union_right _ (by simp [inNbrs, h2])
  have hcard : (Finset.univ.erase v).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  calc Fintype.card V - 1 = (Finset.univ.erase v).card := hcard.symm
    _ ≤ (outNbrs D v ∪ inNbrs D v).card := Finset.card_le_card hsub
    _ ≤ outDeg D v + inDeg D v := Finset.card_union_le _ _

private lemma outDeg_add_inDeg_ge_of_twoCycle {V : Type} [Fintype V] (D : Digraph V)
    (hS : IsSemicomplete D) {u w : V} (h1 : D.Adj u w) (h2 : D.Adj w u) :
    Fintype.card V ≤ outDeg D u + inDeg D u := by
  have hsub : (Finset.univ.erase u) ⊆ outNbrs D u ∪ inNbrs D u := by
    intro x hx
    have hne : x ≠ u := (Finset.mem_erase.mp hx).1
    rcases hS.2 u x hne.symm with ha | hb
    · exact Finset.mem_union_left _ (by simp [outNbrs, ha])
    · exact Finset.mem_union_right _ (by simp [inNbrs, hb])
  have hw_inter : w ∈ outNbrs D u ∩ inNbrs D u :=
    Finset.mem_inter.mpr ⟨by simp [outNbrs, h1], by simp [inNbrs, h2]⟩
  have hinter : 1 ≤ (outNbrs D u ∩ inNbrs D u).card := Finset.card_pos.mpr ⟨w, hw_inter⟩
  have hcard : (Finset.univ.erase u).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hunion := Finset.card_union_add_card_inter (outNbrs D u) (inNbrs D u)
  have hle := Finset.card_le_card hsub
  unfold outDeg inDeg
  omega

private lemma cutCard_self_tournament {V : Type} [Fintype V] (D : Digraph V) (S : Finset V)
    (hirr : ∀ v ∈ S, ¬ D.Adj v v)
    (ht : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (D.Adj u v ↔ ¬ D.Adj v u)) :
    2 * cutCard D S S = S.card * (S.card - 1) := by
  let A := cutArcs D S S
  let B := A.image Prod.swap
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    simp only [A, cutArcs, Finset.mem_filter, Finset.mem_product] at h1
    rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hab, heq⟩
    simp only [A, cutArcs, Finset.mem_filter, Finset.mem_product] at hab
    have hba : (b, a) = (u, v) := heq
    rcases Prod.mk.inj hba with ⟨rfl, rfl⟩
    have hne : b ≠ a := fun h => hirr b hab.1.2 (h ▸ h1.2)
    exact ((ht b hab.1.2 a hab.1.1 hne).mp h1.2) hab.2
  have hunion : A ∪ B = (S ×ˢ S).filter (fun e => e.1 ≠ e.2) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, Finset.mem_image, A, B, cutArcs, Finset.mem_filter,
      Finset.mem_product, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro (⟨⟨hu, hv⟩, hadj⟩ | ⟨a, b, ⟨⟨ha, hb⟩, hadj⟩, rfl, rfl⟩)
      · exact ⟨⟨hu, hv⟩, fun h => hirr u hu (h ▸ hadj)⟩
      · exact ⟨⟨hb, ha⟩, fun h => hirr b hb (h ▸ hadj)⟩
    · rintro ⟨⟨hu, hv⟩, hne⟩
      by_cases hadj : D.Adj u v
      · exact Or.inl ⟨⟨hu, hv⟩, hadj⟩
      · refine Or.inr ⟨v, u, ⟨⟨hv, hu⟩, ?_⟩, rfl, rfl⟩
        by_contra hno
        exact hadj ((ht u hu v hv hne).mpr hno)
  have hBcard : B.card = A.card := Finset.card_image_of_injective A Prod.swap_injective
  have hAB : (A ∪ B).card = 2 * A.card := by
    rw [Finset.card_union_of_disjoint hdisj, hBcard]; omega
  have hoff : ((S ×ˢ S).filter (fun e => e.1 ≠ e.2)).card = S.card * S.card - S.card := by
    have hdiag : ((S ×ˢ S).filter (fun e => e.1 = e.2)).card = S.card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        exact Prod.ext h (ha'.symm.trans (h.trans hb'))
      · intro v hv; exact ⟨(v, v), by simp [hv], rfl⟩
    have hpart : ((S ×ˢ S).filter (fun e => e.1 = e.2)).card +
        ((S ×ˢ S).filter (fun e => e.1 ≠ e.2)).card = (S ×ˢ S).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext e
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      · rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [Finset.card_product, hdiag] at hpart
    omega
  rw [hunion, hoff] at hAB
  change 2 * A.card = S.card * (S.card - 1)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

private lemma cutCard_pair_twoCycle {V : Type} [Fintype V] (D : Digraph V)
    (hirr : ∀ v, ¬ D.Adj v v) {u w : V} (hne : u ≠ w) (h1 : D.Adj u w) (h2 : D.Adj w u) :
    cutCard D {u, w} {u, w} = 2 := by
  have heq : cutArcs D {u, w} {u, w} = {(u, w), (w, u)} := by
    ext ⟨a, b⟩
    simp only [cutArcs, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hadj⟩
      · exact absurd hadj (hirr _)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd hadj (hirr _)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, h1⟩
      · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, h2⟩
  unfold cutCard
  rw [heq, Finset.card_pair]
  intro h
  exact hne (Prod.mk.inj h).1

-- Step 2: Non-trivial 2-arc-cut theorem for 2-arc-strong semicomplete digraphs with |V| ≥ 5

private lemma lift_reflTransGen {V : Type} {P : V → Prop} {B : Digraph (Subtype P)}
    {D : Digraph V} (h : ∀ u v : Subtype P, B.Adj u v → D.Adj u.1 v.1)
    {a b : Subtype P} (hp : Relation.ReflTransGen B.Adj a b) :
    Relation.ReflTransGen D.Adj a.1 b.1 := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

private lemma decomp_of_twoCut_ge_three {V : Type} [Fintype V] (D : Digraph V)
    (hS : IsSemicomplete D) (h2 : IsKArcStrong D 2)
    (X : Finset V) (hX3 : 3 ≤ X.card) (hY2 : 2 ≤ Xᶜ.card) (hcut : outCut D X = 2) :
    HasDecomp D := by
  let Y := Xᶜ
  have hcut_arcs : (cutArcs D X Y).card = 2 := hcut
  rcases Finset.card_eq_two.mp hcut_arcs with ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩, hne12, harcs⟩
  have hmem1 : (x₁, y₁) ∈ cutArcs D X Y := by rw [harcs]; simp
  have hmem2 : (x₂, y₂) ∈ cutArcs D X Y := by rw [harcs]; simp
  simp only [cutArcs, Finset.mem_filter, Finset.mem_product] at hmem1 hmem2
  rcases hmem1 with ⟨⟨hx₁, hy₁⟩, hadj1⟩
  rcases hmem2 with ⟨⟨hx₂, hy₂⟩, hadj2⟩
  -- Every pair (y, x) ∈ Y × X with (x, y) ∉ {(x₁, y₁), (x₂, y₂)} has D.Adj y x
  have hYX : ∀ y ∈ Y, ∀ x ∈ X, (x, y) ≠ (x₁, y₁) → (x, y) ≠ (x₂, y₂) → D.Adj y x := by
    intro y hy x hx hne1 hne2
    have hxy_ne : x ≠ y := fun h => (Finset.mem_compl.mp hy) (h ▸ hx)
    rcases hS.2 x y hxy_ne with hfwd | hbwd
    · exfalso
      have hmem : (x, y) ∈ cutArcs D X Y := by simp [cutArcs, hx, hy, hfwd]
      rw [harcs, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact hne1 h1
      · exact hne2 h2
    · exact hbwd
  -- Edmonds k = 2 in-branchings on X with roots x₁, x₂
  let HX := indD D (fun v => v ∈ X)
  have hX_cut : ∀ S : Finset {v // v ∈ X}, S.Nonempty →
      outCut HX S + (if (⟨x₁, hx₁⟩ : {v // v ∈ X}) ∈ S then 1 else 0) +
        (if (⟨x₂, hx₂⟩ : {v // v ∈ X}) ∈ S then 1 else 0) ≥ 2 := by
    intro S hSne
    let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS'_sub : S' ⊆ X := by
      intro v hv
      rcases Finset.mem_map.mp hv with ⟨a, _, rfl⟩
      exact a.2
    have hS'_ne : S'.Nonempty := by
      rcases hSne with ⟨a, ha⟩
      exact ⟨a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
    have hS'_nu : S' ≠ Finset.univ := by
      intro hu
      have hXuniv : X = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr (fun x => hS'_sub (hu ▸ Finset.mem_univ x))
      have hY0 : Xᶜ.card = 0 := by simp [hXuniv]
      omega
    have h2S' : 2 ≤ outCut D S' := (isKArcStrong_iff_outCut D 2).mp h2 S' hS'_ne hS'_nu
    have hS'c : S'ᶜ = (X \ S') ∪ Y := by
      ext v
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Y]
      constructor
      · intro hv
        by_cases hvX : v ∈ X
        · exact Or.inl ⟨hvX, hv⟩
        · exact Or.inr hvX
      · rintro (⟨_, hv⟩ | hvX)
        · exact hv
        · intro hvS'; exact hvX (hS'_sub hvS')
    have hdisj : Disjoint (X \ S') Y := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_compl.mp h2) (Finset.mem_sdiff.mp h1).1
    have hsplit : outCut D S' = cutCard D S' (X \ S') + cutCard D S' Y := by
      unfold outCut; rw [hS'c, cutCard_union_right D hdisj]
    have hcard_in : cutCard D S' (X \ S') = outCut HX S := by
      unfold outCut cutCard cutArcs
      refine Finset.card_bij (fun e he =>
        (⟨e.1, hS'_sub (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1⟩,
         ⟨e.2, (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2).1⟩))
        ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at he ⊢
        refine ⟨⟨?_, ?_⟩, he.2⟩
        · rcases Finset.mem_map.mp he.1.1 with ⟨a, ha, hae⟩
          have : a = ⟨e.1, hS'_sub he.1.1⟩ := Subtype.ext hae
          exact this ▸ ha
        · intro hmem
          exact (Finset.mem_sdiff.mp he.1.2).2 (Finset.mem_map.mpr ⟨_, hmem, rfl⟩)
      · intro a _ b _ h
        have h1 := congrArg (fun p => p.1.1) h
        have h2 := congrArg (fun p => p.2.1) h
        exact Prod.ext h1 h2
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hab
        refine ⟨(a.1, b.1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
          refine ⟨⟨Finset.mem_map.mpr ⟨a, hab.1.1, rfl⟩, b.2, ?_⟩, hab.2⟩
          intro hmem
          rcases Finset.mem_map.mp hmem with ⟨c, hc, hce⟩
          exact hab.1.2 ((Subtype.ext hce) ▸ hc)
        · rfl
    have hcard_cross : cutCard D S' Y ≤
        (if (⟨x₁, hx₁⟩ : {v // v ∈ X}) ∈ S then 1 else 0) +
        (if (⟨x₂, hx₂⟩ : {v // v ∈ X}) ∈ S then 1 else 0) := by
      let A₁ : Finset (V × V) := if (⟨x₁, hx₁⟩ : {v // v ∈ X}) ∈ S then {(x₁, y₁)} else ∅
      let A₂ : Finset (V × V) := if (⟨x₂, hx₂⟩ : {v // v ∈ X}) ∈ S then {(x₂, y₂)} else ∅
      have hsub : cutArcs D S' Y ⊆ A₁ ∪ A₂ := by
        intro e he
        have heXY : e ∈ cutArcs D X Y := by
          simp only [cutArcs, Finset.mem_filter, Finset.mem_product] at he ⊢
          exact ⟨⟨hS'_sub he.1.1, he.1.2⟩, he.2⟩
        rw [harcs, Finset.mem_insert, Finset.mem_singleton] at heXY
        have he1 : e.1 ∈ S' := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
        rcases Finset.mem_map.mp he1 with ⟨a, ha, hae⟩
        simp only [Function.Embedding.coeFn_mk] at hae
        rcases heXY with rfl | rfl
        · have hx1S : (⟨x₁, hx₁⟩ : {v // v ∈ X}) ∈ S :=
            (Subtype.ext (a1 := a) (a2 := ⟨x₁, hx₁⟩) hae) ▸ ha
          exact Finset.mem_union_left _ (by simp [A₁, hx1S])
        · have hx2S : (⟨x₂, hx₂⟩ : {v // v ∈ X}) ∈ S :=
            (Subtype.ext (a1 := a) (a2 := ⟨x₂, hx₂⟩) hae) ▸ ha
          exact Finset.mem_union_right _ (by simp [A₂, hx2S])
      calc cutCard D S' Y ≤ (A₁ ∪ A₂).card := Finset.card_le_card hsub
        _ ≤ A₁.card + A₂.card := Finset.card_union_le _ _
        _ = (if (⟨x₁, hx₁⟩ : {v // v ∈ X}) ∈ S then 1 else 0) +
            (if (⟨x₂, hx₂⟩ : {v // v ∈ X}) ∈ S then 1 else 0) := by
          dsimp only [A₁, A₂]
          split_ifs <;> simp
    omega
  rcases edmonds_two_in HX ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ (fun S hS => by convert hX_cut S hS) with
    ⟨B₁X, B₂X, hB₁X, hB₂X, hBdisjX, hBr₁, hBr₂⟩
  -- Edmonds k = 2 out-branchings on Y with roots y₁, y₂
  let HY := indD D (fun v => v ∈ Y)
  have hY_cut : ∀ S : Finset {v // v ∈ Y}, S.Nonempty →
      inCut HY S + (if (⟨y₁, hy₁⟩ : {v // v ∈ Y}) ∈ S then 1 else 0) +
        (if (⟨y₂, hy₂⟩ : {v // v ∈ Y}) ∈ S then 1 else 0) ≥ 2 := by
    intro S hSne
    let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS'_sub : S' ⊆ Y := by
      intro v hv; rcases Finset.mem_map.mp hv with ⟨a, _, rfl⟩; exact a.2
    have hS'_ne : S'.Nonempty := by
      rcases hSne with ⟨a, ha⟩; exact ⟨a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
    have hS'_nu : S' ≠ Finset.univ := by
      intro hu
      have hYuniv : Y = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr (fun x => hS'_sub (hu ▸ Finset.mem_univ x))
      have hX0 : X.card = 0 := by
        have : X = ∅ := by simpa [Y] using congrArg compl hYuniv
        simp [this]
      omega
    have h2S' : 2 ≤ inCut D S' := (isKArcStrong_iff_inCut D 2).mp h2 S' hS'_ne hS'_nu
    have hS'c : S'ᶜ = (Y \ S') ∪ X := by
      ext v
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Y]
      constructor
      · intro hv
        by_cases hvX : v ∈ X
        · exact Or.inr hvX
        · exact Or.inl ⟨hvX, hv⟩
      · rintro (⟨_, hv⟩ | hvX)
        · exact hv
        · intro hvS'; exact (Finset.mem_compl.mp (hS'_sub hvS')) hvX
    have hdisj : Disjoint (Y \ S') X := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h1).1) h2
    have hsplit : inCut D S' = cutCard D (Y \ S') S' + cutCard D X S' := by
      unfold inCut; rw [hS'c, cutCard_union_left D hdisj]
    have hcard_in : cutCard D (Y \ S') S' = inCut HY S := by
      unfold inCut cutCard cutArcs
      refine Finset.card_bij (fun e he =>
        (⟨e.1, (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1).1⟩,
         ⟨e.2, hS'_sub (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2⟩))
        ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at he ⊢
        refine ⟨⟨?_, ?_⟩, he.2⟩
        · intro hmem
          exact (Finset.mem_sdiff.mp he.1.1).2 (Finset.mem_map.mpr ⟨_, hmem, rfl⟩)
        · rcases Finset.mem_map.mp he.1.2 with ⟨a, ha, hae⟩
          simp only [Function.Embedding.coeFn_mk] at hae
          exact (Subtype.ext (a1 := a) (a2 := ⟨e.2, hS'_sub he.1.2⟩) hae) ▸ ha
      · intro a _ b _ h
        exact Prod.ext (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2.1) h)
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hab
        refine ⟨(a.1, b.1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
          refine ⟨⟨⟨a.2, ?_⟩, Finset.mem_map.mpr ⟨b, hab.1.2, rfl⟩⟩, hab.2⟩
          intro hmem
          rcases Finset.mem_map.mp hmem with ⟨c, hc, hce⟩
          exact hab.1.1 ((Subtype.ext hce) ▸ hc)
        · rfl
    have hcard_cross : cutCard D X S' ≤
        (if (⟨y₁, hy₁⟩ : {v // v ∈ Y}) ∈ S then 1 else 0) +
        (if (⟨y₂, hy₂⟩ : {v // v ∈ Y}) ∈ S then 1 else 0) := by
      let A₁ : Finset (V × V) := if (⟨y₁, hy₁⟩ : {v // v ∈ Y}) ∈ S then {(x₁, y₁)} else ∅
      let A₂ : Finset (V × V) := if (⟨y₂, hy₂⟩ : {v // v ∈ Y}) ∈ S then {(x₂, y₂)} else ∅
      have hsub : cutArcs D X S' ⊆ A₁ ∪ A₂ := by
        intro e he
        have heXY : e ∈ cutArcs D X Y := by
          simp only [cutArcs, Finset.mem_filter, Finset.mem_product] at he ⊢
          exact ⟨⟨he.1.1, hS'_sub he.1.2⟩, he.2⟩
        rw [harcs, Finset.mem_insert, Finset.mem_singleton] at heXY
        have he2 : e.2 ∈ S' := (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
        rcases Finset.mem_map.mp he2 with ⟨a, ha, hae⟩
        simp only [Function.Embedding.coeFn_mk] at hae
        rcases heXY with rfl | rfl
        · have hy1S : (⟨y₁, hy₁⟩ : {v // v ∈ Y}) ∈ S :=
            (Subtype.ext (a1 := a) (a2 := ⟨y₁, hy₁⟩) hae) ▸ ha
          exact Finset.mem_union_left _ (by simp [A₁, hy1S])
        · have hy2S : (⟨y₂, hy₂⟩ : {v // v ∈ Y}) ∈ S :=
            (Subtype.ext (a1 := a) (a2 := ⟨y₂, hy₂⟩) hae) ▸ ha
          exact Finset.mem_union_right _ (by simp [A₂, hy2S])
      calc cutCard D X S' ≤ (A₁ ∪ A₂).card := Finset.card_le_card hsub
        _ ≤ A₁.card + A₂.card := Finset.card_union_le _ _
        _ = (if (⟨y₁, hy₁⟩ : {v // v ∈ Y}) ∈ S then 1 else 0) +
            (if (⟨y₂, hy₂⟩ : {v // v ∈ Y}) ∈ S then 1 else 0) := by
          dsimp only [A₁, A₂]
          split_ifs <;> simp
    omega
  rcases edmonds_two_out HY ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ (fun S hS => by convert hY_cut S hS) with
    ⟨B₁Y, B₂Y, hB₁Y, hB₂Y, hBdisjY, hBy₁, hBy₂⟩
  -- Helper to assemble D₀, D₁ from disjoint M₀, M₁ ⊆ Y × X
  have assemble : ∀ (M₀ M₁ : V → V → Prop),
      (∀ u v, M₀ u v → u ∈ Y ∧ v ∈ X ∧ D.Adj u v) →
      (∀ u v, M₁ u v → u ∈ Y ∧ v ∈ X ∧ D.Adj u v) →
      (∀ u v, ¬ (M₀ u v ∧ M₁ u v)) →
      (∀ x ∈ X, x ≠ x₁ → ∃ y ∈ Y, M₀ y x) →
      (∃ x ∈ X, ∃ y ∈ Y, M₀ y x) →
      (∀ y ∈ Y, y ≠ y₁ → ∃ x ∈ X, M₀ y x) →
      (∀ x ∈ X, x ≠ x₂ → ∃ y ∈ Y, M₁ y x) →
      (∃ x ∈ X, ∃ y ∈ Y, M₁ y x) →
      (∀ y ∈ Y, y ≠ y₂ → ∃ x ∈ X, M₁ y x) →
      HasDecomp D := by
    intro M₀ M₁ hM₀ hM₁ hMdisj hX₀ hX₀_any hY₀ hX₁ hX₁_any hY₁
    let D₀ : Digraph V :=
      { Adj := fun u v =>
          (∃ hu : u ∈ X, ∃ hv : v ∈ X, B₁X.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
          (u = x₁ ∧ v = y₁) ∨
          (∃ hu : u ∈ Y, ∃ hv : v ∈ Y, B₁Y.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
          M₀ u v }
    let D₁ : Digraph V :=
      { Adj := fun u v =>
          (∃ hu : u ∈ X, ∃ hv : v ∈ X, B₂X.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
          (u = x₂ ∧ v = y₂) ∨
          (∃ hu : u ∈ Y, ∃ hv : v ∈ Y, B₂Y.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
          M₁ u v }
    have hXY_disj : ∀ v, ¬ (v ∈ X ∧ v ∈ Y) := fun v ⟨h1, h2⟩ => (Finset.mem_compl.mp h2) h1
    refine hasDecomp_of_disjoint (D₀ := D₀) (D₁ := D₁) ?_ ?_ ?_ ?_ ?_
    · intro u v h
      rcases h with ⟨hu, hv, hb⟩ | ⟨rfl, rfl⟩ | ⟨hu, hv, hb⟩ | hm
      · exact hB₁X _ _ hb
      · exact hadj1
      · exact hB₁Y _ _ hb
      · exact (hM₀ u v hm).2.2
    · intro u v h
      rcases h with ⟨hu, hv, hb⟩ | ⟨rfl, rfl⟩ | ⟨hu, hv, hb⟩ | hm
      · exact hB₂X _ _ hb
      · exact hadj2
      · exact hB₂Y _ _ hb
      · exact (hM₁ u v hm).2.2
    · intro u v ⟨h0, h1⟩
      rcases h0 with ⟨hu0, hv0, hb0⟩ | ⟨hu0, hv0⟩ | ⟨hu0, hv0, hb0⟩ | hm0
      · rcases h1 with ⟨hu1, hv1, hb1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, _, _⟩ | hm1
        · exact hBdisjX ⟨u, hu0⟩ ⟨v, hv0⟩ ⟨hb0, hb1⟩
        · exact hXY_disj v ⟨hv0, hv1 ▸ hy₂⟩
        · exact hXY_disj u ⟨hu0, hu1⟩
        · exact hXY_disj u ⟨hu0, (hM₁ u v hm1).1⟩
      · rcases h1 with ⟨_, hv1, _⟩ | ⟨he1, he2⟩ | ⟨hu1, _, _⟩ | hm1
        · exact hXY_disj v ⟨hv1, hv0 ▸ hy₁⟩
        · exact hne12 (Prod.ext (hu0.symm.trans he1) (hv0.symm.trans he2))
        · exact hXY_disj u ⟨hu0 ▸ hx₁, hu1⟩
        · exact hXY_disj u ⟨hu0 ▸ hx₁, (hM₁ u v hm1).1⟩
      · rcases h1 with ⟨hu1, _, _⟩ | ⟨hu1, _⟩ | ⟨hu1, hv1, hb1⟩ | hm1
        · exact hXY_disj u ⟨hu1, hu0⟩
        · exact hXY_disj u ⟨hu1 ▸ hx₂, hu0⟩
        · exact hBdisjY ⟨u, hu0⟩ ⟨v, hv0⟩ ⟨hb0, hb1⟩
        · exact hXY_disj v ⟨(hM₁ u v hm1).2.1, hv0⟩
      · rcases hM₀ u v hm0 with ⟨huY, hvX, _⟩
        rcases h1 with ⟨hu1, _, _⟩ | ⟨hu1, _⟩ | ⟨_, hv1, _⟩ | hm1
        · exact hXY_disj u ⟨hu1, huY⟩
        · exact hXY_disj u ⟨hu1 ▸ hx₂, huY⟩
        · exact hXY_disj v ⟨hvX, hv1⟩
        · exact hMdisj u v ⟨hm0, hm1⟩
    · -- D₀ is strong via root y₁
      apply isStrong_of_root y₁
      · intro v
        have hY_reach : ∀ y (hy : y ∈ Y), Relation.ReflTransGen D₀.Adj y₁ y := fun y hy =>
          lift_reflTransGen (D := D₀) (fun a b hab => Or.inr (Or.inr (Or.inl ⟨a.2, b.2, hab⟩)))
            (hBy₁ ⟨y, hy⟩)
        have hX_to_x₁ : ∀ x (hx : x ∈ X), Relation.ReflTransGen D₀.Adj x x₁ := fun x hx =>
          lift_reflTransGen (D := D₀) (fun a b hab => Or.inl ⟨a.2, b.2, hab⟩) (hBr₁ ⟨x, hx⟩)
        by_cases hvX : v ∈ X
        · by_cases hveq : v = x₁
          · rcases hX₀_any with ⟨x, hx, y, hy, hm⟩
            exact hveq ▸ ((hY_reach y hy).tail (Or.inr (Or.inr (Or.inr hm)))).trans (hX_to_x₁ x hx)
          · rcases hX₀ v hvX hveq with ⟨y, hy, hm⟩
            exact (hY_reach y hy).tail (Or.inr (Or.inr (Or.inr hm)))
        · exact hY_reach v (Finset.mem_compl.mpr hvX)
      · intro v
        have hX_to_y₁ : ∀ x (hx : x ∈ X), Relation.ReflTransGen D₀.Adj x y₁ := fun x hx =>
          (lift_reflTransGen (D := D₀) (fun a b hab => Or.inl ⟨a.2, b.2, hab⟩) (hBr₁ ⟨x, hx⟩)).tail
            (Or.inr (Or.inl ⟨rfl, rfl⟩))
        by_cases hvX : v ∈ X
        · exact hX_to_y₁ v hvX
        · have hvY : v ∈ Y := Finset.mem_compl.mpr hvX
          by_cases hveq : v = y₁
          · exact hveq ▸ Relation.ReflTransGen.refl
          · rcases hY₀ v hvY hveq with ⟨x, hx, hm⟩
            exact Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr hm))) (hX_to_y₁ x hx)
    · -- D₁ is strong via root y₂
      apply isStrong_of_root y₂
      · intro v
        have hY_reach : ∀ y (hy : y ∈ Y), Relation.ReflTransGen D₁.Adj y₂ y := fun y hy =>
          lift_reflTransGen (D := D₁) (fun a b hab => Or.inr (Or.inr (Or.inl ⟨a.2, b.2, hab⟩)))
            (hBy₂ ⟨y, hy⟩)
        have hX_to_x₂ : ∀ x (hx : x ∈ X), Relation.ReflTransGen D₁.Adj x x₂ := fun x hx =>
          lift_reflTransGen (D := D₁) (fun a b hab => Or.inl ⟨a.2, b.2, hab⟩) (hBr₂ ⟨x, hx⟩)
        by_cases hvX : v ∈ X
        · by_cases hveq : v = x₂
          · rcases hX₁_any with ⟨x, hx, y, hy, hm⟩
            exact hveq ▸ ((hY_reach y hy).tail (Or.inr (Or.inr (Or.inr hm)))).trans (hX_to_x₂ x hx)
          · rcases hX₁ v hvX hveq with ⟨y, hy, hm⟩
            exact (hY_reach y hy).tail (Or.inr (Or.inr (Or.inr hm)))
        · exact hY_reach v (Finset.mem_compl.mpr hvX)
      · intro v
        have hX_to_y₂ : ∀ x (hx : x ∈ X), Relation.ReflTransGen D₁.Adj x y₂ := fun x hx =>
          (lift_reflTransGen (D := D₁) (fun a b hab => Or.inl ⟨a.2, b.2, hab⟩) (hBr₂ ⟨x, hx⟩)).tail
            (Or.inr (Or.inl ⟨rfl, rfl⟩))
        by_cases hvX : v ∈ X
        · exact hX_to_y₂ v hvX
        · have hvY : v ∈ Y := Finset.mem_compl.mpr hvX
          by_cases hveq : v = y₂
          · exact hveq ▸ Relation.ReflTransGen.refl
          · rcases hY₁ v hvY hveq with ⟨x, hx, hm⟩
            exact Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr hm))) (hX_to_y₂ x hx)
  -- Now split into the 3 explicit cases for (y₁, y₂) and (x₁, x₂)
  by_cases hy_eq : y₁ = y₂
  · -- Subcase 2c: y₁ = y₂, so x₁ ≠ x₂
    have hx_ne : x₁ ≠ x₂ := fun h => hne12 (Prod.ext h hy_eq)
    have hY_ex : (Y.erase y₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hy₁]; dsimp only [Y]; omega
    rcases hY_ex with ⟨u₂, hu₂⟩
    have hu₂_ne : u₂ ≠ y₁ := (Finset.mem_erase.mp hu₂).1
    have hu₂Y : u₂ ∈ Y := (Finset.mem_erase.mp hu₂).2
    have hX_ex : ((X.erase x₁).erase x₂).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : (X.erase x₁).card = X.card - 1 := Finset.card_erase_of_mem hx₁
      have hx2' : x₂ ∈ X.erase x₁ := Finset.mem_erase.mpr ⟨hx_ne.symm, hx₂⟩
      rw [Finset.card_erase_of_mem hx2', h1]; omega
    rcases hX_ex with ⟨x₃, hx₃⟩
    have hx₃_ne2 : x₃ ≠ x₂ := (Finset.mem_erase.mp hx₃).1
    have hx₃_ne1 : x₃ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).1
    have hx₃X : x₃ ∈ X := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).2
    refine assemble
      (fun u v => (u = u₂ ∧ v = x₂) ∨ (u = y₁ ∧ v ∈ X ∧ v ≠ x₁ ∧ v ≠ x₂) ∨
        (u ∈ Y ∧ u ≠ y₁ ∧ u ≠ u₂ ∧ v = x₃))
      (fun u v => (u = u₂ ∧ v ∈ X ∧ v ≠ x₂) ∨ (u ∈ Y ∧ u ≠ y₁ ∧ u ≠ u₂ ∧ v = x₁))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rintro u v (⟨hu, hv⟩ | ⟨hu, hvX, hv1, hv2⟩ | ⟨huY, hu1, _, hv⟩)
      · rw [hu, hv]; exact ⟨hu₂Y, hx₂, hYX u₂ hu₂Y x₂ hx₂ (by simp [hu₂_ne]) (by simp [← hy_eq, hu₂_ne])⟩
      · rw [hu]; exact ⟨hy₁, hvX, hYX y₁ hy₁ v hvX (by simp [hv1]) (by simp [hv2])⟩
      · rw [hv]; exact ⟨huY, hx₃X, hYX u huY x₃ hx₃X (by simp [hu1]) (by simp [← hy_eq, hu1])⟩
    · rintro u v (⟨hu, hvX, _⟩ | ⟨huY, hu1, _, hv⟩)
      · rw [hu]; exact ⟨hu₂Y, hvX, hYX u₂ hu₂Y v hvX (by simp [hu₂_ne]) (by simp [← hy_eq, hu₂_ne])⟩
      · rw [hv]; exact ⟨huY, hx₁, hYX u huY x₁ hx₁ (by simp [hu1]) (by simp [← hy_eq, hu1])⟩
    · rintro u v ⟨h0, h1⟩
      rcases h0 with ⟨hu, hv⟩ | ⟨hu, _, _, _⟩ | ⟨_, _, hu2, hv⟩
      · rcases h1 with ⟨_, _, hne⟩ | ⟨_, _, hne, _⟩
        · exact hne hv
        · exact hne hu
      · rcases h1 with ⟨heq, _, _⟩ | ⟨_, hne, _, _⟩
        · exact hu₂_ne (heq.symm.trans hu)
        · exact hne hu
      · rcases h1 with ⟨heq, _, _⟩ | ⟨_, _, _, heq⟩
        · exact hu2 heq
        · exact hx₃_ne1 (hv.symm.trans heq)
    · intro x hx hx1
      by_cases hx2 : x = x₂
      · exact ⟨u₂, hu₂Y, Or.inl ⟨rfl, hx2⟩⟩
      · exact ⟨y₁, hy₁, Or.inr (Or.inl ⟨rfl, hx, hx1, hx2⟩)⟩
    · exact ⟨x₃, hx₃X, y₁, hy₁, Or.inr (Or.inl ⟨rfl, hx₃X, hx₃_ne1, hx₃_ne2⟩)⟩
    · intro y hy hy1
      by_cases hyu : y = u₂
      · exact ⟨x₂, hx₂, Or.inl ⟨hyu, rfl⟩⟩
      · exact ⟨x₃, hx₃X, Or.inr (Or.inr ⟨hy, hy1, hyu, rfl⟩)⟩
    · intro x hx hx2
      exact ⟨u₂, hu₂Y, Or.inl ⟨rfl, hx, hx2⟩⟩
    · exact ⟨x₃, hx₃X, u₂, hu₂Y, Or.inl ⟨rfl, hx₃X, hx₃_ne2⟩⟩
    · intro y hy hy2
      have hy1 : y ≠ y₁ := hy_eq ▸ hy2
      by_cases hyu : y = u₂
      · exact ⟨x₁, hx₁, Or.inl ⟨hyu, hx₁, hx_ne⟩⟩
      · exact ⟨x₁, hx₁, Or.inr ⟨hy, hy1, hyu, rfl⟩⟩
  · -- y₁ ≠ y₂: split on x₁ = x₂ vs x₁ ≠ x₂
    by_cases hx_eq : x₁ = x₂
    · -- Subcase 2b: y₁ ≠ y₂ and x₁ = x₂
      have hX_ex : (X.erase x₁).card ≥ 2 := by
        rw [Finset.card_erase_of_mem hx₁]; omega
      rcases Finset.one_lt_card.mp (by omega : 1 < (X.erase x₁).card) with ⟨x₃, hx₃, x₄, hx₄, hx₃₄⟩
      have hx₃_ne1 : x₃ ≠ x₁ := (Finset.mem_erase.mp hx₃).1
      have hx₃X : x₃ ∈ X := (Finset.mem_erase.mp hx₃).2
      have hx₄_ne1 : x₄ ≠ x₁ := (Finset.mem_erase.mp hx₄).1
      have hx₄X : x₄ ∈ X := (Finset.mem_erase.mp hx₄).2
      refine assemble
        (fun u v => (u = y₁ ∧ v = x₃) ∨ (u = y₂ ∧ v ∈ X ∧ v ≠ x₁ ∧ v ≠ x₃) ∨
          (u ∈ Y ∧ u ≠ y₁ ∧ u ≠ y₂ ∧ v = x₃))
        (fun u v => (u = y₂ ∧ v = x₃) ∨ (u = y₁ ∧ v ∈ X ∧ v ≠ x₁ ∧ v ≠ x₃) ∨
          (u ∈ Y ∧ u ≠ y₁ ∧ u ≠ y₂ ∧ v = x₄))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rintro u v (⟨hu, hv⟩ | ⟨hu, hvX, hv1, _⟩ | ⟨huY, hu1, hu2, hv⟩)
        · rw [hu, hv]; exact ⟨hy₁, hx₃X, hYX y₁ hy₁ x₃ hx₃X (by simp [hx₃_ne1]) (by simp [← hx_eq, hx₃_ne1])⟩
        · rw [hu]; exact ⟨hy₂, hvX, hYX y₂ hy₂ v hvX (by simp [hv1]) (by simp [← hx_eq, hv1])⟩
        · rw [hv]; exact ⟨huY, hx₃X, hYX u huY x₃ hx₃X (by simp [hu1]) (by simp [hu2])⟩
      · rintro u v (⟨hu, hv⟩ | ⟨hu, hvX, hv1, _⟩ | ⟨huY, hu1, hu2, hv⟩)
        · rw [hu, hv]; exact ⟨hy₂, hx₃X, hYX y₂ hy₂ x₃ hx₃X (by simp [hx₃_ne1]) (by simp [← hx_eq, hx₃_ne1])⟩
        · rw [hu]; exact ⟨hy₁, hvX, hYX y₁ hy₁ v hvX (by simp [hv1]) (by simp [← hx_eq, hv1])⟩
        · rw [hv]; exact ⟨huY, hx₄X, hYX u huY x₄ hx₄X (by simp [hu1]) (by simp [hu2])⟩
      · rintro u v ⟨h0, h1⟩
        rcases h0 with ⟨hu, hv⟩ | ⟨hu, _, _, hv3⟩ | ⟨_, hu1, hu2, hv⟩
        · rcases h1 with ⟨heq, _⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne, _, _⟩
          · exact hy_eq (hu.symm.trans heq)
          · exact hne hv
          · exact hne hu
        · rcases h1 with ⟨_, heq⟩ | ⟨heq, _, _, _⟩ | ⟨_, _, hne, _⟩
          · exact hv3 heq
          · exact hy_eq (heq.symm.trans hu)
          · exact hne hu
        · rcases h1 with ⟨heq, _⟩ | ⟨heq, _, _, _⟩ | ⟨_, _, _, heq⟩
          · exact hu2 heq
          · exact hu1 heq
          · exact hx₃₄ (hv.symm.trans heq)
      · intro x hx hx1
        by_cases hx3 : x = x₃
        · exact ⟨y₁, hy₁, Or.inl ⟨rfl, hx3⟩⟩
        · exact ⟨y₂, hy₂, Or.inr (Or.inl ⟨rfl, hx, hx1, hx3⟩)⟩
      · exact ⟨x₃, hx₃X, y₁, hy₁, Or.inl ⟨rfl, rfl⟩⟩
      · intro y hy hy1
        by_cases hy2 : y = y₂
        · exact ⟨x₄, hx₄X, Or.inr (Or.inl ⟨hy2, hx₄X, hx₄_ne1, hx₃₄.symm⟩)⟩
        · exact ⟨x₃, hx₃X, Or.inr (Or.inr ⟨hy, hy1, hy2, rfl⟩)⟩
      · intro x hx hx2
        have hx1 : x ≠ x₁ := hx_eq.symm ▸ hx2
        by_cases hx3 : x = x₃
        · exact ⟨y₂, hy₂, Or.inl ⟨rfl, hx3⟩⟩
        · exact ⟨y₁, hy₁, Or.inr (Or.inl ⟨rfl, hx, hx1, hx3⟩)⟩
      · exact ⟨x₃, hx₃X, y₂, hy₂, Or.inl ⟨rfl, rfl⟩⟩
      · intro y hy hy2
        by_cases hy1 : y = y₁
        · exact ⟨x₄, hx₄X, Or.inr (Or.inl ⟨hy1, hx₄X, hx₄_ne1, hx₃₄.symm⟩)⟩
        · exact ⟨x₄, hx₄X, Or.inr (Or.inr ⟨hy, hy1, hy2, rfl⟩)⟩
    · -- Subcase 2a: y₁ ≠ y₂ and x₁ ≠ x₂
      have hX_ex : ((X.erase x₁).erase x₂).Nonempty := by
        rw [← Finset.card_pos]
        have h1 : (X.erase x₁).card = X.card - 1 := Finset.card_erase_of_mem hx₁
        have hx2' : x₂ ∈ X.erase x₁ := Finset.mem_erase.mpr ⟨Ne.symm hx_eq, hx₂⟩
        rw [Finset.card_erase_of_mem hx2', h1]; omega
      rcases hX_ex with ⟨x₃, hx₃⟩
      have hx₃_ne2 : x₃ ≠ x₂ := (Finset.mem_erase.mp hx₃).1
      have hx₃_ne1 : x₃ ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).1
      have hx₃X : x₃ ∈ X := (Finset.mem_erase.mp (Finset.mem_erase.mp hx₃).2).2
      refine assemble
        (fun u v => (u = y₁ ∧ v = x₂) ∨ (u = y₂ ∧ v ∈ X ∧ v ≠ x₁ ∧ v ≠ x₂) ∨
          (u ∈ Y ∧ u ≠ y₁ ∧ u ≠ y₂ ∧ v = x₃))
        (fun u v => (u = y₂ ∧ v = x₁) ∨ (u = y₁ ∧ v ∈ X ∧ v ≠ x₁ ∧ v ≠ x₂) ∨
          (u ∈ Y ∧ u ≠ y₁ ∧ u ≠ y₂ ∧ v = x₁))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rintro u v (⟨hu, hv⟩ | ⟨hu, hvX, hv1, hv2⟩ | ⟨huY, hu1, hu2, hv⟩)
        · rw [hu, hv]; exact ⟨hy₁, hx₂, hYX y₁ hy₁ x₂ hx₂ (by simp [Ne.symm hx_eq]) (by simp [hy_eq])⟩
        · rw [hu]; exact ⟨hy₂, hvX, hYX y₂ hy₂ v hvX (by simp [hv1]) (by simp [hv2])⟩
        · rw [hv]; exact ⟨huY, hx₃X, hYX u huY x₃ hx₃X (by simp [hu1]) (by simp [hu2])⟩
      · rintro u v (⟨hu, hv⟩ | ⟨hu, hvX, hv1, hv2⟩ | ⟨huY, hu1, hu2, hv⟩)
        · rw [hu, hv]; exact ⟨hy₂, hx₁, hYX y₂ hy₂ x₁ hx₁ (by simp [Ne.symm hy_eq]) (by simp [hx_eq])⟩
        · rw [hu]; exact ⟨hy₁, hvX, hYX y₁ hy₁ v hvX (by simp [hv1]) (by simp [hv2])⟩
        · rw [hv]; exact ⟨huY, hx₁, hYX u huY x₁ hx₁ (by simp [hu1]) (by simp [hu2])⟩
      · rintro u v ⟨h0, h1⟩
        rcases h0 with ⟨hu, hv⟩ | ⟨hu, _, hv1, _⟩ | ⟨_, hu1, hu2, hv⟩
        · rcases h1 with ⟨heq, _⟩ | ⟨_, _, _, hne⟩ | ⟨_, hne, _, _⟩
          · exact hy_eq (hu.symm.trans heq)
          · exact hne hv
          · exact hne hu
        · rcases h1 with ⟨_, heq⟩ | ⟨heq, _, _, _⟩ | ⟨_, _, hne, _⟩
          · exact hv1 heq
          · exact hy_eq (heq.symm.trans hu)
          · exact hne hu
        · rcases h1 with ⟨heq, _⟩ | ⟨heq, _, _, _⟩ | ⟨_, _, _, heq⟩
          · exact hu2 heq
          · exact hu1 heq
          · exact hx₃_ne1 (hv.symm.trans heq)
      · intro x hx hx1
        by_cases hx2 : x = x₂
        · exact ⟨y₁, hy₁, Or.inl ⟨rfl, hx2⟩⟩
        · exact ⟨y₂, hy₂, Or.inr (Or.inl ⟨rfl, hx, hx1, hx2⟩)⟩
      · exact ⟨x₂, hx₂, y₁, hy₁, Or.inl ⟨rfl, rfl⟩⟩
      · intro y hy hy1
        by_cases hy2 : y = y₂
        · exact ⟨x₃, hx₃X, Or.inr (Or.inl ⟨hy2, hx₃X, hx₃_ne1, hx₃_ne2⟩)⟩
        · exact ⟨x₃, hx₃X, Or.inr (Or.inr ⟨hy, hy1, hy2, rfl⟩)⟩
      · intro x hx hx2
        by_cases hx1 : x = x₁
        · exact ⟨y₂, hy₂, Or.inl ⟨rfl, hx1⟩⟩
        · exact ⟨y₁, hy₁, Or.inr (Or.inl ⟨rfl, hx, hx1, hx2⟩)⟩
      · exact ⟨x₁, hx₁, y₂, hy₂, Or.inl ⟨rfl, rfl⟩⟩
      · intro y hy hy2
        by_cases hy1 : y = y₁
        · exact ⟨x₃, hx₃X, Or.inr (Or.inl ⟨hy1, hx₃X, hx₃_ne1, hx₃_ne2⟩)⟩
        · exact ⟨x₁, hx₁, Or.inr (Or.inr ⟨hy, hy1, hy2, rfl⟩)⟩

private lemma decomp_of_nontriv_twoCut {V : Type} [Fintype V] (D : Digraph V)
    (hS : IsSemicomplete D) (h2 : IsKArcStrong D 2) (h5 : 5 ≤ Fintype.card V)
    (X : Finset V) (hX2 : 2 ≤ X.card) (hXn : X.card ≤ Fintype.card V - 2)
    (hcut : outCut D X = 2) : HasDecomp D := by
  have hXc : Xᶜ.card = Fintype.card V - X.card := Finset.card_compl X
  by_cases hX3 : 3 ≤ X.card
  · exact decomp_of_twoCut_ge_three D hS h2 X hX3 (by omega) hcut
  · apply hasDecomp_of_revD
    have hcut' : outCut (revD D) Xᶜ = 2 := by rw [outCut_revD, compl_compl]; exact hcut
    exact decomp_of_twoCut_ge_three (revD D) (isSemicomplete_revD hS)
      ((isKArcStrong_revD D 2).mpr h2) Xᶜ (by omega) (by rw [compl_compl]; exact hX2) hcut'

-- Step 3: Base case |V| = 5 (arc-minimal, no non-trivial 2-cut -> R5 -> two 5-cycles)

private lemma twoCut_of_critical_arc {V : Type} [Fintype V] (D : Digraph V)
    (h2 : IsKArcStrong D 2) {u w : V} (hadj : D.Adj u w)
    (hnot : ¬ IsKArcStrong (delArc D u w) 2) :
    ∃ S : Finset V, S.Nonempty ∧ S ≠ Finset.univ ∧ u ∈ S ∧ w ∉ S ∧ outCut D S = 2 := by
  rw [isKArcStrong_iff_outCut] at hnot
  push Not at hnot
  rcases hnot with ⟨S, hne, hnu, hlt⟩
  have hge : 2 ≤ outCut D S := (isKArcStrong_iff_outCut D 2).mp h2 S hne hnu
  have hdel := cutCard_delArc D u w S Sᶜ hadj
  change outCut (delArc D u w) S + (if u ∈ S ∧ w ∈ Sᶜ then 1 else 0) = outCut D S at hdel
  by_cases hcross : u ∈ S ∧ w ∈ Sᶜ
  · rw [if_pos hcross] at hdel
    exact ⟨S, hne, hnu, hcross.1, Finset.mem_compl.mp hcross.2, by omega⟩
  · rw [if_neg hcross, add_zero] at hdel
    omega

private lemma decomp_of_card_five {V : Type} [Fintype V] (D : Digraph V)
    (hS : IsSemicomplete D) (h2 : IsKArcStrong D 2) (h5 : Fintype.card V = 5)
    (hmin : ∀ u w, D.Adj u w → D.Adj w u → ¬ IsKArcStrong (delArc D u w) 2)
    (hno2 : ∀ X : Finset V, 2 ≤ X.card → X.card ≤ Fintype.card V - 2 → 3 ≤ outCut D X) :
    HasDecomp D := by
  -- First show D has no 2-cycles
  have hno_cyc : ∀ u w, ¬ (D.Adj u w ∧ D.Adj w u) := by
    intro u w ⟨h1, h2'⟩
    have hne : u ≠ w := fun h => hS.1 u (h ▸ h1)
    have hcrit : ∀ a b, D.Adj a b → D.Adj b a → outDeg D a = 2 ∨ inDeg D b = 2 := by
      intro a b hab hba
      rcases twoCut_of_critical_arc D h2 hab (hmin a b hab hba) with ⟨S, hSne, hSnu, haS, hbS, hcut⟩
      have hSc_pos : 1 ≤ Sᶜ.card := by
        apply Nat.succ_le_of_lt
        rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
        intro hc; exact hSnu (by simpa using congrArg compl hc)
      have hSc_eq : Sᶜ.card = Fintype.card V - S.card := Finset.card_compl S
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
      have hcases : S.card = 1 ∨ S.card = 4 := by
        by_contra hmid
        push Not at hmid
        have h3 := hno2 S (by omega) (by omega)
        omega
      rcases hcases with h1c | h4c
      · left
        rcases Finset.card_eq_one.mp h1c with ⟨x, rfl⟩
        have hxa : a = x := Finset.mem_singleton.mp haS
        rw [hxa, ← outCut_singleton D x (hS.1 x)]
        exact hcut
      · right
        have hSc1 : Sᶜ.card = 1 := by omega
        rcases Finset.card_eq_one.mp hSc1 with ⟨x, hx⟩
        have hxb : b = x := Finset.mem_singleton.mp (hx ▸ Finset.mem_compl.mpr hbS)
        rw [hxb, ← inCut_singleton D x (hS.1 x)]
        unfold inCut
        unfold outCut at hcut
        rw [← hx, compl_compl]
        exact hcut
    have hc1 := hcrit u w h1 h2'
    have hc2 := hcrit w u h2' h1
    have hsum_u : 5 ≤ outDeg D u + inDeg D u := h5 ▸ outDeg_add_inDeg_ge_of_twoCycle D hS h1 h2'
    have hsum_w : 5 ≤ outDeg D w + inDeg D w := h5 ▸ outDeg_add_inDeg_ge_of_twoCycle D hS h2' h1
    rcases hc1 with huo | hwi
    · rcases hc2 with hwo | hui
      · have hpair := sum_outDeg_eq D {u, w}
        rw [Finset.sum_pair hne, cutCard_pair_twoCycle D hS.1 hne h1 h2'] at hpair
        have h3 := hno2 {u, w} (by rw [Finset.card_pair hne]) (by rw [Finset.card_pair hne]; omega)
        omega
      · omega
    · rcases hc2 with hwo | hui
      · omega
      · have hpair := sum_inDeg_eq D {u, w}
        rw [Finset.sum_pair hne, cutCard_pair_twoCycle D hS.1 hne h1 h2'] at hpair
        have h3 := hno2 ({u, w} : Finset V)ᶜ
          (by rw [Finset.card_compl, Finset.card_pair hne, h5]; omega)
          (by rw [Finset.card_compl, Finset.card_pair hne, h5])
        unfold inCut at hpair
        unfold outCut at h3
        rw [compl_compl] at h3
        omega
  -- Now D is a tournament on 5 vertices with outDeg = inDeg = 2 everywhere
  have hdeg : ∀ v : V, outDeg D v = 2 ∧ inDeg D v = 2 := by
    intro v
    have ho : 2 ≤ outDeg D v := outDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) v
    have hi : 2 ≤ inDeg D v := inDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) v
    have hdisj : Disjoint (outNbrs D v) (inNbrs D v) := by
      rw [Finset.disjoint_left]; intro w h1 h2'
      simp only [outNbrs, inNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2'
      exact hno_cyc v w ⟨h1, h2'⟩
    have hsub : outNbrs D v ∪ inNbrs D v ⊆ Finset.univ.erase v := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
      intro rfl
      rcases Finset.mem_union.mp hw with h1 | h2'
      · exact hS.1 w (Finset.mem_filter.mp h1).2
      · exact hS.1 w (Finset.mem_filter.mp h2').2
    have hle : outDeg D v + inDeg D v ≤ 4 := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, h5] at hc
      exact hc
    omega
  -- Pick v₀, split outNbrs = {a, b} with a → b and inNbrs = {c, d} with c → d
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases hneV with ⟨v₀⟩
  rcases Finset.card_eq_two.mp (hdeg v₀).1 with ⟨a₀, b₀, hab₀, hout_eq⟩
  rcases Finset.card_eq_two.mp (hdeg v₀).2 with ⟨c₀, d₀, hcd₀, hin_eq⟩
  have ⟨a, b, hab_ne, hva, hvb, hab, hout_ab⟩ :
      ∃ a b : V, a ≠ b ∧ D.Adj v₀ a ∧ D.Adj v₀ b ∧ D.Adj a b ∧ outNbrs D v₀ = {a, b} := by
    have ha₀ : D.Adj v₀ a₀ := (Finset.mem_filter.mp (hout_eq ▸ Finset.mem_insert_self a₀ {b₀})).2
    have hb₀ : D.Adj v₀ b₀ := (Finset.mem_filter.mp (hout_eq ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀))).2
    rcases hS.2 a₀ b₀ hab₀ with h | h
    · exact ⟨a₀, b₀, hab₀, ha₀, hb₀, h, hout_eq⟩
    · exact ⟨b₀, a₀, hab₀.symm, hb₀, ha₀, h, by rw [hout_eq, Finset.pair_comm]⟩
  have ⟨c, d, hcd_ne, hcv, hdv, hcd, hin_cd⟩ :
      ∃ c d : V, c ≠ d ∧ D.Adj c v₀ ∧ D.Adj d v₀ ∧ D.Adj c d ∧ inNbrs D v₀ = {c, d} := by
    have hc₀ : D.Adj c₀ v₀ := by
      have hmem : c₀ ∈ inNbrs D v₀ := hin_eq ▸ Finset.mem_insert_self c₀ {d₀}
      exact (Finset.mem_filter.mp hmem).2
    have hd₀ : D.Adj d₀ v₀ := by
      have hmem : d₀ ∈ inNbrs D v₀ := hin_eq ▸
        Finset.mem_insert_of_mem (Finset.mem_singleton_self d₀)
      exact (Finset.mem_filter.mp hmem).2
    rcases hS.2 c₀ d₀ hcd₀ with h | h
    · exact ⟨c₀, d₀, hcd₀, hc₀, hd₀, h, hin_eq⟩
    · exact ⟨d₀, c₀, hcd₀.symm, hd₀, hc₀, h, by rw [hin_eq, Finset.pair_comm]⟩
  have hva_ne : v₀ ≠ a := fun h => hS.1 v₀ (h ▸ hva)
  have hvb_ne : v₀ ≠ b := fun h => hS.1 v₀ (h ▸ hvb)
  have hcv_ne : c ≠ v₀ := fun h => hS.1 v₀ (h ▸ hcv)
  have hdv_ne : d ≠ v₀ := fun h => hS.1 v₀ (h ▸ hdv)
  have hac_ne : a ≠ c := fun h => hno_cyc v₀ a ⟨hva, h ▸ hcv⟩
  have had_ne : a ≠ d := fun h => hno_cyc v₀ a ⟨hva, h ▸ hdv⟩
  have hbc_ne : b ≠ c := fun h => hno_cyc v₀ b ⟨hvb, h ▸ hcv⟩
  have hbd_ne : b ≠ d := fun h => hno_cyc v₀ b ⟨hvb, h ▸ hdv⟩
  -- All 5 vertices are {v₀, a, b, c, d}
  have hall : ∀ x : V, x = v₀ ∨ x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    by_cases hxv : x = v₀
    · exact Or.inl hxv
    · rcases hS.2 v₀ x (Ne.symm hxv) with h1 | h2'
      · have hx : x ∈ ({a, b} : Finset V) := hout_ab ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> tauto
      · have hx : x ∈ ({c, d} : Finset V) := hin_cd ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2'⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> tauto
  -- b cannot point to v₀, a, or b, so outNbrs D b ⊆ {c, d}; since card = 2, b → c and b → d
  have hb_out : outNbrs D b = {c, d} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hbx : D.Adj b x := (Finset.mem_filter.mp hx).2
      rcases hall x with hx | hx | hx | hx | hx
      · exact absurd ⟨hvb, hx ▸ hbx⟩ (hno_cyc v₀ b)
      · exact absurd ⟨hab, hx ▸ hbx⟩ (hno_cyc a b)
      · exact absurd (hx ▸ hbx) (hS.1 b)
      · rw [hx]; exact Finset.mem_insert_self c {d}
      · rw [hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    · rw [Finset.card_pair hcd_ne]; exact (hdeg b).1.ge
  have hbc : D.Adj b c := by
    have hmem : c ∈ outNbrs D b := hb_out ▸ Finset.mem_insert_self c {d}
    exact (Finset.mem_filter.mp hmem).2
  have hbd : D.Adj b d := by
    have hmem : d ∈ outNbrs D b := hb_out ▸
      Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    exact (Finset.mem_filter.mp hmem).2
  -- c cannot get arcs from v₀, c, or d, so inNbrs D c ⊆ {a, b}; since card = 2, a → c
  have hc_in : inNbrs D c = {a, b} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hxc : D.Adj x c := (Finset.mem_filter.mp hx).2
      rcases hall x with hx | hx | hx | hx | hx
      · exact absurd ⟨hx ▸ hxc, hcv⟩ (hno_cyc v₀ c)
      · rw [hx]; exact Finset.mem_insert_self a {b}
      · rw [hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      · exact absurd (hx ▸ hxc) (hS.1 c)
      · exact absurd ⟨hcd, hx ▸ hxc⟩ (hno_cyc c d)
    · rw [Finset.card_pair hab_ne]; exact (hdeg c).2.ge
  have hac : D.Adj a c := by
    have hmem : a ∈ inNbrs D c := hc_in ▸ Finset.mem_insert_self a {b}
    exact (Finset.mem_filter.mp hmem).2
  -- a already has 2 out-neighbors b and c, so ¬ D.Adj a d, hence d → a
  have ha_out : outNbrs D a = {b, c} := by
    have hsub : ({b, c} : Finset V) ⊆ outNbrs D a := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac⟩
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by change outDeg D a ≤ ({b, c} : Finset V).card; rw [(hdeg a).1, Finset.card_pair hbc_ne])
    exact heq.symm
  have hda : D.Adj d a := by
    rcases hS.2 d a had_ne.symm with h | h
    · exact h
    · exfalso
      have hd : d ∈ ({b, c} : Finset V) := ha_out ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ d, h⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with hd | hd
      · exact hbd_ne hd.symm
      · exact hcd_ne hd.symm
  -- Two disjoint Hamiltonian 5-cycles:
  -- C₀: v₀ → a → b → c → d → v₀
  -- C₁: v₀ → b → d → a → c → v₀
  let C₀ : Digraph V := { Adj := fun u v =>
    (u = v₀ ∧ v = a) ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = d) ∨ (u = d ∧ v = v₀) }
  let C₁ : Digraph V := { Adj := fun u v =>
    (u = v₀ ∧ v = b) ∨ (u = b ∧ v = d) ∨ (u = d ∧ v = a) ∨ (u = a ∧ v = c) ∨ (u = c ∧ v = v₀) }
  refine hasDecomp_of_disjoint (D₀ := C₀) (D₁ := C₁) ?_ ?_ ?_ ?_ ?_
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hva
    · exact hab
    · exact hbc
    · exact hcd
    · exact hdv
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hvb
    · exact hbd
    · exact hda
    · exact hac
    · exact hcv
  · rintro u v ⟨h0, h1⟩
    rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      first | exact hab_ne e2 | exact hab_ne e1 | exact hab_ne e1.symm | exact hab_ne e2.symm
            | exact hcd_ne e2 | exact hcd_ne e1 | exact hcd_ne e1.symm | exact hcd_ne e2.symm
            | exact hva_ne e1 | exact hva_ne e1.symm | exact hva_ne e2 | exact hva_ne e2.symm
            | exact hvb_ne e1 | exact hvb_ne e1.symm | exact hvb_ne e2 | exact hvb_ne e2.symm
            | exact hcv_ne e1 | exact hcv_ne e1.symm | exact hcv_ne e2 | exact hcv_ne e2.symm
            | exact hdv_ne e1 | exact hdv_ne e1.symm | exact hdv_ne e2 | exact hdv_ne e2.symm
            | exact hac_ne e1 | exact hac_ne e1.symm | exact hac_ne e2 | exact hac_ne e2.symm
            | exact had_ne e1 | exact had_ne e1.symm | exact had_ne e2 | exact had_ne e2.symm
            | exact hbc_ne e1 | exact hbc_ne e1.symm | exact hbc_ne e2
  · apply isStrong_of_root v₀
    · have e1 : Relation.ReflTransGen C₀.Adj v₀ a := Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)
      have e2 : Relation.ReflTransGen C₀.Adj v₀ b := e1.tail (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have e3 : Relation.ReflTransGen C₀.Adj v₀ c := e2.tail (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have e4 : Relation.ReflTransGen C₀.Adj v₀ d := e3.tail (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      intro v; rcases hall v with rfl | rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact e1
      · exact e2
      · exact e3
      · exact e4
    · have e1 : Relation.ReflTransGen C₀.Adj d v₀ := Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      have e2 : Relation.ReflTransGen C₀.Adj c v₀ := Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) e1
      have e3 : Relation.ReflTransGen C₀.Adj b v₀ := Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) e2
      have e4 : Relation.ReflTransGen C₀.Adj a v₀ := Relation.ReflTransGen.head (Or.inr (Or.inl ⟨rfl, rfl⟩)) e3
      intro v; rcases hall v with rfl | rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact e4
      · exact e3
      · exact e2
      · exact e1
  · apply isStrong_of_root v₀
    · have e1 : Relation.ReflTransGen C₁.Adj v₀ b := Relation.ReflTransGen.single (Or.inl ⟨rfl, rfl⟩)
      have e2 : Relation.ReflTransGen C₁.Adj v₀ d := e1.tail (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have e3 : Relation.ReflTransGen C₁.Adj v₀ a := e2.tail (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have e4 : Relation.ReflTransGen C₁.Adj v₀ c := e3.tail (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      intro v; rcases hall v with rfl | rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact e3
      · exact e1
      · exact e4
      · exact e2
    · have e1 : Relation.ReflTransGen C₁.Adj c v₀ := Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      have e2 : Relation.ReflTransGen C₁.Adj a v₀ := Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) e1
      have e3 : Relation.ReflTransGen C₁.Adj d v₀ := Relation.ReflTransGen.head (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) e2
      have e4 : Relation.ReflTransGen C₁.Adj b v₀ := Relation.ReflTransGen.head (Or.inr (Or.inl ⟨rfl, rfl⟩)) e3
      intro v; rcases hall v with rfl | rfl | rfl | rfl | rfl
      · exact Relation.ReflTransGen.refl
      · exact e2
      · exact e4
      · exact e1
      · exact e3

-- Vertex deletion, split-off lifting, and cut translation helpers

private abbrev delV {V : Type} (D : Digraph V) (v : V) : Digraph {x : V // x ≠ v} :=
  indD D (fun x => x ≠ v)

private lemma isSemicomplete_delV {V : Type} {D : Digraph V} (hS : IsSemicomplete D) (v : V) :
    IsSemicomplete (delV D v) := by
  refine ⟨fun x => hS.1 x.1, fun x y hxy => hS.2 x.1 y.1 (fun h => hxy (Subtype.ext h))⟩

private lemma isSemicomplete_addArc {W : Type} {D : Digraph W} (hS : IsSemicomplete D)
    {a b : W} (hne : a ≠ b) : IsSemicomplete (addArc D a b) := by
  refine ⟨fun x h => ?_, fun x y hxy => ?_⟩
  · rcases h with h1 | ⟨h1, h2⟩
    · exact hS.1 x h1
    · exact hne (h1.symm.trans h2)
  · rcases hS.2 x y hxy with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)

private lemma card_delV {V : Type} [Fintype V] (v : V) :
    Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl]
  simp

private lemma compl_eq_erase_sdiff_union_singleton {V : Type} [Fintype V]
    {S : Finset V} {v : V} (hvS : v ∉ S) :
    Sᶜ = ((Finset.univ.erase v) \ S) ∪ {v} := by
  ext x
  simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase,
    Finset.mem_univ, and_true, Finset.mem_singleton]
  by_cases hxv : x = v
  · subst hxv; simp [hvS]
  · simp [hxv]

private lemma card_arcSet_delArc {V : Type} [Fintype V] (D : Digraph V) {a b : V}
    (hab : D.Adj a b) : (arcSet (delArc D a b)).card < (arcSet D).card := by
  have he : (a, b) ∈ arcSet D := by simp [arcSet, hab]
  have heq : arcSet (delArc D a b) = (arcSet D).erase (a, b) := by
    ext ⟨u, v⟩
    rw [arcSet, arcSet, Finset.mem_filter, Finset.mem_erase, Finset.mem_filter, ne_eq,
      Prod.mk.injEq]
    dsimp only [delArc]
    tauto
  rw [heq, Finset.card_erase_of_mem he]
  exact Nat.sub_lt (Finset.card_pos.mpr ⟨(a, b), he⟩) Nat.one_pos

private lemma cutCard_addArc {W : Type} [Fintype W] (D : Digraph W) {a b : W}
    (hno : ¬ D.Adj a b) (S T : Finset W) :
    cutCard (addArc D a b) S T = cutCard D S T + (if a ∈ S ∧ b ∈ T then 1 else 0) := by
  unfold cutCard cutArcs
  by_cases hmem : a ∈ S ∧ b ∈ T
  · rw [if_pos hmem]
    have hnot : (a, b) ∉ (S ×ˢ T).filter (fun e => D.Adj e.1 e.2) := by
      intro h; exact hno (Finset.mem_filter.mp h).2
    have heq : (S ×ˢ T).filter (fun e => (addArc D a b).Adj e.1 e.2) =
        insert (a, b) ((S ×ˢ T).filter (fun e => D.Adj e.1 e.2)) := by
      ext ⟨u, v⟩
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, Finset.mem_product,
        Prod.mk.injEq]
      dsimp only [addArc]
      constructor
      · rintro ⟨huv, h1 | ⟨rfl, rfl⟩⟩
        · exact Or.inr ⟨huv, h1⟩
        · exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨huv, h1⟩)
        · exact ⟨hmem, Or.inr ⟨rfl, rfl⟩⟩
        · exact ⟨huv, Or.inl h1⟩
    rw [heq, Finset.card_insert_of_notMem hnot]
  · rw [if_neg hmem, add_zero]
    congr 1
    ext ⟨u, v⟩
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
    dsimp only [addArc]
    constructor
    · rintro ⟨huv, h1 | ⟨rfl, rfl⟩⟩
      · exact ⟨huv, h1⟩
      · exact absurd huv hmem
    · rintro ⟨huv, h1⟩
      exact ⟨huv, Or.inl h1⟩

private lemma outCut_addArc {W : Type} [Fintype W] (D : Digraph W) {a b : W}
    (hno : ¬ D.Adj a b) (S : Finset W) :
    outCut (addArc D a b) S = outCut D S + (if a ∈ S ∧ b ∉ S then 1 else 0) := by
  unfold outCut
  rw [cutCard_addArc D hno S Sᶜ]
  simp only [Finset.mem_compl]

private lemma cutCard_erase_submod {V : Type} [Fintype V] (D : Digraph V) (v : V)
    {A B : Finset V} (hvA : v ∉ A) (hvB : v ∉ B) :
    cutCard D (A ∩ B) ((Finset.univ.erase v) \ (A ∩ B)) +
      cutCard D (A ∪ B) ((Finset.univ.erase v) \ (A ∪ B)) ≤
    cutCard D A ((Finset.univ.erase v) \ A) + cutCard D B ((Finset.univ.erase v) \ B) := by
  have hvI : v ∉ A ∩ B := fun h => hvA (Finset.mem_inter.mp h).1
  have hvU : v ∉ A ∪ B := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hvA h1
    · exact hvB h2
  have hsplit : ∀ X : Finset V, v ∉ X →
      outCut D X = cutCard D X ((Finset.univ.erase v) \ X) + cutCard D X {v} := by
    intro X hvX
    unfold outCut
    rw [compl_eq_erase_sdiff_union_singleton hvX,
      cutCard_union_right D (by rw [Finset.disjoint_singleton_right]; simp)]
  have hsub := outCut_submod D A B
  rw [hsplit A hvA, hsplit B hvB, hsplit (A ∩ B) hvI, hsplit (A ∪ B) hvU] at hsub
  have hmod : cutCard D (A ∩ B) {v} + cutCard D (A ∪ B) {v} =
      cutCard D A {v} + cutCard D B {v} := by
    unfold cutCard cutArcs
    have h1 : ((A ∩ B) ×ˢ ({v} : Finset V)).filter (fun e => D.Adj e.1 e.2) =
        ((A ×ˢ ({v} : Finset V)).filter (fun e => D.Adj e.1 e.2)) ∩
        ((B ×ˢ ({v} : Finset V)).filter (fun e => D.Adj e.1 e.2)) := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_inter]; tauto
    have h2 : ((A ∪ B) ×ˢ ({v} : Finset V)).filter (fun e => D.Adj e.1 e.2) =
        ((A ×ˢ ({v} : Finset V)).filter (fun e => D.Adj e.1 e.2)) ∪
        ((B ×ˢ ({v} : Finset V)).filter (fun e => D.Adj e.1 e.2)) := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
    rw [h1, h2, Nat.add_comm]
    exact Finset.card_union_add_card_inter _ _
  omega

private lemma hasDecomp_of_delV {V : Type} [Fintype V] (D : Digraph V) (v : V)
    (hirr : ¬ D.Adj v v) (ho : 2 ≤ outDeg D v) (hi : 2 ≤ inDeg D v)
    (hdec : HasDecomp (delV D v)) : HasDecomp D := by
  rcases hdec with ⟨col', hcol'⟩
  unfold outDeg at ho
  unfold inDeg at hi
  rcases Finset.one_lt_card.mp (by omega : 1 < (outNbrs D v).card) with ⟨y₁, hy₁, y₂, hy₂, hy12⟩
  rcases Finset.one_lt_card.mp (by omega : 1 < (inNbrs D v).card) with ⟨x₁, hx₁, x₂, hx₂, hx12⟩
  have hvy₁ : D.Adj v y₁ := (Finset.mem_filter.mp hy₁).2
  have hvy₂ : D.Adj v y₂ := (Finset.mem_filter.mp hy₂).2
  have hx₁v : D.Adj x₁ v := (Finset.mem_filter.mp hx₁).2
  have hx₂v : D.Adj x₂ v := (Finset.mem_filter.mp hx₂).2
  have hy₁_ne : y₁ ≠ v := fun h => hirr (h ▸ hvy₁)
  have hy₂_ne : y₂ ≠ v := fun h => hirr (h ▸ hvy₂)
  have hx₁_ne : x₁ ≠ v := fun h => hirr (h ▸ hx₁v)
  have hx₂_ne : x₂ ≠ v := fun h => hirr (h ▸ hx₂v)
  let D₀ : Digraph V :=
    { Adj := fun a b =>
        (∃ ha : a ≠ v, ∃ hb : b ≠ v, D.Adj a b ∧ col' ⟨a, ha⟩ ⟨b, hb⟩ = 0) ∨
        (a = x₁ ∧ b = v) ∨ (a = v ∧ b = y₁) }
  let D₁ : Digraph V :=
    { Adj := fun a b =>
        (∃ ha : a ≠ v, ∃ hb : b ≠ v, D.Adj a b ∧ col' ⟨a, ha⟩ ⟨b, hb⟩ = 1) ∨
        (a = x₂ ∧ b = v) ∨ (a = v ∧ b = y₂) }
  refine hasDecomp_of_disjoint (D₀ := D₀) (D₁ := D₁) ?_ ?_ ?_ ?_ ?_
  · rintro a b (⟨_, _, hab, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hab
    · exact hx₁v
    · exact hvy₁
  · rintro a b (⟨_, _, hab, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hab
    · exact hx₂v
    · exact hvy₂
  · rintro a b ⟨h0, h1⟩
    rcases h0 with ⟨ha0, hb0, _, hc0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
    · rcases h1 with ⟨_, _, _, hc1⟩ | ⟨_, hb1⟩ | ⟨ha1, _⟩
      · exact absurd (hc0.symm.trans hc1) (by decide)
      · exact hb0 hb1
      · exact ha0 ha1
    · rcases h1 with ⟨_, hb1, _, _⟩ | ⟨ha1, _⟩ | ⟨ha1, _⟩
      · exact hb1 hb0
      · exact hx12 (ha0.symm.trans ha1)
      · exact hx₁_ne (ha0.symm.trans ha1)
    · rcases h1 with ⟨ha1, _, _, _⟩ | ⟨_, hb1⟩ | ⟨_, hb1⟩
      · exact ha1 ha0
      · exact hy₁_ne (hb0.symm.trans hb1)
      · exact hy12 (hb0.symm.trans hb1)
  · apply isStrong_of_root v
    · intro w
      by_cases hw : w = v
      · exact hw ▸ Relation.ReflTransGen.refl
      · have hp0 := hcol' 0 ⟨y₁, hy₁_ne⟩ ⟨w, hw⟩
        have hp := lift_reflTransGen (D := D₀)
          (fun a b (hab : (delV D v).Adj a b ∧ col' a b = 0) => Or.inl ⟨a.2, b.2, hab.1, hab.2⟩) hp0
        exact Relation.ReflTransGen.head (Or.inr (Or.inr ⟨rfl, rfl⟩)) hp
    · intro w
      by_cases hw : w = v
      · exact hw ▸ Relation.ReflTransGen.refl
      · have hp0 := hcol' 0 ⟨w, hw⟩ ⟨x₁, hx₁_ne⟩
        have hp := lift_reflTransGen (D := D₀)
          (fun a b (hab : (delV D v).Adj a b ∧ col' a b = 0) => Or.inl ⟨a.2, b.2, hab.1, hab.2⟩) hp0
        exact hp.tail (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · apply isStrong_of_root v
    · intro w
      by_cases hw : w = v
      · exact hw ▸ Relation.ReflTransGen.refl
      · have hp1 := hcol' 1 ⟨y₂, hy₂_ne⟩ ⟨w, hw⟩
        have hp := lift_reflTransGen (D := D₁)
          (fun a b (hab : (delV D v).Adj a b ∧ col' a b = 1) => Or.inl ⟨a.2, b.2, hab.1, hab.2⟩) hp1
        exact Relation.ReflTransGen.head (Or.inr (Or.inr ⟨rfl, rfl⟩)) hp
    · intro w
      by_cases hw : w = v
      · exact hw ▸ Relation.ReflTransGen.refl
      · have hp1 := hcol' 1 ⟨w, hw⟩ ⟨x₂, hx₂_ne⟩
        have hp := lift_reflTransGen (D := D₁)
          (fun a b (hab : (delV D v).Adj a b ∧ col' a b = 1) => Or.inl ⟨a.2, b.2, hab.1, hab.2⟩) hp1
        exact hp.tail (Or.inr (Or.inl ⟨rfl, rfl⟩))

private lemma hasDecomp_of_splitOut {V : Type} [Fintype V] (D : Digraph V) (v u y : V)
    (hirr : ¬ D.Adj v v) (ho : 2 ≤ outDeg D v) (hi : 2 ≤ inDeg D v)
    (hu : u ≠ v) (hy : y ≠ v) (huv : D.Adj u v) (hvy : D.Adj v y)
    (hdec : HasDecomp (addArc (delV D v) ⟨u, hu⟩ ⟨y, hy⟩)) : HasDecomp D := by
  rcases hdec with ⟨col', hcol'⟩
  unfold outDeg at ho
  unfold inDeg at hi
  let c : Fin 2 := col' ⟨u, hu⟩ ⟨y, hy⟩
  let c' : Fin 2 := if c = 0 then 1 else 0
  have hcc' : c ≠ c' := by
    dsimp only [c']
    split_ifs with h0
    · rw [h0]; decide
    · exact h0
  have hy_ex : ((outNbrs D v).erase y).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (by simp [outNbrs, hvy])]; omega
  rcases hy_ex with ⟨y', hy'⟩
  have hy'_ne : y' ≠ y := (Finset.mem_erase.mp hy').1
  have hvy' : D.Adj v y' := (Finset.mem_filter.mp (Finset.mem_erase.mp hy').2).2
  have hy'_nv : y' ≠ v := fun h => hirr (h ▸ hvy')
  have hu_ex : ((inNbrs D v).erase u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (by simp [inNbrs, huv])]; omega
  rcases hu_ex with ⟨u', hu'⟩
  have hu'_ne : u' ≠ u := (Finset.mem_erase.mp hu').1
  have hu'v : D.Adj u' v := (Finset.mem_filter.mp (Finset.mem_erase.mp hu').2).2
  have hu'_nv : u' ≠ v := fun h => hirr (h ▸ hu'v)
  let Dc : Digraph V :=
    { Adj := fun a b =>
        (∃ ha : a ≠ v, ∃ hb : b ≠ v, D.Adj a b ∧ col' ⟨a, ha⟩ ⟨b, hb⟩ = c) ∨
        (a = u ∧ b = v) ∨ (a = v ∧ b = y) }
  let Dc' : Digraph V :=
    { Adj := fun a b =>
        (∃ ha : a ≠ v, ∃ hb : b ≠ v, D.Adj a b ∧ col' ⟨a, ha⟩ ⟨b, hb⟩ = c') ∨
        (a = u' ∧ b = v) ∨ (a = v ∧ b = y') }
  refine hasDecomp_of_disjoint (D₀ := Dc) (D₁ := Dc') ?_ ?_ ?_ ?_ ?_
  · rintro a b (⟨_, _, hab, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hab
    · exact huv
    · exact hvy
  · rintro a b (⟨_, _, hab, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hab
    · exact hu'v
    · exact hvy'
  · rintro a b ⟨h0, h1⟩
    rcases h0 with ⟨ha0, hb0, _, hc0⟩ | ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
    · rcases h1 with ⟨_, _, _, hc1⟩ | ⟨_, hb1⟩ | ⟨ha1, _⟩
      · exact hcc' (hc0.symm.trans hc1)
      · exact hb0 hb1
      · exact ha0 ha1
    · rcases h1 with ⟨_, hb1, _, _⟩ | ⟨ha1, _⟩ | ⟨ha1, _⟩
      · exact hb1 hb0
      · exact hu'_ne (ha1.symm.trans ha0)
      · exact hu (ha0.symm.trans ha1)
    · rcases h1 with ⟨ha1, _, _, _⟩ | ⟨_, hb1⟩ | ⟨_, hb1⟩
      · exact ha1 ha0
      · exact hy (hb0.symm.trans hb1)
      · exact hy'_ne (hb1.symm.trans hb0)
  · -- Dc is strong via root v
    have hlift_c : ∀ a b : {x : V // x ≠ v}, Relation.ReflTransGen Dc.Adj a.1 b.1 := by
      intro a b
      have hp := hcol' c a b
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x z _ hxz ih =>
        rcases hxz with ⟨hstep | ⟨hx, hz⟩, hcol⟩
        · exact ih.tail (Or.inl ⟨x.2, z.2, hstep, hcol⟩)
        · have hx1 : x.1 = u := congrArg Subtype.val hx
          have hz1 : z.1 = y := congrArg Subtype.val hz
          exact (ih.tail (Or.inr (Or.inl ⟨hx1, rfl⟩))).tail (Or.inr (Or.inr ⟨rfl, hz1⟩))
    apply isStrong_of_root v
    · intro w
      by_cases hw : w = v
      · exact hw ▸ Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (Or.inr (Or.inr ⟨rfl, rfl⟩))
          (hlift_c ⟨y, hy⟩ ⟨w, hw⟩)
    · intro w
      by_cases hw : w = v
      · exact hw ▸ Relation.ReflTransGen.refl
      · exact (hlift_c ⟨w, hw⟩ ⟨u, hu⟩).tail (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · -- Dc' is strong via root v
    have hlift_c' : ∀ a b : {x : V // x ≠ v}, Relation.ReflTransGen Dc'.Adj a.1 b.1 := by
      intro a b
      have hp := hcol' c' a b
      induction hp with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x z _ hxz ih =>
        rcases hxz with ⟨hstep | ⟨hx, hz⟩, hcol⟩
        · exact ih.tail (Or.inl ⟨x.2, z.2, hstep, hcol⟩)
        · exfalso
          rw [hx, hz] at hcol
          exact hcc' hcol
    apply isStrong_of_root v
    · intro w
      by_cases hw : w = v
      · exact hw ▸ Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (Or.inr (Or.inr ⟨rfl, rfl⟩))
          (hlift_c' ⟨y', hy'_nv⟩ ⟨w, hw⟩)
    · intro w
      by_cases hw : w = v
      · exact hw ▸ Relation.ReflTransGen.refl
      · exact (hlift_c' ⟨w, hw⟩ ⟨u', hu'_nv⟩).tail (Or.inr (Or.inl ⟨rfl, rfl⟩))

private lemma outCut_delV_eq {V : Type} [Fintype V] (D : Digraph V) (v : V)
    (S : Finset {x : V // x ≠ v}) :
    outCut (delV D v) S =
      cutCard D (S.map ⟨Subtype.val, Subtype.val_injective⟩)
        ((Finset.univ.erase v) \ (S.map ⟨Subtype.val, Subtype.val_injective⟩)) := by
  let S' := S.map ⟨Subtype.val, Subtype.val_injective⟩
  unfold outCut cutCard cutArcs
  refine Finset.card_bij (fun e _ => (e.1.1, e.2.1)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_univ, and_true]
    refine ⟨⟨Finset.mem_map.mpr ⟨a, hab.1.1, rfl⟩, b.2, ?_⟩, hab.2⟩
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨c, hc, hce⟩
    simp only [Function.Embedding.coeFn_mk] at hce
    exact hab.1.2 ((Subtype.ext hce) ▸ hc)
  · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_univ, and_true] at hab
    rcases Finset.mem_map.mp hab.1.1 with ⟨a', ha', hae⟩
    simp only [Function.Embedding.coeFn_mk] at hae
    refine ⟨(a', ⟨b, hab.1.2.1⟩), ?_, Prod.ext hae rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
    refine ⟨⟨ha', ?_⟩, hae.symm ▸ hab.2⟩
    intro hb'
    exact hab.1.2.2 (Finset.mem_map.mpr ⟨⟨b, hab.1.2.1⟩, hb', rfl⟩)

private lemma isKArcStrong_delV_iff {V : Type} [Fintype V] (D : Digraph V) (v : V) (k : ℕ) :
    IsKArcStrong (delV D v) k ↔
      ∀ S : Finset V, S.Nonempty → v ∉ S → ((Finset.univ.erase v) \ S).Nonempty →
        k ≤ cutCard D S ((Finset.univ.erase v) \ S) := by
  rw [isKArcStrong_iff_outCut]
  constructor
  · intro h S hSne hvS hUne
    let S₀ : Finset {x : V // x ≠ v} := Finset.univ.filter (fun x => x.1 ∈ S)
    have hmap : S₀.map ⟨Subtype.val, Subtype.val_injective⟩ = S := by
      ext x
      simp only [S₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Subtype.exists]
      constructor
      · rintro ⟨a, _, haS, rfl⟩; exact haS
      · intro hxS; exact ⟨x, fun h => hvS (h ▸ hxS), hxS, rfl⟩
    have hS₀_ne : S₀.Nonempty := by
      rcases hSne with ⟨x, hx⟩
      exact ⟨⟨x, fun h => hvS (h ▸ hx)⟩, by simp [S₀, hx]⟩
    have hS₀_nu : S₀ ≠ Finset.univ := by
      rcases hUne with ⟨y, hy⟩
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      intro hu
      have : (⟨y, hy.1⟩ : {x : V // x ≠ v}) ∈ S₀ := hu ▸ Finset.mem_univ _
      exact hy.2 (Finset.mem_filter.mp this).2
    have hk := h S₀ hS₀_ne hS₀_nu
    rw [outCut_delV_eq, hmap] at hk
    exact hk
  · intro h S₀ hS₀_ne hS₀_nu
    rw [outCut_delV_eq]
    let S := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSne : S.Nonempty := by
      rcases hS₀_ne with ⟨a, ha⟩; exact ⟨a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
    have hvS : v ∉ S := by
      intro hv
      rcases Finset.mem_map.mp hv with ⟨a, _, hae⟩
      exact a.2 hae
    have hUne : ((Finset.univ.erase v) \ S).Nonempty := by
      have ⟨b, hb⟩ : ∃ b : {x : V // x ≠ v}, b ∉ S₀ := by
        by_contra hall; push Not at hall
        exact hS₀_nu (Finset.eq_univ_iff_forall.mpr hall)
      refine ⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, ?_⟩⟩
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨a, ha, hae⟩
      simp only [Function.Embedding.coeFn_mk] at hae
      exact hb ((Subtype.ext hae) ▸ ha)
    exact h S hSne hvS hUne

private lemma isKArcStrong_addArc_delV_of_cuts {V : Type} [Fintype V] (D : Digraph V) (v u y : V)
    (hu : u ≠ v) (hy : y ≠ v) (hno : ¬ D.Adj u y)
    (h : ∀ S : Finset V, S.Nonempty → v ∉ S → ((Finset.univ.erase v) \ S).Nonempty →
      2 ≤ cutCard D S ((Finset.univ.erase v) \ S) + (if u ∈ S ∧ y ∉ S then 1 else 0)) :
    IsKArcStrong (addArc (delV D v) ⟨u, hu⟩ ⟨y, hy⟩) 2 := by
  rw [isKArcStrong_iff_outCut]
  intro S₀ hS₀_ne hS₀_nu
  rw [outCut_addArc (delV D v) (a := ⟨u, hu⟩) (b := ⟨y, hy⟩) hno S₀, outCut_delV_eq D v S₀]
  let S := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hSne : S.Nonempty := by
    rcases hS₀_ne with ⟨a, ha⟩; exact ⟨a.1, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
  have hvS : v ∉ S := by
    intro hv; rcases Finset.mem_map.mp hv with ⟨a, _, hae⟩; exact a.2 hae
  have hUne : ((Finset.univ.erase v) \ S).Nonempty := by
    have ⟨b, hb⟩ : ∃ b : {x : V // x ≠ v}, b ∉ S₀ := by
      by_contra hall; push Not at hall
      exact hS₀_nu (Finset.eq_univ_iff_forall.mpr hall)
    refine ⟨b.1, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, ?_⟩⟩
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨a, ha, hae⟩
    simp only [Function.Embedding.coeFn_mk] at hae
    exact hb ((Subtype.ext hae) ▸ ha)
  have heq_u : (⟨u, hu⟩ : {x : V // x ≠ v}) ∈ S₀ ↔ u ∈ S := by
    simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hmem; exact ⟨⟨u, hu⟩, hmem, rfl⟩
    · rintro ⟨a, ha, hae⟩; exact (Subtype.ext (a1 := a) (a2 := ⟨u, hu⟩) hae) ▸ ha
  have heq_y : (⟨y, hy⟩ : {x : V // x ≠ v}) ∉ S₀ ↔ y ∉ S := by
    simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hnot ⟨a, ha, hae⟩; exact hnot ((Subtype.ext (a1 := a) (a2 := ⟨y, hy⟩) hae) ▸ ha)
    · intro hnot hy0; exact hnot ⟨⟨y, hy⟩, hy0, rfl⟩
  have hbase := h S hSne hvS hUne
  by_cases h1' : u ∈ S ∧ y ∉ S
  · rw [if_pos h1'] at hbase
    rw [if_pos ⟨heq_u.mpr h1'.1, heq_y.mpr h1'.2⟩]
    exact hbase
  · rw [if_neg h1'] at hbase
    rw [if_neg (fun h' => h1' ⟨heq_u.mp h'.1, heq_y.mp h'.2⟩)]
    exact hbase

-- Step 4: Theorem 1A (3-arc-strong tournament has a vertex v with D - v 2-arc-strong)

private def IsBadCut {V : Type} [Fintype V] (D : Digraph V) (v : V) (S : Finset V) : Prop :=
  S.Nonempty ∧ v ∉ S ∧ ((Finset.univ.erase v) \ S).Nonempty ∧
    cutCard D S ((Finset.univ.erase v) \ S) ≤ 1

private lemma badCut_size_ge_five {V : Type} [Fintype V] (D : Digraph V)
    (hT : IsTournament D) (h3 : IsKArcStrong D 3) (hcard : 2 ≤ Fintype.card V)
    {v : V} {S : Finset V} (hbad : IsBadCut D v S) :
    5 ≤ S.card ∧ 5 ≤ ((Finset.univ.erase v) \ S).card := by
  let U := (Finset.univ.erase v) \ S
  rcases hbad with ⟨hSne, hvS, hUne, hcut⟩
  change U.Nonempty at hUne
  change cutCard D S U ≤ 1 at hcut
  have hSc : Sᶜ = U ∪ {v} := compl_eq_erase_sdiff_union_singleton hvS
  have hUv : Disjoint U {v} := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hxv := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx1).1).1
    exact hxv (Finset.mem_singleton.mp hx2)
  have hS_ge5 : 5 ≤ S.card := by
    have hsum := sum_outDeg_eq D S
    have h3s : 3 * S.card ≤ ∑ x ∈ S, outDeg D x := by
      calc 3 * S.card = ∑ _x ∈ S, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ S, outDeg D x :=
          Finset.sum_le_sum (fun x _ => outDeg_ge_of_isKArcStrong D 3 hT.1 h3 hcard x)
    have hself := cutCard_self_tournament D S (fun x _ => hT.1 x) (fun a _ b _ h => hT.2 a b h)
    have hout : outCut D S = cutCard D S U + cutCard D S {v} := by
      unfold outCut; rw [hSc, cutCard_union_right D hUv]
    have hSv : cutCard D S {v} ≤ S.card := by
      unfold cutCard cutArcs
      calc ((S ×ˢ ({v} : Finset V)).filter (fun e => D.Adj e.1 e.2)).card
          ≤ (S ×ˢ ({v} : Finset V)).card := Finset.card_filter_le _ _
        _ = S.card := by simp
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
    have h2 : 6 * S.card ≤ S.card * (S.card - 1) + 2 * S.card + 2 := by omega
    by_contra hlt
    push Not at hlt
    interval_cases hScard : S.card <;> simp_all
  have hU_ge5 : 5 ≤ U.card := by
    have hUc : Uᶜ = S ∪ {v} := by
      ext x
      simp only [U, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_univ, and_true, Finset.mem_singleton]
      by_cases hxv : x = v
      · subst hxv; simp [hvS]
      · simp [hxv]
    have hSv_disj : Disjoint S {v} := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hvS (Finset.mem_singleton.mp hx2 ▸ hx1)
    have hsum := sum_inDeg_eq D U
    have h3u : 3 * U.card ≤ ∑ x ∈ U, inDeg D x := by
      calc 3 * U.card = ∑ _x ∈ U, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ x ∈ U, inDeg D x :=
          Finset.sum_le_sum (fun x _ => inDeg_ge_of_isKArcStrong D 3 hT.1 h3 hcard x)
    have hself := cutCard_self_tournament D U (fun x _ => hT.1 x) (fun a _ b _ h => hT.2 a b h)
    have hin : inCut D U = cutCard D S U + cutCard D {v} U := by
      unfold inCut; rw [hUc, cutCard_union_left D hSv_disj]
    have hvU : cutCard D {v} U ≤ U.card := by
      unfold cutCard cutArcs
      calc ((({v} : Finset V) ×ˢ U).filter (fun e => D.Adj e.1 e.2)).card
          ≤ (({v} : Finset V) ×ˢ U).card := Finset.card_filter_le _ _
        _ = U.card := by simp
    have hUpos : 1 ≤ U.card := Finset.card_pos.mpr hUne
    have h2 : 6 * U.card ≤ U.card * (U.card - 1) + 2 * U.card + 2 := by omega
    by_contra hlt
    push Not at hlt
    interval_cases hUcard : U.card <;> simp_all
  exact ⟨hS_ge5, hU_ge5⟩

private lemma no_min_badCut_left {V : Type} [Fintype V] (D : Digraph V)
    (hT : IsTournament D) (h3 : IsKArcStrong D 3) (hcard : 2 ≤ Fintype.card V)
    (hall : ∀ x : V, ∃ Sx : Finset V, IsBadCut D x Sx)
    (v : V) (S : Finset V) (hbad : IsBadCut D v S)
    (hmin : ∀ x : V, ∀ Sx : Finset V, IsBadCut D x Sx →
      S.card ≤ Sx.card ∧ S.card ≤ ((Finset.univ.erase x) \ Sx).card) : False := by
  have hS_semi : IsSemicomplete D :=
    ⟨hT.1, fun a b hab => by by_cases h : D.Adj a b; exact Or.inl h; exact Or.inr ((hT.2 b a hab.symm).mpr h)⟩
  let U := (Finset.univ.erase v) \ S
  have h5 := badCut_size_ge_five D hT h3 hcard hbad
  rcases hbad with ⟨hSne, hvS, hUne, hcutSU⟩
  change U.Nonempty at hUne
  change cutCard D S U ≤ 1 at hcutSU
  -- Core quadrant claim: for EVERY w ∈ S, D.Adj w v AND cutCard D (S.erase w) {v} ≤ 1
  have hquad : ∀ w ∈ S, D.Adj w v ∧ cutCard D (S.erase w) {v} ≤ 1 := by
    intro w hwS
    rcases hall w with ⟨Sw, hbadw⟩
    let Uw := (Finset.univ.erase w) \ Sw
    have h5w := badCut_size_ge_five D hT h3 hcard hbadw
    rcases hbadw with ⟨hSwne, hwSw, hUwne, hcutSwUw⟩
    change Uw.Nonempty at hUwne
    change cutCard D Sw Uw ≤ 1 at hcutSwUw
    have hwv : w ≠ v := fun h => hvS (h ▸ hwS)
    let A := S ∩ Sw
    let B := S ∩ Uw
    let C := U ∩ Sw
    let Dq := U ∩ Uw
    -- Basic disjointness of A, B, C, Dq, {v}, {w}
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hCD : Disjoint C Dq := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
    have hBD : Disjoint B Dq := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
    have hAD : Disjoint A Dq := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
    have hwA : w ∉ A := fun h => hwSw (Finset.mem_inter.mp h).2
    have hwB : w ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).1).1 rfl
    have hwC : w ∉ C := fun h => hwSw (Finset.mem_inter.mp h).2
    have hwD : w ∉ Dq := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).1).1 rfl
    have hvA : v ∉ A := fun h => hvS (Finset.mem_inter.mp h).1
    have hvB : v ∉ B := fun h => hvS (Finset.mem_inter.mp h).1
    have hvC : v ∉ C := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1).1 rfl
    have hvD : v ∉ Dq := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1).1 rfl
    have hS_eq : S = A ∪ B ∪ {w} := by
      ext x
      simp only [A, B, Uw, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
      by_cases hxw : x = w
      · subst hxw; simp [hwS]
      · simp only [hxw, or_false]; tauto
    have hU_eq : U = C ∪ Dq := by
      ext x
      simp only [C, Dq, U, Uw, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hxv, hxS⟩
        have hxw : x ≠ w := fun h => hxS (h ▸ hwS)
        by_cases hxSw : x ∈ Sw
        · exact Or.inl ⟨⟨hxv, hxS⟩, hxSw⟩
        · exact Or.inr ⟨⟨hxv, hxS⟩, hxw, hxSw⟩
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    have hAB_w : Disjoint (A ∪ B) {w} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_union]; push Not; exact ⟨hwA, hwB⟩
    -- Split on v ∈ Sw (impossible!) vs v ∉ Sw
    by_cases hvSw : v ∈ Sw
    · -- Case 2: v ∈ Sw -> Sw = A ∪ C ∪ {v}, Uw = B ∪ Dq
      exfalso
      have hSw_eq : Sw = A ∪ C ∪ {v} := by
        ext x
        simp only [A, C, U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
        by_cases hxv : x = v
        · subst hxv; simp [hvSw]
        · simp only [hxv, or_false]; tauto
      have hUw_eq : Uw = B ∪ Dq := by
        ext x
        simp only [B, Dq, U, Uw, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨hxw, hxSw⟩
          have hxv : x ≠ v := fun h => hxSw (h ▸ hvSw)
          by_cases hxS : x ∈ S
          · exact Or.inl ⟨hxS, hxw, hxSw⟩
          · exact Or.inr ⟨⟨hxv, hxS⟩, hxw, hxSw⟩
        · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> exact h2
      -- First prove Dq = ∅
      have hDq_empty : Dq = ∅ := by
        by_contra hDq_ne
        have hDq_pos : Dq.Nonempty := Finset.nonempty_iff_ne_empty.mpr hDq_ne
        have hDq_nu : Dq ≠ Finset.univ := fun hu => hvD (hu ▸ Finset.mem_univ v)
        have h3D : 3 ≤ inCut D Dq := (isKArcStrong_iff_inCut D 3).mp h3 Dq hDq_pos hDq_nu
        have hDqc : Dqᶜ = S ∪ (C ∪ {v}) := by
          ext x
          simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_singleton,
            C, Dq, U, Uw, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase,
            Finset.mem_univ, and_true]
          by_cases hxv : x = v
          · subst hxv; simp
          · by_cases hxS : x ∈ S
            · simp [hxS]
            · have hxw : x ≠ w := fun h => hxS (h ▸ hwS)
              simp [hxv, hxS, hxw]
        have hdisj_Dqc : Disjoint S (C ∪ {v}) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_union.mp hx2 with hxC | hxv
          · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hxC).1).2 hx1
          · exact hvS (Finset.mem_singleton.mp hxv ▸ hx1)
        have hinD : inCut D Dq = cutCard D S Dq + cutCard D (C ∪ {v}) Dq := by
          unfold inCut; rw [hDqc, cutCard_union_left D hdisj_Dqc]
        have hle1 : cutCard D S Dq ≤ cutCard D S U :=
          cutCard_mono_right D (by rw [hU_eq]; exact Finset.subset_union_right)
        have hle2 : cutCard D (C ∪ {v}) Dq ≤ cutCard D Sw Uw := by
          calc cutCard D (C ∪ {v}) Dq ≤ cutCard D Sw Dq :=
                cutCard_mono_left D (by
                  rw [hSw_eq]; intro x hx; rcases Finset.mem_union.mp hx with h | h
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
                  · exact Finset.mem_union_right _ h)
            _ ≤ cutCard D Sw Uw :=
                cutCard_mono_right D (by rw [hUw_eq]; exact Finset.subset_union_right)
        omega
      -- Since Dq = ∅, C = U and B = Uw, so |B| * |C| ≥ 5 * 5 = 25 > 2
      have hCU : C = U := by rw [hU_eq, hDq_empty, Finset.union_empty]
      have hBUw : B = Uw := by rw [hUw_eq, hDq_empty, Finset.union_empty]
      have hprod := cutCard_semicomplete D hS_semi hBC
      have hBC1 : cutCard D B C ≤ cutCard D S U := by
        calc cutCard D B C ≤ cutCard D S C :=
              cutCard_mono_left D (by rw [hS_eq]; intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx))
          _ ≤ cutCard D S U := cutCard_mono_right D (by rw [hCU])
      have hCB1 : cutCard D C B ≤ cutCard D Sw Uw := by
        calc cutCard D C B ≤ cutCard D Sw B :=
              cutCard_mono_left D (by rw [hSw_eq]; intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx))
          _ ≤ cutCard D Sw Uw := cutCard_mono_right D (by rw [hBUw])
      rw [hCU, hBUw] at hprod hBC1 hCB1
      have : 5 * 5 ≤ Uw.card * U.card := Nat.mul_le_mul h5w.2 h5.2
      omega
    · -- Case 1: v ∉ Sw, so v ∈ Uw -> Sw = A ∪ C, Uw = B ∪ Dq ∪ {v}
      have hSw_eq : Sw = A ∪ C := by
        ext x
        simp only [A, C, U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hxSw
          have hxv : x ≠ v := fun h => hvSw (h ▸ hxSw)
          by_cases hxS : x ∈ S
          · exact Or.inl ⟨hxS, hxSw⟩
          · exact Or.inr ⟨⟨hxv, hxS⟩, hxSw⟩
        · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> exact h2
      have hUw_eq : Uw = B ∪ Dq ∪ {v} := by
        ext x
        simp only [B, Dq, U, Uw, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
        by_cases hxv : x = v
        · subst hxv; simp [hwv.symm, hvSw]
        · simp only [hxv, or_false]; tauto
      have hBD_v : Disjoint (B ∪ Dq) {v} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_union]; push Not; exact ⟨hvB, hvD⟩
      -- Show A is nonempty
      have hAne : A.Nonempty := by
        by_contra hAemp
        rw [Finset.not_nonempty_iff_eq_empty] at hAemp
        have hC_eq : C = Sw := by rw [hSw_eq, hAemp, Finset.empty_union]
        have hB_card : B.card = S.card - 1 := by
          have hS' : S = B ∪ {w} := by rw [hS_eq, hAemp, Finset.empty_union]
          rw [hS', Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hwB),
            Finset.card_singleton]
          omega
        have hprod := cutCard_semicomplete D hS_semi hBC
        have hBC1 : cutCard D B C ≤ cutCard D S U := by
          calc cutCard D B C ≤ cutCard D S C :=
                cutCard_mono_left D (by rw [hS_eq]; intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx))
            _ ≤ cutCard D S U := cutCard_mono_right D (by rw [hU_eq]; exact Finset.subset_union_left)
        have hCB1 : cutCard D C B ≤ cutCard D Sw Uw := by
          calc cutCard D C B ≤ cutCard D Sw B :=
                cutCard_mono_left D (by rw [hC_eq])
            _ ≤ cutCard D Sw Uw :=
                cutCard_mono_right D (by rw [hUw_eq]; intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx))
        rw [hC_eq, hB_card] at hprod
        rw [hC_eq] at hBC1 hCB1
        have : 4 * 5 ≤ (S.card - 1) * Sw.card := Nat.mul_le_mul (by omega) h5w.1
        omega
      -- Show cutCard D A (univ.erase w \ A) ≥ 2 by minimality of S.card
      have hA_lt : A.card < S.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, ?_⟩
        intro heq; exact hwA (heq ▸ hwS)
      have hAc_eq : (Finset.univ.erase w) \ A = B ∪ C ∪ Dq ∪ {v} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_union, Finset.mem_singleton]
        by_cases hxv : x = v
        · subst hxv; simp [hwv.symm, hvA]
        · simp only [hxv, or_false]
          simp only [A, B, C, Dq, U, Uw, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_erase,
            Finset.mem_univ, and_true]
          by_cases hxw : x = w
          · subst hxw; simp [hwSw]
          · simp [hxw, hxv]; tauto
      have hA_cut2 : 2 ≤ cutCard D A (B ∪ C ∪ Dq ∪ {v}) := by
        by_contra hlt; push Not at hlt
        have hbadA : IsBadCut D w A := by
          refine ⟨hAne, hwA, ?_, ?_⟩
          · rw [hAc_eq]; exact ⟨v, Finset.mem_union_right _ (Finset.mem_singleton_self v)⟩
          · rw [hAc_eq]; omega
        have := (hmin w A hbadA).1
        omega
      -- Exact 12-term quadrant identity!
      have hSU_exp : cutCard D S U =
          cutCard D A C + cutCard D A Dq + cutCard D B C + cutCard D B Dq +
          cutCard D {w} C + cutCard D {w} Dq := by
        rw [hS_eq, hU_eq, cutCard_union_left D hAB_w, cutCard_union_left D hAB,
          cutCard_union_right D hCD, cutCard_union_right D hCD, cutCard_union_right D hCD]
        omega
      have hSwUw_exp : cutCard D Sw Uw =
          cutCard D A B + cutCard D A Dq + cutCard D A {v} +
          cutCard D C B + cutCard D C Dq + cutCard D C {v} := by
        rw [hSw_eq, hUw_eq, cutCard_union_left D hAC,
          cutCard_union_right D hBD_v, cutCard_union_right D hBD,
          cutCard_union_right D hBD_v, cutCard_union_right D hBD]
        omega
      have hA_exp : cutCard D A (B ∪ C ∪ Dq ∪ {v}) =
          cutCard D A B + cutCard D A C + cutCard D A Dq + cutCard D A {v} := by
        have hBC_D : Disjoint (B ∪ C) Dq := Finset.disjoint_union_left.mpr ⟨hBD, hCD⟩
        have hBCD_v : Disjoint (B ∪ C ∪ Dq) {v} := by
          rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_union]
          push Not; exact ⟨⟨hvB, hvC⟩, hvD⟩
        rw [cutCard_union_right D hBCD_v, cutCard_union_right D hBC_D, cutCard_union_right D hBC]
      -- From hA_cut2 and hSU_exp + hSwUw_exp ≤ 2, all remaining terms are 0!
      have hBC_zero : cutCard D B C + cutCard D C B = 0 := by omega
      have hwC_zero : cutCard D {w} C = 0 := by omega
      have hwD_zero : cutCard D {w} Dq = 0 := by omega
      have hAv_le : cutCard D A {v} ≤ 1 := by omega
      have hACDv_eq : cutCard D A C + cutCard D A Dq + cutCard D A {v} ≤ 2 := by omega
      -- Since C ≠ ∅ (else Sw = A has Sw.card < S.card!), B.card * C.card = 0 forces B = ∅!
      have hC_ne : C.Nonempty := by
        by_contra hCemp
        rw [Finset.not_nonempty_iff_eq_empty] at hCemp
        have hSwA : Sw = A := by rw [hSw_eq, hCemp, Finset.union_empty]
        have := (hmin w Sw ⟨hSwne, hwSw, hUwne, hcutSwUw⟩).1
        rw [hSwA] at this
        omega
      have hB_empty : B = ∅ := by
        have hprod := cutCard_semicomplete D hS_semi hBC
        have hCpos : 0 < C.card := Finset.card_pos.mpr hC_ne
        have hB0 : B.card = 0 := by
          by_contra hBpos
          have : 1 ≤ B.card * C.card := Nat.mul_pos (Nat.pos_of_ne_zero hBpos) hCpos
          omega
        exact Finset.card_eq_zero.mp hB0
      have hA_erase : A = S.erase w := by
        rw [hS_eq, hB_empty, Finset.union_empty]
        ext x
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
        constructor
        · intro hx; exact ⟨fun h => hwA (h ▸ hx), Or.inl hx⟩
        · rintro ⟨hxw, hxA | hxw'⟩
          · exact hxA
          · exact absurd hxw' hxw
      -- Compute outCut D S = cutCard D S (U ∪ {v}) ≥ 3 -> forces cutCard D {w} {v} = 1!
      have hSc : Sᶜ = U ∪ {v} := compl_eq_erase_sdiff_union_singleton hvS
      have hUv : Disjoint U {v} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_sdiff, Finset.mem_erase]
        intro h; exact h.1.1 rfl
      have hAw : Disjoint A {w} := Finset.disjoint_singleton_right.mpr hwA
      have hS_Aw : S = A ∪ {w} := by rw [hS_eq, hB_empty, Finset.union_empty]
      have hS_nu : S ≠ Finset.univ := fun hu => hvS (hu ▸ Finset.mem_univ v)
      have h3S : 3 ≤ outCut D S := (isKArcStrong_iff_outCut D 3).mp h3 S hSne hS_nu
      have houtS : outCut D S =
          cutCard D A C + cutCard D A Dq + cutCard D A {v} +
          cutCard D {w} C + cutCard D {w} Dq + cutCard D {w} {v} := by
        unfold outCut
        rw [hSc, hS_Aw, cutCard_union_left D hAw,
          cutCard_union_right D hUv, cutCard_union_right D hUv, hU_eq,
          cutCard_union_right D hCD, cutCard_union_right D hCD]
        omega
      have hwv_pos : 0 < cutCard D {w} {v} := by omega
      rcases (cutCard_pos_iff D {w} {v}).mp hwv_pos with ⟨a, ha, b, hb, hab⟩
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
      exact ⟨hab, hA_erase ▸ hAv_le⟩
  -- Apply hquad to w₁ ∈ S to find w₂ ∈ S.erase w₁ with ¬ D.Adj w₂ v, then contradict hquad w₂!
  rcases hSne with ⟨w₁, hw₁⟩
  have h1 := (hquad w₁ hw₁).2
  have hcard_er : 4 ≤ (S.erase w₁).card := by rw [Finset.card_erase_of_mem hw₁]; omega
  have hex_not : ∃ w₂ ∈ S.erase w₁, ¬ D.Adj w₂ v := by
    by_contra hall_adj
    push Not at hall_adj
    have hge : (S.erase w₁).card ≤ cutCard D (S.erase w₁) {v} := by
      unfold cutCard cutArcs
      have heq : ((S.erase w₁) ×ˢ ({v} : Finset V)).filter (fun e => D.Adj e.1 e.2) =
          (S.erase w₁) ×ˢ ({v} : Finset V) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
        constructor
        · intro h; exact h.1
        · rintro ⟨ha, rfl⟩; exact ⟨⟨ha, rfl⟩, hall_adj a ha⟩
      rw [heq, Finset.card_product, Finset.card_singleton, mul_one]
    omega
  rcases hex_not with ⟨w₂, hw₂, hnot⟩
  exact hnot (hquad w₂ (Finset.mem_erase.mp hw₂).2).1

private lemma exists_delV_twoArcStrong_of_threeArcStrong {V : Type} [Fintype V] (D : Digraph V)
    (hT : IsTournament D) (h3 : IsKArcStrong D 3) (hcard : 2 ≤ Fintype.card V) :
    ∃ v : V, IsKArcStrong (delV D v) 2 := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ x : V, ∃ Sx : Finset V, IsBadCut D x Sx := by
    intro x
    have hx := hnone x
    rw [isKArcStrong_delV_iff] at hx
    push Not at hx
    rcases hx with ⟨Sx, h1, h2, h3', h4⟩
    exact ⟨Sx, h1, h2, h3', by omega⟩
  let pairs : Finset (V × Finset V) :=
    (Finset.univ : Finset (V × Finset V)).filter (fun p => IsBadCut D p.1 p.2)
  have hpne : pairs.Nonempty := by
    have ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases hall v₀ with ⟨S₀, hS₀⟩
    exact ⟨(v₀, S₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₀⟩⟩
  let score (p : V × Finset V) : ℕ := min p.2.card (((Finset.univ.erase p.1) \ p.2).card)
  rcases Finset.exists_min_image pairs score hpne with ⟨⟨v, S⟩, hvS_mem, hmin⟩
  have hbad : IsBadCut D v S := (Finset.mem_filter.mp hvS_mem).2
  by_cases hle : S.card ≤ ((Finset.univ.erase v) \ S).card
  · apply no_min_badCut_left D hT h3 hcard hall v S hbad
    intro x Sx hbadx
    have hle' := hmin (x, Sx) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadx⟩)
    dsimp only [score] at hle'
    rw [min_eq_left hle] at hle'
    exact ⟨le_trans hle' (min_le_left _ _), le_trans hle' (min_le_right _ _)⟩
  · -- Reverse D so U becomes the smaller side!
    let U := (Finset.univ.erase v) \ S
    have hT_rev : IsTournament (revD D) :=
      ⟨hT.1, fun a b hab => by
        dsimp only [revD]; exact hT.2 b a hab.symm⟩
    have h3_rev : IsKArcStrong (revD D) 3 := (isKArcStrong_revD D 3).mpr h3
    have hinv : ∀ (x : V) (A : Finset V), x ∉ A →
        (Finset.univ.erase x) \ ((Finset.univ.erase x) \ A) = A := by
      intro x A hxA; ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨hyx, hnot⟩; by_contra hyA; exact hnot ⟨hyx, hyA⟩
      · intro hyA; exact ⟨fun h => hxA (h ▸ hyA), fun h => h.2 hyA⟩
    have hbad_rev : ∀ (x : V) (A : Finset V), IsBadCut D x A →
        IsBadCut (revD D) x ((Finset.univ.erase x) \ A) := by
      intro x A ⟨h1, h2, h3', h4⟩
      refine ⟨h3', by simp, by rw [hinv x A h2]; exact h1, ?_⟩
      rw [hinv x A h2, cutCard_revD]; exact h4
    have hall_rev : ∀ x : V, ∃ Sx : Finset V, IsBadCut (revD D) x Sx := by
      intro x; rcases hall x with ⟨Sx, hSx⟩
      exact ⟨(Finset.univ.erase x) \ Sx, hbad_rev x Sx hSx⟩
    apply no_min_badCut_left (revD D) hT_rev h3_rev hcard hall_rev v U (hbad_rev v S hbad)
    intro x Sx hbadx
    have hbadx' : IsBadCut D x ((Finset.univ.erase x) \ Sx) := by
      rcases hbadx with ⟨h1, h2, h3', h4⟩
      refine ⟨h3', by simp, by rw [hinv x Sx h2]; exact h1, ?_⟩
      rw [hinv x Sx h2, ← cutCard_revD]; exact h4
    have hle' := hmin (x, (Finset.univ.erase x) \ Sx)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadx'⟩)
    dsimp only [score] at hle'
    rw [min_eq_right (le_of_not_ge hle), hinv x Sx hbadx.2.1] at hle'
    exact ⟨le_trans hle' (min_le_right _ _), le_trans hle' (min_le_left _ _)⟩

-- Step 5: Claim 1B (degree-2 vertex deletion or single-arc split-off when |V| ≥ 6)

private lemma del_or_split_at_O2_vertex {V : Type} [Fintype V] (D : Digraph V)
    (hS : IsSemicomplete D) (h2 : IsKArcStrong D 2) (h6 : 6 ≤ Fintype.card V)
    (hno2 : ∀ X : Finset V, 2 ≤ X.card → X.card ≤ Fintype.card V - 2 → 3 ≤ outCut D X)
    (v y₁ y₂ : V) (hy12 : y₁ ≠ y₂) (houtv : outNbrs D v = {y₁, y₂}) (hy₂_hi : 3 ≤ inDeg D y₂)
    (hopt : (∀ w : V, outDeg D w = 2 → ¬ D.Adj w v) ∨
      (∃ c : V, (∀ w : V, outDeg D w = 2 → D.Adj w v → w = c) ∧
        (¬ D.Adj c y₁ ∨ (3 ≤ inDeg D y₁ ∧ ¬ D.Adj c y₂)))) :
    IsKArcStrong (delV D v) 2 ∨
      ∃ u y : V, ∃ (hu : u ≠ v) (hy : y ≠ v), u ≠ y ∧ D.Adj u v ∧ D.Adj v y ∧ ¬ D.Adj u y ∧
        IsKArcStrong (addArc (delV D v) ⟨u, hu⟩ ⟨y, hy⟩) 2 := by
  by_cases hdel : IsKArcStrong (delV D v) 2
  · exact Or.inl hdel
  right
  have hvy₁ : D.Adj v y₁ := (Finset.mem_filter.mp (houtv ▸ Finset.mem_insert_self y₁ {y₂})).2
  have hvy₂ : D.Adj v y₂ := (Finset.mem_filter.mp (houtv ▸
    Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂))).2
  have hy₁_nv : y₁ ≠ v := fun h => hS.1 v (h ▸ hvy₁)
  have hy₂_nv : y₂ ≠ v := fun h => hS.1 v (h ▸ hvy₂)
  -- Helper: any proper nonempty cut (S, U) of delV D v has cutCard ≥ 1, and if = 1 then y₁ ∈ U
  have hstrong_delV : ∀ S : Finset V, S.Nonempty → v ∉ S → ((Finset.univ.erase v) \ S).Nonempty →
      1 ≤ cutCard D S ((Finset.univ.erase v) \ S) := by
    intro S hSne hvS hUne
    let U := (Finset.univ.erase v) \ S
    have hUeq : (insert v S)ᶜ = U := by
      ext x
      simp only [U, Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_univ, and_true]
      tauto
    by_cases hU1 : U.card = 1
    · rcases Finset.card_eq_one.mp hU1 with ⟨u, hu⟩
      have hu_in : 2 ≤ inDeg D u := inDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) u
      have hu_cut : inDeg D u = cutCard D S {u} + cutCard D {v} {u} := by
        rw [← inCut_singleton D u (hS.1 u)]
        unfold inCut
        have huc : ({u} : Finset V)ᶜ = S ∪ {v} := by
          ext x
          have hxU : x ∈ U ↔ x = u := by rw [hu, Finset.mem_singleton]
          simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_union]
          rw [← hxU]
          simp only [U, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
          tauto
        rw [huc, cutCard_union_left D (Finset.disjoint_singleton_right.mpr hvS)]
      have hvu : cutCard D {v} {u} ≤ 1 := by
        unfold cutCard cutArcs
        calc ((({v} : Finset V) ×ˢ ({u} : Finset V)).filter (fun e => D.Adj e.1 e.2)).card
            ≤ (({v} : Finset V) ×ˢ ({u} : Finset V)).card := Finset.card_filter_le _ _
          _ = 1 := by simp
      change 1 ≤ cutCard D S U
      rw [hu]; omega
    · have hU2 : 2 ≤ U.card := by have : 1 ≤ U.card := Finset.card_pos.mpr hUne; omega
      have hSv_card : (insert v S).card = S.card + 1 := Finset.card_insert_of_notMem hvS
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
      have hU_compl : U.card = Fintype.card V - (insert v S).card := by
        rw [← hUeq, Finset.card_compl]
      have h3 : 3 ≤ outCut D (insert v S) := hno2 (insert v S) (by omega) (by omega)
      have hsplit : outCut D (insert v S) = cutCard D S U + cutCard D {v} U := by
        unfold outCut
        rw [hUeq, show insert v S = S ∪ {v} by ext x; simp,
          cutCard_union_left D (Finset.disjoint_singleton_right.mpr hvS)]
      have hvU : cutCard D {v} U ≤ 2 := by
        have hle : cutCard D {v} U ≤ outCut D {v} := by
          unfold outCut
          exact cutCard_mono_right D (fun x hx => Finset.mem_compl.mpr
            (Finset.mem_singleton.not.mpr (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1))
        rw [outCut_singleton D v (hS.1 v)] at hle
        have hv2 : outDeg D v = 2 := by unfold outDeg; rw [houtv, Finset.card_pair hy12]
        omega
      change 1 ≤ cutCard D S U
      omega
  have hone_hit : ∀ S : Finset V, S.Nonempty → v ∉ S → ((Finset.univ.erase v) \ S).Nonempty →
      cutCard D S ((Finset.univ.erase v) \ S) = 1 →
      (y₁ ∉ S ∧ (3 ≤ inDeg D y₁ → y₂ ∉ S)) := by
    intro S hSne hvS hUne h1
    let U := (Finset.univ.erase v) \ S
    have hUeq : (insert v S)ᶜ = U := by
      ext x
      simp only [U, Finset.mem_compl, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase,
        Finset.mem_univ, and_true]
      tauto
    by_cases hU1 : U.card = 1
    · rcases Finset.card_eq_one.mp hU1 with ⟨u, hu⟩
      have hu_cut : inDeg D u = cutCard D S {u} + cutCard D {v} {u} := by
        rw [← inCut_singleton D u (hS.1 u)]
        unfold inCut
        have huc : ({u} : Finset V)ᶜ = S ∪ {v} := by
          ext x
          have hxU : x ∈ U ↔ x = u := by rw [hu, Finset.mem_singleton]
          simp only [Finset.mem_compl, Finset.mem_singleton, Finset.mem_union]
          rw [← hxU]
          simp only [U, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
          tauto
        rw [huc, cutCard_union_left D (Finset.disjoint_singleton_right.mpr hvS)]
      have hvu_le : cutCard D {v} {u} ≤ 1 := by
        unfold cutCard cutArcs
        calc ((({v} : Finset V) ×ˢ ({u} : Finset V)).filter (fun e => D.Adj e.1 e.2)).card
            ≤ (({v} : Finset V) ×ˢ ({u} : Finset V)).card := Finset.card_filter_le _ _
          _ = 1 := by simp
      have hSu1 : cutCard D S {u} = 1 := by rw [← hu]; exact h1
      have hu_in : 2 ≤ inDeg D u := inDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) u
      have hvu1 : 0 < cutCard D {v} {u} := by omega
      rcases (cutCard_pos_iff D {v} {u}).mp hvu1 with ⟨a, ha, b, hb, hab⟩
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
      have hu_mem : u ∈ ({y₁, y₂} : Finset V) := houtv ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, hab⟩
      have hu_in2 : inDeg D u = 2 := by omega
      have hu_eq_y₁ : u = y₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl
        · rfl
        · omega
      have hy₁U : y₁ ∈ U := by rw [hu, hu_eq_y₁]; exact Finset.mem_singleton_self y₁
      refine ⟨(Finset.mem_sdiff.mp hy₁U).2, fun hy₁_hi => by rw [hu_eq_y₁] at hu_in2; omega⟩
    · have hU2 : 2 ≤ U.card := by have : 1 ≤ U.card := Finset.card_pos.mpr hUne; omega
      have hSv_card : (insert v S).card = S.card + 1 := Finset.card_insert_of_notMem hvS
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
      have hU_compl : U.card = Fintype.card V - (insert v S).card := by
        rw [← hUeq, Finset.card_compl]
      have h3 : 3 ≤ outCut D (insert v S) := hno2 (insert v S) (by omega) (by omega)
      have hsplit : outCut D (insert v S) = cutCard D S U + cutCard D {v} U := by
        unfold outCut
        rw [hUeq, show insert v S = S ∪ {v} by ext x; simp,
          cutCard_union_left D (Finset.disjoint_singleton_right.mpr hvS)]
      have hvU2 : 2 ≤ cutCard D {v} U := by change cutCard D S U = 1 at h1; omega
      have hsub : cutArcs D {v} U ⊆ {(v, y₁), (v, y₂)} := by
        intro ⟨a, b⟩ hab
        simp only [cutArcs, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hab
        rcases hab with ⟨⟨rfl, _⟩, hadj⟩
        have hb : b ∈ ({y₁, y₂} : Finset V) := houtv ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, hadj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and] at hb ⊢
        exact hb
      have heq_arcs : cutArcs D {v} U = {(v, y₁), (v, y₂)} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (by simp [hy12])]; exact hvU2)
      have hy₁U : y₁ ∈ U := by
        have hm : (v, y₁) ∈ cutArcs D {v} U := by rw [heq_arcs]; simp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2
      have hy₂U : y₂ ∈ U := by
        have hm : (v, y₂) ∈ cutArcs D {v} U := by rw [heq_arcs]; simp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hm).1).2
      exact ⟨(Finset.mem_sdiff.mp hy₁U).2, fun _ => (Finset.mem_sdiff.mp hy₂U).2⟩
  -- Define Bad = {S | S.Nonempty ∧ v ∉ S ∧ y₁ ∉ S ∧ cutCard D S (erase v \ S) = 1}
  let isBad (S : Finset V) : Prop :=
    S.Nonempty ∧ v ∉ S ∧ y₁ ∉ S ∧ cutCard D S ((Finset.univ.erase v) \ S) = 1
  let Bad : Finset (Finset V) := (Finset.univ : Finset (Finset V)).filter isBad
  have hBad_ne : Bad.Nonempty := by
    rw [isKArcStrong_delV_iff] at hdel
    push Not at hdel
    rcases hdel with ⟨S, hSne, hvS, hUne, hlt⟩
    have hge1 := hstrong_delV S hSne hvS hUne
    have h1 : cutCard D S ((Finset.univ.erase v) \ S) = 1 := by omega
    have hy1 := (hone_hit S hSne hvS hUne h1).1
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne, hvS, hy1, h1⟩⟩
  rcases Finset.exists_min_image Bad Finset.card hBad_ne with ⟨M, hMBad, hMmin⟩
  have hM : isBad M := (Finset.mem_filter.mp hMBad).2
  rcases hM with ⟨hMne, hvM, hy₁M, hMcut⟩
  -- Helper: submodularity on delV D v shows if S ∈ Bad meets M, then M ⊆ S
  have hM_sub_of_inter : ∀ S ∈ Bad, (M ∩ S).Nonempty → M ⊆ S := by
    intro S hSBad hMSne
    rcases (Finset.mem_filter.mp hSBad).2 with ⟨_, hvS, hy₁S, hScut⟩
    have hvI : v ∉ M ∩ S := fun h => hvM (Finset.mem_inter.mp h).1
    have hvU : v ∉ M ∪ S := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hvM h1
      · exact hvS h2
    have hy₁U : y₁ ∉ M ∪ S := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hy₁M h1
      · exact hy₁S h2
    have hsub := cutCard_erase_submod D v hvM hvS
    have hI_ge1 : 1 ≤ cutCard D (M ∩ S) ((Finset.univ.erase v) \ (M ∩ S)) :=
      hstrong_delV (M ∩ S) hMSne hvI
        ⟨y₁, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy₁_nv, Finset.mem_univ _⟩,
          fun h => hy₁M (Finset.mem_inter.mp h).1⟩⟩
    have hU_ge1 : 1 ≤ cutCard D (M ∪ S) ((Finset.univ.erase v) \ (M ∪ S)) :=
      hstrong_delV (M ∪ S) (by rcases hMne with ⟨x, hx⟩; exact ⟨x, Finset.mem_union_left S hx⟩) hvU
        ⟨y₁, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy₁_nv, Finset.mem_univ _⟩, hy₁U⟩⟩
    have hI_bad : M ∩ S ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMSne, hvI,
      fun h => hy₁M (Finset.mem_inter.mp h).1, by omega⟩
    have hcard_le := hMmin (M ∩ S) hI_bad
    have heq : M ∩ S = M := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_le
    exact heq ▸ Finset.inter_subset_right
  -- Split on |M| ≥ 2 vs |M| = 1
  by_cases hM2 : 2 ≤ M.card
  · -- M ⊆ S for EVERY S ∈ Bad!
    have hM_sub_all : ∀ S ∈ Bad, M ⊆ S := by
      intro S hSBad
      by_cases hinter : (M ∩ S).Nonempty
      · exact hM_sub_of_inter S hSBad hinter
      · exfalso
        have hdisj : Disjoint M S := Finset.disjoint_iff_inter_eq_empty.mpr
          (Finset.not_nonempty_iff_eq_empty.mp hinter)
        have hSge : 2 ≤ S.card := le_trans hM2 (hMmin S hSBad)
        have hprod := cutCard_semicomplete D hS hdisj
        rcases (Finset.mem_filter.mp hSBad).2 with ⟨_, hvS, _, hScut⟩
        have hMS_le : cutCard D M S ≤ 1 := by
          rw [← hMcut]
          apply cutCard_mono_right D
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hvS (h ▸ hx), Finset.mem_univ _⟩,
            Finset.disjoint_right.mp hdisj hx⟩
        have hSM_le : cutCard D S M ≤ 1 := by
          rw [← hScut]
          apply cutCard_mono_right D
          intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hvM (h ▸ hx), Finset.mem_univ _⟩,
            Finset.disjoint_left.mp hdisj hx⟩
        have : 2 * 2 ≤ M.card * S.card := Nat.mul_le_mul hM2 hSge
        omega
    -- Show cutCard D M {v} ≥ 2, so ∃ u ∈ M with D.Adj u v and ¬ D.Adj u y₁!
    have hMc : Mᶜ = ((Finset.univ.erase v) \ M) ∪ {v} := compl_eq_erase_sdiff_union_singleton hvM
    have hM_le : M.card ≤ Fintype.card V - 2 := by
      have hsub : M ⊆ (Finset.univ.erase v).erase y₁ := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hy₁M (h ▸ hx),
          Finset.mem_erase.mpr ⟨fun h => hvM (h ▸ hx), Finset.mem_univ _⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy₁_nv, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at hc
      omega
    have h3M : 3 ≤ outCut D M := hno2 M hM2 hM_le
    have hsplitM : outCut D M = cutCard D M ((Finset.univ.erase v) \ M) + cutCard D M {v} := by
      unfold outCut
      rw [hMc, cutCard_union_right D (by rw [Finset.disjoint_singleton_right]; simp)]
    have hMv2 : 2 ≤ cutCard D M {v} := by omega
    have hex_u : ∃ u ∈ M, D.Adj u v ∧ ¬ D.Adj u y₁ := by
      let A := M.filter (fun u => D.Adj u v)
      have hA_card : A.card = cutCard D M {v} := by
        unfold cutCard cutArcs
        refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
        · intro u hu; simp only [A, Finset.mem_filter] at hu
          simp [hu.1, hu.2]
        · intro a _ b _ h; exact (Prod.mk.inj h).1
        · intro ⟨a, b⟩ hab
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hab
          exact ⟨a, Finset.mem_filter.mpr ⟨hab.1.1, hab.1.2 ▸ hab.2⟩, Prod.ext rfl hab.1.2.symm⟩
      rcases Finset.one_lt_card.mp (by omega : 1 < A.card) with ⟨u₁, hu₁, u₂, hu₂, hu12⟩
      simp only [A, Finset.mem_filter] at hu₁ hu₂
      by_cases h1 : D.Adj u₁ y₁
      · by_cases h2' : D.Adj u₂ y₁
        · exfalso
          have hy₁U : y₁ ∈ (Finset.univ.erase v) \ M :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy₁_nv, Finset.mem_univ _⟩, hy₁M⟩
          have hsub : ({(u₁, y₁), (u₂, y₁)} : Finset (V × V)) ⊆
              cutArcs D M ((Finset.univ.erase v) \ M) := by
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl
            · simp [cutArcs, hu₁.1, hy₁U, h1]
            · simp [cutArcs, hu₂.1, hy₁U, h2']
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair (by simp [hu12])] at hc
          unfold cutCard at hMcut
          omega
        · exact ⟨u₂, hu₂.1, hu₂.2, h2'⟩
      · exact ⟨u₁, hu₁.1, hu₁.2, h1⟩
    rcases hex_u with ⟨u, huM, huv, hnuy₁⟩
    have hu_nv : u ≠ v := fun h => hvM (h ▸ huM)
    have huy₁ : u ≠ y₁ := fun h => hy₁M (h ▸ huM)
    refine ⟨u, y₁, hu_nv, hy₁_nv, huy₁, huv, hvy₁, hnuy₁, ?_⟩
    apply isKArcStrong_addArc_delV_of_cuts D v u y₁ hu_nv hy₁_nv hnuy₁
    intro S hSne hvS hUne
    have hge1 := hstrong_delV S hSne hvS hUne
    by_cases hge2 : 2 ≤ cutCard D S ((Finset.univ.erase v) \ S)
    · omega
    · have h1 : cutCard D S ((Finset.univ.erase v) \ S) = 1 := by omega
      have hy₁S : y₁ ∉ S := (hone_hit S hSne hvS hUne h1).1
      have hSBad : S ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne, hvS, hy₁S, h1⟩
      have huS : u ∈ S := hM_sub_all S hSBad huM
      rw [if_pos ⟨huS, hy₁S⟩]; omega
  · -- |M| = 1, say M = {u}
    have hM1 : M.card = 1 := by have := Finset.card_pos.mpr hMne; omega
    rcases Finset.card_eq_one.mp hM1 with ⟨u, rfl⟩
    have hu_nv : u ≠ v := fun h => hvM (Finset.mem_singleton.mpr h.symm)
    have huy₁ : u ≠ y₁ := fun h => hy₁M (Finset.mem_singleton.mpr h.symm)
    -- Show D.Adj u v and outDeg D u = 2!
    have huc : ({u} : Finset V)ᶜ = ((Finset.univ.erase v) \ {u}) ∪ {v} :=
      compl_eq_erase_sdiff_union_singleton hvM
    have hu_deg : outDeg D u = cutCard D {u} ((Finset.univ.erase v) \ {u}) + cutCard D {u} {v} := by
      rw [← outCut_singleton D u (hS.1 u)]
      unfold outCut
      rw [huc, cutCard_union_right D (by rw [Finset.disjoint_singleton_right]; simp)]
    have huv_le : cutCard D {u} {v} ≤ 1 := by
      unfold cutCard cutArcs
      calc ((({u} : Finset V) ×ˢ ({v} : Finset V)).filter (fun e => D.Adj e.1 e.2)).card
          ≤ (({u} : Finset V) ×ˢ ({v} : Finset V)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    have hu2_ge : 2 ≤ outDeg D u := outDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) u
    have huv_pos : 0 < cutCard D {u} {v} := by omega
    rcases (cutCard_pos_iff D {u} {v}).mp huv_pos with ⟨a, ha, b, hb, hab⟩
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
    have hu_out2 : outDeg D u = 2 := by omega
    -- Option A is immediately impossible; extract Option B!
    rcases hopt with hoptA | ⟨c, hc_uniq, hc_choice⟩
    · exact absurd hab (hoptA u hu_out2)
    have huc_eq : u = c := hc_uniq u hu_out2 hab
    subst u
    -- Prove c ∈ S for EVERY S ∈ Bad!
    have hc_in_all : ∀ S ∈ Bad, c ∈ S := by
      intro S hSBad
      by_contra hcS
      have hdisj : Disjoint ({c} : Finset V) S := Finset.disjoint_singleton_left.mpr hcS
      rcases (Finset.mem_filter.mp hSBad).2 with ⟨hSne, hvS, hy₁S, hScut⟩
      have hprod := cutCard_semicomplete D hS hdisj
      rw [Finset.card_singleton, one_mul] at hprod
      have hcS_le : cutCard D {c} S ≤ 1 := by
        rw [← hMcut]
        exact cutCard_mono_right D (fun x hx => Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h => hvS (h ▸ hx), Finset.mem_univ _⟩,
           Finset.mem_singleton.not.mpr (fun h => hcS (h ▸ hx))⟩)
      have hSc_le : cutCard D S {c} ≤ 1 := by
        rw [← hScut]
        exact cutCard_mono_right D (fun x hx => by
          rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hu_nv, Finset.mem_univ _⟩, hcS⟩)
      have hS_le2 : S.card ≤ 2 := by omega
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr hSne
      by_cases hS1 : S.card = 1
      · rcases Finset.card_eq_one.mp hS1 with ⟨w, rfl⟩
        have hwc : w ≠ c := fun h => hcS (Finset.mem_singleton.mpr h.symm)
        have hwc_eq : ({w} : Finset V)ᶜ = ((Finset.univ.erase v) \ {w}) ∪ {v} :=
          compl_eq_erase_sdiff_union_singleton hvS
        have hw_deg : outDeg D w = cutCard D {w} ((Finset.univ.erase v) \ {w}) + cutCard D {w} {v} := by
          rw [← outCut_singleton D w (hS.1 w)]
          unfold outCut
          rw [hwc_eq, cutCard_union_right D (by rw [Finset.disjoint_singleton_right]; simp)]
        have hwv_le : cutCard D {w} {v} ≤ 1 := by
          unfold cutCard cutArcs
          calc ((({w} : Finset V) ×ˢ ({v} : Finset V)).filter (fun e => D.Adj e.1 e.2)).card
              ≤ (({w} : Finset V) ×ˢ ({v} : Finset V)).card := Finset.card_filter_le _ _
            _ = 1 := by simp
        have hw2_ge : 2 ≤ outDeg D w := outDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) w
        have hwv_pos : 0 < cutCard D {w} {v} := by omega
        rcases (cutCard_pos_iff D {w} {v}).mp hwv_pos with ⟨a, ha, b, hb, hwv⟩
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hwv
        exact hwc (hc_uniq w (by omega) hwv)
      · -- S.card = 2 -> cutCard D {c} S = 1 and cutCard D S {c} = 1, so cutCard D ({c} ∪ S) (erase v \ ({c} ∪ S)) = 0!
        have hS2 : S.card = 2 := by omega
        have hcS_eq : cutCard D {c} S = 1 := by omega
        have hSc_eq : cutCard D S {c} = 1 := by omega
        let W := {c} ∪ S
        let R := (Finset.univ.erase v) \ W
        have hR_c : (Finset.univ.erase v) \ {c} = S ∪ R := by
          ext x
          simp only [W, R, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨hxv, hxc⟩
            by_cases hxS : x ∈ S
            · exact Or.inl hxS
            · exact Or.inr ⟨hxv, by push Not; exact ⟨hxc, hxS⟩⟩
          · rintro (hxS | ⟨hxv, hnot⟩)
            · exact ⟨fun h => hvS (h ▸ hxS), fun h => hcS (h ▸ hxS)⟩
            · push Not at hnot; exact ⟨hxv, hnot.1⟩
        have hSR_disj : Disjoint S R := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_right _ hx1)
        have hcR_zero : cutCard D {c} R = 0 := by
          have hsp : cutCard D {c} ((Finset.univ.erase v) \ {c}) =
              cutCard D {c} S + cutCard D {c} R := by
            rw [hR_c, cutCard_union_right D hSR_disj]
          omega
        have hR_S : (Finset.univ.erase v) \ S = {c} ∪ R := by
          ext x
          simp only [W, R, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨hxv, hxS⟩
            by_cases hxc : x = c
            · exact Or.inl hxc
            · exact Or.inr ⟨hxv, by push Not; exact ⟨hxc, hxS⟩⟩
          · rintro (rfl | ⟨hxv, hnot⟩)
            · exact ⟨hu_nv, hcS⟩
            · push Not at hnot; exact ⟨hxv, hnot.2⟩
        have hcR_disj : Disjoint ({c} : Finset V) R := by
          rw [Finset.disjoint_singleton_left]; intro h
          exact (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_singleton_self c))
        have hSR_zero : cutCard D S R = 0 := by
          have hsp : cutCard D S ((Finset.univ.erase v) \ S) =
              cutCard D S {c} + cutCard D S R := by
            rw [hR_S, cutCard_union_right D hcR_disj]
          omega
        have hWR_zero : cutCard D W R = 0 := by
          dsimp only [W]; rw [cutCard_union_left D hdisj, hcR_zero, hSR_zero]
        have hRne : R.Nonempty := ⟨y₁, Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hy₁_nv, Finset.mem_univ _⟩,
           fun h => by rcases Finset.mem_union.mp h with h1 | h2
                       · exact huy₁ (Finset.mem_singleton.mp h1).symm
                       · exact hy₁S h2⟩⟩
        have hvW : v ∉ W := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hu_nv (Finset.mem_singleton.mp h1).symm
          · exact hvS h2
        have h1 := hstrong_delV W ⟨c, Finset.mem_union_left _ (Finset.mem_singleton_self c)⟩ hvW hRne
        change 1 ≤ cutCard D W R at h1
        omega
    -- Now use hc_choice!
    rcases hc_choice with hncy₁ | ⟨hy₁_hi, hncy₂⟩
    · refine ⟨c, y₁, hu_nv, hy₁_nv, huy₁, hab, hvy₁, hncy₁, ?_⟩
      apply isKArcStrong_addArc_delV_of_cuts D v c y₁ hu_nv hy₁_nv hncy₁
      intro S hSne hvS hUne
      have hge1 := hstrong_delV S hSne hvS hUne
      by_cases hge2 : 2 ≤ cutCard D S ((Finset.univ.erase v) \ S)
      · omega
      · have h1 : cutCard D S ((Finset.univ.erase v) \ S) = 1 := by omega
        have hy₁S : y₁ ∉ S := (hone_hit S hSne hvS hUne h1).1
        have hSBad : S ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne, hvS, hy₁S, h1⟩
        rw [if_pos ⟨hc_in_all S hSBad, hy₁S⟩]; omega
    · have hcy₂ : c ≠ y₂ := by
        intro h
        have hv2 : outDeg D v = 2 := by unfold outDeg; rw [houtv, Finset.card_pair hy12]
        have hpair := sum_outDeg_eq D {c, v}
        rw [Finset.sum_pair hu_nv, cutCard_pair_twoCycle D hS.1 hu_nv hab (h ▸ hvy₂),
          hu_out2, hv2] at hpair
        have h3 := hno2 {c, v} (by rw [Finset.card_pair hu_nv])
          (by rw [Finset.card_pair hu_nv]; omega)
        omega
      refine ⟨c, y₂, hu_nv, hy₂_nv, hcy₂, hab, hvy₂, hncy₂, ?_⟩
      apply isKArcStrong_addArc_delV_of_cuts D v c y₂ hu_nv hy₂_nv hncy₂
      intro S hSne hvS hUne
      have hge1 := hstrong_delV S hSne hvS hUne
      by_cases hge2 : 2 ≤ cutCard D S ((Finset.univ.erase v) \ S)
      · omega
      · have h1 : cutCard D S ((Finset.univ.erase v) \ S) = 1 := by omega
        have hhit := hone_hit S hSne hvS hUne h1
        have hSBad : S ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne, hvS, hhit.1, h1⟩
        rw [if_pos ⟨hc_in_all S hSBad, hhit.2 hy₁_hi⟩]; omega

private lemma exists_del_or_split_of_O2 {V : Type} [Fintype V] (D : Digraph V)
    (hS : IsSemicomplete D) (h2 : IsKArcStrong D 2) (h6 : 6 ≤ Fintype.card V)
    (hno2 : ∀ X : Finset V, 2 ≤ X.card → X.card ≤ Fintype.card V - 2 → 3 ≤ outCut D X)
    (hO2_good : let O₂ := Finset.univ.filter (fun v => outDeg D v = 2)
      2 ≤ O₂.card ∨ ∃ v ∈ O₂, ∃ y ∈ outNbrs D v, 3 ≤ inDeg D y) :
    ∃ v : V, IsKArcStrong (delV D v) 2 ∨
      ∃ u y : V, ∃ (hu : u ≠ v) (hy : y ≠ v), u ≠ y ∧ D.Adj u v ∧ D.Adj v y ∧ ¬ D.Adj u y ∧
        IsKArcStrong (addArc (delV D v) ⟨u, hu⟩ ⟨y, hy⟩) 2 := by
  let O₂ : Finset V := Finset.univ.filter (fun v => outDeg D v = 2)
  have hO2_in3 : ∀ v ∈ O₂, 3 ≤ inDeg D v := by
    intro v hv
    have ho : outDeg D v = 2 := (Finset.mem_filter.mp hv).2
    have hsum := outDeg_add_inDeg_ge D hS v
    omega
  -- D[O₂] has no 2-cycles (hence is a tournament)
  have hO2_tourn : ∀ a ∈ O₂, ∀ b ∈ O₂, a ≠ b → (D.Adj a b ↔ ¬ D.Adj b a) := by
    intro a ha b hb hab
    constructor
    · intro h1 h2'
      have hpair := sum_outDeg_eq D {a, b}
      rw [Finset.sum_pair hab, cutCard_pair_twoCycle D hS.1 hab h1 h2',
        (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2] at hpair
      have h3 := hno2 {a, b} (by rw [Finset.card_pair hab]) (by rw [Finset.card_pair hab]; omega)
      omega
    · intro hno
      rcases hS.2 a b hab with h1 | h2'
      · exact h1
      · exact absurd h2' hno
  -- Show O₂.card ≤ 3
  have hO2_le3 : O₂.card ≤ 3 := by
    have hsum := sum_outDeg_eq D O₂
    have h2m : ∑ v ∈ O₂, outDeg D v = 2 * O₂.card := by
      calc ∑ v ∈ O₂, outDeg D v = ∑ _v ∈ O₂, 2 :=
            Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2)
        _ = 2 * O₂.card := by simp [Nat.mul_comm]
    have hself := cutCard_self_tournament D O₂ (fun v _ => hS.1 v) hO2_tourn
    by_contra hgt; push Not at hgt
    by_cases h4 : O₂.card = 4
    · have h3 := hno2 O₂ (by omega) (by omega)
      rw [h4] at h2m hself
      omega
    · have h5 : 5 ≤ O₂.card := by omega
      by_cases hall : O₂ = Finset.univ
      · have h6' : 6 ≤ O₂.card := by rw [hall, Finset.card_univ]; exact h6
        have : 6 * 5 ≤ O₂.card * (O₂.card - 1) := Nat.mul_le_mul h6' (by omega)
        have : 5 * O₂.card ≤ O₂.card * (O₂.card - 1) := by
          rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left O₂.card (by omega)
        omega
      · have hpos : 2 ≤ outCut D O₂ :=
          (isKArcStrong_iff_outCut D 2).mp h2 O₂ (Finset.card_pos.mp (by omega)) hall
        have : 4 * O₂.card ≤ O₂.card * (O₂.card - 1) := by
          rw [Nat.mul_comm 4]; exact Nat.mul_le_mul_left O₂.card (by omega)
        omega
  -- Case split on O₂.card ∈ {1, 2, 3}
  have hO2_good' : 2 ≤ O₂.card ∨ ∃ v ∈ O₂, ∃ y ∈ outNbrs D v, 3 ≤ inDeg D y := hO2_good
  by_cases h1 : O₂.card = 1
  · rcases hO2_good' with hge2 | ⟨v, hv, y₂, hy₂_mem, hy₂_hi⟩
    · omega
    have hv2 : outDeg D v = 2 := (Finset.mem_filter.mp hv).2
    rcases Finset.card_eq_two.mp hv2 with ⟨a, b, hab, hout⟩
    have hy₂_ab : y₂ = a ∨ y₂ = b := by
      have hm : y₂ ∈ ({a, b} : Finset V) := hout ▸ hy₂_mem
      simpa using hm
    have hno_in : ∀ w : V, outDeg D w = 2 → ¬ D.Adj w v := by
      intro w hw hadj
      have hwO : w ∈ O₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
      rcases Finset.card_eq_one.mp h1 with ⟨z, hz⟩
      have h1' : w = z := Finset.mem_singleton.mp (hz ▸ hwO)
      have h2' : v = z := Finset.mem_singleton.mp (hz ▸ hv)
      exact hS.1 v ((h1'.trans h2'.symm) ▸ hadj)
    rcases hy₂_ab with rfl | rfl
    · exact ⟨v, del_or_split_at_O2_vertex D hS h2 h6 hno2 v b y₂ hab.symm
        (by rw [hout, Finset.pair_comm]) hy₂_hi (Or.inl hno_in)⟩
    · exact ⟨v, del_or_split_at_O2_vertex D hS h2 h6 hno2 v a y₂ hab hout hy₂_hi (Or.inl hno_in)⟩
  · by_cases h2c : O₂.card = 2
    · rcases Finset.card_eq_two.mp h2c with ⟨a₀, b₀, hab₀, hO2_eq⟩
      have ha₀ : a₀ ∈ O₂ := hO2_eq ▸ Finset.mem_insert_self a₀ {b₀}
      have hb₀ : b₀ ∈ O₂ := hO2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀)
      have ⟨a, b, hab_ne, haO, hbO, hab, hO2_ab⟩ :
          ∃ a b : V, a ≠ b ∧ a ∈ O₂ ∧ b ∈ O₂ ∧ D.Adj a b ∧ O₂ = {a, b} := by
        rcases hS.2 a₀ b₀ hab₀ with h | h
        · exact ⟨a₀, b₀, hab₀, ha₀, hb₀, h, hO2_eq⟩
        · exact ⟨b₀, a₀, hab₀.symm, hb₀, ha₀, h, by rw [hO2_eq, Finset.pair_comm]⟩
      have hba_not : ¬ D.Adj b a := (hO2_tourn a haO b hbO hab_ne).mp hab
      have hno_in : ∀ w : V, outDeg D w = 2 → ¬ D.Adj w a := by
        intro w hw hadj
        have hwO : w ∈ ({a, b} : Finset V) := hO2_ab ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwO
        rcases hwO with rfl | rfl
        · exact hS.1 w hadj
        · exact hba_not hadj
      have ha2 : outDeg D a = 2 := (Finset.mem_filter.mp haO).2
      have hb_out : b ∈ outNbrs D a := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩
      have hrem : ((outNbrs D a).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hb_out]; exact by change outDeg D a - 1 = 1; omega
      rcases Finset.card_eq_one.mp hrem with ⟨y₁, hy₁_eq⟩
      have hy₁_mem : y₁ ∈ (outNbrs D a).erase b := hy₁_eq ▸ Finset.mem_singleton_self y₁
      have hy₁b : y₁ ≠ b := (Finset.mem_erase.mp hy₁_mem).1
      have houta : outNbrs D a = {y₁, b} := by
        ext x
        by_cases hxb : x = b
        · subst hxb; simp [hb_out]
        · have hx1 : x ∈ (outNbrs D a).erase b ↔ x = y₁ := by rw [hy₁_eq, Finset.mem_singleton]
          rw [Finset.mem_erase] at hx1
          simp only [Finset.mem_insert, Finset.mem_singleton, hxb, or_false]
          exact ⟨fun hx => hx1.mp ⟨hxb, hx⟩, fun hx => (hx1.mpr hx).2⟩
      exact ⟨a, del_or_split_at_O2_vertex D hS h2 h6 hno2 a y₁ b hy₁b houta (hO2_in3 b hbO)
        (Or.inl hno_in)⟩
    · -- O₂.card = 3 (since O₂.card ≥ 2 or ∃ v ∈ O₂, so O₂.card ≠ 0)
      have h3c : O₂.card = 3 := by
        rcases hO2_good' with hge2 | ⟨v, hv, _⟩
        · omega
        · have : 1 ≤ O₂.card := Finset.card_pos.mpr ⟨v, hv⟩; omega
      -- Extract the 3 distinct elements a, b, c of O₂
      have hO2_ne : O₂.Nonempty := Finset.card_pos.mp (by omega)
      rcases hO2_ne with ⟨a, haO⟩
      have hrem2 : (O₂.erase a).card = 2 := by rw [Finset.card_erase_of_mem haO, h3c]
      rcases Finset.card_eq_two.mp hrem2 with ⟨b, c, hbc_ne, hrem_eq⟩
      have hb_er : b ∈ O₂.erase a := hrem_eq ▸ Finset.mem_insert_self b {c}
      have hc_er : c ∈ O₂.erase a := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
      have hba_ne : b ≠ a := (Finset.mem_erase.mp hb_er).1
      have hca_ne : c ≠ a := (Finset.mem_erase.mp hc_er).1
      have hbO : b ∈ O₂ := (Finset.mem_erase.mp hb_er).2
      have hcO : c ∈ O₂ := (Finset.mem_erase.mp hc_er).2
      have hO2_abc : O₂ = {a, b, c} := by
        ext x
        by_cases hxa : x = a
        · subst hxa; simp [haO]
        · have hx : x ∈ O₂.erase a ↔ x ∈ ({b, c} : Finset V) := by rw [hrem_eq]
          rw [Finset.mem_erase] at hx
          simp only [Finset.mem_insert, Finset.mem_singleton, hxa, false_or] at hx ⊢
          exact ⟨fun h => hx.mp ⟨hxa, h⟩, fun h => (hx.mpr h).2⟩
      -- Helper if some x ∈ O₂ has NO in-neighbor in O₂ (transitive 3-tournament):
      have handle_source : ∀ x y z : V, x ∈ O₂ → y ∈ O₂ → z ∈ O₂ →
          x ≠ y → x ≠ z → y ≠ z → D.Adj x y → D.Adj x z → O₂ = {x, y, z} →
          ∃ v : V, IsKArcStrong (delV D v) 2 ∨
            ∃ u w : V, ∃ (hu : u ≠ v) (hw : w ≠ v), u ≠ w ∧ D.Adj u v ∧ D.Adj v w ∧ ¬ D.Adj u w ∧
              IsKArcStrong (addArc (delV D v) ⟨u, hu⟩ ⟨w, hw⟩) 2 := by
        intro x y z hxO hyO hzO hxy hxz hyz h1' h2' hOeq
        have hx2 : outDeg D x = 2 := (Finset.mem_filter.mp hxO).2
        have hsub : ({y, z} : Finset V) ⊆ outNbrs D x := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩
        have houtx : outNbrs D x = {y, z} :=
          (Finset.eq_of_subset_of_card_le hsub
            (by change outDeg D x ≤ ({y, z} : Finset V).card; rw [hx2, Finset.card_pair hyz])).symm
        have hno_in : ∀ w : V, outDeg D w = 2 → ¬ D.Adj w x := by
          intro w hw hadj
          have hwO : w ∈ ({x, y, z} : Finset V) := hOeq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwO
          rcases hwO with hw' | hw' | hw'
          · exact hS.1 x (hw' ▸ hadj)
          · exact (hO2_tourn x hxO y hyO hxy).mp h1' (hw' ▸ hadj)
          · exact (hO2_tourn x hxO z hzO hxz).mp h2' (hw' ▸ hadj)
        exact ⟨x, del_or_split_at_O2_vertex D hS h2 h6 hno2 x y z hyz houtx (hO2_in3 z hzO)
          (Or.inl hno_in)⟩
      -- Helper for a 3-cycle x → y → z → x in O₂:
      have handle_cycle : ∀ x y z : V, x ∈ O₂ → y ∈ O₂ → z ∈ O₂ →
          x ≠ y → x ≠ z → y ≠ z → D.Adj x y → D.Adj y z → D.Adj z x → O₂ = {x, y, z} →
          ∃ v : V, IsKArcStrong (delV D v) 2 ∨
            ∃ u w : V, ∃ (hu : u ≠ v) (hw : w ≠ v), u ≠ w ∧ D.Adj u v ∧ D.Adj v w ∧ ¬ D.Adj u w ∧
              IsKArcStrong (addArc (delV D v) ⟨u, hu⟩ ⟨w, hw⟩) 2 := by
        intro x y z hxO hyO hzO hxy hxz hyz hxy_a hyz_a hzx_a hOeq
        -- Extract the unique outside out-neighbor yx, yy, yz of x, y, z
        have get_out : ∀ p q : V, p ∈ O₂ → D.Adj p q →
            ∃ w : V, w ≠ q ∧ outNbrs D p = {w, q} ∧ D.Adj p w := by
          intro p q hpO hpq
          have hp2 : outDeg D p = 2 := (Finset.mem_filter.mp hpO).2
          have hq_mem : q ∈ outNbrs D p := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq⟩
          have hrem : ((outNbrs D p).erase q).card = 1 := by
            rw [Finset.card_erase_of_mem hq_mem]; change outDeg D p - 1 = 1; omega
          rcases Finset.card_eq_one.mp hrem with ⟨w, hw_eq⟩
          have hw_mem : w ∈ (outNbrs D p).erase q := hw_eq ▸ Finset.mem_singleton_self w
          have hwq : w ≠ q := (Finset.mem_erase.mp hw_mem).1
          have hpw : D.Adj p w := (Finset.mem_filter.mp (Finset.mem_erase.mp hw_mem).2).2
          refine ⟨w, hwq, ?_, hpw⟩
          ext t
          by_cases htq : t = q
          · subst htq; simp [hq_mem]
          · have ht1 : t ∈ (outNbrs D p).erase q ↔ t = w := by rw [hw_eq, Finset.mem_singleton]
            rw [Finset.mem_erase] at ht1
            simp only [Finset.mem_insert, Finset.mem_singleton, htq, or_false]
            exact ⟨fun h => ht1.mp ⟨htq, h⟩, fun h => (ht1.mpr h).2⟩
        rcases get_out x y hxO hxy_a with ⟨wx, hwx_y, houtx, hxwx⟩
        rcases get_out y z hyO hyz_a with ⟨wy, hwy_z, houty, hywy⟩
        rcases get_out z x hzO hzx_a with ⟨wz, hwz_x, houtz, hzwz⟩
        -- Note: wx ≠ z (since z → x so ¬ x → z), wy ≠ x, wz ≠ y!
        have hwx_z : wx ≠ z := fun h => (hO2_tourn z hzO x hxO hxz.symm).mp hzx_a (h ▸ hxwx)
        have hwy_x : wy ≠ x := fun h => (hO2_tourn x hxO y hyO hxy).mp hxy_a (h ▸ hywy)
        have hwz_y : wz ≠ y := fun h => (hO2_tourn y hyO z hzO hyz).mp hyz_a (h ▸ hzwz)
        have hwx_x : wx ≠ x := fun h => hS.1 x (h ▸ hxwx)
        have hwy_y : wy ≠ y := fun h => hS.1 y (h ▸ hywy)
        have hwz_z : wz ≠ z := fun h => hS.1 z (h ▸ hzwz)
        -- Helper to apply Option B at any vertex of the 3-cycle!
        have try_node : ∀ p q r wp wr : V, p ∈ O₂ → q ∈ O₂ → r ∈ O₂ →
            p ≠ q → p ≠ r → q ≠ r → D.Adj p q → D.Adj r p → O₂ = {p, q, r} →
            wp ≠ q → outNbrs D p = {wp, q} → outNbrs D r = {wr, p} →
            wr ≠ q → wp ≠ p →
            (wr ≠ wp ∨ 3 ≤ inDeg D wp) →
            ∃ v : V, IsKArcStrong (delV D v) 2 ∨
              ∃ u w : V, ∃ (hu : u ≠ v) (hw : w ≠ v), u ≠ w ∧ D.Adj u v ∧ D.Adj v w ∧ ¬ D.Adj u w ∧
                IsKArcStrong (addArc (delV D v) ⟨u, hu⟩ ⟨w, hw⟩) 2 := by
          intro p q r wp wr hpO hqO hrO hpq hpr hqr hpq_a hrp_a hO' hwpq houtp houtr hwrq hwpp hcond
          have huniq : ∀ w : V, outDeg D w = 2 → D.Adj w p → w = r := by
            intro w hw hadj
            have hwO : w ∈ ({p, q, r} : Finset V) := hO' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwO
            rcases hwO with hw' | hw' | hw'
            · exact absurd (hw' ▸ hadj) (hS.1 p)
            · exact absurd (hw' ▸ hadj) ((hO2_tourn p hpO q hqO hpq).mp hpq_a)
            · exact hw'
          have hnrq : ¬ D.Adj r q := by
            intro h
            have hm : q ∈ ({wr, p} : Finset V) := houtr ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1' | h2'
            · exact hwrq h1'.symm
            · exact hpq h2'.symm
          have hoptB : ¬ D.Adj r wp ∨ (3 ≤ inDeg D wp ∧ ¬ D.Adj r q) := by
            rcases hcond with hne | hhi
            · left; intro h
              have hm : wp ∈ ({wr, p} : Finset V) := houtr ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ wp, h⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1' | h2'
              · exact hne h1'.symm
              · exact hwpp h2'
            · exact Or.inr ⟨hhi, hnrq⟩
          exact ⟨p, del_or_split_at_O2_vertex D hS h2 h6 hno2 p wp q hwpq houtp (hO2_in3 q hqO)
            (Or.inr ⟨r, huniq, hoptB⟩)⟩
        by_cases h1' : wz ≠ wx ∨ 3 ≤ inDeg D wx
        · exact try_node x y z wx wz hxO hyO hzO hxy hxz hyz hxy_a hzx_a hOeq
            hwx_y houtx houtz hwz_y hwx_x h1'
        · push Not at h1'
          rcases h1' with ⟨hwzx, hwx_lt⟩
          by_cases h2' : wx ≠ wy ∨ 3 ≤ inDeg D wy
          · have hOeq' : O₂ = {y, z, x} := by
              rw [hOeq]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                     fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
            exact try_node y z x wy wx hyO hzO hxO hyz hxy.symm hxz.symm hyz_a hxy_a
              hOeq' hwy_z houty houtx hwx_z hwy_y h2'
          · push Not at h2'
            rcases h2' with ⟨hwxy, _⟩
            -- Now wx = wy = wz and inDeg D wx ≤ 2, contradicting {x, y, z} ⊆ inNbrs D wx!
            exfalso
            have hsub : ({x, y, z} : Finset V) ⊆ inNbrs D wx := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxwx⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwxy ▸ hywy⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwzx ▸ hzwz⟩
            have hc := Finset.card_le_card hsub
            have h3t : ({x, y, z} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
            change ({x, y, z} : Finset V).card ≤ inDeg D wx at hc
            omega
      -- Orient the 3 edges of {a, b, c}: either a source or a 3-cycle!
      have hO2_cab : O₂ = {c, a, b} := by
        rw [hO2_abc]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
               fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
      have hO2_bac : O₂ = {b, a, c} := by
        rw [hO2_abc]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
               fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
      have hO2_acb : O₂ = {a, c, b} := by
        rw [hO2_abc]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
               fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
      rcases hS.2 a b hba_ne.symm with hab | hba
      · rcases hS.2 a c hca_ne.symm with hac | hca
        · exact handle_source a b c haO hbO hcO hba_ne.symm hca_ne.symm hbc_ne hab hac hO2_abc
        · rcases hS.2 b c hbc_ne with hbc | hcb
          · exact handle_cycle a b c haO hbO hcO hba_ne.symm hca_ne.symm hbc_ne hab hbc hca hO2_abc
          · exact handle_source c a b hcO haO hbO hca_ne hbc_ne.symm hba_ne.symm hca hcb hO2_cab
      · rcases hS.2 b c hbc_ne with hbc | hcb
        · exact handle_source b a c hbO haO hcO hba_ne hbc_ne hca_ne.symm hba hbc hO2_bac
        · rcases hS.2 a c hca_ne.symm with hac | hca
          · exact handle_cycle a c b haO hcO hbO hca_ne.symm hba_ne.symm hbc_ne.symm hac hcb hba hO2_acb
          · exact handle_source c a b hcO haO hbO hca_ne hbc_ne.symm hba_ne.symm hca hcb hO2_cab

-- Main Semicomplete Theorem by nested strong induction on (|V|, |A(D)|)

private lemma decomp_semicomplete :
    ∀ n : ℕ, 5 ≤ n → ∀ m : ℕ, ∀ (V : Type) [Fintype V] (D : Digraph V),
      Fintype.card V = n → (arcSet D).card = m →
      IsSemicomplete D → IsKArcStrong D 2 → HasDecomp D := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn5 m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro V _ D hcardV hcardA hS h2
      -- Step 1: Check if some 2-cycle arc can be deleted while keeping 2-arc-strongness
      by_cases hred : ∃ u w : V, D.Adj u w ∧ D.Adj w u ∧ IsKArcStrong (delArc D u w) 2
      · rcases hred with ⟨u, w, huv, hvu, h2'⟩
        have hS' : IsSemicomplete (delArc D u w) := by
          refine ⟨fun x h => hS.1 x h.1, fun a b hab => ?_⟩
          rcases hS.2 a b hab with h1 | h2''
          · by_cases heq : a = u ∧ b = w
            · exact Or.inr ⟨heq.1 ▸ heq.2 ▸ hvu, fun ⟨h1', h2'⟩ =>
                hS.1 u ((h1'.symm.trans heq.2) ▸ huv)⟩
            · exact Or.inl ⟨h1, heq⟩
          · by_cases heq : b = u ∧ a = w
            · exact Or.inl ⟨heq.1 ▸ heq.2 ▸ hvu, fun ⟨h1', h2'⟩ =>
                hS.1 u ((h1'.symm.trans heq.2) ▸ huv)⟩
            · exact Or.inr ⟨h2'', heq⟩
        have hlt : (arcSet (delArc D u w)).card < m := hcardA ▸ card_arcSet_delArc D huv
        rcases ih_m _ hlt V (delArc D u w) hcardV rfl hS' h2' with ⟨col, hcol⟩
        refine ⟨col, fun i => ?_⟩
        have hi := hcol i
        exact isStrong_mono (fun a b (h : (delArc D u w).Adj a b ∧ col a b = i) => ⟨h.1.1, h.2⟩) hi
      push Not at hred
      -- Step 2: Check for a non-trivial 2-arc-cut
      by_cases hcut2 : ∃ X : Finset V, 2 ≤ X.card ∧ X.card ≤ Fintype.card V - 2 ∧ outCut D X = 2
      · rcases hcut2 with ⟨X, hX2, hXn, hcut⟩
        exact decomp_of_nontriv_twoCut D hS h2 (by omega) X hX2 hXn hcut
      have hno2 : ∀ X : Finset V, 2 ≤ X.card → X.card ≤ Fintype.card V - 2 → 3 ≤ outCut D X := by
        intro X hX2 hXn
        have hge2 : 2 ≤ outCut D X := (isKArcStrong_iff_outCut D 2).mp h2 X
          (Finset.card_pos.mp (by omega))
          (fun hu => by rw [hu, Finset.card_univ] at hXn; omega)
        have hne2 : outCut D X ≠ 2 := fun h => hcut2 ⟨X, hX2, hXn, h⟩
        omega
      -- Step 3: Base case |V| = 5
      by_cases hn5_eq : n = 5
      · exact decomp_of_card_five D hS h2 (hcardV.trans hn5_eq) hred hno2
      have h6 : 6 ≤ Fintype.card V := by omega
      -- Step 4 & 5: Check whether O₂ ∪ I₂ is empty (3-arc-strong) or nonempty!
      let O₂ : Finset V := Finset.univ.filter (fun v => outDeg D v = 2)
      let I₂ : Finset V := Finset.univ.filter (fun v => inDeg D v = 2)
      by_cases hboth_empty : O₂ = ∅ ∧ I₂ = ∅
      · -- Step 4: D is 3-arc-strong, hence a 3-arc-strong tournament!
        have h3 : IsKArcStrong D 3 := by
          rw [isKArcStrong_iff_outCut]
          intro S hSne hSnu
          have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hSne
          have hScpos : 1 ≤ Sᶜ.card := by
            apply Nat.succ_le_of_lt
            rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
            intro hc; exact hSnu (by simpa using congrArg compl hc)
          have hSc_eq : Sᶜ.card = Fintype.card V - S.card := Finset.card_compl S
          by_cases hS1 : S.card = 1
          · rcases Finset.card_eq_one.mp hS1 with ⟨v, rfl⟩
            rw [outCut_singleton D v (hS.1 v)]
            have hv2 : 2 ≤ outDeg D v := outDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) v
            have hvne : outDeg D v ≠ 2 := fun h => by
              have : v ∈ O₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
              rw [hboth_empty.1] at this; exact Finset.notMem_empty v this
            omega
          · by_cases hSc1 : Sᶜ.card = 1
            · rcases Finset.card_eq_one.mp hSc1 with ⟨v, hv⟩
              have heq : outCut D S = inDeg D v := by
                rw [← inCut_singleton D v (hS.1 v)]
                unfold outCut inCut; rw [← hv, compl_compl]
              rw [heq]
              have hv2 : 2 ≤ inDeg D v := inDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) v
              have hvne : inDeg D v ≠ 2 := fun h => by
                have : v ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
                rw [hboth_empty.2] at this; exact Finset.notMem_empty v this
              omega
            · exact hno2 S (by omega) (by omega)
        have hT : IsTournament D := by
          refine ⟨hS.1, fun u w huw => ⟨fun h1 h2' => ?_, fun hno => ?_⟩⟩
          · -- Deleting (u, w) from a 3-arc-strong digraph stays 2-arc-strong, contradicting hred!
            apply hred u w h1 h2'
            rw [isKArcStrong_iff_outCut]
            intro S hSne hSnu
            have h3S := (isKArcStrong_iff_outCut D 3).mp h3 S hSne hSnu
            have hdel := cutCard_delArc D u w S Sᶜ h1
            change outCut (delArc D u w) S + (if u ∈ S ∧ w ∈ Sᶜ then 1 else 0) = outCut D S at hdel
            split_ifs at hdel <;> omega
          · rcases hS.2 u w huw with h1 | h2'
            · exact h1
            · exact absurd h2' hno
        rcases exists_delV_twoArcStrong_of_threeArcStrong D hT h3 (by omega) with ⟨v, hv2⟩
        have hdec' : HasDecomp (delV D v) :=
          ih_n (n - 1) (by omega) (by omega) _ {x : V // x ≠ v} (delV D v)
            (by rw [card_delV, hcardV]) rfl (isSemicomplete_delV hS v) hv2
        exact hasDecomp_of_delV D v (hS.1 v)
          (outDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) v)
          (inDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) v) hdec'
      · -- Step 5: O₂ ∪ I₂ is nonempty!
        have lift_from_O2 : ∀ (D' : Digraph V), IsSemicomplete D' → IsKArcStrong D' 2 →
            (∀ X : Finset V, 2 ≤ X.card → X.card ≤ Fintype.card V - 2 → 3 ≤ outCut D' X) →
            (let O₂' := Finset.univ.filter (fun v => outDeg D' v = 2)
             2 ≤ O₂'.card ∨ ∃ v ∈ O₂', ∃ y ∈ outNbrs D' v, 3 ≤ inDeg D' y) →
            HasDecomp D' := by
          intro D' hS' h2' hno2' hgood'
          rcases exists_del_or_split_of_O2 D' hS' h2' h6 hno2' hgood' with ⟨v, hdel | hspl⟩
          · have hdec' : HasDecomp (delV D' v) :=
              ih_n (n - 1) (by omega) (by omega) _ {x : V // x ≠ v} (delV D' v)
                (by rw [card_delV, hcardV]) rfl (isSemicomplete_delV hS' v) hdel
            exact hasDecomp_of_delV D' v (hS'.1 v)
              (outDeg_ge_of_isKArcStrong D' 2 hS'.1 h2' (by omega) v)
              (inDeg_ge_of_isKArcStrong D' 2 hS'.1 h2' (by omega) v) hdec'
          · rcases hspl with ⟨u, y, hu, hy, huy, huv, hvy, _, h2spl⟩
            have hdec' : HasDecomp (addArc (delV D' v) ⟨u, hu⟩ ⟨y, hy⟩) :=
              ih_n (n - 1) (by omega) (by omega) _ {x : V // x ≠ v}
                (addArc (delV D' v) ⟨u, hu⟩ ⟨y, hy⟩) (by rw [card_delV, hcardV]) rfl
                (isSemicomplete_addArc (isSemicomplete_delV hS' v)
                  (fun h => huy (congrArg (Subtype.val : {x : V // x ≠ v} → V) h)))
                h2spl
            exact hasDecomp_of_splitOut D' v u y (hS'.1 v)
              (outDeg_ge_of_isKArcStrong D' 2 hS'.1 h2' (by omega) v)
              (inDeg_ge_of_isKArcStrong D' 2 hS'.1 h2' (by omega) v) hu hy huv hvy hdec'
        by_cases hgood : 2 ≤ O₂.card ∨ ∃ v ∈ O₂, ∃ y ∈ outNbrs D v, 3 ≤ inDeg D y
        · exact lift_from_O2 D hS h2 hno2 hgood
        · -- Reverse D: O₂(revD D) = I₂(D) is guaranteed to satisfy hgood'!
          apply hasDecomp_of_revD
          have hno2_rev : ∀ X : Finset V, 2 ≤ X.card → X.card ≤ Fintype.card V - 2 →
              3 ≤ outCut (revD D) X := by
            intro X hX2 hXn
            rw [outCut_revD]
            exact hno2 Xᶜ (by rw [Finset.card_compl]; omega) (by rw [Finset.card_compl]; omega)
          refine lift_from_O2 (revD D) (isSemicomplete_revD hS)
            ((isKArcStrong_revD D 2).mpr h2) hno2_rev ?_
          push Not at hgood
          rcases hgood with ⟨hO2_lt2, hO2_all_I2⟩
          by_cases hO2_emp : O₂ = ∅
          · have hI2_ne : I₂.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hI2_emp; exact hboth_empty ⟨hO2_emp, hI2_emp⟩
            rcases hI2_ne with ⟨v, hvI⟩
            right
            refine ⟨v, hvI, ?_⟩
            have hv_out : 1 ≤ (outNbrs (revD D) v).card := by
              have h2v : 2 ≤ inDeg D v := inDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) v
              change 1 ≤ inDeg D v; omega
            rcases Finset.card_pos.mp hv_out with ⟨y, hy⟩
            refine ⟨y, hy, ?_⟩
            have hy2 : 2 ≤ outDeg D y := outDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) y
            have hyne : outDeg D y ≠ 2 := fun h => by
              have : y ∈ O₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩
              rw [hO2_emp] at this; exact Finset.notMem_empty y this
            change 3 ≤ outDeg D y; omega
          · -- O₂.card = 1, say O₂ = {v}, and every y ∈ outNbrs D v has inDeg D y ≤ 2, so outNbrs D v ⊆ I₂ -> 2 ≤ I₂.card!
            left
            rcases Finset.nonempty_iff_ne_empty.mpr hO2_emp with ⟨v, hvO⟩
            have hsub : outNbrs D v ⊆ I₂ := by
              intro y hy
              have hlt3 := hO2_all_I2 v hvO y hy
              have hge2 := inDeg_ge_of_isKArcStrong D 2 hS.1 h2 (by omega) y
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩
            have hc := Finset.card_le_card hsub
            have hv2 : (outNbrs D v).card = 2 := (Finset.mem_filter.mp hvO).2
            change 2 ≤ I₂.card; omega

end BangJensenYeoTwo

theorem OMA.solution : OMA.R_opg_decomposing_k_arc_strong_tournament_into_k_spanning_strong_digraphs_R1.H1 := by
  classical
  intro V _ G hT h2
  by_cases hcard : Fintype.card V ≤ 1
  · refine ⟨fun _ _ => 0, fun i u v => ?_⟩
    have huv : u = v := Fintype.card_le_one_iff.mp hcard u v
    exact huv ▸ Relation.ReflTransGen.refl
  · push Not at hcard
    have hS : IsSemicomplete G :=
      ⟨hT.1, fun u v huv => by
        by_cases h : G.Adj u v
        · exact Or.inl h
        · exact Or.inr ((hT.2 v u huv.symm).mpr h)⟩
    have h5 : 5 ≤ Fintype.card V := by
      have ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have ho : 2 ≤ outDeg G v := outDeg_ge_of_isKArcStrong G 2 hT.1 h2 hcard v
      have hi : 2 ≤ inDeg G v := inDeg_ge_of_isKArcStrong G 2 hT.1 h2 hcard v
      have hdisj : Disjoint (outNbrs G v) (inNbrs G v) := by
        rw [Finset.disjoint_left]; intro w h1 h2'
        have h1' : G.Adj v w := (Finset.mem_filter.mp h1).2
        have h2'' : G.Adj w v := (Finset.mem_filter.mp h2').2
        have hne : v ≠ w := fun h => hT.1 v (h ▸ h1')
        exact (hT.2 v w hne).mp h1' h2''
      have hsub : outNbrs G v ∪ inNbrs G v ⊆ Finset.univ.erase v := by
        intro w hw
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
        intro rfl
        rcases Finset.mem_union.mp hw with h1 | h2'
        · exact hT.1 w (Finset.mem_filter.mp h1).2
        · exact hT.1 w (Finset.mem_filter.mp h2').2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ] at hc
      unfold outDeg at ho
      unfold inDeg at hi
      omega
    exact decomp_semicomplete (Fintype.card V) h5 (arcSet G).card V G rfl rfl hS h2
