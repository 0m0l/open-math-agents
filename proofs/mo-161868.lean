import OMAStatements.S_mo_161868

open OMA.S_mo_161868

namespace OMA.P_mo_161868

/-! ### Section 1: Basic order helpers on `CardinalOrder` -/

private lemma lt_asymm (K : CardinalOrder) {a b : K.Idx} (h1 : K.lt a b) (h2 : K.lt b a) : False :=
  K.lt_irrefl a (K.lt_trans h1 h2)

private lemma lt_ne (K : CardinalOrder) {a b : K.Idx} (h : K.lt a b) : a ≠ b :=
  fun heq => K.lt_irrefl a (heq ▸ h)

private lemma exists_min (K : CardinalOrder) {P : K.Idx → Prop} (hne : ∃ a, P a) :
    ∃ m, P m ∧ ∀ x, P x → x = m ∨ K.lt m x := by
  rcases hne with ⟨a, ha⟩
  induction a using K.wf.induction with
  | h a ih =>
    by_cases hlt : ∃ b, K.lt b a ∧ P b
    · rcases hlt with ⟨b, hba, hb⟩
      exact ih b hba hb
    · refine ⟨a, ha, fun x hx => ?_⟩
      rcases K.lt_trichotomy x a with hxa | rfl | hax
      · exact False.elim (hlt ⟨x, hxa, hx⟩)
      · exact Or.inl rfl
      · exact Or.inr hax

private lemma lt_max (K : CardinalOrder) (a b : K.Idx) :
    ∃ c, (a = c ∨ K.lt a c) ∧ (b = c ∨ K.lt b c) := by
  rcases K.lt_trichotomy a b with hab | rfl | hba
  · exact ⟨b, Or.inr hab, Or.inl rfl⟩
  · exact ⟨a, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨a, Or.inl rfl, Or.inr hba⟩

private lemma pred_unique {K : CardinalOrder} (T : KTree K) {y x₁ x₂ : T.Node}
    (h1 : T.tlt x₁ y) (h2 : T.tlt x₂ y) (hl : T.level x₁ = T.level x₂) : x₁ = x₂ := by
  rcases T.pred_linear h1 h2 with rfl | h12 | h21
  · rfl
  · exact False.elim (K.lt_irrefl _ (hl ▸ T.level_mono h12))
  · exact False.elim (K.lt_irrefl _ (hl ▸ T.level_mono h21))

private lemma le_pred {K : CardinalOrder} (T : KTree K) (y : T.Node) (α : K.Idx)
    (hle : α = T.level y ∨ K.lt α (T.level y)) :
    ∃ x : T.Node, (x = y ∨ T.tlt x y) ∧ T.level x = α := by
  rcases hle with rfl | hlt
  · exact ⟨y, Or.inl rfl, rfl⟩
  · rcases T.pred_level y α hlt with ⟨x, hxy, hx⟩
    exact ⟨x, Or.inr hxy, hx⟩

private lemma le_pred_unique {K : CardinalOrder} (T : KTree K) {y x₁ x₂ : T.Node}
    (h1 : x₁ = y ∨ T.tlt x₁ y) (h2 : x₂ = y ∨ T.tlt x₂ y) (hl : T.level x₁ = T.level x₂) :
    x₁ = x₂ := by
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · rfl
  · exact False.elim (K.lt_irrefl _ (hl ▸ T.level_mono h2))
  · exact False.elim (K.lt_irrefl _ (hl ▸ T.level_mono h1))
  · exact pred_unique T h1 h2 hl

/-! ### Section 2: Part 1 — Souslin trees are Aronszajn; Tree property ⇒ No Souslin trees -/

private lemma part1a (K : CardinalOrder) (T : KTree K) (hS : IsSouslinTree K T) :
    IsAronszajnTree K T := by
  refine ⟨hS.1, fun ⟨B, hBchain, hBlev⟩ => ?_⟩
  rcases hS.2.1 B hBchain with ⟨β, f, hf⟩
  let g : K.Idx → { γ : K.Idx // K.lt γ β } := fun α =>
    f ⟨Classical.choose (hBlev α), (Classical.choose_spec (hBlev α)).1⟩
  apply K.no_inj_below β
  refine ⟨g, fun α₁ α₂ hEq => ?_⟩
  have h1 := hf hEq
  have h2 : Classical.choose (hBlev α₁) = Classical.choose (hBlev α₂) := congrArg Subtype.val h1
  have hl1 := (Classical.choose_spec (hBlev α₁)).2
  have hl2 := (Classical.choose_spec (hBlev α₂)).2
  rw [← hl1, ← hl2, h2]

private lemma part1b (K : CardinalOrder) (hTP : HasTreeProperty K) : NoSouslinTrees K :=
  fun T hS => (part1a K T hS).2 (hTP T hS.1)

/-! ### Section 3: Part 2 — Erdős–Tarski Equivalence (`IsWeaklyCompact K ↔ HasTreeProperty K`) -/

private lemma unbounded_imp_no_inj {K : CardinalOrder} {H : K.Idx → Prop}
    (hReg : IsRegular K) (hUnb : IsUnbounded K H) (β : K.Idx) :
    ¬ ∃ f : { α : K.Idx // H α } → { γ : K.Idx // K.lt γ β }, Function.Injective f := by
  rintro ⟨f, hf⟩
  -- For each γ < β, if γ is in the image of f, pick its unique preimage; else pick some α₀
  -- If K.Idx is empty, β doesn't exist anyway.
  let g : { γ : K.Idx // K.lt γ β } → K.Idx := fun γ =>
    @dite _ (∃ a : { α : K.Idx // H α }, f a = γ) (Classical.propDecidable _)
      (fun h => (Classical.choose h).val) (fun _ => β)
  rcases hReg β g with ⟨δ, hδ⟩
  rcases hUnb δ with ⟨α, hHα, hδα⟩
  have hex : ∃ a : { x : K.Idx // H x }, f a = f ⟨α, hHα⟩ := ⟨⟨α, hHα⟩, rfl⟩
  have hch : Classical.choose hex = ⟨α, hHα⟩ := hf (Classical.choose_spec hex)
  have hlt := hδ (f ⟨α, hHα⟩).val (f ⟨α, hHα⟩).property
  simp only [g, dif_pos hex, hch] at hlt
  exact lt_asymm K hδα hlt

private lemma pigeonhole_unbounded {K : CardinalOrder} (hReg : IsRegular K)
    {H : K.Idx → Prop} (hUnb : IsUnbounded K H) {α : Type} {S : α → Prop}
    (hLt : HasSizeLt K S) (φ : { x : K.Idx // H x } → { y : α // S y }) :
    ∃ y : { y : α // S y }, IsUnbounded K (fun x => ∃ hx : H x, φ ⟨x, hx⟩ = y) := by
  apply Classical.byContradiction; intro hnot
  -- For each y : { y // S y }, there is a bound b(y) above all x with φ x = y
  have hbound : ∀ y : { y : α // S y }, ∃ δ : K.Idx, ∀ x (hx : H x), φ ⟨x, hx⟩ = y → ¬ K.lt δ x := by
    intro y
    apply Classical.byContradiction; intro hy
    apply hnot
    refine ⟨y, fun δ => ?_⟩
    apply Classical.byContradiction; intro hnone
    apply hy
    exact ⟨δ, fun x hx hφ hlt => hnone ⟨x, ⟨hx, hφ⟩, hlt⟩⟩
  rcases hLt with ⟨β, e, he⟩
  let g : { γ : K.Idx // K.lt γ β } → K.Idx := fun γ =>
    @dite _ (∃ y : { y : α // S y }, e y = γ) (Classical.propDecidable _)
      (fun h => Classical.choose (hbound (Classical.choose h))) (fun _ => β)
  rcases hReg β g with ⟨δ, hδ⟩
  rcases hUnb δ with ⟨x, hx, hδx⟩
  let y := φ ⟨x, hx⟩
  have hex : ∃ y' : { y : α // S y }, e y' = e y := ⟨y, rfl⟩
  have hch : Classical.choose hex = y := he (Classical.choose_spec hex)
  have hlt := hδ (e y).val (e y).property
  simp only [g, dif_pos hex, hch] at hlt
  exact Classical.choose_spec (hbound y) x hx rfl (K.lt_trans hlt hδx)

private lemma partition_imp_treeProperty (K : CardinalOrder) (hInacc : IsInaccessible K)
    (hPart : HasPartitionProp K) : HasTreeProperty K := by
  rcases hInacc with ⟨hNoMax, hReg, _⟩
  intro T hKT
  -- Pick one node x_α at each level α
  let x : K.Idx → T.Node := fun α => Classical.choose (hKT.1 α)
  have hx_lev : ∀ α, T.level (x α) = α := fun α => Classical.choose_spec (hKT.1 α)
  -- For each level α, fix an injection of level α into K.Idx
  let code (α : K.Idx) (u : T.Node) (hu : T.level u = α) : K.Idx :=
    (Classical.choose (Classical.choose_spec (hKT.2 α)) ⟨u, hu⟩).val
  have hcode_inj : ∀ α u v (hu : T.level u = α) (hv : T.level v = α),
      code α u hu = code α v hv → u = v := by
    intro α u v hu hv hEq
    have hinj := Classical.choose_spec (Classical.choose_spec (hKT.2 α))
    exact congrArg Subtype.val (hinj (Subtype.ext hEq))
  -- Predecessor of y at level α ≤ level y
  let pred (y : T.Node) (α : K.Idx) (h : α = T.level y ∨ K.lt α (T.level y)) : T.Node :=
    Classical.choose (le_pred T y α h)
  have hpred_le : ∀ y α h, pred y α h = y ∨ T.tlt (pred y α h) y :=
    fun y α h => (Classical.choose_spec (le_pred T y α h)).1
  have hpred_lev : ∀ y α h, T.level (pred y α h) = α :=
    fun y α h => (Classical.choose_spec (le_pred T y α h)).2
  -- Define strict linear order lexLt on K.Idx induced by x : K.Idx → T.Node
  -- For u, v : T.Node, if they are comparable, u < v iff tlt u v;
  -- if incomparable, compare their predecessors at the least level δ where they differ.
  let diffSet (u v : T.Node) (δ : K.Idx) : Prop :=
    ∃ (hu : δ = T.level u ∨ K.lt δ (T.level u)) (hv : δ = T.level v ∨ K.lt δ (T.level v)),
      pred u δ hu ≠ pred v δ hv
  let lexLt (u v : T.Node) : Prop :=
    T.tlt u v ∨
    (∃ δ, diffSet u v δ ∧
      (∀ γ, diffSet u v γ → γ = δ ∨ K.lt δ γ) ∧
      ∀ (hu : δ = T.level u ∨ K.lt δ (T.level u)) (hv : δ = T.level v ∨ K.lt δ (T.level v)),
        K.lt (code δ (pred u δ hu) (hpred_lev u δ hu))
             (code δ (pred v δ hv) (hpred_lev v δ hv)))
  -- Color pairs α < β by true iff lexLt (x α) (x β)
  let c : K.Idx → K.Idx → Bool := fun α β =>
    @decide (lexLt (x α) (x β)) (Classical.propDecidable _)
  rcases hPart c with ⟨H, hHunb, b, hHhom⟩
  -- Key property: if α₁ < α₂ < α₃ in H, and pred(x α₁, γ) = pred(x α₃, γ) = z (with γ < α₁),
  -- then pred(x α₂, γ) = z!
  have hconvex : ∀ γ α₁ α₂ α₃,
      H α₁ → H α₂ → H α₃ → K.lt γ α₁ → K.lt α₁ α₂ → K.lt α₂ α₃ →
      ∀ (h1 : γ = T.level (x α₁) ∨ K.lt γ (T.level (x α₁)))
        (h2 : γ = T.level (x α₂) ∨ K.lt γ (T.level (x α₂)))
        (h3 : γ = T.level (x α₃) ∨ K.lt γ (T.level (x α₃))),
      pred (x α₁) γ h1 = pred (x α₃) γ h3 →
      pred (x α₂) γ h2 = pred (x α₁) γ h1 := by
    intro γ α₁ α₂ α₃ hH1 hH2 hH3 hγα1 h12 h23 h1 h2 h3 h13
    apply Classical.byContradiction; intro hne
    -- Since pred(x α₁, γ) = pred(x α₃, γ) ≠ pred(x α₂, γ),
    -- diffSet (x α₁) (x α₂) is nonempty (witnessed by γ), and diffSet (x α₂) (x α₃) is nonempty (witnessed by γ).
    have hd12 : ∃ δ, diffSet (x α₁) (x α₂) δ := ⟨γ, h1, h2, Ne.symm hne⟩
    have hd23 : ∃ δ, diffSet (x α₂) (x α₃) δ := ⟨γ, h2, h3, by rw [← h13]; exact hne⟩
    rcases exists_min K hd12 with ⟨δ₁, hδ1_diff, hδ1_min⟩
    rcases exists_min K hd23 with ⟨δ₂, hδ2_diff, hδ2_min⟩
    -- Notice: for all ε ≤ γ, pred(x α₁, ε) = pred(x α₃, ε)!
    have hpred_eq13 : ∀ ε (h1' : ε = T.level (x α₁) ∨ K.lt ε (T.level (x α₁)))
        (h3' : ε = T.level (x α₃) ∨ K.lt ε (T.level (x α₃))),
        (ε = γ ∨ K.lt ε γ) → pred (x α₁) ε h1' = pred (x α₃) ε h3' := by
      intro ε h1' h3' hεγ
      rcases hεγ with rfl | hεγ
      · exact (le_pred_unique T (hpred_le _ _ h1') (hpred_le _ _ h1) (by simp only [hpred_lev])).trans
          (h13.trans (le_pred_unique T (hpred_le _ _ h3) (hpred_le _ _ h3') (by simp only [hpred_lev])))
      · rcases T.pred_level (pred (x α₁) γ h1) ε (by rw [hpred_lev _ _ h1]; exact hεγ) with ⟨w, hwlt, hwlev⟩
        have hw1 : T.tlt w (x α₁) := by
          rcases hpred_le (x α₁) γ h1 with heq | hlt
          · exact heq ▸ hwlt
          · exact T.tlt_trans hwlt hlt
        have hw3 : T.tlt w (x α₃) := by
          rw [h13] at hwlt
          rcases hpred_le (x α₃) γ h3 with heq | hlt
          · exact heq ▸ hwlt
          · exact T.tlt_trans hwlt hlt
        exact (le_pred_unique T (hpred_le _ _ h1') (Or.inr hw1) (by rw [hpred_lev _ _ h1', hwlev])).trans
          (le_pred_unique T (Or.inr hw3) (hpred_le _ _ h3') (by rw [hwlev, hpred_lev _ _ h3']))
    -- Therefore δ₁ ≤ γ and δ₂ ≤ γ, so δ₁ = δ₂!
    have hδ1_le : δ₁ = γ ∨ K.lt δ₁ γ := Or.imp Eq.symm id (hδ1_min γ ⟨h1, h2, Ne.symm hne⟩)
    have hδ2_le : δ₂ = γ ∨ K.lt δ₂ γ := Or.imp Eq.symm id (hδ2_min γ ⟨h2, h3, by rw [← h13]; exact hne⟩)
    have hδ12_eq : δ₁ = δ₂ := by
      have h1_in_23 : diffSet (x α₂) (x α₃) δ₁ := by
        rcases hδ1_diff with ⟨hu1, hu2, hne12⟩
        have hu3 : δ₁ = T.level (x α₃) ∨ K.lt δ₁ (T.level (x α₃)) := by
          rw [hx_lev]; exact Or.inr (match hδ1_le with | Or.inl rfl => K.lt_trans hγα1 (K.lt_trans h12 h23) | Or.inr h => K.lt_trans h (K.lt_trans hγα1 (K.lt_trans h12 h23)))
        refine ⟨hu2, hu3, fun heq => hne12 ?_⟩
        exact (hpred_eq13 δ₁ hu1 hu3 hδ1_le).trans heq.symm
      have h2_in_12 : diffSet (x α₁) (x α₂) δ₂ := by
        rcases hδ2_diff with ⟨hu2, hu3, hne23⟩
        have hu1 : δ₂ = T.level (x α₁) ∨ K.lt δ₂ (T.level (x α₁)) := by
          rw [hx_lev]; exact Or.inr (match hδ2_le with | Or.inl rfl => hγα1 | Or.inr h => K.lt_trans h hγα1)
        refine ⟨hu1, hu2, fun heq => hne23 ?_⟩
        exact heq.symm.trans (hpred_eq13 δ₂ hu1 hu3 hδ2_le)
      rcases hδ1_min δ₂ h2_in_12 with rfl | hlt1
      · rfl
      · rcases hδ2_min δ₁ h1_in_23 with rfl | hlt2
        · rfl
        · exact False.elim (lt_asymm K hlt1 hlt2)
    subst hδ12_eq
    -- Neither (x α₁, x α₂) nor (x α₂, x α₃) is tlt-comparable (since they differ at δ₁ ≤ γ < α₁ < α₂ < α₃)
    have hntlt12 : ¬ T.tlt (x α₁) (x α₂) := by
      intro htlt
      rcases hδ1_diff with ⟨hu1, hu2, hne12⟩
      apply hne12
      have hle2 : pred (x α₁) δ₁ hu1 = x α₂ ∨ T.tlt (pred (x α₁) δ₁ hu1) (x α₂) :=
        match hpred_le (x α₁) δ₁ hu1 with
        | Or.inl heq => Or.inr (heq.symm ▸ htlt)
        | Or.inr hlt => Or.inr (T.tlt_trans hlt htlt)
      exact le_pred_unique T hle2 (hpred_le (x α₂) δ₁ hu2) (by simp only [hpred_lev])
    have hntlt23 : ¬ T.tlt (x α₂) (x α₃) := by
      intro htlt
      rcases hδ2_diff with ⟨hu2, hu3, hne23⟩
      apply hne23
      have hle3 : pred (x α₂) δ₁ hu2 = x α₃ ∨ T.tlt (pred (x α₂) δ₁ hu2) (x α₃) :=
        match hpred_le (x α₂) δ₁ hu2 with
        | Or.inl heq => Or.inr (heq.symm ▸ htlt)
        | Or.inr hlt => Or.inr (T.tlt_trans hlt htlt)
      exact le_pred_unique T hle3 (hpred_le (x α₃) δ₁ hu3) (by simp only [hpred_lev])
    -- Now compare codes at δ₁: c α₁ α₂ = b = c α₂ α₃, so lexLt (x α₁) (x α₂) ↔ lexLt (x α₂) (x α₃)!
    have hc12 : c α₁ α₂ = b := hHhom α₁ α₂ hH1 hH2 h12
    have hc23 : c α₂ α₃ = b := hHhom α₂ α₃ hH2 hH3 h23
    have hiff : lexLt (x α₁) (x α₂) ↔ lexLt (x α₂) (x α₃) := by
      have heq : c α₁ α₂ = c α₂ α₃ := hc12.trans hc23.symm
      dsimp only [c] at heq
      by_cases hA : lexLt (x α₁) (x α₂) <;> by_cases hB : lexLt (x α₂) (x α₃) <;> simp_all
    rcases hδ1_diff with ⟨hu1, hu2, hne12⟩
    rcases hδ2_diff with ⟨hu2', hu3, hne23⟩
    have hu2_eq : pred (x α₂) δ₁ hu2 = pred (x α₂) δ₁ hu2' :=
      le_pred_unique T (hpred_le _ _ hu2) (hpred_le _ _ hu2') (by simp only [hpred_lev])
    have hu13_eq : pred (x α₁) δ₁ hu1 = pred (x α₃) δ₁ hu3 := hpred_eq13 δ₁ hu1 hu3 hδ1_le
    let c1 := code δ₁ (pred (x α₁) δ₁ hu1) (hpred_lev _ _ hu1)
    let c2 := code δ₁ (pred (x α₂) δ₁ hu2) (hpred_lev _ _ hu2)
    have hc12_ne : c1 ≠ c2 := fun h => hne12 (hcode_inj δ₁ _ _ _ _ h)
    rcases K.lt_trichotomy c1 c2 with hlt | heq | hgt
    · -- c1 < c2 → lexLt (x α₁) (x α₂) holds, so lexLt (x α₂) (x α₃) holds → c2 < c1, contradiction!
      have hL12 : lexLt (x α₁) (x α₂) := Or.inr ⟨δ₁, ⟨hu1, hu2, hne12⟩, hδ1_min, fun ha hb => by
        have ha' := le_pred_unique T (hpred_le _ _ ha) (hpred_le _ _ hu1) (by simp only [hpred_lev])
        have hb' := le_pred_unique T (hpred_le _ _ hb) (hpred_le _ _ hu2) (by simp only [hpred_lev])
        simpa [c1, c2, ha', hb'] using hlt⟩
      have hL23 := hiff.mp hL12
      rcases hL23 with htlt | ⟨δ', hd', hmin', hcode'⟩
      · exact hntlt23 htlt
      · have hδeq : δ' = δ₁ := by
          rcases hδ2_min δ' hd' with rfl | h1'
          · rfl
          · rcases hmin' δ₁ ⟨hu2', hu3, hne23⟩ with rfl | h2'
            · rfl
            · exact False.elim (lt_asymm K h1' h2')
        subst δ'
        have hlt' := hcode' hu2' hu3
        have hc2_eq : code δ₁ (pred (x α₂) δ₁ hu2') (hpred_lev _ _ hu2') = c2 := by simp [c2, hu2_eq]
        have hc3_eq : code δ₁ (pred (x α₃) δ₁ hu3) (hpred_lev _ _ hu3) = c1 := by simp [c1, hu13_eq]
        rw [hc2_eq, hc3_eq] at hlt'
        exact lt_asymm K hlt hlt'
    · exact hc12_ne heq
    · -- c2 < c1 → lexLt (x α₂) (x α₃) holds, so lexLt (x α₁) (x α₂) holds → c1 < c2, contradiction!
      have hL23 : lexLt (x α₂) (x α₃) := Or.inr ⟨δ₁, ⟨hu2', hu3, hne23⟩, hδ2_min, fun ha hb => by
        have ha' := le_pred_unique T (hpred_le _ _ ha) (hpred_le _ _ hu2) (by simp only [hpred_lev])
        have hbu : pred (x α₃) δ₁ hb = pred (x α₁) δ₁ hu1 :=
          (le_pred_unique T (hpred_le _ _ hb) (hpred_le _ _ hu3) (by simp only [hpred_lev])).trans hu13_eq.symm
        simpa [c1, c2, ha', hbu] using hgt⟩
      have hL12 := hiff.mpr hL23
      rcases hL12 with htlt | ⟨δ', hd', hmin', hcode'⟩
      · exact hntlt12 htlt
      · have hδeq : δ' = δ₁ := by
          rcases hδ1_min δ' hd' with rfl | h1'
          · rfl
          · rcases hmin' δ₁ ⟨hu1, hu2, hne12⟩ with rfl | h2'
            · rfl
            · exact False.elim (lt_asymm K h1' h2')
        subst hδeq
        exact lt_asymm K hgt (hcode' hu1 hu2)
  -- Now for each level γ, by pigeonhole_unbounded, there is a node z_γ hit unboundedly often by H,
  -- and by hconvex, EVERY sufficiently large α ∈ H has pred(x α, γ) = z_γ!
  have heventual : ∀ γ : K.Idx, ∃ z : T.Node, T.level z = γ ∧
      ∃ α₀ : K.Idx, K.lt γ α₀ ∧ ∀ α, H α → K.lt α₀ α →
        ∀ h : γ = T.level (x α) ∨ K.lt γ (T.level (x α)), pred (x α) γ h = z := by
    intro γ
    let Hγ : K.Idx → Prop := fun α => H α ∧ K.lt γ α
    have hHγ_unb : IsUnbounded K Hγ := fun δ => by
      rcases lt_max K γ δ with ⟨m, hγm, hδm⟩
      rcases hHunb m with ⟨α, hHα, hmα⟩
      refine ⟨α, ⟨hHα, match hγm with | Or.inl rfl => hmα | Or.inr h => K.lt_trans h hmα⟩,
              match hδm with | Or.inl rfl => hmα | Or.inr h => K.lt_trans h hmα⟩
    let φ : { α : K.Idx // Hγ α } → { u : T.Node // T.level u = γ } := fun ⟨α, hα⟩ =>
      ⟨pred (x α) γ (Or.inr (by rw [hx_lev]; exact hα.2)), hpred_lev _ _ (Or.inr (by rw [hx_lev]; exact hα.2))⟩
    rcases pigeonhole_unbounded hReg hHγ_unb (hKT.2 γ) φ with ⟨⟨z, hz⟩, hzunb⟩
    rcases hzunb γ with ⟨α₀, ⟨hα₀, hφ0⟩, _⟩
    refine ⟨z, hz, α₀, hα₀.2, fun α hHα hα0α h => ?_⟩
    rcases hzunb α with ⟨α₃, ⟨hα₃, hφ3⟩, hαα3⟩
    have h1 : pred (x α₀) γ (Or.inr (by rw [hx_lev]; exact hα₀.2)) = z := congrArg Subtype.val hφ0
    have h3 : pred (x α₃) γ (Or.inr (by rw [hx_lev]; exact hα₃.2)) = z := congrArg Subtype.val hφ3
    have h2 := hconvex γ α₀ α α₃ hα₀.1 hHα hα₃.1 hα₀.2 hα0α hαα3
      (Or.inr (by rw [hx_lev]; exact hα₀.2)) h (Or.inr (by rw [hx_lev]; exact hα₃.2)) (h1.trans h3.symm)
    exact h2.trans h1
  -- Define B to be the set of these eventual nodes!
  let B : T.Node → Prop := fun z =>
    ∃ α₀ : K.Idx, K.lt (T.level z) α₀ ∧ ∀ α, H α → K.lt α₀ α →
      ∀ h : T.level z = T.level (x α) ∨ K.lt (T.level z) (T.level (x α)), pred (x α) (T.level z) h = z
  refine ⟨B, ?_, fun γ => ?_⟩
  · -- B is a chain
    intro z₁ z₂ ⟨α₁, hlt1, h1⟩ ⟨α₂, hlt2, h2⟩
    rcases lt_max K α₁ α₂ with ⟨m, h1m, h2m⟩
    rcases hHunb m with ⟨α, hHα, hmα⟩
    have hα1 : K.lt α₁ α := match h1m with | Or.inl rfl => hmα | Or.inr h => K.lt_trans h hmα
    have hα2 : K.lt α₂ α := match h2m with | Or.inl rfl => hmα | Or.inr h => K.lt_trans h hmα
    have hl1 : K.lt (T.level z₁) (T.level (x α)) := by rw [hx_lev]; exact K.lt_trans hlt1 hα1
    have hl2 : K.lt (T.level z₂) (T.level (x α)) := by rw [hx_lev]; exact K.lt_trans hlt2 hα2
    have hz1 : T.tlt z₁ (x α) := by
      have := hpred_le (x α) (T.level z₁) (Or.inr hl1)
      rw [h1 α hHα hα1 (Or.inr hl1)] at this
      exact this.resolve_left (fun heq => K.lt_irrefl _ (heq ▸ hl1))
    have hz2 : T.tlt z₂ (x α) := by
      have := hpred_le (x α) (T.level z₂) (Or.inr hl2)
      rw [h2 α hHα hα2 (Or.inr hl2)] at this
      exact this.resolve_left (fun heq => K.lt_irrefl _ (heq ▸ hl2))
    exact T.pred_linear hz1 hz2
  · -- B meets every level γ
    rcases heventual γ with ⟨z, hz, α₀, hlt, hev⟩
    exact ⟨z, ⟨α₀, hz.symm ▸ hlt, fun α hHα hα h => by
      subst hz; exact hev α hHα hα h⟩, hz⟩

private lemma treeProperty_imp_partition (K : CardinalOrder) (hInacc : IsInaccessible K)
    (hTP : HasTreeProperty K) : HasPartitionProp K := by
  rcases hInacc with ⟨hNoMax, hReg, hSL⟩
  intro c
  -- Build the Erdős–Rado ramification tree on K.Idx!
  -- A node is a pair (α : K.Idx, f : { γ : K.Idx // K.lt γ α } → Bool) such that
  -- there exists β : K.Idx (the "realizer") with α ≤ β and ∀ γ < α, ...
  -- Even simpler: define by well-founded recursion on α : K.Idx the set of ramification sequences!
  -- Actually, we can define the ramification tree T directly as a subtype of
  -- Σ (δ : K.Idx), ({ γ : K.Idx // K.lt γ δ } → Bool):
  -- Define `place : K.Idx → Σ (δ : K.Idx), ({ γ : K.Idx // K.lt γ δ } → Bool)`?
  -- No, even simpler! Define `inTree (δ : K.Idx) (s : { γ : K.Idx // K.lt γ δ } → Bool) : Prop`
  -- by: ∃ α : K.Idx, α realizes s!
  -- Wait: how does α realize s? Define `seq (α : K.Idx) : K.Idx → Option K.Idx` (the sequence of
  -- ancestors γ₀ < γ₁ < ... < α in the ramification tree):
  -- For each α, define `anc α : { δ : K.Idx // ... } → K.Idx` by well-founded recursion on δ!
  -- Specifically, for a fixed α : K.Idx, define by WF recursion on δ : K.Idx:
  --   `step α δ : Option K.Idx` = the least γ < α such that:
  --     (1) for all ε < δ, step α ε = some γ_ε with γ_ε < γ, and
  --     (2) for all ε < δ, c γ_ε γ = c γ_ε α.
  -- Look how clean that is!!
  let step : K.Idx → K.Idx → Option K.Idx := fun α =>
    K.wf.fix (fun δ rec =>
      let P (γ : K.Idx) : Prop :=
        K.lt γ α ∧
        ∀ (ε : K.Idx) (hε : K.lt ε δ),
          ∃ γ_ε : K.Idx, rec ε hε = some γ_ε ∧ K.lt γ_ε γ ∧ c γ_ε γ = c γ_ε α
      @dite _ (∃ γ, P γ) (Classical.propDecidable _)
        (fun h => some (Classical.choose (exists_min K h)))
        (fun _ => none))
  have hstep_eq : ∀ α δ, step α δ =
      let P (γ : K.Idx) : Prop :=
        K.lt γ α ∧
        ∀ (ε : K.Idx) (hε : K.lt ε δ),
          ∃ γ_ε : K.Idx, step α ε = some γ_ε ∧ K.lt γ_ε γ ∧ c γ_ε γ = c γ_ε α
      @dite _ (∃ γ, P γ) (Classical.propDecidable _)
        (fun h => some (Classical.choose (exists_min K h)))
        (fun _ => none) := by
    intro α δ
    exact K.wf.fix_eq _ δ
  -- Key properties of `step α`:
  -- (1) If `step α δ = some γ`, then `γ < α`, and for all `ε < δ`, `step α ε = some γ_ε` with `γ_ε < γ` and `c γ_ε γ = c γ_ε α`.
  have hstep_some : ∀ α δ γ, step α δ = some γ →
      K.lt γ α ∧
      ∀ (ε : K.Idx), K.lt ε δ →
        ∃ γ_ε, step α ε = some γ_ε ∧ K.lt γ_ε γ ∧ c γ_ε γ = c γ_ε α := by
    intro α δ γ h
    rw [hstep_eq] at h
    dsimp only at h
    split at h
    · rename_i hex
      injection h with hγ
      subst hγ
      exact (Classical.choose_spec (exists_min K hex)).1
    · cases h
  -- (2) `step α δ` is strictly increasing in `δ`, hence `step α δ = some γ → δ ≤ γ` (in fact `step α δ` only depends on `c · α` restricted to `{ γ_ε | ε < δ }`).
  -- (3) If `step α₁ ε = step α₂ ε = some γ_ε` and `c γ_ε α₁ = c γ_ε α₂` for all `ε < δ`,
  --     and `step α₁ δ = some γ₁` and `step α₂ δ = some γ₂`, then `γ₁ = γ₂`!
  have hstep_det : ∀ α₁ α₂ δ γ₁ γ₂,
      (∀ ε, K.lt ε δ → ∃ γ_ε, step α₁ ε = some γ_ε ∧ step α₂ ε = some γ_ε ∧ c γ_ε α₁ = c γ_ε α₂) →
      step α₁ δ = some γ₁ → step α₂ δ = some γ₂ → γ₁ = γ₂ := by
    intro α₁ α₂ δ γ₁ γ₂ hagree h1 h2
    have h1' := h1; rw [hstep_eq] at h1'; dsimp only at h1'
    have h2' := h2; rw [hstep_eq] at h2'; dsimp only at h2'
    split at h1'
    · rename_i hex1
      injection h1' with hg1
      have hmin1 := Classical.choose_spec (exists_min K hex1)
      split at h2'
      · rename_i hex2
        injection h2' with hg2
        have hmin2 := Classical.choose_spec (exists_min K hex2)
        -- Show γ₁ satisfies P₂ (or γ₂ < γ₁ fails) and γ₂ satisfies P₁!
        -- Wait: we know γ₁ < α₁ and γ₂ < α₂. If γ₁ < γ₂, then γ₁ < α₂ too, so γ₁ satisfies P₂!
        rcases K.lt_trichotomy γ₁ γ₂ with hlt | heq | hgt
        · have h1_in_P2 : K.lt γ₁ α₂ ∧ ∀ ε (hε : K.lt ε δ),
              ∃ γ_ε, step α₂ ε = some γ_ε ∧ K.lt γ_ε γ₁ ∧ c γ_ε γ₁ = c γ_ε α₂ := by
            refine ⟨K.lt_trans hlt (hstep_some α₂ δ γ₂ h2).1, fun ε hε => ?_⟩
            rcases hagree ε hε with ⟨γ_ε, he1, he2, hc⟩
            rcases (hstep_some α₁ δ γ₁ h1).2 ε hε with ⟨γ_ε', he1', hlt', hc'⟩
            have heq' : γ_ε' = γ_ε := Option.some.inj (he1'.symm.trans he1)
            subst heq'
            exact ⟨γ_ε', he2, hlt', hc'.trans hc⟩
          have h2le1 := hmin2.2 γ₁ h1_in_P2
          rw [hg2] at h2le1
          rcases h2le1 with rfl | hgt'
          · exact False.elim (K.lt_irrefl _ hlt)
          · exact False.elim (lt_asymm K hlt hgt')
        · exact heq
        · have h2_in_P1 : K.lt γ₂ α₁ ∧ ∀ ε (hε : K.lt ε δ),
              ∃ γ_ε, step α₁ ε = some γ_ε ∧ K.lt γ_ε γ₂ ∧ c γ_ε γ₂ = c γ_ε α₁ := by
            refine ⟨K.lt_trans hgt (hstep_some α₁ δ γ₁ h1).1, fun ε hε => ?_⟩
            rcases hagree ε hε with ⟨γ_ε, he1, he2, hc⟩
            rcases (hstep_some α₂ δ γ₂ h2).2 ε hε with ⟨γ_ε', he2', hlt', hc'⟩
            have heq' : γ_ε' = γ_ε := Option.some.inj (he2'.symm.trans he2)
            subst heq'
            exact ⟨γ_ε', he1, hlt', hc'.trans hc.symm⟩
          have h1le2 := hmin1.2 γ₂ h2_in_P1
          rw [hg1] at h1le2
          rcases h1le2 with rfl | hlt'
          · exact False.elim (K.lt_irrefl _ hgt)
          · exact False.elim (lt_asymm K hgt hlt')
      · cases h2'
    · cases h1'
  -- (4) For every α, there exists a least δ such that `step α δ = none`!
  --     Because `step α` is strictly increasing on `{ δ | step α δ ≠ none }` into `{ γ | γ < α }`,
  --     if `step α δ ≠ none` for all `δ`, we'd get an injection `K.Idx → { γ // γ < α }`, contradicting `no_inj_below α`!
  have hht_exists : ∀ α : K.Idx, ∃ δ : K.Idx, step α δ = none ∧ ∀ ε, K.lt ε δ → ∃ γ, step α ε = some γ := by
    intro α
    have hnone : ∃ δ, step α δ = none := by
      apply Classical.byContradiction; intro hall
      let f : K.Idx → { γ : K.Idx // K.lt γ α } := fun δ =>
        have hne : ∃ γ, step α δ = some γ := by
          cases h : step α δ with
          | none => exact False.elim (hall ⟨δ, h⟩)
          | some γ => exact ⟨γ, rfl⟩
        ⟨Classical.choose hne, (hstep_some α δ _ (Classical.choose_spec hne)).1⟩
      apply K.no_inj_below α
      refine ⟨f, fun δ₁ δ₂ hEq => ?_⟩
      have hval : (f δ₁).val = (f δ₂).val := congrArg Subtype.val hEq
      rcases K.lt_trichotomy δ₁ δ₂ with h12 | rfl | h21
      · have hne1 : ∃ γ, step α δ₁ = some γ := by cases h : step α δ₁ with | none => exact False.elim (hall ⟨δ₁, h⟩) | some γ => exact ⟨γ, rfl⟩
        have hne2 : ∃ γ, step α δ₂ = some γ := by cases h : step α δ₂ with | none => exact False.elim (hall ⟨δ₂, h⟩) | some γ => exact ⟨γ, rfl⟩
        rcases (hstep_some α δ₂ _ (Classical.choose_spec hne2)).2 δ₁ h12 with ⟨γ₁, h1, hlt, _⟩
        have h1eq : Classical.choose hne1 = γ₁ := Option.some.inj ((Classical.choose_spec hne1).symm.trans h1)
        dsimp only [f] at hval
        rw [h1eq] at hval
        exact False.elim (K.lt_irrefl _ (hval ▸ hlt))
      · rfl
      · have hne1 : ∃ γ, step α δ₁ = some γ := by cases h : step α δ₁ with | none => exact False.elim (hall ⟨δ₁, h⟩) | some γ => exact ⟨γ, rfl⟩
        have hne2 : ∃ γ, step α δ₂ = some γ := by cases h : step α δ₂ with | none => exact False.elim (hall ⟨δ₂, h⟩) | some γ => exact ⟨γ, rfl⟩
        rcases (hstep_some α δ₁ _ (Classical.choose_spec hne1)).2 δ₂ h21 with ⟨γ₂, h2, hlt, _⟩
        have h2eq : Classical.choose hne2 = γ₂ := Option.some.inj ((Classical.choose_spec hne2).symm.trans h2)
        dsimp only [f] at hval
        rw [h2eq] at hval
        exact False.elim (K.lt_irrefl _ (hval.symm ▸ hlt))
    rcases exists_min K hnone with ⟨δ, hδ, hmin⟩
    refine ⟨δ, hδ, fun ε hεδ => ?_⟩
    cases h : step α ε with
    | some γ => exact ⟨γ, rfl⟩
    | none =>
      rcases hmin ε h with rfl | hlt
      · exact False.elim (K.lt_irrefl _ hεδ)
      · exact False.elim (lt_asymm K hεδ hlt)
  let ht (α : K.Idx) : K.Idx := Classical.choose (hht_exists α)
  have hht_none : ∀ α, step α (ht α) = none := fun α => (Classical.choose_spec (hht_exists α)).1
  have hht_some : ∀ α ε, K.lt ε (ht α) → ∃ γ, step α ε = some γ :=
    fun α => (Classical.choose_spec (hht_exists α)).2
  -- (5) Define the tree order on K.Idx: `tlt α β` iff `K.lt (ht α) (ht β)` and `step β (ht α) = some α`!
  -- Wait: if `step β (ht α) = some α`, then `step α` and `step β` agree on all `ε < ht α`!
  have hstep_agree_of_some : ∀ α β δ, step β δ = some α →
      ht α = δ ∧ ∀ ε, K.lt ε δ → step α ε = step β ε := by
    intro α β δ hβα
    -- First show by WF induction on ε < δ that step α ε = step β ε
    have hagree : ∀ ε, K.lt ε δ → step α ε = step β ε := by
      intro ε
      induction ε using K.wf.induction with
      | h ε ih =>
        intro hεδ
        rcases (hstep_some β δ α hβα).2 ε hεδ with ⟨γ_ε, hβε, hlt_ε, hc_ε⟩
        -- Show step α ε = some γ_ε
        have hαε_in : K.lt γ_ε α ∧ ∀ ζ (hζ : K.lt ζ ε),
            ∃ γ_ζ, step α ζ = some γ_ζ ∧ K.lt γ_ζ γ_ε ∧ c γ_ζ γ_ε = c γ_ζ α := by
          refine ⟨hlt_ε, fun ζ hζ => ?_⟩
          have hζδ := K.lt_trans hζ hεδ
          rcases (hstep_some β ε γ_ε hβε).2 ζ hζ with ⟨γ_ζ, hβζ, hlt_ζ, hc_ζ⟩
          rcases (hstep_some β δ α hβα).2 ζ hζδ with ⟨γ_ζ', hβζ', _, hc_ζ'⟩
          have heq' : γ_ζ' = γ_ζ := Option.some.inj (hβζ'.symm.trans hβζ)
          subst heq'
          exact ⟨γ_ζ', (ih ζ hζ hζδ).trans hβζ, hlt_ζ, hc_ζ.trans hc_ζ'.symm⟩
        have hαε_some : ∃ γ', step α ε = some γ' := by
          rw [hstep_eq]; dsimp only; rw [dif_pos ⟨γ_ε, hαε_in⟩]; exact ⟨_, rfl⟩
        rcases hαε_some with ⟨γ', hαγ'⟩
        have heq_γ : γ' = γ_ε := hstep_det α β ε γ' γ_ε (fun ζ hζ => by
          have hζδ := K.lt_trans hζ hεδ
          rcases (hstep_some β ε γ_ε hβε).2 ζ hζ with ⟨γ_ζ, hβζ, _, _⟩
          rcases (hstep_some β δ α hβα).2 ζ hζδ with ⟨γ_ζ', hβζ', _, hc_ζ'⟩
          have heq' : γ_ζ' = γ_ζ := Option.some.inj (hβζ'.symm.trans hβζ)
          subst heq'
          exact ⟨γ_ζ', (ih ζ hζ hζδ).trans hβζ, hβζ, hc_ζ'⟩) hαγ' hβε
        rw [hαγ', heq_γ, hβε]
    -- Next show step α δ = none (since α is the LEAST element satisfying P at δ for β!)
    have hαδ_none : step α δ = none := by
      cases h : step α δ with
      | none => rfl
      | some γ =>
        -- γ < α < β, and γ satisfies P_β at δ, contradicting minimality of α = step β δ!
        have hγ_in_β : K.lt γ β ∧ ∀ ε (hε : K.lt ε δ),
            ∃ γ_ε, step β ε = some γ_ε ∧ K.lt γ_ε γ ∧ c γ_ε γ = c γ_ε β := by
          refine ⟨K.lt_trans (hstep_some α δ γ h).1 (hstep_some β δ α hβα).1, fun ε hε => ?_⟩
          rcases (hstep_some α δ γ h).2 ε hε with ⟨γ_ε, hαε, hlt_ε, hc_ε⟩
          rcases (hstep_some β δ α hβα).2 ε hε with ⟨γ_ε', hβε', _, hc_ε'⟩
          have h1 : step β ε = some γ_ε := (hagree ε hε).symm.trans hαε
          have heq' : γ_ε' = γ_ε := Option.some.inj (hβε'.symm.trans h1)
          subst heq'
          exact ⟨γ_ε', h1, hlt_ε, hc_ε.trans hc_ε'⟩
        have hβα' := hβα; rw [hstep_eq] at hβα'; dsimp only at hβα'
        split at hβα'
        · rename_i hex
          injection hβα' with hαeq
          have hmin := (Classical.choose_spec (exists_min K hex)).2 γ hγ_in_β
          rw [hαeq] at hmin
          rcases hmin with heq | hlt
          · exact False.elim (K.lt_irrefl _ (heq ▸ (hstep_some α δ γ h).1))
          · exact False.elim (lt_asymm K (hstep_some α δ γ h).1 hlt)
        · cases hβα'
    -- Therefore ht α = δ!
    have hht_eq : ht α = δ := by
      rcases K.lt_trichotomy (ht α) δ with hlt | heq | hgt
      · rcases (hstep_some β δ α hβα).2 (ht α) hlt with ⟨γ, hβ, _, _⟩
        rw [← hagree (ht α) hlt, hht_none α] at hβ; cases hβ
      · exact heq
      · rcases hht_some α δ hgt with ⟨γ, hα⟩
        rw [hαδ_none] at hα; cases hα
    exact ⟨hht_eq, hagree⟩
  -- Define KTree K on K.Idx!
  let T : KTree K :=
    { Node := K.Idx
      tlt := fun α β => K.lt (ht α) (ht β) ∧ step β (ht α) = some α
      level := ht
      tlt_irrefl := fun α h => K.lt_irrefl _ h.1
      tlt_trans := fun {α β γ} h1 h2 => by
        refine ⟨K.lt_trans h1.1 h2.1, ?_⟩
        have hagr := (hstep_agree_of_some β γ (ht β) h2.2).2 (ht α) h1.1
        rw [← hagr, h1.2]
      level_mono := fun h => h.1
      pred_linear := fun {α β γ} h1 h2 => by
        rcases K.lt_trichotomy (ht α) (ht β) with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨hlt, by rw [(hstep_agree_of_some β γ (ht β) h2.2).2 (ht α) hlt, h1.2]⟩)
        · exact Or.inl (Option.some.inj (h1.2.symm.trans (heq ▸ h2.2)))
        · exact Or.inr (Or.inr ⟨hgt, by rw [(hstep_agree_of_some α γ (ht α) h1.2).2 (ht β) hgt, h2.2]⟩)
      pred_level := fun β δ hlt => by
        rcases hht_some β δ hlt with ⟨α, hβα⟩
        have hhtα := (hstep_agree_of_some α β δ hβα).1
        exact ⟨α, ⟨hhtα.symm ▸ hlt, hhtα.symm ▸ hβα⟩, hhtα⟩ }
  -- Show T is a K-tree!
  -- First, each level δ has size < κ because α ↦ (fun ε < δ => c (step α ε) α) is injective on level δ!
  have hlev_lt : ∀ δ : K.Idx, HasSizeLt K (fun α : K.Idx => ht α = δ) := by
    intro δ
    rcases hSL δ with ⟨β, e, he⟩
    let colSeq : { α : K.Idx // ht α = δ } → ({ ε : K.Idx // K.lt ε δ } → Prop) :=
      fun ⟨α, hα⟩ ⟨ε, hε⟩ =>
        match step α ε with
        | some γ => c γ α = true
        | none => False
    refine ⟨β, fun a => e (colSeq a), fun ⟨α₁, hα1⟩ ⟨α₂, hα2⟩ hEq => ?_⟩
    have hcs : colSeq ⟨α₁, hα1⟩ = colSeq ⟨α₂, hα2⟩ := he hEq
    -- By WF induction on ε < δ, step α₁ ε = step α₂ ε and c γ_ε α₁ = c γ_ε α₂!
    have hagree : ∀ ε, K.lt ε δ → ∃ γ_ε, step α₁ ε = some γ_ε ∧ step α₂ ε = some γ_ε ∧ c γ_ε α₁ = c γ_ε α₂ := by
      intro ε
      induction ε using K.wf.induction with
      | h ε ih =>
        intro hεδ
        rcases hht_some α₁ ε (hα1.symm ▸ hεδ) with ⟨γ₁, h1⟩
        rcases hht_some α₂ ε (hα2.symm ▸ hεδ) with ⟨γ₂, h2⟩
        have hγeq : γ₁ = γ₂ := hstep_det α₁ α₂ ε γ₁ γ₂ (fun ζ hζ => ih ζ hζ (K.lt_trans hζ hεδ)) h1 h2
        subst hγeq
        have hciff : (c γ₁ α₁ = true) ↔ (c γ₁ α₂ = true) := by
          have := congrFun hcs ⟨ε, hεδ⟩
          simp only [colSeq, h1, h2] at this
          exact iff_of_eq this
        have hceq : c γ₁ α₁ = c γ₁ α₂ := by
          cases hA : c γ₁ α₁ <;> cases hB : c γ₁ α₂
          · rfl
          · rw [hA, hB] at hciff; exact False.elim (Bool.false_ne_true (hciff.mpr rfl))
          · rw [hA, hB] at hciff; exact False.elim (Bool.false_ne_true (hciff.mp rfl))
          · rfl
        exact ⟨γ₁, h1, h2, hceq⟩
    -- If α₁ ≠ α₂, WLOG α₁ < α₂, then α₁ satisfies P_{α₂} at δ, contradicting step α₂ δ = none!
    rcases K.lt_trichotomy α₁ α₂ with h12 | rfl | h21
    · exfalso
      have h1_in : K.lt α₁ α₂ ∧ ∀ ε (hε : K.lt ε δ),
          ∃ γ_ε, step α₂ ε = some γ_ε ∧ K.lt γ_ε α₁ ∧ c γ_ε α₁ = c γ_ε α₂ := by
        refine ⟨h12, fun ε hε => ?_⟩
        rcases hagree ε hε with ⟨γ_ε, h1, h2, hc⟩
        exact ⟨γ_ε, h2, (hstep_some α₁ ε γ_ε h1).1, hc⟩
      have hnone := hht_none α₂
      rw [hα2, hstep_eq, dif_pos ⟨α₁, h1_in⟩] at hnone
      cases hnone
    · rfl
    · exfalso
      have h2_in : K.lt α₂ α₁ ∧ ∀ ε (hε : K.lt ε δ),
          ∃ γ_ε, step α₁ ε = some γ_ε ∧ K.lt γ_ε α₂ ∧ c γ_ε α₂ = c γ_ε α₁ := by
        refine ⟨h21, fun ε hε => ?_⟩
        rcases hagree ε hε with ⟨γ_ε, h1, h2, hc⟩
        exact ⟨γ_ε, h1, (hstep_some α₂ ε γ_ε h2).1, hc.symm⟩
      have hnone := hht_none α₁
      rw [hα1, hstep_eq, dif_pos ⟨α₂, h2_in⟩] at hnone
      cases hnone
  -- Second, every level δ is nonempty (since if level δ were empty, all α would have ht α < δ,
  -- giving an injection of K.Idx into ⋃_{ε < δ} level ε, which has size < κ by regularity + strong limit?
  -- Even simpler: if ∀ α, ht α < δ, apply pigeonhole to `ht : K.Idx → { ε // ε < δ }`!)
  have hlev_ne : ∀ δ : K.Idx, ∃ α : K.Idx, ht α = δ := by
    intro δ
    apply Classical.byContradiction; intro hnone
    have hlt_all : ∀ α : K.Idx, K.lt (ht α) δ := by
      intro α
      rcases K.lt_trichotomy (ht α) δ with hlt | heq | hgt
      · exact hlt
      · exact False.elim (hnone ⟨α, heq⟩)
      · rcases T.pred_level α δ hgt with ⟨γ, _, hγ⟩
        exact False.elim (hnone ⟨γ, hγ⟩)
    -- Apply pigeonhole_unbounded to ht : K.Idx → { ε // ε < δ }!
    have hUnbAll : IsUnbounded K (fun _ => True) := fun α =>
      let ⟨β, h⟩ := hNoMax α; ⟨β, trivial, h⟩
    have hδ_lt : HasSizeLt K (fun ε : K.Idx => K.lt ε δ) := ⟨δ, id, fun _ _ h => h⟩
    rcases pigeonhole_unbounded hReg hUnbAll hδ_lt (fun ⟨α, _⟩ => ⟨ht α, hlt_all α⟩) with ⟨⟨ε, _⟩, hunb⟩
    -- Then level ε is unbounded in K.Idx, contradicting hlev_lt ε!
    rcases hlev_lt ε with ⟨β, f, hf⟩
    exact unbounded_imp_no_inj hReg hunb β ⟨fun ⟨α, hα⟩ => f ⟨α, by
      rcases hα with ⟨_, h⟩; exact congrArg Subtype.val h⟩,
      fun ⟨a, ha⟩ ⟨b, hb⟩ hEq => by
        have hsub := hf hEq
        exact Subtype.ext (congrArg (fun p : { α : K.Idx // ht α = ε } => p.val) hsub)⟩
  -- Apply HasTreeProperty K to T!
  rcases hTP T ⟨hlev_ne, hlev_lt⟩ with ⟨B, hBchain, hBlev⟩
  -- Every α ∈ B has a unique color col(α) = c α β for all β ∈ B with ht α < ht β!
  have hB_color : ∀ α, B α → ∃ b : Bool, ∀ β, B β → K.lt (ht α) (ht β) → c α β = b := by
    intro α hBα
    rcases hNoMax (ht α) with ⟨δ₁, hδ1⟩
    rcases hBlev δ₁ with ⟨β₁, hBβ1, hhtβ1⟩
    change ht β₁ = δ₁ at hhtβ1
    refine ⟨c α β₁, fun β hBβ hlt => ?_⟩
    -- Pick γ ∈ B above both β₁ and β
    rcases lt_max K (ht β₁) (ht β) with ⟨m, hm1, hm2⟩
    rcases hNoMax m with ⟨δ₂, hδ2⟩
    rcases hBlev δ₂ with ⟨γ, hBγ, hhtγ⟩
    change ht γ = δ₂ at hhtγ
    have hlt1 : K.lt (ht β₁) (ht γ) := by
      rw [hhtγ]
      rcases hm1 with h | h
      · exact h ▸ hδ2
      · exact K.lt_trans h hδ2
    have hlt2 : K.lt (ht β) (ht γ) := by
      rw [hhtγ]
      rcases hm2 with h | h
      · exact h ▸ hδ2
      · exact K.lt_trans h hδ2
    have hα_lt_β1 : T.tlt α β₁ := by
      rcases hBchain α β₁ hBα hBβ1 with rfl | h | h
      · exact False.elim (K.lt_irrefl _ (hhtβ1 ▸ hδ1))
      · exact h
      · exact False.elim (lt_asymm K (hhtβ1 ▸ hδ1) h.1)
    have hα_lt_β : T.tlt α β := by
      rcases hBchain α β hBα hBβ with rfl | h | h
      · exact False.elim (K.lt_irrefl _ hlt)
      · exact h
      · exact False.elim (lt_asymm K hlt h.1)
    have hβ1_lt_γ : T.tlt β₁ γ := by
      rcases hBchain β₁ γ hBβ1 hBγ with rfl | h | h
      · exact False.elim (K.lt_irrefl _ hlt1)
      · exact h
      · exact False.elim (lt_asymm K hlt1 h.1)
    have hβ_lt_γ : T.tlt β γ := by
      rcases hBchain β γ hBβ hBγ with rfl | h | h
      · exact False.elim (K.lt_irrefl _ hlt2)
      · exact h
      · exact False.elim (lt_asymm K hlt2 h.1)
    -- From hβ1_lt_γ: step γ (ht β₁) = some β₁, so c α β₁ = c α γ!
    rcases (hstep_some γ (ht β₁) β₁ hβ1_lt_γ.2).2 (ht α) (hhtβ1.symm ▸ hδ1) with ⟨α', hγα', _, hc1⟩
    have hα_eq1 : α' = α := Option.some.inj (hγα'.symm.trans (T.tlt_trans hα_lt_β1 hβ1_lt_γ).2)
    rw [hα_eq1] at hc1
    -- From hβ_lt_γ: step γ (ht β) = some β, so c α β = c α γ!
    rcases (hstep_some γ (ht β) β hβ_lt_γ.2).2 (ht α) hlt with ⟨α'', hγα'', _, hc2⟩
    have hα_eq2 : α'' = α := Option.some.inj (hγα''.symm.trans (T.tlt_trans hα_lt_β hβ_lt_γ).2)
    rw [hα_eq2] at hc2
    exact hc2.trans hc1.symm
  -- Also note: along B, α < β in K.Idx ↔ ht α < ht β!
  have hB_order : ∀ α β, B α → B β → K.lt α β → K.lt (ht α) (ht β) := by
    intro α β hBα hBβ hαβ
    rcases hBchain α β hBα hBβ with rfl | h | h
    · exact False.elim (K.lt_irrefl _ hαβ)
    · exact h.1
    · exact False.elim (lt_asymm K hαβ (hstep_some α (ht β) β h.2).1)
  -- B is unbounded in K.Idx (since ht maps B onto K.Idx, and ht α ≤ α? Wait:
  -- if B were bounded by δ, then `ht : { α // B α } → K.Idx` would be surjective from a subset of `{ α // α < δ }`!)
  have hB_unb : IsUnbounded K B := by
    intro δ
    apply Classical.byContradiction; intro hnone
    let f : K.Idx → { α : K.Idx // K.lt α δ } := fun ε =>
      let α := Classical.choose (hBlev ε)
      have hBα := (Classical.choose_spec (hBlev ε)).1
      ⟨α, by
        rcases K.lt_trichotomy α δ with hlt | rfl | hgt
        · exact hlt
        · -- Pick ε' > ε in B; its node α' > α = δ!
          rcases hNoMax ε with ⟨ε', hε'⟩
          rcases hBlev ε' with ⟨α', hBα', hhtα'⟩
          have hhtα : ht α = ε := (Classical.choose_spec (hBlev ε)).2
          change ht α' = ε' at hhtα'
          have hα_lt_α' : K.lt α α' := by
            have htlt : T.tlt α α' := by
              rcases hBchain α α' hBα hBα' with rfl | h | h
              · exact False.elim (K.lt_irrefl _ (by rw [← hhtα, ← hhtα'] at hε'; exact hε'))
              · exact h
              · exact False.elim (lt_asymm K (by rw [hhtα, hhtα']; exact hε') h.1)
            exact (hstep_some α' (ht α) α htlt.2).1
          exact False.elim (hnone ⟨α', hBα', hα_lt_α'⟩)
        · exact False.elim (hnone ⟨α, hBα, hgt⟩)⟩
    apply K.no_inj_below δ
    refine ⟨f, fun ε₁ ε₂ hEq => ?_⟩
    have h1 : Classical.choose (hBlev ε₁) = Classical.choose (hBlev ε₂) := congrArg Subtype.val hEq
    rw [← (Classical.choose_spec (hBlev ε₁)).2, ← (Classical.choose_spec (hBlev ε₂)).2, h1]
  -- Split B into B_true and B_false; one of them is unbounded!
  let Bt (α : K.Idx) : Prop := ∃ h : B α, Classical.choose (hB_color α h) = true
  let Bf (α : K.Idx) : Prop := ∃ h : B α, Classical.choose (hB_color α h) = false
  by_cases hBt : IsUnbounded K Bt
  · refine ⟨Bt, hBt, true, fun α β ⟨hBα, hct⟩ ⟨hBβ, _⟩ hαβ => ?_⟩
    exact (Classical.choose_spec (hB_color α hBα) β hBβ (hB_order α β hBα hBβ hαβ)).trans hct
  · have hBf : IsUnbounded K Bf := by
      intro δ
      have hbound : ∃ δ₀, ∀ α, Bt α → ¬ K.lt δ₀ α := by
        apply Classical.byContradiction; intro h
        apply hBt
        intro δ₀
        apply Classical.byContradiction; intro h'
        exact h ⟨δ₀, fun α hα hlt => h' ⟨α, hα, hlt⟩⟩
      rcases hbound with ⟨δ₀, hδ0⟩
      rcases lt_max K δ δ₀ with ⟨m, hδm, hδ0m⟩
      rcases hB_unb m with ⟨α, hBα, hmα⟩
      have hδα : K.lt δ α := match hδm with | Or.inl rfl => hmα | Or.inr h => K.lt_trans h hmα
      have hδ0α : K.lt δ₀ α := match hδ0m with | Or.inl rfl => hmα | Or.inr h => K.lt_trans h hmα
      cases hcol : Classical.choose (hB_color α hBα)
      · exact ⟨α, ⟨hBα, hcol⟩, hδα⟩
      · exact False.elim (hδ0 α ⟨hBα, hcol⟩ hδ0α)
    refine ⟨Bf, hBf, false, fun α β ⟨hBα, hcf⟩ ⟨hBβ, _⟩ hαβ => ?_⟩
    exact (Classical.choose_spec (hB_color α hBα) β hBβ (hB_order α β hBα hBβ hαβ)).trans hcf

private lemma part2 (K : CardinalOrder) (hInacc : IsInaccessible K) :
    IsWeaklyCompact K ↔ HasTreeProperty K :=
  ⟨fun hWC => partition_imp_treeProperty K hInacc hWC.2,
   fun hTP => ⟨hInacc, treeProperty_imp_partition K hInacc hTP⟩⟩

private lemma part2b (K : CardinalOrder) (hWC : IsWeaklyCompact K) : NoSouslinTrees K :=
  part1b K ((part2 K hWC.1).mp hWC)

/-! ### Section 4: Part 3 — Exact Aronszajn–Souslin Characterization -/

private lemma part3 (K : CardinalOrder) (hInacc : IsInaccessible K) :
    (¬ IsWeaklyCompact K ∧ NoSouslinTrees K) ↔
      ((∃ T : KTree K, IsAronszajnTree K T) ∧ NoSouslinTrees K) := by
  rw [part2 K hInacc]
  constructor
  · rintro ⟨hnTP, hNS⟩
    refine ⟨?_, hNS⟩
    apply Classical.byContradiction; intro hnoA
    apply hnTP
    intro T hKT
    apply Classical.byContradiction; intro hnoB
    exact hnoA ⟨T, hKT, hnoB⟩
  · rintro ⟨⟨T, hKT, hnoB⟩, hNS⟩
    exact ⟨fun hTP => hnoB (hTP T hKT), hNS⟩

/-! ### Section 5: Part 4 — Jensen–Kunen Ineffability Theorem -/

private lemma club_above {K : CardinalOrder} (hNoMax : NoMax K) (α : K.Idx) :
    IsClub K (fun β => K.lt α β) := by
  refine ⟨fun γ => ?_, fun β hne hlim => ?_⟩
  · rcases lt_max K α γ with ⟨m, hαm, hγm⟩
    rcases hNoMax m with ⟨β, hmβ⟩
    exact ⟨β, match hαm with | Or.inl rfl => hmβ | Or.inr h => K.lt_trans h hmβ,
              match hγm with | Or.inl rfl => hmβ | Or.inr h => K.lt_trans h hmβ⟩
  · rcases K.lt_trichotomy α β with hlt | rfl | hgt
    · exact hlt
    · exfalso
      rcases hne with ⟨γ, hγα⟩
      rcases hlim γ hγα with ⟨δ, hαδ, _, hδα⟩
      exact lt_asymm K hαδ hδα
    · exfalso
      rcases hne with ⟨γ, hγβ⟩
      rcases hlim γ hγβ with ⟨δ, hαδ, _, hδβ⟩
      exact lt_asymm K (K.lt_trans hgt hαδ) hδβ

private lemma stationary_unbounded {K : CardinalOrder} (hNoMax : NoMax K)
    {S : K.Idx → Prop} (hS : IsStationary K S) : IsUnbounded K S := by
  intro α
  rcases hS (fun β => K.lt α β) (club_above hNoMax α) with ⟨β, hSβ, hαβ⟩
  exact ⟨β, hSβ, hαβ⟩

private lemma club_inter {K : CardinalOrder} (hUnc : IsUncountable K)
    {C₁ C₂ : K.Idx → Prop} (h1 : IsClub K C₁) (h2 : IsClub K C₂) :
    IsClub K (fun α => C₁ α ∧ C₂ α) := by
  refine ⟨fun α => ?_, fun α hne hlim => ⟨h1.2 α hne (fun γ hγ => by
    rcases hlim γ hγ with ⟨δ, ⟨hC1, _⟩, h1', h2'⟩; exact ⟨δ, hC1, h1', h2'⟩),
    h2.2 α hne (fun γ hγ => by
    rcases hlim γ hγ with ⟨δ, ⟨_, hC2⟩, h1', h2'⟩; exact ⟨δ, hC2, h1', h2'⟩)⟩⟩
  -- Build an alternating increasing ω-sequence in C₁ and C₂ above α!
  let seq : Nat → K.Idx := Nat.rec
    (Classical.choose (h1.1 α))
    (fun n prev =>
      if n % 2 = 0 then Classical.choose (h2.1 prev) else Classical.choose (h1.1 prev))
  have hseq_mono : ∀ n, K.lt (seq n) (seq (n + 1)) := by
    intro n
    dsimp only [seq]
    split
    · exact (Classical.choose_spec (h2.1 (seq n))).2
    · exact (Classical.choose_spec (h1.1 (seq n))).2
  have hseq_lt : ∀ m n, m < n → K.lt (seq m) (seq n) := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases h : m = k
      · subst h; exact hseq_mono m
      · exact K.lt_trans (ih (by omega)) (hseq_mono k)
  have hseq_gt_α : ∀ n, K.lt α (seq n) := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (h1.1 α)).2
    | succ k => exact K.lt_trans (Classical.choose_spec (h1.1 α)).2 (hseq_lt 0 (k + 1) (Nat.zero_lt_succ k))
  have hseq_C1 : ∀ n, C₁ (seq (2 * n)) := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (h1.1 α)).1
    | succ k =>
      have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
      change C₁ (if (2 * k + 1) % 2 = 0 then _ else Classical.choose (h1.1 (seq (2 * k + 1))))
      rw [if_neg hodd]
      exact (Classical.choose_spec (h1.1 (seq (2 * k + 1)))).1
  have hseq_C2 : ∀ n, C₂ (seq (2 * n + 1)) := by
    intro n
    have heven : (2 * n) % 2 = 0 := by omega
    change C₂ (if (2 * n) % 2 = 0 then Classical.choose (h2.1 (seq (2 * n))) else _)
    rw [if_pos heven]
    exact (Classical.choose_spec (h2.1 (seq (2 * n)))).1
  -- Take the least strict upper bound β of `seq`!
  rcases exists_min K (hUnc.2 seq) with ⟨β, hβ_ub, hβ_min⟩
  have hαβ : K.lt α β := K.lt_trans (hseq_gt_α 0) (hβ_ub 0)
  have hlim1 : ∀ γ, K.lt γ β → ∃ δ, C₁ δ ∧ K.lt γ δ ∧ K.lt δ β := by
    intro γ hγβ
    have hnotub : ∃ n, ¬ K.lt (seq n) γ := by
      apply Classical.byContradiction; intro hall
      rcases hβ_min γ (fun n => by apply Classical.byContradiction; intro h; exact hall ⟨n, h⟩) with rfl | hlt
      · exact K.lt_irrefl _ hγβ
      · exact lt_asymm K hγβ hlt
    rcases hnotub with ⟨n, hn⟩
    have hγ_lt : K.lt γ (seq (2 * (n + 1))) := by
      have h1' : K.lt (seq n) (seq (2 * (n + 1))) := hseq_lt n (2 * (n + 1)) (by omega)
      rcases K.lt_trichotomy (seq n) γ with hlt | rfl | hgt
      · exact False.elim (hn hlt)
      · exact h1'
      · exact K.lt_trans hgt h1'
    exact ⟨seq (2 * (n + 1)), hseq_C1 (n + 1), hγ_lt, hβ_ub (2 * (n + 1))⟩
  have hlim2 : ∀ γ, K.lt γ β → ∃ δ, C₂ δ ∧ K.lt γ δ ∧ K.lt δ β := by
    intro γ hγβ
    have hnotub : ∃ n, ¬ K.lt (seq n) γ := by
      apply Classical.byContradiction; intro hall
      rcases hβ_min γ (fun n => by apply Classical.byContradiction; intro h; exact hall ⟨n, h⟩) with rfl | hlt
      · exact K.lt_irrefl _ hγβ
      · exact lt_asymm K hγβ hlt
    rcases hnotub with ⟨n, hn⟩
    have hγ_lt : K.lt γ (seq (2 * n + 1)) := by
      have h1' : K.lt (seq n) (seq (2 * n + 1)) := hseq_lt n (2 * n + 1) (by omega)
      rcases K.lt_trichotomy (seq n) γ with hlt | rfl | hgt
      · exact False.elim (hn hlt)
      · exact h1'
      · exact K.lt_trans hgt h1'
    exact ⟨seq (2 * n + 1), hseq_C2 n, hγ_lt, hβ_ub (2 * n + 1)⟩
  exact ⟨β, ⟨h1.2 β ⟨α, hαβ⟩ hlim1, h2.2 β ⟨α, hαβ⟩ hlim2⟩, hαβ⟩

private lemma club_lim_points {K : CardinalOrder} (hUnc : IsUncountable K)
    {C : K.Idx → Prop} (hC : IsClub K C) :
    IsClub K (fun α => (∃ γ, K.lt γ α) ∧ ∀ γ, K.lt γ α → ∃ δ, C δ ∧ K.lt γ δ ∧ K.lt δ α) := by
  refine ⟨fun α => ?_, fun α hne hlim => ⟨hne, fun γ hγ => ?_⟩⟩
  · -- Build strictly increasing ω-sequence in C above α, take its least upper bound β!
    let seq : Nat → K.Idx := Nat.rec
      (Classical.choose (hC.1 α))
      (fun _ prev => Classical.choose (hC.1 prev))
    have hseq_mono : ∀ n, K.lt (seq n) (seq (n + 1)) :=
      fun n => (Classical.choose_spec (hC.1 (seq n))).2
    have hseq_lt : ∀ m n, m < n → K.lt (seq m) (seq n) := by
      intro m n hmn
      induction n with
      | zero => omega
      | succ k ih =>
        by_cases h : m = k
        · subst h; exact hseq_mono m
        · exact K.lt_trans (ih (by omega)) (hseq_mono k)
    have hseq_C : ∀ n, C (seq n) := fun n => by
      cases n with
      | zero => exact (Classical.choose_spec (hC.1 α)).1
      | succ k => exact (Classical.choose_spec (hC.1 (seq k))).1
    rcases exists_min K (hUnc.2 seq) with ⟨β, hβ_ub, hβ_min⟩
    have hαβ : K.lt α β := K.lt_trans (Classical.choose_spec (hC.1 α)).2 (hβ_ub 0)
    refine ⟨β, ⟨⟨α, hαβ⟩, fun γ hγβ => ?_⟩, hαβ⟩
    have hnotub : ∃ n, ¬ K.lt (seq n) γ := by
      apply Classical.byContradiction; intro hall
      rcases hβ_min γ (fun n => by apply Classical.byContradiction; intro h; exact hall ⟨n, h⟩) with rfl | hlt
      · exact K.lt_irrefl _ hγβ
      · exact lt_asymm K hγβ hlt
    rcases hnotub with ⟨n, hn⟩
    have hγ_lt : K.lt γ (seq (n + 1)) := by
      rcases K.lt_trichotomy (seq n) γ with hlt | rfl | hgt
      · exact False.elim (hn hlt)
      · exact hseq_mono n
      · exact K.lt_trans hgt (hseq_mono n)
    exact ⟨seq (n + 1), hseq_C (n + 1), hγ_lt, hβ_ub (n + 1)⟩
  · rcases hlim γ hγ with ⟨δ, hδ_lim, hγδ, hδα⟩
    rcases hδ_lim.2 γ hγδ with ⟨ε, hCε, hγε, hεδ⟩
    exact ⟨ε, hCε, hγε, K.lt_trans hεδ hδα⟩

private lemma ineffable_imp_partition (K : CardinalOrder) (hNoMax : NoMax K)
    (hIneff : IsIneffablePair K) : HasPartitionProp K := by
  intro c
  let A : (α : K.Idx) → { γ : K.Idx // K.lt γ α } → Prop := fun α ⟨γ, _⟩ => c γ α = true
  let B : (α : K.Idx) → { γ : K.Idx // K.lt γ α } → Prop := fun _ _ => False
  rcases hIneff A B with ⟨X, _, hStat⟩
  let S : K.Idx → Prop := fun α => ∀ (γ : K.Idx) (hγ : K.lt γ α), X γ ↔ c γ α = true
  have hS_stat : IsStationary K S := fun C hC => by
    rcases hStat C hC with ⟨α, hα, hCα⟩
    exact ⟨α, hα.1, hCα⟩
  have hS_unb : IsUnbounded K S := stationary_unbounded hNoMax hS_stat
  let H1 : K.Idx → Prop := fun α => S α ∧ X α
  let H2 : K.Idx → Prop := fun α => S α ∧ ¬ X α
  by_cases h1 : IsUnbounded K H1
  · exact ⟨H1, h1, true, fun α β ⟨_, hXα⟩ ⟨hSβ, _⟩ hαβ => (hSβ α hαβ).mp hXα⟩
  · have h2 : IsUnbounded K H2 := by
      intro δ
      have hbound : ∃ δ₀, ∀ α, H1 α → ¬ K.lt δ₀ α := by
        apply Classical.byContradiction; intro h
        apply h1
        intro δ₀
        apply Classical.byContradiction; intro h'
        exact h ⟨δ₀, fun α hα hlt => h' ⟨α, hα, hlt⟩⟩
      rcases hbound with ⟨δ₀, hδ0⟩
      rcases lt_max K δ δ₀ with ⟨m, hδm, hδ0m⟩
      rcases hS_unb m with ⟨α, hSα, hmα⟩
      have hδα : K.lt δ α := match hδm with | Or.inl rfl => hmα | Or.inr h => K.lt_trans h hmα
      have hδ0α : K.lt δ₀ α := match hδ0m with | Or.inl rfl => hmα | Or.inr h => K.lt_trans h hmα
      exact ⟨α, ⟨hSα, fun hXα => hδ0 α ⟨hSα, hXα⟩ hδ0α⟩, hδα⟩
    refine ⟨H2, h2, false, fun α β ⟨_, hXα⟩ ⟨hSβ, _⟩ hαβ => ?_⟩
    cases hc : c α β
    · rfl
    · exact False.elim (hXα ((hSβ α hαβ).mpr hc))

private lemma ineffable_imp_diamond (K : CardinalOrder) (hUnc : IsUncountable K)
    (hNoMax : NoMax K) (hIneff : IsIneffablePair K) : HasDiamond K := by
  -- Define by WF recursion on α : K.Idx a pair (A α, B α) of subsets of { γ // γ < α }:
  -- If there exists (X, C) on { γ // γ < α } such that C is closed & unbounded in α
  -- and ∀ δ < α, C δ → ¬ (∀ γ < δ, X γ ↔ A δ γ), pick such a pair; else (False, False).
  let pairRec : (α : K.Idx) →
      ({ γ : K.Idx // K.lt γ α } → Prop) × ({ γ : K.Idx // K.lt γ α } → Prop) :=
    K.wf.fix (fun α rec =>
      let Good (X C : { γ : K.Idx // K.lt γ α } → Prop) : Prop :=
        (∃ γ, K.lt γ α) ∧
        (∀ (γ : K.Idx) (hγ : K.lt γ α), ∃ (δ : K.Idx) (hδ : K.lt δ α), C ⟨δ, hδ⟩ ∧ K.lt γ δ) ∧
        (∀ (δ : K.Idx) (hδ : K.lt δ α),
          (∃ γ, K.lt γ δ) →
          (∀ (γ : K.Idx) (hγ : K.lt γ δ), ∃ (ε : K.Idx) (hε : K.lt ε δ),
            C ⟨ε, K.lt_trans hε hδ⟩ ∧ K.lt γ ε) →
          C ⟨δ, hδ⟩) ∧
        (∀ (δ : K.Idx) (hδ : K.lt δ α), C ⟨δ, hδ⟩ →
          ¬ ∀ (γ : K.Idx) (hγ : K.lt γ δ), X ⟨γ, K.lt_trans hγ hδ⟩ ↔ (rec δ hδ).1 ⟨γ, hγ⟩)
      @dite _ (∃ p : ({ γ : K.Idx // K.lt γ α } → Prop) × ({ γ : K.Idx // K.lt γ α } → Prop),
          Good p.1 p.2) (Classical.propDecidable _)
        (fun h => Classical.choose h)
        (fun _ => (fun _ => False, fun _ => False)))
  let D : (α : K.Idx) → { γ : K.Idx // K.lt γ α } → Prop := fun α => (pairRec α).1
  let B : (α : K.Idx) → { γ : K.Idx // K.lt γ α } → Prop := fun α => (pairRec α).2
  refine ⟨D, ?_⟩
  apply Classical.byContradiction; intro hnotD
  -- There exists X₀ and a club C₀ such that ∀ δ, C₀ δ → ¬ (∀ γ < δ, X₀ γ ↔ D δ γ)
  have hex : ∃ (X₀ C₀ : K.Idx → Prop), IsClub K C₀ ∧
      ∀ δ, C₀ δ → ¬ ∀ (γ : K.Idx) (hγ : K.lt γ δ), X₀ γ ↔ D δ ⟨γ, hγ⟩ := by
    apply Classical.byContradiction; intro h
    apply hnotD
    intro X₀ C₀ hC₀
    apply Classical.byContradiction; intro hnone
    exact h ⟨X₀, C₀, hC₀, fun δ hC0δ hguess => hnone ⟨δ, hguess, hC0δ⟩⟩
  rcases hex with ⟨X₀, C₀, hC₀, hmiss⟩
  -- Apply IsIneffablePair K to (D, B)!
  rcases hIneff D B with ⟨X, Y, hStat⟩
  let S : K.Idx → Prop := fun α =>
    (∀ (γ : K.Idx) (hγ : K.lt γ α), X γ ↔ D α ⟨γ, hγ⟩) ∧
    (∀ (γ : K.Idx) (hγ : K.lt γ α), Y γ ↔ B α ⟨γ, hγ⟩)
  -- Consider the club C₁ of limit points of C₀
  let C₁ : K.Idx → Prop := fun α =>
    (∃ γ, K.lt γ α) ∧ ∀ γ, K.lt γ α → ∃ δ, C₀ δ ∧ K.lt γ δ ∧ K.lt δ α
  have hC₁ : IsClub K C₁ := club_lim_points hUnc hC₀
  -- At every α ∈ C₁, (X₀ ∩ α, C₀ ∩ α) is Good, so (D α, B α) is Good!
  have hGood_at : ∀ α, C₁ α →
      (∀ (γ : K.Idx) (hγ : K.lt γ α), ∃ (δ : K.Idx) (hδ : K.lt δ α), B α ⟨δ, hδ⟩ ∧ K.lt γ δ) ∧
      (∀ (δ : K.Idx) (hδ : K.lt δ α),
        (∃ γ, K.lt γ δ) →
        (∀ (γ : K.Idx) (hγ : K.lt γ δ), ∃ (ε : K.Idx) (hε : K.lt ε δ),
          B α ⟨ε, K.lt_trans hε hδ⟩ ∧ K.lt γ ε) →
        B α ⟨δ, hδ⟩) ∧
      (∀ (δ : K.Idx) (hδ : K.lt δ α), B α ⟨δ, hδ⟩ →
        ¬ ∀ (γ : K.Idx) (hγ : K.lt γ δ), D α ⟨γ, K.lt_trans hγ hδ⟩ ↔ D δ ⟨γ, hγ⟩) := by
    intro α hC1α
    have hX0C0_good : ∃ p : ({ γ : K.Idx // K.lt γ α } → Prop) × ({ γ : K.Idx // K.lt γ α } → Prop),
        (∃ γ, K.lt γ α) ∧
        (∀ (γ : K.Idx) (hγ : K.lt γ α), ∃ (δ : K.Idx) (hδ : K.lt δ α), p.2 ⟨δ, hδ⟩ ∧ K.lt γ δ) ∧
        (∀ (δ : K.Idx) (hδ : K.lt δ α),
          (∃ γ, K.lt γ δ) →
          (∀ (γ : K.Idx) (hγ : K.lt γ δ), ∃ (ε : K.Idx) (hε : K.lt ε δ),
            p.2 ⟨ε, K.lt_trans hε hδ⟩ ∧ K.lt γ ε) →
          p.2 ⟨δ, hδ⟩) ∧
        (∀ (δ : K.Idx) (hδ : K.lt δ α), p.2 ⟨δ, hδ⟩ →
          ¬ ∀ (γ : K.Idx) (hγ : K.lt γ δ), p.1 ⟨γ, K.lt_trans hγ hδ⟩ ↔ D δ ⟨γ, hγ⟩) := by
      refine ⟨(fun γ => X₀ γ.val, fun γ => C₀ γ.val), hC1α.1, ?_, ?_, ?_⟩
      · intro γ hγ
        rcases hC1α.2 γ hγ with ⟨δ, hC0δ, hγδ, hδα⟩
        exact ⟨δ, hδα, hC0δ, hγδ⟩
      · intro δ hδ hne hlim
        exact hC₀.2 δ hne (fun γ hγ => by
          rcases hlim γ hγ with ⟨ε, hε, hC0ε, hγε⟩
          exact ⟨ε, hC0ε, hγε, hε⟩)
      · intro δ _ hC0δ
        exact hmiss δ hC0δ
    have hpr : pairRec α = Classical.choose hX0C0_good := by
      dsimp only [pairRec]
      rw [K.wf.fix_eq]
      exact dif_pos hX0C0_good
    have hspec := Classical.choose_spec hX0C0_good
    simpa only [D, B, hpr] using hspec.2
  -- Now show Y is a club in K!
  have hY_club : IsClub K Y := by
    refine ⟨fun γ => ?_, fun δ hne hlim => ?_⟩
    · -- Unbounded: pick α ∈ S ∩ C₁ with γ < α
      have hC_above : IsClub K (fun α => C₁ α ∧ K.lt γ α) :=
        club_inter hUnc hC₁ (club_above hNoMax γ)
      rcases hStat _ hC_above with ⟨α, hSα, hC1α, hγα⟩
      rcases (hGood_at α hC1α).1 γ hγα with ⟨δ, hδα, hBδ, hγδ⟩
      exact ⟨δ, (hSα.2 δ hδα).mpr hBδ, hγδ⟩
    · -- Closed: pick α ∈ S ∩ C₁ with δ < α
      have hC_above : IsClub K (fun α => C₁ α ∧ K.lt δ α) :=
        club_inter hUnc hC₁ (club_above hNoMax δ)
      rcases hStat _ hC_above with ⟨α, hSα, hC1α, hδα⟩
      have hBδ : B α ⟨δ, hδα⟩ := (hGood_at α hC1α).2.1 δ hδα hne (fun γ hγ => by
        rcases hlim γ hγ with ⟨ε, hYε, hγε, hεδ⟩
        exact ⟨ε, hεδ, (hSα.2 ε (K.lt_trans hεδ hδα)).mp hYε, hγε⟩)
      exact (hSα.2 δ hδα).mpr hBδ
  -- Now pick δ ∈ S ∩ Y, and pick α ∈ S ∩ C₁ with δ < α!
  rcases hStat Y hY_club with ⟨δ, hSδ, hYδ⟩
  have hC_above : IsClub K (fun α => C₁ α ∧ K.lt δ α) :=
    club_inter hUnc hC₁ (club_above hNoMax δ)
  rcases hStat _ hC_above with ⟨α, hSα, hC1α, hδα⟩
  -- Since Y δ and α ∈ S, B α δ holds, so ¬ (∀ γ < δ, D α γ ↔ D δ γ).
  -- But since α ∈ S and δ ∈ S, for all γ < δ, D α γ ↔ X γ ↔ D δ γ! Contradiction!
  apply (hGood_at α hC1α).2.2 δ hδα ((hSα.2 δ hδα).mp hYδ)
  intro γ hγδ
  exact (hSα.1 γ (K.lt_trans hγδ hδα)).symm.trans (hSδ.1 γ hγδ)

private lemma part4 (K : CardinalOrder) (hUnc : IsUncountable K) (hInacc : IsInaccessible K)
    (hIneff : IsIneffablePair K) :
    IsWeaklyCompact K ∧ HasTreeProperty K ∧ NoSouslinTrees K ∧ HasDiamond K := by
  have hPart : HasPartitionProp K := ineffable_imp_partition K hInacc.1 hIneff
  have hWC : IsWeaklyCompact K := ⟨hInacc, hPart⟩
  have hTP : HasTreeProperty K := (part2 K hInacc).mp hWC
  have hNS : NoSouslinTrees K := part1b K hTP
  have hDiam : HasDiamond K := ineffable_imp_diamond K hUnc hInacc.1 hIneff
  exact ⟨hWC, hTP, hNS, hDiam⟩

/-! ### Section 6: Part 5 — Concrete witness at `natCardinal` -/

private lemma natCardinal_inaccessible : IsInaccessible natCardinal := by
  refine ⟨fun (n : Nat) => ⟨n + 1, show n < n + 1 from Nat.lt_succ_self n⟩, ?_, ?_⟩
  · -- IsRegular natCardinal
    intro (β : Nat) f
    have aux : ∀ (m : Nat) (g : { γ : Nat // γ < m } → Nat), ∃ δ : Nat, ∀ γ (hγ : γ < m), g ⟨γ, hγ⟩ < δ := by
      intro m
      induction m with
      | zero => intro g; exact ⟨0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
      | succ k ih =>
        intro g
        rcases ih (fun ⟨γ, hγ⟩ => g ⟨γ, Nat.lt_succ_of_lt hγ⟩) with ⟨δ, hδ⟩
        let M := max δ (g ⟨k, Nat.lt_succ_self k⟩ + 1)
        refine ⟨M, fun γ hγ => ?_⟩
        by_cases h : γ < k
        · exact Nat.lt_of_lt_of_le (hδ γ h) (Nat.le_max_left _ _)
        · have heq : γ = k := by omega
          subst heq
          exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    exact aux β f
  · -- IsStrongLimit natCardinal: binary encoding of subsets of {0, ..., α-1} into {0, ..., 2^α - 1}
    intro (α : Nat)
    have aux : ∀ m : Nat, ∃ e : ({ γ : Nat // γ < m } → Prop) → { δ : Nat // δ < 2 ^ m },
        Function.Injective e := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun _ => ⟨0, by decide⟩, fun f g _ => ?_⟩
        funext ⟨γ, hγ⟩; exact False.elim (Nat.not_lt_zero _ hγ)
      | succ k ih =>
        rcases ih with ⟨e, he⟩
        let e' : ({ γ : Nat // γ < k + 1 } → Prop) → { δ : Nat // δ < 2 ^ (k + 1) } := fun f =>
          let rest := (e (fun ⟨γ, hγ⟩ => f ⟨γ, Nat.lt_succ_of_lt hγ⟩)).val
          let bit := if @decide (f ⟨k, Nat.lt_succ_self k⟩) (Classical.propDecidable _) then 1 else 0
          ⟨2 * rest + bit, by
            have hr := (e (fun ⟨γ, hγ⟩ => f ⟨γ, Nat.lt_succ_of_lt hγ⟩)).property
            have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
            have hbit : bit ≤ 1 := by dsimp only [bit]; split <;> omega
            omega⟩
        refine ⟨e', fun f g hEq => ?_⟩
        have hval : (e' f).val = (e' g).val := congrArg Subtype.val hEq
        dsimp only [e'] at hval
        have hbit_eq : (if @decide (f ⟨k, Nat.lt_succ_self k⟩) (Classical.propDecidable _) then 1 else 0) =
            (if @decide (g ⟨k, Nat.lt_succ_self k⟩) (Classical.propDecidable _) then 1 else 0) := by
          by_cases hf : f ⟨k, Nat.lt_succ_self k⟩ <;> by_cases hg : g ⟨k, Nat.lt_succ_self k⟩ <;> simp_all <;> omega
        have hrest_eq : (e (fun ⟨γ, hγ⟩ => f ⟨γ, Nat.lt_succ_of_lt hγ⟩)).val =
            (e (fun ⟨γ, hγ⟩ => g ⟨γ, Nat.lt_succ_of_lt hγ⟩)).val := by
          have hval' : 2 * (e (fun ⟨γ, hγ⟩ => f ⟨γ, Nat.lt_succ_of_lt hγ⟩)).val +
              (if @decide (f ⟨k, Nat.lt_succ_self k⟩) (Classical.propDecidable _) then 1 else 0) =
              2 * (e (fun ⟨γ, hγ⟩ => g ⟨γ, Nat.lt_succ_of_lt hγ⟩)).val +
              (if @decide (g ⟨k, Nat.lt_succ_self k⟩) (Classical.propDecidable _) then 1 else 0) := hval
          rw [hbit_eq] at hval'; omega
        have hrest := he (Subtype.ext hrest_eq)
        funext ⟨γ, hγ⟩
        by_cases h : γ < k
        · exact congrFun hrest ⟨γ, h⟩
        · have heq : γ = k := by omega
          subst heq
          by_cases hf : f ⟨γ, hγ⟩ <;> by_cases hg : g ⟨γ, hγ⟩ <;> simp_all
    rcases aux α with ⟨e, he⟩
    exact ⟨(2 ^ α : Nat), e, he⟩

private lemma natCardinal_treeProperty : HasTreeProperty natCardinal := by
  intro T hKT
  -- König's lemma: a node x is "good" if it has a descendant at every level n > level x
  let Good (x : T.Node) : Prop := ∀ n : Nat, natCardinal.lt (T.level x) n → ∃ y : T.Node, T.tlt x y ∧ T.level y = n
  -- Finite pigeonhole on a level: if every m > k has a node at level m with predecessor in level k,
  -- some node at level k is Good!
  have hfin_pigeon : ∀ (k : Nat) (P : T.Node → Prop),
      (∀ x, P x → T.level x = k) →
      (∀ n : Nat, k < n → ∃ x, P x ∧ ∃ y, T.tlt x y ∧ T.level y = n) →
      ∃ x, P x ∧ Good x := by
    intro k P hPk hUnb
    apply Classical.byContradiction; intro hnone
    have hbound : ∀ x, P x → ∃ m : Nat, k < m ∧ ∀ y, T.tlt x y → T.level y ≠ m := by
      intro x hPx
      apply Classical.byContradiction; intro hall
      apply hnone
      refine ⟨x, hPx, fun n hn => ?_⟩
      apply Classical.byContradiction; intro hno
      have hkn : k < n := by rw [← hPk x hPx]; exact hn
      exact hall ⟨n, hkn, fun y hxy hly => hno ⟨y, hxy, hly⟩⟩
    rcases hKT.2 k with ⟨β, e, he⟩
    let g : { γ : Nat // γ < β } → Nat := fun γ =>
      @dite _ (∃ x : { x : T.Node // T.level x = k }, e x = γ ∧ P x.val) (Classical.propDecidable _)
        (fun h => Classical.choose (hbound (Classical.choose h).val (Classical.choose_spec h).2))
        (fun _ => k + 1)
    rcases natCardinal_inaccessible.2.1 β g with ⟨(δ : Nat), hδ⟩
    let M : Nat := max δ (k + 1)
    have hkM : k < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_max_right _ _)
    rcases hUnb M hkM with ⟨x, hPx, y, hxy, hly⟩
    have hxk : T.level x = k := hPk x hPx
    have hex : ∃ x' : { x : T.Node // T.level x = k }, e x' = e ⟨x, hxk⟩ ∧ P x'.val :=
      ⟨⟨x, hxk⟩, rfl, hPx⟩
    have hch : Classical.choose hex = ⟨x, hxk⟩ := he (Classical.choose_spec hex).1
    have hm_lt : Classical.choose (hbound x hPx) < M := by
      have h1 := hδ (e ⟨x, hxk⟩).val (e ⟨x, hxk⟩).property
      simp only [g, dif_pos hex, hch] at h1
      exact Nat.lt_of_lt_of_le h1 (Nat.le_max_left _ _)
    let m := Classical.choose (hbound x hPx)
    have hkm : k < m := (Classical.choose_spec (hbound x hPx)).1
    have hm_no : ∀ z, T.tlt x z → T.level z ≠ m := (Classical.choose_spec (hbound x hPx)).2
    -- Since level x = k < m < M = level y, take the predecessor z of y at level m!
    rcases T.pred_level y m (hly.symm ▸ hm_lt) with ⟨z, hzy, hlz⟩
    have hxz : T.tlt x z := by
      rcases T.pred_linear hxy hzy with rfl | h | h
      · have hkeq : k = m := hxk.symm.trans hlz
        omega
      · exact h
      · have hlt : m < k := by
          have := T.level_mono h
          rw [hxk, hlz] at this
          exact this
        omega
    exact hm_no z hxz hlz
  -- Root at level 0 is Good
  have hroot : ∃ x₀ : T.Node, T.level x₀ = (0 : Nat) ∧ Good x₀ := by
    apply hfin_pigeon 0 (fun x => T.level x = (0 : Nat)) (fun _ h => h)
    intro n hn
    rcases hKT.1 n with ⟨y, hly⟩
    rcases T.pred_level y (0 : Nat) (hly.symm ▸ hn) with ⟨x, hxy, hlx⟩
    exact ⟨x, hlx, y, hxy, hly⟩
  -- Every Good node at level k has a Good child at level k + 1
  have hstep : ∀ x : T.Node, Good x → ∃ y : T.Node, T.tlt x y ∧ T.level y = Nat.succ (T.level x) ∧ Good y := by
    intro x hGx
    let lx : Nat := T.level x
    have hlx : T.level x = lx := rfl
    have h := hfin_pigeon (lx + 1) (fun y => T.tlt x y ∧ T.level y = (lx + 1 : Nat))
      (fun _ hy => hy.2) (fun n hn => by
        rcases hGx n (Nat.lt_trans (Nat.lt_succ_self lx) hn) with ⟨z, hxz, hlz⟩
        rcases T.pred_level z (lx + 1 : Nat) (hlz.symm ▸ hn) with ⟨y, hyz, hly⟩
        have hxy : T.tlt x y := by
          rcases T.pred_linear hxz hyz with rfl | h' | h'
          · have : lx = lx + 1 := hlx.symm.trans hly
            omega
          · exact h'
          · have hlt : lx + 1 < lx := by
              have := T.level_mono h'
              rw [hlx, hly] at this
              exact this
            omega
        exact ⟨y, ⟨hxy, hly⟩, z, hyz, hlz⟩)
    rcases h with ⟨y, ⟨hxy, hly⟩, hGy⟩
    exact ⟨y, hxy, hly, hGy⟩
  -- Build the branch recursively!
  let branch : (n : Nat) → { x : T.Node // T.level x = n ∧ Good x } :=
    Nat.rec
      ⟨Classical.choose hroot, Classical.choose_spec hroot⟩
      (fun n prev =>
        let h := hstep prev.val prev.property.2
        ⟨Classical.choose h, (Classical.choose_spec h).2.1.trans (congrArg Nat.succ prev.property.1),
         (Classical.choose_spec h).2.2⟩)
  have hbranch_step : ∀ n, T.tlt (branch n).val (branch (n + 1)).val :=
    fun n => (Classical.choose_spec (hstep (branch n).val (branch n).property.2)).1
  have hbranch_lt : ∀ m n, m < n → T.tlt (branch m).val (branch n).val := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases h : m = k
      · subst h; exact hbranch_step m
      · exact T.tlt_trans (ih (by omega)) (hbranch_step k)
  refine ⟨fun x => ∃ n, (branch n).val = x, ?_, fun n => ⟨(branch n).val, ⟨n, rfl⟩, (branch n).property.1⟩⟩
  rintro x y ⟨m, rfl⟩ ⟨n, rfl⟩
  rcases Nat.lt_trichotomy m n with hlt | rfl | hgt
  · exact Or.inr (Or.inl (hbranch_lt m n hlt))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (hbranch_lt n m hgt))

private lemma part5 :
    IsInaccessible natCardinal ∧ HasTreeProperty natCardinal ∧
      HasPartitionProp natCardinal ∧ IsWeaklyCompact natCardinal ∧
      NoSouslinTrees natCardinal := by
  have hInacc := natCardinal_inaccessible
  have hTP := natCardinal_treeProperty
  have hWC := (part2 natCardinal hInacc).mpr hTP
  have hPart := hWC.2
  have hNS := part1b natCardinal hTP
  exact ⟨hInacc, hTP, hPart, hWC, hNS⟩

end OMA.P_mo_161868

theorem OMA.solution : type_of% @OMA.S_mo_161868.main :=
  ⟨OMA.P_mo_161868.part1a, OMA.P_mo_161868.part1b, OMA.P_mo_161868.part2,
   OMA.P_mo_161868.part2b, OMA.P_mo_161868.part3, OMA.P_mo_161868.part4,
   OMA.P_mo_161868.part5⟩
