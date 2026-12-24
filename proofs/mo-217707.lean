import OMAStatements.S_mo_217707

namespace OMA.S_mo_217707

/-! ## Part 1: Hechler Forcing `ℙ` -/

private theorem hechlerLe_refl (c : HechlerCond) : HechlerLe c c :=
  ⟨fun _ _ h => h, fun _ => Nat.le_refl _, fun _ _ h1 h2 => by rw [h2] at h1; cases h1⟩

private theorem hechlerLe_trans (c₁ c₂ c₃ : HechlerCond)
    (h12 : HechlerLe c₁ c₂) (h23 : HechlerLe c₂ c₃) : HechlerLe c₁ c₃ := by
  refine ⟨fun k v h3 => h12.1 k v (h23.1 k v h3),
    fun n => Nat.le_trans (h23.2.1 n) (h12.2.1 n),
    fun k v h1 h3 => ?_⟩
  cases h2 : c₂.p k with
  | none =>
    exact Nat.lt_of_le_of_lt (h23.2.1 k) (h12.2.2 k v h1 h2)
  | some w =>
    have hw := h12.1 k w h2
    rw [h1] at hw
    cases hw
    exact h23.2.2 k v h2 h3

private def maxFnList : List HechlerCond → Nat → Nat
  | [], _ => 0
  | c :: cs, n => max (c.f n) (maxFnList cs n)

private theorem le_maxFnList (cs : List HechlerCond) (c : HechlerCond) (hc : c ∈ cs) (n : Nat) :
    c.f n ≤ maxFnList cs n := by
  induction cs with
  | nil => cases hc
  | cons d ds ih =>
    simp only [maxFnList]
    cases hc with
    | head => exact Nat.le_max_left _ _
    | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

private theorem hechler_sigma_centered (p : Nat → Option Nat) (B : Nat)
    (hFin : ∀ k, B ≤ k → p k = none) (cs : List HechlerCond)
    (hcs : ∀ c, c ∈ cs → c.p = p) :
    ∃ cStar : HechlerCond, cStar.p = p ∧ ∀ c, c ∈ cs → HechlerLe cStar c := by
  let cStar : HechlerCond := ⟨p, B, hFin, maxFnList cs⟩
  refine ⟨cStar, rfl, fun c hc => ?_⟩
  have hcp := hcs c hc
  refine ⟨fun k v h => by dsimp only [cStar]; rw [← hcp]; exact h,
    fun n => le_maxFnList cs c hc n,
    fun k v h1 h2 => by dsimp only [cStar] at h1; rw [hcp] at h2; rw [h2] at h1; cases h1⟩

private theorem domDense_dense (k : Nat) : IsDense (domDense k) := by
  intro c
  cases h : c.p k with
  | some v => exact ⟨c, hechlerLe_refl c, ⟨v, h⟩⟩
  | none =>
    let c' : HechlerCond := {
      p := fun j => if j = k then some (c.f k + 1) else c.p j
      domBound := max c.domBound (k + 1)
      hFin := fun j hj => by
        have hne : j ≠ k := by omega
        have hge : c.domBound ≤ j := by omega
        simp [hne, c.hFin j hge]
      f := c.f
    }
    refine ⟨c', ⟨?_, fun _ => Nat.le_refl _, ?_⟩, ⟨c.f k + 1, by simp [c']⟩⟩
    · intro j v hj
      simp only [c']
      by_cases hjk : j = k
      · subst hjk; rw [h] at hj; cases hj
      · simp [hjk, hj]
    · intro j v h1 h2
      simp only [c'] at h1
      by_cases hjk : j = k
      · subst hjk; simp only [if_pos rfl] at h1; cases h1; exact Nat.lt_succ_self _
      · simp only [if_neg hjk] at h1; rw [h2] at h1; cases h1

private theorem boundDense_dense (g : Nat → Nat) : IsDense (boundDense g) := by
  intro c
  let c' : HechlerCond := ⟨c.p, c.domBound, c.hFin, fun n => max (c.f n) (g n)⟩
  refine ⟨c', ⟨fun _ _ h => h, fun n => Nat.le_max_left _ _,
    fun _ _ h1 h2 => by rw [h2] at h1; cases h1⟩, fun n => Nat.le_max_right _ _⟩

private theorem hechler_generic (G : Nat → (Nat → Nat)) :
    ∃ (H : HechlerCond → Prop) (r : Nat → Nat),
      IsFilter H ∧
      (∀ k, ∃ c, H c ∧ domDense k c) ∧
      (∀ i, ∃ c, H c ∧ boundDense (G i) c) ∧
      (∀ c k v, H c → c.p k = some v → r k = v) ∧
      (∀ i, StrictlyDominates r (G i)) := by
  let c0 : HechlerCond := ⟨fun _ => none, 0, fun _ _ => rfl, fun _ => 0⟩
  let step : Nat → HechlerCond → HechlerCond := fun n c =>
    if n % 2 = 0 then
      Classical.choose (domDense_dense (n / 2) c)
    else
      Classical.choose (boundDense_dense (G (n / 2)) c)
  let seq : Nat → HechlerCond := Nat.rec c0 step
  have hstep_le : ∀ n, HechlerLe (seq (n + 1)) (seq n) := by
    intro n
    simp only [seq, step]
    by_cases h : n % 2 = 0
    · simp only [if_pos h]; exact (Classical.choose_spec (domDense_dense (n / 2) (seq n))).1
    · simp only [if_neg h]; exact (Classical.choose_spec (boundDense_dense (G (n / 2)) (seq n))).1
  have hseq_mono : ∀ m n, m ≤ n → HechlerLe (seq n) (seq m) := by
    intro m n hmn
    induction hmn with
    | refl => exact hechlerLe_refl _
    | step _ ih => exact hechlerLe_trans _ _ _ (hstep_le _) ih
  let H : HechlerCond → Prop := fun c => ∃ n, HechlerLe (seq n) c
  have hH_filter : IsFilter H := by
    refine ⟨⟨c0, 0, hechlerLe_refl c0⟩, ?_, ?_⟩
    · rintro c₁ c₂ ⟨n, hn⟩ h12
      exact ⟨n, hechlerLe_trans _ _ _ hn h12⟩
    · rintro c₁ c₂ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
      refine ⟨seq (max n₁ n₂), ⟨max n₁ n₂, hechlerLe_refl _⟩,
        hechlerLe_trans _ _ _ (hseq_mono n₁ _ (Nat.le_max_left n₁ n₂)) hn₁,
        hechlerLe_trans _ _ _ (hseq_mono n₂ _ (Nat.le_max_right n₁ n₂)) hn₂⟩
  have hdom : ∀ k, ∃ c, H c ∧ domDense k c := by
    intro k
    refine ⟨seq (2 * k + 1), ⟨2 * k + 1, hechlerLe_refl _⟩, ?_⟩
    have hev : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    have hspec := (Classical.choose_spec (domDense_dense ((2 * k) / 2) (seq (2 * k)))).2
    rw [hdiv] at hspec
    change domDense k (step (2 * k) (seq (2 * k)))
    simp only [step, if_pos hev]
    rwa [hdiv]
  have hbound : ∀ i, ∃ c, H c ∧ boundDense (G i) c := by
    intro i
    refine ⟨seq (2 * i + 2), ⟨2 * i + 2, hechlerLe_refl _⟩, ?_⟩
    have hodd : ¬ ((2 * i + 1) % 2 = 0) := by omega
    have hdiv : (2 * i + 1) / 2 = i := by omega
    have hspec := (Classical.choose_spec (boundDense_dense (G ((2 * i + 1) / 2)) (seq (2 * i + 1)))).2
    rw [hdiv] at hspec
    change boundDense (G i) (step (2 * i + 1) (seq (2 * i + 1)))
    simp only [step, if_neg hodd]
    rwa [hdiv]
  let r : Nat → Nat := fun k => Classical.choose (Classical.choose_spec (hdom k)).2
  have hr_spec : ∀ k, ∃ c, H c ∧ c.p k = some (r k) := fun k =>
    ⟨Classical.choose (hdom k), (Classical.choose_spec (hdom k)).1,
     Classical.choose_spec (Classical.choose_spec (hdom k)).2⟩
  have hagree : ∀ c k v, H c → c.p k = some v → r k = v := by
    intro c k v hc hck
    rcases hr_spec k with ⟨c', hc', hc'k⟩
    rcases hH_filter.2.2 c c' hc hc' with ⟨c₃, _, h31, h32⟩
    have h1 := h31.1 k v hck
    have h2 := h32.1 k (r k) hc'k
    rw [h1] at h2
    exact (Option.some.inj h2).symm
  have hdomG : ∀ i, StrictlyDominates r (G i) := by
    intro i
    rcases hbound i with ⟨c, hc, hcg⟩
    refine ⟨c.domBound, fun k hk => ?_⟩
    rcases hr_spec k with ⟨c', hc', hc'k⟩
    rcases hH_filter.2.2 c c' hc hc' with ⟨c₃, _, h31, h32⟩
    have h3k : c₃.p k = some (r k) := h32.1 k (r k) hc'k
    have hck : c.p k = none := c.hFin k hk
    have hlt : c.f k < r k := h31.2.2 k (r k) h3k hck
    exact Nat.lt_of_le_of_lt (hcg k) hlt
  exact ⟨H, r, hH_filter, hdom, hbound, hagree, hdomG⟩

/-! ## Part 2: Finitely-Branching Truncation `T_{r̂}` & König's Lemma -/

private theorem prefixOf_length (p : Nat → Nat) (n : Nat) : (prefixOf p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixOf, ih]

private theorem prefixOf_getElem (p : Nat → Nat) (n i v : Nat)
    (h : (prefixOf p n)[i]? = some v) : i < n ∧ v = p i := by
  induction n with
  | zero => simp [prefixOf] at h
  | succ n ih =>
    simp only [prefixOf] at h
    rw [List.getElem?_append] at h
    rw [prefixOf_length] at h
    by_cases hilt : i < n
    · simp only [if_pos hilt] at h
      rcases ih h with ⟨_, hv⟩
      exact ⟨Nat.lt_succ_of_lt hilt, hv⟩
    · simp only [if_neg hilt] at h
      cases hsub : i - n with
      | zero =>
        have hi : i = n := by omega
        subst i
        simp only [hsub, List.getElem?_cons_zero] at h
        exact ⟨Nat.lt_succ_self n, (Option.some.inj h).symm⟩
      | succ d =>
        simp only [hsub, List.getElem?_cons_succ, List.getElem?_nil] at h
        cases h

private theorem list_getElem_append_singleton (σ : List Nat) (a i v : Nat)
    (h : (σ ++ [a])[i]? = some v) :
    (i < σ.length ∧ σ[i]? = some v) ∨ (i = σ.length ∧ v = a) := by
  rw [List.getElem?_append] at h
  by_cases hilt : i < σ.length
  · simp only [if_pos hilt] at h
    exact Or.inl ⟨hilt, h⟩
  · simp only [if_neg hilt] at h
    cases hsub : i - σ.length with
    | zero =>
      have hi : i = σ.length := by omega
      simp only [hsub, List.getElem?_cons_zero] at h
      exact Or.inr ⟨hi, (Option.some.inj h).symm⟩
    | succ d =>
      simp only [hsub, List.getElem?_cons_succ, List.getElem?_nil] at h
      cases h

private theorem isTree_truncTree (T : List Nat → Prop) (b : Nat → Nat) (hT : IsTree T) :
    IsTree (truncTree T b) := by
  intro σ a ⟨h1, h2⟩
  refine ⟨hT σ a h1, fun i v hiv => ?_⟩
  apply h2 i v
  rw [List.getElem?_append]
  have hilt : i < σ.length := by
    apply Classical.byContradiction; intro hge
    rw [List.getElem?_eq_none (by omega)] at hiv
    cases hiv
  rw [if_pos hilt]; exact hiv

private theorem isTree_prefix (T : List Nat → Prop) (hT : IsTree T)
    (σ τ : List Nat) (h : T (σ ++ τ)) : T σ := by
  induction τ generalizing σ with
  | nil => simpa using h
  | cons a τ ih =>
    have h1 : T ((σ ++ [a]) ++ τ) := by simpa [List.append_assoc] using h
    exact hT σ a (ih (σ ++ [a]) h1)

private theorem konig_trunc (T : List Nat → Prop) (b : Nat → Nat) (hT : IsTree T) :
    IsIllFounded (truncTree T b) ↔ HasAllLevels (truncTree T b) := by
  constructor
  · rintro ⟨p, hp⟩ n
    exact ⟨prefixOf p n, prefixOf_length p n, hp n⟩
  · intro hall
    let T' := truncTree T b
    have hT' : IsTree T' := isTree_truncTree T b hT
    let InfExt (σ : List Nat) : Prop :=
      ∀ k : Nat, ∃ τ : List Nat, τ.length = k ∧ T' (σ ++ τ)
    have hInf_nil : InfExt [] := by
      intro k
      rcases hall k with ⟨σ, hlen, hmem⟩
      exact ⟨σ, hlen, hmem⟩
    have hInf_step : ∀ σ : List Nat, InfExt σ →
        ∃ a : Nat, a < b σ.length ∧ InfExt (σ ++ [a]) := by
      intro σ hσ
      apply Classical.byContradiction
      intro hno
      have hfin : ∀ a : Nat, a < b σ.length → ∃ k : Nat, ∀ τ : List Nat, τ.length = k → ¬ T' ((σ ++ [a]) ++ τ) := by
        intro a ha
        apply Classical.byContradiction
        intro hall'
        apply hno
        refine ⟨a, ha, fun k => Classical.byContradiction fun hne => hall' ⟨k, fun τ hlen ht => hne ⟨τ, hlen, ht⟩⟩⟩
      -- Take max k over all a < b σ.length
      have hmaxK : ∀ (m : Nat) (hm : m ≤ b σ.length),
          ∃ K : Nat, ∀ a, a < m → ∀ τ : List Nat, τ.length = K → ¬ T' ((σ ++ [a]) ++ τ) := by
        intro m
        induction m with
        | zero => intro _; exact ⟨0, fun a ha => by omega⟩
        | succ m ih =>
          intro hm
          rcases ih (by omega) with ⟨K₁, hK₁⟩
          rcases hfin m (by omega) with ⟨K₂, hK₂⟩
          refine ⟨max K₁ K₂, fun a ha τ hlen ht => ?_⟩
          by_cases ham : a = m
          · subst ham
            have hsub : T' ((σ ++ [a]) ++ τ.take K₂) := by
              have heq : (σ ++ [a]) ++ τ = ((σ ++ [a]) ++ τ.take K₂) ++ τ.drop K₂ := by
                rw [List.append_assoc (σ ++ [a]), List.take_append_drop]
              rw [heq] at ht
              exact isTree_prefix T' hT' _ _ ht
            have hlen2 : (τ.take K₂).length = K₂ := by
              rw [List.length_take]; omega
            exact hK₂ (τ.take K₂) hlen2 hsub
          · have hsub : T' ((σ ++ [a]) ++ τ.take K₁) := by
              have heq : (σ ++ [a]) ++ τ = ((σ ++ [a]) ++ τ.take K₁) ++ τ.drop K₁ := by
                rw [List.append_assoc (σ ++ [a]), List.take_append_drop]
              rw [heq] at ht
              exact isTree_prefix T' hT' _ _ ht
            have hlen1 : (τ.take K₁).length = K₁ := by
              rw [List.length_take]; omega
            exact hK₁ a (by omega) (τ.take K₁) hlen1 hsub
      rcases hmaxK (b σ.length) (Nat.le_refl _) with ⟨K, hK⟩
      rcases hσ (K + 1) with ⟨τ, hlen, ht⟩
      cases τ with
      | nil => simp at hlen
      | cons a τ' =>
        simp only [List.length_cons] at hlen
        have hlen' : τ'.length = K := by omega
        have hlt : a < b σ.length := by
          apply ht.2 σ.length a
          rw [List.getElem?_append_right (Nat.le_refl _)]
          simp
        have ht' : T' ((σ ++ [a]) ++ τ') := by simpa [List.append_assoc] using ht
        exact hK a hlt τ' hlen' ht'
    let node : Nat → { σ : List Nat // InfExt σ } :=
      Nat.rec ⟨[], hInf_nil⟩ fun _ ⟨σ, hinf⟩ =>
        let a := Classical.choose (hInf_step σ hinf)
        have ha := Classical.choose_spec (hInf_step σ hinf)
        ⟨σ ++ [a], ha.2⟩
    let p : Nat → Nat := fun n => Classical.choose (hInf_step (node n).1 (node n).2)
    have hpref : ∀ n, prefixOf p n = (node n).1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [prefixOf, ih]
        rfl
    refine ⟨p, fun n => ?_⟩
    rw [hpref n]
    rcases (node n).2 0 with ⟨τ, hlen, ht⟩
    cases τ with
    | nil => simpa using ht
    | cons _ _ => simp at hlen

private theorem tree_wf_patch_iff (T : List Nat → Prop) (r : Nat → Nat) (hT : IsTree T)
    (hdom : IsIllFounded T → ∃ p, IsPath T p ∧ StrictlyDominates r p) :
    IsWellFounded T ↔
      ∀ u : List Nat, ∃ n : Nat, ∀ σ : List Nat,
        σ.length = n → BoundedBy (patch u r) σ → ¬ T σ := by
  constructor
  · intro hwf u
    apply Classical.byContradiction
    intro hno
    have hall : HasAllLevels (truncTree T (patch u r)) := by
      intro n
      apply Classical.byContradiction
      intro hne
      apply hno
      exact ⟨n, fun σ hlen hb ht => hne ⟨σ, hlen, ht, hb⟩⟩
    rcases (konig_trunc T (patch u r) hT).mpr hall with ⟨p, hp⟩
    exact hwf ⟨p, fun n => (hp n).1⟩
  · intro hall hinf
    rcases hdom hinf with ⟨p, hp, N, hN⟩
    let u : List Nat := (List.range N).map (fun i => p i + 1)
    rcases hall u with ⟨n, hn⟩
    apply hn (prefixOf p n) (prefixOf_length p n) _ (hp n)
    intro i v hiv
    rcases prefixOf_getElem p n i v hiv with ⟨_, rfl⟩
    simp only [patch, u]
    by_cases hi : i < N
    · rw [List.getElem?_map, List.getElem?_range hi]
      exact Nat.lt_succ_self (p i)
    · have hge : N ≤ i := by omega
      have hlen : ((List.range N).map (fun i => p i + 1)).length = N := by simp
      rw [List.getElem?_eq_none (by omega)]
      exact hN i hge

/-! ## Part 3: Kleene–Brouwer Linearization Equivalence -/

private theorem kbLt_append_singleton (σ : List Nat) (a : Nat) : kbLt (σ ++ [a]) σ := by
  induction σ with
  | nil => exact trivial
  | cons x σ ih => exact Or.inr ⟨rfl, ih⟩

private theorem kb_wf_iff (T : List Nat → Prop) (hT : IsTree T) :
    IsWellFounded T ↔ WellFounded (kbLtOn T) := by
  constructor
  · intro hwf
    apply Classical.byContradiction
    intro hnw
    -- Extract an infinite descending chain σ 0 >_KB σ 1 >_KB ...
    have hdesc : ∃ f : Nat → { σ : List Nat // T σ }, ∀ k, kbLt (f (k + 1)).1 (f k).1 := by
      have hex : ∃ x : { σ : List Nat // T σ }, ¬ Acc (kbLtOn T) x := Classical.byContradiction fun h =>
        hnw (WellFounded.intro fun x => Classical.byContradiction fun hna => h ⟨x, hna⟩)
      have hstep : ∀ x : { σ : List Nat // T σ }, ¬ Acc (kbLtOn T) x →
          ∃ y : { σ : List Nat // T σ }, kbLtOn T y x ∧ ¬ Acc (kbLtOn T) y := fun x hna =>
        Classical.byContradiction fun h =>
          hna (Acc.intro x fun y hy => Classical.byContradiction fun hnay => h ⟨y, hy, hnay⟩)
      let x₀ : { x : { σ : List Nat // T σ } // ¬ Acc (kbLtOn T) x } :=
        ⟨Classical.choose hex, Classical.choose_spec hex⟩
      let seq : Nat → { x : { σ : List Nat // T σ } // ¬ Acc (kbLtOn T) x } :=
        Nat.rec x₀ fun _ prev =>
          ⟨Classical.choose (hstep prev.1 prev.2), (Classical.choose_spec (hstep prev.1 prev.2)).2⟩
      exact ⟨fun k => (seq k).1, fun k => (Classical.choose_spec (hstep (seq k).1 (seq k).2)).1⟩
    rcases hdesc with ⟨f, hf⟩
    -- Build an infinite path p through T by induction on depth n:
    -- At depth n, there is N such that for all k ≥ N, prefixOf p n is a proper prefix of (f k).1
    have hkb_prefix : ∀ (pre σ τ : List Nat), kbLt (pre ++ σ) (pre ++ τ) → kbLt σ τ := by
      intro pre
      induction pre with
      | nil => intro _ _ h; exact h
      | cons a pre ih =>
        intro σ τ h
        simp only [List.cons_append, kbLt] at h
        rcases h with hlt | ⟨_, hrest⟩
        · exact False.elim (Nat.lt_irrefl a hlt)
        · exact ih σ τ hrest
    have hkb_head_le : ∀ (a b : Nat) (σ τ : List Nat), kbLt (a :: σ) (b :: τ) → a ≤ b := by
      intro a b σ τ h
      rcases h with hlt | ⟨heq, _⟩ <;> omega
    have hstep_pref : ∀ (pre : List Nat) (N : Nat),
        (∀ k, N ≤ k → ∃ τ, (f k).1 = pre ++ τ) →
        ∃ (a : Nat) (M : Nat), N ≤ M ∧ ∀ k, M ≤ k → ∃ τ, (f k).1 = (pre ++ [a]) ++ τ := by
      intro pre N hN
      -- First, (f k).1 cannot equal pre for k > N (Wait: if (f (k+1)).1 = pre and (f k).1 = pre ++ τ, then kbLt [] τ is False!)
      have hne_nil : ∀ k, N + 1 ≤ k → ∃ a τ, (f k).1 = pre ++ (a :: τ) := by
        intro k hk
        rcases hN k (by omega) with ⟨τ, hτ⟩
        cases τ with
        | nil =>
          rcases hN (k - 1) (by omega) with ⟨τ₀, hτ₀⟩
          have hlt := hf (k - 1)
          have hkeq : k - 1 + 1 = k := by omega
          rw [hkeq, hτ, hτ₀] at hlt
          have := hkb_prefix pre [] τ₀ hlt
          exact False.elim this
        | cons a τ => exact ⟨a, τ, hτ⟩
      -- The head coordinate at k ≥ N + 1 is non-increasing, so it attains a minimum!
      let hd (k : Nat) : Nat :=
        if h : N + 1 ≤ k then Classical.choose (hne_nil k h) else 0
      have hhd_le : ∀ k, N + 1 ≤ k → hd (k + 1) ≤ hd k := by
        intro k hk
        have hk1 : N + 1 ≤ k + 1 := by omega
        simp only [hd, dif_pos hk, dif_pos hk1]
        rcases Classical.choose_spec (hne_nil k hk) with ⟨τ₁, h₁⟩
        rcases Classical.choose_spec (hne_nil (k + 1) hk1) with ⟨τ₂, h₂⟩
        have hlt := hf k
        rw [h₁, h₂] at hlt
        exact hkb_head_le _ _ _ _ (hkb_prefix pre _ _ hlt)
      -- By well-foundedness of Nat, hd attains a minimum at some M ≥ N + 1
      have hmin : ∃ M, N + 1 ≤ M ∧ ∀ k, N + 1 ≤ k → hd M ≤ hd k := by
        have haux : ∀ (v : Nat), (∃ M, N + 1 ≤ M ∧ hd M = v) →
            ∃ M, N + 1 ≤ M ∧ ∀ k, N + 1 ≤ k → hd M ≤ hd k := by
          intro v
          induction v using Nat.strongRecOn with
          | ind v ih =>
            rintro ⟨M, hM, hMv⟩
            by_cases hall : ∀ k, N + 1 ≤ k → v ≤ hd k
            · exact ⟨M, hM, fun k hk => by rw [hMv]; exact hall k hk⟩
            · have hex : ∃ k, N + 1 ≤ k ∧ hd k < v := Classical.byContradiction fun hno =>
                hall fun k hk => Classical.byContradiction fun hlt => hno ⟨k, hk, by omega⟩
              rcases hex with ⟨k, hk, hkv⟩
              exact ih (hd k) hkv ⟨k, hk, rfl⟩
        exact haux (hd (N + 1)) ⟨N + 1, Nat.le_refl _, rfl⟩
      rcases hmin with ⟨M, hM, hMmin⟩
      have hhd_mono : ∀ k₁ k₂, N + 1 ≤ k₁ → k₁ ≤ k₂ → hd k₂ ≤ hd k₁ := by
        intro k₁ k₂ hk₁ h12
        induction h12 with
        | refl => exact Nat.le_refl _
        | step hle ih => exact Nat.le_trans (hhd_le _ (Nat.le_trans hk₁ hle)) ih
      refine ⟨hd M, M, by omega, fun k hk => ?_⟩
      have hkeq : hd k = hd M := Nat.le_antisymm (hhd_mono M k hM hk) (hMmin k (by omega))
      have hk1 : N + 1 ≤ k := by omega
      rcases Classical.choose_spec (hne_nil k hk1) with ⟨τ, hτ⟩
      refine ⟨τ, ?_⟩
      have hhd_eq : Classical.choose (hne_nil k hk1) = hd M := by
        rw [← hkeq]; simp [hd, hk1]
      rw [hhd_eq] at hτ
      simpa [List.append_assoc] using hτ
    -- Recursively build (pre n, N n)
    let state : Nat → { s : List Nat × Nat // ∀ k, s.2 ≤ k → ∃ τ, (f k).1 = s.1 ++ τ } :=
      Nat.rec ⟨([], 0), fun k _ => ⟨(f k).1, rfl⟩⟩ fun _ ⟨⟨pre, N⟩, hN⟩ =>
        let a := Classical.choose (hstep_pref pre N hN)
        let M := Classical.choose (Classical.choose_spec (hstep_pref pre N hN))
        have hM := Classical.choose_spec (Classical.choose_spec (hstep_pref pre N hN))
        ⟨(pre ++ [a], M), hM.2⟩
    let p : Nat → Nat := fun n => Classical.choose (hstep_pref (state n).1.1 (state n).1.2 (state n).2)
    have hpref : ∀ n, prefixOf p n = (state n).1.1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [prefixOf, ih]
        rfl
    apply hwf
    refine ⟨p, fun n => ?_⟩
    rw [hpref n]
    rcases (state n).2 (state n).1.2 (Nat.le_refl _) with ⟨τ, hτ⟩
    have ht : T ((state n).1.1 ++ τ) := by rw [← hτ]; exact (f (state n).1.2).2
    exact isTree_prefix T hT (state n).1.1 τ ht
  · intro hwf ⟨p, hp⟩
    have hacc : ∀ x : { σ : List Nat // T σ }, Acc (kbLtOn T) x → ∀ n, x.1 = prefixOf p n → False := by
      intro x hacc
      induction hacc with
      | intro x _ ih =>
        intro n hx
        let y : { σ : List Nat // T σ } := ⟨prefixOf p (n + 1), hp (n + 1)⟩
        have hlt : kbLtOn T y x := by
          unfold kbLtOn
          rw [hx]
          exact kbLt_append_singleton (prefixOf p n) (p n)
        exact ih y hlt (n + 1) rfl
    exact hacc ⟨[], hp 0⟩ (hwf.apply ⟨[], hp 0⟩) 0 rfl

/-! ## Part 5: Non-Triviality of `ArithIn r` (Tarski Diagonalization) -/

private def encTerm : ArithTerm → Nat
  | .var i => natPair 0 i
  | .zero => natPair 1 0
  | .succ t => natPair 2 (encTerm t)
  | .add t₁ t₂ => natPair 3 (natPair (encTerm t₁) (encTerm t₂))
  | .mul t₁ t₂ => natPair 4 (natPair (encTerm t₁) (encTerm t₂))
  | .oracle t => natPair 5 (encTerm t)

private def encForm : ArithFormula → Nat
  | .eq t₁ t₂ => natPair 0 (natPair (encTerm t₁) (encTerm t₂))
  | .lt t₁ t₂ => natPair 1 (natPair (encTerm t₁) (encTerm t₂))
  | .not φ => natPair 2 (encForm φ)
  | .and φ ψ => natPair 3 (natPair (encForm φ) (encForm ψ))
  | .ex φ => natPair 4 (encForm φ)

private theorem natPair_inj {a₁ b₁ a₂ b₂ : Nat}
    (h : natPair a₁ b₁ = natPair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have htri : ∀ s : Nat, 2 * (s * (s + 1) / 2) = s * (s + 1) := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      have h1 : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by
        rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]; omega
      rw [h1, Nat.add_mul_div_left _ _ (by decide)]
      omega
  have hs1 := htri (a₁ + b₁)
  have hs2 := htri (a₂ + b₂)
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    rcases Nat.lt_trichotomy (a₁ + b₁) (a₂ + b₂) with hlt | heq | hgt
    · have hmul : (a₁ + b₁ + 1) * (a₁ + b₁ + 2) ≤ (a₂ + b₂) * (a₂ + b₂ + 1) :=
        Nat.mul_le_mul hlt (by omega)
      have hexp : (a₁ + b₁ + 1) * (a₁ + b₁ + 2) = (a₁ + b₁) * (a₁ + b₁ + 1) + 2 * (a₁ + b₁ + 1) := by
        rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]; omega
      simp only [natPair] at h; omega
    · exact heq
    · have hmul : (a₂ + b₂ + 1) * (a₂ + b₂ + 2) ≤ (a₁ + b₁) * (a₁ + b₁ + 1) :=
        Nat.mul_le_mul hgt (by omega)
      have hexp : (a₂ + b₂ + 1) * (a₂ + b₂ + 2) = (a₂ + b₂) * (a₂ + b₂ + 1) + 2 * (a₂ + b₂ + 1) := by
        rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]; omega
      simp only [natPair] at h; omega
  simp only [natPair, hsum] at h
  omega

private theorem encTerm_inj {t₁ t₂ : ArithTerm} (h : encTerm t₁ = encTerm t₂) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | var i =>
    cases t₂ <;> simp only [encTerm] at h <;> rcases natPair_inj h with ⟨h1, h2⟩ <;> try omega
    rw [h2]
  | zero =>
    cases t₂ with
    | zero => rfl
    | _ => simp only [encTerm] at h; rcases natPair_inj h with ⟨h1, _⟩; omega
  | succ t ih =>
    cases t₂ <;> simp only [encTerm] at h <;> rcases natPair_inj h with ⟨h1, h2⟩ <;> try omega
    rw [ih h2]
  | add t₁ t₂ ih1 ih2 =>
    cases t₂ <;> simp only [encTerm] at h <;> rcases natPair_inj h with ⟨h1, h2⟩ <;> try omega
    rcases natPair_inj h2 with ⟨ha, hb⟩
    rw [ih1 ha, ih2 hb]
  | mul t₁ t₂ ih1 ih2 =>
    cases t₂ <;> simp only [encTerm] at h <;> rcases natPair_inj h with ⟨h1, h2⟩ <;> try omega
    rcases natPair_inj h2 with ⟨ha, hb⟩
    rw [ih1 ha, ih2 hb]
  | oracle t ih =>
    cases t₂ <;> simp only [encTerm] at h <;> rcases natPair_inj h with ⟨h1, h2⟩ <;> try omega
    rw [ih h2]

private theorem encForm_inj {φ₁ φ₂ : ArithFormula} (h : encForm φ₁ = encForm φ₂) : φ₁ = φ₂ := by
  induction φ₁ generalizing φ₂ with
  | eq t₁ t₂ =>
    cases φ₂ <;> simp only [encForm] at h <;> rcases natPair_inj h with ⟨h1, h2⟩ <;> try omega
    rcases natPair_inj h2 with ⟨ha, hb⟩
    rw [encTerm_inj ha, encTerm_inj hb]
  | lt t₁ t₂ =>
    cases φ₂ <;> simp only [encForm] at h <;> rcases natPair_inj h with ⟨h1, h2⟩ <;> try omega
    rcases natPair_inj h2 with ⟨ha, hb⟩
    rw [encTerm_inj ha, encTerm_inj hb]
  | not φ ih =>
    cases φ₂ <;> simp only [encForm] at h <;> rcases natPair_inj h with ⟨h1, h2⟩ <;> try omega
    rw [ih h2]
  | and φ ψ ih1 ih2 =>
    cases φ₂ <;> simp only [encForm] at h <;> rcases natPair_inj h with ⟨h1, h2⟩ <;> try omega
    rcases natPair_inj h2 with ⟨ha, hb⟩
    rw [ih1 ha, ih2 hb]
  | ex φ ih =>
    cases φ₂ <;> simp only [encForm] at h <;> rcases natPair_inj h with ⟨h1, h2⟩ <;> try omega
    rw [ih h2]

private theorem part5_tarski (r : Nat → Nat) : ∃ P : Nat → Prop, ¬ ArithIn r P := by
  let P : Nat → Prop := fun n => ∃ φ : ArithFormula, encForm φ = n ∧ ¬ evalFormula r (fun _ => n) φ
  refine ⟨P, fun ⟨φ, hφ⟩ => ?_⟩
  have h := hφ (encForm φ)
  by_cases hs : evalFormula r (fun _ => encForm φ) φ
  · rcases h.mpr hs with ⟨ψ, hψ, hns⟩
    have := encForm_inj hψ
    subst this
    exact hns hs
  · exact hs (h.mp ⟨φ, rfl, hs⟩)

/-! ## Part 4a: Gödel's `β`-Function Lemma (CRT) -/

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

private theorem dvd_fact (k n : Nat) (hk : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fact]
    by_cases heq : k = n + 1
    · subst heq; exact ⟨fact n, rfl⟩
    · rcases ih (by omega) with ⟨q, hq⟩
      exact ⟨(n + 1) * q, by rw [hq]; ac_rfl⟩

private theorem bezout_int (a b : Nat) :
    ∃ u v : Int, Int.ofNat a * u + Int.ofNat b * v = Int.ofNat (Nat.gcd a b) := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases hb : b = 0
    · subst hb
      refine ⟨1, 0, ?_⟩
      simp [Nat.gcd_zero_right]
    · have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      rcases ih (a % b) hlt b with ⟨u, v, huv⟩
      rw [Nat.gcd_comm, Nat.gcd_rec]
      -- a = (a / b) * b + a % b, so a % b = a - (a / b) * b
      have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
      refine ⟨v, u - Int.ofNat (a / b) * v, ?_⟩
      have h1 : Int.ofNat (a % b) = Int.ofNat a - Int.ofNat b * Int.ofNat (a / b) := by
        have : Int.ofNat (b * (a / b) + a % b) = Int.ofNat a := congrArg Int.ofNat hdiv
        change Int.ofNat b * Int.ofNat (a / b) + Int.ofNat (a % b) = Int.ofNat a at this
        omega
      rw [h1] at huv
      have e1 : Int.ofNat b * (u - Int.ofNat (a / b) * v) =
          Int.ofNat b * u - Int.ofNat b * (Int.ofNat (a / b) * v) := Int.mul_sub _ _ _
      have e2 : (Int.ofNat a - Int.ofNat b * Int.ofNat (a / b)) * v =
          Int.ofNat a * v - Int.ofNat b * Int.ofNat (a / b) * v := Int.sub_mul _ _ _
      have e3 : Int.ofNat b * (Int.ofNat (a / b) * v) = Int.ofNat b * Int.ofNat (a / b) * v := by ac_rfl
      rw [e2] at huv
      rw [Nat.gcd_comm] at huv
      rw [e1, e3]
      omega

private theorem mod_inv_of_coprime (a b : Nat) (hg : Nat.gcd a b = 1) (hb : 0 < b) :
    ∃ u : Nat, (a * u) % b = 1 % b := by
  rcases bezout_int a b with ⟨u, v, huv⟩
  rw [hg] at huv
  let m : Int := Int.ofNat b
  have hm : 0 < m := Int.ofNat_lt.mpr hb
  let r : Int := u % m
  have hr0 : 0 ≤ r := Int.emod_nonneg u (Int.ne_of_gt hm)
  let u' : Nat := r.toNat
  have hu' : Int.ofNat u' = r := Int.toNat_of_nonneg hr0
  refine ⟨u', ?_⟩
  have hmod : (Int.ofNat a * Int.ofNat u') % m = 1 % m := by
    rw [hu']
    have hq : u = m * (u / m) + r := (Int.mul_ediv_add_emod u m).symm
    have h1 : Int.ofNat a * r = 1 - m * (Int.ofNat a * (u / m) + v) := by
      have e1 : Int.ofNat a * (m * (u / m) + r) = Int.ofNat a * (m * (u / m)) + Int.ofNat a * r :=
        Int.mul_add _ _ _
      have e2 : m * (Int.ofNat a * (u / m) + v) = m * (Int.ofNat a * (u / m)) + m * v :=
        Int.mul_add _ _ _
      have e3 : Int.ofNat a * (m * (u / m)) = m * (Int.ofNat a * (u / m)) := by ac_rfl
      rw [hq] at huv
      change Int.ofNat a * (m * (u / m) + r) + m * v = 1 at huv
      omega
    rw [h1]
    have hsub : 1 - m * (Int.ofNat a * (u / m) + v) = 1 + m * (-(Int.ofNat a * (u / m) + v)) := by
      rw [Int.mul_neg]; omega
    rw [hsub, Int.add_mul_emod_self_left]
  have hcast : Int.ofNat ((a * u') % b) = (Int.ofNat a * Int.ofNat u') % m := rfl
  have hcast1 : Int.ofNat (1 % b) = 1 % m := rfl
  rw [← hcast, ← hcast1] at hmod
  exact Int.ofNat.inj hmod

private theorem coprime_of_dvd_mul_left {a b c : Nat} (h : Nat.gcd a b = 1) (hd : a ∣ b * c) :
    a ∣ c := by
  rcases bezout_int a b with ⟨u, v, huv⟩
  rw [h] at huv
  rcases hd with ⟨k, hk⟩
  have h1 : Int.ofNat c = Int.ofNat a * (Int.ofNat c * u + Int.ofNat k * v) := by
    have h2 := congrArg (fun z => z * Int.ofNat c) huv
    rw [Int.add_mul] at h2
    have h1m : Int.ofNat 1 * Int.ofNat c = Int.ofNat c := Int.one_mul _
    rw [h1m] at h2
    have h3 : Int.ofNat b * Int.ofNat c = Int.ofNat a * Int.ofNat k := congrArg Int.ofNat hk
    have e1 : Int.ofNat a * u * Int.ofNat c = Int.ofNat a * (Int.ofNat c * u) := by ac_rfl
    have e2 : Int.ofNat b * v * Int.ofNat c = Int.ofNat b * Int.ofNat c * v := by ac_rfl
    have e3 : Int.ofNat a * Int.ofNat k * v = Int.ofNat a * (Int.ofNat k * v) := by ac_rfl
    rw [e1, e2, h3, e3, ← Int.mul_add] at h2
    exact h2.symm
  have hdvd : Int.ofNat a ∣ Int.ofNat c := ⟨Int.ofNat c * u + Int.ofNat k * v, h1⟩
  exact Int.ofNat_dvd.mp hdvd

private theorem coprime_mul_left {a b c : Nat} (h1 : Nat.gcd a c = 1) (h2 : Nat.gcd b c = 1) :
    Nat.gcd (a * b) c = 1 := by
  let g := Nat.gcd (a * b) c
  have hgc : g ∣ c := Nat.gcd_dvd_right (a * b) c
  have hgab : g ∣ a * b := Nat.gcd_dvd_left (a * b) c
  have hga : Nat.gcd g a = 1 := by
    have hd1 : Nat.gcd g a ∣ a := Nat.gcd_dvd_right g a
    have hd2 : Nat.gcd g a ∣ c := Nat.dvd_trans (Nat.gcd_dvd_left g a) hgc
    have hd3 : Nat.gcd g a ∣ Nat.gcd a c := Nat.dvd_gcd hd1 hd2
    rw [h1] at hd3; exact Nat.eq_one_of_dvd_one hd3
  have hgb : g ∣ b := coprime_of_dvd_mul_left hga hgab
  have hd : g ∣ Nat.gcd b c := Nat.dvd_gcd hgb hgc
  rw [h2] at hd
  exact Nat.eq_one_of_dvd_one hd

private theorem godel_beta_coprime (M i j : Nat) (hij : i < j) (hj : j < M) :
    Nat.gcd (1 + (i + 1) * fact M) (1 + (j + 1) * fact M) = 1 := by
  let d := fact M
  let g := Nat.gcd (1 + (i + 1) * d) (1 + (j + 1) * d)
  have hg1 : g ∣ 1 + (i + 1) * d := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ 1 + (j + 1) * d := Nat.gcd_dvd_right _ _
  have hgd : Nat.gcd g d = 1 := by
    have hd1 : Nat.gcd g d ∣ 1 + (i + 1) * d := Nat.dvd_trans (Nat.gcd_dvd_left g d) hg1
    have hd2 : Nat.gcd g d ∣ (i + 1) * d := Nat.dvd_trans (Nat.gcd_dvd_right g d) ⟨i + 1, by ac_rfl⟩
    have hd3 : Nat.gcd g d ∣ 1 := (Nat.dvd_add_left hd2).mp hd1
    exact Nat.eq_one_of_dvd_one hd3
  have hdiff : 1 + (j + 1) * d = (1 + (i + 1) * d) + (j - i) * d := by
    have : j + 1 = (i + 1) + (j - i) := by omega
    rw [this, Nat.add_mul]; omega
  have hgsub : g ∣ (j - i) * d := by
    rw [hdiff] at hg2
    exact (Nat.dvd_add_right hg1).mp hg2
  have hgd_comm : Nat.gcd g d = 1 := hgd
  have hgj : g ∣ j - i := by
    have : g ∣ d * (j - i) := by rwa [Nat.mul_comm] at hgsub
    exact coprime_of_dvd_mul_left hgd_comm this
  have hjd : j - i ∣ d := dvd_fact (j - i) M (by omega) (by omega)
  have hgd2 : g ∣ d := Nat.dvd_trans hgj hjd
  have hg1' : g ∣ Nat.gcd g d := Nat.dvd_gcd (Nat.dvd_refl g) hgd2
  rw [hgd] at hg1'
  exact Nat.eq_one_of_dvd_one hg1'

private def listMax : List Nat → Nat
  | [] => 0
  | a :: as => max a (listMax as)

private theorem le_listMax (σ : List Nat) (i v : Nat) (h : σ[i]? = some v) : v ≤ listMax σ := by
  induction σ generalizing i with
  | nil => simp at h
  | cons a as ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero] at h
      cases h; exact Nat.le_max_left _ _
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      exact Nat.le_trans (ih i h) (Nat.le_max_right _ _)

private theorem godel_beta_surj (σ : List Nat) : ∃ c d : Nat, betaList σ.length c d = σ := by
  let M := max σ.length (listMax σ) + 1
  let d := fact M
  have hd_ge : M ≤ d := by
    have h1 := dvd_fact M M (by omega) (Nat.le_refl M)
    exact Nat.le_of_dvd (fact_pos M) h1
  let m (i : Nat) : Nat := 1 + (i + 1) * d
  have hm_pos : ∀ i, 0 < m i := fun i => by simp only [m]; omega
  have hcrt : ∀ (k : Nat) (hk : k ≤ σ.length),
      ∃ c P : Nat, (∀ i, i < k → m i ∣ P) ∧
        (∀ j, k ≤ j → j < σ.length → Nat.gcd P (m j) = 1) ∧
        (∀ i v, i < k → σ[i]? = some v → c % m i = v) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, 1, fun _ hi => by omega, fun _ _ _ => Nat.gcd_one_left _, fun _ _ hi => by omega⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨c, P, hPdvd, hPcop, hc⟩
      have hcopk : Nat.gcd P (m k) = 1 := hPcop k (Nat.le_refl k) (by omega)
      rcases mod_inv_of_coprime P (m k) hcopk (hm_pos k) with ⟨u, hu⟩
      have hget : ∃ v, σ[k]? = some v := by
        cases h : σ[k]? with
        | none =>
          have : σ.length ≤ k := List.getElem?_eq_none_iff.mp h
          omega
        | some v => exact ⟨v, rfl⟩
      rcases hget with ⟨vk, hvk⟩
      have hvk_lt : vk < m k := by
        have h1 : vk ≤ listMax σ := le_listMax σ k vk hvk
        have h2 : d ≤ (k + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos k)
        simp only [m]; omega
      let delta := (vk + m k - c % m k) % m k
      let c' := c + P * (u * delta)
      refine ⟨c', P * m k, ?_, ?_, ?_⟩
      · intro i hi
        by_cases heq : i = k
        · subst heq; exact ⟨P, by ac_rfl⟩
        · exact Nat.dvd_trans (hPdvd i (by omega)) ⟨m k, rfl⟩
      · intro j hj1 hj2
        apply coprime_mul_left (hPcop j (by omega) hj2)
        exact godel_beta_coprime M k j (by omega) (by omega)
      · intro i v hi hiv
        by_cases heq : i = k
        · subst i
          rw [hvk] at hiv; cases hiv
          have h1 : c' % m k = (c % m k + ((P * u) % m k * (delta % m k)) % m k) % m k := by
            simp only [c']
            rw [Nat.add_mod, ← Nat.mul_assoc, Nat.mul_mod (P * u) delta (m k)]
          have hm1 : 1 < m k := by
            have hfp : 0 < d := fact_pos M
            have hle : d ≤ (k + 1) * d := Nat.le_mul_of_pos_left d (Nat.succ_pos k)
            simp only [m]; omega
          rw [h1, hu, Nat.mod_eq_of_lt hm1, Nat.one_mul, Nat.mod_mod, Nat.mod_mod]
          have h2 : (c % m k + (vk + m k - c % m k)) % m k = vk := by
            have hlt : c % m k < m k := Nat.mod_lt c (hm_pos k)
            have heq2 : c % m k + (vk + m k - c % m k) = vk + m k := by omega
            rw [heq2, Nat.add_mod_right, Nat.mod_eq_of_lt hvk_lt]
          rw [Nat.add_mod_mod]
          exact h2
        · have hmi : m i ∣ P := hPdvd i (by omega)
          rcases hmi with ⟨q, hq⟩
          have hmod : c' % m i = c % m i := by
            simp only [c', hq]
            have : m i * q * (u * delta) = m i * (q * (u * delta)) := by ac_rfl
            rw [this, Nat.add_mul_mod_self_left]
          rw [hmod]
          exact hc i v (by omega) hiv
  rcases hcrt σ.length (Nat.le_refl _) with ⟨c, _, _, _, hc⟩
  refine ⟨c, d, ?_⟩
  apply List.ext_getElem?
  intro i
  by_cases hi : i < σ.length
  · simp only [betaList, List.getElem?_map, List.getElem?_range hi, Option.map_some]
    cases h : σ[i]? with
    | none =>
      have : σ.length ≤ i := List.getElem?_eq_none_iff.mp h
      omega
    | some v =>
      congr 1
      exact hc i v hi h
  · simp only [betaList, List.getElem?_map]
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    rfl

/-! ## Part 4b: First-Order Oracle Arithmetic `ℒ_PA(r)` Combinators -/

private def fOr (φ ψ : ArithFormula) : ArithFormula :=
  .not (.and (.not φ) (.not ψ))

private def fImp (φ ψ : ArithFormula) : ArithFormula :=
  .not (.and φ (.not ψ))

private def fAll (φ : ArithFormula) : ArithFormula :=
  .not (.ex (.not φ))

private def fLe (t₁ t₂ : ArithTerm) : ArithFormula :=
  .not (.lt t₂ t₁)

private def fConst : Nat → ArithTerm
  | 0 => .zero
  | n + 1 => .succ (fConst n)

private theorem evalTerm_fConst (r env : Nat → Nat) (n : Nat) :
    evalTerm r env (fConst n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fConst, evalTerm, ih]

private def shiftTerm (c d : Nat) : ArithTerm → ArithTerm
  | .var i => .var (if i < c then i else i + d)
  | .zero => .zero
  | .succ t => .succ (shiftTerm c d t)
  | .add t₁ t₂ => .add (shiftTerm c d t₁) (shiftTerm c d t₂)
  | .mul t₁ t₂ => .mul (shiftTerm c d t₁) (shiftTerm c d t₂)
  | .oracle t => .oracle (shiftTerm c d t)

private def substFreeTerm (dep : Nat) (s : ArithTerm) : ArithTerm → ArithTerm
  | .var i => if i < dep then .var i else shiftTerm 0 dep s
  | .zero => .zero
  | .succ t => .succ (substFreeTerm dep s t)
  | .add t₁ t₂ => .add (substFreeTerm dep s t₁) (substFreeTerm dep s t₂)
  | .mul t₁ t₂ => .mul (substFreeTerm dep s t₁) (substFreeTerm dep s t₂)
  | .oracle t => .oracle (substFreeTerm dep s t)

private def substFreeForm (dep : Nat) (s : ArithTerm) : ArithFormula → ArithFormula
  | .eq t₁ t₂ => .eq (substFreeTerm dep s t₁) (substFreeTerm dep s t₂)
  | .lt t₁ t₂ => .lt (substFreeTerm dep s t₁) (substFreeTerm dep s t₂)
  | .not φ => .not (substFreeForm dep s φ)
  | .and φ ψ => .and (substFreeForm dep s φ) (substFreeForm dep s ψ)
  | .ex φ => .ex (substFreeForm (dep + 1) s φ)

private theorem evalTerm_shiftTerm (r : Nat → Nat) (t : ArithTerm) :
    ∀ (c d : Nat) (env₁ env₂ : Nat → Nat),
      (∀ i, i < c → env₂ i = env₁ i) →
      (∀ i, c ≤ i → env₂ (i + d) = env₁ i) →
      evalTerm r env₂ (shiftTerm c d t) = evalTerm r env₁ t := by
  induction t with
  | var i =>
    intro c d env₁ env₂ hlo hhi
    simp only [shiftTerm, evalTerm]
    by_cases h : i < c
    · simp only [if_pos h]; exact hlo i h
    · simp only [if_neg h]; exact hhi i (by omega)
  | zero => intro _ _ _ _ _ _; rfl
  | succ t ih => intro c d env₁ env₂ hlo hhi; simp only [shiftTerm, evalTerm, ih c d env₁ env₂ hlo hhi]
  | add t₁ t₂ ih1 ih2 =>
    intro c d env₁ env₂ hlo hhi; simp only [shiftTerm, evalTerm, ih1 c d env₁ env₂ hlo hhi, ih2 c d env₁ env₂ hlo hhi]
  | mul t₁ t₂ ih1 ih2 =>
    intro c d env₁ env₂ hlo hhi; simp only [shiftTerm, evalTerm, ih1 c d env₁ env₂ hlo hhi, ih2 c d env₁ env₂ hlo hhi]
  | oracle t ih => intro c d env₁ env₂ hlo hhi; simp only [shiftTerm, evalTerm, ih c d env₁ env₂ hlo hhi]

private theorem evalTerm_substFreeTerm (r : Nat → Nat) (s : ArithTerm) (t : ArithTerm) :
    ∀ (dep : Nat) (env₀ env₁ env₂ : Nat → Nat),
      (∀ i, i < dep → env₂ i = env₁ i) →
      (∀ i, dep ≤ i → env₁ i = evalTerm r env₀ s) →
      (∀ i, env₂ (i + dep) = env₀ i) →
      evalTerm r env₂ (substFreeTerm dep s t) = evalTerm r env₁ t := by
  induction t with
  | var i =>
    intro dep env₀ env₁ env₂ h1 h2 h3
    simp only [substFreeTerm]
    by_cases h : i < dep
    · simp only [if_pos h, evalTerm]; exact h1 i h
    · simp only [if_neg h, evalTerm]
      rw [h2 i (by omega)]
      exact evalTerm_shiftTerm r s 0 dep env₀ env₂ (fun _ hlt => by omega) (fun j _ => h3 j)
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ t ih => intro dep env₀ env₁ env₂ h1 h2 h3; simp only [substFreeTerm, evalTerm, ih dep env₀ env₁ env₂ h1 h2 h3]
  | add t₁ t₂ ih1 ih2 =>
    intro dep env₀ env₁ env₂ h1 h2 h3
    simp only [substFreeTerm, evalTerm, ih1 dep env₀ env₁ env₂ h1 h2 h3, ih2 dep env₀ env₁ env₂ h1 h2 h3]
  | mul t₁ t₂ ih1 ih2 =>
    intro dep env₀ env₁ env₂ h1 h2 h3
    simp only [substFreeTerm, evalTerm, ih1 dep env₀ env₁ env₂ h1 h2 h3, ih2 dep env₀ env₁ env₂ h1 h2 h3]
  | oracle t ih => intro dep env₀ env₁ env₂ h1 h2 h3; simp only [substFreeTerm, evalTerm, ih dep env₀ env₁ env₂ h1 h2 h3]

private theorem evalFormula_substFreeForm (r : Nat → Nat) (s : ArithTerm) (φ : ArithFormula) :
    ∀ (dep : Nat) (env₀ env₁ env₂ : Nat → Nat),
      (∀ i, i < dep → env₂ i = env₁ i) →
      (∀ i, dep ≤ i → env₁ i = evalTerm r env₀ s) →
      (∀ i, env₂ (i + dep) = env₀ i) →
      (evalFormula r env₂ (substFreeForm dep s φ) ↔ evalFormula r env₁ φ) := by
  induction φ with
  | eq t₁ t₂ =>
    intro dep env₀ env₁ env₂ h1 h2 h3
    simp only [substFreeForm, evalFormula,
      evalTerm_substFreeTerm r s t₁ dep env₀ env₁ env₂ h1 h2 h3,
      evalTerm_substFreeTerm r s t₂ dep env₀ env₁ env₂ h1 h2 h3]
  | lt t₁ t₂ =>
    intro dep env₀ env₁ env₂ h1 h2 h3
    simp only [substFreeForm, evalFormula,
      evalTerm_substFreeTerm r s t₁ dep env₀ env₁ env₂ h1 h2 h3,
      evalTerm_substFreeTerm r s t₂ dep env₀ env₁ env₂ h1 h2 h3]
  | not φ ih =>
    intro dep env₀ env₁ env₂ h1 h2 h3
    simp only [substFreeForm, evalFormula, ih dep env₀ env₁ env₂ h1 h2 h3]
  | and φ ψ ih1 ih2 =>
    intro dep env₀ env₁ env₂ h1 h2 h3
    simp only [substFreeForm, evalFormula, ih1 dep env₀ env₁ env₂ h1 h2 h3, ih2 dep env₀ env₁ env₂ h1 h2 h3]
  | ex φ ih =>
    intro dep env₀ env₁ env₂ h1 h2 h3
    simp only [substFreeForm, evalFormula]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, (ih (dep + 1) env₀ (pushEnv a env₁) (pushEnv a env₂) ?_ ?_ ?_).mp ha⟩
      · intro i hi; cases i with | zero => rfl | succ i => exact h1 i (by omega)
      · intro i hi; cases i with | zero => omega | succ i => exact h2 i (by omega)
      · intro i; exact h3 i
    · rintro ⟨a, ha⟩
      refine ⟨a, (ih (dep + 1) env₀ (pushEnv a env₁) (pushEnv a env₂) ?_ ?_ ?_).mpr ha⟩
      · intro i hi; cases i with | zero => rfl | succ i => exact h1 i (by omega)
      · intro i hi; cases i with | zero => omega | succ i => exact h2 i (by omega)
      · intro i; exact h3 i

private theorem evalFormula_substFree0 (r : Nat → Nat) (env : Nat → Nat) (s : ArithTerm) (φ : ArithFormula) :
    evalFormula r env (substFreeForm 0 s φ) ↔ evalFormula r (fun _ => evalTerm r env s) φ :=
  evalFormula_substFreeForm r s φ 0 env (fun _ => evalTerm r env s) env
    (fun _ hi => by omega) (fun _ _ => rfl) (fun _ => rfl)

-- Formula for `z = natPair a b`
private def fNatPair (a b z : ArithTerm) : ArithFormula :=
  let a' := shiftTerm 0 1 a
  let b' := shiftTerm 0 1 b
  let z' := shiftTerm 0 1 z
  .ex (.and (.eq z' (.add (.var 0) b'))
            (.eq (.mul (fConst 2) (.var 0)) (.mul (.add a' b') (.succ (.add a' b')))))

private theorem evalFormula_fNatPair (r env : Nat → Nat) (a b z : ArithTerm) :
    evalFormula r env (fNatPair a b z) ↔
    evalTerm r env z = natPair (evalTerm r env a) (evalTerm r env b) := by
  have htri : ∀ s : Nat, 2 * (s * (s + 1) / 2) = s * (s + 1) := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      have h1 : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by
        rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_succ]; omega
      rw [h1, Nat.add_mul_div_left _ _ (by decide)]
      omega
  simp only [fNatPair, evalFormula, evalTerm, evalTerm_fConst]
  have hs : ∀ (w : Nat) (t : ArithTerm),
      evalTerm r (pushEnv w env) (shiftTerm 0 1 t) = evalTerm r env t :=
    fun w t => evalTerm_shiftTerm r t 0 1 env (pushEnv w env) (fun _ h => by omega) (fun _ _ => rfl)
  simp only [hs, natPair]
  have ht := htri (evalTerm r env a + evalTerm r env b)
  constructor
  · rintro ⟨w, h1, h2⟩; omega
  · intro hz; exact ⟨(evalTerm r env a + evalTerm r env b) * (evalTerm r env a + evalTerm r env b + 1) / 2, hz, ht⟩

-- Formula for `v = godelBeta c d i`
private def fBeta (c d i v : ArithTerm) : ArithFormula :=
  let c' := shiftTerm 0 1 c
  let d' := shiftTerm 0 1 d
  let i' := shiftTerm 0 1 i
  let v' := shiftTerm 0 1 v
  let m' := ArithTerm.add (fConst 1) (.mul (.succ i') d')
  .ex (.and (.eq c' (.add (.mul (.var 0) m') v')) (.lt v' m'))

private theorem evalFormula_fBeta (r env : Nat → Nat) (c d i v : ArithTerm) :
    evalFormula r env (fBeta c d i v) ↔
    evalTerm r env v = godelBeta (evalTerm r env c) (evalTerm r env d) (evalTerm r env i) := by
  simp only [fBeta, evalFormula, evalTerm, evalTerm_fConst, pushEnv]
  have hs : ∀ (q : Nat) (t : ArithTerm),
      evalTerm r (pushEnv q env) (shiftTerm 0 1 t) = evalTerm r env t :=
    fun q t => evalTerm_shiftTerm r t 0 1 env (pushEnv q env) (fun _ h => by omega) (fun _ _ => rfl)
  simp only [hs, godelBeta]
  let m := 1 + (evalTerm r env i + 1) * evalTerm r env d
  have hm : 0 < m := by simp only [m]; omega
  constructor
  · rintro ⟨q, h1, h2⟩
    rw [h1, Nat.mul_comm q m, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  · intro hv
    refine ⟨evalTerm r env c / m, ?_, ?_⟩
    · rw [hv, Nat.mul_comm (evalTerm r env c / m) m]
      exact (Nat.div_add_mod (evalTerm r env c) m).symm
    · rw [hv]; exact Nat.mod_lt _ hm

/-! ## Part 4c: Single-Step Collapse, Transitivity, and Iterated Hyperjump Collapse -/

private theorem evalFormula_fOr (r env : Nat → Nat) (φ ψ : ArithFormula) :
    evalFormula r env (fOr φ ψ) ↔ (evalFormula r env φ ∨ evalFormula r env ψ) := by
  simp only [fOr, evalFormula]
  exact ⟨fun h => Classical.byContradiction fun hno => h ⟨fun h1 => hno (Or.inl h1), fun h2 => hno (Or.inr h2)⟩,
         fun h ⟨h1, h2⟩ => h.elim h1 h2⟩

private theorem evalFormula_fImp (r env : Nat → Nat) (φ ψ : ArithFormula) :
    evalFormula r env (fImp φ ψ) ↔ (evalFormula r env φ → evalFormula r env ψ) := by
  simp only [fImp, evalFormula]
  exact ⟨fun h h1 => Classical.byContradiction fun h2 => h ⟨h1, h2⟩,
         fun h ⟨h1, h2⟩ => h2 (h h1)⟩

private theorem evalFormula_fAll (r env : Nat → Nat) (φ : ArithFormula) :
    evalFormula r env (fAll φ) ↔ ∀ a, evalFormula r (pushEnv a env) φ := by
  simp only [fAll, evalFormula]
  exact ⟨fun h a => Classical.byContradiction fun hno => h ⟨a, hno⟩,
         fun h ⟨a, hno⟩ => hno (h a)⟩

private theorem evalFormula_fLe (r env : Nat → Nat) (t₁ t₂ : ArithTerm) :
    evalFormula r env (fLe t₁ t₂) ↔ evalTerm r env t₁ ≤ evalTerm r env t₂ := by
  simp only [fLe, evalFormula]
  omega

private theorem part4_single_collapse (r : Nat → Nat) (F : Nat → (List Nat → Prop))
    (hTree : ∀ e, IsTree (F e))
    (hCode : ArithIn r (TreeFamilyCode F))
    (hDom : ∀ e, IsIllFounded (F e) → ∃ p, IsPath (F e) p ∧ StrictlyDominates r p) :
    ArithIn r (fun e => IsWellFounded (F e)) := by
  rcases hCode with ⟨φF, hφF⟩
  let fBoundI : ArithFormula :=
    fAll (fImp (.lt (.var 0) (.var 3))
      (.ex (.and (fBeta (.var 3) (.var 2) (.var 1) (.var 0))
        (fOr (.and (.lt (.var 1) (.var 7))
                   (.ex (.and (fBeta (.var 7) (.var 6) (.var 2) (.var 0)) (.lt (.var 1) (.var 0)))))
             (.and (fLe (.var 7) (.var 1)) (.lt (.var 0) (.oracle (.var 1))))))))
  let fMemF : ArithFormula :=
    .ex (.ex (.ex (.and (fNatPair (.var 4) (.var 3) (.var 2))
                  (.and (fNatPair (.var 5) (.var 2) (.var 1))
                  (.and (fNatPair (.var 9) (.var 1) (.var 0))
                        (substFreeForm 0 (.var 0) φF))))))
  let φWF : ArithFormula :=
    fAll (fAll (fAll (.ex (fAll (fAll (fImp fBoundI (.not fMemF)))))))
  refine ⟨φWF, fun e => ?_⟩
  dsimp only
  rw [tree_wf_patch_iff (F e) r (hTree e) (hDom e)]
  have hmem_iff : ∀ (m cu du n c d : Nat),
      evalFormula r (pushEnv d (pushEnv c (pushEnv n (pushEnv du (pushEnv cu (pushEnv m (fun _ => e))))))) fMemF ↔
      F e (betaList n c d) := by
    intro m cu du n c d
    simp only [fMemF, evalFormula, evalFormula_fNatPair, evalFormula_substFree0, evalTerm, pushEnv]
    constructor
    · rintro ⟨p1, p2, x, hp1, hp2, hx, hsat⟩
      have htc := (hφF x).mpr hsat
      rcases htc with ⟨e', n', c', d', hxeq, hFe'⟩
      rw [hx, hp2, hp1] at hxeq
      rcases natPair_inj hxeq with ⟨rfl, h1⟩
      rcases natPair_inj h1 with ⟨rfl, h2⟩
      rcases natPair_inj h2 with ⟨rfl, rfl⟩
      exact hFe'
    · intro hFe
      refine ⟨natPair c d, natPair n (natPair c d), natPair e (natPair n (natPair c d)),
        rfl, rfl, rfl, (hφF _).mp ⟨e, n, c, d, rfl, hFe⟩⟩
  have hbound_iff : ∀ (m cu du n c d : Nat),
      evalFormula r (pushEnv d (pushEnv c (pushEnv n (pushEnv du (pushEnv cu (pushEnv m (fun _ => e))))))) fBoundI ↔
      BoundedBy (patch (betaList m cu du) r) (betaList n c d) := by
    intro m cu du n c d
    simp only [fBoundI, evalFormula_fAll, evalFormula_fImp, evalFormula_fOr, evalFormula_fLe,
      evalFormula, evalFormula_fBeta, evalTerm, pushEnv]
    constructor
    · intro h i v hiv
      have hilt : i < n := by
        apply Classical.byContradiction; intro hge
        have : (betaList n c d).length = n := by simp [betaList]
        rw [List.getElem?_eq_none (by omega)] at hiv
        cases hiv
      have hget : (betaList n c d)[i]? = some (godelBeta c d i) := by
        simp [betaList, List.getElem?_range hilt]
      rw [hget] at hiv; cases hiv
      rcases h i hilt with ⟨v', rfl, hcase⟩
      simp only [patch]
      by_cases him : i < m
      · have hbu : (betaList m cu du)[i]? = some (godelBeta cu du i) := by
          simp [betaList, List.getElem?_range him]
        rw [hbu]
        rcases hcase with ⟨_, w, rfl, hlt⟩ | ⟨hle, _⟩
        · exact hlt
        · omega
      · have hbu : (betaList m cu du)[i]? = none := by
          rw [List.getElem?_eq_none (by simp [betaList]; omega)]
        rw [hbu]
        rcases hcase with ⟨hlt, _⟩ | ⟨_, hlt⟩
        · omega
        · exact hlt
    · intro hbd i hilt
      have hget : (betaList n c d)[i]? = some (godelBeta c d i) := by
        simp [betaList, List.getElem?_range hilt]
      have hlt := hbd i (godelBeta c d i) hget
      refine ⟨godelBeta c d i, rfl, ?_⟩
      simp only [patch] at hlt
      by_cases him : i < m
      · have hbu : (betaList m cu du)[i]? = some (godelBeta cu du i) := by
          simp [betaList, List.getElem?_range him]
        rw [hbu] at hlt
        exact Or.inl ⟨him, godelBeta cu du i, rfl, hlt⟩
      · have hbu : (betaList m cu du)[i]? = none := by
          rw [List.getElem?_eq_none (by simp [betaList]; omega)]
        rw [hbu] at hlt
        exact Or.inr ⟨by omega, hlt⟩
  simp only [φWF, evalFormula_fAll, evalFormula_fImp, evalFormula, hbound_iff, hmem_iff]
  constructor
  · intro h m cu du
    rcases h (betaList m cu du) with ⟨n, hn⟩
    exact ⟨n, fun c d hbd => hn (betaList n c d) (by simp [betaList]) hbd⟩
  · intro h u
    rcases godel_beta_surj u with ⟨cu, du, hcu⟩
    rcases h u.length cu du with ⟨n, hn⟩
    refine ⟨n, fun σ hlen hbd => ?_⟩
    rcases godel_beta_surj σ with ⟨c, d, hcd⟩
    rw [← hcu] at hbd
    rw [← hcd, hlen] at hbd ⊢
    exact hn c d hbd

/-! ## Part 4d: Transitivity & Iterated Hyperjump Collapse -/

private def shiftForm (cutoff d : Nat) : ArithFormula → ArithFormula
  | .eq t₁ t₂ => .eq (shiftTerm cutoff d t₁) (shiftTerm cutoff d t₂)
  | .lt t₁ t₂ => .lt (shiftTerm cutoff d t₁) (shiftTerm cutoff d t₂)
  | .not φ => .not (shiftForm cutoff d φ)
  | .and φ ψ => .and (shiftForm cutoff d φ) (shiftForm cutoff d ψ)
  | .ex φ => .ex (shiftForm (cutoff + 1) d φ)

private theorem evalFormula_shiftForm (r : Nat → Nat) (φ : ArithFormula) :
    ∀ (cutoff d : Nat) (env₁ env₂ : Nat → Nat),
      (∀ i, i < cutoff → env₂ i = env₁ i) →
      (∀ i, cutoff ≤ i → env₂ (i + d) = env₁ i) →
      (evalFormula r env₂ (shiftForm cutoff d φ) ↔ evalFormula r env₁ φ) := by
  induction φ with
  | eq t₁ t₂ =>
    intro cutoff d env₁ env₂ h1 h2
    simp only [shiftForm, evalFormula,
      evalTerm_shiftTerm r t₁ cutoff d env₁ env₂ h1 h2,
      evalTerm_shiftTerm r t₂ cutoff d env₁ env₂ h1 h2]
  | lt t₁ t₂ =>
    intro cutoff d env₁ env₂ h1 h2
    simp only [shiftForm, evalFormula,
      evalTerm_shiftTerm r t₁ cutoff d env₁ env₂ h1 h2,
      evalTerm_shiftTerm r t₂ cutoff d env₁ env₂ h1 h2]
  | not φ ih =>
    intro cutoff d env₁ env₂ h1 h2
    simp only [shiftForm, evalFormula, ih cutoff d env₁ env₂ h1 h2]
  | and φ ψ ih1 ih2 =>
    intro cutoff d env₁ env₂ h1 h2
    simp only [shiftForm, evalFormula, ih1 cutoff d env₁ env₂ h1 h2, ih2 cutoff d env₁ env₂ h1 h2]
  | ex φ ih =>
    intro cutoff d env₁ env₂ h1 h2
    simp only [shiftForm, evalFormula]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, (ih (cutoff + 1) d (pushEnv a env₁) (pushEnv a env₂) ?_ ?_).mp ha⟩
      · intro i hi; cases i with | zero => rfl | succ i => exact h1 i (by omega)
      · intro i hi; cases i with
        | zero => omega
        | succ i =>
          have heq : i + 1 + d = (i + d) + 1 := by omega
          rw [heq]; exact h2 i (by omega)
    · rintro ⟨a, ha⟩
      refine ⟨a, (ih (cutoff + 1) d (pushEnv a env₁) (pushEnv a env₂) ?_ ?_).mpr ha⟩
      · intro i hi; cases i with | zero => rfl | succ i => exact h1 i (by omega)
      · intro i hi; cases i with
        | zero => omega
        | succ i =>
          have heq : i + 1 + d = (i + d) + 1 := by omega
          rw [heq]; exact h2 i (by omega)

private def elimTerm (φA : ArithFormula) : ArithTerm → ArithFormula
  | .var k => .eq (.var 0) (.var (k + 1))
  | .zero => .eq (.var 0) .zero
  | .succ t =>
    .ex (.and (shiftForm 1 1 (elimTerm φA t)) (.eq (.var 1) (.succ (.var 0))))
  | .add t₁ t₂ =>
    .ex (.ex (.and (shiftForm 0 1 (shiftForm 1 1 (elimTerm φA t₁)))
              (.and (shiftForm 1 2 (elimTerm φA t₂))
                    (.eq (.var 2) (.add (.var 1) (.var 0))))))
  | .mul t₁ t₂ =>
    .ex (.ex (.and (shiftForm 0 1 (shiftForm 1 1 (elimTerm φA t₁)))
              (.and (shiftForm 1 2 (elimTerm φA t₂))
                    (.eq (.var 2) (.mul (.var 1) (.var 0))))))
  | .oracle t =>
    .ex (.and (shiftForm 1 1 (elimTerm φA t))
              (fOr (.and (substFreeForm 0 (.var 0) φA) (.eq (.var 1) (fConst 1)))
                   (.and (.not (substFreeForm 0 (.var 0) φA)) (.eq (.var 1) (fConst 0)))))

private theorem evalFormula_elimTerm (r : Nat → Nat) (A : Nat → Prop) (φA : ArithFormula)
    (hφA : ∀ n, A n ↔ evalFormula r (fun _ => n) φA) :
    ∀ (t : ArithTerm) (v : Nat) (env : Nat → Nat),
      evalFormula r (pushEnv v env) (elimTerm φA t) ↔ v = evalTerm (charFn A) env t := by
  intro t
  induction t with
  | var k =>
    intro v env; simp only [elimTerm, evalFormula, evalTerm, pushEnv]
  | zero =>
    intro v env; simp only [elimTerm, evalFormula, evalTerm, pushEnv]
  | succ t ih =>
    intro v env
    simp only [elimTerm, evalFormula, evalTerm, pushEnv]
    constructor
    · rintro ⟨a, ha, hv⟩
      have ha' := (evalFormula_shiftForm r (elimTerm φA t) 1 1 (pushEnv a env) (pushEnv a (pushEnv v env))
        (fun i hi => by cases i with | zero => rfl | succ _ => omega)
        (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mp ha
      rw [(ih a env).mp ha'] at hv; exact hv
    · intro hv
      refine ⟨evalTerm (charFn A) env t, ?_, hv⟩
      exact (evalFormula_shiftForm r (elimTerm φA t) 1 1 (pushEnv (evalTerm (charFn A) env t) env)
        (pushEnv (evalTerm (charFn A) env t) (pushEnv v env))
        (fun i hi => by cases i with | zero => rfl | succ _ => omega)
        (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mpr ((ih _ env).mpr rfl)
  | add t₁ t₂ ih1 ih2 =>
    intro v env
    simp only [elimTerm, evalFormula, evalTerm, pushEnv]
    constructor
    · rintro ⟨a, b, ha, hb, hv⟩
      have ha1 := (evalFormula_shiftForm r (shiftForm 1 1 (elimTerm φA t₁)) 0 1
        (pushEnv a (pushEnv v env)) (pushEnv b (pushEnv a (pushEnv v env)))
        (fun _ hi => by omega) (fun _ _ => rfl)).mp ha
      have ha2 := (evalFormula_shiftForm r (elimTerm φA t₁) 1 1
        (pushEnv a env) (pushEnv a (pushEnv v env))
        (fun i hi => by cases i with | zero => rfl | succ _ => omega)
        (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mp ha1
      have hb1 := (evalFormula_shiftForm r (elimTerm φA t₂) 1 2
        (pushEnv b env) (pushEnv b (pushEnv a (pushEnv v env)))
        (fun i hi => by cases i with | zero => rfl | succ _ => omega)
        (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mp hb
      rw [(ih1 a env).mp ha2, (ih2 b env).mp hb1] at hv; exact hv
    · intro hv
      refine ⟨evalTerm (charFn A) env t₁, evalTerm (charFn A) env t₂, ?_, ?_, hv⟩
      · apply (evalFormula_shiftForm r (shiftForm 1 1 (elimTerm φA t₁)) 0 1
          (pushEnv (evalTerm (charFn A) env t₁) (pushEnv v env))
          (pushEnv (evalTerm (charFn A) env t₂) (pushEnv (evalTerm (charFn A) env t₁) (pushEnv v env)))
          (fun _ hi => by omega) (fun _ _ => rfl)).mpr
        exact (evalFormula_shiftForm r (elimTerm φA t₁) 1 1
          (pushEnv (evalTerm (charFn A) env t₁) env)
          (pushEnv (evalTerm (charFn A) env t₁) (pushEnv v env))
          (fun i hi => by cases i with | zero => rfl | succ _ => omega)
          (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mpr ((ih1 _ env).mpr rfl)
      · exact (evalFormula_shiftForm r (elimTerm φA t₂) 1 2
          (pushEnv (evalTerm (charFn A) env t₂) env)
          (pushEnv (evalTerm (charFn A) env t₂) (pushEnv (evalTerm (charFn A) env t₁) (pushEnv v env)))
          (fun i hi => by cases i with | zero => rfl | succ _ => omega)
          (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mpr ((ih2 _ env).mpr rfl)
  | mul t₁ t₂ ih1 ih2 =>
    intro v env
    simp only [elimTerm, evalFormula, evalTerm, pushEnv]
    constructor
    · rintro ⟨a, b, ha, hb, hv⟩
      have ha1 := (evalFormula_shiftForm r (shiftForm 1 1 (elimTerm φA t₁)) 0 1
        (pushEnv a (pushEnv v env)) (pushEnv b (pushEnv a (pushEnv v env)))
        (fun _ hi => by omega) (fun _ _ => rfl)).mp ha
      have ha2 := (evalFormula_shiftForm r (elimTerm φA t₁) 1 1
        (pushEnv a env) (pushEnv a (pushEnv v env))
        (fun i hi => by cases i with | zero => rfl | succ _ => omega)
        (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mp ha1
      have hb1 := (evalFormula_shiftForm r (elimTerm φA t₂) 1 2
        (pushEnv b env) (pushEnv b (pushEnv a (pushEnv v env)))
        (fun i hi => by cases i with | zero => rfl | succ _ => omega)
        (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mp hb
      rw [(ih1 a env).mp ha2, (ih2 b env).mp hb1] at hv; exact hv
    · intro hv
      refine ⟨evalTerm (charFn A) env t₁, evalTerm (charFn A) env t₂, ?_, ?_, hv⟩
      · apply (evalFormula_shiftForm r (shiftForm 1 1 (elimTerm φA t₁)) 0 1
          (pushEnv (evalTerm (charFn A) env t₁) (pushEnv v env))
          (pushEnv (evalTerm (charFn A) env t₂) (pushEnv (evalTerm (charFn A) env t₁) (pushEnv v env)))
          (fun _ hi => by omega) (fun _ _ => rfl)).mpr
        exact (evalFormula_shiftForm r (elimTerm φA t₁) 1 1
          (pushEnv (evalTerm (charFn A) env t₁) env)
          (pushEnv (evalTerm (charFn A) env t₁) (pushEnv v env))
          (fun i hi => by cases i with | zero => rfl | succ _ => omega)
          (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mpr ((ih1 _ env).mpr rfl)
      · exact (evalFormula_shiftForm r (elimTerm φA t₂) 1 2
          (pushEnv (evalTerm (charFn A) env t₂) env)
          (pushEnv (evalTerm (charFn A) env t₂) (pushEnv (evalTerm (charFn A) env t₁) (pushEnv v env)))
          (fun i hi => by cases i with | zero => rfl | succ _ => omega)
          (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mpr ((ih2 _ env).mpr rfl)
  | oracle t ih =>
    intro v env
    simp only [elimTerm, evalFormula_fOr, evalFormula, evalFormula_substFree0, evalTerm, evalTerm_fConst, pushEnv]
    constructor
    · rintro ⟨a, ha, hcase⟩
      have ha' := (evalFormula_shiftForm r (elimTerm φA t) 1 1 (pushEnv a env) (pushEnv a (pushEnv v env))
        (fun i hi => by cases i with | zero => rfl | succ _ => omega)
        (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mp ha
      have haeq := (ih a env).mp ha'
      rw [← haeq]
      rcases hcase with ⟨hsat, rfl⟩ | ⟨hnsat, rfl⟩
      · have hAa := (hφA a).mpr hsat
        simp [charFn, hAa]
      · have hnAa : ¬ A a := fun h => hnsat ((hφA a).mp h)
        simp [charFn, hnAa]
    · intro hv
      refine ⟨evalTerm (charFn A) env t, ?_, ?_⟩
      · exact (evalFormula_shiftForm r (elimTerm φA t) 1 1 (pushEnv (evalTerm (charFn A) env t) env)
          (pushEnv (evalTerm (charFn A) env t) (pushEnv v env))
          (fun i hi => by cases i with | zero => rfl | succ _ => omega)
          (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mpr ((ih _ env).mpr rfl)
      · by_cases hAa : A (evalTerm (charFn A) env t)
        · left; refine ⟨(hφA _).mp hAa, ?_⟩; rw [hv]; simp [charFn, hAa]
        · right; refine ⟨fun h => hAa ((hφA _).mpr h), ?_⟩; rw [hv]; simp [charFn, hAa]

private def elimForm (φA : ArithFormula) : ArithFormula → ArithFormula
  | .eq t₁ t₂ =>
    .ex (.ex (.and (shiftForm 0 1 (elimTerm φA t₁))
              (.and (shiftForm 1 1 (elimTerm φA t₂))
                    (.eq (.var 1) (.var 0)))))
  | .lt t₁ t₂ =>
    .ex (.ex (.and (shiftForm 0 1 (elimTerm φA t₁))
              (.and (shiftForm 1 1 (elimTerm φA t₂))
                    (.lt (.var 1) (.var 0)))))
  | .not φ => .not (elimForm φA φ)
  | .and φ ψ => .and (elimForm φA φ) (elimForm φA ψ)
  | .ex φ => .ex (elimForm φA φ)

private theorem evalFormula_elimForm (r : Nat → Nat) (A : Nat → Prop) (φA : ArithFormula)
    (hφA : ∀ n, A n ↔ evalFormula r (fun _ => n) φA) :
    ∀ (φ : ArithFormula) (env : Nat → Nat),
      evalFormula r env (elimForm φA φ) ↔ evalFormula (charFn A) env φ := by
  intro φ
  induction φ with
  | eq t₁ t₂ =>
    intro env
    simp only [elimForm, evalFormula, evalTerm, pushEnv]
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      have ha1 := (evalFormula_shiftForm r (elimTerm φA t₁) 0 1 (pushEnv a env) (pushEnv b (pushEnv a env))
        (fun _ hi => by omega) (fun _ _ => rfl)).mp ha
      have hb1 := (evalFormula_shiftForm r (elimTerm φA t₂) 1 1 (pushEnv b env) (pushEnv b (pushEnv a env))
        (fun i hi => by cases i with | zero => rfl | succ _ => omega)
        (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mp hb
      rw [(evalFormula_elimTerm r A φA hφA t₁ a env).mp ha1,
          (evalFormula_elimTerm r A φA hφA t₂ b env).mp hb1] at hab
      exact hab
    · intro heq
      refine ⟨evalTerm (charFn A) env t₁, evalTerm (charFn A) env t₂, ?_, ?_, heq⟩
      · exact (evalFormula_shiftForm r (elimTerm φA t₁) 0 1
          (pushEnv (evalTerm (charFn A) env t₁) env)
          (pushEnv (evalTerm (charFn A) env t₂) (pushEnv (evalTerm (charFn A) env t₁) env))
          (fun _ hi => by omega) (fun _ _ => rfl)).mpr ((evalFormula_elimTerm r A φA hφA t₁ _ env).mpr rfl)
      · exact (evalFormula_shiftForm r (elimTerm φA t₂) 1 1
          (pushEnv (evalTerm (charFn A) env t₂) env)
          (pushEnv (evalTerm (charFn A) env t₂) (pushEnv (evalTerm (charFn A) env t₁) env))
          (fun i hi => by cases i with | zero => rfl | succ _ => omega)
          (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mpr ((evalFormula_elimTerm r A φA hφA t₂ _ env).mpr rfl)
  | lt t₁ t₂ =>
    intro env
    simp only [elimForm, evalFormula, evalTerm, pushEnv]
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      have ha1 := (evalFormula_shiftForm r (elimTerm φA t₁) 0 1 (pushEnv a env) (pushEnv b (pushEnv a env))
        (fun _ hi => by omega) (fun _ _ => rfl)).mp ha
      have hb1 := (evalFormula_shiftForm r (elimTerm φA t₂) 1 1 (pushEnv b env) (pushEnv b (pushEnv a env))
        (fun i hi => by cases i with | zero => rfl | succ _ => omega)
        (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mp hb
      rw [(evalFormula_elimTerm r A φA hφA t₁ a env).mp ha1,
          (evalFormula_elimTerm r A φA hφA t₂ b env).mp hb1] at hab
      exact hab
    · intro hlt
      refine ⟨evalTerm (charFn A) env t₁, evalTerm (charFn A) env t₂, ?_, ?_, hlt⟩
      · exact (evalFormula_shiftForm r (elimTerm φA t₁) 0 1
          (pushEnv (evalTerm (charFn A) env t₁) env)
          (pushEnv (evalTerm (charFn A) env t₂) (pushEnv (evalTerm (charFn A) env t₁) env))
          (fun _ hi => by omega) (fun _ _ => rfl)).mpr ((evalFormula_elimTerm r A φA hφA t₁ _ env).mpr rfl)
      · exact (evalFormula_shiftForm r (elimTerm φA t₂) 1 1
          (pushEnv (evalTerm (charFn A) env t₂) env)
          (pushEnv (evalTerm (charFn A) env t₂) (pushEnv (evalTerm (charFn A) env t₁) env))
          (fun i hi => by cases i with | zero => rfl | succ _ => omega)
          (fun i hi => by cases i with | zero => omega | succ _ => rfl)).mpr ((evalFormula_elimTerm r A φA hφA t₂ _ env).mpr rfl)
  | not φ ih =>
    intro env; simp only [elimForm, evalFormula, ih env]
  | and φ ψ ih1 ih2 =>
    intro env; simp only [elimForm, evalFormula, ih1 env, ih2 env]
  | ex φ ih =>
    intro env
    simp only [elimForm, evalFormula]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, (ih (pushEnv a env)).mp ha⟩
    · rintro ⟨a, ha⟩; exact ⟨a, (ih (pushEnv a env)).mpr ha⟩

private theorem part4_trans (r : Nat → Nat) (A P : Nat → Prop)
    (hA : ArithIn r A) (hP : ArithIn (charFn A) P) : ArithIn r P := by
  rcases hA with ⟨φA, hφA⟩
  rcases hP with ⟨φP, hφP⟩
  exact ⟨elimForm φA φP, fun n => (hφP n).trans (evalFormula_elimForm r A φA hφA φP (fun _ => n)).symm⟩

private theorem part4_iterated_collapse (r : Nat → Nat) (F : Nat → Nat → (List Nat → Prop))
    (hTree : ∀ k e, IsTree (F k e))
    (hBase : ArithIn r (TreeFamilyCode (F 0)))
    (hStep : ∀ k, ArithIn (charFn (fun e => IsWellFounded (F k e))) (TreeFamilyCode (F (k + 1))))
    (hDom : ∀ k e, IsIllFounded (F k e) → ∃ p, IsPath (F k e) p ∧ StrictlyDominates r p) :
    ∀ k : Nat, ArithIn r (fun e => IsWellFounded (F k e)) := by
  intro k
  induction k with
  | zero => exact part4_single_collapse r (F 0) (hTree 0) hBase (hDom 0)
  | succ k ih =>
    have hCode : ArithIn r (TreeFamilyCode (F (k + 1))) :=
      part4_trans r (fun e => IsWellFounded (F k e)) (TreeFamilyCode (F (k + 1))) ih (hStep k)
    exact part4_single_collapse r (F (k + 1)) (hTree (k + 1)) hCode (hDom (k + 1))

end OMA.S_mo_217707

theorem OMA.solution : type_of% @OMA.S_mo_217707.main :=
  ⟨⟨OMA.S_mo_217707.hechlerLe_refl,
    OMA.S_mo_217707.hechlerLe_trans,
    OMA.S_mo_217707.hechler_sigma_centered,
    OMA.S_mo_217707.domDense_dense,
    OMA.S_mo_217707.boundDense_dense,
    OMA.S_mo_217707.hechler_generic⟩,
   ⟨OMA.S_mo_217707.konig_trunc,
    OMA.S_mo_217707.tree_wf_patch_iff⟩,
   OMA.S_mo_217707.kb_wf_iff,
   ⟨OMA.S_mo_217707.part4_single_collapse,
    OMA.S_mo_217707.part4_trans,
    OMA.S_mo_217707.part4_iterated_collapse⟩,
   OMA.S_mo_217707.part5_tarski⟩


