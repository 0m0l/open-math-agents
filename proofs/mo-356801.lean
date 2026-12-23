import OMAStatements.S_mo_356801

namespace OMA.S_mo_356801

/-! ## Helper Lemmas on `List Bool` Dense Linear Order -/

private def listLt : List Bool → List Bool → Prop
  | [], true :: _ => True
  | false :: _, [] => True
  | false :: _, true :: _ => True
  | false :: s, false :: t => listLt s t
  | true :: s, true :: t => listLt s t
  | _, _ => False

private lemma listLt_irrefl : ∀ s, ¬ listLt s s
  | [] => fun h => h
  | false :: s => listLt_irrefl s
  | true :: s => listLt_irrefl s

private lemma listLt_trans : ∀ {s t u}, listLt s t → listLt t u → listLt s u
  | [], true :: _, true :: _, _, _ => trivial
  | false :: _, [], true :: _, _, _ => trivial
  | false :: _, false :: _, [], _, _ => trivial
  | false :: _, false :: _, true :: _, _, _ => trivial
  | false :: _, true :: _, true :: _, _, _ => trivial
  | false :: s, false :: t, false :: u, hst, htu => @listLt_trans s t u hst htu
  | true :: s, true :: t, true :: u, hst, htu => @listLt_trans s t u hst htu

private lemma listLt_trichotomy : ∀ s t, listLt s t ∨ s = t ∨ listLt t s
  | [], [] => Or.inr (Or.inl rfl)
  | [], true :: _ => Or.inl trivial
  | [], false :: _ => Or.inr (Or.inr trivial)
  | false :: _, [] => Or.inl trivial
  | true :: _, [] => Or.inr (Or.inr trivial)
  | false :: _, true :: _ => Or.inl trivial
  | true :: _, false :: _ => Or.inr (Or.inr trivial)
  | false :: s, false :: t =>
    match listLt_trichotomy s t with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg _ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)
  | true :: s, true :: t =>
    match listLt_trichotomy s t with
    | Or.inl h => Or.inl h
    | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg _ h))
    | Or.inr (Or.inr h) => Or.inr (Or.inr h)

private def below1 : List Bool → List Bool
  | [] => [false]
  | b :: s => b :: below1 s

private lemma below1_lt : ∀ s, listLt (below1 s) s
  | [] => trivial
  | false :: s => below1_lt s
  | true :: s => below1_lt s

private lemma below1_len : ∀ s, (below1 s).length = s.length + 1
  | [] => rfl
  | _ :: s => congrArg Nat.succ (below1_len s)

private def above1 : List Bool → List Bool
  | [] => [true]
  | b :: s => b :: above1 s

private lemma above1_gt : ∀ s, listLt s (above1 s)
  | [] => trivial
  | false :: s => above1_gt s
  | true :: s => above1_gt s

private lemma above1_len : ∀ s, (above1 s).length = s.length + 1
  | [] => rfl
  | _ :: s => congrArg Nat.succ (above1_len s)

private def belowN : Nat → List Bool → List Bool
  | 0, s => below1 s
  | k + 1, s => below1 (belowN k s)

private lemma belowN_lt : ∀ k s, listLt (belowN k s) s
  | 0, s => below1_lt s
  | k + 1, s => listLt_trans (below1_lt _) (belowN_lt k s)

private lemma belowN_len : ∀ k s, (belowN k s).length = s.length + k + 1
  | 0, s => by simp [belowN, below1_len]
  | k + 1, s => by simp [belowN, below1_len, belowN_len k s]; omega

private def aboveN : Nat → List Bool → List Bool
  | 0, s => above1 s
  | k + 1, s => above1 (aboveN k s)

private lemma aboveN_gt : ∀ k s, listLt s (aboveN k s)
  | 0, s => above1_gt s
  | k + 1, s => listLt_trans (aboveN_gt k s) (above1_gt _)

private lemma aboveN_len : ∀ k s, (aboveN k s).length = s.length + k + 1
  | 0, s => by simp [aboveN, above1_len]
  | k + 1, s => by simp [aboveN, above1_len, aboveN_len k s]; omega

private lemma add_mod_cancel (m a c : Nat) (hc : c < m) :
    (a + (c + m - a % m) % m) % m = c := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le c) hc
  have h1 : a % m < m := Nat.mod_lt a hm
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mod_add_mod]
  have h2 : a % m + (c + m - a % m) = c + m := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

private lemma exists_between_with_mod (m : Nat) (hm : 1 ≤ m) :
    ∀ s t c, c < m → listLt s t → ∃ u, listLt s u ∧ listLt u t ∧ u.length % m = c := by
  intro s
  induction s with
  | nil =>
    intro t c hc hst
    cases t with
    | nil => exact False.elim hst
    | cons b t' =>
      cases b with
      | false => exact False.elim hst
      | true =>
        let k := (c + m - (t'.length + 2) % m) % m
        refine ⟨true :: belowN k t', trivial, belowN_lt k t', ?_⟩
        simp only [List.length_cons, belowN_len]
        have : t'.length + k + 1 + 1 = (t'.length + 2) + k := by omega
        rw [this]
        exact add_mod_cancel m (t'.length + 2) c hc
  | cons b₁ s' ih =>
    intro t c hc hst
    cases t with
    | nil =>
      cases b₁ with
      | true => exact False.elim hst
      | false =>
        let k := (c + m - (s'.length + 2) % m) % m
        refine ⟨false :: aboveN k s', aboveN_gt k s', trivial, ?_⟩
        simp only [List.length_cons, aboveN_len]
        have : s'.length + k + 1 + 1 = (s'.length + 2) + k := by omega
        rw [this]
        exact add_mod_cancel m (s'.length + 2) c hc
    | cons b₂ t' =>
      cases b₁ with
      | false =>
        cases b₂ with
        | false =>
          let c' := (c + m - 1) % m
          have hc' : c' < m := Nat.mod_lt _ (by omega)
          rcases ih t' c' hc' hst with ⟨u, h1, h2, hlen⟩
          refine ⟨false :: u, h1, h2, ?_⟩
          simp only [List.length_cons]
          rw [Nat.add_mod, hlen, ← Nat.add_mod]
          have : c + m - 1 + 1 = c + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
        | true =>
          let k := (c + m - (s'.length + 2) % m) % m
          refine ⟨false :: aboveN k s', aboveN_gt k s', trivial, ?_⟩
          simp only [List.length_cons, aboveN_len]
          have : s'.length + k + 1 + 1 = (s'.length + 2) + k := by omega
          rw [this]
          exact add_mod_cancel m (s'.length + 2) c hc
      | true =>
        cases b₂ with
        | false => exact False.elim hst
        | true =>
          let c' := (c + m - 1) % m
          have hc' : c' < m := Nat.mod_lt _ (by omega)
          rcases ih t' c' hc' hst with ⟨u, h1, h2, hlen⟩
          refine ⟨true :: u, h1, h2, ?_⟩
          simp only [List.length_cons]
          rw [Nat.add_mod, hlen, ← Nat.add_mod]
          have : c + m - 1 + 1 = c + m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hc]

/-! ## Part 1: Consistency & Completeness of `coloredDLOTheory` -/

private lemma eval_coverDisjAux {X : Type} (M : FOStruct (coloredDLOLang X)) :
    ∀ (k : Nat) (f : Fin k → X) (env : Fin 1 → M.Carrier),
      eval M (coverDisjAux k f) env ↔
      ∃ i : Fin k, M.interp (some (f i)) (fun _ => env ⟨0, Nat.zero_lt_one⟩)
  | 0, _, _ => ⟨False.elim, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | k + 1, f, env => by
    simp only [coverDisjAux, foOr, foNot, eval, colorForm]
    rw [eval_coverDisjAux M k (fun i => f i.succ) env]
    constructor
    · intro h
      by_cases h0 : M.interp (some (f ⟨0, Nat.zero_lt_succ k⟩)) (fun _ => env ⟨0, Nat.zero_lt_one⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ k⟩, h0⟩
      · rcases h h0 with ⟨i, hi⟩
        exact ⟨i.succ, hi⟩
    · rintro ⟨i, hi⟩ h0
      cases i using Fin.cases with
      | zero => exact False.elim (h0 hi)
      | succ j => exact ⟨j, hi⟩

private lemma coloredDLO_consistent (m : Nat) (X : Type) (hm : 1 ≤ m) (he : Nonempty (Fin m ≃ X)) :
    IsConsistent (coloredDLOTheory m X) := by
  rcases he with ⟨e⟩
  let M : FOStruct (coloredDLOLang X) :=
    { Carrier := List Bool
      nonempty := ⟨[]⟩
      interp := fun r v =>
        match r with
        | none => listLt (v ⟨0, Nat.zero_lt_two⟩) (v ⟨1, Nat.one_lt_two⟩)
        | some x => (v ⟨0, Nat.zero_lt_one⟩).length % m = (e.symm x).val }
  refine ⟨M, fun σ hσ => ?_⟩
  rcases hσ with rfl | rfl | rfl | ⟨x, y, hxy, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨e', rfl⟩
  · -- Irreflexivity
    intro u h
    exact listLt_irrefl u h
  · -- Transitivity
    intro u v w huv hvw
    exact listLt_trans huv hvw
  · -- Trichotomy
    intro u v h1 h2
    rcases listLt_trichotomy u v with h | h | h
    · exact False.elim (h1 h)
    · exact False.elim (h2 h)
    · exact h
  · -- Disjointness
    intro u h
    apply h
    intro hx hy
    apply hxy
    have h1 : (e.symm x).val = (e.symm y).val := hx.symm.trans hy
    have h2 : e.symm x = e.symm y := Fin.ext h1
    exact e.symm.injective h2
  · -- No left endpoint in color x
    intro u h
    let c := (e.symm x).val
    have hc : c < m := (e.symm x).isLt
    let k := (c + m - (u.length + 1) % m) % m
    apply h (belowN k u)
    intro hne
    apply hne (belowN_lt k u)
    change (belowN k u).length % m = c
    rw [belowN_len]
    have : u.length + k + 1 = (u.length + 1) + k := by omega
    rw [this]
    exact add_mod_cancel m (u.length + 1) c hc
  · -- No right endpoint in color x
    intro u h
    let c := (e.symm x).val
    have hc : c < m := (e.symm x).isLt
    let k := (c + m - (u.length + 1) % m) % m
    apply h (aboveN k u)
    intro hne
    apply hne (aboveN_gt k u)
    change (aboveN k u).length % m = c
    rw [aboveN_len]
    have : u.length + k + 1 = (u.length + 1) + k := by omega
    rw [this]
    exact add_mod_cancel m (u.length + 1) c hc
  · -- Density of color x
    intro u w huw h
    rcases exists_between_with_mod m hm u w (e.symm x).val (e.symm x).isLt huw with ⟨v, h1, h2, h3⟩
    apply h v
    intro hne
    apply hne h1
    intro hne2
    exact hne2 h2 h3
  · -- Covering
    intro u
    rw [eval_coverDisjAux]
    refine ⟨e'.symm (e ⟨u.length % m, Nat.mod_lt _ (by omega)⟩), ?_⟩
    simp [M, snocEnv]

/-! ## Ehrenfeucht-Fraïssé Back-and-Forth Completeness -/

private def mLt {X : Type} (M : FOStruct (coloredDLOLang X)) (a b : M.Carrier) : Prop :=
  M.interp none (fun k => if k.val = 0 then a else b)

private def mCol {X : Type} (M : FOStruct (coloredDLOLang X)) (x : X) (a : M.Carrier) : Prop :=
  M.interp (some x) (fun _ => a)

private lemma eval_ltForm {X : Type} (M : FOStruct (coloredDLOLang X)) {n : Nat}
    (i j : Fin n) (env : Fin n → M.Carrier) :
    eval M (ltForm i j) env ↔ mLt M (env i) (env j) := by
  simp only [eval, ltForm, mLt]
  have h : (fun k : Fin 2 => env (if k.val = 0 then i else j)) =
      (fun k : Fin 2 => if k.val = 0 then env i else env j) := by
    funext k; rcases k with ⟨kv, klt⟩; match kv with | 0 | 1 => rfl
  exact iff_of_eq (congrArg (M.interp none) h)

private lemma model_irrefl {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) (a : M.Carrier) : ¬ mLt M a a := by
  have h := hM _ (Or.inl rfl) a
  simp only [foNot, eval, eval_ltForm, snocEnv] at h
  exact h

private lemma model_trans {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) {a b c : M.Carrier}
    (hab : mLt M a b) (hbc : mLt M b c) : mLt M a c := by
  have h := hM _ (Or.inr (Or.inl rfl)) a b c
  simp only [eval, eval_ltForm, snocEnv] at h
  exact h hab hbc

private lemma model_trich {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) (a b : M.Carrier) :
    mLt M a b ∨ a = b ∨ mLt M b a := by
  have h := hM _ (Or.inr (Or.inr (Or.inl rfl))) a b
  simp only [foOr, foNot, eval, eval_ltForm, snocEnv] at h
  by_cases h1 : mLt M a b
  · exact Or.inl h1
  · by_cases h2 : a = b
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (h h1 h2))

private lemma model_disj {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) {x y : X} (hxy : x ≠ y) (a : M.Carrier) :
    ¬ (mCol M x a ∧ mCol M y a) := by
  rintro ⟨hx, hy⟩
  have h := hM _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, y, hxy, rfl⟩)))) a
  exact h (fun f => f hx hy)

private lemma model_no_left {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) (x : X) (u : M.Carrier) :
    ∃ v, mLt M v u ∧ mCol M x v := by
  have h := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))))) u
  simp only [foEx, foAnd, foNot, eval, eval_ltForm, snocEnv] at h
  by_contra hno
  apply h
  intro v hv
  apply hno
  exact ⟨v, by
    by_contra h1; exact hv (fun hlt _ => h1 hlt), by
    by_contra h2; exact hv (fun _ hcol => h2 hcol)⟩

private lemma model_no_right {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) (x : X) (u : M.Carrier) :
    ∃ v, mLt M u v ∧ mCol M x v := by
  have h := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩)))))) u
  simp only [foEx, foAnd, foNot, eval, eval_ltForm, snocEnv] at h
  by_contra hno
  apply h
  intro v hv
  apply hno
  exact ⟨v, by
    by_contra h1; exact hv (fun hlt _ => h1 hlt), by
    by_contra h2; exact hv (fun _ hcol => h2 hcol)⟩

private lemma model_dense {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) (x : X) {u w : M.Carrier} (huw : mLt M u w) :
    ∃ v, mLt M u v ∧ mLt M v w ∧ mCol M x v := by
  have h := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))))))) u w
  simp only [foEx, foAnd, foNot, eval, eval_ltForm, snocEnv] at h
  have h' := h huw
  by_contra hno
  apply h'
  intro v hv
  apply hno
  refine ⟨v, ?_, ?_, ?_⟩
  · by_contra h1; exact hv (fun hlt _ => h1 hlt)
  · by_contra h2; exact hv (fun _ hrest => hrest (fun hlt _ => h2 hlt))
  · by_contra h3; exact hv (fun _ hrest => hrest (fun _ hcol => h3 hcol))

private lemma model_cover {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) (e : Fin m ≃ X) (u : M.Carrier) :
    ∃ x : X, mCol M x u := by
  have h := hM _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, rfl⟩))))))) u
  rw [eval_coverDisjAux] at h
  rcases h with ⟨i, hi⟩
  exact ⟨e i, hi⟩

private lemma exists_max_in_fin {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) :
    ∀ (n : Nat) (env : Fin n → M.Carrier) (P : Fin n → Prop),
      (∃ i, P i) → ∃ i, P i ∧ ∀ j, P j → mLt M (env j) (env i) ∨ env j = env i := by
  intro n
  induction n with
  | zero => intro _ _ ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    intro env P ⟨i0, hi0⟩
    by_cases hprev : ∃ i : Fin n, P i.castSucc
    · rcases ih (fun i => env i.castSucc) (fun i => P i.castSucc) hprev with ⟨imax, himaxP, himax⟩
      by_cases hlast : P (Fin.last n)
      · rcases model_trich hM (env imax.castSucc) (env (Fin.last n)) with hlt | heq | hgt
        · refine ⟨Fin.last n, hlast, fun j hj => ?_⟩
          refine Fin.lastCases (fun _ => Or.inr rfl) (fun k hk => ?_) j hj
          rcases himax k hk with h1 | h1
          · exact Or.inl (model_trans hM h1 hlt)
          · rw [h1]; exact Or.inl hlt
        · refine ⟨Fin.last n, hlast, fun j hj => ?_⟩
          refine Fin.lastCases (fun _ => Or.inr rfl) (fun k hk => ?_) j hj
          rw [← heq]; exact himax k hk
        · refine ⟨imax.castSucc, himaxP, fun j hj => ?_⟩
          refine Fin.lastCases (fun _ => Or.inl hgt) (fun k hk => himax k hk) j hj
      · refine ⟨imax.castSucc, himaxP, fun j hj => ?_⟩
        refine Fin.lastCases (fun h => False.elim (hlast h)) (fun k hk => himax k hk) j hj
    · refine ⟨Fin.last n, ?_, fun j hj => ?_⟩
      · refine Fin.lastCases (fun h => h) (fun k hk => False.elim (hprev ⟨k, hk⟩)) i0 hi0
      · refine Fin.lastCases (fun _ => Or.inr rfl) (fun k hk => False.elim (hprev ⟨k, hk⟩)) j hj

private lemma exists_min_in_fin {m : Nat} {X : Type} {M : FOStruct (coloredDLOLang X)}
    (hM : Models M (coloredDLOTheory m X)) :
    ∀ (n : Nat) (env : Fin n → M.Carrier) (P : Fin n → Prop),
      (∃ i, P i) → ∃ i, P i ∧ ∀ j, P j → mLt M (env i) (env j) ∨ env i = env j := by
  intro n
  induction n with
  | zero => intro _ _ ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    intro env P ⟨i0, hi0⟩
    by_cases hprev : ∃ i : Fin n, P i.castSucc
    · rcases ih (fun i => env i.castSucc) (fun i => P i.castSucc) hprev with ⟨imin, himinP, himin⟩
      by_cases hlast : P (Fin.last n)
      · rcases model_trich hM (env (Fin.last n)) (env imin.castSucc) with hlt | heq | hgt
        · refine ⟨Fin.last n, hlast, fun j hj => ?_⟩
          refine Fin.lastCases (fun _ => Or.inr rfl) (fun k hk => ?_) j hj
          rcases himin k hk with h1 | h1
          · exact Or.inl (model_trans hM hlt h1)
          · rw [← h1]; exact Or.inl hlt
        · refine ⟨Fin.last n, hlast, fun j hj => ?_⟩
          refine Fin.lastCases (fun _ => Or.inr rfl) (fun k hk => ?_) j hj
          rw [heq]; exact himin k hk
        · refine ⟨imin.castSucc, himinP, fun j hj => ?_⟩
          refine Fin.lastCases (fun _ => Or.inl hgt) (fun k hk => himin k hk) j hj
      · refine ⟨imin.castSucc, himinP, fun j hj => ?_⟩
        refine Fin.lastCases (fun h => False.elim (hlast h)) (fun k hk => himin k hk) j hj
    · refine ⟨Fin.last n, ?_, fun j hj => ?_⟩
      · refine Fin.lastCases (fun h => h) (fun k hk => False.elim (hprev ⟨k, hk⟩)) i0 hi0
      · refine Fin.lastCases (fun _ => Or.inr rfl) (fun k hk => False.elim (hprev ⟨k, hk⟩)) j hj

private def PartialIso {X : Type} (M₁ M₂ : FOStruct (coloredDLOLang X)) {n : Nat}
    (env₁ : Fin n → M₁.Carrier) (env₂ : Fin n → M₂.Carrier) : Prop :=
  (∀ i j, mLt M₁ (env₁ i) (env₁ j) ↔ mLt M₂ (env₂ i) (env₂ j)) ∧
  (∀ i j, env₁ i = env₁ j ↔ env₂ i = env₂ j) ∧
  (∀ i x, mCol M₁ x (env₁ i) ↔ mCol M₂ x (env₂ i))

private lemma back_and_forth_step {m : Nat} {X : Type}
    {M₁ M₂ : FOStruct (coloredDLOLang X)}
    (hM₁ : Models M₁ (coloredDLOTheory m X)) (hM₂ : Models M₂ (coloredDLOTheory m X))
    (e : Fin m ≃ X) {n : Nat}
    {env₁ : Fin n → M₁.Carrier} {env₂ : Fin n → M₂.Carrier}
    (hiso : PartialIso M₁ M₂ env₁ env₂) (a₁ : M₁.Carrier) :
    ∃ a₂ : M₂.Carrier, PartialIso M₁ M₂ (snocEnv env₁ a₁) (snocEnv env₂ a₂) := by
  by_cases heq : ∃ i : Fin n, env₁ i = a₁
  · rcases heq with ⟨i0, hi0⟩
    refine ⟨env₂ i0, ?_, ?_, ?_⟩
    · intro i j
      by_cases hi : i.val < n <;> by_cases hj : j.val < n
      · simp only [snocEnv, dif_pos hi, dif_pos hj]; exact hiso.1 _ _
      · simp only [snocEnv, dif_pos hi, dif_neg hj, ← hi0]; exact hiso.1 _ i0
      · simp only [snocEnv, dif_neg hi, dif_pos hj, ← hi0]; exact hiso.1 i0 _
      · simp only [snocEnv, dif_neg hi, dif_neg hj]
        exact ⟨fun h => False.elim (model_irrefl hM₁ _ h), fun h => False.elim (model_irrefl hM₂ _ h)⟩
    · intro i j
      by_cases hi : i.val < n <;> by_cases hj : j.val < n
      · simp only [snocEnv, dif_pos hi, dif_pos hj]; exact hiso.2.1 _ _
      · simp only [snocEnv, dif_pos hi, dif_neg hj, ← hi0]; exact hiso.2.1 _ i0
      · simp only [snocEnv, dif_neg hi, dif_pos hj, ← hi0]; exact hiso.2.1 i0 _
      · simp only [snocEnv, dif_neg hi, dif_neg hj]
    · intro i x
      by_cases hi : i.val < n
      · simp only [snocEnv, dif_pos hi]; exact hiso.2.2 _ x
      · simp only [snocEnv, dif_neg hi, ← hi0]; exact hiso.2.2 i0 x
  · rcases model_cover hM₁ e a₁ with ⟨x0, hx0⟩
    have hpick : ∃ a₂ : M₂.Carrier, mCol M₂ x0 a₂ ∧
        (∀ i, mLt M₁ (env₁ i) a₁ → mLt M₂ (env₂ i) a₂) ∧
        (∀ i, mLt M₁ a₁ (env₁ i) → mLt M₂ a₂ (env₂ i)) := by
      by_cases hL : ∃ i, mLt M₁ (env₁ i) a₁
      · rcases exists_max_in_fin hM₁ n env₁ (fun i => mLt M₁ (env₁ i) a₁) hL with ⟨iL, hiL, hmaxL⟩
        by_cases hR : ∃ i, mLt M₁ a₁ (env₁ i)
        · rcases exists_min_in_fin hM₁ n env₁ (fun i => mLt M₁ a₁ (env₁ i)) hR with ⟨iR, hiR, hminR⟩
          have hLR : mLt M₂ (env₂ iL) (env₂ iR) := (hiso.1 iL iR).mp (model_trans hM₁ hiL hiR)
          rcases model_dense hM₂ x0 hLR with ⟨a₂, h1, h2, hcol⟩
          refine ⟨a₂, hcol, fun j hj => ?_, fun j hj => ?_⟩
          · rcases hmaxL j hj with hlt | heqj
            · exact model_trans hM₂ ((hiso.1 j iL).mp hlt) h1
            · rw [(hiso.2.1 j iL).mp heqj]; exact h1
          · rcases hminR j hj with hlt | heqj
            · exact model_trans hM₂ h2 ((hiso.1 iR j).mp hlt)
            · rw [← (hiso.2.1 iR j).mp heqj]; exact h2
        · rcases model_no_right hM₂ x0 (env₂ iL) with ⟨a₂, h1, hcol⟩
          refine ⟨a₂, hcol, fun j hj => ?_, fun j hj => False.elim (hR ⟨j, hj⟩)⟩
          rcases hmaxL j hj with hlt | heqj
          · exact model_trans hM₂ ((hiso.1 j iL).mp hlt) h1
          · rw [(hiso.2.1 j iL).mp heqj]; exact h1
      · by_cases hR : ∃ i, mLt M₁ a₁ (env₁ i)
        · rcases exists_min_in_fin hM₁ n env₁ (fun i => mLt M₁ a₁ (env₁ i)) hR with ⟨iR, hiR, hminR⟩
          rcases model_no_left hM₂ x0 (env₂ iR) with ⟨a₂, h2, hcol⟩
          refine ⟨a₂, hcol, fun j hj => False.elim (hL ⟨j, hj⟩), fun j hj => ?_⟩
          rcases hminR j hj with hlt | heqj
          · exact model_trans hM₂ h2 ((hiso.1 iR j).mp hlt)
          · rw [← (hiso.2.1 iR j).mp heqj]; exact h2
        · rcases M₂.nonempty with ⟨u0⟩
          rcases model_no_left hM₂ x0 u0 with ⟨a₂, _, hcol⟩
          exact ⟨a₂, hcol, fun j hj => False.elim (hL ⟨j, hj⟩), fun j hj => False.elim (hR ⟨j, hj⟩)⟩
    rcases hpick with ⟨a₂, ha₂_col, ha₂_L, ha₂_R⟩
    have hlt_left : ∀ j : Fin n, mLt M₁ (env₁ j) a₁ ↔ mLt M₂ (env₂ j) a₂ := by
      intro j
      constructor
      · exact ha₂_L j
      · intro h2
        rcases model_trich hM₁ (env₁ j) a₁ with h1 | h1 | h1
        · exact h1
        · exact False.elim (heq ⟨j, h1⟩)
        · exact False.elim (model_irrefl hM₂ _ (model_trans hM₂ h2 (ha₂_R j h1)))
    have hlt_right : ∀ j : Fin n, mLt M₁ a₁ (env₁ j) ↔ mLt M₂ a₂ (env₂ j) := by
      intro j
      constructor
      · exact ha₂_R j
      · intro h2
        rcases model_trich hM₁ a₁ (env₁ j) with h1 | h1 | h1
        · exact h1
        · exact False.elim (heq ⟨j, h1.symm⟩)
        · exact False.elim (model_irrefl hM₂ _ (model_trans hM₂ (ha₂_L j h1) h2))
    have hne₂ : ∀ j : Fin n, env₂ j ≠ a₂ := by
      intro j h2
      rcases model_trich hM₁ (env₁ j) a₁ with h1 | h1 | h1
      · exact model_irrefl hM₂ _ (h2 ▸ ha₂_L j h1)
      · exact heq ⟨j, h1⟩
      · exact model_irrefl hM₂ _ (h2 ▸ ha₂_R j h1)
    refine ⟨a₂, ?_, ?_, ?_⟩
    · intro i j
      by_cases hi : i.val < n <;> by_cases hj : j.val < n
      · simp only [snocEnv, dif_pos hi, dif_pos hj]; exact hiso.1 _ _
      · simp only [snocEnv, dif_pos hi, dif_neg hj]; exact hlt_left _
      · simp only [snocEnv, dif_neg hi, dif_pos hj]; exact hlt_right _
      · simp only [snocEnv, dif_neg hi, dif_neg hj]
        exact ⟨fun h => False.elim (model_irrefl hM₁ _ h), fun h => False.elim (model_irrefl hM₂ _ h)⟩
    · intro i j
      by_cases hi : i.val < n <;> by_cases hj : j.val < n
      · simp only [snocEnv, dif_pos hi, dif_pos hj]; exact hiso.2.1 _ _
      · simp only [snocEnv, dif_pos hi, dif_neg hj]
        exact ⟨fun h => False.elim (heq ⟨_, h⟩), fun h => False.elim (hne₂ _ h)⟩
      · simp only [snocEnv, dif_neg hi, dif_pos hj]
        exact ⟨fun h => False.elim (heq ⟨_, h.symm⟩), fun h => False.elim (hne₂ _ h.symm)⟩
      · simp only [snocEnv, dif_neg hi, dif_neg hj]
    · intro i x
      by_cases hi : i.val < n
      · simp only [snocEnv, dif_pos hi]; exact hiso.2.2 _ x
      · simp only [snocEnv, dif_neg hi]
        constructor
        · intro hx1
          by_cases hxx : x = x0
          · rw [hxx]; exact ha₂_col
          · exact False.elim (model_disj hM₁ hxx a₁ ⟨hx1, hx0⟩)
        · intro hx2
          by_cases hxx : x = x0
          · rw [hxx]; exact hx0
          · exact False.elim (model_disj hM₂ hxx a₂ ⟨hx2, ha₂_col⟩)

private lemma ef_equiv {m : Nat} {X : Type}
    {M₁ M₂ : FOStruct (coloredDLOLang X)}
    (hM₁ : Models M₁ (coloredDLOTheory m X)) (hM₂ : Models M₂ (coloredDLOTheory m X))
    (e : Fin m ≃ X) :
    ∀ {n : Nat} (φ : FOFormula (coloredDLOLang X) n)
      (env₁ : Fin n → M₁.Carrier) (env₂ : Fin n → M₂.Carrier),
      PartialIso M₁ M₂ env₁ env₂ → (eval M₁ φ env₁ ↔ eval M₂ φ env₂)
  | _, FOFormula.eq i j, _, _, hiso => hiso.2.1 i j
  | _, FOFormula.rel none args, env₁, env₂, hiso => by
    let i0 : Fin 2 := ⟨0, by decide⟩
    let i1 : Fin 2 := ⟨1, by decide⟩
    have h1 : (fun k : Fin 2 => env₁ (args k)) =
        (fun k : Fin 2 => if k.val = 0 then env₁ (args i0) else env₁ (args i1)) := by
      funext k; rcases k with ⟨kv, klt⟩; match kv with | 0 | 1 => rfl
    have h2 : (fun k : Fin 2 => env₂ (args k)) =
        (fun k : Fin 2 => if k.val = 0 then env₂ (args i0) else env₂ (args i1)) := by
      funext k; rcases k with ⟨kv, klt⟩; match kv with | 0 | 1 => rfl
    have he1 : M₁.interp none (fun k => env₁ (args k)) = mLt M₁ (env₁ (args i0)) (env₁ (args i1)) :=
      congrArg (M₁.interp none) h1
    have he2 : M₂.interp none (fun k => env₂ (args k)) = mLt M₂ (env₂ (args i0)) (env₂ (args i1)) :=
      congrArg (M₂.interp none) h2
    exact (iff_of_eq he1).trans ((hiso.1 (args i0) (args i1)).trans (iff_of_eq he2.symm))
  | _, FOFormula.rel (some x) args, env₁, env₂, hiso => by
    let i0 : Fin 1 := ⟨0, by decide⟩
    have h1 : (fun k : Fin 1 => env₁ (args k)) = (fun _ => env₁ (args i0)) := by
      funext k; rcases k with ⟨kv, klt⟩; match kv with | 0 => rfl
    have h2 : (fun k : Fin 1 => env₂ (args k)) = (fun _ => env₂ (args i0)) := by
      funext k; rcases k with ⟨kv, klt⟩; match kv with | 0 => rfl
    have he1 : M₁.interp (some x) (fun k => env₁ (args k)) = mCol M₁ x (env₁ (args i0)) :=
      congrArg (M₁.interp (some x)) h1
    have he2 : M₂.interp (some x) (fun k => env₂ (args k)) = mCol M₂ x (env₂ (args i0)) :=
      congrArg (M₂.interp (some x)) h2
    exact (iff_of_eq he1).trans ((hiso.2.2 (args i0) x).trans (iff_of_eq he2.symm))
  | _, FOFormula.bot, _, _, _ => Iff.rfl
  | _, FOFormula.imp φ ψ, env₁, env₂, hiso =>
    imp_congr (ef_equiv hM₁ hM₂ e φ env₁ env₂ hiso) (ef_equiv hM₁ hM₂ e ψ env₁ env₂ hiso)
  | _, FOFormula.all φ, env₁, env₂, hiso => by
    constructor
    · intro h1 a₂
      have hiso' : PartialIso M₂ M₁ env₂ env₁ :=
        ⟨fun i j => (hiso.1 i j).symm, fun i j => (hiso.2.1 i j).symm, fun i x => (hiso.2.2 i x).symm⟩
      rcases back_and_forth_step hM₂ hM₁ e hiso' a₂ with ⟨a₁, hiso2⟩
      have hiso2' : PartialIso M₁ M₂ (snocEnv env₁ a₁) (snocEnv env₂ a₂) :=
        ⟨fun i j => (hiso2.1 i j).symm, fun i j => (hiso2.2.1 i j).symm, fun i x => (hiso2.2.2 i x).symm⟩
      exact (ef_equiv hM₁ hM₂ e φ _ _ hiso2').mp (h1 a₁)
    · intro h2 a₁
      rcases back_and_forth_step hM₁ hM₂ e hiso a₁ with ⟨a₂, hiso2⟩
      exact (ef_equiv hM₁ hM₂ e φ _ _ hiso2).mpr (h2 a₂)

private lemma part1 (m : Nat) (X : Type) (hm : 1 ≤ m) (he : Nonempty (Fin m ≃ X)) :
    IsConsistent (coloredDLOTheory m X) ∧ IsComplete (coloredDLOTheory m X) := by
  have hcons := coloredDLO_consistent m X hm he
  refine ⟨hcons, hcons, fun σ => ?_⟩
  rcases hcons with ⟨M₀, hM₀⟩
  rcases he with ⟨e⟩
  by_cases hsat : ModelsSentence M₀ σ
  · left
    intro M hM
    exact (ef_equiv hM₀ hM e σ Fin.elim0 Fin.elim0
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩).mp hsat
  · right
    intro M hM hMσ
    exact hsat ((ef_equiv hM₀ hM e σ Fin.elim0 Fin.elim0
      ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩).mpr hMσ)

/-! ## Part 2: Symmetry and Periodic Order-Rigidity -/

private lemma rename_coverDisjAux {X : Type} (σ : Equiv.Perm X) :
    ∀ (k : Nat) (f : Fin k → X),
      renameFormula (coloredDLOLangIso σ) (coverDisjAux k f) =
      coverDisjAux k (fun i => σ (f i))
  | 0, _ => rfl
  | k + 1, f => by
    simp only [coverDisjAux, foOr, foNot, renameFormula]
    rw [rename_coverDisjAux σ k (fun i => f i.succ)]
    rfl

private lemma optionPerm_none {X : Type} (σ : Equiv.Perm X) : optionPerm σ none = none := rfl
private lemma optionPerm_some {X : Type} (σ : Equiv.Perm X) (x : X) :
    optionPerm σ (some x) = some (σ x) := rfl
private lemma optionPerm_symm_some {X : Type} (σ : Equiv.Perm X) (x : X) :
    (optionPerm σ).symm (some x) = some (σ.symm x) := rfl

private lemma rename_coloredDLOTheory (m : Nat) (X : Type) (σ : Equiv.Perm X) :
    renameTheory (coloredDLOLangIso σ) (coloredDLOTheory m X) = coloredDLOTheory m X := by
  funext τ
  apply propext
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    rcases hφ with rfl | rfl | rfl | ⟨x, y, hxy, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨e, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨σ x, σ y, fun h => hxy (σ.injective h), rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ x, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ x, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ x, rfl⟩))))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.trans σ, ?_⟩))))))
      simp only [coverSentence, renameFormula]
      rw [rename_coverDisjAux]
      rfl
  · intro hτ
    rcases hτ with rfl | rfl | rfl | ⟨x, y, hxy, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inl ⟨σ.symm x, σ.symm y, fun h => hxy (σ.symm.injective h), rfl⟩))), ?_⟩
      change FOFormula.all (foNot (foAnd (colorForm (σ (σ.symm x)) _) (colorForm (σ (σ.symm y)) _))) = _
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ.symm x, rfl⟩)))), ?_⟩
      change FOFormula.all (foEx (foAnd (ltForm _ _) (colorForm (σ (σ.symm x)) _))) = _
      rw [Equiv.apply_symm_apply]
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ.symm x, rfl⟩))))), ?_⟩
      change FOFormula.all (foEx (foAnd (ltForm _ _) (colorForm (σ (σ.symm x)) _))) = _
      rw [Equiv.apply_symm_apply]
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ.symm x, rfl⟩)))))), ?_⟩
      change FOFormula.all (FOFormula.all (FOFormula.imp (ltForm _ _) (foEx (foAnd (ltForm _ _) (foAnd (ltForm _ _) (colorForm (σ (σ.symm x)) _)))))) = _
      rw [Equiv.apply_symm_apply]
    · refine ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e.trans σ.symm, rfl⟩)))))), ?_⟩
      simp only [coverSentence, renameFormula]
      rw [rename_coverDisjAux]
      have : (fun i => σ ((e.trans σ.symm) i)) = e := by
        funext i; simp
      rw [this]

private lemma iterFn_strict_mono {α : Type} {lt : α → α → Prop}
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    {f : α → α} (hmono : ∀ a b, lt a b → lt (f a) (f b)) :
    ∀ k : Nat, 0 < k → ∀ a : α, lt a (f a) → lt a (iterFn f k a)
  | 0, hk, _, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, _, ha => ha
  | k + 2, _, a, ha => by
    have ih := iterFn_strict_mono htrans hmono (k + 1) (Nat.succ_pos k) (f a) (hmono a (f a) ha)
    exact htrans a (f a) (iterFn f (k + 2) a) ha ih

private lemma finite_order_equiv_refl {m : Nat} {X : Type} {σ : Equiv.Perm X}
    (hfin : HasFiniteOrderEquivModel (m := m) σ) : σ = Equiv.refl X := by
  rcases hfin with ⟨M, π, k, hM, hk, hiter, htransp⟩
  have hinterp : (transportStruct (coloredDLOLangIso σ) M π).interp = M.interp := by
    cases M with | mk C ne interp =>
    injection htransp
  have hpi_lt : ∀ a b : M.Carrier, mLt M a b → mLt M (π a) (π b) := by
    intro a b hab
    have heq : (transportStruct (coloredDLOLangIso σ) M π).interp none
        (fun j => if j.val = 0 then π a else π b) =
        M.interp none (fun j => if j.val = 0 then π a else π b) :=
      congrFun (congrFun hinterp none) _
    have hL : (transportStruct (coloredDLOLangIso σ) M π).interp none
        (fun j => if j.val = 0 then π a else π b) = mLt M a b := by
      simp only [transportStruct, coloredDLOLangIso, optionPerm, mLt]
      congr 1
      funext j
      rcases j with ⟨jv, jlt⟩
      match jv with
      | 0 => simp
      | 1 => simp
    rw [hL] at heq
    exact heq.mp hab
  have hpi_id : ∀ u : M.Carrier, π u = u := by
    intro u
    rcases model_trich hM u (π u) with hlt | heq | hgt
    · have h1 := iterFn_strict_mono (lt := mLt M) (f := π) (fun _ _ _ => model_trans hM) hpi_lt k hk u hlt
      rw [hiter u] at h1
      exact False.elim (model_irrefl hM u h1)
    · exact heq.symm
    · have hpi_inv_lt : ∀ a b : M.Carrier, mLt M a b → mLt M (π.symm a) (π.symm b) := by
        intro a b hab
        rcases model_trich hM (π.symm a) (π.symm b) with h | h | h
        · exact h
        · have := congrArg π h
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
          rw [this] at hab
          exact False.elim (model_irrefl hM _ hab)
        · have := hpi_lt _ _ h
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
          exact False.elim (model_irrefl hM _ (model_trans hM hab this))
      have hgt' : mLt M (π u) (π.symm (π u)) := by rwa [Equiv.symm_apply_apply]
      have hiter_inv : ∀ v : M.Carrier, iterFn π.symm k v = v := by
        intro v
        have hstep : ∀ n (w : M.Carrier), iterFn π n (iterFn π.symm n w) = w := by
          intro n
          induction n with
          | zero => intro w; rfl
          | succ n ihn =>
            intro w
            have hcomm : ∀ j (z : M.Carrier), iterFn π j (π z) = π (iterFn π j z) := by
              intro j
              induction j with
              | zero => intro z; rfl
              | succ j ihj => intro z; exact ihj (π z)
            change iterFn π n (π (iterFn π.symm n (π.symm w))) = w
            rw [hcomm, ihn (π.symm w), Equiv.apply_symm_apply]
        have h1 := hstep k v
        rw [hiter] at h1
        exact h1
      have h1 := iterFn_strict_mono (lt := mLt M) (f := π.symm) (fun _ _ _ => model_trans hM) hpi_inv_lt k hk (π u) hgt'
      rw [hiter_inv] at h1
      exact False.elim (model_irrefl hM _ h1)
  ext x
  rcases M.nonempty with ⟨u0⟩
  rcases model_no_left hM x u0 with ⟨u, _, hu_col⟩
  have heq : (transportStruct (coloredDLOLangIso σ) M π).interp (some (σ x)) (fun _ => u) =
      M.interp (some (σ x)) (fun _ => u) :=
    congrFun (congrFun hinterp (some (σ x))) _
  have hL : (transportStruct (coloredDLOLangIso σ) M π).interp (some (σ x)) (fun _ => u) =
      mCol M x u := by
    simp only [transportStruct, coloredDLOLangIso, mCol]
    have hpi_symm : π.symm u = u := by
      have := congrArg π.symm (hpi_id u)
      simpa using this.symm
    simp only [hpi_symm]
    change M.interp (some (σ.symm (σ x))) (fun _ => u) = M.interp (some x) (fun _ => u)
    rw [Equiv.symm_apply_apply]
  rw [hL] at heq
  have hu_col2 : mCol M (σ x) u := heq.mp hu_col
  by_contra hne
  exact model_disj hM hne u ⟨hu_col2, hu_col⟩

/-! ## Part 3: Impossibility of Equivariant Complete Selector -/

private lemma part3 (m : Nat) (X : Type) (hm : 2 ≤ m) (he : Nonempty (Fin m ≃ X)) :
    EquivariantCompleteSelector X → False := by
  intro sel
  rcases he with ⟨e⟩
  let x0 : X := e ⟨0, by omega⟩
  let x1 : X := e ⟨1, by omega⟩
  have hx01 : x0 ≠ x1 := by
    intro h
    have h1 : (0 : Nat) = 1 := congrArg Fin.val (e.injective h)
    omega
  let swapFun : X → X := fun x =>
    if Classical.propDecidable (x = x0) |>.decide then x1
    else if Classical.propDecidable (x = x1) |>.decide then x0
    else x
  have hswap_inv : ∀ x, swapFun (swapFun x) = x := by
    intro x
    by_cases h0 : x = x0
    · subst h0
      simp [swapFun, hx01.symm]
    · by_cases h1 : x = x1
      · subst h1
        simp [swapFun]
      · simp [swapFun, h0, h1]
  let σ : Equiv.Perm X :=
    { toFun := swapFun
      invFun := swapFun
      left_inv := hswap_inv
      right_inv := hswap_inv }
  have hcomp := (part1 m X (by omega) ⟨e⟩).2
  have hinv := rename_coloredDLOTheory m X σ
  rcases sel.equivariant (coloredDLOTheory m X) hcomp σ 2 (by decide) hswap_inv hinv with
    ⟨π, hπ_iter, hπ_tr⟩
  have hfin : HasFiniteOrderEquivModel (m := m) σ :=
    ⟨sel.choose (coloredDLOTheory m X) hcomp, π, 2,
     sel.choose_models (coloredDLOTheory m X) hcomp, by decide, hπ_iter, hπ_tr⟩
  have hrefl := finite_order_equiv_refl hfin
  have h0 : σ x0 = x0 := congrArg (fun f : Equiv.Perm X => f x0) hrefl
  have h1 : σ x0 = x1 := by simp [σ, swapFun]
  exact hx01 (h0.symm.trans h1)

/-! ## Part 4: Deterministic Lindenbaum Completion for Complete Theories -/

private lemma lindenbaumStage_entails {L : RelLang} (enum : Nat → FOSentence L)
    {T : FOTheory L} (hT : IsComplete T) :
    ∀ n σ, lindenbaumStage enum T n σ → Entails T σ := by
  intro n
  induction n with
  | zero =>
    intro σ hσ M hM
    exact hM σ hσ
  | succ n ih =>
    intro σ hσ
    rcases hσ with hprev | ⟨rfl, hcons⟩
    · exact ih σ hprev
    · rcases hT.2 (enum n) with hent | hnot
      · exact hent
      · rcases hcons with ⟨M, hM⟩
        have hMT : Models M T := by
          intro τ hτ
          have hstage : ∀ k, lindenbaumStage enum T k τ := by
            intro k
            induction k with
            | zero => exact hτ
            | succ k ihk => exact Or.inl ihk
          exact hM τ (Or.inl (hstage n))
        exact False.elim (hnot M hMT (hM (enum n) (Or.inr rfl)))

private lemma part4 (L : RelLang) (enum : Nat → FOSentence L) (T : FOTheory L)
    (hsurj : Function.Surjective enum) (hT : IsComplete T) :
    (∀ σ, T σ → canonComplete enum T σ) ∧
    IsComplete (canonComplete enum T) ∧
    (∀ σ, canonComplete enum T σ ↔ Entails T σ) := by
  have hiff : ∀ σ, canonComplete enum T σ ↔ Entails T σ := by
    intro σ
    constructor
    · rintro ⟨n, hn⟩
      exact lindenbaumStage_entails enum hT n σ hn
    · intro hent
      rcases hsurj σ with ⟨n, rfl⟩
      refine ⟨n + 1, Or.inr ⟨rfl, ?_⟩⟩
      rcases hT.1 with ⟨M, hM⟩
      refine ⟨M, fun τ hτ => ?_⟩
      rcases hτ with hstage | rfl
      · exact lindenbaumStage_entails enum hT n τ hstage M hM
      · exact hent M hM
  refine ⟨fun σ hσ => ⟨0, hσ⟩, ?_, hiff⟩
  have hmodels : ∀ M, Models M (canonComplete enum T) ↔ Models M T := by
    intro M
    constructor
    · intro hM σ hσ
      exact hM σ ⟨0, hσ⟩
    · intro hM σ hσ
      exact (hiff σ).mp hσ M hM
  refine ⟨?_, fun σ => ?_⟩
  · rcases hT.1 with ⟨M, hM⟩
    exact ⟨M, (hmodels M).mpr hM⟩
  · rcases hT.2 σ with h | h
    · exact Or.inl fun M hM => h M ((hmodels M).mp hM)
    · exact Or.inr fun M hM => h M ((hmodels M).mp hM)

/-! ## Part 5: Incomplete Theories and Ultrafilters -/

private lemma part5 :
    (∀ (B : BoolAlg) (M : FOStruct (boolLang B)),
      Models M (ultrafilterTheory B) →
      ∀ u : M.Carrier, IsUltrafilter B (fun b => M.interp b (fun _ => u))) ∧
    (∀ (B : BoolAlg) (U : B.Carrier → Prop),
      IsUltrafilter B U →
      ∃ M : FOStruct (boolLang B), Models M (ultrafilterTheory B) ∧
        ∃ u : M.Carrier, ∀ b, M.interp b (fun _ => u) ↔ U b) ∧
    (IsConsistent (ultrafilterTheory boolAlg4) ∧ ¬ IsComplete (ultrafilterTheory boolAlg4)) := by
  have h1 : ∀ (B : BoolAlg) (M : FOStruct (boolLang B)),
      Models M (ultrafilterTheory B) →
      ∀ u : M.Carrier, IsUltrafilter B (fun b => M.interp b (fun _ => u)) := by
    intro B M hM u
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hM _ (Or.inl rfl) u
    · exact hM _ (Or.inr (Or.inl rfl)) u
    · intro a b ha hb
      exact hM _ (Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩))) u ha hb
    · intro a b ha
      exact hM _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, rfl⟩)))) u ha
    · intro a
      have h := hM _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))) u
      by_cases ha : M.interp a (fun _ => u)
      · exact Or.inl ha
      · exact Or.inr (h ha)
  have h2 : ∀ (B : BoolAlg) (U : B.Carrier → Prop),
      IsUltrafilter B U →
      ∃ M : FOStruct (boolLang B), Models M (ultrafilterTheory B) ∧
        ∃ u : M.Carrier, ∀ b, M.interp b (fun _ => u) ↔ U b := by
    intro B U hU
    let M : FOStruct (boolLang B) :=
      { Carrier := PUnit
        nonempty := ⟨PUnit.unit⟩
        interp := fun b _ => U b }
    refine ⟨M, fun σ hσ => ?_, PUnit.unit, fun _ => Iff.rfl⟩
    rcases hσ with rfl | rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, rfl⟩
    · intro _; exact hU.1
    · intro _ h; exact hU.2.1 h
    · intro _ ha hb; exact hU.2.2.1 a b ha hb
    · intro _ ha; exact hU.2.2.2.1 a b ha
    · intro _ hna
      rcases hU.2.2.2.2 a with ha | hc
      · exact False.elim (hna ha)
      · exact hc
  refine ⟨h1, h2, ?_, ?_⟩
  · have hU1 : IsUltrafilter boolAlg4 (fun p => p.1 = true) :=
      ⟨rfl, by decide,
       fun p q hp hq => by cases p; cases q; change (_ && _) = true; rw [hp, hq]; rfl,
       fun p q hp => by cases p; cases q; change (_ || _) = true; rw [hp]; rfl,
       fun ⟨a, _⟩ => by cases a <;> simp [boolAlg4]⟩
    rcases h2 boolAlg4 _ hU1 with ⟨M₁, hM₁, _⟩
    exact ⟨M₁, hM₁⟩
  · intro hcomp
    let M₁ : FOStruct (boolLang boolAlg4) :=
      { Carrier := PUnit
        nonempty := ⟨PUnit.unit⟩
        interp := fun p _ => p.1 = true }
    let M₂ : FOStruct (boolLang boolAlg4) :=
      { Carrier := PUnit
        nonempty := ⟨PUnit.unit⟩
        interp := fun p _ => p.2 = true }
    have hM₁ : Models M₁ (ultrafilterTheory boolAlg4) := by
      intro σ hσ
      rcases hσ with rfl | rfl | ⟨⟨a, _⟩, ⟨c, _⟩, rfl⟩ | ⟨⟨a, _⟩, ⟨c, _⟩, rfl⟩ | ⟨⟨a, _⟩, rfl⟩
      · intro _; rfl
      · intro _ h; exact Bool.false_ne_true h
      · intro _ (ha : a = true) (hc : c = true); change (a && c) = true; rw [ha, hc]; rfl
      · intro _ (ha : a = true); change (a || c) = true; rw [ha]; rfl
      · intro _ hna; cases a
        · exact rfl
        · exact False.elim (hna rfl)
    have hM₂ : Models M₂ (ultrafilterTheory boolAlg4) := by
      intro σ hσ
      rcases hσ with rfl | rfl | ⟨⟨_, b⟩, ⟨_, d⟩, rfl⟩ | ⟨⟨_, b⟩, ⟨_, d⟩, rfl⟩ | ⟨⟨_, b⟩, rfl⟩
      · intro _; rfl
      · intro _ h; exact Bool.false_ne_true h
      · intro _ (hb : b = true) (hd : d = true); change (b && d) = true; rw [hb, hd]; rfl
      · intro _ (hb : b = true); change (b || d) = true; rw [hb]; rfl
      · intro _ hnb; cases b
        · exact rfl
        · exact False.elim (hnb rfl)
    let σ : FOSentence (boolLang boolAlg4) := FOFormula.all (boolPred (true, false))
    rcases hcomp.2 σ with hpos | hneg
    · exact Bool.false_ne_true (hpos M₂ hM₂ PUnit.unit)
    · exact hneg M₁ hM₁ (fun _ => rfl)

end OMA.S_mo_356801

theorem OMA.solution : type_of% @OMA.S_mo_356801.main :=
  ⟨OMA.S_mo_356801.part1,
   fun m X σ => ⟨OMA.S_mo_356801.rename_coloredDLOTheory m X σ,
     fun _ _ hfin => OMA.S_mo_356801.finite_order_equiv_refl hfin⟩,
   OMA.S_mo_356801.part3,
   OMA.S_mo_356801.part4,
   OMA.S_mo_356801.part5⟩
