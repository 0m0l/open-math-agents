import OMAStatements.S_mo_158065

namespace Mo158065Proof

open FirstOrder
open OMA.S_mo_158065

/-! ### Part 1: Marked directed graphs and isomorphisms -/

structure MDigraph where
  V : Type
  E : V → V → Prop
  R : V → Prop
  fin : Fintype V

abbrev toDigraphStructure (X : MDigraph) : digraphLanguage.Structure X.V where
  funMap {_} f := Empty.elim f
  RelMap {n} r v :=
    match n, r with
    | 2, () => X.E (v 0) (v 1)

structure MDigraphIso (X Y : MDigraph) where
  toEquiv : X.V ≃ Y.V
  map_E : ∀ u v, Y.E (toEquiv u) (toEquiv v) ↔ X.E u v
  map_R : ∀ u, Y.R (toEquiv u) ↔ X.R u

def MDigraphIso.refl (X : MDigraph) : MDigraphIso X X where
  toEquiv := Equiv.refl X.V
  map_E _ _ := Iff.rfl
  map_R _ := Iff.rfl

def MDigraphIso.symm {X Y : MDigraph} (e : MDigraphIso X Y) : MDigraphIso Y X where
  toEquiv := e.toEquiv.symm
  map_E u v := by
    have h := e.map_E (e.toEquiv.symm u) (e.toEquiv.symm v)
    simpa using h.symm
  map_R u := by
    have h := e.map_R (e.toEquiv.symm u)
    simpa using h.symm

def MDigraphIso.trans {X Y Z : MDigraph} (e₁ : MDigraphIso X Y) (e₂ : MDigraphIso Y Z) :
    MDigraphIso X Z where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_E u v := (e₂.map_E (e₁.toEquiv u) (e₁.toEquiv v)).trans (e₁.map_E u v)
  map_R u := (e₂.map_R (e₁.toEquiv u)).trans (e₁.map_R u)

abbrev MDigraph.empty : MDigraph where
  V := Empty
  E u _ := u.elim
  R u := u.elim
  fin := inferInstance

abbrev MDigraph.sum (X Y : MDigraph) : MDigraph where
  V := X.V ⊕ Y.V
  E u v :=
    match u, v with
    | .inl a, .inl b => X.E a b
    | .inr a, .inr b => Y.E a b
    | _, _ => False
  R u :=
    match u with
    | .inl a => X.R a
    | .inr a => Y.R a
  fin := @instFintypeSum X.V Y.V X.fin Y.fin

abbrev MDigraph.addRoot (X : MDigraph) : MDigraph where
  V := Option X.V
  E u v :=
    match u, v with
    | none, some b => X.R b
    | some a, some b => X.E a b
    | _, _ => False
  R u :=
    match u with
    | none => True
    | some _ => False
  fin := @instFintypeOption X.V X.fin

def MDigraph.rep : ℕ → MDigraph → MDigraph
  | 0, _ => MDigraph.empty
  | p + 1, X => X.sum (MDigraph.rep p X)

def MDigraphIso.sumCongr {X₁ Y₁ X₂ Y₂ : MDigraph}
    (e₁ : MDigraphIso X₁ Y₁) (e₂ : MDigraphIso X₂ Y₂) :
    MDigraphIso (X₁.sum X₂) (Y₁.sum Y₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_E u v := by
    cases u with
    | inl a =>
        cases v with
        | inl b => exact e₁.map_E a b
        | inr _ => exact Iff.rfl
    | inr a =>
        cases v with
        | inl _ => exact Iff.rfl
        | inr b => exact e₂.map_E a b
  map_R u := by
    cases u with
    | inl a => exact e₁.map_R a
    | inr a => exact e₂.map_R a

def MDigraphIso.sumAssoc (X Y Z : MDigraph) :
    MDigraphIso ((X.sum Y).sum Z) (X.sum (Y.sum Z)) where
  toEquiv := Equiv.sumAssoc X.V Y.V Z.V
  map_E u v := by
    rcases u with (a | b) | c <;> rcases v with (a' | b') | c' <;> exact Iff.rfl
  map_R u := by
    rcases u with (a | b) | c <;> exact Iff.rfl

def MDigraphIso.sumSwapLeft (X Y Z : MDigraph) :
    MDigraphIso (X.sum (Y.sum Z)) (Y.sum (X.sum Z)) where
  toEquiv :=
    { toFun := fun
        | .inl x => .inr (.inl x)
        | .inr (.inl y) => .inl y
        | .inr (.inr z) => .inr (.inr z)
      invFun := fun
        | .inl y => .inr (.inl y)
        | .inr (.inl x) => .inl x
        | .inr (.inr z) => .inr (.inr z)
      left_inv := fun
        | .inl _ => rfl
        | .inr (.inl _) => rfl
        | .inr (.inr _) => rfl
      right_inv := fun
        | .inl _ => rfl
        | .inr (.inl _) => rfl
        | .inr (.inr _) => rfl }
  map_E u v := by
    rcases u with x | (y | z) <;> rcases v with x' | (y' | z') <;> exact Iff.rfl
  map_R u := by
    rcases u with x | (y | z) <;> exact Iff.rfl

lemma rep_peel (X : MDigraph) :
    ∀ (p : ℕ) (x : (MDigraph.rep (p + 1) X).V),
      ∃ (x₀ : X.V) (e : MDigraphIso (MDigraph.rep (p + 1) X) (X.sum (MDigraph.rep p X))),
        e.toEquiv x = Sum.inl x₀
  | 0, x => by
      cases x with
      | inl x₀ => exact ⟨x₀, MDigraphIso.refl _, rfl⟩
      | inr e => exact e.elim
  | p + 1, x => by
      cases x with
      | inl x₀ => exact ⟨x₀, MDigraphIso.refl _, rfl⟩
      | inr x' =>
          obtain ⟨x₀, e', hx'⟩ := rep_peel X p x'
          refine ⟨x₀, (MDigraphIso.sumCongr (MDigraphIso.refl X) e').trans
            (MDigraphIso.sumSwapLeft X X (MDigraph.rep p X)), ?_⟩
          change (MDigraphIso.sumSwapLeft X X (MDigraph.rep p X)).toEquiv
            (Sum.inr (e'.toEquiv x')) = Sum.inl x₀
          rw [hx']
          rfl

/-! ### Part 2: Ehrenfeucht-Fraisse games on marked digraphs -/

def PartialIso (X Y : MDigraph) {l : ℕ} (xs : Fin l → X.V) (ys : Fin l → Y.V) : Prop :=
  (∀ i j : Fin l, xs i = xs j ↔ ys i = ys j) ∧
  (∀ i j : Fin l, X.E (xs i) (xs j) ↔ Y.E (ys i) (ys j)) ∧
  (∀ i : Fin l, X.R (xs i) ↔ Y.R (ys i))

def EFEquiv (X Y : MDigraph) : ℕ → ∀ {l : ℕ}, (Fin l → X.V) → (Fin l → Y.V) → Prop
  | 0, _, xs, ys => PartialIso X Y xs ys
  | k + 1, _, xs, ys =>
      PartialIso X Y xs ys ∧
      (∀ x : X.V, ∃ y : Y.V, EFEquiv X Y k (Fin.snoc xs x) (Fin.snoc ys y)) ∧
      (∀ y : Y.V, ∃ x : X.V, EFEquiv X Y k (Fin.snoc xs x) (Fin.snoc ys y))

lemma EFEquiv.partialIso {X Y : MDigraph} {k l : ℕ} {xs : Fin l → X.V} {ys : Fin l → Y.V} :
    EFEquiv X Y k xs ys → PartialIso X Y xs ys := by
  cases k with
  | zero => exact id
  | succ _ => exact fun h => h.1

lemma EFEquiv.mono {X Y : MDigraph} :
    ∀ {k l : ℕ} {xs : Fin l → X.V} {ys : Fin l → Y.V},
      EFEquiv X Y (k + 1) xs ys → EFEquiv X Y k xs ys
  | 0, _, _, _, h => h.1
  | _ + 1, _, _, _, ⟨hp, hf, hb⟩ =>
      ⟨hp,
       fun x => let ⟨y, hy⟩ := hf x; ⟨y, hy.mono⟩,
       fun y => let ⟨x, hx⟩ := hb y; ⟨x, hx.mono⟩⟩

lemma EFEquiv.refl (X : MDigraph) :
    ∀ (k : ℕ) {l : ℕ} (xs : Fin l → X.V), EFEquiv X X k xs xs
  | 0, _, _ => ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩
  | k + 1, _, xs =>
      ⟨⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩,
       fun x => ⟨x, EFEquiv.refl X k (Fin.snoc xs x)⟩,
       fun y => ⟨y, EFEquiv.refl X k (Fin.snoc xs y)⟩⟩

lemma EFEquiv.symm {X Y : MDigraph} :
    ∀ {k l : ℕ} {xs : Fin l → X.V} {ys : Fin l → Y.V},
      EFEquiv X Y k xs ys → EFEquiv Y X k ys xs
  | 0, _, _, _, ⟨heq, hE, hR⟩ =>
      ⟨fun i j => (heq i j).symm, fun i j => (hE i j).symm, fun i => (hR i).symm⟩
  | _ + 1, _, _, _, ⟨hp, hf, hb⟩ =>
      ⟨EFEquiv.symm (k := 0) hp,
       fun y => let ⟨x, hx⟩ := hb y; ⟨x, hx.symm⟩,
       fun x => let ⟨y, hy⟩ := hf x; ⟨y, hy.symm⟩⟩

lemma comp_snoc {α β : Type*} {l : ℕ} (f : α → β) (xs : Fin l → α) (x : α) :
    f ∘ Fin.snoc xs x = Fin.snoc (f ∘ xs) (f x) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j; simp

lemma EFEquiv.congr_iso {X X' Y Y' : MDigraph}
    (eX : MDigraphIso X X') (eY : MDigraphIso Y Y') :
    ∀ {k l : ℕ} {xs : Fin l → X.V} {ys : Fin l → Y.V},
      EFEquiv X' Y' k (eX.toEquiv ∘ xs) (eY.toEquiv ∘ ys) → EFEquiv X Y k xs ys
  | 0, _, xs, ys, ⟨heq, hE, hR⟩ =>
      ⟨fun i j => by
         have h := heq i j
         simpa [Function.comp] using h,
       fun i j => by
         have h := hE i j
         simpa [Function.comp, eX.map_E, eY.map_E] using h,
       fun i => by
         have h := hR i
         simpa [Function.comp, eX.map_R, eY.map_R] using h⟩
  | _ + 1, _, xs, ys, ⟨hp, hf, hb⟩ => by
      refine ⟨EFEquiv.congr_iso (k := 0) eX eY hp, ?_, ?_⟩
      · intro x
        obtain ⟨y', hy'⟩ := hf (eX.toEquiv x)
        refine ⟨eY.toEquiv.symm y', EFEquiv.congr_iso eX eY ?_⟩
        rw [comp_snoc, comp_snoc, Equiv.apply_symm_apply]
        exact hy'
      · intro y
        obtain ⟨x', hx'⟩ := hb (eY.toEquiv y)
        refine ⟨eX.toEquiv.symm x', EFEquiv.congr_iso eX eY ?_⟩
        rw [comp_snoc, comp_snoc, Equiv.apply_symm_apply]
        exact hx'

/-! ### Part 3: EF soundness for digraphLanguage formulas -/

lemma digraph_term_eq_var {l : ℕ} (t : digraphLanguage.Term (Empty ⊕ Fin l)) :
    ∃ i : Fin l, t = .var (.inr i) := by
  cases t with
  | var v =>
      cases v with
      | inl e => exact e.elim
      | inr i => exact ⟨i, rfl⟩
  | func f _ => exact Empty.elim f

lemma efEquiv_realize (X Y : MDigraph) :
    ∀ {l : ℕ} (φ : digraphLanguage.BoundedFormula Empty l) {k : ℕ},
      quantifierRank φ ≤ k →
      ∀ {xs : Fin l → X.V} {ys : Fin l → Y.V},
        EFEquiv X Y k xs ys →
        (@FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
          (toDigraphStructure X) Empty l φ Empty.elim xs ↔
         @FirstOrder.Language.BoundedFormula.Realize digraphLanguage Y.V
          (toDigraphStructure Y) Empty l φ Empty.elim ys)
  | _, .falsum, _, _, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, _, _, xs, ys, h => by
      obtain ⟨i₁, rfl⟩ := digraph_term_eq_var t₁
      obtain ⟨i₂, rfl⟩ := digraph_term_eq_var t₂
      simpa [FirstOrder.Language.BoundedFormula.Realize,
        FirstOrder.Language.Term.realize] using h.partialIso.1 i₁ i₂
  | _, @FirstOrder.Language.BoundedFormula.rel _ _ _ n' r ts, _, _, xs, ys, h => by
      match n', r with
      | 2, () =>
          let _ : digraphLanguage.Structure X.V := toDigraphStructure X
          let _ : digraphLanguage.Structure Y.V := toDigraphStructure Y
          obtain ⟨i₀, hi₀⟩ := digraph_term_eq_var (ts 0)
          obtain ⟨i₁, hi₁⟩ := digraph_term_eq_var (ts 1)
          have h0 : FirstOrder.Language.Term.realize (Sum.elim Empty.elim xs) (ts 0) = xs i₀ := by
            rw [hi₀]; rfl
          have h1 : FirstOrder.Language.Term.realize (Sum.elim Empty.elim xs) (ts 1) = xs i₁ := by
            rw [hi₁]; rfl
          have h0' : FirstOrder.Language.Term.realize (Sum.elim Empty.elim ys) (ts 0) = ys i₀ := by
            rw [hi₀]; rfl
          have h1' : FirstOrder.Language.Term.realize (Sum.elim Empty.elim ys) (ts 1) = ys i₁ := by
            rw [hi₁]; rfl
          change X.E (FirstOrder.Language.Term.realize (Sum.elim Empty.elim xs) (ts 0))
            (FirstOrder.Language.Term.realize (Sum.elim Empty.elim xs) (ts 1)) ↔
            Y.E (FirstOrder.Language.Term.realize (Sum.elim Empty.elim ys) (ts 0))
            (FirstOrder.Language.Term.realize (Sum.elim Empty.elim ys) (ts 1))
          rw [h0, h1, h0', h1']
          exact h.partialIso.2.1 i₀ i₁
  | _, .imp φ ψ, k, hqr, xs, ys, h => by
      have hqr₁ : quantifierRank φ ≤ k := le_trans (le_max_left _ _) hqr
      have hqr₂ : quantifierRank ψ ≤ k := le_trans (le_max_right _ _) hqr
      have ih₁ := efEquiv_realize X Y φ hqr₁ h
      have ih₂ := efEquiv_realize X Y ψ hqr₂ h
      exact imp_congr ih₁ ih₂
  | _, .all φ, k, hqr, xs, ys, h => by
      cases k with
      | zero =>
          simp [quantifierRank] at hqr
      | succ k =>
          have hqr' : quantifierRank φ ≤ k := Nat.succ_le_succ_iff.mp hqr
          obtain ⟨_, hf, hb⟩ := h
          simp only [FirstOrder.Language.BoundedFormula.realize_all]
          constructor
          · intro hX y
            obtain ⟨x, hxy⟩ := hb y
            exact (efEquiv_realize X Y φ hqr' hxy).mp (hX x)
          · intro hY x
            obtain ⟨y, hxy⟩ := hf x
            exact (efEquiv_realize X Y φ hqr' hxy).mpr (hY y)

lemma efEquiv_sentence (X Y : MDigraph) {k : ℕ}
    (h : EFEquiv X Y k Fin.elim0 Fin.elim0) (ψ : digraphLanguage.Sentence)
    (hqr : quantifierRank ψ ≤ k) :
    (@FirstOrder.Language.Sentence.Realize digraphLanguage X.V (toDigraphStructure X) ψ ↔
     @FirstOrder.Language.Sentence.Realize digraphLanguage Y.V (toDigraphStructure Y) ψ) := by
  have heq : (default : Empty → X.V) = Empty.elim := Subsingleton.elim _ _
  have heq' : (default : Empty → Y.V) = Empty.elim := Subsingleton.elim _ _
  have hfin : (default : Fin 0 → X.V) = Fin.elim0 := Subsingleton.elim _ _
  have hfin' : (default : Fin 0 → Y.V) = Fin.elim0 := Subsingleton.elim _ _
  change @FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
    (toDigraphStructure X) Empty 0 ψ default default ↔
    @FirstOrder.Language.BoundedFormula.Realize digraphLanguage Y.V
    (toDigraphStructure Y) Empty 0 ψ default default
  rw [heq, heq', hfin, hfin']
  exact efEquiv_realize X Y ψ hqr h

/-! ### Part 4: EF composition lemmas for disjoint union and root-adding -/

lemma efEquiv_sum (X₁ Y₁ X₂ Y₂ : MDigraph) :
    ∀ {k l l₁ l₂ : ℕ}
      {xs : Fin l → (X₁.sum X₂).V} {ys : Fin l → (Y₁.sum Y₂).V}
      {xs₁ : Fin l₁ → X₁.V} {ys₁ : Fin l₁ → Y₁.V}
      {xs₂ : Fin l₂ → X₂.V} {ys₂ : Fin l₂ → Y₂.V},
      EFEquiv X₁ Y₁ k xs₁ ys₁ →
      EFEquiv X₂ Y₂ k xs₂ ys₂ →
      (∀ i : Fin l,
        (∃ j : Fin l₁, xs i = .inl (xs₁ j) ∧ ys i = .inl (ys₁ j)) ∨
        (∃ j : Fin l₂, xs i = .inr (xs₂ j) ∧ ys i = .inr (ys₂ j))) →
      EFEquiv (X₁.sum X₂) (Y₁.sum Y₂) k xs ys
  | 0, _, _, _, xs, ys, xs₁, ys₁, xs₂, ys₂, h₁, h₂, hm => by
      refine ⟨?_, ?_, ?_⟩
      · intro i i'
        rcases hm i with ⟨j, hxi, hyi⟩ | ⟨j, hxi, hyi⟩ <;>
        rcases hm i' with ⟨j', hxi', hyi'⟩ | ⟨j', hxi', hyi'⟩
        · rw [hxi, hyi, hxi', hyi']; simp [h₁.1 j j']
        · rw [hxi, hyi, hxi', hyi']; simp
        · rw [hxi, hyi, hxi', hyi']; simp
        · rw [hxi, hyi, hxi', hyi']; simp [h₂.1 j j']
      · intro i i'
        rcases hm i with ⟨j, hxi, hyi⟩ | ⟨j, hxi, hyi⟩ <;>
        rcases hm i' with ⟨j', hxi', hyi'⟩ | ⟨j', hxi', hyi'⟩
        · rw [hxi, hyi, hxi', hyi']; exact h₁.2.1 j j'
        · rw [hxi, hyi, hxi', hyi']
        · rw [hxi, hyi, hxi', hyi']
        · rw [hxi, hyi, hxi', hyi']; exact h₂.2.1 j j'
      · intro i
        rcases hm i with ⟨j, hxi, hyi⟩ | ⟨j, hxi, hyi⟩
        · rw [hxi, hyi]; exact h₁.2.2 j
        · rw [hxi, hyi]; exact h₂.2.2 j
  | _ + 1, _, l₁, l₂, _, _, _, _, _, _, h₁, h₂, hm => by
      refine ⟨efEquiv_sum X₁ Y₁ X₂ Y₂ (k := 0) h₁.partialIso h₂.partialIso hm, ?_, ?_⟩
      · intro x
        cases x with
        | inl x₁ =>
            obtain ⟨y₁, hy₁⟩ := h₁.2.1 x₁
            refine ⟨.inl y₁, efEquiv_sum X₁ Y₁ X₂ Y₂ hy₁ h₂.mono ?_⟩
            intro i
            refine Fin.lastCases ?_ ?_ i
            · left
              exact ⟨Fin.last l₁, by simp only [Fin.snoc_last], by simp only [Fin.snoc_last]⟩
            · intro i₀
              rcases hm i₀ with ⟨j, hxj, hyj⟩ | ⟨j, hxj, hyj⟩
              · left
                exact ⟨Fin.castSucc j, by simp only [Fin.snoc_castSucc, hxj],
                  by simp only [Fin.snoc_castSucc, hyj]⟩
              · right
                exact ⟨j, by simp only [Fin.snoc_castSucc, hxj],
                  by simp only [Fin.snoc_castSucc, hyj]⟩
        | inr x₂ =>
            obtain ⟨y₂, hy₂⟩ := h₂.2.1 x₂
            refine ⟨.inr y₂, efEquiv_sum X₁ Y₁ X₂ Y₂ h₁.mono hy₂ ?_⟩
            intro i
            refine Fin.lastCases ?_ ?_ i
            · right
              exact ⟨Fin.last l₂, by simp only [Fin.snoc_last], by simp only [Fin.snoc_last]⟩
            · intro i₀
              rcases hm i₀ with ⟨j, hxj, hyj⟩ | ⟨j, hxj, hyj⟩
              · left
                exact ⟨j, by simp only [Fin.snoc_castSucc, hxj],
                  by simp only [Fin.snoc_castSucc, hyj]⟩
              · right
                exact ⟨Fin.castSucc j, by simp only [Fin.snoc_castSucc, hxj],
                  by simp only [Fin.snoc_castSucc, hyj]⟩
      · intro y
        cases y with
        | inl y₁ =>
            obtain ⟨x₁, hx₁⟩ := h₁.2.2 y₁
            refine ⟨.inl x₁, efEquiv_sum X₁ Y₁ X₂ Y₂ hx₁ h₂.mono ?_⟩
            intro i
            refine Fin.lastCases ?_ ?_ i
            · left
              exact ⟨Fin.last l₁, by simp only [Fin.snoc_last], by simp only [Fin.snoc_last]⟩
            · intro i₀
              rcases hm i₀ with ⟨j, hxj, hyj⟩ | ⟨j, hxj, hyj⟩
              · left
                exact ⟨Fin.castSucc j, by simp only [Fin.snoc_castSucc, hxj],
                  by simp only [Fin.snoc_castSucc, hyj]⟩
              · right
                exact ⟨j, by simp only [Fin.snoc_castSucc, hxj],
                  by simp only [Fin.snoc_castSucc, hyj]⟩
        | inr y₂ =>
            obtain ⟨x₂, hx₂⟩ := h₂.2.2 y₂
            refine ⟨.inr x₂, efEquiv_sum X₁ Y₁ X₂ Y₂ h₁.mono hx₂ ?_⟩
            intro i
            refine Fin.lastCases ?_ ?_ i
            · right
              exact ⟨Fin.last l₂, by simp only [Fin.snoc_last], by simp only [Fin.snoc_last]⟩
            · intro i₀
              rcases hm i₀ with ⟨j, hxj, hyj⟩ | ⟨j, hxj, hyj⟩
              · left
                exact ⟨j, by simp only [Fin.snoc_castSucc, hxj],
                  by simp only [Fin.snoc_castSucc, hyj]⟩
              · right
                exact ⟨Fin.castSucc j, by simp only [Fin.snoc_castSucc, hxj],
                  by simp only [Fin.snoc_castSucc, hyj]⟩

lemma efEquiv_addRoot (X Y : MDigraph) :
    ∀ {k l l' : ℕ}
      {xs : Fin l → (X.addRoot).V} {ys : Fin l → (Y.addRoot).V}
      {xs' : Fin l' → X.V} {ys' : Fin l' → Y.V},
      EFEquiv X Y k xs' ys' →
      (∀ i : Fin l,
        (xs i = none ∧ ys i = none) ∨
        (∃ j : Fin l', xs i = some (xs' j) ∧ ys i = some (ys' j))) →
      EFEquiv X.addRoot Y.addRoot k xs ys
  | 0, _, _, xs, ys, xs', ys', hX, hm => by
      refine ⟨?_, ?_, ?_⟩
      · intro i i'
        rcases hm i with ⟨hxi, hyi⟩ | ⟨j, hxi, hyi⟩ <;>
        rcases hm i' with ⟨hxi', hyi'⟩ | ⟨j', hxi', hyi'⟩
        · rw [hxi, hyi, hxi', hyi']; simp
        · rw [hxi, hyi, hxi', hyi']; simp
        · rw [hxi, hyi, hxi', hyi']; simp
        · rw [hxi, hyi, hxi', hyi']; simp [hX.1 j j']
      · intro i i'
        rcases hm i with ⟨hxi, hyi⟩ | ⟨j, hxi, hyi⟩ <;>
        rcases hm i' with ⟨hxi', hyi'⟩ | ⟨j', hxi', hyi'⟩
        · rw [hxi, hyi, hxi', hyi']
        · rw [hxi, hyi, hxi', hyi']; exact hX.2.2 j'
        · rw [hxi, hyi, hxi', hyi']
        · rw [hxi, hyi, hxi', hyi']; exact hX.2.1 j j'
      · intro i
        rcases hm i with ⟨hxi, hyi⟩ | ⟨j, hxi, hyi⟩
        · rw [hxi, hyi]
        · rw [hxi, hyi]
  | _ + 1, _, l', _, _, _, _, hX, hm => by
      refine ⟨efEquiv_addRoot X Y (k := 0) hX.partialIso hm, ?_, ?_⟩
      · intro x
        cases x with
        | none =>
            refine ⟨none, efEquiv_addRoot X Y hX.mono ?_⟩
            intro i
            refine Fin.lastCases ?_ ?_ i
            · left; exact ⟨by simp only [Fin.snoc_last], by simp only [Fin.snoc_last]⟩
            · intro i₀
              rcases hm i₀ with ⟨hxi, hyi⟩ | ⟨j, hxi, hyi⟩
              · left
                exact ⟨by simp only [Fin.snoc_castSucc, hxi],
                  by simp only [Fin.snoc_castSucc, hyi]⟩
              · right
                exact ⟨j, by simp only [Fin.snoc_castSucc, hxi],
                  by simp only [Fin.snoc_castSucc, hyi]⟩
        | some x₀ =>
            obtain ⟨y₀, hy₀⟩ := hX.2.1 x₀
            refine ⟨some y₀, efEquiv_addRoot X Y hy₀ ?_⟩
            intro i
            refine Fin.lastCases ?_ ?_ i
            · right
              exact ⟨Fin.last l', by simp only [Fin.snoc_last], by simp only [Fin.snoc_last]⟩
            · intro i₀
              rcases hm i₀ with ⟨hxi, hyi⟩ | ⟨j, hxi, hyi⟩
              · left
                exact ⟨by simp only [Fin.snoc_castSucc, hxi],
                  by simp only [Fin.snoc_castSucc, hyi]⟩
              · right
                exact ⟨Fin.castSucc j, by simp only [Fin.snoc_castSucc, hxi],
                  by simp only [Fin.snoc_castSucc, hyi]⟩
      · intro y
        cases y with
        | none =>
            refine ⟨none, efEquiv_addRoot X Y hX.mono ?_⟩
            intro i
            refine Fin.lastCases ?_ ?_ i
            · left; exact ⟨by simp only [Fin.snoc_last], by simp only [Fin.snoc_last]⟩
            · intro i₀
              rcases hm i₀ with ⟨hxi, hyi⟩ | ⟨j, hxi, hyi⟩
              · left
                exact ⟨by simp only [Fin.snoc_castSucc, hxi],
                  by simp only [Fin.snoc_castSucc, hyi]⟩
              · right
                exact ⟨j, by simp only [Fin.snoc_castSucc, hxi],
                  by simp only [Fin.snoc_castSucc, hyi]⟩
        | some y₀ =>
            obtain ⟨x₀, hx₀⟩ := hX.2.2 y₀
            refine ⟨some x₀, efEquiv_addRoot X Y hx₀ ?_⟩
            intro i
            refine Fin.lastCases ?_ ?_ i
            · right
              exact ⟨Fin.last l', by simp only [Fin.snoc_last], by simp only [Fin.snoc_last]⟩
            · intro i₀
              rcases hm i₀ with ⟨hxi, hyi⟩ | ⟨j, hxi, hyi⟩
              · left
                exact ⟨by simp only [Fin.snoc_castSucc, hxi],
                  by simp only [Fin.snoc_castSucc, hyi]⟩
              · right
                exact ⟨Fin.castSucc j, by simp only [Fin.snoc_castSucc, hxi],
                  by simp only [Fin.snoc_castSucc, hyi]⟩

/-! ### Part 5: Alternating trees `treeA`, `treeB` and forests `forest` -/

def leafLoop : MDigraph where
  V := Unit
  E _ _ := True
  R _ := True
  fin := inferInstance

def leafNoLoop : MDigraph where
  V := Unit
  E _ _ := False
  R _ := True
  fin := inferInstance

def treeAB (M : ℕ) : ℕ → MDigraph × MDigraph
  | 0 => (leafLoop, leafNoLoop)
  | m + 1 =>
      let p := treeAB M m
      (MDigraph.addRoot ((MDigraph.rep M p.2).sum (MDigraph.rep 0 p.1)),
       MDigraph.addRoot ((MDigraph.rep M p.2).sum (MDigraph.rep 1 p.1)))

abbrev treeA (M m : ℕ) : MDigraph := (treeAB M m).1

abbrev treeB (M m : ℕ) : MDigraph := (treeAB M m).2

abbrev forest (M m p q : ℕ) : MDigraph :=
  (MDigraph.rep p (treeB M m)).sum (MDigraph.rep q (treeA M m))

lemma forest_peel_B (M m p q : ℕ) (xB : (MDigraph.rep (p + 1) (treeB M m)).V) :
    ∃ (x₀ : (treeB M m).V)
      (e : MDigraphIso (forest M m (p + 1) q) ((treeB M m).sum (forest M m p q))),
      e.toEquiv (.inl xB) = Sum.inl x₀ := by
  obtain ⟨x₀, e₀, hx₀⟩ := rep_peel (treeB M m) p xB
  refine ⟨x₀, (MDigraphIso.sumCongr e₀ (MDigraphIso.refl _)).trans
    (MDigraphIso.sumAssoc _ _ _), ?_⟩
  change (Equiv.sumAssoc _ _ _) (Sum.inl (e₀.toEquiv xB)) = Sum.inl x₀
  rw [hx₀]
  rfl

lemma forest_peel_A (M m p q : ℕ) (xA : (MDigraph.rep (q + 1) (treeA M m)).V) :
    ∃ (x₀ : (treeA M m).V)
      (e : MDigraphIso (forest M m p (q + 1)) ((treeA M m).sum (forest M m p q))),
      e.toEquiv (.inr xA) = Sum.inl x₀ := by
  obtain ⟨x₀, e₀, hx₀⟩ := rep_peel (treeA M m) q xA
  refine ⟨x₀, (MDigraphIso.sumCongr (MDigraphIso.refl _) e₀).trans
    (MDigraphIso.sumSwapLeft _ _ _), ?_⟩
  change (MDigraphIso.sumSwapLeft _ _ _).toEquiv (Sum.inr (e₀.toEquiv xA)) = Sum.inl x₀
  rw [hx₀]
  rfl

def forest_split_B (M m p q : ℕ) :
    MDigraphIso (forest M m (p + 1) q) ((treeB M m).sum (forest M m p q)) :=
  MDigraphIso.sumAssoc _ _ _

lemma efEquiv_sum_single {X₁ Y₁ X₂ Y₂ : MDigraph} {k : ℕ}
    {x₁ : X₁.V} {y₁ : Y₁.V}
    (h₁ : EFEquiv X₁ Y₁ k ![x₁] ![y₁])
    (h₂ : EFEquiv X₂ Y₂ k Fin.elim0 Fin.elim0) :
    EFEquiv (X₁.sum X₂) (Y₁.sum Y₂) k ![.inl x₁] ![.inl y₁] := by
  refine efEquiv_sum X₁ Y₁ X₂ Y₂ h₁ h₂ ?_
  intro i
  fin_cases i
  left
  exact ⟨0, rfl, rfl⟩

lemma efEquiv_addRoot_none {X Y : MDigraph} {k : ℕ}
    (h : EFEquiv X Y k Fin.elim0 Fin.elim0) :
    EFEquiv X.addRoot Y.addRoot k ![none] ![none] := by
  refine efEquiv_addRoot X Y h ?_
  intro i
  fin_cases i
  left
  exact ⟨rfl, rfl⟩

lemma efEquiv_addRoot_some {X Y : MDigraph} {k : ℕ} {x : X.V} {y : Y.V}
    (h : EFEquiv X Y k ![x] ![y]) :
    EFEquiv X.addRoot Y.addRoot k ![some x] ![some y] := by
  refine efEquiv_addRoot X Y h ?_
  intro i
  fin_cases i
  right
  exact ⟨0, rfl, rfl⟩

lemma snoc_elim0_eq {α : Type*} (a : α) : Fin.snoc (Fin.elim0 : Fin 0 → α) a = ![a] := by
  funext i
  fin_cases i
  rfl

lemma forest_forth (M k : ℕ) (hkM : k + 1 ≤ M)
    (ih : ∀ m, k ≤ m → ∀ p₁ p₂, k ≤ p₁ → k ≤ p₂ → ∀ q₁ q₂,
      EFEquiv (forest M m p₁ q₁) (forest M m p₂ q₂) k Fin.elim0 Fin.elim0)
    (m : ℕ) (hkm : k + 1 ≤ m)
    (p₁ p₂ : ℕ) (hp₁ : k + 1 ≤ p₁) (hp₂ : k + 1 ≤ p₂)
    (q₁ q₂ : ℕ) (x : (forest M m p₁ q₁).V) :
    ∃ y : (forest M m p₂ q₂).V,
      EFEquiv (forest M m p₁ q₁) (forest M m p₂ q₂) k ![x] ![y] := by
  cases p₁ with
  | zero => omega
  | succ p₁' =>
    cases p₂ with
    | zero => omega
    | succ p₂' =>
      cases x with
      | inl xB =>
          obtain ⟨x₀, eL, hxL⟩ := forest_peel_B M m p₁' q₁ xB
          let eR := forest_split_B M m p₂' q₂
          refine ⟨eR.toEquiv.symm (.inl x₀), EFEquiv.congr_iso eL eR ?_⟩
          have hL : eL.toEquiv ∘ ![Sum.inl xB] = ![Sum.inl x₀] := by
            funext i; fin_cases i; exact hxL
          have hR : eR.toEquiv ∘ ![eR.toEquiv.symm (.inl x₀)] = ![Sum.inl x₀] := by
            funext i; fin_cases i; exact eR.toEquiv.apply_symm_apply _
          rw [hL, hR]
          exact efEquiv_sum_single (EFEquiv.refl (treeB M m) k ![x₀])
            (ih m (by omega) p₁' p₂' (by omega) (by omega) q₁ q₂)
      | inr xA =>
          cases q₁ with
          | zero => exact xA.elim
          | succ q₁' =>
              obtain ⟨x₀, eL, hxL⟩ := forest_peel_A M m (p₁' + 1) q₁' xA
              let eR := forest_split_B M m p₂' q₂
              have hAB : ∃ y₀ : (treeB M m).V,
                  EFEquiv (treeA M m) (treeB M m) k ![x₀] ![y₀] := by
                cases m with
                | zero => omega
                | succ m' =>
                    cases x₀ with
                    | none =>
                        refine ⟨none, efEquiv_addRoot_none (X := forest M m' M 0)
                          (Y := forest M m' M 1) ?_⟩
                        exact ih m' (by omega) M M (by omega) (by omega) 0 1
                    | some xSub =>
                        cases xSub with
                        | inr e => exact e.elim
                        | inl xSubB =>
                            cases M with
                            | zero => omega
                            | succ M' =>
                                obtain ⟨u, eSubL, hxSubL⟩ := forest_peel_B (M' + 1) m' M' 0 xSubB
                                let eSubR := forest_split_B (M' + 1) m' M' 1
                                refine ⟨some (eSubR.toEquiv.symm (.inl u)),
                                  efEquiv_addRoot_some (X := forest (M' + 1) m' (M' + 1) 0)
                                    (Y := forest (M' + 1) m' (M' + 1) 1)
                                    (EFEquiv.congr_iso eSubL eSubR ?_)⟩
                                have hSL : eSubL.toEquiv ∘ ![Sum.inl xSubB] = ![Sum.inl u] := by
                                  funext i; fin_cases i; exact hxSubL
                                have hSR : eSubR.toEquiv ∘ ![eSubR.toEquiv.symm (.inl u)] =
                                    ![Sum.inl u] := by
                                  funext i; fin_cases i; exact eSubR.toEquiv.apply_symm_apply _
                                rw [hSL, hSR]
                                exact efEquiv_sum_single
                                  (EFEquiv.refl (treeB (M' + 1) m') k ![u])
                                  (ih m' (by omega) M' M' (by omega) (by omega) 0 1)
              obtain ⟨y₀, hy₀⟩ := hAB
              refine ⟨eR.toEquiv.symm (.inl y₀), EFEquiv.congr_iso eL eR ?_⟩
              have hL : eL.toEquiv ∘ ![Sum.inr xA] = ![Sum.inl x₀] := by
                funext i; fin_cases i; exact hxL
              have hR : eR.toEquiv ∘ ![eR.toEquiv.symm (.inl y₀)] = ![Sum.inl y₀] := by
                funext i; fin_cases i; exact eR.toEquiv.apply_symm_apply _
              rw [hL, hR]
              exact efEquiv_sum_single hy₀
                (ih m (by omega) (p₁' + 1) p₂' (by omega) (by omega) q₁' q₂)

theorem forest_efEquiv (M : ℕ) :
    ∀ k, k ≤ M → ∀ m, k ≤ m → ∀ p₁ p₂, k ≤ p₁ → k ≤ p₂ → ∀ q₁ q₂,
      EFEquiv (forest M m p₁ q₁) (forest M m p₂ q₂) k Fin.elim0 Fin.elim0
  | 0, _, _, _, _, _, _, _, _, _ =>
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, hkM, m, hkm, p₁, p₂, hp₁, hp₂, q₁, q₂ => by
      have ih := forest_efEquiv M k (by omega)
      refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_, ?_⟩
      · intro x
        obtain ⟨y, hy⟩ := forest_forth M k hkM ih m hkm p₁ p₂ hp₁ hp₂ q₁ q₂ x
        refine ⟨y, ?_⟩
        rw [snoc_elim0_eq, snoc_elim0_eq]
        exact hy
      · intro y
        obtain ⟨x, hx⟩ := forest_forth M k hkM ih m hkm p₂ p₁ hp₂ hp₁ q₂ q₁ y
        refine ⟨x, ?_⟩
        rw [snoc_elim0_eq, snoc_elim0_eq]
        exact hx.symm

/-! ### Part 6: The 2-variable sentences `phi n`, quantifier rank, and variable bound -/

def fNot {l : ℕ} (φ : digraphLanguage.BoundedFormula Empty l) :
    digraphLanguage.BoundedFormula Empty l :=
  φ.imp .falsum

def fAnd {l : ℕ} (φ ψ : digraphLanguage.BoundedFormula Empty l) :
    digraphLanguage.BoundedFormula Empty l :=
  fNot (φ.imp (fNot ψ))

def fEx {l : ℕ} (φ : digraphLanguage.BoundedFormula Empty (l + 1)) :
    digraphLanguage.BoundedFormula Empty l :=
  fNot (fNot φ).all

def edgeF {l : ℕ} (u v : Fin l) : digraphLanguage.BoundedFormula Empty l :=
  FirstOrder.Language.BoundedFormula.rel (l := 2) () ![.var (.inr u), .var (.inr v)]

def chiF : ℕ → ∀ {l : ℕ}, Fin l → digraphLanguage.BoundedFormula Empty l
  | 0, _, x => edgeF x x
  | m + 1, l, x =>
      ((edgeF (Fin.castSucc x) (Fin.last l)).imp (fNot (chiF m (Fin.last l)))).all

def noIncomingF {l : ℕ} (x : Fin l) : digraphLanguage.BoundedFormula Empty l :=
  (fNot (edgeF (Fin.last l) (Fin.castSucc x))).all

def phiF : ℕ → digraphLanguage.Sentence
  | 0 => .falsum
  | 1 => fEx (edgeF (Fin.last 0) (Fin.last 0))
  | m + 2 => fEx (fAnd (noIncomingF (Fin.last 0)) (chiF (m + 1) (Fin.last 0)))

lemma qr_fNot {l : ℕ} (φ : digraphLanguage.BoundedFormula Empty l) :
    quantifierRank (fNot φ) = quantifierRank φ := by
  simp [fNot, quantifierRank]

lemma qr_fAnd {l : ℕ} (φ ψ : digraphLanguage.BoundedFormula Empty l) :
    quantifierRank (fAnd φ ψ) = max (quantifierRank φ) (quantifierRank ψ) := by
  simp [fAnd, qr_fNot, quantifierRank]

lemma qr_fEx {l : ℕ} (φ : digraphLanguage.BoundedFormula Empty (l + 1)) :
    quantifierRank (fEx φ) = quantifierRank φ + 1 := by
  simp [fEx, qr_fNot, quantifierRank]

lemma qr_edgeF {l : ℕ} (u v : Fin l) : quantifierRank (edgeF u v) = 0 := rfl

lemma qr_chiF : ∀ (m : ℕ) {l : ℕ} (x : Fin l), quantifierRank (chiF m x) = m
  | 0, _, _ => rfl
  | m + 1, _, x => by
      simp [chiF, quantifierRank, qr_edgeF, qr_fNot, qr_chiF m]

lemma qr_noIncomingF {l : ℕ} (x : Fin l) : quantifierRank (noIncomingF x) = 1 := by
  simp [noIncomingF, quantifierRank, qr_fNot, qr_edgeF]

lemma qr_phiF : ∀ n, 1 ≤ n → quantifierRank (phiF n) = n
  | 0, h => by omega
  | 1, _ => by simp [phiF, qr_fEx, qr_edgeF]
  | _ + 2, _ => by
      simp [phiF, qr_fEx, qr_fAnd, qr_noIncomingF, qr_chiF]

lemma bv_fNot {l : ℕ} (φ : digraphLanguage.BoundedFormula Empty l) :
    formulaBoundVars (fNot φ) = formulaBoundVars φ := by
  simp [fNot, formulaBoundVars]

lemma bv_fAnd {l : ℕ} (φ ψ : digraphLanguage.BoundedFormula Empty l) :
    formulaBoundVars (fAnd φ ψ) = formulaBoundVars φ ∪ formulaBoundVars ψ := by
  simp [fAnd, bv_fNot, formulaBoundVars]

lemma bv_edgeF {l : ℕ} (u v : Fin l) :
    formulaBoundVars (edgeF u v) = {u, v} := by
  ext i
  simp [edgeF, formulaBoundVars, termBoundVars, Fin.exists_fin_two]

lemma bv_chiF : ∀ (m : ℕ) {l : ℕ} (x : Fin l), formulaBoundVars (chiF m x) = {x}
  | 0, _, x => by
      rw [chiF, bv_edgeF]
      simp
  | m + 1, l, x => by
      ext i
      simp only [chiF, formulaBoundVars, bv_edgeF, bv_fNot, bv_chiF m,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton]
      have hne : Fin.castSucc i ≠ Fin.last l := Fin.castSucc_ne_last i
      simp [hne, Fin.castSucc_inj]

lemma bv_noIncomingF {l : ℕ} (x : Fin l) :
    formulaBoundVars (noIncomingF x) = {x} := by
  ext i
  simp only [noIncomingF, formulaBoundVars, bv_fNot, bv_edgeF,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  have hne : Fin.castSucc i ≠ Fin.last l := Fin.castSucc_ne_last i
  simp [hne, Fin.castSucc_inj]

lemma uses_fNot {k l : ℕ} {φ : digraphLanguage.BoundedFormula Empty l}
    (hc : (formulaBoundVars φ).card ≤ k) (hu : usesAtMostVars k φ) :
    usesAtMostVars k (fNot φ) := by
  refine ⟨?_, hu, trivial⟩
  simpa [formulaBoundVars] using hc

lemma uses_fAnd {k l : ℕ} {φ ψ : digraphLanguage.BoundedFormula Empty l}
    (hc : (formulaBoundVars φ ∪ formulaBoundVars ψ).card ≤ k)
    (hψc : (formulaBoundVars ψ).card ≤ k)
    (hφ : usesAtMostVars k φ) (hψ : usesAtMostVars k ψ) :
    usesAtMostVars k (fAnd φ ψ) := by
  apply uses_fNot
  · simpa [formulaBoundVars, bv_fNot] using hc
  · refine ⟨?_, hφ, uses_fNot hψc hψ⟩
    simpa [bv_fNot] using hc

lemma uses_fEx {k l : ℕ} {φ : digraphLanguage.BoundedFormula Empty (l + 1)}
    (hc : (insert (Fin.last l) (formulaBoundVars φ)).card ≤ k)
    (hφc : (formulaBoundVars φ).card ≤ k)
    (hφ : usesAtMostVars k φ) :
    usesAtMostVars k (fEx φ) := by
  have hall_c : (formulaBoundVars (fNot φ).all).card ≤ k := by
    have hsub : (formulaBoundVars (fNot φ).all).card ≤ (formulaBoundVars φ).card := by
      rw [formulaBoundVars, bv_fNot]
      calc (Finset.univ.filter fun i : Fin l => Fin.castSucc i ∈ formulaBoundVars φ).card
          = ((Finset.univ.filter fun i : Fin l => Fin.castSucc i ∈ formulaBoundVars φ).image
              Fin.castSucc).card :=
              (Finset.card_image_of_injective _ (Fin.castSucc_injective l)).symm
        _ ≤ (formulaBoundVars φ).card := by
            apply Finset.card_le_card
            intro j hj
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨i, hi, rfl⟩ := hj
            exact hi
    exact le_trans hsub hφc
  apply uses_fNot hall_c
  refine ⟨?_, uses_fNot hφc hφ⟩
  simpa [bv_fNot] using hc

lemma uses_edgeF {l : ℕ} (u v : Fin l) : usesAtMostVars 2 (edgeF u v) := by
  change (formulaBoundVars (edgeF u v)).card ≤ 2
  rw [bv_edgeF]
  exact Finset.card_le_two

lemma uses_chiF : ∀ (m : ℕ) {l : ℕ} (x : Fin l), usesAtMostVars 2 (chiF m x)
  | 0, _, x => uses_edgeF x x
  | m + 1, l, x => by
      simp only [chiF, usesAtMostVars]
      have hbody : formulaBoundVars ((edgeF (Fin.castSucc x) (Fin.last l)).imp
          (fNot (chiF m (Fin.last l)))) = {Fin.castSucc x, Fin.last l} := by
        simp [formulaBoundVars, bv_edgeF, bv_fNot, bv_chiF]
      refine ⟨?_, ?_, uses_edgeF _ _, uses_fNot ?_ (uses_chiF m _)⟩
      · rw [hbody]
        have hins : insert (Fin.last l) ({Fin.castSucc x, Fin.last l} : Finset (Fin (l + 1))) =
            {Fin.castSucc x, Fin.last l} := by
          ext i; simp
        rw [hins]
        exact Finset.card_le_two
      · rw [bv_edgeF, bv_fNot, bv_chiF]
        have hu : ({Fin.castSucc x, Fin.last l} : Finset (Fin (l + 1))) ∪ {Fin.last l} =
            {Fin.castSucc x, Fin.last l} := by
          ext i; simp
        rw [hu]
        exact Finset.card_le_two
      · rw [bv_chiF]
        simp

lemma uses_noIncomingF {l : ℕ} (x : Fin l) : usesAtMostVars 2 (noIncomingF x) := by
  simp only [noIncomingF, usesAtMostVars]
  refine ⟨?_, uses_fNot ?_ (uses_edgeF _ _)⟩
  · rw [bv_fNot, bv_edgeF]
    have hins : insert (Fin.last l) ({Fin.last l, Fin.castSucc x} : Finset (Fin (l + 1))) =
        {Fin.last l, Fin.castSucc x} := by
      ext i; simp
    rw [hins]
    exact Finset.card_le_two
  · rw [bv_edgeF]
    exact Finset.card_le_two

lemma uses_phiF : ∀ n, 1 ≤ n → usesAtMostVars 2 (phiF n)
  | 0, h => by omega
  | 1, _ => by
      simp only [phiF]
      apply uses_fEx
      · rw [bv_edgeF]; simp
      · rw [bv_edgeF]; exact Finset.card_le_two
      · exact uses_edgeF _ _
  | m + 2, _ => by
      simp only [phiF]
      have hcard : (formulaBoundVars (noIncomingF (Fin.last 0)) ∪
          formulaBoundVars (chiF (m + 1) (Fin.last 0))).card ≤ 2 := by
        rw [bv_noIncomingF, bv_chiF]; simp
      apply uses_fEx
      · rw [bv_fAnd, bv_noIncomingF, bv_chiF]; simp
      · rw [bv_fAnd]; exact hcard
      · refine uses_fAnd hcard ?_ (uses_noIncomingF _) (uses_chiF _ _)
        rw [bv_chiF]; simp

/-! ### Part 7: Semantic evaluation of `phi n` on `G_n` and `H_n` -/

def SemChi (X : MDigraph) : ℕ → X.V → Prop
  | 0, x => X.E x x
  | m + 1, x => ∀ y : X.V, X.E x y → ¬ SemChi X m y

lemma realize_fNot (X : MDigraph) {l : ℕ} (φ : digraphLanguage.BoundedFormula Empty l)
    (xs : Fin l → X.V) :
    @FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
      (toDigraphStructure X) Empty l (fNot φ) Empty.elim xs ↔
    ¬ @FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
      (toDigraphStructure X) Empty l φ Empty.elim xs := by
  simp [fNot, FirstOrder.Language.BoundedFormula.Realize]

lemma realize_fAnd (X : MDigraph) {l : ℕ} (φ ψ : digraphLanguage.BoundedFormula Empty l)
    (xs : Fin l → X.V) :
    @FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
      (toDigraphStructure X) Empty l (fAnd φ ψ) Empty.elim xs ↔
    (@FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
      (toDigraphStructure X) Empty l φ Empty.elim xs ∧
     @FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
      (toDigraphStructure X) Empty l ψ Empty.elim xs) := by
  simp only [fAnd, realize_fNot, FirstOrder.Language.BoundedFormula.realize_imp]
  tauto

lemma realize_fEx (X : MDigraph) {l : ℕ} (φ : digraphLanguage.BoundedFormula Empty (l + 1))
    (xs : Fin l → X.V) :
    @FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
      (toDigraphStructure X) Empty l (fEx φ) Empty.elim xs ↔
    ∃ a : X.V, @FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
      (toDigraphStructure X) Empty (l + 1) φ Empty.elim (Fin.snoc xs a) := by
  simp only [fEx, realize_fNot, FirstOrder.Language.BoundedFormula.realize_all]
  push Not
  rfl

lemma realize_edgeF (X : MDigraph) {l : ℕ} (u v : Fin l) (xs : Fin l → X.V) :
    @FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
      (toDigraphStructure X) Empty l (edgeF u v) Empty.elim xs ↔
    X.E (xs u) (xs v) := by
  rfl

lemma realize_chiF (X : MDigraph) :
    ∀ (m : ℕ) {l : ℕ} (i : Fin l) (xs : Fin l → X.V),
      @FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
        (toDigraphStructure X) Empty l (chiF m i) Empty.elim xs ↔
      SemChi X m (xs i)
  | 0, _, i, xs => realize_edgeF X i i xs
  | m + 1, _, i, xs => by
      simp only [chiF, SemChi, FirstOrder.Language.BoundedFormula.realize_all,
        FirstOrder.Language.BoundedFormula.realize_imp, realize_fNot, realize_edgeF,
        realize_chiF X m, Fin.snoc_castSucc, Fin.snoc_last]

lemma realize_noIncomingF (X : MDigraph) {l : ℕ} (i : Fin l) (xs : Fin l → X.V) :
    @FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
      (toDigraphStructure X) Empty l (noIncomingF i) Empty.elim xs ↔
    ∀ y : X.V, ¬ X.E y (xs i) := by
  simp only [noIncomingF, FirstOrder.Language.BoundedFormula.realize_all,
    realize_fNot, realize_edgeF, Fin.snoc_castSucc, Fin.snoc_last]

lemma realize_phiF_one (X : MDigraph) :
    @FirstOrder.Language.Sentence.Realize digraphLanguage X.V (toDigraphStructure X) (phiF 1) ↔
    ∃ x : X.V, X.E x x := by
  have heq : (default : Empty → X.V) = Empty.elim := Subsingleton.elim _ _
  have hfin : (default : Fin 0 → X.V) = Fin.elim0 := Subsingleton.elim _ _
  change @FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
    (toDigraphStructure X) Empty 0 (phiF 1) default default ↔ _
  rw [heq, hfin, phiF, realize_fEx]
  simp only [realize_edgeF, Fin.snoc_last]

lemma realize_phiF_succ_succ (X : MDigraph) (m : ℕ) :
    @FirstOrder.Language.Sentence.Realize digraphLanguage X.V (toDigraphStructure X)
      (phiF (m + 2)) ↔
    ∃ x : X.V, (∀ y : X.V, ¬ X.E y x) ∧ SemChi X (m + 1) x := by
  have heq : (default : Empty → X.V) = Empty.elim := Subsingleton.elim _ _
  have hfin : (default : Fin 0 → X.V) = Fin.elim0 := Subsingleton.elim _ _
  change @FirstOrder.Language.BoundedFormula.Realize digraphLanguage X.V
    (toDigraphStructure X) Empty 0 (phiF (m + 2)) default default ↔ _
  rw [heq, hfin, phiF, realize_fEx]
  simp only [realize_fAnd, realize_noIncomingF, realize_chiF, Fin.snoc_last]

lemma semChi_sum_inl (X Y : MDigraph) :
    ∀ (m : ℕ) (x : X.V), SemChi (X.sum Y) m (.inl x) ↔ SemChi X m x
  | 0, _ => Iff.rfl
  | m + 1, x => by
      simp only [SemChi]
      constructor
      · intro h y hy hcy
        exact h (.inl y) hy ((semChi_sum_inl X Y m y).mpr hcy)
      · intro h y hy hcy
        cases y with
        | inl y => exact h y hy ((semChi_sum_inl X Y m y).mp hcy)
        | inr _ => exact False.elim hy

lemma semChi_sum_inr (X Y : MDigraph) :
    ∀ (m : ℕ) (y : Y.V), SemChi (X.sum Y) m (.inr y) ↔ SemChi Y m y
  | 0, _ => Iff.rfl
  | m + 1, y => by
      simp only [SemChi]
      constructor
      · intro h z hz hcz
        exact h (.inr z) hz ((semChi_sum_inr X Y m z).mpr hcz)
      · intro h z hz hcz
        cases z with
        | inl _ => exact False.elim hz
        | inr z => exact h z hz ((semChi_sum_inr X Y m z).mp hcz)

lemma semChi_addRoot_some (X : MDigraph) :
    ∀ (m : ℕ) (x : X.V), SemChi X.addRoot m (some x) ↔ SemChi X m x
  | 0, _ => Iff.rfl
  | m + 1, x => by
      simp only [SemChi]
      constructor
      · intro h y hy hcy
        exact h (some y) hy ((semChi_addRoot_some X m y).mpr hcy)
      · intro h y hy hcy
        cases y with
        | none => exact False.elim hy
        | some y => exact h y hy ((semChi_addRoot_some X m y).mp hcy)

def treeARoot (M : ℕ) : ∀ m, (treeA M m).V
  | 0 => ()
  | _ + 1 => none

def treeBRoot (M : ℕ) : ∀ m, (treeB M m).V
  | 0 => ()
  | _ + 1 => none

lemma treeA_R_iff (M : ℕ) : ∀ m (x : (treeA M m).V), (treeA M m).R x ↔ x = treeARoot M m
  | 0, () => by simp [treeA, treeAB, leafLoop, treeARoot]
  | _ + 1, none => ⟨fun _ => rfl, fun _ => trivial⟩
  | _ + 1, some _ => ⟨False.elim, fun h => by cases h⟩

lemma treeB_R_iff (M : ℕ) : ∀ m (x : (treeB M m).V), (treeB M m).R x ↔ x = treeBRoot M m
  | 0, () => by simp [treeB, treeAB, leafNoLoop, treeBRoot]
  | _ + 1, none => ⟨fun _ => rfl, fun _ => trivial⟩
  | _ + 1, some _ => ⟨False.elim, fun h => by cases h⟩

lemma semChi_rep_of_R {X : MDigraph} {m : ℕ}
    (h : ∀ x : X.V, X.R x → ¬ SemChi X m x) :
    ∀ (p : ℕ) (x : (MDigraph.rep p X).V), (MDigraph.rep p X).R x → ¬ SemChi (MDigraph.rep p X) m x
  | 0, x, _ => x.elim
  | p + 1, x, hR => by
      cases x with
      | inl x₀ =>
          intro hchi
          exact h x₀ hR ((semChi_sum_inl X (MDigraph.rep p X) m x₀).mp hchi)
      | inr x' =>
          intro hchi
          exact semChi_rep_of_R h p x' hR ((semChi_sum_inr X (MDigraph.rep p X) m x').mp hchi)

lemma semChi_treeAB_root (M : ℕ) :
    ∀ m, SemChi (treeA M m) m (treeARoot M m) ∧ ¬ SemChi (treeB M m) m (treeBRoot M m)
  | 0 => ⟨trivial, id⟩
  | m + 1 => by
      obtain ⟨ihA, ihB⟩ := semChi_treeAB_root M m
      refine ⟨?_, ?_⟩
      · intro y hy hchi
        cases y with
        | none => exact False.elim hy
        | some z =>
            have hchi' : SemChi (forest M m M 0) m z :=
              (semChi_addRoot_some (forest M m M 0) m z).mp hchi
            cases z with
            | inr e => exact e.elim
            | inl zB =>
                have hchi'' : SemChi (MDigraph.rep M (treeB M m)) m zB :=
                  (semChi_sum_inl (MDigraph.rep M (treeB M m)) (MDigraph.rep 0 (treeA M m)) m zB).mp
                    hchi'
                exact semChi_rep_of_R
                  (fun u hu => by rw [(treeB_R_iff M m u).mp hu]; exact ihB)
                  M zB hy hchi''
      · intro hB
        let y : (treeB M (m + 1)).V := some (.inr (.inl (treeARoot M m)))
        have hyE : (treeB M (m + 1)).E (treeBRoot M (m + 1)) y := by
          change (treeA M m).R (treeARoot M m)
          exact (treeA_R_iff M m (treeARoot M m)).mpr rfl
        have hyChi : SemChi (treeB M (m + 1)) m y := by
          have h1 : SemChi (MDigraph.rep 1 (treeA M m)) m (.inl (treeARoot M m)) :=
            (semChi_sum_inl (treeA M m) MDigraph.empty m (treeARoot M m)).mpr ihA
          have h2 : SemChi (forest M m M 1) m (.inr (.inl (treeARoot M m))) :=
            (semChi_sum_inr (MDigraph.rep M (treeB M m)) (MDigraph.rep 1 (treeA M m)) m _).mpr h1
          exact (semChi_addRoot_some (forest M m M 1) m _).mpr h2
        exact hB y hyE hyChi

lemma hasIncoming_sum {X Y : MDigraph}
    (hX : ∀ x : X.V, ¬ X.R x → ∃ y, X.E y x)
    (hY : ∀ x : Y.V, ¬ Y.R x → ∃ y, Y.E y x) :
    ∀ x : (X.sum Y).V, ¬ (X.sum Y).R x → ∃ y, (X.sum Y).E y x := by
  intro x hx
  cases x with
  | inl x =>
      obtain ⟨y, hy⟩ := hX x hx
      exact ⟨.inl y, hy⟩
  | inr x =>
      obtain ⟨y, hy⟩ := hY x hx
      exact ⟨.inr y, hy⟩

lemma hasIncoming_rep {X : MDigraph}
    (hX : ∀ x : X.V, ¬ X.R x → ∃ y, X.E y x) :
    ∀ (p : ℕ) (x : (MDigraph.rep p X).V), ¬ (MDigraph.rep p X).R x → ∃ y, (MDigraph.rep p X).E y x
  | 0, x, _ => x.elim
  | p + 1, x, hx => hasIncoming_sum hX (hasIncoming_rep hX p) x hx

lemma hasIncoming_addRoot {X : MDigraph}
    (hX : ∀ x : X.V, ¬ X.R x → ∃ y, X.E y x) :
    ∀ x : X.addRoot.V, ¬ X.addRoot.R x → ∃ y, X.addRoot.E y x := by
  intro x hx
  cases x with
  | none => exact False.elim (hx trivial)
  | some z =>
      rcases Classical.em (X.R z) with hR | hNR
      · exact ⟨none, hR⟩
      · obtain ⟨y, hy⟩ := hX z hNR
        exact ⟨some y, hy⟩

lemma hasIncoming_treeAB (M : ℕ) :
    ∀ m, (∀ x : (treeA M m).V, ¬ (treeA M m).R x → ∃ y, (treeA M m).E y x) ∧
         (∀ x : (treeB M m).V, ¬ (treeB M m).R x → ∃ y, (treeB M m).E y x)
  | 0 => ⟨fun _ h => False.elim (h trivial), fun _ h => False.elim (h trivial)⟩
  | m + 1 => by
      obtain ⟨ihA, ihB⟩ := hasIncoming_treeAB M m
      exact ⟨hasIncoming_addRoot (hasIncoming_sum (hasIncoming_rep ihB M) (hasIncoming_rep ihA 0)),
             hasIncoming_addRoot (hasIncoming_sum (hasIncoming_rep ihB M) (hasIncoming_rep ihA 1))⟩

lemma forest_G_realizes_phi (n : ℕ) (hn : 1 ≤ n) :
    @FirstOrder.Language.Sentence.Realize digraphLanguage
      (forest n (n - 1) n 1).V (toDigraphStructure (forest n (n - 1) n 1)) (phiF n) := by
  cases n with
  | zero => omega
  | succ k =>
      cases k with
      | zero =>
          rw [realize_phiF_one]
          refine ⟨.inr (.inl ()), ?_⟩
          trivial
      | succ m =>
          change @FirstOrder.Language.Sentence.Realize digraphLanguage
            (forest (m + 2) (m + 1) (m + 2) 1).V
            (toDigraphStructure (forest (m + 2) (m + 1) (m + 2) 1)) (phiF (m + 2))
          rw [realize_phiF_succ_succ]
          refine ⟨.inr (.inl (treeARoot (m + 2) (m + 1))), ?_, ?_⟩
          · intro y hy
            cases y with
            | inl _ => exact hy
            | inr y' =>
                cases y' with
                | inr e => exact e.elim
                | inl yA =>
                    change (treeA (m + 2) (m + 1)).E yA none at hy
                    cases yA <;> exact hy
          · have h1 : SemChi (MDigraph.rep 1 (treeA (m + 2) (m + 1))) (m + 1)
                (.inl (treeARoot (m + 2) (m + 1))) :=
              (semChi_sum_inl (treeA (m + 2) (m + 1)) MDigraph.empty (m + 1) _).mpr
                (semChi_treeAB_root (m + 2) (m + 1)).1
            exact (semChi_sum_inr (MDigraph.rep (m + 2) (treeB (m + 2) (m + 1)))
              (MDigraph.rep 1 (treeA (m + 2) (m + 1))) (m + 1) _).mpr h1

lemma forest_H_not_realizes_phi (n : ℕ) (hn : 1 ≤ n) :
    ¬ @FirstOrder.Language.Sentence.Realize digraphLanguage
      (forest n (n - 1) n 0).V (toDigraphStructure (forest n (n - 1) n 0)) (phiF n) := by
  cases n with
  | zero => omega
  | succ k =>
      cases k with
      | zero =>
          rw [realize_phiF_one]
          rintro ⟨x, hx⟩
          cases x with
          | inr e => exact e.elim
          | inl xB =>
              cases xB with
              | inr e => exact e.elim
              | inl _ => exact hx
      | succ m =>
          change ¬ @FirstOrder.Language.Sentence.Realize digraphLanguage
            (forest (m + 2) (m + 1) (m + 2) 0).V
            (toDigraphStructure (forest (m + 2) (m + 1) (m + 2) 0)) (phiF (m + 2))
          rw [realize_phiF_succ_succ]
          rintro ⟨x, hnoIn, hChi⟩
          have hR : (forest (m + 2) (m + 1) (m + 2) 0).R x := by
            by_contra hNR
            obtain ⟨ihA, ihB⟩ := hasIncoming_treeAB (m + 2) (m + 1)
            obtain ⟨y, hy⟩ := hasIncoming_sum (hasIncoming_rep ihB (m + 2))
              (hasIncoming_rep ihA 0) x hNR
            exact hnoIn y hy
          cases x with
          | inr e => exact e.elim
          | inl xB =>
              have hChi' : SemChi (MDigraph.rep (m + 2) (treeB (m + 2) (m + 1))) (m + 1) xB :=
                (semChi_sum_inl (MDigraph.rep (m + 2) (treeB (m + 2) (m + 1)))
                  (MDigraph.rep 0 (treeA (m + 2) (m + 1))) (m + 1) xB).mp hChi
              exact semChi_rep_of_R
                (fun u hu => by
                  rw [(treeB_R_iff (m + 2) (m + 1) u).mp hu]
                  exact (semChi_treeAB_root (m + 2) (m + 1)).2)
                (m + 2) xB hR hChi'

lemma forest_nonempty (M m p q : ℕ) (hp : 1 ≤ p) : Nonempty (forest M m p q).V := by
  cases p with
  | zero => omega
  | succ _ => exact ⟨.inl (.inl (treeBRoot M m))⟩

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n →
      ∃ φ : digraphLanguage.Sentence,
        quantifierRank φ = n ∧
        usesAtMostVars 2 φ ∧
        ∀ ψ : digraphLanguage.Sentence,
          quantifierRank ψ < n →
          ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (_ : digraphLanguage.Structure M),
            ¬ (M ⊨ φ ↔ M ⊨ ψ) := by
  intro n hn
  refine ⟨phiF n, qr_phiF n hn, uses_phiF n hn, ?_⟩
  intro ψ hψ
  let G := forest n (n - 1) n 1
  let H := forest n (n - 1) n 0
  have hEF : EFEquiv G H (n - 1) Fin.elim0 Fin.elim0 :=
    forest_efEquiv n (n - 1) (by omega) (n - 1) (le_refl _) n n (by omega) (by omega) 1 0
  have hψ_iff :
      @FirstOrder.Language.Sentence.Realize digraphLanguage G.V (toDigraphStructure G) ψ ↔
      @FirstOrder.Language.Sentence.Realize digraphLanguage H.V (toDigraphStructure H) ψ :=
    efEquiv_sentence G H hEF ψ (by omega)
  have hG : @FirstOrder.Language.Sentence.Realize digraphLanguage G.V (toDigraphStructure G) (phiF n) :=
    forest_G_realizes_phi n hn
  have hH : ¬ @FirstOrder.Language.Sentence.Realize digraphLanguage H.V (toDigraphStructure H) (phiF n) :=
    forest_H_not_realizes_phi n hn
  rcases Classical.em (@FirstOrder.Language.Sentence.Realize digraphLanguage G.V
      (toDigraphStructure G) ψ) with hGψ | hGψ
  · have hHψ := hψ_iff.mp hGψ
    exact ⟨H.V, H.fin, forest_nonempty n (n - 1) n 0 hn, toDigraphStructure H,
      fun h => hH (h.mpr hHψ)⟩
  · exact ⟨G.V, G.fin, forest_nonempty n (n - 1) n 1 hn, toDigraphStructure G,
      fun h => hGψ (h.mp hG)⟩

end Mo158065Proof

theorem OMA.solution : type_of% @OMA.S_mo_158065.main :=
  Mo158065Proof.main_proof
