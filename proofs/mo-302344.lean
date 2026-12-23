import OMAStatements.S_mo_302344

open OMA.S_mo_302344

namespace OMA.P_mo_302344

def H : SimpleGraph Core where
  Adj a b := a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2)
  symm := by
    constructor
    intro a b h
    exact ⟨Ne.symm h.1, h.2.imp Eq.symm Eq.symm⟩
  loopless := by
    constructor
    intro a h
    exact h.1 rfl

instance : DecidableRel H.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a.1 = b.1 ∨ a.2 = b.2)))

def adj (m : ℕ) : Vertex m → Vertex m → Prop
  | .inl a, .inl b => H.Adj a b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True
  | .inr a, .inr b => a ≠ b

def G (m : ℕ) : SimpleGraph (Vertex m) where
  Adj := adj m
  symm := by
    constructor
    intro a b h
    cases a <;> cases b
    · exact H.symm.symm _ _ h
    · trivial
    · trivial
    · exact Ne.symm h
  loopless := by
    constructor
    intro a
    cases a
    · exact H.loopless.irrefl _
    · exact fun h => h rfl

lemma eulerH : euler H = 0 := by decide

lemma linkedH : Linked H := by
  intro a b
  let c : Core := (a.1, b.2)
  have h₁ : Relation.ReflTransGen H.Adj a c := by
    by_cases h : a = c
    · rw [← h]
    · exact .single ⟨h, Or.inl rfl⟩
  have h₂ : Relation.ReflTransGen H.Adj c b := by
    by_cases h : c = b
    · rw [h]
    · exact .single ⟨h, Or.inr rfl⟩
  exact h₁.trans h₂

lemma viaHub (m : ℕ) (a : Vertex m) :
    Relation.ReflTransGen (G m).Adj a (Sum.inr 0) := by
  cases a with
  | inl a => exact .single trivial
  | inr a =>
    by_cases h : a = 0
    · subst a
      exact .refl
    · exact .single h

lemma fromHub (m : ℕ) (a : Vertex m) :
    Relation.ReflTransGen (G m).Adj (Sum.inr 0) a := by
  cases a with
  | inl a => exact .single trivial
  | inr a =>
    by_cases h : a = 0
    · subst a
      exact .refl
    · exact .single (Ne.symm h)

lemma degree (m : ℕ) (v : Vertex m) :
    m + 2 ≤ Nat.card {u // (G m).Adj v u} := by
  cases v with
  | inl a =>
    let f : Fin (m+2) → {u // (G m).Adj (Sum.inl a) u} :=
      fun j => ⟨Sum.inr j, trivial⟩
    have hf : Function.Injective f := by
      intro x y h
      exact Sum.inr.inj (congrArg Subtype.val h)
    simpa using Nat.card_le_card_of_injective f hf
  | inr a =>
    let f : Fin (m+2) → {u // (G m).Adj (Sum.inr a) u} := fun j =>
      if h : j = a then ⟨Sum.inl (0,0), trivial⟩
      else ⟨Sum.inr j, Ne.symm h⟩
    have hf : Function.Injective f := by
      intro x y h
      have hv := congrArg Subtype.val h
      dsimp [f] at hv
      split at hv <;> split at hv <;> simp_all
    simpa using Nat.card_le_card_of_injective f hf

def coreOf {m : ℕ} : Vertex m → Core
  | .inl a => a
  | .inr _ => (0,0)

lemma missing (m : ℕ) (a b : Vertex m)
    (hne : a ≠ b) (hn : ¬ (G m).Adj a b) :
    a = Sum.inl (coreOf a) ∧ b = Sum.inl (coreOf b) ∧
      coreOf a ≠ coreOf b ∧ ¬ H.Adj (coreOf a) (coreOf b) := by
  cases a <;> cases b
  · exact ⟨rfl, rfl, fun h => hne (congrArg Sum.inl h), hn⟩
  · exact False.elim (hn trivial)
  · exact False.elim (hn trivial)
  · exact False.elim (hn (fun h => hne (congrArg Sum.inr h)))

lemma missingCount (m : ℕ) (v : Vertex m) :
    Nat.card {p : Vertex m × Vertex m //
      (G m).Adj v p.1 ∧ (G m).Adj v p.2 ∧ p.1 ≠ p.2 ∧ ¬ (G m).Adj p.1 p.2} ≤ 4 := by
  let f : {p : Vertex m × Vertex m //
      (G m).Adj v p.1 ∧ (G m).Adj v p.2 ∧ p.1 ≠ p.2 ∧ ¬ (G m).Adj p.1 p.2} →
      {p : Core × Core // p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2} := fun p =>
    ⟨(coreOf p.val.1, coreOf p.val.2),
      (missing m _ _ p.property.2.2.1 p.property.2.2.2).2.2⟩
  have hf : Function.Injective f := by
    intro x y h
    have hxy := congrArg Subtype.val h
    have hx := missing m _ _ x.property.2.2.1 x.property.2.2.2
    have hy := missing m _ _ y.property.2.2.1 y.property.2.2.2
    apply Subtype.ext
    apply Prod.ext
    · rw [hx.1, hy.1]
      exact congrArg Sum.inl (congrArg Prod.fst hxy)
    · rw [hx.2.1, hy.2.1]
      exact congrArg Sum.inl (congrArg Prod.snd hxy)
  have hcard : Nat.card {p : Core × Core // p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2} = 4 := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact (Nat.card_le_card_of_injective f hf).trans hcard.le

end OMA.P_mo_302344

open OMA.P_mo_302344

theorem OMA.solution : type_of% @OMA.S_mo_302344.main := by
  intro m
  refine ⟨G m, H, inferInstance, ?_, linkedH, ?_, eulerH, ?_⟩
  · intro a b
    exact (viaHub m a).trans (fromHub m b)
  · intro a b
    rfl
  · intro v
    exact ⟨degree m v, missingCount m v⟩
