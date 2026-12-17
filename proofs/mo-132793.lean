import OMAStatements.S_mo_132793
import Mathlib
theorem ctx_132793 {α : Type*} (G : OMA.S_mo_132793.Grammar α) (p q : List α) {x y : List α}
    (h : Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) x y) :
    Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) (p ++ x ++ q) (p ++ y ++ q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨l, r, p', q', hlr, rfl, rfl⟩ := hbc
    exact ih.tail ⟨l, r, p ++ p', q' ++ q, hlr, by simp, by simp⟩

theorem closed_132793 {α : Type*} (G : OMA.S_mo_132793.Grammar α)
    (L : OMA.S_mo_132793.ClosedLanguage α) (hG : G ⊆ L.val) {x y : List α}
    (h : Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) x y) : (x, y) ∈ L.val := by
  obtain ⟨hrefl, htrans, hctx⟩ := L.2
  induction h with
  | refl => exact hrefl x
  | tail _ hbc ih =>
    obtain ⟨l, r, p, q, hlr, rfl, rfl⟩ := hbc
    exact htrans _ _ _ ih (hctx l r (hG hlr) p q)

noncomputable def gen_132793 {α : Type*} (G : OMA.S_mo_132793.Grammar α) :
    OMA.S_mo_132793.ClosedLanguage α :=
  ⟨{xy | Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) xy.1 xy.2},
    fun x => Relation.ReflTransGen.refl,
    fun _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2,
    fun _ _ h p q => ctx_132793 G p q h⟩

theorem OMA.solution : type_of% @OMA.S_mo_132793.main := by
  intro α
  refine ⟨gen_132793, fun G x y => Iff.rfl, ?_, ?_⟩
  · intro G L
    constructor
    · intro h rule hr
      apply h
      show Relation.ReflTransGen (OMA.S_mo_132793.rewrite G) rule.1 rule.2
      exact Relation.ReflTransGen.single ⟨rule.1, rule.2, [], [], hr, by simp, by simp⟩
    · intro h xy hxy
      exact closed_132793 G L h hxy
  · intro G S
    constructor
    · intro h rule hr L hL
      exact h hL rule hr
    · intro h L hL rule hr
      exact h hr L hL
