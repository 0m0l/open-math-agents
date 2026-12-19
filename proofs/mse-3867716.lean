import OMAStatements.S_mse_3867716
import Mathlib

/-!
Decode a tuple of naturals as a graph using the smaller endpoint first.
Every simple graph has an encoding by zeros and ones. The two finite branches
say exactly that one of the vertex sets is a clique in the graph or its
complement. The truth of any particular unresolved Ramsey threshold is not
needed to build its sentence.
-/

open OMA.S_mse_3867716 FirstOrder Language

private def coded {n : ℕ} (z : PairVar n → ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ z (min i j, max i j) = 0
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa only [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem encodes {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ z : PairVar n → ℕ, coded z = G := by
  classical
  refine ⟨fun e => if G.Adj e.1 e.2 then 0 else 1, ?_⟩
  ext i j
  change (i ≠ j ∧ (if G.Adj (min i j) (max i j) then (0 : ℕ) else 1) = 0) ↔ G.Adj i j
  rcases le_total i j with h | h
  · simp [min_eq_left h,max_eq_right h]
    exact fun e => e.ne
  · simp [min_eq_right h,max_eq_left h, G.adj_comm j i]
    exact fun e => e.ne

private theorem clique_iff {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    G.IsClique (S : Set (Fin n)) ↔ ∀ e : Internal S, G.Adj e.val.1 e.val.2 := by
  constructor
  · intro h e
    exact h e.property.1 e.property.2.1 e.property.2.2
  · intro h i hi j hj hne
    exact h ⟨(i,j),hi,hj,hne⟩

private theorem interpret {n r b : ℕ} (z : PairVar n → ℕ) (v : Empty → ℕ) :
    (homogeneous n r true ⊔ homogeneous n b false).Realize (Sum.elim v z) ↔
    (∃ S : Finset (Fin n), S.card = r ∧ (coded z).IsClique (S : Set (Fin n))) ∨
    (∃ S : Finset (Fin n), S.card = b ∧ (coded z)ᶜ.IsClique (S : Set (Fin n))) := by
  simp only [homogeneous, Formula.realize_sup, Formula.realize_iSup, Formula.realize_iInf,
    ↓reduceIte, Bool.false_eq_true, test, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, presburger.realize_zero, Sum.elim_inr]
  apply or_congr
  · constructor
    · rintro ⟨S, hs⟩
      exact ⟨S.val, S.property, (clique_iff _ _).mpr fun e => ⟨e.property.2.2, hs e⟩⟩
    · rintro ⟨S, hS, hs⟩
      exact ⟨⟨S,hS⟩, fun e => ((clique_iff _ _).mp hs e).2⟩
  · constructor
    · rintro ⟨S, hs⟩
      refine ⟨S.val, S.property, (clique_iff _ _).mpr fun e => ?_⟩
      exact ⟨e.property.2.2, fun h => hs e h.2⟩
    · rintro ⟨S, hS, hs⟩
      refine ⟨⟨S,hS⟩, fun e he => ?_⟩
      exact ((clique_iff _ _).mp hs e).2 ⟨e.property.2.2, he⟩

theorem OMA.solution : type_of% @OMA.S_mse_3867716.main := by
  intro n r b
  simp only [threshold, Sentence.Realize, Formula.realize_iAlls, interpret]
  constructor
  · intro h G
    obtain ⟨z,rfl⟩ := encodes G
    exact h z
  · intro h z
    exact h (coded z)
