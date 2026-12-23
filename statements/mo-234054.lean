import Mathlib

namespace OMA.S_mo_234054

-- Work over ℂ with X = ℙ¹ embedded by |O(d)| as a rational normal curve.
-- X is smooth projective Fano since its anticanonical bundle is O(2).
abbrev Line := Option ℂ

noncomputable def proj (x y : ℂ) : Line :=
  if y = 0 then none else some (x / y)

-- A base-point-free pair of binary forms gives a morphism to the abstract X.
def HasDegree (f : Line → Line) (k : ℕ) : Prop :=
  ∃ p q : MvPolynomial (Fin 2) ℂ, p.IsHomogeneous k ∧ q.IsHomogeneous k ∧
    ∀ x y : ℂ, x ≠ 0 ∨ y ≠ 0 →
      let a := MvPolynomial.eval ![x, y] p
      let b := MvPolynomial.eval ![x, y] q
      (a ≠ 0 ∨ b ≠ 0) ∧ f (proj x y) = proj a b

-- Each oriented edge records the preimage of a node on its source component.
structure StableMap (d e : ℕ) where
  n : ℕ
  G : SimpleGraph (Fin n)
  tree : G.IsTree
  node : Fin n → Fin n → Line
  distinct : ∀ i, Set.InjOn (node i) (G.neighborSet i)
  f : Fin n → Line → Line
  deg : Fin n → ℕ
  morphism : ∀ i, HasDegree (f i) (deg i)
  glue : ∀ i j, G.Adj i j → f i (node i j) = f j (node j i)
  stable : ∀ i, deg i = 0 → 3 ≤ (G.neighborSet i).ncard
  total : d * (∑ i, deg i) = e

variable {d e : ℕ}

def Isomorphic (A B : StableMap d e) : Prop :=
  ∃ (σ : A.G ≃g B.G) (u : Fin A.n → Line → Line),
    (∀ i, HasDegree (u i) 1) ∧
    (∀ i j, A.G.Adj i j → u i (A.node i j) = B.node (σ i) (σ j)) ∧
    ∀ i x, A.f i x = B.f (σ i) (u i x)

abbrev Moduli (d e : ℕ) := Quot (@Isomorphic d e)

-- For the desired example even the topology on the geometric points is unique.
theorem main : ∃ d e : ℕ, 0 < d ∧ 1 < e ∧
    Nonempty (Moduli d e) ∧ Subsingleton (Moduli d e) ∧
    ∀ _ : TopologicalSpace (Moduli d e),
      ∃ C ∈ irreducibleComponents (Moduli d e),
        (∀ A : StableMap d e, Quot.mk Isomorphic A ∈ C → A.n = 1) ∧
        ∃ U : Set (Moduli d e), IsOpen U ∧ C ⊆ closure (C ∩ U) ∧
          ∀ A : StableMap d e, Quot.mk Isomorphic A ∈ C ∩ U →
            ∀ i, ∃ S : Set Line, S.Finite ∧ Set.InjOn (A.f i) Sᶜ := by sorry

end OMA.S_mo_234054
