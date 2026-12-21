import Mathlib

/-!
# Comparing the Milnor and Grassmannian classifiers of numerable bundles

Source: https://mathoverflow.net/questions/481851
Credit: @samuelkahessay

Kanae Shinjo asks whether the two stated representability results and the
paracompact Hausdorff property give the claimed comparison, and how to
obtain a classifying map on an arbitrary base. We state this implication
for every d and every choice of models of the two classifiers. B with E
stands for Milnor's BU(d) with its universal bundle, and Gr with V for
the infinite complex Grassmannian with its orthonormal frame bundle.
As in the question, their classification properties are inputs. The
paracompact Hausdorff hypotheses concern these two spaces only. For the
Milnor model see also https://mathoverflow.net/questions/459986 (compact
Lie group case).

The conclusion includes a single comparison map that sends *every*
Milnor classifying map to a Grassmannian classifying map by composition.
In particular this takes no choice of a countable trivialization on X.
-/

namespace OMA.S_mo_481851

universe u

abbrev U (d : ℕ) := ↥(Matrix.unitaryGroup (Fin d) ℂ)

/-- Numerable right principal U(d)-bundles. Local charts are equivariant
homeomorphisms over the base. The open cover may have any index type. -/
structure Principal (d : ℕ) (X : TopCat.{u}) where
  total : TopCat.{u}
  proj : C(total, X)
  act : total → U d → total
  act_cont : Continuous (fun z : total × U d => act z.1 z.2)
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p a b, act p (a * b) = act (act p a) b
  proj_act : ∀ p a, proj (act p a) = proj p
  numerable : ∃ (I : Type u) (V : I → Set X) (w : PartitionOfUnity I X),
    (∀ i, IsOpen (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧ w.IsSubordinate V ∧
    ∀ i, ∃ h : {p : total // proj p ∈ V i} ≃ₜ (↥(V i) × U d),
      (∀ p, (h p).1.val = proj p.val) ∧
      ∀ (p : {p : total // proj p ∈ V i}) (a : U d),
        (h ⟨act p.val a, (proj_act p.val a).symm ▸ p.property⟩).2 = (h p).2 * a

/-- P is isomorphic over X to the pullback of Q along f. The map into Q
is equivariant. The last two clauses give injectivity into the fiber product
and the continuous lifting property of a pullback square, respectively.
Taking T to be the fiber product itself supplies the continuous inverse. -/
def Pulls {d : ℕ} {X Y : TopCat.{u}} (P : Principal d X) (Q : Principal d Y)
    (f : C(X, Y)) : Prop :=
  ∃ F : C(P.total, Q.total),
    (∀ p, Q.proj (F p) = f (P.proj p)) ∧
    (∀ p a, F (P.act p a) = Q.act (F p) a) ∧
    (∀ p q, P.proj p = P.proj q → F p = F q → p = q) ∧
    ∀ (T : TopCat.{u}) (a : C(T, X)) (b : C(T, Q.total)),
      (∀ t, Q.proj (b t) = f (a t)) →
      ∃ c : C(T, P.total), (∀ t, P.proj (c t) = a t) ∧ (∀ t, F (c t) = b t)

/-- The pullback map from homotopy classes of maps into Y to isomorphism
classes of numerable bundles over X is bijective. -/
def ClassifiesAt {d : ℕ} {Y : TopCat.{u}} (Q : Principal d Y) (X : TopCat.{u}) : Prop :=
  ∀ P : Principal d X, (∃ f, Pulls P Q f) ∧
    ∀ f g, Pulls P Q f → (Pulls P Q g ↔ f.Homotopic g)

theorem main : ∀ (d : ℕ) (B Gr : TopCat.{u}) (E : Principal d B) (V : Principal d Gr),
    ParacompactSpace B → T2Space B → ParacompactSpace Gr → T2Space Gr →
    (∀ X, ClassifiesAt E X) →
    (∀ X : TopCat.{u}, ParacompactSpace X → T2Space X → ClassifiesAt V X) →
    ∃ h : ContinuousMap.HomotopyEquiv B Gr,
      Pulls E V h.toFun ∧ Pulls V E h.invFun ∧
      (∀ X : TopCat.{u}, ClassifiesAt V X) ∧
      ∀ (X : TopCat.{u}) (P : Principal d X) (f : C(X, B)),
        Pulls P E f ↔ Pulls P V (h.toFun.comp f) := by
  sorry

end OMA.S_mo_481851
