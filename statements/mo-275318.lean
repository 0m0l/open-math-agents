import Mathlib

open Set Function Topology

namespace OMA.S_mo_275318

noncomputable section

universe u

variable {B C : Type u} [TopologicalSpace B] [TopologicalSpace C]

/-- The pushout of C and a second copy of B along the subset A of B. -/
structure Double (A : Set B) (i : C(B, C)) where
  point : C ⊕ {b : B // b ∉ A}

namespace Double

def left (A : Set B) (i : C(B, C)) (c : C) : Double A i := ⟨Sum.inl c⟩

def right (A : Set B) (i : C(B, C)) (b : B) : Double A i := by
  classical
  exact if hb : b ∈ A then left A i (i b) else ⟨Sum.inr ⟨b, hb⟩⟩

instance (A : Set B) (i : C(B, C)) : TopologicalSpace (Double A i) :=
  TopologicalSpace.coinduced (Sum.elim (left A i) (right A i)) inferInstance

def jC (A : Set B) (i : C(B, C)) : C(C, Double A i) :=
  ⟨left A i, by
    change Continuous (Sum.elim (left A i) (right A i) ∘ Sum.inl)
    apply Continuous.comp _ continuous_inl
    exact continuous_coinduced_rng⟩

def jB (A : Set B) (i : C(B, C)) : C(B, Double A i) :=
  ⟨right A i, by
    change Continuous (Sum.elim (left A i) (right A i) ∘ Sum.inr)
    apply Continuous.comp _ continuous_inr
    exact continuous_coinduced_rng⟩

def fold (A : Set B) (i : C(B, C)) : C(Double A i, C) where
  toFun d := d.point.elim id (fun b : {b : B // b ∉ A} => i b.val)
  continuous_toFun := by
    apply continuous_coinduced_dom.mpr
    apply continuous_sum_dom.mpr
    refine ⟨continuous_id, ?_⟩
    have heq : (fun d : Double A i => d.point.elim id (fun b : {b : B // b ∉ A} => i b.val)) ∘ right A i = i := by
      funext b
      by_cases hb : b ∈ A
      · simp [right, hb, left]
      · simp [right, hb]
    change Continuous ((fun d : Double A i => d.point.elim id (fun b : {b : B // b ∉ A} => i b.val)) ∘ right A i)
    rw [heq]
    exact i.continuous

end Double

abbrev FixedOn {X : Type u} [TopologicalSpace X] (S : Set B) (i : C(B, C))
    (f : C(B, X)) :=
  {g : C(C, X) // ∀ b ∈ S, g (i b) = f b}

def inclusion {A : Set B} {i : C(B, C)} {X : Type u} [TopologicalSpace X]
    (f : C(B, X)) : C(FixedOn univ i f, FixedOn A i f) where
  toFun g := ⟨g.val, fun b _ => g.property b (mem_univ b)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- Bijectivity on path components, phrased using representatives. -/
def BijectiveOnComponents {Y X : Type u} [TopologicalSpace Y] [TopologicalSpace X]
    (q : C(Y, X)) : Prop :=
  (∀ x, ∃ y, Joined (q y) x) ∧ (∀ y₀ y₁, Joined (q y₀) (q y₁) → Joined y₀ y₁)

def firstMap (A : Set B) (i : C(B, C)) : FixedOn A i (Double.jB A i) :=
  ⟨Double.jC A i, fun b hb => by simp [Double.jB, Double.jC, Double.right, hb]⟩

def foldMap (A : Set B) (i : C(B, C)) (s : FixedOn univ i (Double.jB A i)) :
    FixedOn univ i i :=
  ⟨(Double.fold A i).comp s.val, fun b _ => by
    change (Double.fold A i) (s.val (i b)) = i b
    rw [s.property b (mem_univ b)]
    by_cases hb : b ∈ A
    · simp [Double.jB, Double.fold, Double.right, hb, Double.left]
    · simp [Double.jB, Double.fold, Double.right, hb]⟩

def identityMap (i : C(B, C)) : FixedOn univ i i :=
  ⟨ContinuousMap.id C, fun _ _ => rfl⟩

/-- A test involving only the pushout, its fold, and the original space C. -/
def FoldCriterion (A : Set B) (i : C(B, C)) : Prop :=
  ∃ s : FixedOn univ i (Double.jB A i),
    Joined (firstMap A i) (inclusion (Double.jB A i) s) ∧
    Joined (identityMap i) (foldMap A i s)

/--
A necessary condition for a universal weak homotopy equivalence is that every inclusion
be a bijection on path components. The criterion is already equivalent to that condition,
and suffices for every inclusion to be a homotopy equivalence.
-/
theorem main :
    ∀ (A : Set B) (i : C(B, C)), IsClosed A → IsClosedEmbedding i →
    ((∀ (X : Type u) [TopologicalSpace X] (f : C(B, X)),
        BijectiveOnComponents (inclusion (A := A) (i := i) f)) ↔ FoldCriterion A i) ∧
    (FoldCriterion A i → ∀ (X : Type u) [TopologicalSpace X] (f : C(B, X)),
        ∃ e : ContinuousMap.HomotopyEquiv (FixedOn univ i f) (FixedOn A i f),
          e.toFun = inclusion f) := by
  sorry

end

end OMA.S_mo_275318
