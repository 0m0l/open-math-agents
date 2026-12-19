import FormalConjectures.ErdosProblems.«743»
import Mathlib.Combinatorics.Hall.Basic

/-!
Remove one leaf from every guest tree. A partial packing records disjoint core edges
and, for each missing leaf, host vertices at which it can be reattached. Trees may
use the same host vertex. Their chosen *unordered edges* must be distinct.

The first hypothesis constructs cores with at least one individually valid extension
per tree. The second asks for an exchange decreasing the number of subfamilies that
fail Hall's inequality. The matching and the simultaneous leaf reattachment are proved below.
-/
-- Credit: @kasugan0-haruka

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R3

open Filter SimpleGraph
open scoped Classical

private theorem update_injective {V W : Type*} [DecidableEq V] {f : V → W}
    (hf : Function.Injective f) (l : V) (w : W) (fresh : ∀ x, x ≠ l → w ≠ f x) :
    Function.Injective (Function.update f l w) := by
  intro x y h
  by_cases hx : x = l
  · by_cases hy : y = l
    · exact hx.trans hy.symm
    · exact False.elim (fresh y hy (by simpa [hx, Function.update_of_ne hy] using h))
  · by_cases hy : y = l
    · exact False.elim (fresh x hx (by simpa [hy, Function.update_of_ne hx] using h.symm))
    · exact hf (by simpa [Function.update_of_ne hx, Function.update_of_ne hy] using h)

private theorem classify_edge {V W : Type*} [DecidableEq V] (G : SimpleGraph V)
    (l p : V) (hp : p ≠ l) (unique : ∀ v, G.Adj l v → v = p)
    (f : V → W) (w : W) (C : Set (Sym2 W))
    (internal : ∀ x y, x ≠ l → y ≠ l → G.Adj x y → s(f x, f y) ∈ C)
    {e : Sym2 W} (he : e ∈ (G.map (Function.update f l w)).edgeSet) :
    e ∈ C ∨ e = s(f p, w) := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    change (G.map (Function.update f l w)).Adj a b at he
    obtain ⟨_, x, y, hxy, rfl, rfl⟩ := (SimpleGraph.map_adj' (Function.update f l w) G a b).mp he
    by_cases hx : x = l
    · subst x
      have hy := unique y hxy
      subst y
      right
      simpa [Function.update_of_ne hp] using (Sym2.eq_swap (a := w) (b := f p))
    · by_cases hy : y = l
      · subst y
        have hxp := unique x hxy.symm
        subst x
        right
        simp [Function.update_of_ne hp]
      · left
        simpa [Function.update_of_ne hx, Function.update_of_ne hy] using internal x y hx hy hxy

/-- Minimize the number of deficient sets among all feasible list systems. -/
private theorem hall_by_descent {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    {feasible : (I → Finset E) → Prop} (start : ∃ D, feasible D)
    (step : ∀ D, feasible D → (∃ S : Finset I, (S.biUnion D).card < S.card) →
      ∃ Q, feasible Q ∧
        (Finset.univ.filter fun S : Finset I => (S.biUnion Q).card < S.card).card <
        (Finset.univ.filter fun S : Finset I => (S.biUnion D).card < S.card).card) :
    ∃ D, feasible D ∧ ∀ S : Finset I, S.card ≤ (S.biUnion D).card := by
  obtain ⟨D, hD⟩ := start
  let count (A : I → Finset E) := (Finset.univ.filter fun S : Finset I => (S.biUnion A).card < S.card).card
  have ex : ∃ m : ℕ, ∃ A, feasible A ∧ count A = m := ⟨_, D, hD, rfl⟩
  obtain ⟨A, hA, hmin⟩ := Nat.find_spec ex
  refine ⟨A, hA, fun S => ?_⟩
  by_contra! hbad
  obtain ⟨B, hB, hlt⟩ := step A hA ⟨S, hbad⟩
  exact (Nat.find_min ex (show count B < Nat.find ex from hmin ▸ hlt)) ⟨B, hB, rfl⟩

def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ)) →
    let feasible (D : ↥(Set.Icc 2 n) → Finset (Sym2 (Fin n))) : Prop :=
      ∃ (leaf parent : (i : ↥(Set.Icc 2 n)) → Fin i.val)
        (place : (i : ↥(Set.Icc 2 n)) → Fin i.val → Fin n)
        (core : ↥(Set.Icc 2 n) → Set (Sym2 (Fin n))) (options : ↥(Set.Icc 2 n) → Finset (Fin n)),
        (∀ i, parent i ≠ leaf i) ∧
        (∀ i : ↥(Set.Icc 2 n), (T i.val).Adj (leaf i) (parent i)) ∧
        (∀ (i : ↥(Set.Icc 2 n)) v, (T i.val).Adj (leaf i) v → v = parent i) ∧
        (∀ i, Function.Injective (place i)) ∧
        (∀ i x y, x ≠ leaf i → y ≠ leaf i → (T i.val).Adj x y → s(place i x, place i y) ∈ core i) ∧
        (∀ i j, i ≠ j → Disjoint (core i) (core j)) ∧
        (∀ i, (options i).Nonempty) ∧
        (∀ i w, w ∈ options i → ∀ x, x ≠ leaf i → w ≠ place i x) ∧
        (∀ i w, w ∈ options i → ∀ j, s(place i (parent i), w) ∉ core j) ∧
        (∀ i, D i = (options i).image fun w => s(place i (parent i), w))
    ∃ D, feasible D

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ)) →
    let feasible (D : ↥(Set.Icc 2 n) → Finset (Sym2 (Fin n))) : Prop :=
      ∃ (leaf parent : (i : ↥(Set.Icc 2 n)) → Fin i.val)
        (place : (i : ↥(Set.Icc 2 n)) → Fin i.val → Fin n)
        (core : ↥(Set.Icc 2 n) → Set (Sym2 (Fin n))) (options : ↥(Set.Icc 2 n) → Finset (Fin n)),
        (∀ i, parent i ≠ leaf i) ∧
        (∀ i : ↥(Set.Icc 2 n), (T i.val).Adj (leaf i) (parent i)) ∧
        (∀ (i : ↥(Set.Icc 2 n)) v, (T i.val).Adj (leaf i) v → v = parent i) ∧
        (∀ i, Function.Injective (place i)) ∧
        (∀ i x y, x ≠ leaf i → y ≠ leaf i → (T i.val).Adj x y → s(place i x, place i y) ∈ core i) ∧
        (∀ i j, i ≠ j → Disjoint (core i) (core j)) ∧
        (∀ i, (options i).Nonempty) ∧
        (∀ i w, w ∈ options i → ∀ x, x ≠ leaf i → w ≠ place i x) ∧
        (∀ i w, w ∈ options i → ∀ j, s(place i (parent i), w) ∉ core j) ∧
        (∀ i, D i = (options i).image fun w => s(place i (parent i), w))
    ∀ D, feasible D → (∃ S : Finset ↥(Set.Icc 2 n), (S.biUnion D).card < S.card) →
      ∃ Q, feasible Q ∧
        (Finset.univ.filter fun S : Finset ↥(Set.Icc 2 n) => (S.biUnion Q).card < S.card).card <
        (Finset.univ.filter fun S : Finset ↥(Set.Icc 2 n) => (S.biUnion D).card < S.card).card

theorem main : H1 → H2 → type_of% @Erdos743.erdos_743.variants.almost_linear_degree := by
  rintro ⟨a, ha, hA⟩ ⟨b, hb, hB⟩
  refine ⟨min a b, lt_min ha hb, ?_⟩
  filter_upwards [hA, hB, eventually_ge_atTop 2] with n hnA hnB hn
  intro T hT
  have liftBound (c : ℝ) (hc : min a b ≤ c) : ∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) := by
    intro k hk
    refine ⟨(hT k hk).1, (hT k hk).2.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  obtain ⟨D, hD, hall⟩ := hall_by_descent (hnA T (liftBound a (min_le_left _ _)))
    (hnB T (liftBound b (min_le_right _ _)))
  obtain ⟨leaf, parent, f, core, options, hp, _, unique, hinj, internal, hd, _, fresh, free, heq⟩ := hD
  obtain ⟨e, einj, he⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective D).mp hall
  have avail (i : ↥(Set.Icc 2 n)) : ∃ w ∈ options i, s(f i (parent i), w) = e i := by
    have hi := he i
    rw [heq i] at hi
    exact Finset.mem_image.mp hi
  choose w hw eqe using avail
  refine ⟨fun i => Function.update (f i) (leaf i) (w i),
    fun i => update_injective (hinj i) _ _ (fresh i _ (hw i)), ?_⟩
  intro i j hij
  have hne : i ≠ j := fun h => (Nat.ne_of_lt hij) (congrArg Subtype.val h)
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases classify_edge _ _ _ (hp i) (unique i) _ _ _ (internal i) hi with hi | hi <;>
    rcases classify_edge _ _ _ (hp j) (unique j) _ _ _ (internal j) hj with hj | hj
  · exact Set.disjoint_left.mp (hd i j hne) hi hj
  · exact free j _ (hw j) i (hj ▸ hi)
  · exact free i _ (hw i) j (hi ▸ hj)
  · exact hne (einj ((eqe i).symm.trans (hi.symm.trans (hj.trans (eqe j)))))

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R3
