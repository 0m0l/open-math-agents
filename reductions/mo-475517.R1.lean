import OMAStatements.S_mo_475517
import Mathlib.Data.List.Indexes
import Mathlib.Data.Nat.Find

/- Reduction credited to @bigdegenenergy.

The countable case uses the first eligible witness. Its selection cells are
measurable in any family closed under complements and countable unions, so it
works both with Borel tests and with analytic tests. The remaining selection
problems concern closed trees not hit by any countable family, and analytic
relations that are neither closed-tree bodies nor countably hit.
-/

namespace OMA.R_mo_475517_R1

open OMA.S_mo_475517

/-- Countable-witness selection given measurable eligibility tests. The inverse
image of even an arbitrary output predicate is measurable for this selector. -/
def H1 : Prop :=
  ∀ (M : ((ℕ → Bool) → Prop) → Prop),
    (∀ S : (ℕ → Bool) → Prop, M S → M (fun X => ¬ S X)) →
    (∀ F : ℕ → (ℕ → Bool) → Prop, (∀ j, M (F j)) → M (fun X => ∃ j, F j X)) →
    ∀ (R : (ℕ → Bool) → (ℕ → Bool) → Prop) (outputs : ℕ → ℕ → Bool),
      (∀ j, M (fun X => R X (outputs j))) →
      (∀ X, ∃ j, R X (outputs j)) →
      ∃ Z : (ℕ → Bool) → (ℕ → Bool), (∀ X, R X (Z X)) ∧
        (∀ B : (ℕ → Bool) → Prop, M (fun X => B (Z X)))

/-- The closed-tree case when no countable list meets every section. -/
def H2 : Prop :=
  ∀ (T : List (Bool × Bool) → Prop), IsTree T →
    (∀ X : ℕ → Bool, ∃ Y : ℕ → Bool, ∀ n, T (prefixOf (fun i => (X i, Y i)) n)) →
    (¬ ∃ outputs : ℕ → ℕ → Bool,
      ∀ X : ℕ → Bool, ∃ j : ℕ, ∀ n, T (prefixOf (fun i => (X i, outputs j i)) n)) →
    ∃ Z : (ℕ → Bool) → (ℕ → Bool),
      (∀ X : ℕ → Bool, ∀ n, T (prefixOf (fun i => (X i, Z X i)) n)) ∧
      (∀ B : (ℕ → Bool) → Prop, IsBorel B → IsBorel (fun X => B (Z X)))

/-- The remaining analytic case: no countable list meets every section, and
there is no closed-tree presentation without auxiliary witnesses. -/
def H3 : Prop :=
  ∀ (R : (ℕ → Bool) → (ℕ → Bool) → Prop), IsAnalytic2 R →
    (∀ X, ∃ Y, R X Y) →
    (¬ ∃ outputs : ℕ → ℕ → Bool, ∀ X, ∃ j, R X (outputs j)) →
    (¬ ∃ T : List (Bool × Bool) → Prop, IsTree T ∧
      ∀ X Y, R X Y ↔ ∀ n, T (prefixOf (fun i => (X i, Y i)) n)) →
    ∃ Z : (ℕ → Bool) → (ℕ → Bool), (∀ X, R X (Z X)) ∧
      (∀ B : (ℕ → Bool) → Prop, IsBorel B → IsSigma11Measurable (fun X => B (Z X)))

/-- Borel relations admit the tree presentation in the definition of analyticity. -/
def H4 : Prop :=
  ∀ R : (ℕ → Bool) → (ℕ → Bool) → Prop, IsBorel2 R → IsAnalytic2 R

private lemma predOr {α : Type} {M : (α → Prop) → Prop}
    (hUnion : ∀ F : ℕ → α → Prop, (∀ j, M (F j)) → M (fun x => ∃ j, F j x))
    {P Q : α → Prop} (hP : M P) (hQ : M Q) : M (fun x => P x ∨ Q x) := by
  classical
  have h : M (fun x => ∃ j : ℕ, (if j = 0 then P else Q) x) :=
    hUnion (fun j => if j = 0 then P else Q) (by
      intro j
      by_cases hj : j = 0 <;> simp [hj, hP, hQ])
  have he : (fun x => ∃ j : ℕ, (if j = 0 then P else Q) x) = (fun x => P x ∨ Q x) := by
    funext x
    apply propext
    constructor
    · rintro ⟨j, hj⟩
      by_cases hj0 : j = 0
      · exact Or.inl (by simpa [hj0] using hj)
      · exact Or.inr (by simpa [hj0] using hj)
    · rintro (hp | hq)
      · exact ⟨0, by simpa using hp⟩
      · exact ⟨1, by simpa using hq⟩
  exact he ▸ h

private lemma predAnd {α : Type} {M : (α → Prop) → Prop}
    (hCompl : ∀ P : α → Prop, M P → M (fun x => ¬ P x))
    (hUnion : ∀ F : ℕ → α → Prop, (∀ j, M (F j)) → M (fun x => ∃ j, F j x))
    {P Q : α → Prop} (hP : M P) (hQ : M Q) : M (fun x => P x ∧ Q x) := by
  classical
  have h := hCompl _ (predOr hUnion (hCompl _ hP) (hCompl _ hQ))
  simpa only [not_or, not_not] using h

/-- Verify the countable-witness special case by measurable least-index cells. -/
lemma countableWitnessSelection : H1 := by
  classical
  intro M hCompl hUnion R outputs hTests hHit
  let idx : (ℕ → Bool) → ℕ := fun X => Nat.find (hHit X)
  have hGood (X : ℕ → Bool) : R X (outputs (idx X)) := Nat.find_spec (hHit X)
  have hTrue : M (fun _ => True) := by
    have he : (fun X => ∃ j, R X (outputs j)) = (fun _ => True) :=
      funext (fun X => propext ⟨fun _ => trivial, fun _ => hHit X⟩)
    exact he ▸ hUnion _ hTests
  have hFalse : M (fun _ => False) := by simpa using hCompl _ hTrue
  have hCells (j : ℕ) : M (fun X => idx X = j) := by
    have hPrevious : M (fun X => ∃ i, i < j ∧ R X (outputs i)) := by
      apply hUnion
      intro i
      by_cases hi : i < j
      · simpa only [hi, true_and] using hTests i
      · simpa only [hi, false_and] using hFalse
    have he : (fun X => idx X = j) =
        (fun X => R X (outputs j) ∧ ¬ ∃ i, i < j ∧ R X (outputs i)) := by
      funext X
      apply propext
      constructor
      · intro h
        subst j
        exact ⟨hGood X, fun ⟨i, hi, hRi⟩ => Nat.find_min (hHit X) hi hRi⟩
      · rintro ⟨hj, hPrev⟩
        exact le_antisymm (Nat.find_min' (hHit X) hj)
          (le_of_not_gt (fun hi => hPrev ⟨idx X, hi, hGood X⟩))
    rw [he]
    exact predAnd hCompl hUnion (hTests j) (hCompl _ hPrevious)
  refine ⟨fun X => outputs (idx X), hGood, ?_⟩
  intro B
  have hu : M (fun X => ∃ j, idx X = j ∧ B (outputs j)) := by
    apply hUnion
    intro j
    by_cases hj : B (outputs j)
    · simpa only [hj, and_true] using hCells j
    · simpa only [hj, and_false] using hFalse
  have he : (fun X => ∃ j, idx X = j ∧ B (outputs j)) =
      (fun X => B (outputs (idx X))) := by
    funext X
    apply propext
    exact ⟨fun ⟨j, h, hj⟩ => h.symm ▸ hj, fun hx => ⟨idx X, rfl, hx⟩⟩
  exact he ▸ hu

private lemma borelFirst {S : (ℕ → Bool) → Prop} (h : IsBorel S) :
    IsBorel2 (fun X _ => S X) := by
  induction h with
  | cyl n b => exact IsBorel2.cylX n b
  | compl _ ih => exact IsBorel2.compl ih
  | iUnion _ ih => exact IsBorel2.iUnion ih

private lemma borelConst (p : Prop) : IsBorel (fun _ => p) := by
  classical
  have h : IsBorel (fun X => X 0 = false ∨ X 0 = true) :=
    predOr (fun _ hF => IsBorel.iUnion hF) (IsBorel.cyl 0 false) (IsBorel.cyl 0 true)
  have he : (fun X : ℕ → Bool => X 0 = false ∨ X 0 = true) = (fun _ => True) := by
    funext X
    cases hX : X 0 <;> simp [hX]
  have ht : IsBorel (fun _ => True) := he ▸ h
  by_cases hp : p
  · simpa only [hp] using ht
  · simpa only [hp, not_true_eq_false] using IsBorel.compl ht

private lemma arithBorel (φ : ArithFormula) (env : ℕ → ℕ) :
    IsBorel2 (fun X Y => φ.eval X Y env) := by
  induction φ generalizing env with
  | eq s t => exact borelFirst (borelConst (s.eval env = t.eval env))
  | memX t => exact IsBorel2.cylX (t.eval env) true
  | memY t => exact IsBorel2.cylY (t.eval env) true
  | not φ ih => exact IsBorel2.compl (ih env)
  | and φ ψ ihφ ihψ =>
    exact @predAnd ((ℕ → Bool) × (ℕ → Bool))
      (fun P => IsBorel2 (fun X Y => P (X, Y)))
      (fun _ h => IsBorel2.compl h) (fun _ h => IsBorel2.iUnion h)
      (fun p => φ.eval p.1 p.2 env) (fun p => ψ.eval p.1 p.2 env) (ihφ env) (ihψ env)
  | existsN φ ih => exact IsBorel2.iUnion (fun j => ih (updateEnv env j))

private lemma borelFiniteTest (Y : ℕ → Bool) (n : ℕ) (P : List (Bool × Bool) → Prop) :
    IsBorel (fun X => P (prefixOf (fun i => (X i, Y i)) n)) := by
  induction n generalizing P with
  | zero => exact borelConst (P [])
  | succ n ih =>
    have both (b : Bool) : IsBorel (fun X => X n = b ∧
        P (prefixOf (fun i => (X i, Y i)) n ++ [(b, Y n)])) :=
      predAnd (fun _ h => IsBorel.compl h) (fun _ h => IsBorel.iUnion h)
        (IsBorel.cyl n b) (ih (fun s => P (s ++ [(b, Y n)])))
    have he : (fun X => P (prefixOf (fun i => (X i, Y i)) (n + 1))) =
        (fun X : ℕ → Bool =>
          (X n = false ∧ P (prefixOf (fun i => (X i, Y i)) n ++ [(false, Y n)])) ∨
          (X n = true ∧ P (prefixOf (fun i => (X i, Y i)) n ++ [(true, Y n)]))) := by
      funext X
      cases hX : X n <;> simp [prefixOf, hX]
    rw [he]
    exact predOr (fun _ h => IsBorel.iUnion h) (both false) (both true)

private lemma closedSlice (T : List (Bool × Bool) → Prop) (Y : ℕ → Bool) :
    IsBorel (fun X => ∀ n, T (prefixOf (fun i => (X i, Y i)) n)) := by
  classical
  have h := IsBorel.compl (IsBorel.iUnion (fun n => IsBorel.compl (borelFiniteTest Y n T)))
  simpa only [not_exists, not_not] using h

private lemma prefixLength {α : Type} (f : ℕ → α) (n : ℕ) : (prefixOf f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixOf, ih]

private lemma analyticSlice {R : (ℕ → Bool) → (ℕ → Bool) → Prop}
    (h : IsAnalytic2 R) (Y : ℕ → Bool) : IsAnalytic (fun X => R X Y) := by
  obtain ⟨T, hT, hR⟩ := h
  let lift : List (Bool × ℕ) → List (Bool × Bool × ℕ) :=
    List.mapIdx (fun i a => (a.1, Y i, a.2))
  have hAppend (s : List (Bool × ℕ)) (a : Bool × ℕ) :
      lift (s ++ [a]) = lift s ++ [(a.1, Y s.length, a.2)] := List.mapIdx_append_one
  have hLift (X : ℕ → Bool) (a : ℕ → ℕ) (n : ℕ) :
      lift (prefixOf (fun i => (X i, a i)) n) = prefixOf (fun i => (X i, Y i, a i)) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [prefixOf, hAppend, ih, prefixLength]
  refine ⟨fun s => T (lift s), ?_, ?_⟩
  · intro s a ha
    change T (lift (s ++ [a])) at ha
    rw [hAppend] at ha
    exact hT _ _ ha
  · intro X
    simpa only [hLift] using hR X Y

private lemma closedSelection (h1 : H1) (h2 : H2) (T : List (Bool × Bool) → Prop)
    (hT : IsTree T)
    (htot : ∀ X : ℕ → Bool, ∃ Y : ℕ → Bool, ∀ n, T (prefixOf (fun i => (X i, Y i)) n)) :
    ∃ Z : (ℕ → Bool) → (ℕ → Bool),
      (∀ X : ℕ → Bool, ∀ n, T (prefixOf (fun i => (X i, Z X i)) n)) ∧
      (∀ B : (ℕ → Bool) → Prop, IsBorel B → IsBorel (fun X => B (Z X))) := by
  classical
  by_cases hc : ∃ outputs : ℕ → ℕ → Bool,
      ∀ X : ℕ → Bool, ∃ j : ℕ, ∀ n, T (prefixOf (fun i => (X i, outputs j i)) n)
  · obtain ⟨outputs, hHit⟩ := hc
    obtain ⟨Z, hZ, hm⟩ := h1 IsBorel (fun _ h => IsBorel.compl h) (fun _ h => IsBorel.iUnion h)
      (fun X Y => ∀ n, T (prefixOf (fun i => (X i, Y i)) n))
      outputs (fun j => closedSlice T (outputs j)) hHit
    exact ⟨Z, hZ, fun B _ => hm B⟩
  · exact h2 T hT htot hc

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_475517.main := by
  classical
  intro h1 h2 h3 h4
  have liftBorel {P : (ℕ → Bool) → Prop} (hp : IsBorel P) : IsSigma11Measurable P :=
    IsSigma11Measurable.analytic (analyticSlice (h4 _ (borelFirst hp)) (fun _ => false))
  have select (R : (ℕ → Bool) → (ℕ → Bool) → Prop) (ha : IsAnalytic2 R)
      (htot : ∀ X, ∃ Y, R X Y) :
      ∃ Z : (ℕ → Bool) → (ℕ → Bool), (∀ X, R X (Z X)) ∧
        (∀ B : (ℕ → Bool) → Prop, IsBorel B → IsSigma11Measurable (fun X => B (Z X))) := by
    by_cases hc : ∃ outputs : ℕ → ℕ → Bool, ∀ X, ∃ j, R X (outputs j)
    · obtain ⟨outputs, hHit⟩ := hc
      obtain ⟨Z, hZ, hm⟩ := h1 IsSigma11Measurable
        (fun _ h => IsSigma11Measurable.compl h) (fun _ h => IsSigma11Measurable.iUnion h)
        R outputs (fun j => IsSigma11Measurable.analytic (analyticSlice ha (outputs j))) hHit
      exact ⟨Z, hZ, fun B _ => hm B⟩
    · by_cases ht : ∃ T : List (Bool × Bool) → Prop, IsTree T ∧
          ∀ X Y, R X Y ↔ ∀ n, T (prefixOf (fun i => (X i, Y i)) n)
      · obtain ⟨T, hT, hR⟩ := ht
        obtain ⟨Z, hZ, hm⟩ := closedSelection h1 h2 T hT (by
          intro X
          obtain ⟨Y, hY⟩ := htot X
          exact ⟨Y, (hR X Y).mp hY⟩)
        exact ⟨Z, fun X => (hR X (Z X)).mpr (hZ X), fun B hB => liftBorel (hm B hB)⟩
      · exact h3 R ha htot hc ht
  exact ⟨arithBorel, h4, select, fun φ env => select _ (h4 _ (arithBorel φ env)),
    closedSelection h1 h2⟩

end OMA.R_mo_475517_R1
