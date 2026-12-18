import OMAStatements.S_mo_385188
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

open OMA.S_mo_385188

namespace OMA_mo_385188

private def updateCoord {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}
    (q : EastonCond Q) (κ : I) (v : (Q κ).Carrier) : EastonCond Q where
  val i := if h : i = κ then h ▸ v else q.val i
  bounded := by
    rcases q.bounded with ⟨b, hb⟩
    refine ⟨max b κ, fun i hi => ?_⟩
    by_cases h : i = κ
    · subst h; exact le_max_right b i
    · rw [dif_neg h] at hi
      exact le_trans (hb i hi) (le_max_left b κ)
  easton := by
    intro μ hμ
    rcases q.easton μ hμ with ⟨α, hαμ, hα⟩
    by_cases hκμ : κ < μ
    · refine ⟨max α κ, max_lt hαμ hκμ, fun i hiμ hi => ?_⟩
      by_cases h : i = κ
      · subst h; exact le_max_right α i
      · rw [dif_neg h] at hi
        exact le_trans (hα i hiμ hi) (le_max_left α κ)
    · refine ⟨α, hαμ, fun i hiμ hi => ?_⟩
      have h : i ≠ κ := fun heq => hκμ (heq ▸ hiμ)
      rw [dif_neg h] at hi
      exact hα i hiμ hi

private lemma eastonCond_ext {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}
    {p q : EastonCond Q} (h : ∀ i, p.val i = q.val i) : p = q := by
  cases p; cases q
  simp only [EastonCond.mk.injEq]
  funext i
  exact h i

private def swapAt {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}
    (κ : I) (q : EastonCond Q × EastonCond Q) : EastonCond Q × EastonCond Q :=
  (updateCoord q.1 κ (q.2.val κ), updateCoord q.2 κ (q.1.val κ))

private lemma swapAt_invol {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}
    (κ : I) (q : EastonCond Q × EastonCond Q) : swapAt κ (swapAt κ q) = q := by
  apply Prod.ext <;> apply eastonCond_ext <;> intro i <;>
    simp only [swapAt, updateCoord] <;> by_cases h : i = κ
  · subst h; simp
  · simp [h]
  · subst h; simp
  · simp [h]

private lemma swapAt_le_iff {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}
    (κ : I) (q r : EastonCond Q × EastonCond Q) :
    ProdCond.le q r ↔ ProdCond.le (swapAt κ q) (swapAt κ r) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> simp only [swapAt, updateCoord] <;> by_cases h : i = κ
    · subst h; simpa using h2 i
    · simp [h]; exact h1 i
    · subst h; simpa using h1 i
    · simp [h]; exact h2 i
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> by_cases h : i = κ
    · subst h; simpa [swapAt, updateCoord] using h2 i
    · simpa [swapAt, updateCoord, h] using h1 i
    · subst h; simpa [swapAt, updateCoord] using h1 i
    · simpa [swapAt, updateCoord, h] using h2 i

private lemma swapAt_eq_self {I : Type 1} [LinearOrder I] {Q : I → SplittingPoset}
    (κ : I) (q : EastonCond Q × EastonCond Q)
    (h1 : q.1.val κ = (Q κ).top) (h2 : q.2.val κ = (Q κ).top) :
    swapAt κ q = q := by
  apply Prod.ext <;> apply eastonCond_ext <;> intro i <;>
    simp only [swapAt, updateCoord] <;> by_cases h : i = κ
  · subst h; simp [h1, h2]
  · simp [h]
  · subst h; simp [h1, h2]
  · simp [h]

private lemma name_bound {I : Type 1} [LinearOrder I]
    (hI : ∀ (ι : Type) (f : ι → I), ∃ b : I, ∀ x : ι, f x < b)
    {Q : I → SplittingPoset}
    (a : ForcingName (EastonCond Q × EastonCond Q)) :
    ∃ b : I, ∀ (π : EastonCond Q × EastonCond Q → EastonCond Q × EastonCond Q),
      (∀ q, (∀ i, b < i → q.1.val i = (Q i).top ∧ q.2.val i = (Q i).top) → π q = q) →
      ForcingName.map π a = a := by
  induction a with
  | mk ι sub cond ih =>
    have hb_sub : ∀ x : ι, ∃ b : I, ∀ π,
        (∀ q, (∀ i, b < i → q.1.val i = (Q i).top ∧ q.2.val i = (Q i).top) → π q = q) →
        ForcingName.map π (sub x) = sub x := ih
    choose bsub hbsub using hb_sub
    choose b1 hb1 using fun x : ι => (cond x).1.bounded
    choose b2 hb2 using fun x : ι => (cond x).2.bounded
    rcases hI ι (fun x => max (bsub x) (max (b1 x) (b2 x))) with ⟨B, hB⟩
    refine ⟨B, fun π hπ => ?_⟩
    simp only [ForcingName.map]
    congr 1
    · funext x
      apply hbsub x π
      intro q hq
      apply hπ q
      intro i hi
      exact hq i (lt_trans (lt_of_le_of_lt (le_max_left _ _) (hB x)) hi)
    · funext x
      apply hπ (cond x)
      intro i hi
      constructor
      · by_contra hne
        have hle := hb1 x i hne
        have hlt : b1 x < i :=
          lt_trans (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (hB x)) hi
        exact not_lt_of_ge hle hlt
      · by_contra hne
        have hle := hb2 x i hne
        have hlt : b2 x < i :=
          lt_trans (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (hB x)) hi
        exact not_lt_of_ge hle hlt

end OMA_mo_385188

theorem OMA.solution : type_of% @OMA.S_mo_385188.main := by
  open OMA_mo_385188 in
  intro I _ hI Q p a
  rcases p.1.bounded with ⟨bp1, hbp1⟩
  rcases p.2.bounded with ⟨bp2, hbp2⟩
  rcases name_bound hI a with ⟨ba, hba⟩
  rcases hI PUnit (fun _ => max ba (max bp1 bp2)) with ⟨κ, hκ⟩
  have hκ' : max ba (max bp1 bp2) < κ := hκ PUnit.unit
  have hbaκ : ba < κ := lt_of_le_of_lt (le_max_left _ _) hκ'
  have hbp1κ : bp1 < κ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hκ'
  have hbp2κ : bp2 < κ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hκ'
  refine ⟨swapAt κ, κ, swapAt_invol κ, swapAt_le_iff κ, ?_, ?_, ?_, ?_⟩
  · apply swapAt_eq_self
    · by_contra hne; exact not_lt_of_ge (hbp1 κ hne) hbp1κ
    · by_contra hne; exact not_lt_of_ge (hbp2 κ hne) hbp2κ
  · apply hba
    intro q hq
    rcases hq κ hbaκ with ⟨hq1, hq2⟩
    exact swapAt_eq_self κ q hq1 hq2
  · intro q
    simp [swapAt, updateCoord]
  · intro q
    by_cases hcomp : ∃ u : (Q κ).Carrier, (Q κ).le u (q.1.val κ) ∧ (Q κ).le u (q.2.val κ)
    · rcases hcomp with ⟨u, hu1, hu2⟩
      rcases (Q κ).splitting u with ⟨y, z, hyu, hzu, hincomp⟩
      refine ⟨(updateCoord q.1 κ y, updateCoord q.2 κ z), ⟨?_, ?_⟩, ?_⟩
      · intro i
        simp only [updateCoord]
        by_cases h : i = κ
        · subst h; simpa using (Q i).le_trans y u (q.1.val i) hyu hu1
        · simp [h]; exact (Q i).le_refl _
      · intro i
        simp only [updateCoord]
        by_cases h : i = κ
        · subst h; simpa using (Q i).le_trans z u (q.2.val i) hzu hu2
        · simp [h]; exact (Q i).le_refl _
      · rintro ⟨w, hw1, hw2⟩
        apply hincomp
        refine ⟨w.val κ, ?_, ?_⟩
        · simpa [updateCoord] using hw1 κ
        · simpa [swapAt, updateCoord] using hw2 κ
    · refine ⟨q, ⟨fun i => (Q i).le_refl _, fun i => (Q i).le_refl _⟩, ?_⟩
      rintro ⟨w, hw1, hw2⟩
      apply hcomp
      refine ⟨w.val κ, hw1 κ, ?_⟩
      simpa [swapAt, updateCoord] using hw2 κ
