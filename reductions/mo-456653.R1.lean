import OMAStatements.S_mo_456653

-- Credit: @bigdegenenergy
namespace OMA.R_mo_456653_R1

open FirstOrder Language OMA.S_mo_456653

-- Ground equational fragment of completeness.
def H1 : Prop :=
  ∀ s t : arithLang.Term (Empty ⊕ Fin 0),
    (ℕ ⊨ BoundedFormula.equal s t) → PA ⊨ᵇ BoundedFormula.equal s t

-- Soundness and extension of ground evaluation to the bounded diagram.
-- The premise supplies the arithmetic part; the remaining work includes
-- showing that elements below standard numerals are standard.
def H2 : Prop :=
  (ℕ ⊨ PA) ∧ ∀ M : Theory.ModelType.{0,0,0} PA,
    (∀ t : arithLang.Term (Empty ⊕ Fin 0),
      M ⊨ BoundedFormula.equal t (numeral (t.realize
        (Sum.elim (default : Empty → ℕ) (default : Fin 0 → ℕ))))) →
    ∀ (k : ℕ) (φ : arithLang.BoundedFormula Empty k), IsDelta0 φ →
      ∀ v : Fin k → ℕ, φ.Realize default v ↔
        φ.Realize (default : Empty → M) (fun i => (numeral (v i)).realize
          (Sum.elim (default : Empty → M) (default : Fin 0 → M)))

-- Single-code existential normal form (including coding finite lists of
-- witnesses for bounded universals), and dummy-variable weakening.
def H3 : Prop :=
  (∀ σ : arithLang.Sentence, IsSigma1 σ →
    ∃ D : arithLang.BoundedFormula Empty 1, IsDelta0 D ∧
      ∀ M : Theory.ModelType.{0,0,0} PA, (M ⊨ σ) ↔ (M ⊨ D.ex)) ∧
  (∀ σ : arithLang.Sentence, IsSigma1 σ →
    ∃ P : arithLang.BoundedFormula Empty 1, IsSigma1 P ∧
      ∀ M : Theory.ModelType.{0,0,0} PA, (M ⊨ BoundedFormula.all P) ↔ (M ⊨ σ))

lemma num_nat (n : ℕ) (v : Empty ⊕ Fin 0 → ℕ) :
    (numeral n).realize v = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numeral]
    change (numeral n).realize v + 1 = n + 1
    rw [ih]

lemma sent (M : Type) [arithLang.Structure M] (φ : arithLang.BoundedFormula Empty 0)
    (v : Empty → M) (w : Fin 0 → M) : (M ⊨ φ) ↔ φ.Realize v w := by
  unfold Sentence.Realize Formula.Realize
  rw [Subsingleton.elim v (default : Empty → M), Subsingleton.elim w (default : Fin 0 → M)]

lemma sigma_transfer (h : H1) (b : H2) (c : H3)
    (σ : arithLang.Sentence) (hs : IsSigma1 σ) (ht : ℕ ⊨ σ) : PA ⊨ᵇ σ := by
  letI : ℕ ⊨ PA := b.1
  obtain ⟨D, hd, he⟩ := c.1 σ hs
  have hn : ℕ ⊨ D.ex := (he (Theory.ModelType.of PA ℕ)).mp ht
  rw [sent ℕ D.ex default default] at hn
  obtain ⟨n, hw⟩ := BoundedFormula.realize_ex.mp hn
  apply Theory.models_sentence_iff.mpr
  intro M
  apply (he M).mpr
  rw [sent M D.ex default default]
  apply BoundedFormula.realize_ex.mpr
  have diag := b.2 M (by
    intro t
    refine Theory.models_sentence_iff.mp (h t _ ?_) M
    rw [sent ℕ _ default default, BoundedFormula.Realize, num_nat]) 1 D hd (Fin.snoc default n)
  have hw' := diag.mp hw
  let f : ℕ → M := fun i => (numeral i).realize
    (Sum.elim (default : Empty → M) (default : Fin 0 → M))
  refine ⟨f n, ?_⟩
  have eq : (fun i : Fin 1 => f ((Fin.snoc default n : Fin 1 → ℕ) i)) =
      (Fin.snoc default (f n) : Fin 1 → M) := by
    funext i
    rw [Subsingleton.elim i (Fin.last 0)]
    simp only [Fin.snoc_last]
  rw [← eq]
  exact hw'

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_456653.main := by
  intro a b c
  letI : ℕ ⊨ PA := b.1
  have sc := sigma_transfer a b c
  have truth : ∀ σ : arithLang.Sentence, IsPi1 σ → Indep PA σ → ℕ ⊨ σ := by
    intro σ hp hi
    by_contra hn
    exact hi.2 (sc σ.not (.not_pi1 hp) ((Sentence.realize_not ℕ).mpr hn))
  refine ⟨b.1, ?_, sc, ?_, ?_⟩
  · intro P
    constructor
    · intro hi hn
      by_contra hr
      exact hn (hi ⟨fun h => hn (Theory.models_sentence_iff.mp h (Theory.ModelType.of PA ℕ)), hr⟩)
    · intro hr hi
      by_contra hn
      exact hi.2 (hr hn)
  · intro P hp
    refine ⟨?_, truth _ (.all hp)⟩
    intro n hn
    have pi : IsPi1 (instNumeral P n) :=
      .all (.imp (.of_delta0 (.equal _ _)) hp)
    exact sc _ (.not_pi1 pi) ((Sentence.realize_not ℕ).mpr hn)
  · intro σ hp hi
    obtain ⟨P, hs, he⟩ := c.2 σ.not (.not_pi1 hp)
    refine ⟨P, hs, ⟨?_, ?_⟩, ?_⟩
    · intro h
      apply hi.2
      exact Theory.models_sentence_iff.mpr fun M => (he M).mp (Theory.models_sentence_iff.mp h M)
    · intro h
      apply hi.1
      apply Theory.models_sentence_iff.mpr
      intro M
      by_contra hn
      exact (Sentence.realize_not M).mp (Theory.models_sentence_iff.mp h M)
        ((he M).mpr ((Sentence.realize_not M).mpr hn))
    · intro h
      have hn : ℕ ⊨ σ.not := (he (Theory.ModelType.of PA ℕ)).mp h
      exact (Sentence.realize_not ℕ).mp hn (truth σ hp hi)

end OMA.R_mo_456653_R1
