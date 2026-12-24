import OMAStatements.S_mse_1294014

namespace OMA.P_mse_1294014

open FirstOrder OMA.S_mse_1294014
open scoped FirstOrder

lemma realize_distinctVars {M α : Type} [setLanguage.Structure M] {k : ℕ}
    (f : Fin k → α) (v : α → M) :
    (distinctVars f).Realize v ↔ Function.Injective (v ∘ f) := by
  simp only [distinctVars, Language.Formula.realize_iInf, Language.Formula.realize_not,
    varEq, Language.Formula.realize_equal, Language.Term.realize_var]
  constructor
  · intro h i j hij
    by_contra hne
    exact h ⟨(i, j), hne⟩ hij
  · intro h ij heq
    exact ij.property (h heq)

lemma realize_coveredVars {M α : Type} [setLanguage.Structure M] {k l : ℕ}
    (f : Fin k → α) (g : Fin l → α) (v : α → M) :
    (coveredVars f g).Realize v ↔ ∀ i, ∃ j, v (f i) = v (g j) := by
  simp only [coveredVars, Language.Formula.realize_iInf, Language.Formula.realize_iSup,
    varEq, Language.Formula.realize_equal, Language.Term.realize_var]

lemma realize_sameSize {M : Type} [setLanguage.Structure M] {k l : ℕ}
    (e : Fin k ↪ M) : M ⊨ sameSize k l ↔ k = l := by
  simp only [sameSize, Language.Sentence.Realize, Language.Formula.realize_iExs,
    Language.Formula.realize_inf, realize_distinctVars, realize_coveredVars,
    Function.comp_def, Sum.elim_inr]
  constructor
  · rintro ⟨v, ⟨hLeft, hRight⟩, hLR, hRL⟩
    let left : Fin k → M := fun i => v (Sum.inl i)
    let right : Fin l → M := fun j => v (Sum.inr j)
    have hRange : Set.range left = Set.range right := by
      apply Set.Subset.antisymm
      · rintro _ ⟨i, rfl⟩
        obtain ⟨j, hj⟩ := hLR i
        exact ⟨j, hj.symm⟩
      · rintro _ ⟨j, rfl⟩
        obtain ⟨i, hi⟩ := hRL j
        exact ⟨i, hi.symm⟩
    let bij : Fin k ≃ Fin l := (Equiv.ofInjective left hLeft).trans
      ((Equiv.setCongr hRange).trans (Equiv.ofInjective right hRight).symm)
    simpa using Fintype.card_congr bij
  · rintro rfl
    refine ⟨Sum.elim e e, ⟨e.injective, e.injective⟩, ?_, ?_⟩
    · intro i
      exact ⟨i, rfl⟩
    · intro j
      exact ⟨j, rfl⟩

lemma realize_primeSentence {M : Type} [setLanguage.Structure M] {n : ℕ}
    (e : Fin n ↪ M) (hn : 2 ≤ n) : M ⊨ primeSentence n ↔ n.Prime := by
  unfold primeSentence Language.Sentence.Realize
  rw [Language.Formula.realize_iInf]
  change (∀ ab : Fin n × Fin n,
    ¬(M ⊨ sameSize n ((ab.1.val + 2) * (ab.2.val + 2)))) ↔ _
  simp only [realize_sameSize e]
  constructor
  · intro h
    by_contra hNotPrime
    obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hNotPrime
    have ha₂ : 2 ≤ a := by
      by_contra! ha₂
      interval_cases a <;> simp_all
    have hb₂ : 2 ≤ b := by
      by_contra! hb₂
      interval_cases b <;> simp_all
    let i : Fin n := ⟨a - 2, by omega⟩
    let j : Fin n := ⟨b - 2, by omega⟩
    have hi : i.val + 2 = a := by dsimp [i]; omega
    have hj : j.val + 2 = b := by dsimp [j]; omega
    exact h (i, j) (by simpa only [hi, hj] using hab.symm)
  · intro hp ab heq
    exact Nat.not_prime_of_mul_eq heq.symm (by omega) (by omega) hp

abbrev natStructure (p : Prop) : setLanguage.Structure ℕ where
  funMap f := Empty.elim f
  RelMap _ _ := p

def natModel (p : Prop) : Language.Theory.ModelType.{0, 0, 0} setLanguage.infiniteTheory :=
  letI := natStructure p
  Language.Theory.ModelType.of _ ℕ

lemma infiniteTheory_incomplete : ¬setLanguage.infiniteTheory.IsComplete := by
  let member : setLanguage.Relations 2 := ⟨rfl⟩
  intro hc
  rcases hc.2 member.reflexive with h | h
  · have hm := Language.Theory.models_sentence_iff.mp h (natModel False)
    have hr := Language.Relations.realize_reflexive.mp hm
    exact hr.refl (show ↑(natModel False) from (0 : ℕ))
  · have hm := Language.Theory.models_sentence_iff.mp h (natModel True)
    apply (Language.Sentence.realize_not _).mp hm
    apply Language.Relations.realize_reflexive.mpr
    exact ⟨fun _ => True.intro⟩

lemma prime_in_model (T : setLanguage.Theory) {n : ℕ}
    (hCard : T ⊨ᵇ Language.Sentence.cardGe setLanguage n) (hn : 2 ≤ n)
    (M : Language.Theory.ModelType.{0, 0, 0} T) : M ⊨ primeSentence n ↔ n.Prime := by
  have hSize : (n : Cardinal) ≤ Cardinal.mk M :=
    (Language.Sentence.realize_cardGe setLanguage n).mp (Language.Theory.models_sentence_iff.mp hCard M)
  rw [← Cardinal.mk_fin] at hSize
  obtain ⟨e⟩ := (Cardinal.le_def (Fin n) M).mp hSize
  exact realize_primeSentence e hn

end OMA.P_mse_1294014

open FirstOrder OMA.S_mse_1294014 OMA.P_mse_1294014
open scoped FirstOrder

theorem OMA.solution : type_of% @OMA.S_mse_1294014.main := by
  refine ⟨⟨natModel False⟩, infiniteTheory_incomplete, ?_⟩
  intro T n hSat hCard hn
  obtain ⟨M₀⟩ := hSat
  have hPositive : (T ⊨ᵇ primeSentence n) ↔ n.Prime := by
    rw [Language.Theory.models_sentence_iff]
    exact ⟨fun h => (prime_in_model T hCard hn M₀).mp (h M₀),
      fun h M => (prime_in_model T hCard hn M).mpr h⟩
  have hNegative : (T ⊨ᵇ (primeSentence n).not) ↔ ¬n.Prime := by
    rw [Language.Theory.models_sentence_iff]
    simp only [Language.Sentence.realize_not, prime_in_model T hCard hn]
    exact ⟨fun h => h M₀, fun h _ => h⟩
  exact ⟨hPositive, hNegative, (Classical.em n.Prime).imp hPositive.mpr hNegative.mpr⟩
