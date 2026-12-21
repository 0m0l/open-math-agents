import OMAStatements.S_mo_334690

open FirstOrder FirstOrder.Language OMA.S_mo_334690

namespace OMA.P_mo_334690

variable {L : FirstOrder.Language.{0, 0}} {M α β : Type} [s : L.Structure M]

private theorem realize_lowerTerm (R : RelAssignment M) (v : α → M)
    (t : (WithPreds L).Term α) :
    (lowerTerm t).realize v = @Term.realize (WithPreds L) M (expand s R) α v t := by
  induction t with
  | var => rfl
  | func f ts ih =>
    simp only [lowerTerm, Term.realize_func]
    exact congrArg (fun xs => s.funMap f xs) (funext ih)

private theorem realize_translatedTerm (R : RelAssignment M)
    {n : ℕ} (a : α → M) (b : β → M) (xs : Fin n → M)
    (t : (WithPreds L).Term (β ⊕ Fin n)) :
    (translatedTerm t).realize (Sum.elim (Sum.elim a b) xs) =
      @Term.realize (WithPreds L) M (expand s R) _ (Sum.elim b xs) t := by
  rw [translatedTerm, Term.realize_relabel, realize_lowerTerm R]
  congr 1
  funext i
  cases i <;> rfl

private theorem realize_replace (R : RelAssignment M)
    (σ : ∀ k : ℕ, ℕ → L.Formula (α ⊕ Fin k)) (a : α → M)
    (ha : ∀ k j xs, xs ∈ R k j ↔ (σ k j).Realize (Sum.elim a xs))
    (b : β → M) {n : ℕ} (φ : (WithPreds L).BoundedFormula β n)
    (xs : Fin n → M) :
    (replace σ φ).Realize (Sum.elim a b) xs ↔
      @BoundedFormula.Realize (WithPreds L) M (expand s R) β n φ b xs := by
  induction φ with
  | falsum => rfl
  | equal t u =>
    simp only [replace, BoundedFormula.Realize, realize_translatedTerm R]
  | @rel n k r ts =>
    cases r with
    | inl r =>
      simp only [replace, BoundedFormula.Realize, realize_translatedTerm R]
      rfl
    | inr j =>
      rw [replace, BoundedFormula.realize_relabel, BoundedFormula.realize_subst,
        Formula.boundedFormula_realize_eq_realize]
      simp only [Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
      let ys : Fin k → M := fun i =>
        @Term.realize (WithPreds L) M (expand s R) _ (Sum.elim b xs) (ts i)
      change _ ↔ ys ∈ R k j
      rw [ha k j ys]
      apply iff_of_eq
      apply congrArg (fun v => (σ k j).Realize v)
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact realize_translatedTerm R a b xs (ts i)
  | imp p q ihp ihq =>
    simp only [replace, BoundedFormula.realize_imp, ihp, ihq]
  | all p ih =>
    simp only [replace, BoundedFormula.realize_all, ih]

private theorem realize_replace_formula (R : RelAssignment M)
    (σ : ∀ k : ℕ, ℕ → L.Formula (α ⊕ Fin k)) (a : α → M)
    (ha : ∀ k j xs, xs ∈ R k j ↔ (σ k j).Realize (Sum.elim a xs))
    (b : β → M) (φ : (WithPreds L).Formula β) :
    Formula.Realize (replace σ φ) (Sum.elim a b) ↔
      @Formula.Realize (WithPreds L) M (expand s R) β φ b :=
  realize_replace R σ a ha b φ default

private theorem realize_close [Nonempty M] (φ : L.Formula α) :
    M ⊨ close φ ↔ ∀ a : α → M, φ.Realize a := by
  classical
  rw [close, Sentence.Realize, Formula.realize_iAlls]
  simp only [Formula.realize_relabel, Function.comp_def, Sum.elim_inr]
  have agree (a : φ.freeVarFinset → M) (b : α → M)
      (h : ∀ x : φ.freeVarFinset, a x = b x) :
      Formula.Realize (φ.restrictFreeVar id) a ↔ φ.Realize b :=
    BoundedFormula.realize_restrictFreeVar b h
  constructor
  · intro h a
    exact (agree (fun x => a x) a (fun _ => rfl)).mp (h fun x => a x)
  · intro h a
    let b (x : α) : M := if hx : x ∈ φ.freeVarFinset then a ⟨x, hx⟩
      else Classical.choice ‹Nonempty M›
    exact (agree a b (fun x => by simp [b, x.property])).mpr (h b)

private def definableDomains (L : FirstOrder.Language.{0, 0}) (M : Type)
    [L.Structure M] : RelationDomains M :=
  fun k => {R | ∃ φ : L.Formula (M ⊕ Fin k),
    ∀ xs, xs ∈ R ↔ φ.Realize (Sum.elim id xs)}

private theorem definable_comprehension :
    PredComprehension s (definableDomains L M) := by
  classical
  intro R hR α k φ a
  have h : ∀ n j, ∃ δ : L.Formula (M ⊕ Fin n),
      ∀ xs, xs ∈ R n j ↔ δ.Realize (Sum.elim id xs) := hR
  choose δ hδ using h
  let g : M ⊕ (α ⊕ Fin k) → M ⊕ Fin k := Sum.elim Sum.inl (Sum.map a id)
  refine ⟨Formula.relabel g (replace δ φ), ?_⟩
  intro xs
  change @Formula.Realize (WithPreds L) M (expand s R) _ φ (Sum.elim a xs) ↔ _
  rw [Formula.realize_relabel]
  have hg : Sum.elim id xs ∘ g = Sum.elim id (Sum.elim a xs) := by
    funext i
    rcases i with _ | (_ | _) <;> rfl
  rw [hg]
  exact (realize_replace_formula R δ id hδ (Sum.elim a xs) φ).symm

private theorem definable_expansion
    {T : L.Theory} {S : (WithPreds L).Theory}
    [Nonempty M] [hM : M ⊨ firstTheory T S] :
    HenkinModel T S s (definableDomains L M) := by
  classical
  refine ⟨fun φ hφ => hM.realize_of_mem φ (Or.inl hφ), ?_, definable_comprehension, ?_⟩
  · intro k
    exact ⟨∅, ⊥, fun xs => by simp⟩
  · intro R hR φ hφ
    have h : ∀ n j, ∃ δ : L.Formula (M ⊕ Fin n),
        ∀ xs, xs ∈ R n j ↔ δ.Realize (Sum.elim id xs) := hR
    choose δ hδ using h
    have hc : M ⊨ close (replace δ φ) :=
      hM.realize_of_mem _ (Or.inr ⟨φ, hφ, M, δ, rfl⟩)
    exact (realize_replace_formula R δ id hδ default φ).mp
      ((realize_close (replace δ φ)).mp hc (Sum.elim id default))

private def includePreds (L : FirstOrder.Language.{0, 0}) : L →ᴸ WithPreds L where
  onFunction := fun {_} f => f
  onRelation := fun {_} r => Sum.inl r

private theorem henkin_reduct
    {T : L.Theory} {S : (WithPreds L).Theory} {D : RelationDomains M}
    [Nonempty M] (h : HenkinModel T S s D) :
    M ⊨ firstTheory T S := by
  classical
  obtain ⟨hT, hD, hcomp, hS⟩ := h
  choose A hA using hD
  let R₀ : RelAssignment M := fun k _ => A k
  letI : (WithPreds L).Structure M := expand s R₀
  haveI : (includePreds L).IsExpansionOn M :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  constructor
  intro ψ hψ
  rcases hψ with hψ | ⟨φ, hφ, α, σ, rfl⟩
  · exact hT ψ hψ
  · apply (realize_close _).mpr
    intro valuation
    let a : α → M := valuation ∘ Sum.inl
    let R : RelAssignment M := fun k j => {xs | (σ k j).Realize (Sum.elim a xs)}
    have hR : Allowed D R := by
      intro k j
      have hh := hcomp R₀ (fun n _ => hA n) α k ((includePreds L).onFormula (σ k j)) a
      convert hh using 1
      ext xs
      exact ((includePreds L).realize_onFormula (σ k j)).symm
    have hm := hS R hR φ hφ
    have hi := (realize_replace_formula R σ a (fun _ _ _ => Iff.rfl) default φ).mpr hm
    have hv : Sum.elim a default = valuation := by
      funext i
      rcases i with i | i
      · rfl
      · exact i.elim
    rwa [hv] at hi

private theorem conservativity {T : L.Theory} {S : (WithPreds L).Theory} :
    Conservative T S := by
  intro ψ
  constructor
  · intro h
    apply Theory.models_sentence_iff.mpr
    intro N
    exact h N inferInstance inferInstance (definableDomains L N) definable_expansion
  · intro h N hn s D hd
    letI : Nonempty N := hn
    letI : L.Structure N := s
    letI : N ⊨ firstTheory T S := henkin_reduct hd
    exact Theory.ModelsBoundedFormula.realize_sentence h N

private theorem effective_translation {T : L.Theory} {S : (WithPreds L).Theory}
    (h : Conservative T S) :
    EffectiveTranslation T S := by
  intro sentence check conclusion hCheck hConclusion hComplete hSound
  let search (c : ℕ) := Nat.rfind (fun q => Part.some (check c q))
  have hSearch : Partrec search := Partrec.rfind hCheck.partrec₂
  refine ⟨fun p => (Part.ofOption (conclusion p)).bind search,
    (Computable.ofOption hConclusion).bind (hSearch.comp Computable.snd).to₂, ?_⟩
  intro p c hp
  have he : ∃ q, check c q = true := (hComplete c).mpr ((h (sentence c)).mp (hSound p c hp))
  have hb : c ∈ Part.ofOption (conclusion p) := by simp [hp]
  dsimp only
  rw [Part.bind_of_mem hb]
  refine ⟨Nat.rfind_dom.mpr ?_, ?_⟩
  · obtain ⟨q, hq⟩ := he
    exact ⟨q, by simp [hq], fun _ => Part.some_dom _⟩
  · intro q hq
    simpa using Nat.rfind_spec hq

theorem result (L : FirstOrder.Language.{0, 0}) (T : L.Theory) (S : (WithPreds L).Theory) :
    Conservative T S ∧ EffectiveTranslation T S :=
  ⟨conservativity, effective_translation conservativity⟩

end OMA.P_mo_334690

theorem OMA.solution : type_of% @OMA.S_mo_334690.main :=
  ⟨OMA.P_mo_334690.result _ _ _, OMA.P_mo_334690.result _ _ _, OMA.P_mo_334690.result⟩
