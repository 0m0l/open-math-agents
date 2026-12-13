import OMAStatements.S_mo_268857
import Mathlib

open Set

theorem OMA.mo268857_part1 (X : Type*) [TopologicalSpace X] [IrreducibleSpace X] :
    OMA.S_mo_268857.HausdorffExponentials X := by
  intro Y _ _
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  refine ⟨⟨Prod.fst, continuous_fst⟩, ?_⟩
  intro Z _ f
  have hconst : ∀ z x, f (z, x) = f (z, x0) := by
    intro z x
    have hc : Continuous fun x : X => f (z, x) := f.continuous.comp (Continuous.prodMk_right z)
    have hs := IsPreirreducible.subsingleton
      ((IrreducibleSpace.isIrreducible_univ X).isPreirreducible.image _ hc.continuousOn)
    exact hs (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ x0))
  refine ⟨⟨fun z => f (z, x0), f.continuous.comp (Continuous.prodMk_left x0)⟩, ?_, ?_⟩
  · intro z x
    simp [hconst z x]
  · intro g hg
    ext z
    have := hg z x0
    simpa using this

theorem OMA.mo268857_irr : @IrreducibleSpace ℝ (OMA.S_mo_268857.cocountable ℝ) := by
  letI := OMA.S_mo_268857.cocountable ℝ
  refine { isPreirreducible_univ := ?_, toNonempty := inferInstance }
  rw [IsPreirreducible]
  rintro u v hu hv ⟨a, -, ha⟩ ⟨b, -, hb⟩
  have hu' : uᶜ.Countable := (show u = ∅ ∨ uᶜ.Countable from hu).resolve_left (by
    rintro rfl; simp at ha)
  have hv' : vᶜ.Countable := (show v = ∅ ∨ vᶜ.Countable from hv).resolve_left (by
    rintro rfl; simp at hb)
  have : ((u ∩ v)ᶜ).Countable := by rw [compl_inter]; exact hu'.union hv'
  have hne : (u ∩ v).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, compl_empty] at this
    exact Set.not_countable_univ this
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, mem_univ _, hx⟩

theorem OMA.mo268857_notcore : ¬ @OMA.S_mo_268857.CoreCompact ℝ (OMA.S_mo_268857.cocountable ℝ) := by
  intro h
  obtain ⟨V, hVo, hx0, hV⟩ := h univ (Or.inr (by simp)) 0 (mem_univ _)
  have hVc : Vᶜ.Countable := (show V = ∅ ∨ Vᶜ.Countable from hVo).resolve_left (by
    rintro rfl; exact absurd hx0 (notMem_empty _))
  have hVinf : V.Infinite := by
    intro hf
    apply Set.not_countable_univ (α := ℝ)
    rw [← union_compl_self V]
    exact hf.countable.union hVc
  let a : ℕ ↪ V := hVinf.natEmbedding
  let W : ℕ → Set ℝ := fun n => ((fun k => (a k : ℝ)) '' {k | n < k})ᶜ
  have ha : Function.Injective (fun k => (a k : ℝ)) :=
    Subtype.val_injective.comp a.injective
  obtain ⟨n, hn⟩ := hV ℕ W (by
      intro i j
      refine ⟨max i j, ?_, ?_⟩
      · intro x hx hx'
        apply hx
        obtain ⟨k, hk, rfl⟩ := hx'
        exact ⟨k, show i < k from lt_of_le_of_lt (le_max_left i j) hk, rfl⟩
      · intro x hx hx'
        apply hx
        obtain ⟨k, hk, rfl⟩ := hx'
        exact ⟨k, show j < k from lt_of_le_of_lt (le_max_right i j) hk, rfl⟩)
    (fun n => Or.inr (by
      simp only [W, compl_compl]
      exact (Set.countable_range _).mono (image_subset_range _ _)))
    (by
      intro x _
      simp only [mem_iUnion]
      by_cases hx : x ∈ range (fun k => (a k : ℝ))
      · obtain ⟨k, rfl⟩ := hx
        refine ⟨k, ?_⟩
        rintro ⟨j, hj, hjk⟩
        have := ha hjk
        subst this
        exact lt_irrefl j (show j < j from hj)
      · refine ⟨0, ?_⟩
        rintro ⟨j, -, rfl⟩
        exact hx ⟨j, rfl⟩)
  have : ((a (n + 1)) : ℝ) ∈ W n := hn (a (n + 1)).2
  exact this ⟨n + 1, Nat.lt_succ_self n, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_268857.main := by
  refine ⟨fun X _ _ => OMA.mo268857_part1 X, ?_, OMA.mo268857_notcore⟩
  exact @OMA.mo268857_part1 ℝ (OMA.S_mo_268857.cocountable ℝ) OMA.mo268857_irr
