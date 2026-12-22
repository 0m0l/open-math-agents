import OMAReductions.R_arxiv_2107_06974_R1

open OMA.S_arxiv_2107_06974 Finset Equiv

theorem OMA.solution : OMA.R_arxiv_2107_06974_R1.H3 := by
  intro r m n k h guaranteed π
  let f : Fin m → Fin n := fun i => π (Fin.castLE h i)
  have fi : Function.Injective f := π.injective.comp (Fin.strictMono_castLE h).injective
  let s := univ.image f
  have hs : s.card = m := by rw [card_image_of_injective _ fi, card_univ, Fintype.card_fin]
  let e := s.orderIsoOfFin hs
  let g : Fin m → s := fun i => ⟨f i, mem_image_of_mem f (mem_univ i)⟩
  have gb : Function.Bijective g := by
    refine ⟨fun i j eq => fi (congrArg Subtype.val eq), ?_⟩
    intro x
    obtain ⟨i,_,hi⟩ := mem_image.mp x.property
    exact ⟨i, Subtype.ext hi⟩
  let q := (Equiv.ofBijective g gb).trans e.symm.toEquiv
  have rank (i j : Fin m) : q i < q j ↔ f i < f j :=
    show e.symm (g i) < e.symm (g j) ↔ g i < g j from e.symm.lt_iff_lt
  obtain ⟨p,mono,inj,pat⟩ := guaranteed q
  refine ⟨fun a i => Fin.castLE h (p a i), fun a => (Fin.strictMono_castLE h).comp (mono a),
    (Fin.strictMono_castLE h).injective.comp inj, ?_⟩
  intro a b i j
  exact (rank _ _).symm.trans ((pat a b i j).trans (rank _ _))
