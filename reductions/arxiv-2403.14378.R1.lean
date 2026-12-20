import OMAStatements.S_arxiv_2403_14378

/-!
For Agostini and Medini's question (arXiv:2403.14378), it suffices to find
one nonempty relatively open σ-homogeneous piece at a time. In fact every
counterexample has a relatively closed nonempty analytic subspace in which
no such piece exists. A countable subcover of the union of all good open
sets yields this residual subspace directly, without transfinite recursion.
The three steps treat compact sets, Polish patches without any nonempty
σ-compact open part, and analytic sets in which no nonempty open part is
Polish or σ-compact.
-/

namespace OMA.R_arxiv_2403_14378_R1

open Set MeasureTheory OMA.S_arxiv_2403_14378

/-- The compact special case. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (C : Set X),
    IsCompact C → IsSigmaHomogeneous C

/-- Find a good open piece in a Polish subspace with no nonempty σ-compact open piece. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (P : Set X),
    PolishSpace P → P.Nonempty →
    (∀ V : Set X, IsOpen V → (P ∩ V).Nonempty → ¬ IsSigmaCompact (P ∩ V)) →
    ∃ V : Set X, IsOpen V ∧ (P ∩ V).Nonempty ∧ IsSigmaHomogeneous (P ∩ V)

/-- Find a good open piece in the residual analytic case. -/
def H3 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (A : Set X),
    AnalyticSet A → A.Nonempty →
    (∀ V : Set X, IsOpen V → (A ∩ V).Nonempty →
      ¬ PolishSpace (A ∩ V : Set X) ∧ ¬ IsSigmaCompact (A ∩ V)) →
    ∃ V : Set X, IsOpen V ∧ (A ∩ V).Nonempty ∧ IsSigmaHomogeneous (A ∩ V)

variable {X : Type*} [TopologicalSpace X]

private theorem sigma_empty : IsSigmaHomogeneous (∅ : Set X) := by
  refine ⟨fun _ => ∅, by simp, ?_⟩
  exact fun _ x => x.property.elim

private theorem sigma_iUnion {ι : Type*} [Countable ι] (A : ι → Set X)
    (hA : ∀ i, IsSigmaHomogeneous (A i)) : IsSigmaHomogeneous (⋃ i, A i) := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hi => simpa using (sigma_empty (X := X))
  | inr hi =>
    choose S heq hhom using hA
    obtain ⟨e, he⟩ := exists_surjective_nat (ι × ℕ)
    refine ⟨fun n => S (e n).1 (e n).2, ?_, fun n => hhom _ _⟩
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨(e n).1, ?_⟩
      rw [← heq (e n).1]
      exact mem_iUnion_of_mem (e n).2 hn
    · rintro ⟨i, hi⟩
      rw [← heq i] at hi
      obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      obtain ⟨n, hn⟩ := he (i, j)
      exact ⟨n, by simpa only [hn] using hj⟩

private theorem sigma_union {A B : Set X} (ha : IsSigmaHomogeneous A)
    (hb : IsSigmaHomogeneous B) : IsSigmaHomogeneous (A ∪ B) := by
  rw [union_eq_iUnion]
  apply sigma_iUnion
  intro b
  cases b <;> assumption

/-- The largest relatively open σ-homogeneous part leaves a kernel having no
nonempty relatively open σ-homogeneous piece. -/
theorem open_part_and_kernel [SecondCountableTopology X] (A : Set X) :
    ∃ U : Set X, IsOpen U ∧ IsSigmaHomogeneous (A ∩ U) ∧
      ∀ V : Set X, IsOpen V → IsSigmaHomogeneous ((A \ U) ∩ V) → (A \ U) ∩ V = ∅ := by
  classical
  let G : Set (Set X) := {V | IsOpen V ∧ IsSigmaHomogeneous (A ∩ V)}
  let U := ⋃₀ G
  have hu : IsOpen U := isOpen_sUnion fun V hV => hV.1
  obtain ⟨T, hTc, hsub, hcover⟩ := TopologicalSpace.isOpen_sUnion_countable G fun V hV => hV.1
  haveI : Countable T := hTc.to_subtype
  have hpart : IsSigmaHomogeneous (A ∩ U) := by
    have e : (⋃ t : T, A ∩ (t : Set X)) = A ∩ U := by
      rw [show U = ⋃₀ T from hcover.symm]
      ext x
      constructor
      · intro hx
        obtain ⟨t, ha, ht⟩ := mem_iUnion.mp hx
        exact ⟨ha, mem_sUnion.mpr ⟨t.val, t.property, ht⟩⟩
      · rintro ⟨ha, hx⟩
        obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp hx
        exact mem_iUnion_of_mem (⟨t, ht⟩ : T) ⟨ha, hxt⟩
    rw [← e]
    exact sigma_iUnion _ fun t => (hsub t.2).2
  refine ⟨U, hu, hpart, ?_⟩
  intro V hv hp
  have e : A ∩ (U ∪ V) = (A ∩ U) ∪ ((A \ U) ∩ V) := by ext x; simp only [mem_inter_iff, mem_union, mem_sdiff]; tauto
  have good : U ∪ V ∈ G := ⟨hu.union hv, by rw [e]; exact sigma_union hpart hp⟩
  have inc : U ∪ V ⊆ U := subset_sUnion_of_mem good
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨_, hx⟩, hvx⟩
  exact hx (inc (Or.inr hvx))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2403_14378.main := by
  classical
  intro h1 h2 h3 X _ _ A hA
  obtain ⟨U, hu, hp, hk⟩ := open_part_and_kernel A
  let K := A \ U
  have han : AnalyticSet K := by
    change AnalyticSet (A ∩ Uᶜ)
    rw [inter_eq_iInter]
    apply AnalyticSet.iInter
    intro b
    cases b
    · exact hu.isClosed_compl.analyticSet
    · exact hA
  by_contra hbad
  have hK : K.Nonempty := by
    by_contra hn
    have hempty : A \ U = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hsub : A ⊆ U := sdiff_eq_empty.mp hempty
    exact hbad (by simpa only [inter_eq_left.mpr hsub] using hp)
  have noPiece (V : Set X) (hV : IsOpen V) (hne : (K ∩ V).Nonempty) :
      ¬ IsSigmaHomogeneous (K ∩ V) := by
    intro h
    exact hne.ne_empty (hk V hV h)
  have noSigmaCompact (V : Set X) (hV : IsOpen V) (hne : (K ∩ V).Nonempty) :
      ¬ IsSigmaCompact (K ∩ V) := by
    rintro ⟨C, hC, hcover⟩
    apply noPiece V hV hne
    rw [← hcover]
    exact sigma_iUnion C fun n => h1 X (C n) (hC n)
  have nowhere (V : Set X) (hV : IsOpen V) (hne : (K ∩ V).Nonempty) :
      ¬ PolishSpace (K ∩ V : Set X) := by
    intro hpol
    have notSigmaCompact (W : Set X) (hW : IsOpen W) (hnW : ((K ∩ V) ∩ W).Nonempty) :
        ¬ IsSigmaCompact ((K ∩ V) ∩ W) := by
      rw [inter_assoc] at hnW ⊢
      exact noSigmaCompact _ (hV.inter hW) hnW
    obtain ⟨W, hW, hnW, hsW⟩ := h2 X (K ∩ V) hpol hne notSigmaCompact
    rw [inter_assoc] at hnW hsW
    exact noPiece _ (hV.inter hW) hnW hsW
  obtain ⟨V, hv, hne, hs⟩ := h3 X K han hK
    (fun V hV hn => ⟨nowhere V hV hn, noSigmaCompact V hV hn⟩)
  exact noPiece V hv hne hs

end OMA.R_arxiv_2403_14378_R1
