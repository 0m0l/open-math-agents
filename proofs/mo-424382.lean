import OMAStatements.S_mo_424382

open Set Cardinal Function TopologicalSpace
open scoped Cardinal

private theorem select_distinct {I : Type} (A : I → Set ℝ)
    (hA : ∀ i, Cardinal.mk I ≤ Cardinal.mk (A i)) :
    ∃ s : I → ℝ, Injective s ∧ ∀ i, s i ∈ A i := by
  classical
  obtain ⟨ord, wf, ho⟩ := Cardinal.exists_ord_eq_type_lt I
  letI := ord
  letI := wf
  have fresh (i : I) (r : ∀ j : I, j < i → ℝ) :
      ∃ x ∈ A i, ∀ j (hj : j < i), x ≠ r j hj := by
    let R := Set.range (fun j : Set.Iio i => r j j.property)
    have hr : Cardinal.mk R < Cardinal.mk I :=
      Cardinal.mk_range_le.trans_lt (Cardinal.mk_Iio_lt i ho)
    have hn : ¬ A i ⊆ R := fun hs =>
      (hr.not_ge) ((hA i).trans (Cardinal.mk_le_mk_of_subset hs))
    obtain ⟨x, hx, hxr⟩ := Set.not_subset.mp hn
    exact ⟨x, hx, fun j hj he => hxr ⟨⟨j, hj⟩, he.symm⟩⟩
  let step (i : I) (r : ∀ j : I, j < i → ℝ) : ℝ :=
    Classical.choose (fresh i r)
  let s : I → ℝ := WellFoundedLT.fix step
  have he (i : I) : s i = step i (fun j _ => s j) :=
    WellFoundedLT.fix_eq step i
  have hs (i : I) : s i ∈ A i ∧ ∀ j, j < i → s i ≠ s j := by
    rw [he i]
    exact Classical.choose_spec (fresh i (fun j _ => s j))
  refine ⟨s, ?_, fun i => (hs i).1⟩
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((hs j).2 i h hij.symm)
  · exact h
  · exact False.elim ((hs i).2 j h hij)

theorem OMA.solution : type_of% @OMA.S_mo_424382.main := by
  classical
  intro K hK hnK hproper F hF
  let P := {p : Set ℝ // Perfect p ∧ p.Nonempty}
  have hp (p : P) : 𝔠 ≤ Cardinal.mk p.val := by
    obtain ⟨f, hf, _, hi⟩ := p.property.1.exists_nat_bool_injection p.property.2
    have h := Cardinal.mk_le_of_injective
      (f := fun x => (⟨f x, hf ⟨x, rfl⟩⟩ : p.val))
      (fun x y he => hi (congrArg Subtype.val he))
    rwa [← Cardinal.power_def, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.two_power_aleph0] at h
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis ℝ
  let enc (p : P) : Set ℕ := {n | b n ⊆ p.valᶜ}
  have henc : Injective enc := by
    intro p q he
    apply Subtype.ext
    have hc : p.valᶜ = q.valᶜ := by
      apply hb.eq_of_forall_subset_iff p.property.1.closed.isOpen_compl
        q.property.1.closed.isOpen_compl
      rintro U ⟨n, rfl⟩
      change n ∈ enc p ↔ n ∈ enc q
      rw [he]
    exact compl_injective hc
  have hP : Cardinal.mk P ≤ 𝔠 := by
    rw [← Cardinal.mk_set_nat]
    exact Cardinal.mk_le_of_injective henc
  let I := F × P
  have hI : Cardinal.mk I ≤ 𝔠 := by
    dsimp [I]
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact (mul_le_mul' hF hP).trans_eq Cardinal.continuum_mul_self
  obtain ⟨s, si, sm⟩ := select_distinct (fun i : I => i.2.val)
    (fun i => hI.trans (hp i.2))
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y ∉ K := by
    by_contra! h
    exact hproper (Set.eq_univ_of_forall h)
  let g (x : ℝ) : ℝ :=
    if h : ∃ i : I, s i = x then y - (Classical.choose h).1.val x else 0
  refine ⟨g, ?_⟩
  intro f hf p hpp hpn hsub
  let i : I := (⟨f, hf⟩, ⟨p, hpp, hpn⟩)
  have hex : ∃ j : I, s j = s i := ⟨i, rfl⟩
  have hj : Classical.choose hex = i := si (Classical.choose_spec hex)
  have hg : g (s i) + f (s i) = y := by
    dsimp [g]
    rw [dif_pos hex, hj]
    change y - f (s i) + f (s i) = y
    ring
  apply hy
  rw [← hg]
  exact hsub ⟨s i, sm i, rfl⟩
