import OMAStatements.S_mo_9945
import Mathlib

private theorem ringHom_apply_eq_self (e : ℝ →+* ℝ) (r : ℝ) : e r = r := by
  have hnonneg : ∀ {a : ℝ}, 0 ≤ a → 0 ≤ e a := by
    intro a ha
    rw [← Real.sq_sqrt ha, map_pow]
    exact sq_nonneg (e (Real.sqrt a))
  have hpos : ∀ {a : ℝ}, 0 < a → 0 < e a := by
    intro a ha
    have h0 := hnonneg ha.le
    rcases h0.eq_or_lt with hz | hz
    · have ha0 : a = 0 := e.injective (by simpa using hz.symm)
      exact ((ne_of_gt ha) ha0).elim
    · exact hz
  have hstrict : StrictMono e := by
    intro a b hab
    have hp := hpos (sub_pos.mpr hab)
    rw [map_sub, sub_pos] at hp
    exact hp
  have hrat (q : ℚ) : e (q : ℝ) = (q : ℝ) := by
    exact map_ratCast e q
  apply le_antisymm
  · by_contra hle
    have hr : r < e r := lt_of_not_ge hle
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr
    have hlt : e r < (q : ℝ) := by
      have h := hstrict hq1
      rwa [hrat q] at h
    exact (not_lt_of_ge hq2.le) hlt
  · by_contra hle
    have hr : e r < r := lt_of_not_ge hle
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hr
    have hlt : (q : ℝ) < e r := by
      have h := hstrict hq2
      rwa [hrat q] at h
    exact (not_lt_of_ge hq1.le) hlt

private theorem eval_eq_of_forall
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {a b : Z} (h : ∀ f : C(Z, ℝ), f a = f b) : a = b := by
  classical
  by_contra hab
  obtain ⟨f, hfa, hfb, _⟩ :=
    exists_continuous_zero_one_of_isClosed
      (isClosed_singleton : IsClosed ({a} : Set Z))
      (isClosed_singleton : IsClosed ({b} : Set Z))
      (Set.disjoint_singleton.mpr hab)
  have he := h f
  have ha : f a = 0 := hfa rfl
  have hb : f b = 1 := hfb rfl
  rw [ha, hb] at he
  exact zero_ne_one he

private theorem exists_continuous_representation
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X]
    (Φ : C(X, ℝ) ≃+* C(Y, ℝ)) :
    ∃ h : Y → X, Continuous h ∧
      ∀ (f : C(X, ℝ)) (y : Y), Φ f y = f (h y) := by
  classical
  have hconst (c : ℝ) (y : Y) :
      Φ (algebraMap ℝ C(X, ℝ) c) y = c := by
    let e : ℝ →+* ℝ :=
      { toFun := fun r => Φ (algebraMap ℝ C(X, ℝ) r) y
        map_zero' := by simp
        map_one' := by simp
        map_add' := by
          intro a b
          simp
        map_mul' := by
          intro a b
          simp }
    exact ringHom_apply_eq_self e c
  have hcommon (y : Y) :
      ∃ x : X, ∀ f : C(X, ℝ), Φ f y = 0 → f x = 0 := by
    by_contra h
    have hx : ∀ x : X, ∃ f : C(X, ℝ), Φ f y = 0 ∧ f x ≠ 0 := by
      intro x
      have hx' : ¬ ∀ f : C(X, ℝ), Φ f y = 0 → f x = 0 := by
        intro hxf
        exact h ⟨x, hxf⟩
      push Not at hx'
      exact hx'
    choose g hg hgx using hx
    let U : X → Set X := fun x => {z | 0 < (g x z) ^ 2}
    have hUo (x : X) : IsOpen (U x) := by
      change IsOpen {z | 0 < (g x z) ^ 2}
      exact isOpen_lt continuous_const ((g x).continuous.pow 2)
    have hcover : (Set.univ : Set X) ⊆ ⋃ x, U x := by
      intro z _
      rw [Set.mem_iUnion]
      refine ⟨z, ?_⟩
      exact sq_pos_of_ne_zero (hgx z)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo hcover
    let S : C(X, ℝ) := ∑ x ∈ t, (g x) ^ 2
    have hS (z : X) : 0 < S z := by
      obtain ⟨x, hxt, hzx⟩ :=
        Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
      have hpos : 0 < ∑ x ∈ t, ((g x) ^ 2) z := by
        apply Finset.sum_pos'
        · intro a _
          simpa using sq_nonneg (g a z)
        · refine ⟨x, hxt, ?_⟩
          simpa [U] using hzx
      simpa [S] using hpos
    have hΦS : Φ S y = 0 := by
      simp [S, hg]
    let T : C(X, ℝ) :=
      { toFun := fun z => (S z)⁻¹
        continuous_toFun :=
          S.continuous.inv₀ (fun z => ne_of_gt (hS z)) }
    have hST : S * T = 1 := by
      ext z
      simp [T, ne_of_gt (hS z)]
    have hc := congrArg (fun f : C(X, ℝ) => Φ f y) hST
    simp [hΦS] at hc
  choose h hh using hcommon
  have hformula (f : C(X, ℝ)) (y : Y) : Φ f y = f (h y) := by
    let c := Φ f y
    have hz : Φ (f - algebraMap ℝ C(X, ℝ) c) y = 0 := by
      rw [map_sub]
      simp [hconst, c]
    have hv := hh y (f - algebraMap ℝ C(X, ℝ) c) hz
    have hc : f (h y) = c := by
      have hv' : f (h y) - c = 0 := by
        simpa using hv
      exact sub_eq_zero.mp hv'
    exact hc.symm
  have hcont : Continuous h := by
    rw [continuous_iff_isClosed]
    intro s hs
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_mem_nhds]
    intro y hy
    have hy' : h y ∉ s := by
      simpa using hy
    obtain ⟨f, hfs, hfy, _⟩ :=
      exists_continuous_zero_one_of_isClosed hs
        (isClosed_singleton : IsClosed ({h y} : Set X))
        (Set.disjoint_singleton_right.mpr hy')
    have hyΦ : Φ f y ≠ 0 := by
      rw [hformula f y, hfy rfl]
      exact one_ne_zero
    have hopen : IsOpen {z : Y | Φ f z ≠ 0} :=
      isOpen_ne_fun (Φ f).continuous continuous_const
    have hmem : {z : Y | Φ f z ≠ 0} ∈ nhds y :=
      hopen.mem_nhds hyΦ
    refine Filter.mem_of_superset hmem ?_
    intro z hz
    change h z ∉ s
    intro hzs
    apply hz
    rw [hformula f z]
    exact hfs hzs
  exact ⟨h, hcont, hformula⟩

theorem OMA.solution : type_of% @OMA.S_mo_9945.main := by
  intro X Y _ _ _ _ _ _ _ _ Φ
  obtain ⟨h, hcont, hΦ⟩ := exists_continuous_representation Φ
  obtain ⟨k, kcont, hk⟩ := exists_continuous_representation Φ.symm
  have hleft (y : Y) : k (h y) = y := by
    apply eval_eq_of_forall
    intro g
    calc
      g (k (h y)) = Φ.symm g (h y) := (hk g (h y)).symm
      _ = Φ (Φ.symm g) y := (hΦ (Φ.symm g) y).symm
      _ = g y := by rw [Φ.apply_symm_apply]
  have hright (x : X) : h (k x) = x := by
    apply eval_eq_of_forall
    intro f
    calc
      f (h (k x)) = Φ f (k x) := (hΦ f (k x)).symm
      _ = Φ.symm (Φ f) x := (hk (Φ f) x).symm
      _ = f x := by rw [Φ.symm_apply_apply]
  let e : Y ≃ₜ X :=
    { toFun := h
      invFun := k
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont
      continuous_invFun := kcont }
  refine ⟨e, ?_, ?_⟩
  · intro f y
    exact hΦ f y
  · intro e' he'
    apply Homeomorph.ext
    intro y
    apply eval_eq_of_forall
    intro f
    calc
      f (e' y) = Φ f y := (he' f y).symm
      _ = f (e y) := hΦ f y
