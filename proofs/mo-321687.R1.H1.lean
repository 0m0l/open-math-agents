import OMAReductions.R_mo_321687_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_321687 Filter Topology MvPolynomial
open scoped Classical

noncomputable section
namespace CurveStep

variable {x : Coord 1} {m r : ℕ}

private theorem dzero (i : Fin 1) : diffCoeff i (0 : LocalHol x) = 0 := by
  apply Subtype.ext
  rw [OMA.R_mo_321687_R1.diffCoeff_congr i (f := 0) rfl]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall (fun y => by simp)

private theorem dadd (i : Fin 1) (a b : LocalHol x) :
    diffCoeff i (a + b) = diffCoeff i a + diffCoeff i b := by
  obtain ⟨f, hf, hfa⟩ := a.property
  obtain ⟨g, hg, hgb⟩ := b.property
  have hab : Germ.ofFun (f + g) = (a + b).val := by
    change Germ.ofFun f + Germ.ofFun g = a.val + b.val
    rw [hfa, hgb]
  apply Subtype.ext
  change (diffCoeff i (a + b)).val = (diffCoeff i a).val + (diffCoeff i b).val
  rw [OMA.R_mo_321687_R1.diffCoeff_congr i hab,
    OMA.R_mo_321687_R1.diffCoeff_congr i hfa, OMA.R_mo_321687_R1.diffCoeff_congr i hgb]
  apply Germ.coe_eq.mpr
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hy hz
  rw [fderiv_add hy.differentiableAt hz.differentiableAt]
  rfl

private theorem partial_coeff (i : Fin 1) (p : Symbols x) (d : Fin 1 →₀ ℕ) :
    coeff d (leftPartial i p) = coeff d (X i * p) + diffCoeff i (coeff d p) := by
  classical
  simp only [leftPartial, coeff_add, coeff_sum, coeff_monomial]
  by_cases hd : d ∈ p.support
  · rw [Finset.sum_eq_single_of_mem d hd]
    · simp
    · intro b hb hbd
      simp [hbd, Ne.symm hbd]
  · have hz : coeff d p = 0 := notMem_support_iff.mp hd
    rw [hz, dzero, Finset.sum_eq_zero]
    intro b hb
    have hbd : d ≠ b := fun h => hd (h ▸ hb)
    simp [hbd, Ne.symm hbd]

private theorem partial_add (i : Fin 1) (p q : Symbols x) :
    leftPartial i (p + q) = leftPartial i p + leftPartial i q := by
  ext d
  simp only [partial_coeff, mul_add, coeff_add, dadd]
  abel

private def tail (j : Fin m) (t : ℕ) : Submodule (LocalHol x) (Free x m) where
  carrier := {v | (∀ k, k ≠ j → v k = 0) ∧ ∀ d : Fin 1 →₀ ℕ, d 0 < t → coeff d (v j) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨fun k hk => by simp [hu k hk, hv k hk], fun d hd => by simp [hu' d hd, hv' d hd]⟩
  smul_mem' := by
    rintro a v ⟨hv, hv'⟩
    exact ⟨fun k hk => by simp [hv k hk], fun d hd => by simp [coeff_smul, hv' d hd]⟩

private theorem tail_step (j : Fin m) (t : ℕ) {v : Free x m} (hv : v ∈ tail j t)
    (i : Fin 1) : (fun k => leftPartial i (v k)) ∈ tail j t := by
  have h : (∀ k, k ≠ j → v k = 0) ∧ ∀ d : Fin 1 →₀ ℕ, d 0 < t → coeff d (v j) = 0 := hv
  refine ⟨fun k hk => by simp [h.1 k hk, leftPartial], fun d hd => ?_⟩
  rw [partial_coeff, h.2 d hd, dzero, add_zero, coeff_X_mul']
  split
  · apply h.2
    rw [Finsupp.tsub_apply]
    exact lt_of_le_of_lt (Nat.sub_le _ _) hd
  · rfl

private theorem scalar (P : Fin r → Free x m) (hw : (overRelations P).IsWF) (j : Fin m) :
    ∃ p : Symbols x, p ≠ 0 ∧ Pi.single j p ∈ sInf (overRelations P) := by
  let L := sInf (overRelations P)
  have hL : L ∈ overRelations P := by
    refine ⟨fun k => Submodule.mem_sInf.mpr fun N hN => hN.1 k, ?_⟩
    intro v hv i
    exact Submodule.mem_sInf.mpr fun N hN => hN.2 _ (Submodule.mem_sInf.mp hv N hN) i
  have hmem (t : ℕ) : L ⊔ tail j t ∈ overRelations P := by
    refine ⟨fun k => Submodule.mem_sup_left (hL.1 k), ?_⟩
    intro v hv i
    obtain ⟨u, hu, w, hw', rfl⟩ := Submodule.mem_sup.mp hv
    have he : (fun k => leftPartial i ((u + w) k)) =
        (fun k => leftPartial i (u k)) + (fun k => leftPartial i (w k)) := funext fun k => partial_add i _ _
    rw [he]
    exact Submodule.add_mem_sup (hL.2 _ hu i) (tail_step j t hw' i)
  let f : ℕ → ↥(overRelations P) := fun t => ⟨L ⊔ tail j t, hmem t⟩
  letI : WellFoundedLT ↥(overRelations P) := ⟨hw⟩
  have ha : Antitone f := by
    intro a b hab
    change L ⊔ tail j b ≤ L ⊔ tail j a
    apply sup_le_sup_left
    rintro v ⟨hv, hv'⟩
    exact ⟨hv, fun d hd => hv' d (hd.trans_le hab)⟩
  obtain ⟨t, ht⟩ := WellFoundedLT.antitone_chain_condition ha
  have he : L ⊔ tail j t = L ⊔ tail j (t + 1) := congrArg Subtype.val (ht (t+1) (Nat.le_succ t))
  let v : Free x m := Pi.single j (X 0 ^ t)
  have hv : v ∈ tail j t := by
    refine ⟨fun k hk => by simp [v, Pi.single_eq_of_ne hk], fun d hd => ?_⟩
    have hne : d ≠ Finsupp.single 0 t := fun h => by simp [h] at hd
    simp [v, coeff_X_pow, hne, Ne.symm hne]
  have hv' : v ∈ L ⊔ tail j (t+1) := he ▸ Submodule.mem_sup_right hv
  obtain ⟨u, hu, w, hw', huv⟩ := Submodule.mem_sup.mp hv'
  have hw'' : (∀ k, k ≠ j → w k = 0) ∧ ∀ d : Fin 1 →₀ ℕ, d 0 < t+1 → coeff d (w j) = 0 := hw'
  have hu_eq : Pi.single j (u j) = u := by
    funext k
    by_cases hk : k = j
    · subst k; simp
    · have h := congrFun huv k
      simpa [hw''.1 k hk, v, Pi.single_eq_of_ne hk] using h.symm
  refine ⟨u j, ?_, hu_eq.symm ▸ hu⟩
  intro hzero
  have h := congrArg (fun a : Free x m => coeff (Finsupp.single 0 t) (a j)) huv
  have hcz := hw''.2 (Finsupp.single 0 t) (by simp)
  have hn : (1 : LocalHol x) ≠ 0 := by
    intro h1
    have := congrArg (fun a : LocalHol x => Germ.value a.val) h1
    exact one_ne_zero (show (1 : ℂ) = 0 from this)
  exact hn (by simpa [hzero, hcz, v, coeff_X_pow] using h.symm)

private theorem single_degree (d : Fin 1 →₀ ℕ) : Finsupp.single 0 (d 0) = d := by
  apply Finsupp.ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp

private theorem principal_single (j : Fin m) (p : Symbols x) (hp : p ≠ 0) :
    ∃ (a : LocalHol x) (k : ℕ), a ≠ 0 ∧
      principal (Pi.single j p : Free x m) = Pi.single j (C a * X 0 ^ k) := by
  let k := p.totalDegree
  have hs : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hp)
  obtain ⟨d, hd, hdk⟩ := Finset.exists_mem_eq_sup p.support hs (fun d => d.toMultiset.card)
  have degree_at (e : Fin 1 →₀ ℕ) : e.degree = e 0 := by
    calc
      e.degree = (Finsupp.single 0 (e 0)).degree := congrArg Finsupp.degree (single_degree e).symm
      _ = e 0 := Finsupp.degree_single _ _
  have hd' : d = Finsupp.single 0 k := by
    have hh : k = d.toMultiset.card := (totalDegree_eq p).trans hdk
    have hc : d.toMultiset.card = d 0 := by
      calc
        d.toMultiset.card = (Finsupp.single 0 (d 0)).toMultiset.card :=
          congrArg (fun e : Fin 1 →₀ ℕ => e.toMultiset.card) (single_degree d).symm
        _ = d 0 := by simp [Finsupp.toMultiset_single]
    exact (single_degree d).symm.trans (congrArg (Finsupp.single 0) (hh.trans hc).symm)
  let a := coeff (Finsupp.single 0 k) p
  have ha : a ≠ 0 := mem_support_iff.mp (hd' ▸ hd)
  refine ⟨a, k, ha, ?_⟩
  have hsup : (Finset.univ.sup fun i => ((Pi.single j p : Free x m) i).totalDegree) = k := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      by_cases hij : i = j
      · subst i; simp [k]
      · simp [Pi.single_eq_of_ne hij]
    · simpa [k] using (Finset.le_sup (f := fun i => ((Pi.single j p : Free x m) i).totalDegree) (Finset.mem_univ j))
  unfold OMA.S_mo_321687.principal
  dsimp only
  rw [hsup]
  funext i
  by_cases hij : i = j
  · subst i
    simp only [Pi.single_eq_same, C_mul_X_pow_eq_monomial]
    ext e
    rw [coeff_homogeneousComponent, coeff_monomial]
    by_cases he : e = Finsupp.single 0 k
    · subst e; simp [a]
    · have hne : e.degree ≠ k := by
        intro h
        apply he
        exact (single_degree e).symm.trans (congrArg (Finsupp.single 0) ((degree_at e).symm.trans h))
      simp [he, Ne.symm he, hne, Ne.symm hne]
  · simp [Pi.single_eq_of_ne hij]

private def coordEquiv : ℂ ≃L[ℂ] Coord 1 where
  toFun z := fun _ => z
  invFun y := y 0
  left_inv _ := rfl
  right_inv y := funext fun i => congrArg y (Subsingleton.elim 0 i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_id
  continuous_invFun := continuous_apply 0

private def germOf (f : Coord 1 → ℂ) (hf : AnalyticAt ℂ f x) : LocalHol x :=
  ⟨Germ.ofFun f, f, hf, rfl⟩

private def z (x : Coord 1) : LocalHol x :=
  germOf (fun y => y 0 - x 0) ((coordEquiv.symm.analyticAt x).sub analyticAt_const)

private def residue (x : Coord 1) : LocalHol x →+* ℂ :=
  Germ.valueRingHom.comp (LocalHol x).subtype

private def constants (x : Coord 1) : ℂ →+* LocalHol x where
  toFun a := germOf (fun _ => a) analyticAt_const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem residue_unit {f : Coord 1 → ℂ} (hf : AnalyticAt ℂ f x) (hne : f x ≠ 0) :
    IsUnit (germOf f hf) := by
  let b : LocalHol x := germOf (fun y => (f y)⁻¹) (hf.inv hne)
  have hb : germOf f hf * b = 1 := by
    apply Subtype.ext
    change Germ.ofFun (fun y => f y * (f y)⁻¹) = Germ.ofFun (fun _ => 1)
    exact Germ.coe_eq.mpr ((hf.continuousAt.eventually_ne hne).mono fun y hy => mul_inv_cancel₀ hy)
  exact IsUnit.of_mul_eq_one _ hb

private theorem germ_factor (a : LocalHol x) (ha : a ≠ 0) :
    ∃ (n : ℕ) (u : LocalHol x), IsUnit u ∧ a = z x ^ n * u := by
  obtain ⟨f, hf, hfa⟩ := a.property
  let F : ℂ → ℂ := f ∘ coordEquiv
  have hFx : AnalyticAt ℂ F (x 0) := by
    have he : coordEquiv (x 0) = x := coordEquiv.apply_symm_apply x
    exact (he.symm ▸ hf).comp (coordEquiv.analyticAt _)
  have hFne : ¬ F =ᶠ[𝓝 (x 0)] 0 := by
    intro h
    apply ha
    apply Subtype.ext
    rw [← hfa]
    exact Germ.coe_eq.mpr (by
      have hh := h.comp_tendsto (coordEquiv.symm.continuous.continuousAt (x := x))
      simpa [F, Function.comp_def] using hh)
  obtain ⟨n, g, hg, hgn, he⟩ := hFx.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hFne
  let G : Coord 1 → ℂ := g ∘ coordEquiv.symm
  have hG : AnalyticAt ℂ G x :=
    (show AnalyticAt ℂ g (coordEquiv.symm x) from hg).comp (coordEquiv.symm.analyticAt x)
  refine ⟨n, germOf G hG, residue_unit hG hgn, ?_⟩
  apply Subtype.ext
  rw [← hfa]
  change Germ.ofFun f = Germ.ofFun (fun y => (y 0 - x 0)^n * G y)
  apply Germ.coe_eq.mpr
  change F =ᶠ[𝓝 (x 0)] (fun y => (y - x 0)^n • g y) at he
  have hh := he.comp_tendsto (coordEquiv.symm.continuous.continuousAt (x := x))
  filter_upwards [hh] with y hy
  change f (coordEquiv (coordEquiv.symm y)) = (y 0 - x 0)^n * G y at hy
  rwa [coordEquiv.apply_symm_apply] at hy

private theorem residue_ker (x : Coord 1) : RingHom.ker (residue x) = Ideal.span {z x} := by
  apply le_antisymm
  · intro a ha
    by_cases h : a = 0
    · simp [h]
    obtain ⟨n, u, hu, hfac⟩ := germ_factor a h
    cases n with
    | zero =>
      have haz : residue x a = 0 := ha
      have hru := hu.map (residue x)
      rw [hfac, pow_zero, one_mul] at haz
      exact (hru.ne_zero haz).elim
    | succ n =>
      rw [hfac, pow_succ', mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · apply Ideal.span_le.mpr
    rintro a rfl
    change x 0 - x 0 = 0
    exact sub_self _

private theorem no_three {α : Type*} [PartialOrder α] (h : Order.krullDim α ≤ 1)
    {a b c : α} (hab : a < b) (hbc : b < c) : False := by
  rcases Order.krullDim_le_one_iff.mp h b with hmin | hmax
  · exact hab.not_ge (hmin hab.le)
  · exact hbc.not_ge (hmax hbc.le)

private theorem dim_of_no_three {α : Type*} [PartialOrder α]
    (h : ∀ ⦃a b c : α⦄, a < b → b < c → False) : Order.krullDim α ≤ 1 := by
  rw [Order.krullDim_le_one_iff]
  intro b
  by_cases hb : IsMin b
  · exact Or.inl hb
  · right
    obtain ⟨a, ha⟩ := not_isMin_iff.mp hb
    intro c hc
    exact hc.eq_or_lt.elim (fun he => he.ge) (fun hbc => (h ha hbc).elim)

private theorem dim_local (x : Coord 1) : ringKrullDim (LocalHol x) ≤ 1 := by
  apply dim_of_no_three
  intro A B D hAB hBD
  have hcontains (J : PrimeSpectrum (LocalHol x)) : J.asIdeal ≤ RingHom.ker (residue x) := by
    intro a ha
    obtain ⟨f, hf, hfa⟩ := a.property
    have hef : germOf f hf = a := Subtype.ext hfa
    by_contra hn
    have hfne : f x ≠ 0 := fun hz => hn (by rw [← hef]; exact hz)
    exact J.isPrime.ne_top (J.asIdeal.eq_top_of_isUnit_mem ha (hef ▸ residue_unit hf hfne))
  obtain ⟨a, haB, haA⟩ := SetLike.exists_of_lt (show A.asIdeal < B.asIdeal from hAB)
  have hane : a ≠ 0 := fun h => haA (h ▸ A.asIdeal.zero_mem)
  obtain ⟨n, u, hu, he⟩ := germ_factor a hane
  rw [he] at haB
  have hz : z x ∈ B.asIdeal := by
    rcases B.isPrime.mem_or_mem haB with hp | hp
    · exact B.isPrime.mem_of_pow_mem _ hp
    · exact (B.isPrime.ne_top (B.asIdeal.eq_top_of_isUnit_mem hp hu)).elim
  apply hBD.not_ge
  show D.asIdeal ≤ B.asIdeal
  refine (hcontains D).trans ?_
  rw [residue_ker]
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz)

private theorem dim_X (x : Coord 1) :
    ringKrullDim (Symbols x ⧸ Ideal.span {(X 0 : Symbols x)}) ≤ 1 := by
  let I : Ideal (Symbols x) := Ideal.span {(X 0 : Symbols x)}
  let q := Ideal.Quotient.mk I
  apply le_trans (ringKrullDim_le_of_surjective (q.comp C) ?_) (dim_local x)
  intro u
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, rfl⟩
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    exact ⟨a+b, by rw [map_add, ha, hb, map_add]⟩
  | mul_X p i _ =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hX : q (X 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    exact ⟨0, by rw [map_zero, map_mul, hX, mul_zero]⟩

private theorem dim_z (x : Coord 1) :
    ringKrullDim (Symbols x ⧸ Ideal.span {C (z x)}) ≤ 1 := by
  let I : Ideal (Symbols x) := Ideal.span {C (z x)}
  let q := Ideal.Quotient.mk I
  let f := q.comp (MvPolynomial.map (σ := Fin 1) (constants x))
  have hs : Function.Surjective f := by
    intro u
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective u
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine ⟨C (residue x a), ?_⟩
      change q (MvPolynomial.map (constants x) (C (residue x a))) = q (C a)
      rw [map_C]
      have hk : constants x (residue x a) - a ∈ RingHom.ker (residue x) := by
        change residue x (constants x (residue x a) - a) = 0
        rw [map_sub]
        exact sub_self _
      rw [residue_ker, Ideal.mem_span_singleton] at hk
      obtain ⟨b, hb⟩ := hk
      have hqz : q (C (z x)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      apply sub_eq_zero.mp
      rw [← map_sub, ← map_sub, hb, map_mul, map_mul, hqz, zero_mul]
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨a, ha⟩ := h₁
      obtain ⟨b, hb⟩ := h₂
      exact ⟨a+b, by rw [map_add, ha, hb, map_add]⟩
    | mul_X p i ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨a * X i, ?_⟩
      rw [map_mul, ha, map_mul]
      simp [f, q]
  refine (ringKrullDim_le_of_surjective f hs).trans ?_
  rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv,
    IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField ℂ)]

private theorem dim_branch {I : Ideal (Symbols x)} (h : ∀ J : PrimeSpectrum (Symbols x),
    I ≤ J.asIdeal → C (z x) ∈ J.asIdeal ∨ X 0 ∈ J.asIdeal) :
    ringKrullDim (Symbols x ⧸ I) ≤ 1 := by
  rw [ringKrullDim_quotient]
  apply dim_of_no_three
  intro A B D hab hbd
  have aux (b : Symbols x) (hb : b ∈ A.val.asIdeal)
      (hd : ringKrullDim (Symbols x ⧸ Ideal.span {b}) ≤ 1) : False := by
    rw [ringKrullDim_quotient] at hd
    let a' : PrimeSpectrum.zeroLocus (↑(Ideal.span {b}) : Set (Symbols x)) :=
      ⟨A.val, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)⟩
    let b' : PrimeSpectrum.zeroLocus (↑(Ideal.span {b}) : Set (Symbols x)) :=
      ⟨B.val, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hab.le hb))⟩
    let d' : PrimeSpectrum.zeroLocus (↑(Ideal.span {b}) : Set (Symbols x)) :=
      ⟨D.val, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hbd.le (hab.le hb)))⟩
    exact no_three hd (show a' < b' from hab) (show b' < d' from hbd)
  rcases h A.val A.property with hz | hx
  · exact aux _ hz (dim_z x)
  · exact aux _ hx (dim_X x)

end CurveStep

open CurveStep

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_mo_321687_R1.H1 := by
  intro x r m P hw
  let L := sInf (overRelations P)
  let N := Submodule.span (Symbols x) (OMA.S_mo_321687.principal '' (L : Set (Free x m)))
  let I := Module.annihilator (Symbols x) (Free x m ⧸ N)
  change ringKrullDim (Symbols x ⧸ I) ≤ (1 : WithBot ℕ∞)
  apply dim_branch
  intro J hJ
  by_contra! hn
  have hscalar (j : Fin m) : ∃ b : Symbols x, b ∉ J.asIdeal ∧ Pi.single j b ∈ N := by
    obtain ⟨p, hp, hpL⟩ := scalar P hw j
    obtain ⟨a, k, ha, he⟩ := principal_single j p hp
    refine ⟨C a * X 0 ^ k, ?_, he ▸ Submodule.subset_span ⟨_, hpL, rfl⟩⟩
    intro hmem
    rcases J.isPrime.mem_or_mem hmem with hc | hx
    · obtain ⟨t, u, hu, hfac⟩ := germ_factor a ha
      rw [hfac, map_mul, map_pow] at hc
      rcases J.isPrime.mem_or_mem hc with hh | hh
      · exact hn.1 (J.isPrime.mem_of_pow_mem _ hh)
      · exact J.isPrime.ne_top (J.asIdeal.eq_top_of_isUnit_mem hh (hu.map C))
    · exact hn.2 (J.isPrime.mem_of_pow_mem _ hx)
  choose b hb hN using hscalar
  let B : Symbols x := ∏ j, b j
  have hB : B ∉ J.asIdeal := by
    intro h
    letI := J.isPrime
    obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hb j hj
  apply hB
  apply hJ
  apply Module.mem_annihilator.mpr
  intro q
  obtain ⟨v, rfl⟩ := N.mkQ_surjective q
  change N.mkQ (B • v) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hterm (j : Fin m) : Pi.single j (B * v j) ∈ N := by
    have he : B = (∏ i ∈ Finset.univ.erase j, b i) * b j :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm
    rw [he]
    have h := N.smul_mem ((∏ i ∈ Finset.univ.erase j, b i) * v j) (hN j)
    convert h using 1
    funext i
    by_cases hi : i = j
    · subst i; simp [mul_right_comm, mul_assoc, mul_left_comm, mul_comm]
    · simp [Pi.single_eq_of_ne hi]
  have hsum := N.sum_mem (t := Finset.univ) fun j _ => hterm j
  have he : B • v = fun j => B * v j := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul]
  rw [he]
  simpa only [Finset.univ_sum_single] using hsum
