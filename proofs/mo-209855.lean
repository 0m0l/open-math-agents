import OMAStatements.S_mo_209855

/-
Crux: For every normed commutative ring A, every type σ with a Fintype instance,
every r : ℝ with 0 < r, and every f : MvPowerSeries σ A restricted for the
constant radius r, there is a family g : σ → MvPowerSeries σ A such that
every g i is restricted for the constant radius r and
f = C (constantCoeff f) + ∑ i, g i * X i.
-/

open OMA.S_mo_209855 MvPowerSeries Filter
open scoped BigOperators Topology

noncomputable section

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A]

omit [IsUltrametricDist A] in
private theorem restricted_decompose {σ : Type*} [Fintype σ] {r : ℝ} (hr : 0 < r)
    (f : MvPowerSeries σ A) (hf : IsRestricted (fun _ => r) f) :
    ∃ g : σ → MvPowerSeries σ A,
      (∀ i, IsRestricted (fun _ => r) (g i)) ∧
      f = C (constantCoeff f) + ∑ i, g i * X i := by
  classical
  have hex (d : σ →₀ ℕ) (hd : d ≠ 0) : ∃ i, i ∈ d.support :=
    Finset.nonempty_iff_ne_empty.mpr (by simpa using hd)
  let index (d : σ →₀ ℕ) (hd : d ≠ 0) : σ := (hex d hd).choose
  have hindex (d : σ →₀ ℕ) (hd : d ≠ 0) : index d hd ∈ d.support := (hex d hd).choose_spec
  have hne (i : σ) (d : σ →₀ ℕ) : d + Finsupp.single i 1 ≠ 0 := by
    intro h
    have := congrArg (fun e : σ →₀ ℕ => e i) h
    simp at this
  -- Assign each nonconstant monomial to one variable that divides it.
  let g (i : σ) : MvPowerSeries σ A := fun d =>
    if index (d + Finsupp.single i 1) (hne i d) = i then coeff (d + Finsupp.single i 1) f else 0
  refine ⟨g, ?_, ?_⟩
  · intro i
    have hinj : Function.Injective (fun d : σ →₀ ℕ => d + Finsupp.single i 1) :=
      fun _ _ h => add_right_cancel h
    have hlim := (hf.comp hinj.tendsto_cofinite).mul_const r⁻¹
    simp only [zero_mul] at hlim
    apply tendsto_const_nhds.squeeze hlim
    · intro d
      change 0 ≤ ‖g i d‖ * d.prod (fun _ k => r ^ k)
      exact mul_nonneg (norm_nonneg _) (by unfold Finsupp.prod; positivity)
    · intro d
      change ‖g i d‖ * d.prod (fun _ k => r ^ k) ≤
        ‖coeff (d + Finsupp.single i 1) f‖ *
          (d + Finsupp.single i 1).prod (fun _ k => r ^ k) * r⁻¹
      have hweight :
          (d + Finsupp.single i 1).prod (fun _ k => r ^ k) =
            d.prod (fun _ k => r ^ k) * r := by
        rw [Finsupp.prod_add_index' (by simp) (fun _ a b => pow_add r a b)]
        simp [Finsupp.prod_single_index (pow_zero r)]
      simp only [hweight, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
      dsimp [g]
      split
      · exact le_rfl
      · simp only [norm_zero, zero_mul]
        exact mul_nonneg (norm_nonneg _) (by unfold Finsupp.prod; positivity)
  · ext d
    simp only [map_add, map_sum]
    by_cases hd : d = 0
    · subst d
      simp [coeff_zero_mul_X, coeff_zero_eq_constantCoeff_apply]
    rw [coeff_C_of_ne_zero hd, zero_add, Finset.sum_eq_single (index d hd)]
    · have hle : Finsupp.single (index d hd) 1 ≤ d :=
        Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hindex d hd)))
      simp only [X_def, coeff_mul_monomial, if_pos hle, mul_one, coeff_apply (g _)]
      dsimp [g]
      simp [tsub_add_cancel_of_le hle]
    · intro i _ hi
      by_cases hle : Finsupp.single i 1 ≤ d
      · simp only [X_def, coeff_mul_monomial, if_pos hle, mul_one, coeff_apply (g _)]
        dsimp [g]
        simp [tsub_add_cancel_of_le hle, Ne.symm hi]
      · simp [X_def, coeff_mul_monomial, hle]
    · simp

private def variableAt (m : Ideal A) (s : Finset m) (r : ℝ) (i : s) :
    restrictedSeries A (fun _ : s => r) :=
  ⟨X i, isRestricted_monomial _ _ _⟩

private def neighborhoodMap (m : Ideal A) (s : Finset m) {r : ℝ} (hr : 0 < r) :
    restrictedSeries A (fun _ : s => r) →ₐ[A] neighborhoodSeries m :=
  ((rename (fun i : s => (i : m))).comp (restrictedSeries A (fun _ : s => r)).val).codRestrict
    (neighborhoodSeries m) fun f =>
      (le_sSup (show _ ∈ _ from ⟨s, r, hr, rfl⟩) : _ ≤ neighborhoodSeries m) ⟨f.val, f.property, rfl⟩

private def stalkMk (m : Ideal A) : neighborhoodSeries m →+* BerkovichStalk m :=
  Ideal.Quotient.mk (neighborhoodRelations m)

private theorem neighborhoodMap_X (m : Ideal A) (s : Finset m) {r : ℝ} (hr : 0 < r) (i : s) :
    stalkMk m (neighborhoodMap m s hr (variableAt m s r i)) =
      germ m (i.1 : A) := by
  change Ideal.Quotient.mk (neighborhoodRelations m) _ =
    Ideal.Quotient.mk (neighborhoodRelations m) (algebraMap A (neighborhoodSeries m) (i.1 : A))
  apply Ideal.Quotient.eq.2
  apply Ideal.subset_span
  exact ⟨i.1, by change rename (fun j : s => (j : m)) (X i) - C (i.1 : A) = _; rw [rename_X]⟩

private theorem stageApproximation (m : Ideal A) (s : Finset m) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (f : restrictedSeries A (fun _ : s => r)) :
    ∃ a : A,
      stalkMk m (neighborhoodMap m s hr f) - germ m a
        ∈ Ideal.map (germ m) (m ^ n) := by
  classical
  let F : restrictedSeries A (fun _ : s => r) →+* BerkovichStalk m :=
    (stalkMk m).comp (neighborhoodMap m s hr).toRingHom
  change ∃ a : A, F f - germ m a ∈ Ideal.map (germ m) (m ^ n)
  have hC (a : A) : F (algebraMap A _ a) = germ m a := by
    exact congrArg (Ideal.Quotient.mk (neighborhoodRelations m)) ((neighborhoodMap m s hr).commutes a)
  induction n generalizing f with
  | zero => exact ⟨0, by simp [Ideal.map_top]⟩
  | succ n ih =>
    obtain ⟨g, hg, he⟩ := restricted_decompose hr f.val f.property
    let h (i : s) : restrictedSeries A (fun _ : s => r) := ⟨g i, hg i⟩
    have hf : f = algebraMap A _ (constantCoeff f.val) + ∑ i, h i * variableAt m s r i := by
      apply Subtype.ext
      simpa [h, variableAt, ← c_eq_algebraMap] using he
    choose a ha using fun i => ih (h i)
    refine ⟨constantCoeff f.val + ∑ i, a i * (i.1 : A), ?_⟩
    have hX (i : s) : F (variableAt m s r i) = germ m (i.1 : A) := neighborhoodMap_X m s hr i
    have hF : F f = germ m (constantCoeff f.val) + ∑ i, F (h i) * germ m (i.1 : A) := by
      simpa only [map_add, map_sum, map_mul, hC, hX] using congrArg F hf
    rw [hF, map_add, add_sub_add_left_eq_sub]
    simp only [map_sum, map_mul]
    rw [pow_succ, Ideal.map_mul]
    have hsum :
        (∑ i : s, (F (h i) - germ m (a i)) * germ m (i.1 : A)) ∈
          Ideal.map (germ m) (m ^ n) * Ideal.map (germ m) m :=
      Ideal.sum_mem _ fun i _ =>
        Ideal.mul_mem_mul (ha i) (Ideal.mem_map_of_mem (germ m) i.1.property)
    have hsumEq :
        (∑ i : s, (F (h i) - germ m (a i)) * germ m (i.1 : A)) =
          (∑ i : s, F (h i) * germ m (i.1 : A)) -
            ∑ i : s, germ m (a i) * germ m (i.1 : A) := by
      simp only [sub_mul]
      exact Finset.sum_sub_distrib (s := (Finset.univ : Finset s)) _ _
    exact hsumEq ▸ hsum

private theorem germQuotientSurjective (m : Ideal A) (n : ℕ) :
    Function.Surjective ((Ideal.Quotient.mk (Ideal.map (germ m) (m ^ n))).comp (germ m)) := by
  let I := Ideal.map (germ m) (m ^ n)
  let q := Ideal.Quotient.mk I
  letI : Algebra A (BerkovichStalk m ⧸ I) := (q.comp (germ m)).toAlgebra
  let F : neighborhoodSeries m →ₐ[A] BerkovichStalk m ⧸ I :=
    { __ := q.comp (Ideal.Quotient.mk (neighborhoodRelations m))
      commutes' := fun _ => rfl }
  let U : Subalgebra A (neighborhoodSeries m) := (⊥ : Subalgebra A _).comap F
  have hU : neighborhoodSeries m ≤ U.map (neighborhoodSeries m).val := by
    apply sSup_le
    rintro S ⟨s, r, hr, rfl⟩ _ ⟨f, hf, rfl⟩
    obtain ⟨a, ha⟩ := stageApproximation m s hr n ⟨f, hf⟩
    refine ⟨neighborhoodMap m s hr ⟨f, hf⟩, ?_, rfl⟩
    exact Algebra.mem_bot.2 ⟨a, (Ideal.Quotient.eq.2 ha).symm⟩
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨g, hg, he⟩ := Subalgebra.mem_map.1 (hU f.property)
  have hgf : g = f := Subtype.ext he
  subst g
  exact Algebra.mem_bot.1 hg

private theorem finiteEvaluation {R : Type*} [CommRing R] (m : Ideal R) (n : ℕ) (s : Finset m) :
    ∃ F : MvPowerSeries m R →+* R ⧸ (m ^ n),
      (∀ c : R, F (C c) = Ideal.Quotient.mk (m ^ n) c) ∧
      (∀ i : m, i ∈ s → F (X i) = Ideal.Quotient.mk (m ^ n) (i : R)) := by
  classical
  letI : UniformSpace R := ⊥
  letI : UniformSpace (R ⧸ (m ^ n)) := ⊥
  letI : TopologicalSpace (R ⧸ (m ^ n)) :=
    (inferInstance : UniformSpace (R ⧸ (m ^ n))).toTopologicalSpace
  let q := Ideal.Quotient.mk (m ^ n)
  let a (i : m) : R ⧸ (m ^ n) := if i ∈ s then q (i : R) else 0
  have ha : HasEval a := by
    refine ⟨fun i => ?_, ?_⟩
    · apply IsNilpotent.isTopologicallyNilpotent
      by_cases hi : i ∈ s
      · refine ⟨n, ?_⟩
        simp only [a, if_pos hi, ← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow i.property n)
      · simp [a, hi]
    · apply (tendsto_const_nhds (x := (0 : R ⧸ (m ^ n)))).congr'
      filter_upwards [s.finite_toSet.eventually_cofinite_notMem] with i hi
      exact (if_neg (show i ∉ s from hi)).symm
  have hq : Continuous q := continuous_of_discreteTopology
  refine ⟨eval₂Hom hq ha, ?_, ?_⟩
  · intro c
    exact (congrFun (coe_eval₂Hom hq ha) (C c)).trans (eval₂_C q a c)
  · intro i hi
    exact (congrFun (coe_eval₂Hom hq ha) (X i)).trans ((eval₂_X q a i).trans (if_pos hi))

private theorem germPowerPreimage (m : Ideal A) (n : ℕ) :
    (Ideal.map (germ m) (m ^ n)).comap (germ m) ≤ m ^ n := by
  classical
  -- Each Weierstrass equation holds for all finite sets containing its variable.
  let l : Filter (Finset m) := atTop
  let q := Ideal.Quotient.mk (m ^ n)
  choose F hF using fun s : Finset m => finiteEvaluation m n s
  let E : MvPowerSeries m A →+* Germ l (A ⧸ (m ^ n)) :=
    (Germ.coeRingHom l).comp (RingHom.pi F)
  have hC (c : A) : E (C c) = ↑(q c) := by
    change ((fun s : Finset m => F s (C c)) : Germ l (A ⧸ (m ^ n))) = ↑(q c)
    exact Germ.coe_eq.2 (Eventually.of_forall fun s => (hF s).1 c)
  have hX (i : m) : E (X i) = ↑(q (i : A)) := by
    change ((fun s : Finset m => F s (X i)) : Germ l (A ⧸ (m ^ n))) = ↑(q (i : A))
    apply Germ.coe_eq.2
    filter_upwards [eventually_ge_atTop ({i} : Finset m)] with s hs
    exact (hF s).2 i (Finset.singleton_subset_iff.1 hs)
  let H := E.comp (neighborhoodSeries m).val.toRingHom
  have hH : neighborhoodRelations m ≤ RingHom.ker H := by
    apply Ideal.span_le.2
    rintro f ⟨i, hi⟩
    change E (f : MvPowerSeries m A) = 0
    rw [hi, map_sub, hC, hX, sub_self]
  let G : BerkovichStalk m →+* Germ l (A ⧸ (m ^ n)) :=
    Ideal.Quotient.lift (neighborhoodRelations m) H fun _ hz => RingHom.mem_ker.1 (hH hz)
  have hG (c : A) : G (germ m c) = ↑(q c) := by
    change E (C c) = _
    exact hC c
  have hI : Ideal.map (germ m) (m ^ n) ≤ RingHom.ker G := by
    apply Ideal.map_le_iff_le_comap.2
    intro c hc
    change G (germ m c) = 0
    rw [hG, Ideal.Quotient.eq_zero_iff_mem.2 hc]
    rfl
  intro c hc
  have hz : G (germ m c) = 0 := RingHom.mem_ker.1 (hI hc)
  rw [hG] at hz
  haveI : NeBot l := by
    dsimp [l]
    infer_instance
  exact Ideal.Quotient.eq_zero_iff_mem.1 (Germ.const_inj.1 hz)

theorem OMA.solution : type_of% @OMA.S_mo_209855.main := by
  intro K A _ _ _ _ _ _ _ _ m _ n
  let I := Ideal.map (germ m) (m ^ n)
  let k : A ⧸ (m ^ n) →+* BerkovichStalk m ⧸ I :=
    Ideal.quotientMap I (germ m) (fun _ ha => Ideal.mem_map_of_mem (germ m) ha)
  have hki : Function.Injective k :=
    Ideal.quotientMap_injective' (germPowerPreimage m n)
  have hks : Function.Surjective k := by
    intro y
    obtain ⟨a, ha⟩ := germQuotientSurjective m n y
    exact ⟨Ideal.Quotient.mk (m ^ n) a, ha⟩
  exact ⟨(RingEquiv.ofBijective k ⟨hki, hks⟩).symm⟩
