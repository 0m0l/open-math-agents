import OMAStatements.S_mo_137513

open Set OMA.S_mo_137513

noncomputable section

private theorem finiteFiber {G X : Type*} [TopologicalSpace G] (p : G → X)
    (h : ∀ a, ∃ U : Set G, IsOpen U ∧ a ∈ U ∧ InjOn p U)
    {K : Set G} (hK : IsCompact K) (y : X) : (K ∩ p ⁻¹' {y}).Finite := by
  classical
  choose U hU ha hi using h
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU (fun a _ => mem_iUnion.mpr ⟨a, ha a⟩)
  have hfinite (a : G) : (U a ∩ p ⁻¹' {y}).Finite :=
    Set.Subsingleton.finite fun b hb c hc =>
      hi a hb.1 hc.1 ((mem_singleton_iff.mp hb.2).trans (mem_singleton_iff.mp hc.2).symm)
  refine (s.finite_toSet.biUnion fun a _ => hfinite a).subset ?_
  intro b hb
  rcases mem_iUnion.mp (hs hb.1) with ⟨a, ha⟩
  rcases mem_iUnion.mp ha with ⟨has, hba⟩
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨has, hba, hb.2⟩⟩

private theorem finiteColumn {X : Type*} {R : Setoid X} [TopologicalSpace (Arrow R)]
    (h : ∀ a : Arrow R, ∃ U : Set (Arrow R), IsOpen U ∧ a ∈ U ∧
      InjOn (fun b => b.val.2) U)
    {f : Arrow R → ℂ} (hf : HasCompactSupport f) (y : X) :
    (Function.support (fun x => kernel f x y)).Finite := by
  classical
  refine ((finiteFiber (fun b : Arrow R => b.val.2) h hf y).image
    (fun b => b.val.1)).subset ?_
  intro x hx
  by_cases hr : R.r x y
  · refine ⟨⟨(x, y), hr⟩, ⟨subset_tsupport f ?_, rfl⟩, rfl⟩
    change f (⟨(x, y), hr⟩ : Arrow R) ≠ 0
    simpa [kernel, hr] using hx
  · simp [Function.mem_support, kernel, hr] at hx

private theorem apply_eq_sum {X : Type*} {R : Setoid X} {f : Arrow R → ℂ}
    {A : Module.End ℂ (X →₀ ℂ)} (hA : Represents f A) (v : X →₀ ℂ) (x : X) :
    A v x = v.sum (fun y c => c * kernel f x y) := by
  classical
  have hv : Finsupp.linearCombination ℂ (fun y : X => Finsupp.single y (1 : ℂ)) v = v := by
    have hid : Finsupp.linearCombination ℂ (fun y : X => Finsupp.single y (1 : ℂ)) =
        LinearMap.id := by
      apply Finsupp.lhom_ext
      intro y c
      simp [Finsupp.smul_single]
    rw [hid, LinearMap.id_apply]
  calc
    A v x = A (Finsupp.linearCombination ℂ (fun y : X => Finsupp.single y (1 : ℂ)) v) x :=
      congrArg (fun w => A w x) hv.symm
    _ = v.sum (fun y c => c * kernel f x y) := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro y hy
      rw [map_smul, Finsupp.smul_apply, hA]
      rfl

private theorem existsUniqueRepresents {X : Type*} {R : Setoid X} (f : Arrow R → ℂ)
    (h : ∀ y, (Function.support (fun x => kernel f x y)).Finite) :
    ∃! A : Module.End ℂ (X →₀ ℂ), Represents f A := by
  classical
  let A := Finsupp.linearCombination ℂ
    (fun y => Finsupp.ofSupportFinite (fun x => kernel f x y) (h y))
  have hA : Represents f A := by
    intro x y
    simp [A]
    rfl
  refine ⟨A, hA, fun B hB => ?_⟩
  apply LinearMap.ext
  intro v
  ext x
  rw [apply_eq_sum hB, apply_eq_sum hA]

private theorem represents_comp {X : Type*} {R : Setoid X} {f g : Arrow R → ℂ}
    {A B : Module.End ℂ (X →₀ ℂ)} (hA : Represents f A) (hB : Represents g B) :
    Represents (convolution f g) (A.comp B) := by
  classical
  intro x z
  let v := B (Finsupp.single z 1)
  have hv (y : X) : v y = kernel g y z := hB y z
  change A v x = _
  rw [apply_eq_sum hA]
  by_cases h : R.r x z
  · have hc : kernel (convolution f g) x z = ∑' y, kernel f x y * kernel g y z := by
      simp only [kernel, dif_pos h, convolution]
    rw [hc]
    rw [tsum_eq_sum (s := v.support)]
    · apply Finset.sum_congr rfl
      intro y hy
      rw [← hv]
      exact mul_comm _ _
    · intro y hy
      rw [← hv, Finsupp.notMem_support_iff.mp hy, mul_zero]
  · have hc : kernel (convolution f g) x z = 0 := by simp only [kernel, dif_neg h]
    rw [hc]
    apply Finset.sum_eq_zero
    intro y hy
    have hyz : R.r y z := by
      by_contra h'
      have hzero : v y = 0 := by simp [hv, kernel, h']
      exact (Finsupp.mem_support_iff.mp hy) hzero
    have hxy : ¬ R.r x y := fun h' => h (R.trans h' hyz)
    simp [kernel, hxy]

private theorem kernel_involution {X : Type*} {R : Setoid X}
    (f : Arrow R → ℂ) (x y : X) : kernel (involution f) y x = star (kernel f x y) := by
  classical
  by_cases h : R.r x y
  · simp [kernel, involution, h, R.symm h]
  · have h' : ¬ R.r y x := fun hh => h (R.symm hh)
    simp [kernel, h, h']

private theorem finiteAdjointColumn {X : Type*} {R : Setoid X} [TopologicalSpace (Arrow R)]
    (h : ∀ a : Arrow R, ∃ U : Set (Arrow R), IsOpen U ∧ a ∈ U ∧
      InjOn (fun b => b.val.1) U)
    {f : Arrow R → ℂ} (hf : HasCompactSupport f) (y : X) :
    (Function.support (fun x => kernel (involution f) x y)).Finite := by
  classical
  refine ((finiteFiber (fun b : Arrow R => b.val.1) h hf y).image
    (fun b => b.val.2)).subset ?_
  intro x hx
  change kernel (involution f) x y ≠ 0 at hx
  rw [kernel_involution] at hx
  by_cases hr : R.r y x
  · refine ⟨⟨(y, x), hr⟩, ⟨subset_tsupport f ?_, rfl⟩, rfl⟩
    change f (⟨(y, x), hr⟩ : Arrow R) ≠ 0
    simpa [kernel, hr] using hx
  · simp [kernel, hr] at hx

private theorem pairing_swap {X : Type*} (v w : X →₀ ℂ) :
    pairing v w = star (pairing w v) := by
  classical
  have hl := v.sum_of_support_subset (s := v.support ∪ w.support)
    Finset.subset_union_left (g := fun x c => star c * w x) (fun _ _ => by simp)
  have hr := w.sum_of_support_subset (s := v.support ∪ w.support)
    Finset.subset_union_right (g := fun x c => star c * v x) (fun _ _ => by simp)
  rw [pairing, pairing, hl, hr, star_sum]
  simp only [star_mul, star_star]

private theorem adjoint {X : Type*} {R : Setoid X} {f : Arrow R → ℂ}
    {A B : Module.End ℂ (X →₀ ℂ)} (hA : Represents f A)
    (hB : Represents (involution f) B) (v w : X →₀ ℂ) :
    pairing v (A w) = pairing (B v) w := by
  classical
  rw [pairing_swap (B v) w]
  simp only [pairing, Finsupp.sum]
  simp_rw [apply_eq_sum hA, apply_eq_sum hB, kernel_involution, Finsupp.sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [star_sum, star_mul, star_star]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  ring

private theorem fiberCard {G X I : Type*} [Fintype I]
    (U : G → Set G) (s : Finset G) (p : G → X)
    (hp : ∀ a, InjOn p (U a)) (a : I → G) (ha : Function.Injective a)
    (y : X) (hy : ∀ i, p (a i) = y) (hc : ∀ i, a i ∈ ⋃ j ∈ s, U j) :
    Fintype.card I ≤ s.card := by
  classical
  have hcover (i : I) : ∃ j : s, a i ∈ U j := by
    rcases mem_iUnion.mp (hc i) with ⟨j, hj⟩
    rcases mem_iUnion.mp hj with ⟨hjs, hij⟩
    exact ⟨⟨j, hjs⟩, hij⟩
  choose j hj using hcover
  have hinj : Function.Injective j := by
    intro i k hik
    apply ha
    apply hp (j i) (hj i)
    · simpa only [hik] using hj k
    · exact (hy i).trans (hy k).symm
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective j hinj

private theorem arrow_of_kernel_ne_zero {X : Type*} {R : Setoid X} [TopologicalSpace (Arrow R)]
    {f : Arrow R → ℂ} {x y : X} (h : kernel f x y ≠ 0) :
    ∃ hxy : R.r x y, (⟨(x, y), hxy⟩ : Arrow R) ∈ tsupport f := by
  classical
  by_cases hxy : R.r x y
  · exact ⟨hxy, subset_tsupport f (by simpa [kernel, hxy] using h)⟩
  · exact (h (by simp [kernel, hxy])).elim

private theorem sum_norm_le {X : Type*} (k : X → ℂ) (t : Finset X) (N : ℕ) (M : ℝ)
    (hM : 0 ≤ M) (hk : ∀ x, ‖k x‖ ≤ M) (hcard : (t.filter fun x => k x ≠ 0).card ≤ N) :
    (∑ x ∈ t, ‖k x‖) ≤ N * M := by
  classical
  have heq : (∑ x ∈ t.filter (fun x => k x ≠ 0), ‖k x‖) = ∑ x ∈ t, ‖k x‖ := by
    rw [Finset.sum_filter]
    congr 1
    funext x
    by_cases hx : k x = 0 <;> simp [hx]
  rw [← heq]
  calc
    (∑ x ∈ t.filter (fun x => k x ≠ 0), ‖k x‖) ≤
        ∑ x ∈ t.filter (fun x => k x ≠ 0), M := Finset.sum_le_sum fun x _ => hk x
    _ = ((t.filter fun x => k x ≠ 0).card : ℝ) * M := by simp
    _ ≤ (N : ℝ) * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM

private theorem schur {X : Type*} {R : Setoid X} {f : Arrow R → ℂ}
    (C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ x (t : Finset X), (∑ y ∈ t, ‖kernel f x y‖) ≤ C)
    (hc : ∀ y (s : Finset X), (∑ x ∈ s, ‖kernel f x y‖) ≤ C)
    {A : Module.End ℂ (X →₀ ℂ)} (hA : Represents f A) (v : X →₀ ℂ) :
    energy (A v) ≤ C ^ 2 * energy v := by
  classical
  let s := (A v).support
  let t := v.support
  let k := fun x y => ‖kernel f x y‖
  have hrow (x : X) : ‖A v x‖ ^ 2 ≤ C * ∑ y ∈ t, k x y * ‖v y‖ ^ 2 := by
    calc
      ‖A v x‖ ^ 2 ≤ (∑ y ∈ t, k x y * ‖v y‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [apply_eq_sum hA, Finsupp.sum]
        simpa only [norm_mul, k, mul_comm] using
          norm_sum_le t (fun y => v y * kernel f x y)
      _ ≤ (∑ y ∈ t, k x y) * ∑ y ∈ t, k x y * ‖v y‖ ^ 2 := by
        apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t
        · intro y _
          positivity
        · intro y _
          positivity
        · intro y _
          rw [mul_pow, pow_two (k x y)]
          exact le_of_eq (mul_assoc _ _ _)
      _ ≤ C * ∑ y ∈ t, k x y * ‖v y‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hr x t) (by positivity)
  change (∑ x ∈ s, ‖A v x‖ ^ 2) ≤ C ^ 2 * ∑ y ∈ t, ‖v y‖ ^ 2
  calc
    (∑ x ∈ s, ‖A v x‖ ^ 2) ≤ ∑ x ∈ s, C * ∑ y ∈ t, k x y * ‖v y‖ ^ 2 :=
      Finset.sum_le_sum fun x _ => hrow x
    _ = C * ∑ y ∈ t, (∑ x ∈ s, k x y) * ‖v y‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ C * ∑ y ∈ t, C * ‖v y‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) hC
      exact mul_le_mul_of_nonneg_right (hc y s) (sq_nonneg _)
    _ = C ^ 2 * ∑ y ∈ t, ‖v y‖ ^ 2 := by rw [← Finset.mul_sum, ← mul_assoc, pow_two]

private theorem bounded_representation {X : Type*} {R : Setoid X}
    [TopologicalSpace (Arrow R)]
    (h : ∀ a : Arrow R, ∃ U : Set (Arrow R), IsOpen U ∧ a ∈ U ∧
      InjOn (fun b => b.val.1) U ∧ InjOn (fun b => b.val.2) U)
    {f : Arrow R → ℂ} (hf : HasCompactSupport f) (hcont : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Module.End ℂ (X →₀ ℂ), Represents f A →
      ∀ v, energy (A v) ≤ C ^ 2 * energy v := by
  classical
  choose U ho ha hr hc using h
  obtain ⟨s, hs⟩ := hf.elim_finite_subcover U ho (fun a _ => mem_iUnion.mpr ⟨a, ha a⟩)
  obtain ⟨M, hM⟩ := hf.exists_bound_of_continuousOn hcont.continuousOn
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hb (x y : X) : ‖kernel f x y‖ ≤ M' := by
    by_cases hne : kernel f x y = 0
    · simpa [hne] using hM'
    · obtain ⟨hxy, hm⟩ := arrow_of_kernel_ne_zero hne
      rw [kernel, dif_pos hxy]
      exact (hM _ hm).trans (le_max_left M 0)
  refine ⟨s.card * M', by positivity, fun A hA v => ?_⟩
  apply schur _ (by positivity) _ _ hA v
  · intro x t
    apply sum_norm_le _ t s.card M' hM' (hb x)
    let T := t.filter fun y => kernel f x y ≠ 0
    have H (y : T) : ∃ hxy : R.r x y.val, (⟨(x, y.val), hxy⟩ : Arrow R) ∈ tsupport f :=
      arrow_of_kernel_ne_zero (Finset.mem_filter.mp y.property).2
    choose hxy hmem using H
    let a (y : T) : Arrow R := ⟨(x, y.val), hxy y⟩
    have hinj : Function.Injective a := fun _ _ h => Subtype.ext (congrArg (fun b => b.val.2) h)
    simpa only [Fintype.card_coe] using
      fiberCard U s (fun b => b.val.1) hr a hinj x (fun _ => rfl) (fun i => hs (hmem i))
  · intro y t
    apply sum_norm_le _ t s.card M' hM' (fun x => hb x y)
    let T := t.filter fun x => kernel f x y ≠ 0
    have H (x : T) : ∃ hxy : R.r x.val y, (⟨(x.val, y), hxy⟩ : Arrow R) ∈ tsupport f :=
      arrow_of_kernel_ne_zero (Finset.mem_filter.mp x.property).2
    choose hxy hmem using H
    let a (x : T) : Arrow R := ⟨(x.val, y), hxy x⟩
    have hinj : Function.Injective a := fun _ _ h => Subtype.ext (congrArg (fun b => b.val.1) h)
    simpa only [Fintype.card_coe] using
      fiberCard U s (fun b => b.val.2) hc a hinj y (fun _ => rfl) (fun i => hs (hmem i))

theorem OMA.solution : type_of% @OMA.S_mo_137513.main := by
  intro X R _ h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hcont hf
    refine ⟨existsUniqueRepresents f ?_, existsUniqueRepresents (involution f) ?_,
      bounded_representation h hf hcont⟩
    · apply finiteColumn _ hf
      intro a
      obtain ⟨U, hU, ha, _, hp⟩ := h a
      exact ⟨U, hU, ha, hp⟩
    · apply finiteAdjointColumn _ hf
      intro a
      obtain ⟨U, hU, ha, hp, _⟩ := h a
      exact ⟨U, hU, ha, hp⟩
  · intro f g A B hA hB
    exact represents_comp hA hB
  · intro f A B hA hB v w
    exact adjoint hA hB v w
  · intro f g A hf hg
    funext a
    rcases a with ⟨⟨x, y⟩, hxy⟩
    have h := (hf x y).symm.trans (hg x y)
    simpa [kernel, hxy] using h

end
