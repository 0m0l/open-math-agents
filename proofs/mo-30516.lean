import OMAStatements.S_mo_30516

noncomputable section

universe u

namespace OMA.S_mo_30516

open scoped BigOperators

variable {R : Type u} [Ring R] (G : ℕ → AddSubgroup R) [GradedRing G]

private theorem mem_tail_iff (n : ℕ) (r : R) :
    r ∈ tail G n ↔ ∀ d ≤ n, GradedRing.proj G d r = 0 := by
  classical
  constructor
  · intro hr
    let K : Ideal R :=
      { carrier := {s | ∀ d ≤ n, GradedRing.proj G d s = 0}
        zero_mem' := by intro d hd; simp
        add_mem' := by
          intro a b ha hb d hd
          simp only [Set.mem_ofPred_eq] at ha hb
          rw [map_add, ha d hd, hb d hd, add_zero]
        smul_mem' := by
          intro a b hb d hd
          change (∀ j ≤ n, GradedRing.proj G j b = 0) at hb
          change GradedRing.proj G d (a * b) = 0
          conv_lhs => rw [← DirectSum.sum_support_decompose G a]
          rw [Finset.sum_mul, map_sum]
          apply Finset.sum_eq_zero
          intro i hi
          rw [GradedRing.proj_apply, DirectSum.coe_decompose_mul_of_left_mem G d
            (DirectSum.decompose G a i).2]
          split_ifs with h
          · have hz := hb (d - i) (by omega)
            rw [GradedRing.proj_apply] at hz
            rw [hz, mul_zero]
          · rfl }
    have hK : tail G n ≤ K := by
      apply Ideal.span_le.mpr
      rintro a ⟨k, hk, ha⟩ d hd
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne G ha (by omega)]
    exact hK hr
  · intro hr
    rw [← DirectSum.sum_support_decompose G r]
    apply Submodule.sum_mem
    intro i hi
    apply Ideal.subset_span
    refine ⟨i, ?_, (DirectSum.decompose G r i).2⟩
    by_contra! h
    exact (GradedRing.mem_support_iff G r i).mp hi (hr i h)

private theorem tail_twoSided (n : ℕ) : (tail G n).IsTwoSided := by
  classical
  constructor
  intro a b ha
  rw [mem_tail_iff] at ha ⊢
  intro d hd
  conv_lhs => rw [← DirectSum.sum_support_decompose G b]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [GradedRing.proj_apply, DirectSum.coe_decompose_mul_of_right_mem G d
    (DirectSum.decompose G b i).2]
  split_ifs with h
  · have hz := ha (d - i) (by omega)
    rw [GradedRing.proj_apply] at hz
    rw [hz, zero_mul]
  · rfl

private def Compatible (M : Pieces R) : Prop :=
  ∀ {i j : ℕ} {r : R} {x : M.carrier}, r ∈ G i → x ∈ M.grade j →
    r • x ∈ M.grade (i + j)

private theorem freeCompatible (M : Pieces R) : Compatible G (free G M) := by
  intro i j r x hr hx
  change (Gen M →₀ R) at x
  intro a
  have ha := hx a
  change r * x a ∈ shifted G a.1 (i + j)
  by_cases h : a.1 ≤ j
  · have h' : a.1 ≤ i + j := by omega
    rw [shifted, if_pos h] at ha
    rw [shifted, if_pos h', show i + j - a.1 = i + (j - a.1) by omega]
    exact SetLike.GradedMul.mul_mem hr ha
  · rw [shifted, if_neg h, AddSubgroup.mem_bot] at ha
    rw [ha, mul_zero]
    exact AddSubgroup.zero_mem _

private theorem stepCompatible (n i : ℕ) :
    Compatible G (step G (high G n) i) := by
  cases i with
  | zero =>
    intro j k r x hr hx
    exact SetLike.GradedMul.mul_mem hr hx
  | succ i =>
    intro j k r x hr hx
    exact freeCompatible G (step G (high G n) i) hr hx

omit [GradedRing G] in
private theorem eval_mem {M : Pieces R} (hM : Compatible G M) (d : ℕ)
    {x : Gen M →₀ R} (hx : x ∈ freePiece G (fun a : Gen M => a.1) d) :
    eval M x ∈ M.grade d := by
  classical
  rw [eval, Finsupp.linearCombination_apply, Finsupp.sum]
  apply AddSubgroup.sum_mem
  intro a ha
  have hxa := hx a
  by_cases h : a.1 ≤ d
  · rw [shifted, if_pos h] at hxa
    have hs := hM hxa a.2.2
    rwa [show d - a.1 + a.1 = d by omega] at hs
  · rw [shifted, if_neg h, AddSubgroup.mem_bot] at hxa
    rw [hxa, zero_smul]
    exact AddSubgroup.zero_mem _

private theorem eval_onto (M : Pieces R) (d : ℕ) :
    Set.SurjOn (eval M) (freePiece G (fun a : Gen M => a.1) d) (M.grade d) := by
  classical
  intro x hx
  let a : Gen M := ⟨d, ⟨x, hx⟩⟩
  refine ⟨Finsupp.single a 1, ?_, ?_⟩
  · intro b
    by_cases hb : b = a
    · subst b
      have h1 : (1 : R) ∈ G 0 := SetLike.GradedOne.one_mem
      simpa only [Finsupp.single_eq_same, a, shifted, le_refl, if_pos, Nat.sub_self] using h1
    · rw [Finsupp.single_eq_of_ne hb]
      exact AddSubgroup.zero_mem _
  · rw [eval, Finsupp.linearCombination_single, one_smul]

private theorem differential_mem (n i d : ℕ)
    {x : P G (high G n) (i + 1)}
    (hx : x ∈ freePiece G (fun a : Gen (step G (high G n) (i + 1)) => a.1) d) :
    differential G (high G n) i x ∈
      freePiece G (fun a : Gen (step G (high G n) i) => a.1) d :=
  eval_mem G (stepCompatible G n (i + 1)) d hx

private theorem keep_apply {X : Type u} (deg : X → ℕ) (n d : ℕ) (x : X →₀ R) (a : X) :
    keep deg n d x a = if d - deg a ≤ n then x a else 0 :=
  Finsupp.filter_apply _ _ _

omit [GradedRing G] in
private theorem keep_mem {X : Type u} (deg : X → ℕ) (n d : ℕ) {x : X →₀ R}
    (hx : x ∈ freePiece G deg d) :
    keep deg n d x ∈ freePiece G deg d := by
  intro a
  by_cases h : d - deg a ≤ n
  · simpa only [keep_apply, if_pos h] using hx a
  · simp only [keep_apply, if_neg h, AddSubgroup.zero_mem]

private theorem keep_zero_iff {X : Type u} (deg : X → ℕ) (n d : ℕ) {x : X →₀ R}
    (hx : x ∈ freePiece G deg d) :
    keep deg n d x = 0 ↔ ∀ a, x a ∈ tail G n := by
  have mem_of_high (a : X) (h : n < d - deg a) : x a ∈ tail G n := by
    apply Ideal.subset_span
    refine ⟨d - deg a, h, ?_⟩
    simpa [shifted, show deg a ≤ d by omega] using hx a
  constructor
  · intro hz a
    by_cases h : d - deg a ≤ n
    · have hxa := congrArg (fun f : X →₀ R => f a) hz
      simp only [keep_apply, if_pos h, Finsupp.zero_apply] at hxa
      rw [hxa]
      exact (tail G n).zero_mem
    · exact mem_of_high a (by omega)
  · intro ht
    ext a
    by_cases h : d - deg a ≤ n
    · suffices x a = 0 by simp only [keep_apply, if_pos h, this, Finsupp.zero_apply]
      have ha := hx a
      by_cases hk : deg a ≤ d
      · rw [shifted, if_pos hk] at ha
        have hz := (mem_tail_iff G n (x a)).mp (ht a) _ h
        rwa [GradedRing.proj_apply, DirectSum.decompose_of_mem_same G ha] at hz
      · simpa [shifted, hk] using ha
    · simp only [keep_apply, if_neg h, Finsupp.zero_apply]

private theorem diff_coeff_mem (n : ℕ) (M : Pieces R)
    {x : Gen (next G M) →₀ R} (hx : ∀ a, x a ∈ tail G n) (b : Gen M) :
    ((LinearMap.ker (eval M)).subtype (eval (next G M) x)) b ∈ tail G n := by
  classical
  let inst : (tail G n).IsTwoSided := tail_twoSided G n
  have h (a : Gen (next G M)) : x a * (a.2.1 : LinearMap.ker (eval M)).1 b ∈ tail G n :=
    Ideal.mul_mem_right _ _ (hx a)
  let values (a : Gen (next G M)) : LinearMap.ker (eval M) := a.2.1
  let coeff := (Finsupp.lapply b).comp (LinearMap.ker (eval M)).subtype
  change coeff (Finsupp.linearCombination R values x) ∈ tail G n
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  apply Submodule.sum_mem
  intro a ha
  exact h a

private theorem cut_differential (n i d : ℕ) {x : P G (high G n) (i + 1)}
    (hx : x ∈ term G (high G n) (i + 1) d) :
    reducedDiff G (high G n) n i d (cut G (high G n) n (i + 1) d x) =
      reducedDiff G (high G n) n i d x := by
  let cutSrc := cut G (high G n) n (i + 1) d
  let cutDst := cut G (high G n) n i d
  let f := differential G (high G n) i
  change cutDst (f (cutSrc x)) = cutDst (f x)
  have hδ : cutSrc x - x ∈ freePiece G (fun a : Gen (step G (high G n) (i + 1)) => a.1) d :=
    AddSubgroup.sub_mem _ (keep_mem G _ n d hx) hx
  have hz : cutSrc (cutSrc x - x) = 0 := by
    ext a
    by_cases h : d - a.1 ≤ n <;>
      simp only [cutSrc, cut, keep_apply, Finsupp.sub_apply, Finsupp.zero_apply, h, if_true, if_false, sub_self]
  have hc := (keep_zero_iff G _ n d hδ).mp hz
  have hfd := differential_mem G n i d hδ
  have hzero := (keep_zero_iff G _ n d hfd).mpr (diff_coeff_mem G n _ hc)
  change cutDst (f (cutSrc x - x)) = 0 at hzero
  rwa [map_sub, map_sub, sub_eq_zero] at hzero

omit [GradedRing G] in
private theorem keep_idem {X : Type u} (deg : X → ℕ) (n d : ℕ) (x : X →₀ R) :
    keep deg n d (keep deg n d x) = keep deg n d x := by
  ext a
  by_cases h : d - deg a ≤ n <;> simp only [keep_apply, if_pos, if_neg, h, not_false_eq_true]

omit [GradedRing G] in
private theorem cut_survives (M : Pieces R) (n i d : ℕ) {x : P G M i}
    (hx : x ∈ term G M i d) : cut G M n i d x ∈ surviving G M n i d :=
  ⟨keep_mem G _ n d hx, keep_idem _ n d x⟩

private theorem reduced_mem (n i d : ℕ) {x : P G (high G n) (i + 1)}
    (hx : x ∈ term G (high G n) (i + 1) d) :
    reducedDiff G (high G n) n i d x ∈ surviving G (high G n) n i d :=
  cut_survives G _ n i d (differential_mem G n i d hx)

private theorem boundary_is_cycle (n i d : ℕ) :
    boundaries G (high G n) n i d ≤ cycles G (high G n) n d i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ term G (high G n) (i + 1) d := (AddSubgroup.mem_inf.mp hx).1
  cases i with
  | zero => exact reduced_mem G n 0 d hx'
  | succ i =>
    refine ⟨reduced_mem G n (i + 1) d hx', ?_⟩
    change reducedDiff G (high G n) n i d
      (cut G (high G n) n (i + 1) d (differential G (high G n) (i + 1) x)) = 0
    rw [cut_differential G n i d (differential_mem G n (i + 1) d hx')]
    have hz : differential G (high G n) i (differential G (high G n) (i + 1) x) = 0 := by
      change (LinearMap.ker (eval (step G (high G n) i))).subtype
        (eval (step G (high G n) (i + 1)) (differential G (high G n) (i + 1) x)) = 0
      let z : LinearMap.ker (eval (step G (high G n) (i + 1))) :=
        eval (step G (high G n) (i + 2)) x
      exact congrArg (fun y : LinearMap.ker (eval (step G (high G n) i)) => y.1) z.2
    change cut G (high G n) n i d
      (differential G (high G n) i (differential G (high G n) (i + 1) x)) = 0
    rw [hz, map_zero]

private theorem coefficient_quotient (n i d : ℕ) :
    let M := high G n
    let F := term G M i d
    ∃ e : (F ⧸ coefficientKernel G M n i d) ≃+ surviving G M n i d,
      ∀ x : F, (e (QuotientAddGroup.mk x)).1 = cut G M n i d x.1 := by
  let M := high G n
  let F := term G M i d
  let S := surviving G M n i d
  let π : F →+ S :=
    ((cut G M n i d).comp F.subtype).codRestrict S (fun x => cut_survives G M n i d x.2)
  let s : S → F := fun x => ⟨x.1, (AddSubgroup.mem_inf.mp x.2).1⟩
  have hs : Function.RightInverse s π := by
    intro x
    apply Subtype.ext
    exact (AddSubgroup.mem_inf.mp x.2).2
  have hk : coefficientKernel G M n i d = π.ker := by
    ext x
    change (∀ a, x.1 a ∈ tail G n) ↔ π x = 0
    rw [← keep_zero_iff G (fun a : Gen (step G M i) => a.1) n d x.2]
    constructor
    · intro hx
      apply Subtype.ext
      exact hx
    · intro hx
      exact congrArg (fun y : S => y.1) hx
  let e := (QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfRightInverse π s hs)
  refine ⟨e, ?_⟩
  intro x
  simp [e, π, M]

private theorem tensorPure_rightMk (J : Ideal R) (L : Type u) [AddCommGroup L] [Module R L]
    (r : R) (x : L) : tensorPure J L (rightMk J r) x = tensorMk J L (r • x) := rfl

private theorem quotient_tensor_universal (J : Ideal R) (L : Type u)
    [AddCommGroup L] [Module R L] : IsQuotientTensor J L := by
  constructor
  · intro r s x
    rw [tensorPure_rightMk, tensorPure_rightMk, mul_smul]
  intro A _ b hbal
  have hk : tensorRelations J L ≤ (b (rightMk J 1)).ker := by
    rw [tensorRelations, AddSubgroup.closure_le]
    rintro _ ⟨r, hr, x, rfl⟩
    change b (rightMk J 1) (r • x) = 0
    have h : rightMk J r = 0 := (QuotientAddGroup.eq_zero_iff r).mpr hr
    rw [← hbal, one_mul]
    simp [h]
  let f := QuotientAddGroup.lift (tensorRelations J L) (b (rightMk J 1)) hk
  have hf : ∀ q x, f (tensorPure J L q x) = b q x := by
    intro q x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective J.toAddSubgroup q
    change b (rightMk J 1) (r • x) = b (rightMk J r) x
    rw [← hbal, one_mul]
  refine ⟨f, hf, ?_⟩
  intro g hg
  apply AddMonoidHom.ext
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (tensorRelations J L) z
  have hx := (hg (rightMk J 1) x).trans (hf (rightMk J 1) x).symm
  change g (tensorMk J L x) = f (tensorMk J L x)
  simpa only [tensorPure_rightMk, one_smul] using hx

private theorem tensorRelations_iff (J : Ideal R) [J.IsTwoSided]
    {X : Type u} (x : X →₀ R) :
    x ∈ tensorRelations J (X →₀ R) ↔ ∀ a, x a ∈ J := by
  classical
  constructor
  · let K : AddSubgroup (X →₀ R) :=
      { carrier := {y | ∀ a, y a ∈ J}
        zero_mem' := fun _ => J.zero_mem
        add_mem' := fun hy hz a => J.add_mem (hy a) (hz a)
        neg_mem' := fun hy a => J.neg_mem (hy a) }
    have hK : tensorRelations J (X →₀ R) ≤ K := by
      rw [tensorRelations, AddSubgroup.closure_le]
      rintro _ ⟨r, hr, y, rfl⟩ a
      exact Ideal.mul_mem_right _ _ hr
    exact fun hx => hK hx
  · intro hx
    rw [← Finsupp.sum_single x]
    apply AddSubgroup.sum_mem
    intro a _
    apply AddSubgroup.subset_closure
    refine ⟨x a, hx a, Finsupp.single a 1, ?_⟩
    ext b
    by_cases h : b = a
    · subst b
      simp
    · simp [Finsupp.single_eq_of_ne h]

private theorem tensor_zero_iff_cut (n i d : ℕ) {x : P G (high G n) i}
    (hx : x ∈ term G (high G n) i d) :
    tensorMk (tail G n) _ x = 0 ↔ cut G (high G n) n i d x = 0 := by
  let inst := tail_twoSided G n
  exact (QuotientAddGroup.eq_zero_iff x).trans
    ((tensorRelations_iff (tail G n) x).trans (keep_zero_iff G _ n d hx).symm)

private theorem tensorMk_cut (n i d : ℕ) {x : P G (high G n) i}
    (hx : x ∈ term G (high G n) i d) :
    tensorMk (tail G n) _ (cut G (high G n) n i d x) = tensorMk (tail G n) _ x := by
  let c := cut G (high G n) n i d
  have hmem : c x - x ∈ term G (high G n) i d :=
    AddSubgroup.sub_mem _ (keep_mem G _ n d hx) hx
  have hc : c (c x - x) = 0 := by
    rw [map_sub, show c (c x) = c x from keep_idem _ n d x, sub_self]
  have hz := (tensor_zero_iff_cut G n i d hmem).mpr hc
  rwa [map_sub, sub_eq_zero] at hz

private theorem tensorDiff_mk (n i : ℕ) (x : P G (high G n) (i + 1)) :
    tensorDiff G n i (tensorMk (tail G n) _ x) =
      tensorMk (tail G n) _ (differential G (high G n) i x) := rfl

private theorem tensor_reduced_comm (n i d : ℕ) {x : P G (high G n) (i + 1)}
    (hx : x ∈ term G (high G n) (i + 1) d) :
    tensorMk (tail G n) _ (reducedDiff G (high G n) n i d x) =
      tensorDiff G n i (tensorMk (tail G n) _ x) :=
  (tensorMk_cut G n i d (differential_mem G n i d hx)).trans (tensorDiff_mk G n i x).symm

private theorem cycles_survive (n i d : ℕ) :
    cycles G (high G n) n d i ≤ surviving G (high G n) n i d := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact inf_le_left

private theorem tensor_cycles_term (n i d : ℕ) :
    tensorCycles G n d i ≤ tensorTerm G n i d := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact inf_le_left

private theorem tensor_cycle_iff (n i d : ℕ) {x : P G (high G n) i}
    (hx : x ∈ surviving G (high G n) n i d) :
    tensorMk (tail G n) _ x ∈ tensorCycles G n d i ↔
      x ∈ cycles G (high G n) n d i := by
  have ht : tensorMk (tail G n) _ x ∈ tensorTerm G n i d :=
    ⟨x, (AddSubgroup.mem_inf.mp hx).1, rfl⟩
  cases i with
  | zero => exact iff_of_true ht hx
  | succ i =>
    change (_ ∧ tensorDiff G n i (tensorMk (tail G n) _ x) = 0) ↔
      (_ ∧ reducedDiff G (high G n) n i d x = 0)
    rw [tensorDiff_mk,
      tensor_zero_iff_cut G n i d
        (differential_mem G n i d (AddSubgroup.mem_inf.mp hx).1)]
    exact and_congr_left' (iff_of_true ht hx)

private theorem tensorMk_inj (n i d : ℕ) {x y : P G (high G n) i}
    (hx : x ∈ surviving G (high G n) n i d) (hy : y ∈ surviving G (high G n) n i d)
    (h : tensorMk (tail G n) _ x = tensorMk (tail G n) _ y) : x = y := by
  have hm := AddSubgroup.mem_inf.mp (AddSubgroup.sub_mem _ hx hy)
  have hz : tensorMk (tail G n) _ (x - y) = 0 := by rw [map_sub, h, sub_self]
  have hc := (tensor_zero_iff_cut G n i d hm.1).mp hz
  exact sub_eq_zero.mp (hm.2.symm.trans hc)

private def cycleEquiv (n i d : ℕ) :
    cycles G (high G n) n d i ≃+ tensorCycles G n d i := by
  let Z := cycles G (high G n) n d i
  let W := tensorCycles G n d i
  let f : Z →+ W := ((tensorMk (tail G n) _).comp Z.subtype).codRestrict W
    (fun x => (tensor_cycle_iff G n i d (cycles_survive G n i d x.2)).mpr x.2)
  apply AddEquiv.ofBijective f
  constructor
  · intro x y h
    exact Subtype.ext (tensorMk_inj G n i d (cycles_survive G n i d x.2)
      (cycles_survive G n i d y.2) (congrArg Subtype.val h))
  · intro z
    rcases tensor_cycles_term G n i d z.2 with ⟨x, hx, h⟩
    have hcut := tensorMk_cut G n i d hx
    have hs := cut_survives G (high G n) n i d hx
    have hc : tensorMk (tail G n) _ (cut G (high G n) n i d x) ∈ W := by
      rw [hcut, h]
      exact z.2
    exact ⟨⟨_, (tensor_cycle_iff G n i d hs).mp hc⟩, Subtype.ext (hcut.trans h)⟩

private theorem tensor_boundaries_eq (n i d : ℕ) :
    tensorBoundaries G n i d = (boundaries G (high G n) n i d).map
      (tensorMk (tail G n) _) := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hs := cut_survives G (high G n) n (i + 1) d hx
    refine ⟨_, ⟨_, hs, rfl⟩, ?_⟩
    rw [tensor_reduced_comm G n i d (AddSubgroup.mem_inf.mp hs).1,
      tensorMk_cut G n (i + 1) d hx]
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have ht : x ∈ term G (high G n) (i + 1) d := (AddSubgroup.mem_inf.mp hx).1
    exact ⟨_, ⟨x, ht, rfl⟩, (tensor_reduced_comm G n i d ht).symm⟩

private theorem tensor_boundary_is_cycle (n i d : ℕ) :
    tensorBoundaries G n i d ≤ tensorCycles G n d i := by
  rw [tensor_boundaries_eq]
  rintro _ ⟨x, hx, rfl⟩
  have hz := boundary_is_cycle G n i d hx
  exact (tensor_cycle_iff G n i d (cycles_survive G n i d hz)).mpr hz

private def equivQuotients {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (S : AddSubgroup A) (T : AddSubgroup B)
    (he : ∀ x, e x ∈ T ↔ x ∈ S) : (A ⧸ S) ≃+ (B ⧸ T) := by
  apply QuotientAddGroup.congr S T e
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (he x).mpr hx
  · intro hy
    refine ⟨e.symm y, (he (e.symm y)).mp ?_, e.apply_symm_apply y⟩
    simpa only [e.apply_symm_apply] using hy

private theorem computes_tor (n i d : ℕ) :
    ∃ e : computed G n i d ≃+ gradedTor G n i d,
      ∀ x : cycles G (high G n) n d i,
        ∃ hx : tensorMk (tail G n) _ x.1 ∈ tensorCycles G n d i,
          e (QuotientAddGroup.mk x) = QuotientAddGroup.mk
            (⟨tensorMk (tail G n) _ x.1, hx⟩ : tensorCycles G n d i) := by
  let Z := cycles G (high G n) n d i
  let W := tensorCycles G n d i
  let B := boundaries G (high G n) n i d
  let T := tensorBoundaries G n i d
  let e := cycleEquiv G n i d
  have h : ∀ x : Z, e x ∈ T.comap W.subtype ↔ x ∈ B.comap Z.subtype := by
    intro x
    change tensorMk (tail G n) _ x.1 ∈ tensorBoundaries G n i d ↔ x.1 ∈ B
    rw [tensor_boundaries_eq]
    constructor
    · rintro ⟨y, hy, he⟩
      have hy' := cycles_survive G n i d (boundary_is_cycle G n i d hy)
      have eq := tensorMk_inj G n i d hy' (cycles_survive G n i d x.2) he
      exact eq ▸ hy
    · intro hx
      exact ⟨x.1, hx, rfl⟩
  refine ⟨equivQuotients e (B.comap Z.subtype) (T.comap W.subtype) h, ?_⟩
  intro x
  exact ⟨(e x).2, rfl⟩

private theorem internal_of_projections {A : Type u} [AddCommGroup A]
    (V : ℕ → AddSubgroup A) (hspan : (⨆ d, V d) = ⊤)
    (hp : ∀ d, ∃ p : A →+ A, ∀ j x, x ∈ V j → p x = if d = j then x else 0) :
    DirectSum.IsInternal V := by
  let f := DirectSum.coeAddMonoidHom V
  change Function.Bijective f
  constructor
  · intro x y he
    ext d
    obtain ⟨p, hp⟩ := hp d
    let ev := (V d).subtype.comp (DFinsupp.evalAddMonoidHom (β := fun j => ↥(V j)) d)
    have h : p.comp f = ev := by
      apply DirectSum.addHom_ext
      intro j z
      change p (DirectSum.coeAddMonoidHom V (DirectSum.of _ j z)) =
        ((DirectSum.of (fun k => V k) j z) d : A)
      rw [DirectSum.coeAddMonoidHom_of, hp j z z.2]
      by_cases hj : d = j
      · subst j
        rw [if_pos rfl, DirectSum.of_eq_same]
      · rw [if_neg hj, DirectSum.of_eq_of_ne _ _ _ hj]
        rfl
    change ev x = ev y
    rw [← h]
    exact congrArg p he
  · intro x
    have h : (⨆ d, V d) ≤ f.range := by
      apply iSup_le
      intro d a ha
      exact ⟨DirectSum.of (fun k => V k) d ⟨a, ha⟩, DirectSum.coeAddMonoidHom_of _ _ _⟩
    exact h (by rw [hspan]; trivial : x ∈ ⨆ d, V d)

private theorem proj_on {x : R} {j : ℕ} (hx : x ∈ G j) (d : ℕ) :
    GradedRing.proj G d x = if d = j then x else 0 := by
  by_cases h : d = j
  · subst j
    rw [if_pos rfl, GradedRing.proj_apply, DirectSum.decompose_of_mem_same G hx]
  · rw [if_neg h, GradedRing.proj_apply, DirectSum.decompose_of_mem_ne G hx (by omega)]

private theorem proj_tail_mem (n d : ℕ) {r : R} (hr : r ∈ tail G n) :
    GradedRing.proj G d r ∈ tail G n := by
  by_cases hd : d ≤ n
  · rw [(mem_tail_iff G n r).mp hr d hd]
    exact (tail G n).zero_mem
  · exact Ideal.subset_span ⟨d, by omega, (DirectSum.decompose G r d).2⟩

private theorem high_internal (n : ℕ) : DirectSum.IsInternal (high G n).grade := by
  classical
  apply internal_of_projections
  · apply top_unique
    intro x _
    let y (d : ℕ) : tail G n := ⟨GradedRing.proj G d x.1, proj_tail_mem G n d x.2⟩
    have hx : (∑ d ∈ (DirectSum.decompose G x.1).support, y d) = x := by
      apply Subtype.ext
      change (tail G n).subtype (∑ d ∈ _, y d) = _
      rw [map_sum]
      exact DirectSum.sum_support_decompose G x.1
    rw [← hx]
    apply AddSubgroup.sum_mem
    intro d _
    exact le_iSup (high G n).grade d
      (show y d ∈ (high G n).grade d from (DirectSum.decompose G x.1 d).2)
  · intro d
    let p := ((GradedRing.proj G d).comp (tail G n).subtype.toAddMonoidHom).codRestrict
      (tail G n).toAddSubgroup (fun x => proj_tail_mem G n d x.2)
    refine ⟨p, ?_⟩
    intro j x hx
    apply Subtype.ext
    change GradedRing.proj G d x.1 = (if d = j then x else 0).1
    rw [proj_on G (show x.1 ∈ G j from hx)]
    split <;> rfl

private def coeffProj {X : Type u} (deg : X → ℕ) (d : ℕ) (a : X) : R →+ R :=
  if deg a ≤ d then GradedRing.proj G (d - deg a) else 0

private def freeProj {X : Type u} (deg : X → ℕ) (d : ℕ) : (X →₀ R) →+ (X →₀ R) :=
  Finsupp.liftAddHom (fun a => (Finsupp.singleAddHom a).comp (coeffProj G deg d a))

private theorem freeProj_apply {X : Type u} (deg : X → ℕ) (d : ℕ)
    (x : X →₀ R) (a : X) :
    freeProj G deg d x a = coeffProj G deg d a (x a) := by
  let ev := (Finsupp.lapply a : (X →₀ R) →ₗ[R] R).toAddMonoidHom
  have h : ev.comp (freeProj G deg d) = (coeffProj G deg d a).comp ev := by
    apply Finsupp.addHom_ext
    intro b r
    change freeProj G deg d (Finsupp.single b r) a = coeffProj G deg d a (Finsupp.single b r a)
    have hs := Finsupp.sum_single_index (a := b) (b := r)
      (h := fun t s => ((Finsupp.singleAddHom t).comp (coeffProj G deg d t)) s) (map_zero _)
    rw [freeProj, Finsupp.liftAddHom_apply, hs]
    change Finsupp.single b (coeffProj G deg d b r) a = _
    by_cases h : a = b
    · subst b
      simp
    · simp [Finsupp.single_eq_of_ne h]
  exact DFunLike.congr_fun h x

private theorem freeProj_on {X : Type u} (deg : X → ℕ) (d j : ℕ) {x : X →₀ R}
    (hx : x ∈ freePiece G deg j) :
    freeProj G deg d x = if d = j then x else 0 := by
  ext a
  rw [freeProj_apply]
  have hxa := hx a
  by_cases hj : deg a ≤ j
  · rw [shifted, if_pos hj] at hxa
    by_cases hd : deg a ≤ d
    · rw [coeffProj, if_pos hd, proj_on G hxa]
      by_cases h : d = j
      · subst j
        simp
      · simp [h, show d - deg a ≠ j - deg a by omega]
    · simp [coeffProj, hd, show d ≠ j by omega]
  · rw [shifted, if_neg hj, AddSubgroup.mem_bot] at hxa
    rw [hxa, map_zero]
    split <;> simp [hxa]

private theorem freePiece_span {X : Type u} (deg : X → ℕ) :
    (⨆ d, freePiece G deg d) = ⊤ := by
  classical
  apply top_unique
  intro x _
  rw [← Finsupp.sum_single x, Finsupp.sum]
  apply AddSubgroup.sum_mem
  intro a _
  change Finsupp.singleAddHom a (x a) ∈ _
  rw [← DirectSum.sum_support_decompose G (x a), map_sum]
  apply AddSubgroup.sum_mem
  intro k _
  apply le_iSup (freePiece G deg) (k + deg a)
  intro b
  by_cases h : b = a
  · subst b
    simp [shifted, (DirectSum.decompose G (x a) k).2]
  · rw [show Finsupp.singleAddHom a (DirectSum.decompose G (x a) k : R) b = 0 from
      Finsupp.single_eq_of_ne h]
    exact AddSubgroup.zero_mem _

private theorem free_internal (M : Pieces R) (i : ℕ) :
    DirectSum.IsInternal (term G M i) := by
  apply internal_of_projections _ (freePiece_span G _)
  exact fun d => ⟨freeProj G _ d, fun j _ hx => freeProj_on G _ d j hx⟩

private theorem tensor_internal (n i : ℕ) : DirectSum.IsInternal (tensorTerm G n i) := by
  let J := tail G n
  let X := Gen (step G (high G n) i)
  let deg : X → ℕ := Sigma.fst
  let m := tensorMk J (X →₀ R)
  let inst := tail_twoSided G n
  apply internal_of_projections
  · change (⨆ d, (freePiece G deg d).map m) = ⊤
    rw [← AddSubgroup.map_iSup, freePiece_span]
    apply top_unique
    intro z _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (tensorRelations J (X →₀ R)) z
    exact ⟨x, AddSubgroup.mem_top x, rfl⟩
  · intro d
    let p := freeProj G deg d
    have hk : tensorRelations J (X →₀ R) ≤ (m.comp p).ker := by
      intro x hx
      have h := (tensorRelations_iff J x).mp hx
      change m (p x) = 0
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      apply (tensorRelations_iff J _).mpr
      intro a
      change freeProj G deg d x a ∈ J
      rw [freeProj_apply, coeffProj]
      split
      · exact proj_tail_mem G n _ (h a)
      · exact J.zero_mem
    refine ⟨QuotientAddGroup.lift _ (m.comp p) hk, ?_⟩
    rintro j _ ⟨x, hx, rfl⟩
    change m (freeProj G deg d x) = if d = j then m x else 0
    rw [freeProj_on G deg d j hx]
    split <;> simp

private theorem tensor_term_eq_span (n i d : ℕ) :
    tensorTerm G n i d = homogeneousTensorSpan G n i d := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    apply AddSubgroup.subset_closure
    exact ⟨0, d, zero_add d, 1, SetLike.GradedOne.one_mem, x, hx, by
      rw [tensorPure_rightMk, one_smul]⟩
  · rw [homogeneousTensorSpan, AddSubgroup.closure_le]
    rintro _ ⟨a, b, rfl, r, hr, x, hx, rfl⟩
    rw [tensorPure_rightMk]
    exact ⟨r • x, freeCompatible G (step G (high G n) i) hr hx, rfl⟩

private theorem tensor_diff_mem (n i d : ℕ) :
    Set.MapsTo (tensorDiff G n i) (tensorTerm G n (i + 1) d) (tensorTerm G n i d) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [tensorDiff_mk]
  exact ⟨_, differential_mem G n i d hx, rfl⟩

end OMA.S_mo_30516

open OMA.S_mo_30516 in
theorem OMA.solution : type_of% @OMA.S_mo_30516.main := by
  intro R _ G _ n
  dsimp only
  refine ⟨mem_tail_iff G n, tail_twoSided G n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i d => eval_onto G _ d
  · exact fun i d _ hx => eval_mem G (stepCompatible G n i) d hx
  · intro i d x hx
    constructor
    · intro hz
      let z : LinearMap.ker (eval (step G (high G n) i)) := ⟨x, hz⟩
      have hgz : z ∈ (step G (high G n) (i + 1)).grade d := hx
      rcases eval_onto G (step G (high G n) (i + 1)) d hgz with ⟨y, hy, he⟩
      exact ⟨y, hy, congrArg Subtype.val he⟩
    · rintro ⟨y, hy, rfl⟩
      exact (eval (step G (high G n) (i + 1)) y).2
  · intro i d x hx
    exact keep_zero_iff G (fun a : Gen (step G (high G n) i) => a.1) n d hx
  · exact fun i d _ hx => cut_differential G n i d hx
  · intro i d x hx
    exact ⟨x, (AddSubgroup.mem_inf.mp hx).1, (AddSubgroup.mem_inf.mp hx).2⟩
  · exact fun i d _ hx => cut_survives G _ n i d hx
  · exact fun i d => boundary_is_cycle G n i d
  · exact coefficient_quotient G n
  · exact high_internal G n
  · exact free_internal G (high G n)
  · exact fun i d _ hx => differential_mem G n i d hx
  · exact fun L _ _ => quotient_tensor_universal (tail G n) L
  · exact tensor_internal G n
  · exact tensor_term_eq_span G n
  · exact tensor_diff_mem G n
  · exact tensor_boundary_is_cycle G n
  · exact computes_tor G n
