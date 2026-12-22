import OMAStatements.S_mo_385105

open OMA.S_mo_385105 MvPolynomial
open scoped BigOperators

private theorem mo385105_monomial_euler {K ι : Type*} [Field K] [Fintype ι]
    (x : ι → K) (m : ι →₀ ℕ) (c : K) :
    (∑ i, (pderiv i (monomial m c)).eval x * x i) =
      (∑ i, (m i : K)) * (monomial m c).eval x := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_monomial]
  by_cases hm : m i = 0
  · simp [hm]
  · have hprod :
        (m - Finsupp.single i 1).prod (fun j e => x j ^ e) * x i =
          m.prod (fun j e => x j ^ e) := by
      conv_rhs => rw [← Finsupp.sub_add_single_one_cancel hm]
      rw [Finsupp.prod_add_index (fun j _ => pow_zero (x j))
        (fun j _ a b => pow_add (x j) a b)]
      simp
    rw [eval_monomial, eval_monomial, ← hprod]
    ring

private theorem mo385105_euler {K ι : Type*} [Field K] [Fintype ι]
    (x : ι → K) (f : MvPolynomial ι K) {d : ℕ} (hf : f.IsHomogeneous d) :
    (∑ i, (pderiv i f).eval x * x i) = (d : K) * f.eval x := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [mo385105_monomial_euler]
  congr 1
  have hdeg : (∑ i, m i) = d := by
    rw [← Finsupp.sum_fintype m (fun _ a => a) (by simp)]
    simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum] using hf (mem_support_iff.mp hm)
  rw [← Nat.cast_sum, hdeg]

private theorem mo385105_homogeneous_eval_smul {K ι : Type*} [Field K]
    (x : ι → K) (a : K) (f : MvPolynomial ι K) {d : ℕ} (hf : f.IsHomogeneous d) :
    f.eval (a • x) = a ^ d * f.eval x := by
  classical
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : (∑ i ∈ m.support, m i) = d := by
    simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum] using hf (mem_support_iff.mp hm)
  simp only [eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem mo385105_eval_mk_eq_zero {K : Type*} [Field K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) {d : ℕ} (hf : f.IsHomogeneous d)
    {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    f.eval (Projectivization.mk K v hv).rep = 0 ↔ f.eval v = 0 := by
  let p := Projectivization.mk K v hv
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff' K _ _ p.rep_nonzero hv).mp p.mk_rep
  have ha0 : a ≠ 0 := by
    intro haz
    rw [haz, zero_smul] at ha
    exact p.rep_nonzero ha.symm
  change f.eval p.rep = 0 ↔ _
  rw [← ha, mo385105_homogeneous_eval_smul _ _ _ hf, mul_eq_zero]
  simp [ha0]

private noncomputable def mo385105_restrict_line {K ι : Type*} [Field K]
    (f : MvPolynomial ι K) (z c : ι → K) : Polynomial K :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (z i) + Polynomial.C (c i) * Polynomial.X) f

private theorem mo385105_eval_restrict_line {K ι : Type*} [Field K]
    (f : MvPolynomial ι K) (z c : ι → K) (t : K) :
    Polynomial.eval t (mo385105_restrict_line f z c) = f.eval (z + t • c) := by
  unfold mo385105_restrict_line
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, hf, map_mul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm t]

private theorem mo385105_restrict_line_ne_zero {K ι : Type*} [Field K] [Infinite K]
    (f : MvPolynomial ι K) {d : ℕ} (hf : f.IsHomogeneous d)
    (z c : ι → K) (hc : f.eval c ≠ 0) : mo385105_restrict_line f z c ≠ 0 := by
  intro hp
  have hInf : ({t : K | t ≠ 0} : Set K).Infinite := by
    apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono
    intro t ht
    exact fun h => ht.2 (by simpa [h])
  have hQ : mo385105_restrict_line f c z = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hInf.mono
    intro t ht
    change t ≠ 0 at ht
    change Polynomial.eval t (mo385105_restrict_line f c z) = 0
    have had : t • (z + t⁻¹ • c) = c + t • z := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_comm]
    rw [mo385105_eval_restrict_line, ← had, mo385105_homogeneous_eval_smul _ _ _ hf,
      ← mo385105_eval_restrict_line, hp, Polynomial.eval_zero, mul_zero]
  have h := congrArg (Polynomial.eval (0 : K)) hQ
  rw [mo385105_eval_restrict_line, zero_smul, add_zero, Polynomial.eval_zero] at h
  exact hc h

private theorem mo385105_line_slice_finite {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) K) {d : ℕ} (hf : f.IsHomogeneous d)
    (z c : Fin (n + 1) → K) (hc0 : c ≠ 0) (hc : f.eval c ≠ 0) :
    {p : Projectivization K (Fin (n + 1) → K) |
      f.eval p.rep = 0 ∧ p.rep ∈ Submodule.span K {z, c}}.Finite := by
  classical
  let P := mo385105_restrict_line f z c
  let g (t : K) := if h : z + t • c ≠ 0 then Projectivization.mk K (z + t • c) h
    else Projectivization.mk K c hc0
  have hP : P ≠ 0 := mo385105_restrict_line_ne_zero f hf z c hc
  refine ((Polynomial.finite_setOfPred_isRoot hP).image g).subset ?_
  intro p hp
  obtain ⟨a, b, he⟩ := Submodule.mem_span_pair.mp hp.2
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, zero_smul, zero_add] at he
    have hb : b ≠ 0 := by
      intro hb
      rw [hb, zero_smul] at he
      exact p.rep_nonzero he.symm
    have h := hp.1
    rw [← he, mo385105_homogeneous_eval_smul _ _ _ hf] at h
    exact (mul_ne_zero (pow_ne_zero _ hb) hc) h
  have hfact : a • (z + (b / a) • c) = p.rep := by
    rw [smul_add, smul_smul, mul_comm a, div_mul_cancel₀ _ ha, he]
  have hvec : z + (b / a) • c ≠ 0 := by
    intro hv
    rw [hv, smul_zero] at hfact
    exact p.rep_nonzero hfact.symm
  have hroot : P.IsRoot (b / a) := by
    change Polynomial.eval (b / a) (mo385105_restrict_line f z c) = 0
    rw [mo385105_eval_restrict_line]
    have h := hp.1
    rw [← hfact, mo385105_homogeneous_eval_smul _ _ _ hf, mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ ha)
  have hmk : p = Projectivization.mk K (z + (b / a) • c) hvec := by
    rw [← p.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' K _ _ p.rep_nonzero hvec).mpr ⟨a, hfact⟩
  exact ⟨b / a, hroot, by simpa [g, hvec] using hmk.symm⟩

private theorem mo385105_mem_own_tangent {K : Type*} [Field K] {n : ℕ}
    (X : Set (Projectivization K (Fin (n + 1) → K))) {p} (hp : p ∈ X) :
    p ∈ projectiveTangentSpace X p := by
  intro f hf
  obtain ⟨⟨d, hd⟩, hvan⟩ := hf
  rw [mo385105_euler _ _ hd, hvan p hp, mul_zero]

private theorem mo385105_directional_mul {K ι : Type*} [Field K] [Fintype ι]
    (x v : ι → K) (f g : MvPolynomial ι K) :
    (∑ i, (pderiv i (f * g)).eval x * v i) =
      f.eval x * (∑ i, (pderiv i g).eval x * v i) +
      g.eval x * (∑ i, (pderiv i f).eval x * v i) := by
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

private theorem mo385105_open_basis {K : Type*} [Field K] {n : ℕ}
    {U : Set (Projectivization K (Fin (n + 1) → K))}
    (hU : @IsOpen _ (projectiveZariskiTopology K n) U) :
    ∀ p ∈ U, ∃ (f : MvPolynomial (Fin (n + 1)) K) (d : ℕ), f.IsHomogeneous d ∧
      f.eval p.rep ≠ 0 ∧ {q | f.eval q.rep ≠ 0} ⊆ U := by
  change TopologicalSpace.GenerateOpen _ U at hU
  induction hU with
  | basic _ h =>
    obtain ⟨f, ⟨d, hd⟩, rfl⟩ := h
    exact fun p hp => ⟨f, d, hd, hp, Set.Subset.rfl⟩
  | univ =>
    exact fun p _ => ⟨1, 0, isHomogeneous_C _ 1, by simp, Set.subset_univ _⟩
  | inter _ _ _ _ hs ht =>
    intro p hp
    obtain ⟨f, d, hd, hfp, hf⟩ := hs p hp.1
    obtain ⟨g, e, he, hgp, hg⟩ := ht p hp.2
    refine ⟨f * g, d + e, hd.mul he, by simpa only [map_mul] using mul_ne_zero hfp hgp, ?_⟩
    intro q hq
    change (f * g).eval q.rep ≠ 0 at hq
    rw [map_mul, mul_ne_zero_iff] at hq
    exact ⟨hf hq.1, hg hq.2⟩
  | sUnion _ _ hs =>
    intro p hp
    obtain ⟨s, hs', hps⟩ := Set.mem_sUnion.mp hp
    obtain ⟨f, d, hd, hfp, hf⟩ := hs s hs' p hps
    exact ⟨f, d, hd, hfp, hf.trans (Set.subset_sUnion_of_mem hs')⟩

private theorem mo385105_subspace_isIrreducible {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (L : Projectivization.Subspace K (Fin (n + 1) → K)) (hn : (L : Set (Projectivization K (Fin (n + 1) → K))).Nonempty) :
    @IsIrreducible _ (projectiveZariskiTopology K n) (L : Set _) := by
  classical
  letI := projectiveZariskiTopology K n
  refine ⟨hn, ?_⟩
  intro U V hU hV hUL hVL
  obtain ⟨p, hpL, hpU⟩ := hUL
  obtain ⟨q, hqL, hqV⟩ := hVL
  obtain ⟨f, d, hfd, hfp, hf⟩ := mo385105_open_basis hU p hpU
  obtain ⟨g, e, hge, hgq, hg⟩ := mo385105_open_basis hV q hqV
  let P := mo385105_restrict_line f p.rep q.rep
  let Q := mo385105_restrict_line g p.rep q.rep
  have hP : P ≠ 0 := by
    intro h
    have hh := congrArg (Polynomial.eval (0 : K)) h
    rw [mo385105_eval_restrict_line, zero_smul, add_zero, Polynomial.eval_zero] at hh
    exact hfp hh
  have hQ : Q ≠ 0 := mo385105_restrict_line_ne_zero g hge _ _ hgq
  let R : Set K := {t | p.rep + t • q.rep = 0}
  have hR : R.Subsingleton := by
    intro a ha b hb
    change p.rep + a • q.rep = 0 at ha
    change p.rep + b • q.rep = 0 at hb
    have hh : (a - b) • q.rep = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel (ha.trans hb.symm)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right q.rep_nonzero)
  have hFin := (Polynomial.finite_setOfPred_isRoot (mul_ne_zero hP hQ)).union hR.finite
  obtain ⟨t, ht⟩ := hFin.exists_notMem
  have htR : p.rep + t • q.rep ≠ 0 := fun h => ht (Or.inr h)
  have htPQ : Polynomial.eval t (P * Q) ≠ 0 := fun h => ht (Or.inl h)
  rw [Polynomial.eval_mul, mo385105_eval_restrict_line, mo385105_eval_restrict_line] at htPQ
  have htfg := mul_ne_zero_iff.mp htPQ
  let z := Projectivization.mk K (p.rep + t • q.rep) htR
  have hp' : p.rep ∈ L.submodule := (L.mem_submodule_iff p.rep_nonzero).mpr (by rwa [p.mk_rep])
  have hq' : q.rep ∈ L.submodule := (L.mem_submodule_iff q.rep_nonzero).mpr (by rwa [q.mk_rep])
  refine ⟨z, (L.mem_submodule_iff htR).mp (L.submodule.add_mem hp' (L.submodule.smul_mem t hq')), ?_, ?_⟩
  · exact hf (fun hz => htfg.1 ((mo385105_eval_mk_eq_zero f hfd htR).mp hz))
  · exact hg (fun hz => htfg.2 ((mo385105_eval_mk_eq_zero g hge htR).mp hz))

private theorem mo385105_closed_separates {K : Type*} [Field K] {n : ℕ}
    {X : Set (Projectivization K (Fin (n + 1) → K))}
    (hX : @IsClosed _ (projectiveZariskiTopology K n) X) {p} (hp : p ∉ X) :
    ∃ (f : MvPolynomial (Fin (n + 1)) K) (d : ℕ), f.IsHomogeneous d ∧
      f.eval p.rep ≠ 0 ∧ ∀ q ∈ X, f.eval q.rep = 0 := by
  classical
  obtain ⟨f, d, hd, hfp, hf⟩ := mo385105_open_basis hX.isOpen_compl p hp
  exact ⟨f, d, hd, hfp, fun q hqx => not_ne_iff.mp (fun h => hf h hqx)⟩

private theorem mo385105_projective_fiber_finite {K W : Type*} [Field K] [Infinite K]
    [AddCommGroup W] [Module K W] {n : ℕ}
    (X : Set (Projectivization K (Fin (n + 1) → K)))
    (hX : @IsClosed _ (projectiveZariskiTopology K n) X)
    (c : Projectivization K (Fin (n + 1) → K)) (hc : c ∉ X)
    (F : (Fin (n + 1) → K) →ₗ[K] W) (hker : F.ker = K ∙ c.rep)
    (y : W) (hy : y ∈ F.range) :
    {p ∈ X | F p.rep ∈ K ∙ y}.Finite := by
  obtain ⟨z, hz⟩ := hy
  obtain ⟨f, d, hf, hfc, hfX⟩ := mo385105_closed_separates hX hc
  refine (mo385105_line_slice_finite f hf z c.rep c.rep_nonzero hfc).subset ?_
  intro p hp
  refine ⟨hfX p hp.1, ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hp.2
  have hb : p.rep - a • z ∈ F.ker := by
    rw [LinearMap.mem_ker, map_sub, map_smul, hz, ha, sub_self]
  rw [hker] at hb
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hb
  apply Submodule.mem_span_pair.mpr
  refine ⟨a, b, ?_⟩
  calc
    a • z + b • c.rep = b • c.rep + a • z := add_comm _ _
    _ = p.rep := by rw [hb, sub_add_cancel]

private theorem mo385105_noetherian {K : Type*} [Field K] (n : ℕ) :
    @TopologicalSpace.NoetherianSpace _ (projectiveZariskiTopology K n) := by
  classical
  let P := Projectivization K (Fin (n + 1) → K)
  letI : TopologicalSpace P := projectiveZariskiTopology K n
  let F (U : TopologicalSpace.Opens P) :
      Ideal (MvPolynomial (Fin (n + 1)) K) :=
    ⨅ p : ((U : Set P)ᶜ : Set P), RingHom.ker (eval p.1.rep)
  have hF (U) (f : MvPolynomial (Fin (n + 1)) K) :
      f ∈ F U ↔ ∀ p : P,
        p ∉ (U : Set P) → f.eval p.rep = 0 := by
    change f ∈ (⨅ p : ((U : Set P)ᶜ : Set P), RingHom.ker (eval p.1.rep)) ↔ _
    simp only [Ideal.mem_iInf, RingHom.mem_ker, Subtype.forall, Set.mem_compl_iff]
  have hmon : StrictMono F := by
    intro U V huv
    have hle : F U ≤ F V := by
      intro f hf
      rw [hF] at hf ⊢
      exact fun p hp => hf p (fun h => hp (huv.le h))
    refine lt_of_le_of_ne hle ?_
    intro hEq
    obtain ⟨p, hpV, hpU⟩ : ∃ p, p ∈ (V : Set P) ∧ p ∉ (U : Set P) :=
      Set.not_subset.mp (not_le_of_gt huv)
    obtain ⟨f, d, hd, hfp, hf⟩ := mo385105_open_basis V.isOpen p hpV
    have hfV : f ∈ F V := (hF V f).mpr fun q hq =>
      not_ne_iff.mp (fun h => hq (hf h))
    rw [← hEq] at hfV
    exact hfp ((hF U f).mp hfV p hpU)
  exact hmon.wellFoundedGT

private noncomputable def mo385105_tangentSubmodule {K : Type*} [Field K] {n : ℕ}
    (X : Set (Projectivization K (Fin (n + 1) → K)))
    (p : Projectivization K (Fin (n + 1) → K)) :
    Submodule K (Fin (n + 1) → K) where
  carrier := {v | ∀ f : MvPolynomial (Fin (n + 1)) K,
    (((∃ d : ℕ, f.IsHomogeneous d) ∧ (∀ q ∈ X, f.eval q.rep = 0)) →
      ∑ i, (pderiv i f).eval p.rep * v i = 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy f hf
    change ∑ i, (pderiv i f).eval p.rep * (x i + y i) = 0
    rw [Finset.sum_congr rfl (fun i _ => mul_add _ _ _), Finset.sum_add_distrib,
      hx f hf, hy f hf, add_zero]
  smul_mem' := by
    intro a x hx f hf
    change ∑ i, (pderiv i f).eval p.rep * (a * x i) = 0
    rw [Finset.sum_congr rfl (fun i _ => mul_left_comm _ a _), ← Finset.mul_sum,
      hx f hf, mul_zero]

private theorem mo385105_tangent_lift {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (F : V →ₗ[K] W) (T : Submodule K V) (T' L' : Submodule K W)
    (hker : Disjoint T (LinearMap.ker F)) (hmap : T ≤ T'.comap F)
    {p : V} (hp : p ∈ T) (hproj : T' ⊓ L' ≤ K ∙ F p) :
    T ⊓ L'.comap F ≤ K ∙ p := by
  intro v hv
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hproj ⟨hmap hv.1, hv.2⟩)
  have hz : a • p - v ∈ T := T.sub_mem (T.smul_mem a hp) hv.1
  have hw : a • p - v ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker, map_sub, map_smul, ha, sub_self]
  exact Submodule.mem_span_singleton.mpr ⟨a, sub_eq_zero.mp (hker.le_bot ⟨hz, hw⟩)⟩

private theorem mo385105_transverse_of_span {K : Type*} [Field K] {n : ℕ}
    (X : Set (Projectivization K (Fin (n + 1) → K)))
    (p : Projectivization K (Fin (n + 1) → K))
    (L : Projectivization.Subspace K (Fin (n + 1) → K))
    (hp : p ∈ X ∩ (L : Set _))
    (h : mo385105_tangentSubmodule X p ⊓ L.submodule ≤ K ∙ p.rep) :
    projectiveTangentSpace X p ∩ (L : Set _) = {p} := by
  apply Set.Subset.antisymm
  · intro q hq
    have hqL := (L.mem_submodule_iff q.rep_nonzero).mpr (by
      rw [q.mk_rep]
      exact hq.2)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (h ⟨hq.1, hqL⟩)
    change q = p
    have hqp := (Projectivization.mk_eq_mk_iff' K _ _ q.rep_nonzero p.rep_nonzero).mpr ⟨a, ha⟩
    rwa [q.mk_rep, p.mk_rep] at hqp
  · apply Set.singleton_subset_iff.mpr
    exact ⟨mo385105_mem_own_tangent X hp.1, hp.2⟩

private theorem mo385105_projective_tangent_closed {K : Type*} [Field K] {n : ℕ}
    (X : Set (Projectivization K (Fin (n + 1) → K)))
    (p : Projectivization K (Fin (n + 1) → K)) :
    @IsClosed _ (projectiveZariskiTopology K n) (projectiveTangentSpace X p) := by
  classical
  letI := projectiveZariskiTopology K n
  let H := {f : MvPolynomial (Fin (n + 1)) K //
    (∃ d : ℕ, f.IsHomogeneous d) ∧ ∀ q ∈ X, f.eval q.rep = 0}
  let g (f : H) := ∑ i, C ((pderiv i f.1).eval p.rep) * MvPolynomial.X i
  have heq : projectiveTangentSpace X p = ⋂ f : H, {q | (g f).eval q.rep = 0} := by
    ext q
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, g, map_sum, map_mul, eval_C, eval_X]
    exact ⟨fun h f => h f.1 f.2, fun h f hf => h ⟨f, hf⟩⟩
  rw [heq]
  apply isClosed_iInter
  intro f
  have hom : (g f).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    intro i _
    simpa using (isHomogeneous_C _ ((pderiv i f.1).eval p.rep)).mul (isHomogeneous_X K i)
  apply isOpen_compl_iff.mp
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨g f, ⟨1, hom⟩, rfl⟩

private theorem mo385105_bad_center_closed {K : Type*} [Field K] {n : ℕ}
    (X : Set (Projectivization K (Fin (n + 1) → K))) (c : Fin (n + 1) → K) :
    @IsClosed _ (projectiveZariskiTopology K n) {p | c ∈ mo385105_tangentSubmodule X p} := by
  classical
  letI := projectiveZariskiTopology K n
  let H := {f : MvPolynomial (Fin (n + 1)) K //
    (∃ d : ℕ, f.IsHomogeneous d) ∧ ∀ q ∈ X, f.eval q.rep = 0}
  let g (f : H) := ∑ i, C (c i) * pderiv i f.1
  have heq : {p | c ∈ mo385105_tangentSubmodule X p} = ⋂ f : H, {p | (g f).eval p.rep = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, g, map_sum, map_mul, eval_C]
    constructor
    · intro h f
      simp only [mul_comm (c _)]
      exact h f.1 f.2
    · intro h f hf
      simpa only [mul_comm (c _)] using h ⟨f, hf⟩
  rw [heq]
  apply isClosed_iInter
  intro f
  obtain ⟨d, hd⟩ := f.2.1
  have hom : (g f).IsHomogeneous (d - 1) := by
    change (∑ i, C (c i) * pderiv i f.1).IsHomogeneous _
    apply IsHomogeneous.sum
    intro i _
    simpa using (isHomogeneous_C _ (c i)).mul (hd.pderiv (i := i))
  apply isOpen_compl_iff.mp
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨g f, ⟨d - 1, hom⟩, rfl⟩

private theorem mo385105_section_of_linear_map {K : Type*} [Field K] {n r : ℕ}
    (X : Set (Projectivization K (Fin (n + 1) → K))) (hr : r ≤ n)
    (F : (Fin (n + 1) → K) →ₗ[K] (Fin r → K)) (hF : Function.Surjective F)
    (hfinite : {p ∈ X | F p.rep = 0}.Finite)
    (htrans : ∀ p ∈ X, F p.rep = 0 →
      mo385105_tangentSubmodule X p ⊓ LinearMap.ker F ≤ K ∙ p.rep) :
    ∃ L : Projectivization.Subspace K (Fin (n + 1) → K),
      (∃ d : ℕ, r + d = n ∧ Module.finrank K ↥(L.submodule) = d + 1) ∧
      (X ∩ (L : Set _)).Finite ∧ ∀ p ∈ X ∩ (L : Set _),
        projectiveTangentSpace X p ∩ (L : Set _) = {p} := by
  let L : Projectivization.Subspace K (Fin (n + 1) → K) :=
    Projectivization.Subspace.submodule.symm (LinearMap.ker F)
  have hL : L.submodule = LinearMap.ker F :=
    Projectivization.Subspace.submodule.apply_symm_apply _
  have hmem (p : Projectivization K (Fin (n + 1) → K)) :
      p ∈ L ↔ F p.rep = 0 := by
    have hh := L.mem_submodule_iff p.rep_nonzero
    rw [p.mk_rep, hL, LinearMap.mem_ker] at hh
    exact hh.symm
  have heq : X ∩ (L : Set _) = {p ∈ X | F p.rep = 0} := by
    ext p
    exact and_congr_right (fun _ => hmem p)
  have hrank := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hF, finrank_top] at hrank
  simp at hrank
  refine ⟨L, ⟨n - r, by omega, ?_⟩, by simpa only [heq] using hfinite, ?_⟩
  · rw [hL]
    omega
  · intro p hp
    apply mo385105_transverse_of_span X p L hp
    rw [hL]
    exact htrans p hp.1 ((hmem p).mp hp.2)

private theorem mo385105_homogeneousComponent_homogeneous {K ι : Type*} [Field K]
    (f : MvPolynomial ι K) (d : ℕ) :
    (homogeneousComponent d f).IsHomogeneous d := by
  classical
  intro m hm
  have hs := mem_support_iff.mpr hm
  rw [support_homogeneousComponent] at hs
  simpa [Finsupp.degree_apply, Finsupp.weight, Finsupp.linearCombination, Finsupp.sum]
    using (Finset.mem_filter.mp hs).2

private theorem mo385105_eval_components {K ι : Type*} [Field K] [Infinite K]
    (f : MvPolynomial ι K) (x : ι → K) :
    (∀ a : K, f.eval (a • x) = 0) ↔
      ∀ d ∈ Finset.range (f.totalDegree + 1), (homogeneousComponent d f).eval x = 0 := by
  classical
  let S := Finset.range (f.totalDegree + 1)
  let Q : Polynomial K := ∑ d ∈ S, Polynomial.monomial d ((homogeneousComponent d f).eval x)
  have heval (a : K) : Q.eval a = f.eval (a • x) := by
    conv_rhs => rw [← sum_homogeneousComponent f]
    simp only [Q, S, Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [mo385105_homogeneous_eval_smul _ _ _ (mo385105_homogeneousComponent_homogeneous f d),
      mul_comm]
  constructor
  · intro h d hd
    have hQ : Q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply Set.infinite_univ.mono
      intro a _
      change Q.eval a = 0
      rw [heval, h]
    have hc := congrArg (fun P : Polynomial K => P.coeff d) hQ
    simpa [Q, S, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, eq_comm, hd] using hc
  · intro h a
    conv_lhs => rw [← sum_homogeneousComponent f]
    simp only [map_sum]
    apply Finset.sum_eq_zero
    intro d hd
    rw [mo385105_homogeneous_eval_smul _ _ _ (mo385105_homogeneousComponent_homogeneous f d),
      h d hd, mul_zero]

private def mo385105_cone {K : Type*} [Field K] {n : ℕ}
    (Z : Set (Projectivization K (Fin (n + 1) → K))) : Set (Fin (n + 1) → K) :=
  {z | ∃ p ∈ Z, ∃ a : K, a • p.rep = z}

private theorem mo385105_cone_prime {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (Z : Set (Projectivization K (Fin (n + 1) → K)))
    (hZ : @IsIrreducible _ (projectiveZariskiTopology K n) Z) :
    (vanishingIdeal K (mo385105_cone Z)).IsPrime := by
  classical
  letI := projectiveZariskiTopology K n
  let I := vanishingIdeal K (mo385105_cone Z)
  have hmem (f : MvPolynomial (Fin (n + 1)) K) :
      f ∈ I ↔ ∀ p ∈ Z, ∀ a : K, f.eval (a • p.rep) = 0 := by
    change (∀ z ∈ mo385105_cone Z, f.eval z = 0) ↔ _
    exact ⟨fun h p hp a => h _ ⟨p, hp, a, rfl⟩,
      by rintro h z ⟨p, hp, a, rfl⟩; exact h p hp a⟩
  let U (f : MvPolynomial (Fin (n + 1)) K) :=
    ⋃ d ∈ Finset.range (f.totalDegree + 1), {p : Projectivization K (Fin (n + 1) → K) |
      (homogeneousComponent d f).eval p.rep ≠ 0}
  have hopen f : IsOpen (U f) := by
    apply isOpen_iUnion
    intro d
    apply isOpen_iUnion
    intro _
    exact TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨_, ⟨d, mo385105_homogeneousComponent_homogeneous f d⟩, rfl⟩
  have hU (f : MvPolynomial (Fin (n + 1)) K) (p : Projectivization K (Fin (n + 1) → K)) :
      p ∈ U f ↔ ¬ (∀ a : K, f.eval (a • p.rep) = 0) := by
    rw [mo385105_eval_components]
    simp [U]
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨p, hp⟩ := hZ.1
    have h1 : (1 : MvPolynomial (Fin (n + 1)) K) ∈ I := by
      change (1 : MvPolynomial (Fin (n + 1)) K) ∈ vanishingIdeal K (mo385105_cone Z)
      rw [htop]
      exact Submodule.mem_top
    have hz := (hmem 1).1 h1 p hp 0
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa using hz)
  · intro f g hfg
    by_contra! h
    obtain ⟨p, hp, hpf⟩ : (Z ∩ U f).Nonempty := by
      have hh := h.1
      rw [hmem] at hh
      push Not at hh
      obtain ⟨p, hp, a, ha⟩ := hh
      exact ⟨p, hp, (hU f p).2 fun hz => ha (hz a)⟩
    obtain ⟨q, hq, hqg⟩ : (Z ∩ U g).Nonempty := by
      have hh := h.2
      rw [hmem] at hh
      push Not at hh
      obtain ⟨q, hq, a, ha⟩ := hh
      exact ⟨q, hq, (hU g q).2 fun hz => ha (hz a)⟩
    obtain ⟨y, hy, hyf, hyg⟩ :=
      hZ.2 (U f) (U g) (hopen f) (hopen g) ⟨p, hp, hpf⟩ ⟨q, hq, hqg⟩
    let P := mo385105_restrict_line f 0 y.rep
    let Q := mo385105_restrict_line g 0 y.rep
    have hp0 : P ≠ 0 := by
      intro hh
      apply (hU f y).1 hyf
      intro a
      have ev := congrArg (Polynomial.eval a) hh
      simpa only [P, mo385105_eval_restrict_line, zero_add, Polynomial.eval_zero] using ev
    have hq0 : Q ≠ 0 := by
      intro hh
      apply (hU g y).1 hyg
      intro a
      have ev := congrArg (Polynomial.eval a) hh
      simpa only [Q, mo385105_eval_restrict_line, zero_add, Polynomial.eval_zero] using ev
    apply mul_ne_zero hp0 hq0
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_univ.mono
    intro a _
    change (P * Q).eval a = 0
    rw [Polynomial.eval_mul]
    simpa only [P, Q, mo385105_eval_restrict_line, zero_add, ← map_mul]
      using (hmem (f * g)).1 hfg y hy a

private theorem mo385105_cone_zeroLocus {K : Type*} [Field K] {n : ℕ}
    (Z : Set (Projectivization K (Fin (n + 1) → K)))
    (hZ : @IsClosed _ (projectiveZariskiTopology K n) Z) :
    zeroLocus K (vanishingIdeal K (mo385105_cone Z)) = mo385105_cone Z := by
  classical
  ext x
  constructor
  · intro hx
    by_cases hN : Z.Nonempty
    · by_cases hx0 : x = 0
      · obtain ⟨p, hp⟩ := hN
        exact ⟨p, hp, 0, by simp [hx0]⟩
      · let p := Projectivization.mk K x hx0
        have hp : p ∈ Z := by
          by_contra hp
          obtain ⟨f, d, hfd, hfp, hf⟩ := mo385105_closed_separates hZ hp
          have hmem : f ∈ vanishingIdeal K (mo385105_cone Z) := by
            rintro _ ⟨q, hq, a, rfl⟩
            change f.eval (a • q.rep) = 0
            rw [mo385105_homogeneous_eval_smul _ _ _ hfd, hf q hq, mul_zero]
          have he : f.eval x = 0 := hx f hmem
          exact hfp ((mo385105_eval_mk_eq_zero f hfd hx0).2 he)
        obtain ⟨a, ha⟩ :=
          (Projectivization.mk_eq_mk_iff' K _ _ hx0 p.rep_nonzero).mp p.mk_rep.symm
        exact ⟨p, hp, a, ha⟩
    · have h1 : (1 : MvPolynomial (Fin (n + 1)) K) ∈ vanishingIdeal K (mo385105_cone Z) := by
        rintro _ ⟨p, hp, a, rfl⟩
        exact (hN ⟨p, hp⟩).elim
      have hh : (eval x) 1 = 0 := hx 1 h1
      simp at hh
  · intro hx f hf
    exact hf x hx

private theorem mo385105_projective_zeroLocus_closed {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hI : ∀ x ∈ zeroLocus K I, ∀ a : K, a • x ∈ zeroLocus K I) :
    @IsClosed _ (projectiveZariskiTopology K n)
      {p : Projectivization K (Fin (n + 1) → K) | p.rep ∈ zeroLocus K I} := by
  letI := projectiveZariskiTopology K n
  let H := {f : MvPolynomial (Fin (n + 1)) K // f ∈ I}
  have heq : {p : Projectivization K (Fin (n + 1) → K) | p.rep ∈ zeroLocus K I} =
      ⋂ f : H, ⋂ d ∈ Finset.range (f.val.totalDegree + 1),
        {p | (homogeneousComponent d f.val).eval p.rep = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hp f
      exact (mo385105_eval_components f.val p.rep).1 fun a => hI p.rep hp a f.val f.property
    · intro hp f hf
      change f.eval p.rep = 0
      have h := (mo385105_eval_components f p.rep).2 (hp ⟨f, hf⟩) 1
      simpa only [one_smul] using h
  rw [heq]
  apply isClosed_iInter
  intro f
  apply isClosed_iInter
  intro d
  apply isClosed_iInter
  intro _
  apply isOpen_compl_iff.mp
  exact TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨_, ⟨d, mo385105_homogeneousComponent_homogeneous f.val d⟩, rfl⟩

private theorem mo385105_ker_eval_eq_span {K ι : Type*} [Field K] (x : ι → K) :
    RingHom.ker (eval x) =
      Ideal.span (Set.range fun i => X i - C (x i)) := by
  let I : Ideal (MvPolynomial ι K) := Ideal.span (Set.range fun i => X i - C (x i))
  have hI (i : ι) : X i - C (x i) ∈ I := Ideal.subset_span ⟨i, rfl⟩
  have hmem (f : MvPolynomial ι K) : f - C (f.eval x) ∈ I := by
    induction f using MvPolynomial.induction_on with
    | C a => simpa only [eval_C, sub_self] using I.zero_mem
    | add f g hf hg =>
      simpa only [map_add, add_sub_add_comm] using I.add_mem hf hg
    | mul_X f i hf =>
      have he :
          f * X i - C ((f * X i).eval x) =
            X i * (f - C (f.eval x)) + C (f.eval x) * (X i - C (x i)) := by
        simp only [map_mul, eval_X]
        ring
      rw [he]
      exact I.add_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ (hI i))
  apply le_antisymm
  · intro f hf
    have hh : f.eval x = 0 := hf
    simpa only [hh, map_zero, sub_zero] using hmem f
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (X i - C (x i)).eval x = 0
    simp

private theorem mo385105_affine_dim_le {K ι : Type*} [Field K] [IsAlgClosed K] [Fintype ι] :
    ringKrullDim (MvPolynomial ι K) ≤ ((Fintype.card ι : ℕ) : WithBot ℕ∞) := by
  classical
  apply (ringKrullDim_le_iff_isMaximal_height_le _).mpr
  intro m hm
  obtain ⟨x, hx⟩ : (zeroLocus K m).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hN := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) m
    rw [h, hm.isPrime.isRadical.radical] at hN
    have h1 : (1 : MvPolynomial ι K) ∈ vanishingIdeal K (∅ : Set (ι → K)) := by
      simp [vanishingIdeal]
    apply hm.isPrime.ne_top
    apply top_unique
    intro z _
    have hz := m.mul_mem_left z (hN ▸ h1)
    simpa only [mul_one] using hz
  have heq : m = RingHom.ker (eval x) :=
    hm.eq_of_le (RingHom.ker_isPrime (eval x)).ne_top (fun f hf => hx f hf)
  let s := Set.range fun i : ι => X i - C (x i)
  have hs : s.Finite := Set.finite_range _
  have hspan : Ideal.span s = m := (heq.trans (mo385105_ker_eval_eq_span x)).symm
  have hmin : m ∈ (Ideal.span s).minimalPrimes := by
    rw [hspan]
    refine ⟨⟨hm.isPrime, le_rfl⟩, ?_⟩
    intro J hJ hle
    exact hJ.2
  have hc : s.ncard ≤ Fintype.card ι := by
    have hh := Set.ncard_image_le (s := (Set.univ : Set ι)) (f := fun i => X i - C (x i))
    simpa [s, Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card] using hh
  exact WithBot.coe_le_coe.mpr
    ((Ideal.height_le_card_of_mem_minimalPrimes_span hs hmin).trans (ENat.natCast_le_natCast.mpr hc))

private theorem mo385105_projective_dim_bound {K : Type*} [Field K] [IsAlgClosed K] {n r : ℕ}
    (X : Set (Projectivization K (Fin (n + 1) → K))) :
    letI := projectiveZariskiTopology K n
    IsClosed X → ((r : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X → r ≤ n := by
  classical
  letI := projectiveZariskiTopology K n
  intro hX hd
  let C := TopologicalSpace.IrreducibleCloseds ↥X
  let D := (PrimeSpectrum (MvPolynomial (Fin (n + 1)) K))ᵒᵈ
  let S (Z : C) : Set (Projectivization K (Fin (n + 1) → K)) := Subtype.val '' (Z : Set ↥X)
  let I (Z : C) := vanishingIdeal K (mo385105_cone (S Z))
  let F (Z : C) : D := OrderDual.toDual
    ⟨I Z, mo385105_cone_prime (S Z) (Z.isIrreducible.image _ continuous_subtype_val.continuousOn)⟩
  have hF : StrictMono F := by
    intro A B hAB
    change I B < I A
    have hle : I B ≤ I A := by
      intro f hf z hz
      obtain ⟨p, ⟨q, hq, rfl⟩, a, rfl⟩ := hz
      exact hf _ ⟨q.1, ⟨q, hAB.le hq, rfl⟩, a, rfl⟩
    refine lt_of_le_of_ne hle ?_
    intro hEq
    obtain ⟨p, hpB, hpA⟩ : ∃ p : ↥X, p ∈ (B : Set ↥X) ∧ p ∉ (A : Set ↥X) :=
      Set.not_subset.mp (not_le_of_gt hAB)
    have hpa : p.1 ∉ S A := by
      rintro ⟨q, hq, hqp⟩
      exact hpA (Subtype.ext hqp ▸ hq)
    obtain ⟨g, e, hg, hgp, hga⟩ :=
      mo385105_closed_separates (hX.isClosedMap_subtype_val _ A.isClosed) hpa
    have hgA : g ∈ I A := by
      rintro _ ⟨q, hq, a, rfl⟩
      change g.eval (a • q.rep) = 0
      rw [mo385105_homogeneous_eval_smul _ _ _ hg, hga q hq, mul_zero]
    rw [← hEq] at hgA
    have hh : g.eval p.1.rep = 0 := hgA p.1.rep ⟨p.1, ⟨p, hpB, rfl⟩, 1, one_smul _ _⟩
    exact hgp hh
  obtain ⟨l, hl⟩ : ∃ l : LTSeries C, l.length = r := Order.le_krullDim_iff.mp hd
  let l' : LTSeries D := l.map F hF
  let B : C := l.head
  obtain ⟨p, hp⟩ := B.isIrreducible.1
  let M : PrimeSpectrum (MvPolynomial (Fin (n + 1)) K) :=
    ⟨RingHom.ker (eval p.1.rep), RingHom.ker_isPrime _⟩
  have hM : OrderDual.toDual M < F B := by
    change I B < RingHom.ker (eval p.1.rep)
    have hrep : p.1.rep ∈ mo385105_cone (S B) := ⟨p.1, ⟨p, hp, rfl⟩, 1, one_smul _ _⟩
    refine lt_of_le_of_ne (fun f hf => hf _ hrep) ?_
    intro hEq
    have hz : (0 : Fin (n + 1) → K) ∈ mo385105_cone (S B) :=
      ⟨p.1, ⟨p, hp, rfl⟩, 0, zero_smul _ _⟩
    have hi : ∃ i, p.1.rep i ≠ 0 := by
      by_contra! h
      exact p.1.rep_nonzero (funext h)
    obtain ⟨i, hi⟩ := hi
    let g : MvPolynomial (Fin (n + 1)) K := MvPolynomial.X i - MvPolynomial.C (p.1.rep i)
    have hg : g ∈ RingHom.ker (eval p.1.rep) := by
      change g.eval p.1.rep = 0
      simp [g]
    rw [← hEq] at hg
    have hzero : g.eval 0 = 0 := hg _ hz
    exact hi (by simpa [g] using hzero)
  have hh : OrderDual.toDual M < l'.head := by
    change OrderDual.toDual M < F l.head
    exact hM
  have hupper : (((r + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ Order.krullDim D :=
    Order.le_krullDim_iff.mpr ⟨l'.cons (OrderDual.toDual M) hh,
      by
        rw [RelSeries.cons_length]
        change l.length + 1 = r + 1
        rw [hl]⟩
  change _ ≤ Order.krullDim (PrimeSpectrum (MvPolynomial (Fin (n + 1)) K))ᵒᵈ at hupper
  rw [Order.krullDim_orderDual] at hupper
  have hle := hupper.trans (mo385105_affine_dim_le (K := K) (ι := Fin (n + 1)))
  have hn := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hle)
  simp only [Fintype.card_fin] at hn
  omega

private theorem mo385105_root_of_zero_partials {K ι : Type*} [Field K] [IsAlgClosed K]
    (f : MvPolynomial ι K) {d : ℕ} (hf : f.IsHomogeneous d)
    (hf0 : f ≠ 0) (hd : 0 < d) (hD : ∀ i, pderiv i f = 0) :
    ∃ (g : MvPolynomial ι K) (e q : ℕ), e < d ∧ g.IsHomogeneous e ∧ 0 < q ∧ g ^ q = f := by
  classical
  let p := ringChar K
  have hdeg (m : ι →₀ ℕ) (hm : m ∈ f.support) : Finsupp.degree m = d := by
    simpa [Finsupp.degree_apply, Finsupp.weight, Finsupp.linearCombination, Finsupp.sum]
      using hf (mem_support_iff.mp hm)
  have hdiv (m : ι →₀ ℕ) (hm : m ∈ f.support) (i : ι) : p ∣ m i := by
    by_cases hz : m i = 0
    · simp [hz]
    have h := coeff_pderiv (i := i) f (m - Finsupp.single i 1)
    have hcast : (((m - Finsupp.single i 1 : ι →₀ ℕ) i : ℕ) : K) + 1 = (m i : K) := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      have h := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
      simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun n : ℕ => (n : K)) h
    rw [hD i, coeff_zero, Finsupp.sub_add_single_one_cancel hz, hcast] at h
    apply (CharP.cast_eq_zero_iff K p _).mp
    exact (mul_eq_zero.mp h.symm).resolve_left (mem_support_iff.mp hm)
  rcases CharP.char_is_prime_or_zero K p with hp | hp
  · haveI : Fact p.Prime := ⟨hp⟩
    let u (m : ι →₀ ℕ) := m.mapRange (fun i => i / p) (by simp)
    choose a ha using fun m : ι →₀ ℕ =>
      IsAlgClosed.exists_pow_nat_eq (coeff m f) hp.pos
    let g := ∑ m ∈ f.support, monomial (u m) (a m)
    have hu (m : ι →₀ ℕ) (hm : m ∈ f.support) : p • u m = m := by
      ext i
      change p * (u m i) = m i
      rw [Finsupp.mapRange_apply, mul_comm, Nat.div_mul_cancel (hdiv m hm i)]
    have hg : g.IsHomogeneous (d / p) := by
      apply IsHomogeneous.sum
      intro m hm
      apply isHomogeneous_monomial
      have hh := congrArg (fun x : ι →₀ ℕ => Finsupp.degree x) (hu m hm)
      rw [map_nsmul, hdeg m hm, nsmul_eq_mul] at hh
      change p * Finsupp.degree (u m) = d at hh
      rw [← hh, Nat.mul_div_cancel_left _ hp.pos]
    refine ⟨g, d / p, p, Nat.div_lt_self hd hp.one_lt, hg, hp.pos, ?_⟩
    calc
      g ^ p = frobenius (MvPolynomial ι K) p g := rfl
      _ = ∑ m ∈ f.support, monomial m (coeff m f) := by
        simp only [g, map_sum, frobenius_def, monomial_pow]
        apply Finset.sum_congr rfl
        intro m hm
        rw [hu m hm, ha m]
      _ = f := f.as_sum.symm
  · obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun he => hf0 (support_eq_empty.mp he))
    have hm0 : m = 0 := by
      ext i
      have hh := hdiv m hm i
      simpa [hp] using hh
    have hh := hdeg m hm
    simp [hm0] at hh
    omega

private theorem mo385105_degree_zero_constant {K ι : Type*} [Field K]
    (f : MvPolynomial ι K) (h : f.IsHomogeneous 0) :
    f = C (coeff 0 f) := by
  classical
  by_cases hf : f = 0
  · simp [hf]
  ext m
  by_cases hm : m = 0
  · subst m
    simp
  · have hfc : coeff m f = 0 := by
      by_contra hn
      apply hm
      ext i
      exact (totalDegree_eq_zero_iff ι f).mp (h.totalDegree hf) m (mem_support_iff.mpr hn) i
    simp [hfc, coeff_C, hm, Ne.symm hm]

private theorem mo385105_proper_tangent_somewhere {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    (Z : Set (Projectivization K (Fin (n + 1) → K)))
    (hZ : @IsClosed _ (projectiveZariskiTopology K n) Z) (hn : Z.Nonempty)
    {c : Projectivization K (Fin (n + 1) → K)} (hc : c ∉ Z) :
    ∃ p ∈ Z, ∃ (f : MvPolynomial (Fin (n + 1)) K) (d : ℕ) (i : Fin (n + 1)),
      f.IsHomogeneous d ∧ (∀ q ∈ Z, f.eval q.rep = 0) ∧ (pderiv i f).eval p.rep ≠ 0 := by
  classical
  obtain ⟨g, e, hg, hgc, hgz⟩ := mo385105_closed_separates hZ hc
  let P (d : ℕ) := ∃ f : MvPolynomial (Fin (n + 1)) K,
    f.IsHomogeneous d ∧ f ≠ 0 ∧ ∀ q ∈ Z, f.eval q.rep = 0
  have hex : ∃ d, P d := ⟨e, g, hg, fun h => hgc (by simp [h]), hgz⟩
  let d := Nat.find hex
  obtain ⟨f, hf, hf0, hfZ⟩ := Nat.find_spec hex
  have hd : 0 < d := by
    by_contra! h
    have h0 : d = 0 := Nat.eq_zero_of_le_zero h
    obtain ⟨q, hq⟩ := hn
    have he := mo385105_degree_zero_constant f (h0 ▸ hf)
    have hh := hfZ q hq
    rw [he, eval_C] at hh
    exact hf0 (by rw [he, hh, map_zero])
  by_contra! hbad
  have hD (i : Fin (n + 1)) : pderiv i f = 0 := by
    by_contra hne
    have hmin : d ≤ d - 1 := Nat.find_min' hex
      ⟨pderiv i f, hf.pderiv, hne, fun q hq => hbad q hq f d i hf hfZ⟩
    omega
  obtain ⟨f', d', k, hlt, hf', hk, hpow⟩ := mo385105_root_of_zero_partials f hf hf0 hd hD
  have hne' : f' ≠ 0 := by
    intro hz
    subst f'
    exact hf0 (by rw [← hpow, zero_pow hk.ne'])
  have hf'Z : ∀ p ∈ Z, f'.eval p.rep = 0 := by
    intro p hp
    by_contra hne
    exact pow_ne_zero k hne (by rw [← map_pow, hpow, hfZ p hp])
  exact (not_le_of_gt hlt) (Nat.find_min' hex ⟨f', hf', hne', hf'Z⟩)
private noncomputable def mo385105_linearPoly {K ι : Type*} [Field K] [Fintype ι]
    (a : ι → K) : MvPolynomial ι K := ∑ i, C (a i) * X i

private theorem mo385105_linearPoly_homogeneous {K ι : Type*} [Field K] [Fintype ι]
    (a : ι → K) : (mo385105_linearPoly a).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  simpa using (isHomogeneous_C ι (a i)).mul (isHomogeneous_X K i)

private theorem mo385105_linearPoly_eval {K ι : Type*} [Field K] [Fintype ι]
    (a x : ι → K) : (mo385105_linearPoly a).eval x = ∑ i, a i * x i := by
  simp [mo385105_linearPoly]

private theorem mo385105_linearPoly_pderiv {K ι : Type*} [Field K] [Fintype ι]
    (a : ι → K) (j : ι) : pderiv j (mo385105_linearPoly a) = C (a j) := by
  classical
  have h (i : ι) : pderiv j (X i : MvPolynomial ι K) = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst i
      simp
    · simp [pderiv_X, h]
  simp [mo385105_linearPoly, pderiv_mul, h, mul_ite]

private noncomputable def mo385105_pullLinear {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (F : (ι → K) →ₗ[K] (κ → K)) : MvPolynomial κ K →ₐ[K] MvPolynomial ι K :=
  aeval (fun i => mo385105_linearPoly (fun j => F (Pi.single j (1 : K)) i))

private theorem mo385105_pullLinear_X {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (F : (ι → K) →ₗ[K] (κ → K)) (i : κ) :
    mo385105_pullLinear F (X i) = mo385105_linearPoly (fun j => F (Pi.single j (1 : K)) i) :=
  aeval_X _ _

private theorem mo385105_pullLinear_eval {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (F : (ι → K) →ₗ[K] (κ → K)) (x : ι → K) (f : MvPolynomial κ K) :
    (mo385105_pullLinear F f).eval x = f.eval (F x) := by
  classical
  change ((aeval x).comp (mo385105_pullLinear F)) f = aeval (F x) f
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  change (mo385105_pullLinear F (X i)).eval x = (X i : MvPolynomial κ K).eval (F x)
  rw [mo385105_pullLinear_X, mo385105_linearPoly_eval, eval_X]
  have hx : ∑ j, x j • (Pi.single j (1 : K)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite, eq_comm]
  calc
    (∑ j, F (Pi.single j (1 : K)) i * x j) = ∑ j, F (x j • Pi.single j (1 : K)) i := by
      apply Finset.sum_congr rfl
      intro j _
      simp [mul_comm]
    _ = (F (∑ j, x j • Pi.single j (1 : K))) i := by rw [map_sum, Finset.sum_apply]
    _ = F x i := by rw [hx]

set_option maxHeartbeats 700000 in
private theorem mo385105_pullLinear_homogeneous {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (F : (ι → K) →ₗ[K] (κ → K)) {f : MvPolynomial κ K} {d : ℕ} (hf : f.IsHomogeneous d) :
    (mo385105_pullLinear F f).IsHomogeneous d := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  apply IsHomogeneous.sum
  intro m hm
  let l (i : κ) := mo385105_linearPoly (fun j => F (Pi.single j (1 : K)) i)
  have he : mo385105_pullLinear F (monomial m (coeff m f)) =
      C (coeff m f) * m.prod (fun i k => l i ^ k) := by
    change eval₂ (C : K →+* MvPolynomial ι K) l (monomial m (coeff m f)) = _
    rw [eval₂_monomial]
  have hp (s : Finset κ) :
      (∏ i ∈ s, l i ^ m i).IsHomogeneous (∑ i ∈ s, m i) := by
    induction s using Finset.induction_on with
    | empty => simpa using isHomogeneous_C ι (1 : K)
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hli : (l i ^ m i).IsHomogeneous (m i) := by
        simpa using (mo385105_linearPoly_homogeneous (fun j => F (Pi.single j (1 : K)) i)).pow (m i)
      exact hli.mul ih
  have hdegree : (∑ i ∈ m.support, m i) = d := by
    simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum] using hf (mem_support_iff.mp hm)
  rw [he, Finsupp.prod]
  have hh := hp m.support
  rw [hdegree] at hh
  simpa using (isHomogeneous_C _ (coeff m f)).mul hh

private theorem mo385105_pullLinear_chain {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : (ι → K) →ₗ[K] (κ → K)) (x v : ι → K) (f : MvPolynomial κ K) :
    (∑ i, (pderiv i (mo385105_pullLinear F f)).eval x * v i) =
      ∑ j, (pderiv j f).eval (F x) * F v j := by
  classical
  have hX (i : κ) :
      (∑ j, (pderiv j (X i : MvPolynomial κ K)).eval (F x) * F v j) = F v i := by
    have hh (j : κ) : pderiv j (X i : MvPolynomial κ K) = if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst j
        simp
      · simp [pderiv_X, h]
    have h (j : κ) : (pderiv j (X i : MvPolynomial κ K)).eval (F x) * F v j =
        if i = j then F v j else 0 := by
      by_cases hj : i = j <;> simp [hh, hj]
    simp only [h]
    simp
  have hlin (i : κ) :
      (∑ j, (pderiv j (mo385105_pullLinear F (X i))).eval x * v j) = F v i := by
    rw [← eval_X (f := F v) (n := i), ← mo385105_pullLinear_eval]
    rw [mo385105_pullLinear_X, mo385105_linearPoly_eval]
    simp [mo385105_linearPoly_pderiv]
  induction f using MvPolynomial.induction_on with
  | C a => simp [mo385105_pullLinear]
  | add f g hf hg =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, mo385105_directional_mul, mo385105_directional_mul,
      hf, hX, hlin, mo385105_pullLinear_eval, mo385105_pullLinear_eval]

private theorem mo385105_tangent_push {K : Type*} [Field K] {n m : ℕ}
    (F : (Fin (n + 1) → K) →ₗ[K] (Fin (m + 1) → K))
    (X : Set (Projectivization K (Fin (n + 1) → K)))
    (Y : Set (Projectivization K (Fin (m + 1) → K)))
    (hY : ∀ p ∈ X, ∃ q ∈ Y, ∃ a : K, F p.rep = a • q.rep)
    (p : Projectivization K (Fin (n + 1) → K))
    (q : Projectivization K (Fin (m + 1) → K))
    {a : K} (ha : a ≠ 0) (hpq : F p.rep = a • q.rep) :
    mo385105_tangentSubmodule X p ≤ (mo385105_tangentSubmodule Y q).comap F := by
  intro v hv
  intro f hf
  obtain ⟨⟨d, hd⟩, hvan⟩ := hf
  have hpull : ∀ u ∈ X, (mo385105_pullLinear F f).eval u.rep = 0 := by
    intro u hu
    obtain ⟨w, hw, b, hb⟩ := hY u hu
    rw [mo385105_pullLinear_eval, hb, mo385105_homogeneous_eval_smul _ _ _ hd,
      hvan w hw, mul_zero]
  have h := hv (mo385105_pullLinear F f) ⟨⟨d, mo385105_pullLinear_homogeneous F hd⟩, hpull⟩
  rw [mo385105_pullLinear_chain, hpq] at h
  have hfactor :
      (∑ j, (pderiv j f).eval (a • q.rep) * F v j) =
        a ^ (d - 1) * (∑ j, (pderiv j f).eval q.rep * F v j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mo385105_homogeneous_eval_smul _ _ _ hd.pderiv, mul_assoc]
  rw [hfactor, mul_eq_zero] at h
  exact h.resolve_left (pow_ne_zero _ ha)

private abbrev mo385105_P (K : Type*) [Field K] (n : ℕ) :=
  Projectivization K (Fin (n + 1) → K)

private def mo385105_GoodMap {K : Type*} [Field K] {n r : ℕ}
    (X Z : Set (mo385105_P K n)) (F : (Fin (n + 1) → K) →ₗ[K] (Fin r → K)) : Prop :=
  Function.Surjective F ∧ {p ∈ X | F p.rep = 0}.Finite ∧
    (∀ p ∈ X, F p.rep = 0 → mo385105_tangentSubmodule X p ⊓ F.ker ≤ K ∙ p.rep) ∧
    ∀ p ∈ Z, F p.rep ≠ 0

private structure mo385105_ProjectionStep (K : Type*) [Field K] (n r : ℕ)
    (X Z : Set (mo385105_P K (n + 1))) where
  center : mo385105_P K (n + 1)
  centerOutside : center ∉ X
  proj : (Fin (n + 1 + 1) → K) →ₗ[K] (Fin (n + 1) → K)
  projSurj : Function.Surjective proj
  ker_eq : proj.ker = K ∙ center.rep
  target : Set (mo385105_P K n)
  excluded : Set (mo385105_P K n)
  closed_target : @IsClosed _ (projectiveZariskiTopology K n) target
  closed_excluded : @IsClosed _ (projectiveZariskiTopology K n) excluded
  dim_target : letI := projectiveZariskiTopology K n
               topologicalKrullDim ↥target ≤ ((r : ℕ∞) : WithBot ℕ∞)
  dim_excluded : letI := projectiveZariskiTopology K n
                 topologicalKrullDim ↥excluded < ((r : ℕ∞) : WithBot ℕ∞)
  project_X : ∀ p ∈ X, ∃ q ∈ target, ∃ a : K, a ≠ 0 ∧ proj p.rep = a • q.rep ∧
    (q ∉ excluded → center.rep ∉ mo385105_tangentSubmodule X p)
  project_Z : ∀ p ∈ Z, ∃ q ∈ excluded, ∃ a : K, a ≠ 0 ∧ proj p.rep = a • q.rep

private theorem mo385105_goodMap_lift {K : Type*} [Field K] [Infinite K] {n r : ℕ}
    {X Z : Set (mo385105_P K (n + 1))}
    (hX : @IsClosed _ (projectiveZariskiTopology K (n + 1)) X)
    (P : mo385105_ProjectionStep K n r X Z)
    (F : (Fin (n + 1) → K) →ₗ[K] (Fin r → K))
    (hF : mo385105_GoodMap P.target P.excluded F) :
    mo385105_GoodMap X Z (F.comp P.proj) := by
  classical
  obtain ⟨hsurj, hfin, htrans, havoid⟩ := hF
  have hex (p) (hp : p ∈ X) : ∃ q ∈ P.target, ∃ a : K, P.proj p.rep = a • q.rep := by
    obtain ⟨q, hq, a, ha, hpq, hgood⟩ := P.project_X p hp
    exact ⟨q, hq, a, hpq⟩
  have hzero (p : mo385105_P K (n + 1)) (q : mo385105_P K n) {a : K} (ha : a ≠ 0)
      (hpq : P.proj p.rep = a • q.rep) (hp : (F.comp P.proj) p.rep = 0) :
      F q.rep = 0 := by
    change F (P.proj p.rep) = 0 at hp
    rw [hpq, map_smul] at hp
    exact (smul_eq_zero.mp hp).resolve_left ha
  refine ⟨hsurj.comp P.projSurj, ?_, ?_, ?_⟩
  · have hU :
        (⋃ q ∈ {q ∈ P.target | F q.rep = 0}, {p ∈ X | P.proj p.rep ∈ K ∙ q.rep}).Finite :=
      hfin.biUnion fun q _ =>
        mo385105_projective_fiber_finite X hX P.center P.centerOutside P.proj P.ker_eq q.rep
          (P.projSurj q.rep)
    apply hU.subset
    intro p hp
    obtain ⟨q, hq, a, ha, hpq, _⟩ := P.project_X p hp.1
    exact Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr
      ⟨⟨hq, hzero p q ha hpq hp.2⟩, hp.1, Submodule.mem_span_singleton.mpr ⟨a, hpq.symm⟩⟩⟩
  · intro p hp hp0
    obtain ⟨q, hq, a, ha, hpq, hgood⟩ := P.project_X p hp
    have hq0 := hzero p q ha hpq hp0
    have hc := hgood (fun h => havoid q h hq0)
    have hdis : Disjoint (mo385105_tangentSubmodule X p) P.proj.ker := by
      apply disjoint_iff_inf_le.mpr
      intro v hv
      have hvker := hv.2
      rw [P.ker_eq] at hvker
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hvker
      by_cases hb0 : b = 0
      · rw [← hb, hb0, zero_smul]
        exact Submodule.zero_mem _
      · exfalso
        apply hc
        have h := (mo385105_tangentSubmodule X p).smul_mem b⁻¹ hv.1
        rwa [← hb, smul_smul, inv_mul_cancel₀ hb0, one_smul] at h
    have hmap := mo385105_tangent_push P.proj X P.target hex p q ha hpq
    have hpr : mo385105_tangentSubmodule P.target q ⊓ F.ker ≤ K ∙ P.proj p.rep := by
      intro v hv
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (htrans q hq hq0 hv)
      refine Submodule.mem_span_singleton.mpr ⟨b / a, ?_⟩
      rw [hpq, smul_smul, div_mul_cancel₀ _ ha, hb]
    rw [LinearMap.ker_comp]
    exact mo385105_tangent_lift P.proj _ _ _ hdis hmap (mo385105_mem_own_tangent X hp) hpr
  · intro p hp hzero'
    obtain ⟨q, hq, a, ha, hpq⟩ := P.project_Z p hp
    exact havoid q hq (hzero p q ha hpq hzero')

private theorem mo385105_projective_dim_lower {K : Type*} [Field K] [Infinite K] (n : ℕ) :
    letI := projectiveZariskiTopology K n
    ((n : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim (mo385105_P K n) := by
  classical
  letI := projectiveZariskiTopology K n
  let B (k : Fin (n + 1)) : Submodule K (Fin (n + 1) → K) :=
    { carrier := {x | ∀ i : Fin (n + 1), k.val < i.val → x i = 0}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb i hi
        change a i + b i = 0
        rw [ha i hi, hb i hi, add_zero]
      smul_mem' := by
        intro a b hb i hi
        change a * b i = 0
        rw [hb i hi, mul_zero] }
  let L (k : Fin (n + 1)) : Projectivization.Subspace K (Fin (n + 1) → K) :=
    Projectivization.Subspace.submodule.symm (B k)
  have hL (k) : (L k).submodule = B k := Projectivization.Subspace.submodule.apply_symm_apply _
  have hmem (k) (p : mo385105_P K n) :
      p ∈ (L k : Set (mo385105_P K n)) ↔ ∀ i : Fin (n + 1), k.val < i.val → p.rep i = 0 := by
    have hh := (L k).mem_submodule_iff p.rep_nonzero
    rw [p.mk_rep, hL] at hh
    exact hh.symm
  have hc (k) : IsClosed (L k : Set (mo385105_P K n)) := by
    have he : (L k : Set (mo385105_P K n)) =
        ⋂ i : Fin (n + 1), ⋂ _ : k.val < i.val,
          {p : mo385105_P K n | (X i : MvPolynomial (Fin (n + 1)) K).eval p.rep = 0} := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, eval_X]
      exact hmem k p
    rw [he]
    apply isClosed_iInter
    intro i
    apply isClosed_iInter
    intro _
    apply isOpen_compl_iff.mp
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨X i, ⟨1, isHomogeneous_X K i⟩, rfl⟩
  have hsingle (k : Fin (n + 1)) : (Pi.single k (1 : K) : Fin (n + 1) → K) ≠ 0 := by
    intro h
    have hh := congrFun h k
    simpa using hh
  have hk (k : Fin (n + 1)) : Pi.single k (1 : K) ∈ (L k).submodule := by
    rw [hL]
    intro i hi
    have hne : i ≠ k := fun he => (Nat.ne_of_lt hi) (congrArg Fin.val he.symm)
    simp [Pi.single_apply, hne]
  let I (k : Fin (n + 1)) : TopologicalSpace.IrreducibleCloseds (mo385105_P K n) :=
    ⟨L k, mo385105_subspace_isIrreducible (L k)
      ⟨Projectivization.mk K _ (hsingle k), ((L k).mem_submodule_iff (hsingle k)).mp (hk k)⟩, hc k⟩
  have hm : StrictMono I := by
    intro a b hab
    refine lt_of_le_of_ne ?_ ?_
    · intro p hp
      exact (hmem b p).2 fun i hi => (hmem a p).1 hp i (lt_trans hab hi)
    · intro h
      have hb : Projectivization.mk K _ (hsingle b) ∈ (I b : Set (mo385105_P K n)) :=
        ((L b).mem_submodule_iff (hsingle b)).mp (hk b)
      rw [← h] at hb
      have ha := ((L a).mem_submodule_iff (hsingle b)).mpr hb
      rw [hL] at ha
      have hh := ha b hab
      simpa using hh
  apply Order.le_krullDim_iff.mpr
  refine ⟨⟨n, I, ?_⟩, rfl⟩
  intro i
  exact hm ((Fin.castSucc_lt_succ (i := i)))

private theorem mo385105_projection_at_point {K : Type*} [Field K] {n : ℕ}
    (p : mo385105_P K n) :
    ∃ F : (Fin (n + 1) → K) →ₗ[K] (Fin n → K),
      Function.Surjective F ∧ F.ker = K ∙ p.rep := by
  let T : Submodule K (Fin (n + 1) → K) := K ∙ p.rep
  have hrank := T.mkQ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr T.mkQ_surjective, finrank_top, Submodule.ker_mkQ,
    Module.finrank_pi, Fintype.card_fin] at hrank
  have hline : Module.finrank K ↥T = 1 := finrank_span_singleton p.rep_nonzero
  have heq : Module.finrank K ((Fin (n + 1) → K) ⧸ T) = Module.finrank K (Fin n → K) := by
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  let e := LinearEquiv.ofFinrankEq (R := K) _ _ heq
  let F := e.toLinearMap.comp T.mkQ
  refine ⟨F, e.surjective.comp T.mkQ_surjective, ?_⟩
  ext v
  change e (T.mkQ v) = 0 ↔ v ∈ T
  rw [← e.map_zero, e.injective.eq_iff]
  change v ∈ T.mkQ.ker ↔ v ∈ T
  rw [Submodule.ker_mkQ]

private theorem mo385105_goodMap_base {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (X Z : Set (mo385105_P K n)) :
    letI := projectiveZariskiTopology K n
    topologicalKrullDim ↥Z < ((n : ℕ∞) : WithBot ℕ∞) →
    ∃ F : (Fin (n + 1) → K) →ₗ[K] (Fin n → K), mo385105_GoodMap X Z F := by
  classical
  letI := projectiveZariskiTopology K n
  intro hd
  have hz : Z ≠ Set.univ := by
    intro he
    subst Z
    have hh := (Homeomorph.Set.univ (mo385105_P K n)).symm.isInducing.topologicalKrullDim_le
    exact (not_lt_of_ge ((mo385105_projective_dim_lower n).trans hh)) hd
  obtain ⟨p, hp⟩ := Set.nonempty_compl.mpr hz
  obtain ⟨F, hF, hker⟩ := mo385105_projection_at_point p
  have heq (q : mo385105_P K n) (hq : F q.rep = 0) : q = p := by
    have hk : q.rep ∈ F.ker := hq
    rw [hker] at hk
    have h := (Projectivization.mk_eq_mk_iff' K _ _ q.rep_nonzero p.rep_nonzero).mpr
      (Submodule.mem_span_singleton.mp hk)
    rwa [q.mk_rep, p.mk_rep] at h
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · exact (Set.finite_singleton p).subset (fun q hq => heq q hq.2)
  · intro q hq hq0
    rw [heq q hq0, hker]
    exact inf_le_right
  · intro q hq hq0
    exact hp (heq q hq0 ▸ hq)

private def mo385105_StepExists (K : Type*) [Field K] : Prop :=
  ∀ (n r : ℕ), r ≤ n → ∀ (X Z : Set (mo385105_P K (n + 1))),
    letI := projectiveZariskiTopology K (n + 1)
    IsClosed X → IsClosed Z → topologicalKrullDim ↥X ≤ ((r : ℕ∞) : WithBot ℕ∞) →
    topologicalKrullDim ↥Z < ((r : ℕ∞) : WithBot ℕ∞) →
    Nonempty (mo385105_ProjectionStep K n r X Z)

private theorem mo385105_goodMap_from_steps {K : Type*} [Field K] [Infinite K]
    (hStep : mo385105_StepExists K) :
    ∀ (n r : ℕ), r ≤ n → ∀ (X Z : Set (mo385105_P K n)),
      letI := projectiveZariskiTopology K n
      IsClosed X → IsClosed Z → topologicalKrullDim ↥X ≤ ((r : ℕ∞) : WithBot ℕ∞) →
      topologicalKrullDim ↥Z < ((r : ℕ∞) : WithBot ℕ∞) →
      ∃ F : (Fin (n + 1) → K) →ₗ[K] (Fin r → K), mo385105_GoodMap X Z F := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hr X Z hX hZ hdX hdZ
    by_cases he : r = n
    · subst r
      exact mo385105_goodMap_base X Z hdZ
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hr' : r ≤ m := by omega
      obtain ⟨P⟩ := hStep m r hr' X Z hX hZ hdX hdZ
      obtain ⟨F, hF⟩ := ih m (Nat.lt_succ_self m) r hr' P.target P.excluded
        P.closed_target P.closed_excluded P.dim_target P.dim_excluded
      exact ⟨F.comp P.proj, mo385105_goodMap_lift hX P F hF⟩

private theorem mo385105_integral_specialization
    {K A B β : Type*} [Field K] [IsAlgClosed K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [Algebra.IsIntegral A B] [Finite β]
    (q : MvPolynomial β K →ₐ[K] B) (e : A →ₐ[K] K)
    (he : RingHom.ker (algebraMap A B) ≤ RingHom.ker e.toRingHom) :
    ∃ y : β → K, ∀ (f : MvPolynomial β K) (a : A),
      q f = algebraMap A B a → f.eval y = e a := by
  classical
  let P := RingHom.ker e.toRingHom
  letI : P.IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, hQp, hcomap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal B) (by exact he)
  let J := Q.comap q.toRingHom
  have hJ : J.IsPrime := hQp.comap _
  obtain ⟨y, hy⟩ : (MvPolynomial.zeroLocus K J).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hN := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := K) J
    rw [h, hJ.isRadical.radical] at hN
    have h1 : (1 : MvPolynomial β K) ∈ MvPolynomial.vanishingIdeal K (∅ : Set (β → K)) := by
      simp [MvPolynomial.vanishingIdeal]
    apply hJ.ne_top
    apply top_unique
    intro z _
    have hz := J.mul_mem_left z (hN ▸ h1)
    simpa only [mul_one] using hz
  refine ⟨y, ?_⟩
  intro f a hf
  have ha : a - algebraMap K A (e a) ∈ Q.comap (algebraMap A B) := by
    rw [hcomap]
    change e (a - algebraMap K A (e a)) = 0
    simp
  have hfj : f - C (e a) ∈ J := by
    change q (f - algebraMap K (MvPolynomial β K) (e a)) ∈ Q
    rw [map_sub, hf, AlgHom.commutes, IsScalarTower.algebraMap_apply K A B, ← map_sub]
    exact ha
  have hz := hy _ hfj
  change (eval y) (f - C (e a)) = 0 at hz
  rw [map_sub, eval_C] at hz
  exact sub_eq_zero.mp hz

private theorem mo385105_integral_image_zeroLocus
    {K B α β : Type*} [Field K] [IsAlgClosed K] [CommRing B]
    [Algebra K B] [Algebra (MvPolynomial α K) B] [IsScalarTower K (MvPolynomial α K) B]
    [Algebra.IsIntegral (MvPolynomial α K) B] [Finite β]
    (q : MvPolynomial β K →ₐ[K] B)
    (φ : MvPolynomial α K →ₐ[K] MvPolynomial β K)
    (hφ : ∀ f, q (φ f) = algebraMap (MvPolynomial α K) B f) :
    (fun x : β → K => fun i : α => (φ (X i)).eval x) ''
      MvPolynomial.zeroLocus K (RingHom.ker q.toRingHom) =
      MvPolynomial.zeroLocus K (RingHom.ker (algebraMap (MvPolynomial α K) B)) := by
  let F (x : β → K) (i : α) := (φ (X i)).eval x
  have heval (x : β → K) (f : MvPolynomial α K) : f.eval (F x) = (φ f).eval x := by
    change (aeval (F x)) f = ((aeval x).comp φ) f
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X, AlgHom.comp_apply]
    rfl
  change F '' _ = _
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ f hf
    have h : φ f ∈ RingHom.ker q.toRingHom := by
      change q (φ f) = 0
      rw [hφ]
      exact hf
    change f.eval (F x) = 0
    exact (heval x f).trans (hx _ h)
  · intro hy
    let e : MvPolynomial α K →ₐ[K] K := aeval y
    have hk : RingHom.ker (algebraMap (MvPolynomial α K) B) ≤ RingHom.ker e.toRingHom := by
      intro f hf
      exact hy f hf
    obtain ⟨x, hx⟩ := mo385105_integral_specialization q e hk
    refine ⟨x, ?_, ?_⟩
    · intro f hf
      change f.eval x = 0
      exact (hx f 0 (by rw [map_zero]; exact hf)).trans (map_zero e)
    · funext i
      exact (hx (φ (X i)) (X i) (hφ _)).trans (aeval_X y i)

private theorem mo385105_integral_monic_quotient {A : Type*} [CommRing A]
    (I : Ideal (Polynomial A)) (f : Polynomial A) (hf : f ∈ I) (hm : f.Monic) :
    Algebra.IsIntegral A (Polynomial A ⧸ I) := by
  let q : Polynomial A →ₐ[A] (Polynomial A ⧸ I) := Ideal.Quotient.mkₐ A I
  let x := q Polynomial.X
  have he : Polynomial.aeval x = q := by
    apply Polynomial.algHom_ext
    simp [x]
  have hx : IsIntegral A x := ⟨f, hm, by
    change Polynomial.aeval x f = 0
    rw [he]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hf⟩
  constructor
  intro b
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  change IsIntegral A (q g)
  rw [← he]
  induction g using Polynomial.induction_on' with
  | add g h hg hh => simpa only [map_add] using hg.add hh
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact isIntegral_algebraMap.mul (hx.pow n)
private def mo385105_projectiveImage {K : Type*} [Field K] {n m : ℕ}
    (F : (Fin (n + 1) → K) →ₗ[K] (Fin (m + 1) → K))
    (X : Set (mo385105_P K n)) : Set (mo385105_P K m) :=
  {q | ∃ p ∈ X, ∃ a : K, a ≠ 0 ∧ F p.rep = a • q.rep}

private theorem mo385105_projectiveImage_closed_of_integral
    {K B : Type*} [Field K] [IsAlgClosed K] [CommRing B] {n m : ℕ}
    [Algebra K B] [Algebra (MvPolynomial (Fin (m + 1)) K) B]
    [IsScalarTower K (MvPolynomial (Fin (m + 1)) K) B]
    [Algebra.IsIntegral (MvPolynomial (Fin (m + 1)) K) B]
    (F : (Fin (n + 1) → K) →ₗ[K] (Fin (m + 1) → K))
    (X : Set (mo385105_P K n))
    (hX : @IsClosed _ (projectiveZariskiTopology K n) X)
    (q : MvPolynomial (Fin (n + 1)) K →ₐ[K] B)
    (hq : RingHom.ker q.toRingHom = vanishingIdeal K (mo385105_cone X))
    (hφ : ∀ f, q (mo385105_pullLinear F f) = algebraMap (MvPolynomial (Fin (m + 1)) K) B f) :
    @IsClosed _ (projectiveZariskiTopology K m) (mo385105_projectiveImage F X) := by
  let J := RingHom.ker (algebraMap (MvPolynomial (Fin (m + 1)) K) B)
  have heq : F '' mo385105_cone X = zeroLocus K J := by
    have hh := mo385105_integral_image_zeroLocus q (mo385105_pullLinear F) hφ
    rw [hq, mo385105_cone_zeroLocus X hX] at hh
    have hfun : (fun x i => (mo385105_pullLinear F (MvPolynomial.X i)).eval x) = (F : _ → _) := by
      funext x i
      rw [mo385105_pullLinear_eval, eval_X]
    rw [hfun] at hh
    exact hh
  have hscale : ∀ y ∈ zeroLocus K J, ∀ a : K, a • y ∈ zeroLocus K J := by
    rw [← heq]
    rintro y ⟨x, ⟨p, hp, b, rfl⟩, rfl⟩ a
    refine ⟨(a*b) • p.rep, ⟨p,hp,a*b,rfl⟩, ?_⟩
    rw [← smul_smul, map_smul]
  have hset : mo385105_projectiveImage F X = {p : mo385105_P K m | p.rep ∈ zeroLocus K J} := by
    rw [← heq]
    ext y
    constructor
    · rintro ⟨p, hp, a, ha, h⟩
      refine ⟨a⁻¹ • p.rep, ⟨p,hp,a⁻¹,rfl⟩, ?_⟩
      rw [map_smul, h, smul_smul, inv_mul_cancel₀ ha, one_smul]
    · rintro ⟨x, ⟨p, hp, a, rfl⟩, h⟩
      rw [map_smul] at h
      have ha : a ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at h
        exact y.rep_nonzero h.symm
      refine ⟨p,hp,a⁻¹, inv_ne_zero ha, ?_⟩
      rw [← h, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [hset]
  exact mo385105_projective_zeroLocus_closed J hscale


open TopologicalSpace

private theorem mo385105_finite_closed_union {A : Type*} [TopologicalSpace A]
    {S : Set (Set A)} (hS : S.Finite) (hc : ∀ s ∈ S, IsClosed s) :
    IsClosed (⋃₀ S) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simpa
  | @insert s S hs hfin ih =>
    rw [Set.sUnion_insert]
    exact (hc s (Set.mem_insert s S)).union
      (ih fun t ht => hc t (Set.mem_insert_of_mem s ht))

private theorem mo385105_irred_finite_cover {A : Type*} [TopologicalSpace A]
    {T : Set A} (hT : IsIrreducible T) {S : Set (Set A)} (hS : S.Finite)
    (hc : ∀ s ∈ S, IsClosed s) (hcov : T ⊆ ⋃₀ S) :
    ∃ s ∈ S, T ⊆ s := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hT.nonempty
    simpa using hcov hx
  | @insert s S hs hfin ih =>
    rw [Set.sUnion_insert] at hcov
    by_cases h : T ⊆ s
    · exact ⟨s, Set.mem_insert s S, h⟩
    · have hCS : IsClosed (⋃₀ S) := mo385105_finite_closed_union hfin
        (fun t ht => hc t (Set.mem_insert_of_mem s ht))
      have hsub : T ⊆ ⋃₀ S := by
        by_contra hn
        obtain ⟨x, hx, hxs⟩ := Set.not_subset.mp h
        obtain ⟨y, hy, hyS⟩ := Set.not_subset.mp hn
        obtain ⟨z, hz, hzs, hzS⟩ := hT.2 sᶜ (⋃₀ S)ᶜ
          (hc s (Set.mem_insert s S)).isOpen_compl hCS.isOpen_compl
          ⟨x, hx, hxs⟩ ⟨y, hy, hyS⟩
        exact (hcov hz).elim hzs hzS
      obtain ⟨t, ht, h⟩ := ih (fun t ht => hc t (Set.mem_insert_of_mem s ht)) hsub
      exact ⟨t, Set.mem_insert_of_mem s ht, h⟩

private theorem mo385105_closedMap_lift_irred {A B : Type*}
    [TopologicalSpace A] [NoetherianSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) (hcl : IsClosedMap f)
    (T : IrreducibleCloseds B) {U : Set A} (hU : IsClosed U)
    (hle : (T : Set B) ⊆ f '' U) :
    ∃ S : IrreducibleCloseds A, (S : Set A) ⊆ U ∧ f '' (S : Set A) = (T : Set B) := by
  classical
  let V := U ∩ f ⁻¹' (T : Set B)
  have hcV : IsClosed V := hU.inter (T.isClosed.preimage hf)
  letI : NoetherianSpace V := NoetherianSpace.set V
  let g : V → A := Subtype.val
  let F (C : Set V) := (f ∘ g) '' C
  have hclosed C (hC : C ∈ irreducibleComponents V) : IsClosed (F C) := by
    change IsClosed ((fun x => f (g x)) '' C)
    rw [← Set.image_image]
    exact hcl _ (hcV.isClosedMap_subtype_val _ (isClosed_of_mem_irreducibleComponents C hC))
  have hcover : (T : Set B) ⊆ ⋃₀ (F '' irreducibleComponents V) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := hle hb
    let x : V := ⟨a, ha, hb⟩
    have hx : x ∈ ⋃₀ irreducibleComponents V := by rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
    exact Set.mem_sUnion.mpr ⟨F C, ⟨C, hC, rfl⟩, ⟨x, hxC, rfl⟩⟩
  obtain ⟨_, ⟨C, hC, rfl⟩, hTC⟩ := mo385105_irred_finite_cover T.isIrreducible
    (NoetherianSpace.finite_irreducibleComponents.image F)
    (by rintro _ ⟨C, hC, rfl⟩; exact hclosed C hC) hcover
  have hir : IsIrreducible C := hC.1
  let S : IrreducibleCloseds A :=
    ⟨g '' C, hir.image _ continuous_subtype_val.continuousOn,
      hcV.isClosedMap_subtype_val _ (isClosed_of_mem_irreducibleComponents C hC)⟩
  refine ⟨S, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact a.2.1
  · change f '' (g '' C) = _
    rw [Set.image_image]
    exact Set.Subset.antisymm (by rintro _ ⟨a, ha, rfl⟩; exact a.2.2) hTC

private theorem mo385105_closedMap_lift_series {A B : Type*}
    [TopologicalSpace A] [NoetherianSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) (hcl : IsClosedMap f)
    (p : LTSeries (IrreducibleCloseds B)) (hr : (p.last : Set B) ⊆ Set.range f) :
    ∃ q : LTSeries (IrreducibleCloseds A), q.length = p.length := by
  have lift (p : LTSeries (IrreducibleCloseds B)) (S : IrreducibleCloseds A)
      (hS : f '' (S : Set A) = (p.last : Set B)) :
      ∃ q : LTSeries (IrreducibleCloseds A), q.length = p.length ∧
        f '' (q.head : Set A) = (p.head : Set B) := by
    induction p using RelSeries.inductionOn generalizing S with
    | singleton T =>
      exact ⟨RelSeries.singleton _ S, rfl, hS⟩
    | cons p T hT ih =>
      rw [RelSeries.last_cons] at hS
      obtain ⟨q, hq, hqim⟩ := ih S hS
      have hle : (T : Set B) ⊆ f '' (q.head : Set A) := by
        rw [hqim]
        exact (show T < p.head from hT).le
      obtain ⟨R, hR, hRim⟩ := mo385105_closedMap_lift_irred hf hcl T q.head.isClosed hle
      have hlt : R < q.head := by
        refine lt_of_le_of_ne hR ?_
        intro he
        exact (ne_of_lt (show T < p.head from hT))
          (IrreducibleCloseds.ext (hRim.symm.trans ((congrArg (fun R : IrreducibleCloseds A =>
            f '' (R : Set A)) he).trans hqim)))
      exact ⟨q.cons R hlt, by simp only [RelSeries.cons_length, hq],
        by simpa only [RelSeries.head_cons] using hRim⟩
  obtain ⟨S, -, hS⟩ := mo385105_closedMap_lift_irred hf hcl p.last isClosed_univ
    (by rw [Set.image_univ]; exact hr)
  obtain ⟨q, hq, -⟩ := lift p S hS
  exact ⟨q, hq⟩


private theorem mo385105_closedMap_dim_le {A B : Type*}
    [TopologicalSpace A] [NoetherianSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) (hcl : IsClosedMap f) (hs : Function.Surjective f)
    (r : ℕ) (hr : ((r : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim B) :
    ((r : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim A := by
  obtain ⟨p, hp⟩ : ∃ p : LTSeries (IrreducibleCloseds B), p.length = r :=
    Order.le_krullDim_iff.mp hr
  obtain ⟨q, hq⟩ := mo385105_closedMap_lift_series hf hcl p
    (by rw [hs.range_eq]; exact Set.subset_univ _)
  exact Order.le_krullDim_iff.mpr ⟨q, hq.trans hp⟩
private theorem mo385105_projective_irred {K : Type*} [Field K] [Infinite K] (n : ℕ) :
    @IsIrreducible _ (projectiveZariskiTopology K n) (Set.univ : Set (mo385105_P K n)) := by
  let L : Projectivization.Subspace K (Fin (n + 1) → K) :=
    Projectivization.Subspace.submodule.symm ⊤
  have hL : L.submodule = ⊤ := Projectivization.Subspace.submodule.apply_symm_apply _
  have he : (L : Set (mo385105_P K n)) = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true]
    rw [← p.mk_rep]
    exact (L.mem_submodule_iff p.rep_nonzero).1 (by simp [hL])
  have hx : (fun _ : Fin (n + 1) => (1 : K)) ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 0)
  rw [← he]
  exact mo385105_subspace_isIrreducible L ⟨Projectivization.mk K _ hx, by rw [he]; trivial⟩

private theorem mo385105_not_univ_of_dim_lt {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (Z : Set (mo385105_P K n)) :
    letI := projectiveZariskiTopology K n
    topologicalKrullDim ↥Z < ((n : ℕ∞) : WithBot ℕ∞) → Z ≠ Set.univ := by
  letI := projectiveZariskiTopology K n
  intro hd he
  subst Z
  have h := (Homeomorph.Set.univ (mo385105_P K n)).symm.isInducing.topologicalKrullDim_le
  exact (not_lt_of_ge ((mo385105_projective_dim_lower n).trans h)) hd

private theorem mo385105_component_proper_tangent {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {X : Set (mo385105_P K n)} :
    letI := projectiveZariskiTopology K n
    IsClosed X → X ≠ Set.univ → ∀ C ∈ irreducibleComponents ↥X,
      ∃ p : ↥X, p ∈ C ∧ projectiveTangentSpace X p.1 ≠ Set.univ := by
  classical
  letI := projectiveZariskiTopology K n
  letI : NoetherianSpace (mo385105_P K n) := mo385105_noetherian n
  letI : NoetherianSpace ↥X := NoetherianSpace.set X
  intro hX hn C hC
  let S := irreducibleComponents ↥X \ {C}
  have hS : S.Finite := NoetherianSpace.finite_irreducibleComponents.sdiff
  have hclosedS : IsClosed (⋃₀ S) :=
    mo385105_finite_closed_union hS fun s hs => isClosed_of_mem_irreducibleComponents _ hs.1
  have hnot : ¬ C ⊆ ⋃₀ S := by
    intro h
    obtain ⟨D, hD, hCD⟩ := mo385105_irred_finite_cover hC.1 hS
      (fun s hs => isClosed_of_mem_irreducibleComponents _ hs.1) h
    exact hD.2 (le_antisymm (hC.2 hD.1.1 hCD) hCD)
  let Y : Set (mo385105_P K n) := Subtype.val '' C
  let D : Set (mo385105_P K n) := Subtype.val '' (⋃₀ S)
  have hcY : IsClosed Y := hX.isClosedMap_subtype_val _ (isClosed_of_mem_irreducibleComponents _ hC)
  have hcD : IsClosed D := hX.isClosedMap_subtype_val _ hclosedS
  have hirY : IsIrreducible Y := hC.1.image _ continuous_subtype_val.continuousOn
  obtain ⟨c, hc⟩ := Set.nonempty_compl.mpr hn
  have hcY' : c ∉ Y := by rintro ⟨x, hx, rfl⟩; exact hc x.2
  obtain ⟨q, hqY, f, d, i, hf, hfY, hdf⟩ :=
    mo385105_proper_tangent_somewhere Y hcY hirY.nonempty hcY'
  have hopen : IsOpen {p : mo385105_P K n | (pderiv i f).eval p.rep ≠ 0} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨pderiv i f, ⟨d - 1, hf.pderiv⟩, rfl⟩
  have hne : (Y ∩ Dᶜ).Nonempty := by
    obtain ⟨p, hpC, hpD⟩ := Set.not_subset.mp hnot
    refine ⟨p.1, ⟨p, hpC, rfl⟩, ?_⟩
    rintro ⟨q, hq, he⟩
    exact hpD (Subtype.ext he ▸ hq)
  obtain ⟨p, ⟨x, hx, rfl⟩, hpD, hdp⟩ :=
    hirY.2 Dᶜ _ hcD.isOpen_compl hopen hne ⟨q, hqY, hdf⟩
  obtain ⟨g, e, hg, hgx, hgD⟩ := mo385105_closed_separates hcD hpD
  have hfg : ∀ p ∈ X, (f * g).eval p.rep = 0 := by
    intro p hp
    let a : ↥X := ⟨p, hp⟩
    have ha : a ∈ ⋃₀ irreducibleComponents ↥X := by rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨E, hE, haE⟩ := Set.mem_sUnion.mp ha
    rw [map_mul]
    by_cases h : E = C
    · exact mul_eq_zero.mpr (Or.inl (hfY p ⟨a, h ▸ haE, rfl⟩))
    · exact mul_eq_zero.mpr (Or.inr (hgD p ⟨a, Set.mem_sUnion.mpr ⟨E, ⟨hE, h⟩, haE⟩, rfl⟩))
  let v : Fin (n + 1) → K := Pi.single i 1
  have hv : v ≠ 0 := by
    intro he
    have h := congrFun he i
    simpa [v] using h
  have hnT : v ∉ mo385105_tangentSubmodule X x.1 := by
    intro ht
    have h := ht (f * g) ⟨⟨d + e, hf.mul hg⟩, hfg⟩
    have h0 : (pderiv i (f * g)).eval x.1.rep = 0 := by
      simpa [v, Pi.single_apply, mul_ite, eq_comm] using h
    rw [pderiv_mul, map_add, map_mul, map_mul, hfY _ ⟨x, hx, rfl⟩, zero_mul,
      add_zero] at h0
    exact (mul_ne_zero hdp hgx) h0
  refine ⟨x, hx, ?_⟩
  intro he
  let q := Projectivization.mk K v hv
  have hq : q.rep ∈ mo385105_tangentSubmodule X x.1 := by
    change q ∈ projectiveTangentSpace X x.1
    rw [he]
    trivial
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff' K _ _ hv q.rep_nonzero).mp q.mk_rep.symm
  exact hnT (ha ▸ (mo385105_tangentSubmodule X x.1).smul_mem a hq)

private theorem mo385105_choose_center {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {X Z : Set (mo385105_P K n)} :
    letI := projectiveZariskiTopology K n
    IsClosed X → IsClosed Z → X ≠ Set.univ → Z ≠ Set.univ →
    ∃ c ∉ X, c ∉ Z ∧ ∀ C ∈ irreducibleComponents ↥X,
      ∃ p : ↥X, p ∈ C ∧ c.rep ∉ mo385105_tangentSubmodule X p.1 := by
  classical
  letI := projectiveZariskiTopology K n
  letI : NoetherianSpace (mo385105_P K n) := mo385105_noetherian n
  letI : NoetherianSpace ↥X := NoetherianSpace.set X
  intro hX hZ hnX hnZ
  let I := {C // C ∈ irreducibleComponents ↥X}
  have hpt (C : I) := mo385105_component_proper_tangent hX hnX C.1 C.2
  choose p hp hprop using hpt
  let S := insert X (insert Z (Set.range fun C : I => projectiveTangentSpace X (p C).1))
  letI : Finite I := NoetherianSpace.finite_irreducibleComponents.to_subtype
  have hS : S.Finite := ((Set.finite_range _).insert _).insert _
  have hclosed : ∀ U ∈ S, IsClosed U := by
    intro U hU
    rcases hU with (rfl | rfl | ⟨C, rfl⟩)
    · exact hX
    · exact hZ
    · exact mo385105_projective_tangent_closed X (p C).1
  have hproper : ∀ U ∈ S, U ≠ Set.univ := by
    intro U hU
    rcases hU with (rfl | rfl | ⟨C, rfl⟩)
    · exact hnX
    · exact hnZ
    · exact hprop C
  have hne : (⋃₀ S) ≠ Set.univ := by
    intro he
    obtain ⟨U, hU, hle⟩ := mo385105_irred_finite_cover (mo385105_projective_irred n)
      hS hclosed (by rw [he])
    exact hproper U hU (Set.eq_univ_of_univ_subset hle)
  obtain ⟨c, hc⟩ := Set.nonempty_compl.mpr hne
  refine ⟨c, ?_, ?_, ?_⟩
  · exact fun h => hc (Set.mem_sUnion.mpr ⟨X, Or.inl rfl, h⟩)
  · exact fun h => hc (Set.mem_sUnion.mpr ⟨Z, Or.inr (Or.inl rfl), h⟩)
  · intro C hC
    refine ⟨p ⟨C, hC⟩, hp ⟨C, hC⟩, ?_⟩
    intro h
    exact hc (Set.mem_sUnion.mpr ⟨_, Or.inr (Or.inr ⟨⟨C, hC⟩, rfl⟩), h⟩)
private theorem mo385105_finSucc_coeff {K : Type*} [Field K] {N d : ℕ}
    (f : MvPolynomial (Fin (N + 1)) K) (hf : f.IsHomogeneous d)
    (hval : f.eval (Pi.single 0 1) = 1) :
    ((finSuccEquiv K N) f).Monic := by
  classical
  let e := finSuccEquiv K N
  let z : Fin (N + 1) → K := Pi.single 0 1
  have hm (m : Fin (N + 1) →₀ ℕ) (a : K) :
      e (monomial m a) =
        Polynomial.C (C a * ∏ i : Fin N, (MvPolynomial.X i)^m i.succ) *
          Polynomial.X^(m 0) := by
    have he : e (C a) = Polynomial.C (C a) := by
      change finSuccEquiv K N (C a) = _
      rw [finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply]
    have htail : e (∏ i : Fin N, (MvPolynomial.X i.succ) ^ m i.succ) =
        Polynomial.C (∏ i : Fin N, (MvPolynomial.X i) ^ m i.succ) := by
      rw [map_prod, map_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [map_pow, map_pow]
      exact congrArg (fun p : Polynomial (MvPolynomial (Fin N) K) => p ^ m i.succ)
        finSuccEquiv_X_succ
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ, map_mul, map_mul,
      map_pow, htail, he, show e (MvPolynomial.X 0) = Polynomial.X from finSuccEquiv_X_zero,
      map_mul]
    ac_rfl
  have hw (m : Fin (N + 1) →₀ ℕ) (hm : m ∈ f.support) :
      m 0 + (∑ i : Fin N, m i.succ) = d := by
    have h := hf (mem_support_iff.mp hm)
    simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum_fintype,
      Fin.sum_univ_succ] using h
  have hcoef (k : ℕ) : (e f).coeff k =
      ∑ m ∈ f.support,
        (C (coeff m f) * ∏ i : Fin N, (MvPolynomial.X i)^m i.succ) *
          if k = m 0 then 1 else 0 := by
    conv_lhs => rw [f.as_sum, map_sum]
    simp only [hm]
    rw [Polynomial.finset_sum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoef]
    apply Finset.sum_eq_zero
    intro m hms
    have hne : k ≠ m 0 := by have := hw m hms; omega
    rw [if_neg hne, mul_zero]
  · have hterm (m : Fin (N + 1) →₀ ℕ) (hms : m ∈ f.support) :
        (C (coeff m f) * ∏ i : Fin N, (MvPolynomial.X i)^m i.succ) *
          (if d = m 0 then 1 else 0) = C ((monomial m (coeff m f)).eval z) := by
      have hev : (monomial m (coeff m f)).eval z =
          coeff m f * ∏ i : Fin N, (0 : K)^m i.succ := by
        rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_succ]
        simp [z, Pi.single_apply, Fin.succ_ne_zero]
      by_cases h : d = m 0
      · have hall (i : Fin N) : m i.succ = 0 := by
          have hsum : ∑ j : Fin N, m j.succ = 0 := by have := hw m hms; omega
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hsum i (Finset.mem_univ _)
        simp [h, hev, hall]
      · have he : ∃ i : Fin N, m i.succ ≠ 0 := by
          by_contra! hh
          have := hw m hms
          simp [hh] at this
          exact h this.symm
        obtain ⟨i, hi⟩ := he
        have hprod : ∏ j : Fin N, (0 : K)^m j.succ = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
        simp [h, hev, hprod]
    rw [hcoef]
    calc
      _ = ∑ m ∈ f.support, C ((monomial m (coeff m f)).eval z) :=
        Finset.sum_congr rfl hterm
      _ = C (f.eval z) := by rw [← map_sum, ← map_sum, ← f.as_sum]
      _ = 1 := by rw [show f.eval z = 1 from hval, map_one]

private theorem mo385105_projection_coordinates {K : Type*} [Field K] {N : ℕ}
    (c : mo385105_P K N)
    (F : (Fin (N + 1) → K) →ₗ[K] (Fin N → K))
    (hF : Function.Surjective F) (hk : F.ker = K ∙ c.rep) :
    ∃ E : (Fin (N + 1) → K) ≃ₗ[K] (Fin (N + 1) → K),
      E (Pi.single 0 1) = c.rep ∧ ∀ x j, F (E x) j = x j.succ := by
  classical
  have hc : ∃ i, c.rep i ≠ 0 := by
    by_contra! h
    exact c.rep_nonzero (funext h)
  obtain ⟨i, hi⟩ := hc
  let G : (Fin (N + 1) → K) →ₗ[K] (Fin (N + 1) → K) :=
    LinearMap.pi (Fin.cases ((c.rep i)⁻¹ • LinearMap.proj i)
      (fun j => (LinearMap.proj j).comp F))
  have h0 (x) : G x 0 = (c.rep i)⁻¹ * x i := rfl
  have hn (x) (j : Fin N) : G x j.succ = F x j := rfl
  have hcF : F c.rep = 0 := by
    rw [← LinearMap.mem_ker, hk]
    exact Submodule.mem_span_singleton_self _
  have hinj : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    change G x = 0 at hx
    have hxF : x ∈ F.ker := by
      change F x = 0
      ext j
      exact (hn x j).symm.trans (congrFun hx j.succ)
    rw [hk] at hxF
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxF
    have hz := congrFun hx (0 : Fin (N + 1))
    rw [h0] at hz
    change (c.rep i)⁻¹ * (a * c.rep i) = 0 at hz
    have ha := ((mul_eq_zero.mp hz).resolve_left (inv_ne_zero hi))
    have h := (mul_eq_zero.mp ha).resolve_right hi
    rw [h, zero_smul]
  let e := LinearEquiv.ofBijective G ⟨hinj, G.surjective_of_injective hinj⟩
  refine ⟨e.symm, ?_, ?_⟩
  · apply e.injective
    rw [e.apply_symm_apply]
    change Pi.single (0 : Fin (N + 1)) (1 : K) = G c.rep
    ext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [h0, hi]
    · simp [hn, hcF, Pi.single_apply, Fin.succ_ne_zero]
  · intro x j
    have h := congrFun (e.apply_symm_apply x) j.succ
    change G (e.symm x) j.succ = x j.succ at h
    rwa [hn] at h

private theorem mo385105_finSucc_pull_projection {K : Type*} [Field K] [Infinite K] {N : ℕ}
    (E : (Fin (N + 1) → K) →ₗ[K] (Fin (N + 1) → K))
    (F : (Fin (N + 1) → K) →ₗ[K] (Fin N → K))
    (htail : ∀ x j, F (E x) j = x j.succ)
    (f : MvPolynomial (Fin N) K) :
    finSuccEquiv K N (mo385105_pullLinear E (mo385105_pullLinear F f)) = Polynomial.C f := by
  have hrename : mo385105_pullLinear E (mo385105_pullLinear F f) = rename Fin.succ f := by
    apply MvPolynomial.funext
    intro x
    rw [mo385105_pullLinear_eval, mo385105_pullLinear_eval, eval_rename]
    exact congrArg (fun y => f.eval y) (funext (htail x))
  rw [hrename]
  clear hrename
  induction f using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, rename_X]
    rw [hf, finSuccEquiv_X_succ]

set_option maxHeartbeats 1000000 in
private theorem mo385105_projection_closed {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {X : Set (mo385105_P K (n + 1))}
    (hX : @IsClosed _ (projectiveZariskiTopology K (n + 1)) X)
    (c : mo385105_P K (n + 1)) (hc : c ∉ X)
    (F : (Fin (n + 1 + 1) → K) →ₗ[K] (Fin (n + 1) → K))
    (hF : Function.Surjective F) (hk : F.ker = K ∙ c.rep) :
    @IsClosed _ (projectiveZariskiTopology K n) (mo385105_projectiveImage F X) := by
  classical
  obtain ⟨E, hE, htail⟩ := mo385105_projection_coordinates c F hF hk
  let A := MvPolynomial (Fin (n + 1)) K
  let M := MvPolynomial (Fin (n + 1 + 1)) K
  let e := finSuccEquiv K (n + 1)
  let T : M →ₐ[K] Polynomial A := e.toAlgHom.comp (mo385105_pullLinear E.toLinearMap)
  let U : Polynomial A →ₐ[K] M :=
    (mo385105_pullLinear E.symm.toLinearMap).comp e.symm.toAlgHom
  have hUT (f : M) (x : Fin (n + 1 + 1) → K) : (U (T f)).eval x = f.eval x := by
    change (mo385105_pullLinear E.symm.toLinearMap (e.symm (e
      (mo385105_pullLinear E.toLinearMap f)))).eval x = _
    rw [e.symm_apply_apply, mo385105_pullLinear_eval, mo385105_pullLinear_eval]
    exact congrArg (fun y => f.eval y) (E.apply_symm_apply x)
  let J := vanishingIdeal K (mo385105_cone X)
  let I : Ideal (Polynomial A) := J.comap U.toRingHom
  obtain ⟨f, d, hf, hfc, hfX⟩ := mo385105_closed_separates hX hc
  let g := C (f.eval c.rep)⁻¹ * f
  have hg : g.IsHomogeneous d := by simpa [g] using (isHomogeneous_C _ (f.eval c.rep)⁻¹).mul hf
  have hval : (mo385105_pullLinear E.toLinearMap g).eval (Pi.single 0 1) = 1 := by
    rw [mo385105_pullLinear_eval]
    change g.eval (E (Pi.single 0 1)) = 1
    rw [hE]
    simp [g, hfc]
  have hgI : T g ∈ I := by
    change U (T g) ∈ J
    rintro x ⟨p, hp, a, rfl⟩
    change (U (T g)).eval (a • p.rep) = 0
    rw [hUT, mo385105_homogeneous_eval_smul _ _ _ hg]
    simp [g, hfX p hp]
  have hm : (T g).Monic :=
    mo385105_finSucc_coeff _ (mo385105_pullLinear_homogeneous _ hg) hval
  let B := Polynomial A ⧸ I
  letI : Algebra.IsIntegral A B := mo385105_integral_monic_quotient I (T g) hgI hm
  let q : M →ₐ[K] B := (Ideal.Quotient.mkₐ K I).comp T
  have hq : RingHom.ker q.toRingHom = J := by
    ext f
    change Ideal.Quotient.mk I (T f) = 0 ↔ f ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change U (T f) ∈ J ↔ f ∈ J
    change (∀ x ∈ mo385105_cone X, (U (T f)).eval x = 0) ↔ _
    simp only [hUT]
    rfl
  have hφ (f : A) : q (mo385105_pullLinear F f) = algebraMap A B f := by
    change Ideal.Quotient.mk I (T (mo385105_pullLinear F f)) =
      Ideal.Quotient.mk I (Polynomial.C f)
    exact congrArg (Ideal.Quotient.mk I) (mo385105_finSucc_pull_projection E.toLinearMap F htail f)
  exact mo385105_projectiveImage_closed_of_integral (K := K) (B := B)
    (n := n + 1) (m := n) F X hX q hq hφ

private theorem mo385105_subset_inclusion {A : Type*} [TopologicalSpace A] {B X : Set A}
    (hB : IsClosed B) (hBX : B ⊆ X) :
    ∃ e : B → X, Function.Injective e ∧ Continuous e ∧ IsClosedMap e ∧
      Set.range e = Subtype.val ⁻¹' B := by
  let e (x : B) : X := ⟨x.1, hBX x.2⟩
  have he (S : Set B) : e '' S = Subtype.val ⁻¹' (Subtype.val '' S : Set A) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, he⟩
      exact ⟨y, hy, Subtype.ext he⟩
  refine ⟨e, fun a b hab => Subtype.ext (congrArg (fun x : X => x.1) hab),
    continuous_subtype_val.subtype_mk _, ?_, ?_⟩
  · intro S hS
    rw [he]
    exact (hB.isClosedMap_subtype_val _ hS).preimage continuous_subtype_val
  · rw [← Set.image_univ, he, Set.image_univ, Subtype.range_coe]

private theorem mo385105_dim_lt_of_omits_components {A : Type*} [TopologicalSpace A]
    {B X : Set A} (hB : IsClosed B) (hBX : B ⊆ X) (r : ℕ)
    (hd : topologicalKrullDim ↥X ≤ ((r : ℕ∞) : WithBot ℕ∞))
    (homit : ∀ C ∈ irreducibleComponents ↥X, ∃ p : ↥X, p ∈ C ∧ p.1 ∉ B) :
    topologicalKrullDim ↥B < ((r : ℕ∞) : WithBot ℕ∞) := by
  by_contra! h
  obtain ⟨p, hp⟩ : ∃ p : LTSeries (IrreducibleCloseds ↥B), p.length = r :=
    Order.le_krullDim_iff.mp h
  obtain ⟨e, hei, hec, hecl, her⟩ := mo385105_subset_inclusion hB hBX
  let F (S : IrreducibleCloseds ↥B) : IrreducibleCloseds ↥X :=
    ⟨e '' (S : Set ↥B), S.isIrreducible.image _ hec.continuousOn, hecl _ S.isClosed⟩
  have hF : StrictMono F := by
    intro S T h
    refine lt_of_le_of_ne (Set.image_mono h.le) ?_
    intro he
    apply (ne_of_lt h)
    apply IrreducibleCloseds.ext
    have hh := congrArg (fun S : IrreducibleCloseds ↥X => (S : Set ↥X)) he
    ext x
    change x ∈ (S : Set ↥B) ↔ x ∈ (T : Set ↥B)
    constructor
    · exact fun hx => h.le hx
    · intro hx
      have hy : e x ∈ (F S : Set ↥X) := hh.symm ▸ (show e x ∈ (F T : Set ↥X) from ⟨x, hx, rfl⟩)
      obtain ⟨y, hy, hxy⟩ := hy
      exact hei hxy ▸ hy
  let q := p.map F hF
  obtain ⟨C, hC, hqC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (q.last : Set ↥X) q.last.isIrreducible
  let T : IrreducibleCloseds ↥X := ⟨C, hC.1, isClosed_of_mem_irreducibleComponents _ hC⟩
  have hlt : q.last < T := by
    refine lt_of_le_of_ne hqC ?_
    intro he
    obtain ⟨x, hx, hxB⟩ := homit C hC
    have hxq : x ∈ (q.last : Set ↥X) := he.symm ▸ (show x ∈ (T : Set ↥X) from hx)
    apply hxB
    change x ∈ Subtype.val ⁻¹' B
    rw [← her]
    change x ∈ e '' (p.last : Set ↥B) at hxq
    exact Set.image_subset_range _ _ hxq
  have hlength : (q.snoc T hlt).length = r + 1 := by
    rw [RelSeries.snoc_length]
    change p.length + 1 = r + 1
    rw [hp]
  have hbig : (((r + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X :=
    Order.le_krullDim_iff.mpr ⟨q.snoc T hlt, hlength⟩
  have hh := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp (hbig.trans hd))
  omega

private theorem mo385105_union_dim_lt {A : Type*} [TopologicalSpace A] [NoetherianSpace A]
    {B Z : Set A} (hB : IsClosed B) (hZ : IsClosed Z) (r : ℕ)
    (hdB : topologicalKrullDim ↥B < ((r : ℕ∞) : WithBot ℕ∞))
    (hdZ : topologicalKrullDim ↥Z < ((r : ℕ∞) : WithBot ℕ∞)) :
    topologicalKrullDim ↥(B ∪ Z) < ((r : ℕ∞) : WithBot ℕ∞) := by
  classical
  by_contra! h
  let Y := B ∪ Z
  obtain ⟨p, hp⟩ : ∃ p : LTSeries (IrreducibleCloseds ↥Y), p.length = r :=
    Order.le_krullDim_iff.mp h
  let S : Set (Set ↥Y) := {Subtype.val ⁻¹' B, Subtype.val ⁻¹' Z}
  have hS : S.Finite := (Set.finite_singleton _).insert _
  have hcl : ∀ H ∈ S, IsClosed H := by
    intro H hH
    rcases hH with (rfl | rfl)
    · exact hB.preimage continuous_subtype_val
    · exact hZ.preimage continuous_subtype_val
  have hsub : (p.last : Set ↥Y) ⊆ ⋃₀ S := by
    intro x hx
    rcases x.2 with hx | hx
    · exact Set.mem_sUnion.mpr ⟨_, Or.inl rfl, hx⟩
    · exact Set.mem_sUnion.mpr ⟨_, Or.inr rfl, hx⟩
  obtain ⟨H, hH, hpH⟩ := mo385105_irred_finite_cover p.last.isIrreducible hS hcl hsub
  have hbad (T : Set A) (hT : IsClosed T) (hle : T ⊆ Y)
      (hpT : (p.last : Set ↥Y) ⊆ Subtype.val ⁻¹' T) :
      ((r : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥T := by
    haveI : NoetherianSpace ↥T := NoetherianSpace.set T
    obtain ⟨e, -, hec, hecl, her⟩ := mo385105_subset_inclusion hT hle
    obtain ⟨q, hq⟩ := mo385105_closedMap_lift_series hec hecl p (her.symm ▸ hpT)
    exact Order.le_krullDim_iff.mpr ⟨q, hq.trans hp⟩
  rcases hH with (rfl | rfl)
  · exact (not_le_of_gt hdB) (hbad B hB Set.subset_union_left hpH)
  · exact (not_le_of_gt hdZ) (hbad Z hZ Set.subset_union_right hpH)

private theorem mo385105_projectiveImage_dimension {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {X : Set (mo385105_P K (n + 1))}
    (hX : @IsClosed _ (projectiveZariskiTopology K (n + 1)) X)
    (c : mo385105_P K (n + 1)) (hc : c ∉ X)
    (F : (Fin (n + 1 + 1) → K) →ₗ[K] (Fin (n + 1) → K))
    (hF : Function.Surjective F) (hk : F.ker = K ∙ c.rep) :
    letI := projectiveZariskiTopology K (n + 1)
    letI := projectiveZariskiTopology K n
    topologicalKrullDim ↥(mo385105_projectiveImage F X) ≤ topologicalKrullDim ↥X := by
  classical
  letI := projectiveZariskiTopology K (n + 1)
  letI := projectiveZariskiTopology K n
  letI : NoetherianSpace (mo385105_P K (n + 1)) := mo385105_noetherian (n + 1)
  letI : NoetherianSpace ↥X := NoetherianSpace.set X
  have hne (p : ↥X) : F p.1.rep ≠ 0 := by
    intro h
    have hm : p.1.rep ∈ F.ker := h
    rw [hk] at hm
    have he := (Projectivization.mk_eq_mk_iff' K _ _ p.1.rep_nonzero c.rep_nonzero).mpr
      (Submodule.mem_span_singleton.mp hm)
    rw [p.1.mk_rep, c.mk_rep] at he
    exact hc (he ▸ p.2)
  let g (p : ↥X) : mo385105_P K n := Projectivization.mk K (F p.1.rep) (hne p)
  have he (p : ↥X) (q : mo385105_P K n) : g p = q ↔
      ∃ a : K, a ≠ 0 ∧ F p.1.rep = a • q.rep := by
    have h := Projectivization.mk_eq_mk_iff' K _ _ (hne p) q.rep_nonzero
    rw [q.mk_rep] at h
    change (g p = q ↔ _) at h
    constructor
    · intro hg
      obtain ⟨a, ha⟩ := h.mp hg
      refine ⟨a, ?_, ha.symm⟩
      intro hz
      exact hne p (by rw [← ha, hz, zero_smul])
    · rintro ⟨a, ha, hp⟩
      exact h.mpr ⟨a, hp.symm⟩
  have hgim (S : Set ↥X) : g '' S = mo385105_projectiveImage F (Subtype.val '' S) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, ⟨p, hp, rfl⟩, (he p _).mp rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
      exact ⟨p, hp, (he p _).mpr h⟩
  have hgclosed : IsClosedMap g := by
    intro S hS
    rw [hgim]
    exact mo385105_projection_closed (hX.isClosedMap_subtype_val _ hS) c
      (by rintro ⟨x, hx, rfl⟩; exact hc x.2) F hF hk
  have hgcont : Continuous g := by
    rw [continuous_def]
    intro U hU
    change TopologicalSpace.GenerateOpen _ U at hU
    induction hU with
    | basic _ h =>
      obtain ⟨f, ⟨d, hd⟩, rfl⟩ := h
      have hpre :
          g ⁻¹' {q | f.eval q.rep ≠ 0} =
            Subtype.val ⁻¹' {p : mo385105_P K (n + 1) | (mo385105_pullLinear F f).eval p.rep ≠ 0} := by
        ext p
        change f.eval (g p).rep ≠ 0 ↔ (mo385105_pullLinear F f).eval p.1.rep ≠ 0
        rw [mo385105_pullLinear_eval]
        exact not_congr (mo385105_eval_mk_eq_zero f hd (hne p))
      rw [hpre]
      have hb : @IsOpen _ (projectiveZariskiTopology K (n + 1))
          {p : mo385105_P K (n + 1) | (mo385105_pullLinear F f).eval p.rep ≠ 0} :=
        TopologicalSpace.isOpen_generateFrom_of_mem
          ⟨mo385105_pullLinear F f, ⟨d, mo385105_pullLinear_homogeneous F hd⟩, rfl⟩
      exact hb.preimage continuous_subtype_val
    | univ => simpa
    | inter U V hU hV ihU ihV =>
      rw [Set.preimage_inter]
      exact ihU.inter ihV
    | sUnion S hS ih =>
      rw [Set.preimage_sUnion]
      exact isOpen_iUnion fun U => isOpen_iUnion fun hU => ih U hU
  let Y := mo385105_projectiveImage F X
  have hg (p : ↥X) : g p ∈ Y := ⟨p.1, p.2, (he p _).mp rfl⟩
  let gp := Set.codRestrict g Y hg
  have hgp : Function.Surjective gp := by
    rintro ⟨q, p, hp, h⟩
    exact ⟨⟨p, hp⟩, Subtype.ext ((he ⟨p, hp⟩ q).mpr h)⟩
  have hdim := mo385105_closedMap_dim_le (hgcont.subtype_mk hg) (hgclosed.codRestrict hg) hgp
  change topologicalKrullDim ↥Y ≤ topologicalKrullDim ↥X
  unfold topologicalKrullDim Order.krullDim
  apply iSup_le
  intro p
  apply hdim p.length
  exact Order.le_krullDim_iff.mpr ⟨p, rfl⟩

private theorem mo385105_step_exists {K : Type*} [Field K] [IsAlgClosed K] :
    mo385105_StepExists K := by
  intro n r hr X Z
  letI := projectiveZariskiTopology K (n + 1)
  letI := projectiveZariskiTopology K n
  letI : NoetherianSpace (mo385105_P K (n + 1)) := mo385105_noetherian (n + 1)
  intro hX hZ hdX hdZ
  have hlt : ((r : ℕ∞) : WithBot ℕ∞) < (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) :=
    WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr (by omega))
  obtain ⟨c, hcX, hcZ, hcomponent⟩ := mo385105_choose_center hX hZ
    (mo385105_not_univ_of_dim_lt X (hdX.trans_lt hlt))
    (mo385105_not_univ_of_dim_lt Z (hdZ.trans hlt))
  obtain ⟨F, hF, hk⟩ := mo385105_projection_at_point c
  let B := X ∩ {p | c.rep ∈ mo385105_tangentSubmodule X p}
  have hB : IsClosed B := hX.inter (mo385105_bad_center_closed X c.rep)
  have hBdim : topologicalKrullDim ↥B < ((r : ℕ∞) : WithBot ℕ∞) := by
    apply mo385105_dim_lt_of_omits_components hB Set.inter_subset_left r hdX
    intro C hC
    obtain ⟨p, hp, hpt⟩ := hcomponent C hC
    exact ⟨p, hp, fun h => hpt h.2⟩
  let D := B ∪ Z
  have hD : IsClosed D := hB.union hZ
  have hcD : c ∉ D := by
    rintro (h | h)
    · exact hcX h.1
    · exact hcZ h
  have hdD : topologicalKrullDim ↥D < ((r : ℕ∞) : WithBot ℕ∞) :=
    mo385105_union_dim_lt hB hZ r hBdim hdZ
  have hproject (p : mo385105_P K (n + 1)) (hp : p ≠ c) :
      ∃ (q : mo385105_P K n) (a : K), a ≠ 0 ∧ F p.rep = a • q.rep := by
    have hne : F p.rep ≠ 0 := by
      intro hz
      have hm : p.rep ∈ F.ker := hz
      rw [hk] at hm
      have he := (Projectivization.mk_eq_mk_iff' K _ _ p.rep_nonzero c.rep_nonzero).mpr
        (Submodule.mem_span_singleton.mp hm)
      rw [p.mk_rep, c.mk_rep] at he
      exact hp he
    let q := Projectivization.mk K _ hne
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ hne q.rep_nonzero).mp q.mk_rep.symm
    refine ⟨q, a, ?_, ha.symm⟩
    intro haz
    exact hne (by rw [← ha, haz, zero_smul])
  refine ⟨{
    center := c
    centerOutside := hcX
    proj := F
    projSurj := hF
    ker_eq := hk
    target := mo385105_projectiveImage F X
    excluded := mo385105_projectiveImage F D
    closed_target := mo385105_projection_closed hX c hcX F hF hk
    closed_excluded := mo385105_projection_closed hD c hcD F hF hk
    dim_target := (mo385105_projectiveImage_dimension hX c hcX F hF hk).trans hdX
    dim_excluded := (mo385105_projectiveImage_dimension hD c hcD F hF hk).trans_lt hdD
    project_X := ?_
    project_Z := ?_ }⟩
  · intro p hp
    obtain ⟨q, a, ha, hq⟩ := hproject p (fun h => hcX (h ▸ hp))
    exact ⟨q, ⟨p, hp, a, ha, hq⟩, a, ha, hq,
      fun h hbad => h ⟨p, Or.inl ⟨hp, hbad⟩, a, ha, hq⟩⟩
  · intro p hp
    obtain ⟨q, a, ha, hq⟩ := hproject p (fun h => hcZ (h ▸ hp))
    exact ⟨q, ⟨p, Or.inr hp, a, ha, hq⟩, a, ha, hq⟩
theorem OMA.solution : type_of% @OMA.S_mo_385105.main := by
  intro K _ _ n X r hX
  letI : TopologicalSpace (mo385105_P K n) := projectiveZariskiTopology K n
  obtain ⟨hclosed, hdim⟩ := hX
  have hrle : r ≤ n := mo385105_projective_dim_bound X hclosed hdim.ge
  have hEmpty : topologicalKrullDim ↥(∅ : Set (mo385105_P K n)) <
      ((r : ℕ∞) : WithBot ℕ∞) := by
    apply lt_of_not_ge
    intro h
    obtain ⟨l, _⟩ := (Order.le_krullDim_iff (n := r)).mp h
    obtain ⟨p, _⟩ := l.head.isIrreducible.nonempty
    exact p.2
  obtain ⟨F, hF, hfinite, htrans, _⟩ :=
    mo385105_goodMap_from_steps mo385105_step_exists n r hrle X ∅ hclosed isClosed_empty hdim.le hEmpty
  exact mo385105_section_of_linear_map X hrle F hF hfinite htrans
