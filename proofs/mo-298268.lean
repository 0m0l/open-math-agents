import OMAStatements.S_mo_298268

/- Crux. For every infinite field k, every finite-dimensional k-vector space E,
every subspace U of E, and every three linear forms A, B, C on E whose joint
restriction U → k³ is surjective, the set of subspaces
  {U ∩ ker (A + p • B + q • C) | (p,q) ∈ k²}
is locally closed and irreducible in the frame-quotient Grassmannian topology
of rank finrank(U) - 1. For every (p,q) ∈ k² and every x ∈ U satisfying
A(x) + p B(x) + q C(x) = 0, there is (p',q') ∈ k² with a distinct chart
subspace and A(x) + p' B(x) + q' C(x) = 0. The ideals below realize this
chart in every positive degree. -/

open OMA.S_mo_298268
open MvPolynomial Set Function Topology

noncomputable section

namespace MO298268

section Topology

variable {k E F : Type*} [Field k]
variable [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]

private def basicOpen (p : MvPolynomial (E →ₗ[k] k) k) : Set E :=
  {x | eval (fun l => l x) p ≠ 0}

private theorem basicOpen_open (p : MvPolynomial (E →ₗ[k] k) k) :
    @IsOpen E (affineZariski k E) (basicOpen p) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, rfl⟩

private theorem affine_basis :
    @TopologicalSpace.IsTopologicalBasis E (affineZariski k E) (Set.range (basicOpen (k := k) (E := E))) := by
  letI := affineZariski k E
  apply TopologicalSpace.isTopologicalBasis_of_subbasis_of_finiteInter
  · have h : {U | ∃ p : MvPolynomial (E →ₗ[k] k) k, U = basicOpen p} =
        Set.range (basicOpen (k := k) (E := E)) := by
      ext U
      exact ⟨fun ⟨p, hp⟩ => ⟨p, hp.symm⟩, fun ⟨p, hp⟩ => ⟨p, hp.symm⟩⟩
    exact congrArg TopologicalSpace.generateFrom h
  · constructor
    · exact ⟨1, by ext x; simp [basicOpen]⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      exact ⟨p * q, by ext x; simp [basicOpen, mul_ne_zero_iff]⟩

private theorem continuous_affine (b : F) (L : E →ₗ[k] F) :
    @Continuous E F (affineZariski k E) (affineZariski k F) (fun x => b + L x) := by
  letI := affineZariski k E
  rw [continuous_generateFrom_iff]
  rintro _ ⟨p, rfl⟩
  let Q (l : F →ₗ[k] k) : MvPolynomial (E →ₗ[k] k) k := C (l b) + X (l.comp L)
  convert basicOpen_open (aeval Q p) using 1
  ext x
  change eval (fun l => l (b + L x)) p ≠ 0 ↔ eval (fun l => l x) (aeval Q p) ≠ 0
  change _ ↔ aeval (fun l : E →ₗ[k] k => l x) (aeval Q p) ≠ 0
  rw [comp_aeval_apply, aeval_eq_eval]
  simp [Q, map_add]

private theorem affine_irreducible [Infinite k] :
    @IsIrreducible E (affineZariski k E) Set.univ := by
  letI := affineZariski k E
  refine ⟨⟨0, trivial⟩, ?_⟩
  rintro U V hU hV ⟨x, -, hx⟩ ⟨y, -, hy⟩
  obtain ⟨_, ⟨p, rfl⟩, hxp, hpU⟩ := affine_basis.exists_subset_of_mem_open hx hU
  obtain ⟨_, ⟨q, rfl⟩, hyq, hqV⟩ := affine_basis.exists_subset_of_mem_open hy hV
  let L (l : E →ₗ[k] k) : Polynomial k := Polynomial.C (l x) + Polynomial.X * Polynomial.C (l (y - x))
  have hL (t : k) (f : MvPolynomial (E →ₗ[k] k) k) :
      (aeval L f).eval t = eval (fun l => l (x + t • (y - x))) f := by
    change Polynomial.aeval t (aeval L f) = _
    rw [comp_aeval_apply, aeval_eq_eval]
    simp [L]
  have hp : aeval L p ≠ 0 := by
    intro h
    apply hxp
    simpa [h] using (hL 0 p).symm
  have hq : aeval L q ≠ 0 := by
    intro h
    apply hyq
    simpa [h] using (hL 1 q).symm
  obtain ⟨t, ht⟩ : ∃ t : k, (aeval L p * aeval L q).eval t ≠ 0 := by
    by_contra! hn
    exact (mul_ne_zero hp hq) (Polynomial.funext (by simpa using hn))
  rw [Polynomial.eval_mul, hL, hL, mul_ne_zero_iff] at ht
  exact ⟨_, trivial, hpU ht.1, hqV ht.2⟩

private theorem independent_open (r : ℕ) :
    @IsOpen (Fin r → E) (affineZariski k (Fin r → E)) {b | LinearIndependent k b} := by
  classical
  letI := affineZariski k (Fin r → E)
  apply isOpen_iff_forall_mem_open.mpr
  intro b hb
  change LinearIndependent k b at hb
  let S := Submodule.span k (Set.range b)
  let B := Module.Basis.span hb
  let l (i : Fin r) : E →ₗ[k] k := (B.coord i).comp S.subtype.leftInverse
  let P : Matrix (Fin r) (Fin r) (MvPolynomial ((Fin r → E) →ₗ[k] k) k) :=
    fun i j => X ((l i).comp (LinearMap.proj j))
  have hP (v : Fin r → E) :
      eval (fun t => t v) P.det = (Matrix.of fun i j => l i (v j)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    change eval (fun t => t v) (X ((l i).comp (LinearMap.proj j))) = _
    rw [eval_X]
    rfl
  refine ⟨basicOpen P.det, ?_, basicOpen_open _, ?_⟩
  · intro v hv
    change eval (fun t => t v) P.det ≠ 0 at hv
    rw [hP] at hv
    have h := Matrix.linearIndependent_cols_of_det_ne_zero hv
    let f : E →ₗ[k] Fin r → k := LinearMap.pi l
    exact LinearIndependent.of_comp f h
  · change eval (fun t => t b) P.det ≠ 0
    rw [hP]
    have he : (Matrix.of fun i j => l i (b j)) = 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.one_apply]
      have hbasis : S.subtype (B j) = b j := Module.Basis.coe_span_apply hb j
      rw [← hbasis]
      change B.coord i (S.subtype.leftInverse (S.subtype (B j))) = _
      rw [LinearMap.leftInverse_apply_of_inj S.ker_subtype]
      rw [Module.Basis.coord_apply, Module.Basis.repr_self_apply]
      by_cases h : i = j
      · subst j
        simp
      · simp [h, Ne.symm h]
    simp [he]

private theorem grass_contain_open (r : ℕ) (a : E) :
    @IsOpen (Submodule k E) (grassmannZariski k E r) {S | a ∉ S} := by
  rw [isOpen_coinduced]
  let L : (Fin r → E) →ₗ[k] (Fin (r+1) → E) :=
    LinearMap.pi (Fin.cases (0 : (Fin r → E) →ₗ[k] E) (fun j => LinearMap.proj j))
  have hc : @Continuous (Fin r → E) (Fin (r+1) → E)
      (affineZariski k _) (affineZariski k _) (fun b => Fin.cons a b) := by
    convert continuous_affine (Fin.cons a 0) L using 1
    funext b i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [L]
  letI := affineZariski k (Fin r → E)
  letI := affineZariski k (Fin (r+1) → E)
  letI := TopologicalSpace.induced Subtype.val (affineZariski k (Fin r → E))
    (X := {b : Fin r → E // LinearIndependent k b})
  have hp := (independent_open (k := k) (E := E) (r+1)).preimage
    (hc.comp (continuous_induced_dom (f := (Subtype.val : {b : Fin r → E // LinearIndependent k b} → _))))
  convert hp using 1
  ext b
  change a ∉ Submodule.span k (Set.range b.val) ↔ LinearIndependent k (Fin.cons a b.val)
  rw [linearIndependent_finCons]
  exact ⟨fun h => ⟨b.property, h⟩, And.right⟩

private theorem grass_upper_closed (r : ℕ) (U : Submodule k E) :
    @IsClosed (Submodule k E) (grassmannZariski k E r) {S | S ≤ U} := by
  rw [isClosed_coinduced]
  letI := TopologicalSpace.induced Subtype.val (affineZariski k (Fin r → E))
    (X := {b : Fin r → E // LinearIndependent k b})
  have he : (fun b : {b : Fin r → E // LinearIndependent k b} =>
      Submodule.span k (Set.range b.val)) ⁻¹' {S | S ≤ U} =
      ⋂ (l : {l : E →ₗ[k] k // U ≤ LinearMap.ker l}) (i : Fin r),
        {b : {b : Fin r → E // LinearIndependent k b} | l.val (b.val i) = 0} := by
    ext b
    simp only [mem_preimage, mem_setOf_eq, Submodule.span_le, range_subset_iff,
      mem_iInter]
    constructor
    · intro h l i
      exact l.property (h i)
    · intro h i
      by_contra hi
      obtain ⟨l, hli, hl⟩ := U.exists_dual_map_eq_bot_of_notMem hi inferInstance
      have hl' : U ≤ LinearMap.ker l := by
        simpa only [Submodule.map_le_iff_le_comap, LinearMap.ker] using hl.le
      exact hli (h ⟨l, hl'⟩ i)
  rw [he]
  apply isClosed_iInter
  intro l
  apply isClosed_iInter
  intro i
  letI := affineZariski k (Fin r → E)
  have h := (basicOpen_open (X ((l.val).comp (LinearMap.proj (R := k) (φ := fun _ : Fin r => E) i)))).preimage
    (continuous_induced_dom (f := (Subtype.val : {b : Fin r → E // LinearIndependent k b} → _)))
  convert h.isClosed_compl using 1
  ext v
  simp [basicOpen]

private def chartForm (A B C : E →ₗ[k] k) (p : k × k) : E →ₗ[k] k :=
  A + p.1 • B + p.2 • C

private def graphChart (U : Submodule k E) (A B C : E →ₗ[k] k) (p : k × k) :
    Submodule k E := U ⊓ LinearMap.ker (chartForm A B C p)

private theorem chart_rank [Module.Finite k E] (U : Submodule k E) (A B C : E →ₗ[k] k)
    (a : E) (ha : a ∈ U) (hA : A a = 1) (hB : B a = 0) (hC : C a = 0) (p : k × k) :
    Module.finrank k (graphChart U A B C p) = Module.finrank k U - 1 := by
  let T := (chartForm A B C p).comp U.subtype
  have hT : T ⟨a, ha⟩ = 1 := by simp [T, chartForm, hA, hB, hC]
  have hs : Surjective T := fun x => ⟨x • (⟨a, ha⟩ : U), by rw [map_smul, hT, smul_eq_mul, mul_one]⟩
  have hker : LinearMap.ker T = (graphChart U A B C p).comap U.subtype := by
    ext x
    exact ⟨fun hx => ⟨x.property, hx⟩, And.right⟩
  have hdim := (T.quotKerEquivOfSurjective hs).finrank_eq
  rw [Module.finrank_self] at hdim
  have hh := (LinearMap.ker T).finrank_quotient_add_finrank
  have hle : graphChart U A B C p ≤ U := inf_le_left
  rw [hdim, hker, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at hh
  omega

private theorem chart_locallyClosed [Module.Finite k E] (U : Submodule k E)
    (A B C : E →ₗ[k] k) (a b c : E) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (haa : A a = 1) (hab : A b = 0) (hac : A c = 0)
    (hba : B a = 0) (hbb : B b = 1) (hbc : B c = 0)
    (hca : C a = 0) (hcb : C b = 0) (hcc : C c = 1) :
    @IsLocallyClosed (Submodule k E) (grassmannZariski k E (Module.finrank k U - 1))
      (Set.range (graphChart U A B C)) := by
  let r := Module.finrank k U - 1
  letI := grassmannZariski k E r
  let L := U ⊓ LinearMap.ker A ⊓ LinearMap.ker B ⊓ LinearMap.ker C
  have hR : IsClosed {S : Submodule k E | Module.finrank k S = r} := by
    rw [isClosed_coinduced]
    convert isClosed_univ
    ext v
    simp [finrank_span_eq_card v.property]
  have hL : IsClosed {S : Submodule k E | L ≤ S} := by
    have h : {S : Submodule k E | L ≤ S} =
        ⋂ a : L, {S : Submodule k E | a.val ∈ S} := by
      ext S
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      exact ⟨fun h a => h a.property, fun h a ha => h ⟨a, ha⟩⟩
    rw [h]
    refine isClosed_iInter fun v => ?_
    convert (grass_contain_open (k := k) r v.val).isClosed_compl using 1
    ext S
    simp
  have he : Set.range (graphChart U A B C) =
      (({S : Submodule k E | Module.finrank k S = r} ∩ {S | L ≤ S}) ∩ {S | S ≤ U}) ∩
        {S | a ∉ S} := by
    ext S
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨⟨⟨chart_rank U A B C a ha haa hba hca p, ?_⟩,
        (show graphChart U A B C p ≤ U from inf_le_left)⟩, ?_⟩
      · intro x hx
        rcases hx with ⟨⟨⟨hxu, hxA⟩, hxB⟩, hxC⟩
        change A x = 0 at hxA
        change B x = 0 at hxB
        change C x = 0 at hxC
        exact ⟨hxu, by simp [LinearMap.mem_ker, chartForm, hxA, hxB, hxC]⟩
      · rintro ⟨_, hh⟩
        have hh' : chartForm A B C p a = 0 := hh
        simp [chartForm, haa, hba, hca] at hh'
    · rintro ⟨⟨⟨hS, hLS⟩, hSU⟩, haS⟩
      obtain ⟨l, hla, hl⟩ := S.exists_dual_map_eq_bot_of_notMem haS inferInstance
      let l' := (l a)⁻¹ • l
      have ha' : l' a = 1 := by simp [l', hla]
      have hl' : S ≤ LinearMap.ker l' := by
        intro x hx
        have hh : l x = 0 := by
          have hm := Submodule.mem_map_of_mem hx (f := l)
          rwa [hl, Submodule.mem_bot] at hm
        simp [l', hh]
      let p : k × k := (l' b, l' c)
      refine ⟨p, (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm⟩
      · intro x hx
        have hxu := hSU hx
        let y := x - A x • a - B x • b - C x • c
        have hy : y ∈ L := by
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · exact U.sub_mem (U.sub_mem (U.sub_mem hxu (U.smul_mem _ ha)) (U.smul_mem _ hb))
              (U.smul_mem _ hc)
          all_goals simp [y, LinearMap.mem_ker, haa, hab, hac, hba, hbb, hbc, hca, hcb, hcc]
        have hxy : l' y = 0 := hl' (hLS hy)
        have hxx : l' x = 0 := hl' hx
        simp [y, ha', hxx] at hxy
        refine ⟨hxu, ?_⟩
        change chartForm A B C p x = 0
        simp only [chartForm, p, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        linear_combination -hxy
      · change Module.finrank k (graphChart U A B C p) ≤ Module.finrank k S
        rw [chart_rank U A B C a ha haa hba hca p]
        exact hS.ge
  rw [he]
  exact (hR.inter hL |>.inter (grass_upper_closed r U)).isLocallyClosed.inter
    (grass_contain_open r a).isLocallyClosed

private theorem chart_irreducible [Infinite k] [Module.Finite k E] (U : Submodule k E)
    (A B C : E →ₗ[k] k) (a : E) (ha : a ∈ U) (haa : A a = 1) (hba : B a = 0)
    (hca : C a = 0) :
    @IsIrreducible (Submodule k E) (grassmannZariski k E (Module.finrank k U - 1))
      (Set.range (graphChart U A B C)) := by
  let r := Module.finrank k U - 1
  letI := grassmannZariski k E r
  letI := affineZariski k (k × k)
  let S := graphChart U A B C (0, 0)
  let b₀ : Module.Basis (Fin r) k S :=
    Module.finBasisOfFinrankEq k S (chart_rank U A B C a ha haa hba hca (0, 0))
  let b : Fin r → E := fun i => (b₀ i).val
  have hb : LinearIndependent k b :=
    b₀.linearIndependent.map' S.subtype S.ker_subtype
  let L : (k × k) →ₗ[k] (Fin r → E) :=
    (LinearMap.fst k k k).smulRight (fun i => -(B (b i) • a)) +
      (LinearMap.snd k k k).smulRight (fun i => -(C (b i) • a))
  let F (p : k × k) := b + L p
  have hF (p : k × k) (i : Fin r) : F p i = b i - (p.1 * B (b i) + p.2 * C (b i)) • a := by
    simp only [F, L, Pi.add_apply, LinearMap.add_apply, LinearMap.smulRight_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, Pi.smul_apply, smul_neg, ← mul_smul,
      add_smul, sub_eq_add_neg, neg_add_rev]
    abel
  have hI (p : k × k) : LinearIndependent k (F p) := by
    let T : E →ₗ[k] E := LinearMap.id - (p.1 • B + p.2 • C).smulRight a
    have hT : LinearMap.ker T = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have he : x = (p.1 * B x + p.2 * C x) • a := sub_eq_zero.mp hx
      have hB : B x = 0 := by nth_rw 1 [he]; simp [hba]
      have hC : C x = 0 := by nth_rw 1 [he]; simp [hca]
      simpa [hB, hC] using he
    have ee : F p = T ∘ b := funext (hF p)
    rw [ee]
    exact hb.map' T hT
  have hSpan (p : k × k) : Submodule.span k (Set.range (F p)) = graphChart U A B C p := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le, Set.range_subset_iff]
      intro i
      rw [hF]
      have hbi : b i ∈ S := (b₀ i).property
      have hAi : A (b i) = 0 := by
        have hh : chartForm A B C (0, 0) (b i) = 0 := hbi.2
        simpa [chartForm] using hh
      refine ⟨U.sub_mem hbi.1 (U.smul_mem _ ha), ?_⟩
      change chartForm A B C p _ = 0
      simp [chartForm, hAi, haa, hba, hca]
    · rw [finrank_span_eq_card (hI p), Fintype.card_fin]
      exact (chart_rank U A B C a ha haa hba hca p).le
  have hcont : Continuous (graphChart U A B C) := by
    letI : TopologicalSpace {v : Fin r → E // LinearIndependent k v} :=
      TopologicalSpace.induced Subtype.val (affineZariski k (Fin r → E))
    let lift (p : k × k) : {v : Fin r → E // LinearIndependent k v} := ⟨F p, hI p⟩
    have hc : @Continuous _ _ (affineZariski k (k × k))
        (TopologicalSpace.induced Subtype.val (affineZariski k (Fin r → E))) lift :=
      continuous_induced_rng.mpr (continuous_affine b L)
    let spanOf (v : {v : Fin r → E // LinearIndependent k v}) := Submodule.span k (Set.range v.val)
    have hd : @Continuous _ _
        (TopologicalSpace.induced Subtype.val (affineZariski k (Fin r → E)))
        (grassmannZariski k E r) spanOf := continuous_coinduced_rng
    have he : graphChart U A B C = spanOf ∘ lift := funext (fun p => (hSpan p).symm)
    rw [he]
    exact hd.comp hc
  simpa only [Set.image_univ] using
    (affine_irreducible (k := k) (E := k × k)).image (graphChart U A B C) hcont.continuousOn

end Topology


variable {k : Type*} [Field k]

private abbrev R (k : Type*) [Field k] := CoordinateRing k 4

private def emb {m n : ℕ} (h : m ≤ n) : Fin m ↪ Fin n := Fin.castLEEmb h

private def line : R k →ₐ[k] MvPolynomial (Fin 2) k :=
  killCompl (emb (by decide : 2 ≤ 5)).injective

private def axis : R k →ₐ[k] MvPolynomial (Fin 1) k :=
  killCompl (emb (by decide : 1 ≤ 5)).injective

private theorem kill_X_in {m n : ℕ} (h : m ≤ n) (j : Fin m) :
    killCompl (R := k) (emb h).injective (X (emb h j)) = X j := by
  simpa only [rename_X] using (killCompl_rename_app (emb h).injective (X (R := k) j))

private theorem kill_X_out {m n : ℕ} (h : m ≤ n) (j : Fin n) (hj : m ≤ j.val) :
    killCompl (R := k) (emb h).injective (X j) = 0 := by
  have hn : j ∉ Set.range (emb h) := by
    rintro ⟨a, ha⟩
    have hv := congrArg Fin.val ha
    change a.val = j.val at hv
    omega
  rw [killCompl, aeval_X, dif_neg hn]

private theorem axis_of_line {f : R k} (h : line f = 0) : axis f = 0 := by
  ext s
  change coeff s (killCompl (emb (by decide : 1 ≤ 5)).injective f) = coeff s 0
  rw [coeff_killCompl]
  have he : (emb (by decide : 2 ≤ 5) : Fin 2 → Fin 5) ∘
      (emb (by decide : 1 ≤ 2) : Fin 1 → Fin 2) = (emb (by decide : 1 ≤ 5) : Fin 1 → Fin 5) := by
    funext i
    rfl
  rw [← he, Finsupp.mapDomain_comp, ← coeff_killCompl (emb (by decide : 2 ≤ 5)).injective]
  exact congrArg (coeff _) h

private def delta (i : Fin 5) : R k →ₗ[k] MvPolynomial (Fin 1) k :=
  axis.toLinearMap.comp (pderiv i).toLinearMap

private def slope (p q : k) : R k →ₗ[k] MvPolynomial (Fin 1) k :=
  delta 2 + p • delta 3 + q • delta 4

private theorem slope_mul (p q : k) (f g : R k) :
    slope p q (f * g) = axis g * slope p q f + axis f * slope p q g := by
  change axis (pderiv 2 (f * g)) + p • axis (pderiv 3 (f * g)) +
      q • axis (pderiv 4 (f * g)) = _
  simp only [slope, delta, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, Derivation.coeFn_coe, pderiv_mul, map_add, map_mul,
    Algebra.smul_def]
  ring

/- Vanishing on the line and one first-order condition along the x₀-axis. -/
private def chartIdeal (p q : k) : Ideal (R k) where
  carrier := {f | line f = 0 ∧ slope p q f = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨by rw [map_add, hf, hg, add_zero], by rw [map_add, hf', hg', add_zero]⟩
  smul_mem' := by
    rintro f g ⟨hg, hg'⟩
    change line (f * g) = 0 ∧ slope p q (f * g) = 0
    rw [map_mul, hg, slope_mul, hg', axis_of_line hg]
    simp

private theorem mem_chartIdeal (p q : k) (f : R k) :
    f ∈ chartIdeal p q ↔ line f = 0 ∧ slope p q f = 0 := Iff.rfl

private theorem kill_component {m n : ℕ} (e : Fin m ↪ Fin n)
    (f : MvPolynomial (Fin n) k) (d : ℕ) :
    killCompl e.injective (homogeneousComponent d f) =
      homogeneousComponent d (killCompl e.injective f) := by
  ext s
  rw [coeff_killCompl, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_killCompl,
    Finsupp.degree_mapDomain]

private theorem coeff_delta_component (i : Fin 5) (f : R k) (d : ℕ)
    (s : Fin 1 →₀ ℕ) :
    coeff s (delta i (homogeneousComponent d f)) =
      if s.degree + 1 = d then coeff s (delta i f) else 0 := by
  simp only [delta, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe,
    axis, coeff_killCompl, coeff_pderiv, coeff_homogeneousComponent, map_add,
    Finsupp.degree_mapDomain, Finsupp.degree_single]
  split <;> simp

private def member (p q : k) : ProjectiveIdeal k 4 :=
  ⟨chartIdeal p q, by
    intro d f hf
    change (MvPolynomial.decomposition.decompose' f d : R k) ∈ chartIdeal p q
    rw [MvPolynomial.decomposition.decompose'_apply]
    rw [mem_chartIdeal] at hf ⊢
    refine ⟨?_, ?_⟩
    · change killCompl (emb (by decide : 2 ≤ 5)).injective (homogeneousComponent d f) = 0
      rw [kill_component]
      change homogeneousComponent d (line f) = 0
      rw [hf.1, map_zero]
    · ext s
      have hs := congrArg (coeff s) hf.2
      simp only [slope, LinearMap.add_apply, LinearMap.smul_apply, coeff_add, coeff_smul,
        coeff_delta_component, coeff_zero] at hs ⊢
      by_cases h : s.degree + 1 = d
      · simpa only [h, if_true] using hs
      · simp [h]⟩

private theorem member_sat (p q : k) : IsSaturated (member p q) := by
  intro f hf
  obtain ⟨m, hm⟩ := hf
  have hX : (X 0 : R k) ∈ (HomogeneousIdeal.irrelevant (grading k 4)).toIdeal :=
    HomogeneousIdeal.mem_irrelevant_of_mem (grading k 4) (by decide : 0 < (1 : ℕ))
      (MvPolynomial.isHomogeneous_X (R := k) (0 : Fin 5))
  have hp := hm ((X 0 : R k) ^ m) (Ideal.pow_mem_pow hX m)
  change line (X 0 ^ m * f) = 0 ∧ slope p q (X 0 ^ m * f) = 0 at hp
  have hl : line (X 0 : R k) = X 0 := kill_X_in (by decide) 0
  have ha : axis (X 0 : R k) = X 0 := kill_X_in (by decide) 0
  rw [map_mul, map_pow, hl] at hp
  have hf' : line f = 0 := (mul_eq_zero.mp hp.1).resolve_left (pow_ne_zero _ (X_ne_zero 0))
  have hs := hp.2
  rw [slope_mul, axis_of_line hf', zero_mul, zero_add, map_pow, ha] at hs
  exact ⟨hf', (mul_eq_zero.mp hs).resolve_left (pow_ne_zero _ (X_ne_zero 0))⟩

private theorem line_surj : Surjective (line (k := k)) := by
  intro f
  exact ⟨rename (emb (by decide : 2 ≤ 5)) f,
    killCompl_rename_app (emb (by decide : 2 ≤ 5)).injective f⟩

private def linePrime (k : Type*) [Field k] : Ideal (R k) := RingHom.ker (line (k := k)).toRingHom

private theorem radical_member (p q : k) : (member p q).toIdeal.radical = linePrime k := by
  let K := (member p q).toIdeal.radical
  letI : (linePrime k).IsPrime := RingHom.ker_isPrime (line (k := k)).toRingHom
  apply le_antisymm
  · apply (Ideal.IsPrime.radical_le_iff (inferInstance : (linePrime k).IsPrime)).mpr
    exact fun f hf => hf.1
  have hx (j : Fin 5) (hj : 2 ≤ j.val) : (X j : R k) ∈ K := by
    refine ⟨2, ?_⟩
    change line (X j ^ 2) = 0 ∧ slope p q (X j ^ 2) = 0
    have hl : line (X j : R k) = 0 := kill_X_out (by decide) j hj
    have ha := axis_of_line hl
    simp only [pow_two, map_mul, hl, mul_zero, slope_mul, ha, zero_mul, add_zero, and_self]
  let π : R k →ₐ[k] R k ⧸ K := Ideal.Quotient.mkₐ k K
  let e := emb (by decide : 2 ≤ 5)
  have hπ : π.comp ((rename e).comp line) = π := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply]
    by_cases hj : j.val < 2
    · let a : Fin 2 := ⟨j.val, hj⟩
      have he : e a = j := Fin.ext rfl
      rw [← he, show line (X (e a) : R k) = X a from kill_X_in (by decide) a, rename_X]
    · have hl : line (X j : R k) = 0 := kill_X_out (by decide) j (by omega)
      rw [hl, map_zero, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (hx j (by omega))).symm
  intro f hf
  have he := DFunLike.congr_fun hπ f
  change π (rename e (line f)) = π f at he
  change line f = 0 at hf
  rw [hf, map_zero, map_zero] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm

private theorem member_pure (p q : k) : IsPurePositiveDimensional (member p q) := by
  letI : (linePrime k).IsPrime := RingHom.ker_isPrime (line (k := k)).toRingHom
  have hmin : (member p q).toIdeal.minimalPrimes = {linePrime k} := by
    rw [← Ideal.radical_minimalPrimes, radical_member, Ideal.minimalPrimes_eq_subsingleton_self]
  have hirr : ¬ (HomogeneousIdeal.irrelevant (grading k 4)).toIdeal ≤ linePrime k := by
    intro h
    have hx : (X 0 : R k) ∈ (HomogeneousIdeal.irrelevant (grading k 4)).toIdeal :=
      HomogeneousIdeal.mem_irrelevant_of_mem (grading k 4) (by decide : 0 < (1 : ℕ))
        (MvPolynomial.isHomogeneous_X (R := k) (0 : Fin 5))
    have hz := h hx
    change line (X 0 : R k) = 0 at hz
    exact X_ne_zero (0 : Fin 2) ((kill_X_in (k := k) (by decide) 0).symm.trans hz)
  refine ⟨⟨linePrime k, by rw [hmin]; exact Set.mem_singleton _, hirr⟩, 1, by decide, ?_⟩
  rintro Q ⟨hQ, -⟩
  change Q ∈ (member p q).toIdeal.minimalPrimes at hQ
  rw [hmin, Set.mem_singleton_iff] at hQ
  subst Q
  have e : R k ⧸ linePrime k ≃+* MvPolynomial (Fin 2) k :=
    RingHom.quotientKerEquivOfSurjective line_surj
  rw [ringKrullDim_eq_of_ringEquiv e, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field]
  norm_num

private theorem kill_hom {m n : ℕ} (e : Fin m ↪ Fin n) {d : ℕ}
    {f : MvPolynomial (Fin n) k} (hf : f.IsHomogeneous d) :
    (killCompl e.injective f).IsHomogeneous d := by
  have he := kill_component e f d
  rw [homogeneousComponent_eq_self hf] at he
  rw [he]
  exact homogeneousComponent_isHomogeneous d (killCompl e.injective f)

private abbrev Edeg (k : Type*) [Field k] (m : ℕ) := grading k 4 (m + 1)
private abbrev Ldeg (k : Type*) [Field k] (m : ℕ) := homogeneousSubmodule (Fin 2) k (m + 1)

private def lineDeg (m : ℕ) : Edeg k m →ₗ[k] Ldeg k m :=
  (line (k := k)).toLinearMap.restrict (p := grading k 4 (m + 1))
    (q := homogeneousSubmodule (Fin 2) k (m + 1)) (fun _ h => kill_hom _ h)

private def coeffForm (s : Fin 1 →₀ ℕ) : MvPolynomial (Fin 1) k →ₗ[k] k where
  toFun := coeff s
  map_add' := coeff_add s
  map_smul' a f := coeff_smul s a f

private def degreeForm (i : Fin 5) (m : ℕ) : Edeg k m →ₗ[k] k :=
  (coeffForm (Finsupp.single 0 m)).comp ((delta i).comp (grading k 4 (m + 1)).subtype)

private def test (m : ℕ) (j : Fin 5) : Edeg k m :=
  ⟨X j * X 0 ^ m, by
    change IsHomogeneous (X j * X 0 ^ m : R k) (m + 1)
    simpa only [Nat.add_comm] using (isHomogeneous_X (R := k) j).mul (isHomogeneous_X_pow 0 m)⟩

private theorem test_coe (m : ℕ) (j : Fin 5) :
    (test (k := k) m j).val = (X j * X 0 ^ m : R k) := rfl

private theorem lineDeg_coe (m : ℕ) (f : Edeg k m) :
    (lineDeg m f).val = line f.val := rfl

private theorem degreeForm_apply (i : Fin 5) (m : ℕ) (f : Edeg k m) :
    degreeForm i m f = coeff (Finsupp.single 0 m) (axis (pderiv i f.val)) := rfl

private theorem test_line (m : ℕ) (j : Fin 5) (hj : 2 ≤ j.val) :
    lineDeg (k := k) m (test m j) = 0 := by
  apply Subtype.ext
  rw [lineDeg_coe, test_coe, map_mul, show line (X j : R k) = 0 from kill_X_out (by decide) j hj, zero_mul]
  rfl

private theorem test_val (m : ℕ) (i j : Fin 5) (hi : i ≠ 0) (hj : 2 ≤ j.val) :
    degreeForm (k := k) i m (test m j) = if i = j then 1 else 0 := by
  rw [degreeForm_apply, test_coe]
  have h0 : pderiv i (X 0 : R k) = 0 := pderiv_X_of_ne hi.symm
  have hz : pderiv i (X 0 ^ m : R k) = 0 := by rw [pderiv_pow, h0, mul_zero]
  have hx : axis (X 0 : R k) = X 0 := kill_X_in (by decide) 0
  rw [pderiv_mul, hz, mul_zero, add_zero, map_mul, map_pow, hx]
  by_cases h : i = j
  · subst j
    simp [coeff_single_X_pow]
  · simp [h, pderiv_X_of_ne (Ne.symm h)]

private theorem axis_coeff_inj {m : ℕ} {f : MvPolynomial (Fin 1) k}
    (hf : f.IsHomogeneous m) (hc : coeff (Finsupp.single 0 m) f = 0) : f = 0 := by
  ext s
  rw [coeff_zero]
  by_cases h : s.degree = m
  · have hs : s = Finsupp.single 0 m := by
      apply Finsupp.ext
      intro i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rw [Finsupp.single_eq_same]
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_one] using h
    rwa [hs]
  · exact hf.coeff_eq_zero h

private theorem delta_hom (m : ℕ) (i : Fin 5) (f : Edeg k m) :
    (delta i f.val).IsHomogeneous m := by
  change (axis (pderiv i f.val)).IsHomogeneous m
  have hf : f.val.IsHomogeneous (m+1) := f.property
  exact kill_hom _ hf.pderiv

private theorem piece_mem (m : ℕ) (p q : k) (f : Edeg k m) :
    f ∈ idealPiece (member p q) (m + 1) ↔
      lineDeg m f = 0 ∧ degreeForm 2 m f + p * degreeForm 3 m f + q * degreeForm 4 m f = 0 := by
  change (line f.val = 0 ∧ slope p q f.val = 0) ↔ _
  have hLine : lineDeg m f = 0 ↔ line f.val = 0 :=
    ⟨congrArg Subtype.val, fun h => Subtype.ext (show ((lineDeg m) f).val = (0 : Ldeg k m).val from h)⟩
  rw [hLine]
  have hCoeff :
      coeff (Finsupp.single 0 m) (slope p q f.val) =
        degreeForm 2 m f + p * degreeForm 3 m f + q * degreeForm 4 m f := by
    simp only [slope, LinearMap.add_apply, LinearMap.smul_apply, coeff_add, coeff_smul, smul_eq_mul]
    rfl
  rw [← hCoeff]
  refine and_congr_right fun _ => ⟨fun h => by rw [h, coeff_zero], ?_⟩
  intro h
  apply axis_coeff_inj _ h
  exact (homogeneousSubmodule (Fin 1) k m).add_mem
    ((homogeneousSubmodule (Fin 1) k m).add_mem (delta_hom m 2 f)
      ((homogeneousSubmodule (Fin 1) k m).smul_mem p (delta_hom m 3 f)))
    ((homogeneousSubmodule (Fin 1) k m).smul_mem q (delta_hom m 4 f))

private def binaryDegreeEquiv (d : ℕ) :
    {s : Fin 2 →₀ ℕ // s.degree = d} ≃ Fin (d+1) where
  toFun s := ⟨s.val 0, by
    have h := s.property
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
    omega⟩
  invFun i := ⟨Finsupp.single 0 i.val + Finsupp.single 1 (d - i.val), by
    simp only [map_add, Finsupp.degree_single]
    omega⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    have h := s.property
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
    fin_cases i
    · simp
    · simp
      omega
  right_inv i := by
    apply Fin.ext
    simp

private theorem binary_dim (d : ℕ) : Module.finrank k (homogeneousSubmodule (Fin 2) k d) = d+1 := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let e := (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k)
    {s : Fin 2 →₀ ℕ | s.degree = d}).trans (Finsupp.domLCongr (binaryDegreeEquiv d))
  rw [e.finrank_eq, Module.finrank_finsupp_self, Fintype.card_fin]

/- The binary forms record restriction to the line. The extra scalar records
the transverse condition at the chosen point. -/
private theorem piece_dim (m : ℕ) (p q : k) :
    Module.finrank k (Edeg k m ⧸ idealPiece (member p q) (m+1)) = (m+1)+2 := by
  let form : Edeg k m →ₗ[k] k := degreeForm 2 m + p • degreeForm 3 m + q • degreeForm 4 m
  let f := (lineDeg m).prod form
  have hker : LinearMap.ker f = idealPiece (member p q) (m+1) := by
    ext x
    rw [piece_mem]
    change (lineDeg m x, form x) = 0 ↔ _
    simp [form]
  have hsurj : Surjective f := by
    rintro ⟨g, t⟩
    let e := emb (by decide : 2 ≤ 5)
    let x : Edeg k m := ⟨rename e g.val, IsHomogeneous.rename_isHomogeneous g.property⟩
    have hx : lineDeg m x = g := Subtype.ext (killCompl_rename_app e.injective g.val)
    let a := test (k := k) m 2
    have ha : lineDeg m a = 0 := test_line _ _ (by decide)
    have hfa : form a = 1 := by
      simp [form, a, test_val, show (2 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 0 by decide,
        show (4 : Fin 5) ≠ 0 by decide, show 2 ≤ (2 : Fin 5).val by decide]
    refine ⟨x + (t - form x) • a, ?_⟩
    change (lineDeg m (x + (t - form x) • a), form (x + (t - form x) • a)) = (g,t)
    simp [hx, ha, hfa]
  letI : Module.Finite k (Ldeg k m) := Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 2) k (m+1))
  rw [← hker, (f.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_prod,
    binary_dim, Module.finrank_self]

private theorem member_hp (p q : k) :
    HasHilbertPolynomial (member p q) (Polynomial.X + Polynomial.C 2) := by
  refine ⟨1, fun d hd => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = m+1 := ⟨d-1, by omega⟩
  rw [piece_dim]
  push_cast
  simp


private def examples (k : Type*) [Field k] : Set (ProjectiveIdeal k 4) :=
  Set.range (fun p : k × k => member p.1 p.2)

private theorem piece_chart (m : ℕ) (p : k × k) :
    idealPiece (member p.1 p.2) (m + 1) =
      graphChart (LinearMap.ker (lineDeg (k := k) m))
        (degreeForm 2 m) (degreeForm 3 m) (degreeForm 4 m) p := by
  ext f
  rw [piece_mem]
  rfl

private theorem test_values (m : ℕ) (j : Fin 5) (hj : 2 ≤ j.val) :
    lineDeg (k := k) m (test m j) = 0 ∧
    degreeForm (k := k) 2 m (test m j) = (if (2 : Fin 5) = j then (1 : k) else 0) ∧
    degreeForm (k := k) 3 m (test m j) = (if (3 : Fin 5) = j then (1 : k) else 0) ∧
    degreeForm (k := k) 4 m (test m j) = (if (4 : Fin 5) = j then (1 : k) else 0) :=
  ⟨test_line m j hj, test_val m 2 j (by decide) hj, test_val m 3 j (by decide) hj,
    test_val m 4 j (by decide) hj⟩

private theorem piece_inj (m : ℕ) :
    Injective (fun p : k × k => idealPiece (member p.1 p.2) (m + 1)) := by
  intro p q he
  have ⟨ha, hAa, hBa, hCa⟩ := test_values (k := k) m 2 (by decide)
  have ⟨hb, hAb, hBb, hCb⟩ := test_values (k := k) m 3 (by decide)
  have ⟨hc, hAc, hBc, hCc⟩ := test_values (k := k) m 4 (by decide)
  norm_num at hAa hBa hCa hAb hBb hCb hAc hBc hCc
  apply Prod.ext
  · let f := test (k := k) m 3 - p.1 • test m 2
    have hf : f ∈ idealPiece (member p.1 p.2) (m + 1) := by
      rw [piece_mem]
      simp [f, ha, hb, hAa, hBa, hCa, hAb, hBb, hCb]
    change idealPiece (member p.1 p.2) _ = idealPiece (member q.1 q.2) _ at he
    rw [he, piece_mem] at hf
    have h := hf.2
    simp [f, hAa, hBa, hCa, hAb, hBb, hCb] at h
    linear_combination -h
  · let f := test (k := k) m 4 - p.2 • test m 2
    have hf : f ∈ idealPiece (member p.1 p.2) (m + 1) := by
      rw [piece_mem]
      simp [f, ha, hc, hAa, hBa, hCa, hAc, hBc, hCc]
    change idealPiece (member p.1 p.2) _ = idealPiece (member q.1 q.2) _ at he
    rw [he, piece_mem] at hf
    have h := hf.2
    simp [f, hAa, hBa, hCa, hAc, hBc, hCc] at h
    linear_combination -h

private theorem member_inj : Injective (fun p : k × k => member p.1 p.2) :=
  fun _ _ he => piece_inj 0 (congrArg (fun I : ProjectiveIdeal k 4 => idealPiece I 1) he)

private theorem examples_general [Infinite k] :
    GenerallyOnHilbertSubvariety (examples k) (fun I => IsPurePositiveDimensional I.val) := by
  refine ⟨1, fun d hd => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, d = m+1 := ⟨d-1, by omega⟩
  let U := LinearMap.ker (lineDeg (k := k) m)
  let a := test (k := k) m 2
  have ⟨ha, hAa, hBa, hCa⟩ := test_values (k := k) m 2 (by decide)
  let b := test (k := k) m 3
  let c := test (k := k) m 4
  have ⟨hb, hAb, hBb, hCb⟩ := test_values (k := k) m 3 (by decide)
  have ⟨hc, hAc, hBc, hCc⟩ := test_values (k := k) m 4 (by decide)
  norm_num at hAa hBa hCa hAb hBb hCb hAc hBc hCc
  letI : Module.Finite k (Edeg k m) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 5) k (m+1))
  refine ⟨Module.finrank k U - 1, ?_, ?_⟩
  · change _ ∧ _ ∧ @IsLocallyClosed _ (grassmannZariski k (Edeg k m) (Module.finrank k U - 1)) _ ∧
      @IsIrreducible _ (grassmannZariski k (Edeg k m) (Module.finrank k U - 1)) _
    have hImage : (fun I : ProjectiveIdeal k 4 => idealPiece I (m+1)) '' examples k =
        Set.range (graphChart U (degreeForm 2 m) (degreeForm 3 m) (degreeForm 4 m)) := by
      ext S
      constructor
      · rintro ⟨I, ⟨p, rfl⟩, rfl⟩
        exact ⟨p, (piece_chart m p).symm⟩
      · rintro ⟨p, rfl⟩
        exact ⟨member p.1 p.2, ⟨p, rfl⟩, piece_chart m p⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro I ⟨p, rfl⟩
      rw [piece_chart]
      exact chart_rank U (degreeForm 2 m) (degreeForm 3 m) (degreeForm 4 m) a ha hAa hBa hCa p
    · rintro I ⟨p, rfl⟩ J ⟨q, rfl⟩ he
      exact congrArg (fun t : k × k => member t.1 t.2) (piece_inj m he)
    · rw [hImage]
      exact ⟨chart_locallyClosed U (degreeForm 2 m) (degreeForm 3 m) (degreeForm 4 m)
          a b c ha hb hc hAa hAb hAc hBa hBb hBc hCa hCb hCc,
        chart_irreducible U (degreeForm 2 m) (degreeForm 3 m) (degreeForm 4 m) a ha hAa hBa hCa⟩
  · letI := TopologicalSpace.induced (fun I : examples k => idealPiece I.val (m+1))
      (grassmannZariski k (Edeg k m) (Module.finrank k U - 1))
    refine ⟨Set.univ, isOpen_univ, dense_univ, ?_⟩
    rintro ⟨I, ⟨p, rfl⟩⟩ _
    exact member_pure p.1 p.2

/- A single hypersurface equation gives at most one linear constraint on
the two parameters. -/
private theorem piece_overlap (m : ℕ) (p : k × k) (f : Edeg k m)
    (hf : f ∈ idealPiece (member p.1 p.2) (m+1)) :
    ∃ q : k × k, q ≠ p ∧ f ∈ idealPiece (member q.1 q.2) (m+1) := by
  rw [piece_mem] at hf
  let B := degreeForm 3 m f
  let C := degreeForm 4 m f
  by_cases hz : B = 0 ∧ C = 0
  · refine ⟨(p.1+1, p.2), ?_, ?_⟩
    · intro h
      have he := congrArg Prod.fst h
      change p.1 + 1 = p.1 at he
      exact one_ne_zero (add_left_cancel (show p.1 + 1 = p.1 + 0 by simpa using he))
    · rw [piece_mem]
      exact ⟨hf.1, by simpa [B, C, hz.1, hz.2] using hf.2⟩
  · refine ⟨(p.1+C, p.2-B), ?_, ?_⟩
    · intro h
      apply hz
      have h1 : p.1 + C = p.1 := congrArg Prod.fst h
      have h2 : p.2 - B = p.2 := congrArg Prod.snd h
      exact ⟨by linear_combination -h2, by linear_combination h1⟩
    · rw [piece_mem]
      refine ⟨hf.1, ?_⟩
      change degreeForm 2 m f + (p.1 + C) * B + (p.2 - B) * C = 0
      linear_combination hf.2

private theorem piece_has_point (m : ℕ) (p : k × k) :
    Nonempty (Projectivization k (idealPiece (member p.1 p.2) (m+1))) := by
  let f := test (k := k) m 3 - p.1 • test m 2
  have ⟨ha, hAa, hBa, hCa⟩ := test_values (k := k) m 2 (by decide)
  have ⟨hb, hAb, hBb, hCb⟩ := test_values (k := k) m 3 (by decide)
  norm_num at hAa hBa hCa hAb hBb hCb
  have hf : f ∈ idealPiece (member p.1 p.2) (m+1) := by
    rw [piece_mem]
    simp [f, ha, hb, hAa, hBa, hCa, hAb, hBb, hCb]
  refine ⟨Projectivization.mk k ⟨f, hf⟩ (fun h => ?_)⟩
  have hh := congrArg (fun z : idealPiece (member p.1 p.2) (m+1) => degreeForm 3 m z.val) h
  exact (show (1 : k) ≠ 0 from one_ne_zero) (by simpa [f, hBa, hBb] using hh)

private theorem no_unique (m : ℕ) (I : examples k) :
    ¬ GenerallyContaining I.val (m+1) (fun F =>
      ∀ J : examples k, F.submodule.map (idealPiece I.val (m+1)).subtype ≤
        idealPiece J.val (m+1) → J = I) := by
  obtain ⟨I, p, rfl⟩ := I
  letI := projectiveZariski k (idealPiece (member p.1 p.2) (m+1))
  letI := piece_has_point m p
  rintro ⟨S, hS, hd, hGood⟩
  obtain ⟨F, hF⟩ := hd.nonempty
  obtain ⟨q, hqp, hq⟩ := piece_overlap m p F.rep.val F.rep.property
  let J : examples k := ⟨member q.1 q.2, ⟨q, rfl⟩⟩
  have hContain : F.submodule.map (idealPiece (member p.1 p.2) (m+1)).subtype ≤
      idealPiece J.val (m+1) := by
    rw [F.submodule_eq, Submodule.map_span_le]
    simpa [J] using hq
  exact hqp (member_inj (congrArg Subtype.val (hGood F hF J hContain)))

end MO298268

open MO298268

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_298268.main) := by
  intro h
  let k := AlgebraicClosure (ULift ℚ)
  have hProps : ∀ I ∈ examples k, IsSaturated I ∧ HasHilbertPolynomial I (Polynomial.X + Polynomial.C 2) := by
    rintro I ⟨p, rfl⟩
    exact ⟨member_sat p.1 p.2, member_hp p.1 p.2⟩
  obtain ⟨D, hD⟩ := h k 4 (by decide) _ (examples k) hProps examples_general
  obtain ⟨M, hM⟩ := hD (D+1) (by omega)
  obtain ⟨r, _, hGen⟩ := hM M le_rfl
  letI := TopologicalSpace.induced (fun I : examples k => idealPiece I.val M)
    (grassmannZariski k (grading k 4 M) r)
  letI : Nonempty (examples k) := ⟨⟨member 0 0, ⟨(0,0), rfl⟩⟩⟩
  obtain ⟨S, _, hDense, hGood⟩ := hGen
  obtain ⟨I, hI⟩ := hDense.nonempty
  exact no_unique D I (hGood I hI)
