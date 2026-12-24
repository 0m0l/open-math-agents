import OMAStatements.S_one_parameter_module_pencils

/-!
We show that every infinite pencil of intermediate invariant subspaces contains a
positive-dimensional irreducible component. Two members recover the endpoints,
so there are only finitely many pencils. An uncovered immediate successor is
unique, which reduces the rest to finite induction.
-/

open OMA.S_one_parameter_module_pencils
open Module TopologicalSpace IsLocalRing

noncomputable section
namespace IntervalCover
section Curves

variable {T : Type*} [TopologicalSpace T]

lemma noThree (hd : topologicalKrullDim T ≤ 1)
    (a b c : IrreducibleCloseds T) (hab : a < b) (hbc : b < c) : False := by
  let p : LTSeries (IrreducibleCloseds T) := ⟨2, ![a,b,c], by
    intro i
    fin_cases i
    · exact hab
    · exact hbc⟩
  have h := (Order.LTSeries.length_le_krullDim p).trans hd
  change ((2 : ℕ) : WithBot ℕ∞) ≤ 1 at h
  norm_num at h

lemma componentInside [NoetherianSpace T]
    (hpts : ∀ x : T, IsClosed ({x} : Set T)) (hd : topologicalKrullDim T ≤ 1)
    (s : Set T) (hc : IsClosed s) (hs : s.Infinite) :
    ∃ C ∈ irreducibleComponents T, C ⊆ s ∧ C.Nontrivial := by
  obtain ⟨F, hF, cl, ir, he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  obtain ⟨B, hB, hi⟩ : ∃ B ∈ F, B.Infinite := by
    by_contra! h
    exact hs (he.symm ▸ hF.sUnion h)
  obtain ⟨C,hC,bc⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible B (ir B hB)
  have bs : B ⊆ s := he.symm ▸ Set.subset_sUnion_of_mem hB
  refine ⟨C, hC, ?_, hi.nontrivial.mono bc⟩
  suffices C ⊆ B from this.trans bs
  by_contra h
  obtain ⟨x,hx⟩ := hi.nonempty
  refine noThree hd ⟨{x},isIrreducible_singleton,hpts x⟩ ⟨B,ir B hB,cl B hB⟩
    ⟨C,hC.1,isClosed_of_mem_irreducibleComponents C hC⟩ ?_ ⟨bc,h⟩
  exact ⟨Set.singleton_subset_iff.mpr hx, fun h' => hi ((Set.finite_singleton x).subset h')⟩

/-- A family of infinite closed subsets of a Noetherian curve with pairwise
intersections of size at most one has finite index set. -/
lemma finiteFamily [NoetherianSpace T]
    (hpts : ∀ x : T, IsClosed ({x} : Set T)) (hd : topologicalKrullDim T ≤ 1)
    {ι : Type*} (s : Set ι) (F : ι → Set T)
    (cl : ∀ i ∈ s, IsClosed (F i)) (inf : ∀ i ∈ s, (F i).Infinite)
    (dist : ∀ i ∈ s, ∀ j ∈ s, (F i ∩ F j).Nontrivial → i = j) :
    s.Finite := by
  classical
  choose! C hm hs hn using fun i hi => componentInside hpts hd (F i) (cl i hi) (inf i hi)
  apply Set.Finite.of_injOn (f := C) (t := irreducibleComponents T) hm _
    NoetherianSpace.finite_irreducibleComponents
  intro i hi j hj eq
  apply dist i hi j hj
  exact (hn i hi).mono (Set.subset_inter (hs i hi) (eq.symm ▸ hs j hj))

end Curves

variable {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
  [FiniteDimensional K M]


section Projection

variable {d : ℕ}

instance frameTopology : TopologicalSpace (Presentation K A M d) :=
  TopologicalSpace.induced (fun p => asPoint K M p.proj) inferInstance

omit [FiniteDimensional K M] in
lemma present (N : Submodule K M) :
    ∃ P : M →ₗ[K] M, (∀ x, P x ∈ N) ∧ (∀ x ∈ N, P x = x) := by
  obtain ⟨L,h⟩ := N.exists_isCompl
  exact ⟨N.projection L h, Submodule.projection_apply_mem h,
    fun _ hx => Submodule.projection_apply_of_mem_left h hx⟩

lemma noeth : NoetherianSpace (Stratum K A M d) := by
  let π : Presentation K A M d → Stratum K A M d := Presentation.pt
  have : NoetherianSpace (Presentation K A M d) :=
    (Topology.IsInducing.induced (fun p : Presentation K A M d => asPoint K M p.proj)).noetherianSpace
  refine noetherianSpace_of_surjective π continuous_coinduced_rng ?_
  intro X
  obtain ⟨P,h,f⟩ := present (X.val.restrictScalars K)
  exact ⟨⟨X,P,h,f⟩,rfl⟩

lemma affineClosed (L : (M →ₗ[K] M) →ₗ[K] K) (a : K) :
    IsClosed {p : Presentation K A M d | L p.proj = a} := by
  let b := finBasis K (M →ₗ[K] M)
  let f : MvPolynomial (Fin (finrank K (M →ₗ[K] M))) K :=
    (∑ i, MvPolynomial.X i * MvPolynomial.C (L (b i))) - MvPolynomial.C a
  refine isClosed_induced_iff.mpr ⟨_,PrimeSpectrum.isClosed_zeroLocus {f},?_⟩
  ext p
  rw [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  change MvPolynomial.eval (b.repr p.proj) f = 0 ↔ L p.proj = a
  have he := congrArg L (b.sum_repr p.proj)
  simp only [map_sum, map_smul, smul_eq_mul] at he
  simp only [f, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    he, sub_eq_zero]

lemma vectorClosed (L : (M →ₗ[K] M) →ₗ[K] M) (a : M) :
    IsClosed {p : Presentation K A M d | L p.proj = a} := by
  let b := finBasis K M
  have he : {p : Presentation K A M d | L p.proj = a} =
      ⋂ i, {p | (b.coord i).comp L p.proj = b.coord i a} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, LinearMap.comp_apply]
    exact ⟨fun h i => congrArg (b.coord i) h, fun h => b.repr.injective (Finsupp.ext h)⟩
  rw [he]
  exact isClosed_iInter fun i => affineClosed _ _

def sectionSet (d : ℕ) (N L : Submodule A M) : Set (Stratum K A M d) :=
  {X | N ≤ X.val ∧ X.val ≤ L}

lemma closedSection (N L : Submodule A M) :
    IsClosed (sectionSet (K := K) d N L) := by
  obtain ⟨Q,hQ,fQ⟩ := present (L.restrictScalars K)
  apply isClosed_coinduced.mpr
  let ev : M → (M →ₗ[K] M) →ₗ[K] M := fun x => LinearMap.applyₗ x
  have he : (Presentation.pt (K := K) (A := A) (M := M) (d := d)) ⁻¹'
      (sectionSet d N L) =
      (⋂ y : N, {p | ev y p.proj = (y : M)}) ∩
      (⋂ x : M, {p | (Q.comp (ev x) - ev x) p.proj = 0}) := by
    ext p
    simp only [Set.mem_preimage, sectionSet, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
    change (N ≤ p.pt.val ∧ p.pt.val ≤ L) ↔
      (∀ y : N, p.proj y = y.val) ∧ ∀ x, Q (p.proj x) = p.proj x
    constructor
    · exact fun h => ⟨fun y => p.fix _ (h.1 y.2), fun x => fQ _ (h.2 (p.mem x))⟩
    · rintro ⟨hl,hu⟩
      constructor
      · intro y hy
        have hh : p.proj y = y := hl ⟨y,hy⟩
        exact hh ▸ p.mem y
      · intro x hx
        have hh := hu x
        rw [p.fix x hx] at hh
        exact hh ▸ (show Q x ∈ L from hQ x)
  rw [he]
  exact (isClosed_iInter fun _ => vectorClosed _ _).inter
    (isClosed_iInter fun _ => vectorClosed _ _)

lemma closedPoint (X : Stratum K A M d) : IsClosed ({X} : Set (Stratum K A M d)) := by
  convert closedSection (K := K) (d := d) X.val X.val using 1
  ext Y
  simp only [Set.mem_singleton_iff, sectionSet, Set.mem_ofPred_eq]
  exact ⟨fun h => h ▸ ⟨le_rfl,le_rfl⟩, fun h => Subtype.ext (le_antisymm h.2 h.1)⟩

end Projection

abbrev dimK (k : Type*) [Field k] [Module k M] [Algebra k A] [IsScalarTower k A M]
    (X : Submodule A M) : ℕ := finrank k (X.restrictScalars k)

section Algebra

lemma subdim {X Y : Submodule A M} (h : X ≤ Y) : dimK K X ≤ dimK K Y :=
  Submodule.finrank_mono ((Submodule.restrictScalars_le K).2 h)

lemma subdimStrict {X Y : Submodule A M} (h : X < Y) : dimK K X < dimK K Y :=
  Submodule.finrank_lt_finrank_of_lt ((Submodule.restrictScalars_lt K).2 h)

lemma subeq {X Y : Submodule A M} (h : X ≤ Y) (he : dimK K Y ≤ dimK K X) : X = Y :=
  (Submodule.restrictScalars_injective K A M)
    (Submodule.eq_of_le_of_finrank_le ((Submodule.restrictScalars_le K).2 h) he)

lemma dimIdentity (X Y : Submodule A M) :
    dimK K (X ⊔ Y) + dimK K (X ⊓ Y) = dimK K X + dimK K Y := by
  unfold dimK
  erw [Submodule.restrictScalars_sup K X Y, Submodule.restrictScalars_inf K X Y]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _

lemma between (U W : Submodule K M) (h : U ≤ W) (r : ℕ)
    (hu : finrank K U ≤ r) (hw : r ≤ finrank K W) :
    ∃ V : Submodule K M, U ≤ V ∧ V ≤ W ∧ finrank K V = r := by
  induction r, hu using Nat.le_induction with
  | base => exact ⟨U,le_rfl,h,rfl⟩
  | succ r _ ih =>
    obtain ⟨V,hV,vw,dv⟩ := ih (by omega)
    have vlt : V < W := lt_of_le_of_ne vw fun he => by rw [he] at dv; omega
    obtain ⟨x,hx,hn⟩ := SetLike.exists_of_lt vlt
    refine ⟨V ⊔ Submodule.span K {x}, hV.trans le_sup_left, sup_le vw ?_, ?_⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    · rw [Submodule.finrank_sup_span_singleton hn,dv]

variable [IsLocalRing A] [FiniteDimensional K A] [IsAlgClosed K]

/-- The residue action is scalar because K is algebraically closed. -/
lemma scalarResidue (a : A) : ∃ c : K, a - algebraMap K A c ∈ maximalIdeal A := by
  let I := maximalIdeal A
  obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := K) (K := A ⧸ I)).2 (Ideal.Quotient.mk I a)
  refine ⟨c, (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp ?_⟩
  rw [map_sub, sub_eq_zero]
  exact hc.symm

omit [FiniteDimensional K M] in
/-- Between the radical of L and L itself every K-subspace is an A-submodule. -/
lemma liftStable {L : Submodule A M} (V : Submodule K M)
    (hl : (maximalIdeal A • L).restrictScalars K ≤ V)
    (hu : V ≤ L.restrictScalars K) :
    ∃ X : Submodule A M, X.restrictScalars K = V := by
  have hstable : ∀ (a : A) (x : M), x ∈ V → a • x ∈ V := by
    intro a x hx
    obtain ⟨c,hc⟩ := scalarResidue (K := K) a
    have hx' : x ∈ L := hu hx
    have hb : (a - algebraMap K A c) • x ∈ maximalIdeal A • L :=
      Submodule.smul_mem_smul (R := A) (A := A) (I := maximalIdeal A) (N := L) hc hx'
    have hm : (a - algebraMap K A c) • x ∈ V := hl hb
    rw [sub_smul,algebraMap_smul] at hm
    exact (V.sub_mem_iff_left (V.smul_mem c hx)).mp hm
  let X : Submodule A M := { toAddSubmonoid := V.toAddSubmonoid, smul_mem' := hstable }
  exact ⟨X, SetLike.ext fun _ => Iff.rfl⟩

omit [FiniteDimensional K A] [IsAlgClosed K] in
include K in
lemma nak {L N : Submodule A M} (hf : L ≤ N ⊔ maximalIdeal A • L) : L ≤ N :=
  Submodule.le_of_le_smul_of_le_jacobson_bot
    (Submodule.FG.of_restrictScalars K (IsNoetherian.noetherian _))
    (maximalIdeal_le_jacobson ⊥) hf

omit [FiniteDimensional K A] [IsAlgClosed K] in
lemma radicalLe {L N : Submodule A M} (hn : N ≤ L) (hd : dimK K L = dimK K N + 1) :
    maximalIdeal A • L ≤ N := by
  by_contra h
  have h' : N < N ⊔ maximalIdeal A • L :=
    lt_of_le_not_ge le_sup_left (fun he => h (le_sup_right.trans he))
  have hd' := subdimStrict (K := K) h'
  have he := subeq (K := K) (sup_le hn (Submodule.smul_le_right :
    maximalIdeal A • L ≤ L)) (by omega)
  have hl := subdim (K := K) (nak (K := K) he.ge)
  omega

lemma predecessor (X : Submodule A M) (d : ℕ) (hd : dimK K X = d+1) :
    ∃ Y : Submodule A M, Y ≤ X ∧ dimK K Y = d := by
  have hlt : maximalIdeal A • X < X := by
    apply lt_of_le_not_ge Submodule.smul_le_right
    intro h
    have hX := nak (K := K) (N := ⊥) (h.trans le_sup_right)
    have he := subdim (K := K) hX
    unfold dimK at he
    erw [Submodule.restrictScalars_bot, finrank_bot K M] at he
    unfold dimK at hd
    omega
  have hh := subdimStrict (K := K) hlt
  obtain ⟨V,hl,hu,hV⟩ := between _ _ ((Submodule.restrictScalars_le K).2 hlt.le)
    d (by unfold dimK at *; omega) (by unfold dimK at *; omega)
  obtain ⟨Y,hy⟩ := liftStable V hl hu
  exact ⟨Y, (Submodule.restrictScalars_le K).1 (hy.symm ▸ hu), by unfold dimK; rw [hy,hV]⟩

end Algebra

section Pencils

variable {d : ℕ} {N X Z : Submodule A M}

lemma meetJoin (hX : N ≤ X) (hZ : N ≤ Z) (dn : dimK K N = d)
    (dx : dimK K X = d+1) (dz : dimK K Z = d+1) (ne : X ≠ Z) :
    X ⊓ Z = N ∧ dimK K (X ⊔ Z) = d + 2 := by
  have hi : X ⊓ Z < X := by
    refine lt_of_le_not_ge inf_le_left ?_
    exact fun h => ne (subeq (K := K) (h.trans inf_le_right) (by omega))
  have hd := subdimStrict (K := K) hi
  have he := subeq (K := K) (le_inf hX hZ) (by omega)
  have hf := dimIdentity (K := K) X Z
  rw [← he] at hf
  exact ⟨he.symm, by omega⟩

def Pencils (K : Type*) [Field K] [Module K M] [Algebra K A] [IsScalarTower K A M]
    (d : ℕ) : Set (Submodule A M × Submodule A M) :=
  {p | dimK K p.1 = d ∧ dimK K p.2 = d + 2 ∧ p.1 ≤ p.2 ∧
    (sectionSet (K := K) (d+1) p.1 p.2).Infinite}

lemma recover (p : Submodule A M × Submodule A M) (hp : p ∈ Pencils K d)
    (x y : Stratum K A M (d+1)) (hxy : x ≠ y)
    (hx : x ∈ sectionSet (d+1) p.1 p.2) (hy : y ∈ sectionSet (d+1) p.1 p.2) :
    p = (x.val ⊓ y.val, x.val ⊔ y.val) := by
  have h := meetJoin hx.1 hy.1 hp.1 x.property y.property (fun e => hxy (Subtype.ext e))
  exact Prod.ext h.1.symm (subeq (K := K) (sup_le hx.2 hy.2) (hp.2.1.trans h.2.symm).le).symm

lemma finitePencils (h : OneParameter K A M) (d : ℕ) :
    (Pencils K d (A := A) (M := M)).Finite := by
  have : NoetherianSpace (Stratum K A M (d+1)) := noeth
  apply finiteFamily closedPoint (h (d+1)) _ (fun p => sectionSet (d+1) p.1 p.2)
    (fun p _ => closedSection _ _) (fun _ hp => hp.2.2.2)
  rintro p hp q hq ⟨x,hx,y,hy,ne⟩
  exact (recover p hp x y ne hx.1 hy.1).trans (recover q hq x y ne hx.2 hy.2).symm

variable [IsLocalRing A] [FiniteDimensional K A] [IsAlgClosed K]

/-- Two different successors of N span a full pencil. The members through
z + t x give an affine chart of distinct intermediate submodules. -/
lemma pencilOfPair (hX : N ≤ X) (hZ : N ≤ Z) (dn : dimK K N = d)
    (dx : dimK K X = d+1) (dz : dimK K Z = d+1) (ne : X ≠ Z) :
    (N, X ⊔ Z) ∈ Pencils K d := by
  have h := meetJoin hX hZ dn dx dz ne
  refine ⟨dn,h.2,hX.trans le_sup_left,?_⟩
  have hnx : N < X := lt_of_le_of_ne hX fun e => by rw [e] at dn; omega
  obtain ⟨x,hx,hxn⟩ := SetLike.exists_of_lt hnx
  have hzx : ¬ Z ≤ X := fun hz => ne (subeq (K := K) hz (by omega)).symm
  obtain ⟨z,hz,hzx⟩ := SetLike.not_le_iff_exists.mp hzx
  have hm : maximalIdeal A • (X ⊔ Z) ≤ N := by
    rw [Submodule.smul_sup]
    exact sup_le (radicalLe (K := K) hX (by omega)) (radicalLe (K := K) hZ (by omega))
  let v : K → M := fun t => z + t • x
  have hv (t : K) : v t ∉ X := by
    intro ht
    have ht' : t • x ∈ X := (X.restrictScalars K).smul_mem t hx
    exact hzx ((X.add_mem_iff_left ht').mp ht)
  have choosePoint (t : K) : ∃ P : Stratum K A M (d+1),
      P ∈ sectionSet (d+1) N (X ⊔ Z) ∧ v t ∈ P.val := by
    let W := N.restrictScalars K ⊔ Submodule.span K {v t}
    have hw : N.restrictScalars K ≤ W := le_sup_left
    have hv' : v t ∈ (X ⊔ Z : Submodule A M) :=
      (X ⊔ Z).add_mem ((le_sup_right : Z ≤ X ⊔ Z) hz)
        (((X ⊔ Z : Submodule A M).restrictScalars K).smul_mem t ((le_sup_left : X ≤ X ⊔ Z) hx))
    have wu : W ≤ (X ⊔ Z : Submodule A M).restrictScalars K :=
      sup_le ((Submodule.restrictScalars_le K).2 (hX.trans le_sup_left))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv'))
    have dd : finrank K W = d+1 :=
      (Submodule.finrank_sup_span_singleton
        (p := N.restrictScalars K) (v := v t) (fun a => hv t (hX a))).trans
        (congrArg (· + 1) dn)
    obtain ⟨P,hP⟩ := liftStable W (((Submodule.restrictScalars_le K).2 hm).trans hw) wu
    refine ⟨⟨P, by rw [hP,dd]⟩, ⟨(Submodule.restrictScalars_le K).1 (hP.symm ▸ hw),
      (Submodule.restrictScalars_le K).1 (hP.symm ▸ wu)⟩, ?_⟩
    change v t ∈ P.restrictScalars K
    rw [hP]
    exact (le_sup_right : Submodule.span K {v t} ≤ W) (Submodule.subset_span rfl)
  choose P hp hvp using choosePoint
  have inj : Function.Injective P := by
    intro s t e
    by_contra hst
    have hvs : v s ∈ (P t).val := e ▸ hvp s
    have hm' := (P t).val.sub_mem hvs (hvp t)
    simp only [v,add_sub_add_left_eq_sub,← sub_smul] at hm'
    have hx' : x ∈ (P t).val :=
      ((P t).val.restrictScalars K).smul_mem_iff (sub_ne_zero.mpr hst) |>.mp hm'
    have ne' : X ≠ (P t).val := fun eq => hv t (eq.symm ▸ hvp t)
    have hi := (meetJoin hX (hp t).1 dn dx (P t).property ne').1
    exact hxn (hi ▸ (show x ∈ X ⊓ (P t).val from ⟨hx,hx'⟩))
  exact (Set.infinite_range_of_injective inj).mono (Set.range_subset_iff.mpr hp)

end Pencils

section Cover

def allIntervals (k : Type*) [Field k] [Module k M] [Algebra k A] [IsScalarTower k A M] :
    Set (Submodule A M × Submodule A M) :=
  ⋃ d ∈ Set.Iic (finrank k M), Pencils k d

def Outside (k : Type*) [Field k] [Module k M] [Algebra k A] [IsScalarTower k A M]
    (X : Submodule A M) : Prop :=
  ∀ p ∈ allIntervals k, p.1 ≤ X → X ≤ p.2 → False

omit [FiniteDimensional K M] in
lemma intervalData {p : Submodule A M × Submodule A M} (hp : p ∈ allIntervals K) :
    p.1 ≤ p.2 ∧ dimK K p.2 = dimK K p.1 + 2 := by
  obtain ⟨d,_,h⟩ := Set.mem_iUnion₂.mp hp
  exact ⟨h.2.2.1, by rw [h.1,h.2.1]⟩

lemma finiteIntervals (h : OneParameter K A M) :
    (allIntervals K (A := A) (M := M)).Finite :=
  (Set.finite_Iic _).biUnion fun d _ => finitePencils h d

variable [IsLocalRing A] [FiniteDimensional K A] [IsAlgClosed K]

/-- Any immediate successor not in an interval is unique. -/
lemma uniqueOutside {X Y Z : Submodule A M} (ho : Outside K X)
    (h : Y ≤ X) (hx : dimK K X = dimK K Y + 1)
    (h' : Y ≤ Z) (hz : dimK K Z = dimK K Y + 1) : X = Z := by
  by_contra he
  have hI : (Y, X ⊔ Z) ∈ allIntervals K := by
    exact Set.mem_iUnion₂.mpr ⟨dimK K Y, Submodule.finrank_le _, pencilOfPair h h' rfl hx hz he⟩
  exact ho _ hI h le_sup_left

/-- If Y is strictly between endpoints of an interval, its upper endpoint
already supplies a successor. This rules out a successor outside the cover. -/
lemma predLocation {X Y : Submodule A M} (ho : Outside K X)
    (h : Y ≤ X) (hx : dimK K X = dimK K Y + 1) :
    Outside K Y ∨ Y ∈ Prod.fst '' allIntervals K ∪ Prod.snd '' allIntervals K := by
  by_cases hy : Outside K Y
  · exact Or.inl hy
  unfold Outside at hy
  push Not at hy
  obtain ⟨p,hp,lo,hi,_⟩ := hy
  by_cases a : p.1 = Y
  · exact Or.inr (Or.inl ⟨p,hp,a⟩)
  by_cases b : p.2 = Y
  · exact Or.inr (Or.inr ⟨p,hp,b⟩)
  have da := subdimStrict (K := K) (lt_of_le_of_ne lo a)
  have db := subdimStrict (K := K) (lt_of_le_of_ne hi (Ne.symm b))
  have e := (intervalData hp).2
  have he := uniqueOutside ho h hx hi (by omega)
  exact False.elim (ho p hp (lo.trans h) he.le)

lemma finiteOutsideRank (h : OneParameter K A M) (d : ℕ) :
    {X : Submodule A M | Outside K X ∧ dimK K X = d}.Finite := by
  classical
  induction d with
  | zero =>
    apply (Set.finite_singleton (⊥ : Submodule A M)).subset
    rintro X ⟨_,hd⟩
    exact (subeq (K := K) bot_le (hd.le.trans (Nat.zero_le _))).symm
  | succ d ih =>
    let s := {X : Submodule A M | Outside K X ∧ dimK K X = d+1}
    have pred : ∀ X ∈ s, ∃ Y : Submodule A M, Y ≤ X ∧ dimK K Y = d :=
      fun X hX => predecessor X d hX.2
    choose! f hf df using pred
    have hi := finiteIntervals h
    apply Set.Finite.of_injOn (f := f) _ _ (ih.union ((hi.image Prod.fst).union (hi.image Prod.snd)))
    · intro X hX
      have dx := hX.2
      have de := df X hX
      rcases predLocation hX.1 (hf X hX) (dx.trans (congrArg (· + 1) de.symm)) with ha | hb
      · exact Or.inl ⟨ha,de⟩
      · exact Or.inr hb
    · intro X hX Z hZ he
      have dx := hX.2
      have dz := hZ.2
      have de := df X hX
      exact uniqueOutside hX.1 (hf X hX) (dx.trans (congrArg (· + 1) de.symm))
        (he.symm ▸ hf Z hZ) (dz.trans (congrArg (· + 1) de.symm))

lemma finiteOutside (h : OneParameter K A M) :
    {X : Submodule A M | Outside K X}.Finite := by
  have hf := (Set.finite_Iic (finrank K M)).biUnion fun d _ => finiteOutsideRank h d
  exact hf.subset fun X hX =>
    Set.mem_iUnion₂.mpr ⟨dimK K X,Submodule.finrank_le _,hX,rfl⟩

end Cover

end IntervalCover
end

open IntervalCover

theorem OMA.solution : type_of% @OMA.S_one_parameter_module_pencils.main := by
  intro k R V _ _ _ _ _ _ _ _ _ _ _ _ h
  refine ⟨allIntervals k, {X | Outside k X}, finiteIntervals h, finiteOutside h,
    fun _ hp => intervalData hp, ?_⟩
  intro X
  by_cases ho : Outside k X
  · exact Or.inl ho
  unfold Outside at ho
  push Not at ho
  exact Or.inr (by simpa only [and_true] using ho)
