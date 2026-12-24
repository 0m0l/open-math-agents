import OMAStatements.S_mo_342482
import Mathlib
open OMA.S_mo_342482 Matrix Module
namespace Descent
noncomputable section
variable {n : ℕ} {E L G : Type} [Field E] [Field L] [Algebra E L] [Group G]
abbrev M (n : ℕ) (L : Type) := Matrix (Fin n) (Fin n) L
variable {ρ : G →* Matrix.GeneralLinearGroup (Fin n) L}

lemma gen (E : Type) [Field E] [Algebra E L] (ρ : G →* GL (Fin n) L) (g : G) :
    (ρ g).val ∈ repAlgebra E ρ := Algebra.subset_adjoin ⟨g,rfl⟩

lemma full (E : Type) [Field E] [Algebra E L] (h : IsAbsIrred ρ) :
    Submodule.span L (repAlgebra E ρ : Set (M n L)) = ⊤ := by
  apply top_unique
  rw [← show Submodule.span L (Set.range fun g => (ρ g).val) = ⊤ from h]
  exact Submodule.span_mono (Set.range_subset_iff.mpr (gen E ρ))

lemma trA (t : HasTraceIn E ρ) {x : M n L} (hx : x ∈ repAlgebra E ρ) :
    trace x ∈ (algebraMap E L).range := by
  let S : Submonoid (M n L) := {
    carrier := Set.range fun g => (ρ g).val
    one_mem' := ⟨1,by simp⟩
    mul_mem' := by rintro _ _ ⟨g,rfl⟩ ⟨k,rfl⟩; exact ⟨g*k,by simp⟩ }
  change x ∈ (Algebra.adjoin E (S : Set (M n L))).toSubmodule at hx
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,rfl⟩ := hy
    obtain ⟨c,hc⟩ := t g
    exact ⟨c,hc.symm⟩
  | zero => simp
  | add x y _ _ h k => rw [trace_add]; exact add_mem h k
  | smul a x _ h =>
    rw [trace_smul, Algebra.smul_def]
    exact mul_mem (show algebraMap E L a ∈ (algebraMap E L).range from ⟨a,rfl⟩) h

lemma dim (h : IsAbsIrred ρ) (t : HasTraceIn E ρ) :
    finrank E (repAlgebra E ρ) = n*n := by
  let p : M n L →ₗ[L] M n L →ₗ[L] L :=
    LinearMap.mk₂ L (fun x y => trace (x*y))
      (by intros; simp [add_mul]) (by intros; simp)
      (by intros; simp [mul_add]) (by intros; simp)
  have : p.IsPerfPair := LinearMap.IsPerfPair.of_injective
    (fun x y e => ext_iff_trace_mul_right.mpr fun z => DFunLike.congr_fun e z)
    (fun x y e => ext_iff_trace_mul_left.mpr fun z => DFunLike.congr_fun e z)
  obtain ⟨k,b,c,_⟩ := p.exists_basis_basis_of_span_eq_top_of_mem_algebraMap
    (repAlgebra E ρ).toSubmodule (repAlgebra E ρ).toSubmodule (full E h) (full E h)
    (fun _ hx _ hy => trA t ((repAlgebra E ρ).mul_mem hx hy))
  change finrank E (repAlgebra E ρ).toSubmodule = _
  rw [finrank_eq_card_basis c, ← finrank_eq_card_basis b]
  simp [M, Module.finrank_matrix]

lemma center (h : IsAbsIrred ρ) (t : HasTraceIn E ρ) (x : repAlgebra E ρ)
    (hx : ∀ y, x*y = y*x) : ∃ c : E, x = algebraMap E (repAlgebra E ρ) c := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl he => exact ⟨0, Subtype.ext (Subsingleton.elim _ _)⟩
  | inr hn =>
    obtain ⟨i⟩ := hn
    have com (z : M n L) : x.val*z = z*x.val := by
      have hz : z ∈ Submodule.span L (repAlgebra E ρ : Set (M n L)) := by rw [full E h]; trivial
      induction hz using Submodule.span_induction with
      | mem y hy => exact congrArg Subtype.val (hx ⟨y,hy⟩)
      | zero => simp
      | add a b _ _ ha hb => simp [add_mul,mul_add,ha,hb]
      | smul a b _ hb => simp [hb]
    have eq : x.val = x.val i i • (1 : M n L) := by
      ext j k
      have e := congrArg (fun m : M n L => m i k) (com (single i j 1))
      by_cases jk : k = j
      · subst k; simpa using e.symm
      · simpa [mul_single_apply_of_ne _ _ _ _ _ jk,one_apply,Ne.symm jk] using e.symm
    have ex : ∃ g, trace (ρ g).val ≠ 0 := by
      by_contra! no
      have hz : single i i (1:L) ∈ Submodule.span L (Set.range fun g => (ρ g).val) :=
        h.symm ▸ Submodule.mem_top
      suffices trace (single i i (1:L)) = 0 by simp at this
      generalize single i i (1:L) = z at *
      induction hz using Submodule.span_induction with
      | mem y hy => obtain ⟨g,rfl⟩ := hy; exact no g
      | zero => simp
      | add a b _ _ ha hb => simp [ha,hb]
      | smul a b _ hb => simp [hb]
    obtain ⟨g,hg⟩ := ex
    obtain ⟨a,ha⟩ := t g
    obtain ⟨b,hb⟩ := trA t ((repAlgebra E ρ).mul_mem x.property (gen E ρ g))
    rw [eq,smul_mul_assoc,one_mul,trace_smul,smul_eq_mul] at hb
    refine ⟨b/a, Subtype.ext ?_⟩
    change x.val = algebraMap E (M n L) (b/a)
    rw [eq,Algebra.algebraMap_eq_smul_one, ← algebraMap_smul L (b/a : E),
      map_div₀, hb, ← ha, mul_div_cancel_right₀ _ hg]

lemma traces (k : IsConjugableInto E ρ) : HasTraceIn E ρ := by
  obtain ⟨P,hP⟩ := k
  intro g
  obtain ⟨m,hm⟩ := hP g
  refine ⟨trace m.val,?_⟩
  have e := congrArg trace hm
  rw [trace_mul_cycle, ← coe_units_inv, Units.inv_mul, one_mul] at e
  simpa [trace, map_sum] using e

lemma split (h : IsAbsIrred ρ) (t : HasTraceIn E ρ) (k : IsConjugableInto E ρ) :
    Nonempty (repAlgebra E ρ ≃ₐ[E] M n E) := by
  obtain ⟨P,hP⟩ := k
  let f : M n E →ₐ[E] M n L := (Algebra.ofId E L).mapMatrix
  have inj : Function.Injective f := by
    intro x y e
    ext i j
    exact (algebraMap E L).injective (congrArg (fun z : M n L => z i j) e)
  let c : M n L →ₐ[E] M n L := {
    toFun := fun x => P.val*x*(P⁻¹).val
    map_zero' := by simp
    map_one' := by simp
    map_add' := by intros; simp [mul_add,add_mul]
    map_mul' := by intros; simp [← mul_assoc]
    commutes' := by intro r; rw [← Algebra.commutes, mul_assoc]; simp }
  have le : repAlgebra E ρ ≤ f.range.comap c := by
    apply Algebra.adjoin_le
    rintro _ ⟨g,rfl⟩
    obtain ⟨m,hm⟩ := hP g
    rw [← coe_units_inv] at hm
    exact ⟨m.val,hm.symm⟩
  let d := (AlgEquiv.ofInjective f inj).symm.toAlgHom.comp
    ((c.comp (repAlgebra E ρ).val).codRestrict f.range (fun x => le x.property))
  have di : Function.Injective d := by
    intro x y e
    have e' := Subtype.ext_iff.mp ((AlgEquiv.ofInjective f inj).symm.injective e)
    change P.val*x.val*(P⁻¹).val = P.val*y.val*(P⁻¹).val at e'
    apply Subtype.ext
    simpa [mul_assoc] using congrArg (fun z : M n L => (P⁻¹).val * (z * P.val)) e'
  cases isEmpty_or_nonempty (Fin n) with
  | inl he => exact ⟨AlgEquiv.ofBijective d ⟨di,fun y => ⟨0,Subsingleton.elim _ _⟩⟩⟩
  | inr hn =>
    have hd := dim h t
    have : FiniteDimensional E (repAlgebra E ρ) :=
      Module.finite_of_finrank_pos (by rw [hd]; have := Fin.pos_iff_nonempty.mpr hn; positivity)
    exact ⟨AlgEquiv.ofBijective d ⟨di,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := d.toLinearMap)
        (by rw [hd]; simp [M, Module.finrank_matrix])).mp di⟩⟩

lemma descend (U : Submodule E (Fin n → L))
    (b : Basis (Fin n) L (Fin n → L)) (c : Basis (Fin n) E U)
    (bc : ∀ i, b i = (c i).val)
    (stable : ∀ g, ∀ v ∈ U, (ρ g).val *ᵥ v ∈ U) : IsConjugableInto E ρ := by
  let d := Pi.basisFun L (Fin n)
  let P : GL (Fin n) L := ⟨b.toMatrix d, d.toMatrix b,
    by rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self],
    by rw [Basis.toMatrix_mul_toMatrix,Basis.toMatrix_self]⟩
  let f : M n E →ₐ[E] M n L := (Algebra.ofId E L).mapMatrix
  have inj : Function.Injective f := by
    intro x y e
    ext i j
    exact (algebraMap E L).injective (congrArg (fun z : M n L => z i j) e)
  let v (g : G) (j : Fin n) : U := ⟨_,stable g _ (c j).property⟩
  let m (g : G) := c.toMatrix (v g)
  have eq (g : G) : P.val * (ρ g).val * (P⁻¹).val = f (m g) := by
    have e : (ρ g).val * (P⁻¹).val = (P⁻¹).val * f (m g) := by
      change (ρ g).val * d.toMatrix b = d.toMatrix b * (m g).map (algebraMap E L)
      ext i j
      simp only [mul_apply,d,Basis.toMatrix_apply,Pi.basisFun_repr,map_apply,bc,m]
      have hv := congrArg (fun z : U => z.val i) (c.sum_repr (v g j))
      simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,
        Algebra.smul_def] at hv
      simpa [v,mulVec,dotProduct,mul_comm] using hv.symm
    rw [mul_assoc,e,← mul_assoc,Units.mul_inv,one_mul]
  have inv (g : G) : m g * m g⁻¹ = 1 := by
    apply inj
    rw [map_mul,← eq,← eq,map_one]
    have e : (ρ g).val * (ρ g⁻¹).val = 1 := by rw [← Units.val_mul,← map_mul]; simp
    simp only [mul_assoc,Units.inv_mul_cancel_left]
    rw [← mul_assoc (ρ g).val,e,one_mul,Units.mul_inv]
  refine ⟨P,fun g => ⟨⟨m g,m g⁻¹, inv g, by simpa using inv g⁻¹⟩,?_⟩⟩
  rw [← coe_units_inv]
  exact eq g

lemma rankOne (h : IsAbsIrred ρ) (t : HasTraceIn E ρ)
    (r : ∃ e ∈ repAlgebra E ρ, IsRankOneIdempotent e) : IsConjugableInto E ρ := by
  obtain ⟨e,he,_,u,w,hw,rfl⟩ := r
  change vecMulVec u w ∈ repAlgebra E ρ at he
  let A := (repAlgebra E ρ).toSubmodule
  let f : M n L →ₗ[L] (Fin n → L) :=
    ⟨⟨fun x => x *ᵥ u,fun _ _ => add_mulVec _ _ _⟩,fun a x => smul_mulVec a x u⟩
  let g : M n L →ₗ[L] (Fin n → L) :=
    ⟨⟨fun x => w ᵥ* x,fun _ _ => vecMul_add _ _ _⟩,fun a x => vecMul_smul w a x⟩
  have span (l : M n L →ₗ[L] (Fin n → L)) (hl : Function.Surjective l) :
      Submodule.span L (A.map (l.restrictScalars E) : Set (Fin n → L)) = ⊤ := by
    change Submodule.span L (l '' (repAlgebra E ρ : Set (M n L))) = ⊤
    rw [← Submodule.map_span,full E h,Submodule.map_top,LinearMap.range_eq_top.mpr hl]
  have hf : Function.Surjective f := by
    intro v
    exact ⟨vecMulVec v w,by change vecMulVec v w *ᵥ u = v; simp [vecMulVec_mulVec,hw]⟩
  have hg : Function.Surjective g := by
    intro v
    exact ⟨vecMulVec u v,by change w ᵥ* vecMulVec u v = v; simp [vecMul_vecMulVec,hw]⟩
  let p : (Fin n → L) →ₗ[L] (Fin n → L) →ₗ[L] L :=
    LinearMap.mk₂ L dotProduct add_dotProduct smul_dotProduct dotProduct_add dotProduct_smul
  have : p.IsPerfPair := LinearMap.IsPerfPair.of_injective
    (by intro x y e; ext i; simpa [p] using DFunLike.congr_fun e (Pi.single i 1))
    (by intro x y e; ext i; simpa [p] using DFunLike.congr_fun e (Pi.single i 1))
  obtain ⟨k,b,c,bc⟩ := p.exists_basis_basis_of_span_eq_top_of_mem_algebraMap
    _ _ (span f hf) (span g hg) (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      have z := trA t ((repAlgebra E ρ).mul_mem ((repAlgebra E ρ).mul_mem hx he) hy)
      rw [mul_vecMulVec,vecMulVec_mul,trace_vecMulVec] at z
      exact z)
  have kn : k = n := by simpa using (finrank_eq_card_basis b).symm
  subst k
  apply descend _ b c bc
  rintro a _ ⟨x,hx,rfl⟩
  exact ⟨_,(repAlgebra E ρ).mul_mem (gen E ρ a) hx,(mulVec_mulVec u (ρ a).val x).symm⟩

lemma factor {e : M n L} (he : e*e=e) (ne : e ≠ 0)
    (minors : ∀ i j k l, e k j * e i l = e i j * e k l) : IsRankOneIdempotent e := by
  obtain ⟨i,j,hij⟩ : ∃ i j, e i j ≠ 0 := by
    by_contra! h
    exact ne (Matrix.ext h)
  refine ⟨he,fun k => e k j,fun l => e i l / e i j,?_,?_⟩
  · simp only [dotProduct,div_mul_eq_mul_div,← Finset.sum_div,← mul_apply,he,div_self hij]
  · ext k l
    simp [← mul_div_assoc,minors i j k l,hij]

lemma ofSplit (h : IsAbsIrred ρ) (t : HasTraceIn E ρ)
    (s : Nonempty (repAlgebra E ρ ≃ₐ[E] M n E)) : IsConjugableInto E ρ := by
  obtain ⟨f⟩ := s
  cases isEmpty_or_nonempty (Fin n) with
  | inl he => exact ⟨1,fun _ => ⟨1,Subsingleton.elim _ _⟩⟩
  | inr hn =>
    obtain ⟨a⟩ := hn
    let d : M n E := single a a 1
    let e := f.symm d
    have ne : e.val ≠ 0 := by
      intro z
      have ez : e = 0 := Subtype.ext z
      have dz : d = 0 := by simpa [e] using congrArg f ez
      simpa [d] using congrArg (fun m : M n E => m a a) dz
    have ee : e * e = e := by simp [e,← map_mul,d]
    have corner (x : M n L) : ∃ c : L, e.val*x*e.val = c • e.val := by
      have hx : x ∈ Submodule.span L (repAlgebra E ρ : Set (M n L)) := by rw [full E h]; trivial
      induction hx using Submodule.span_induction with
      | zero => exact ⟨0,by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨b,hb⟩ := hx
        obtain ⟨c,hc⟩ := hy
        exact ⟨b+c, by rw [mul_add,add_mul,hb,hc,add_smul]⟩
      | smul b x _ hx =>
        obtain ⟨c,hc⟩ := hx
        exact ⟨b*c,by rw [mul_smul_comm,smul_mul_assoc,hc,mul_smul]⟩
      | mem x hx =>
        let y : repAlgebra E ρ := ⟨x,hx⟩
        let b := f y a a
        have eq : e*y*e = b • e := by
          apply f.injective
          simp only [map_mul,map_smul,e,AlgEquiv.apply_symm_apply,d]
          ext i j
          by_cases hi : a = i <;> by_cases hj : a = j <;>
            simp [mul_apply,single_apply,hi,hj,b,ite_and]
        exact ⟨algebraMap E L b, by rw [algebraMap_smul]; exact congrArg Subtype.val eq⟩
    apply rankOne h t
    refine ⟨e.val,e.property,factor (congrArg Subtype.val ee) ne ?_⟩
    intro i j k l
    obtain ⟨c,hc⟩ := corner (single j i 1)
    have rel (p q : Fin n) : e.val p j * e.val i q = c * e.val p q := by
      simpa [mul_apply,single_apply,ite_and] using congrArg (fun z : M n L => z p q) hc
    by_cases hz : e.val i j = 0
    · have z : c * c = 0 := by
        by_contra nz
        apply ne
        ext p q
        apply mul_left_cancel₀ nz
        rw [mul_assoc,← rel,← mul_assoc,← rel p j,hz]; simp
      simp [rel,hz,mul_self_eq_zero.mp z]
    · rw [rel,mul_right_cancel₀ hz (rel i j)]

variable {σ : G →* GL (Fin 2) L}

lemma oddMat (two : (2:E) ≠ 0) (h : IsAbsIrred σ) (t : HasTraceIn E σ)
    (x : M 2 L) (hx : x ∈ repAlgebra E σ) (sq : x*x=1) (tr : trace x=0) :
    IsConjugableInto E σ := by
  have twoL : (2:L) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap E L) (algebraMap E L).injective).mpr two
  let e := (2:L)⁻¹ • (1+x)
  have he : e ∈ repAlgebra E σ := by
    have z := (repAlgebra E σ).smul_mem (add_mem (one_mem _) hx) ((2:E)⁻¹)
    rw [← algebraMap_smul L ((2:E)⁻¹),map_inv₀,map_ofNat] at z
    exact z
  have ee : e * e = e := by
    unfold e
    rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add x,one_mul,mul_one,sq,
      add_comm x 1,← two_smul L,inv_smul_smul₀ twoL]
  have te : trace e = 1 := by
    simp [e,trace_add,tr,twoL]
  apply rankOne h t
  refine ⟨e,he,factor ee (by intro z; simp [z] at te) ?_⟩
  have z := congrArg (fun m : M 2 L => m 0 0) ee
  simp [mul_apply,Fin.sum_univ_two] at z
  simp [trace,Fin.sum_univ_two] at te
  have det : e 0 0 * e 1 1 = e 0 1 * e 1 0 := by
    linear_combination e 0 0 * te - z
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp <;> grind

lemma odd (two : (2:E) ≠ 0) (h : IsAbsIrred σ) (t : HasTraceIn E σ)
    (r : ∃ c, σ c * σ c = 1 ∧ trace (σ c).val = 0) : IsConjugableInto E σ := by
  obtain ⟨c,hc,tc⟩ := r
  exact oddMat two h t _ (gen E σ c) (congrArg Units.val hc) tc

lemma normEq {R : Type} [Ring R] [Algebra E R] {I J : R} {a b : E}
    (i : I*I = algebraMap E R a) (j : J*J = algebraMap E R b) (ij : I*J = -(J*I))
    (x y : E) :
    (x • I + y • J)*(x • I + y • J) = algebraMap E R (a*x^2+b*y^2) := by
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,i,j,ij,smul_neg,smul_add,smul_smul]
  rw [mul_comm y x,map_add,mul_comm a,mul_comm b,sq,sq,map_mul _ (x*x),map_mul _ (y*y),← Algebra.smul_def,← Algebra.smul_def]
  abel

lemma point {a b : E} (two : (2:E) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    {I J : M 2 E} (i : I*I = algebraMap E (M 2 E) a)
    (j : J*J = algebraMap E (M 2 E) b) (ij : I*J = -(J*I)) :
    ∃ x y : E, a*x^2+b*y^2=1 := by
  by_cases z : I 1 0 = 0
  · have e := congrArg (fun m : M 2 E => m 0 0) i
    simp [mul_apply,Fin.sum_univ_two,z,Algebra.algebraMap_eq_smul_one] at e
    refine ⟨(I 0 0)⁻¹,0,?_⟩
    rw [inv_pow,sq,e]; simp [ha]
  let d := J 1 0
  let c := - I 1 0
  let r := d * I 0 0 + c * J 0 0
  have eq : r^2 = a*d^2+b*c^2 := by
    have k := congrArg (fun m : M 2 E => m 0 0) (normEq i j ij d c)
    have v : d * I 1 0 + c * J 1 0 = 0 := by unfold d c; ring
    simpa [r,sq,mul_apply,Fin.sum_univ_two,Algebra.algebraMap_eq_smul_one,v] using k
  by_cases hr : r = 0
  · rw [hr,zero_pow (by decide : 2 ≠ 0)] at eq
    have hc : c ≠ 0 := neg_ne_zero.mpr z
    let u := b*c^2
    have hu : u ≠ 0 := mul_ne_zero hb (pow_ne_zero _ hc)
    refine ⟨d*((u-1)/(2*u)),c*((u+1)/(2*u)),?_⟩
    rw [mul_pow d,mul_pow c,← mul_assoc a,← mul_assoc b,show a*d^2 = -u by exact eq_neg_of_add_eq_zero_left eq.symm]
    change -u * _ + u * _ = 1
    field_simp
    ring
  · refine ⟨d/r,c/r,?_⟩
    rw [div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,← add_div,← eq,div_self (pow_ne_zero _ hr)]

lemma antiTrace {I J : M 2 L} {b : E} (two : (2:E) ≠ 0) (hb : b ≠ 0)
    (j : J*J = algebraMap E (M 2 L) b) (ij : I*J = -(J*I)) : trace I = 0 := by
  have e := trace_mul_comm (I*J) J
  rw [mul_assoc,j,← mul_assoc J,show J*I = -(I*J) from by rw [ij,neg_neg],
    neg_mul,mul_assoc,j,trace_neg,Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,
    trace_smul] at e
  have z : (2:E) • (b • trace I) = 0 := by rw [two_smul,← eq_neg_iff_add_eq_zero]; exact e
  exact (smul_eq_zero.mp ((smul_eq_zero.mp z).resolve_left two)).resolve_left hb

def quat (σ : G →* GL (Fin 2) L) (a b : E) :=
  ∃ I J : repAlgebra E σ, I * I = algebraMap E (repAlgebra E σ) a ∧
    J * J = algebraMap E (repAlgebra E σ) b ∧ I * J = -(J * I)

lemma conic (a b : E) (two : (2:E) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : IsAbsIrred σ) (t : HasTraceIn E σ) (q : quat σ a b) :
    IsConjugableInto E σ ↔ ∃ x y : E, a*x^2+b*y^2=1 := by
  obtain ⟨I,J,i,j,ij⟩ := q
  constructor
  · intro k
    obtain ⟨f⟩ := split h t k
    apply point two ha hb (I := f I) (J := f J)
    · rw [← map_mul,i,AlgEquiv.commutes]
    · rw [← map_mul,j,AlgEquiv.commutes]
    · rw [← map_mul,ij,map_neg,map_mul]
  · rintro ⟨x,y,z⟩
    have eq := normEq i j ij x y
    rw [z,map_one] at eq
    apply oddMat two h t _ (x • I + y • J).property (congrArg Subtype.val eq)
    change trace (x • I.val + y • J.val) = 0
    rw [trace_add,trace_smul,trace_smul,
      antiTrace (J := J.val) two hb (congrArg Subtype.val j) (congrArg Subtype.val ij),
      antiTrace (J := I.val) two ha (congrArg Subtype.val i)
        (congrArg Subtype.val (show J*I = -(I*J) by rw [ij,neg_neg])),smul_zero,smul_zero,add_zero]

open QuaternionGroup

lemma qa : IsAbsIrred q8Rep := by
  let S := Submodule.span ℂ (Set.range fun g => q8Mat g)
  have m (g) : q8Mat g ∈ S := Submodule.subset_span ⟨g,rfl⟩
  apply top_unique
  intro X _
  change X ∈ S
  have e : X = ((X 0 0 + X 1 1)/2) • q8Mat (a 0) +
      (Complex.I * (X 1 1 - X 0 0)/2) • q8Mat (a 1) +
      ((X 1 0 - X 0 1)/2) • q8Mat (xa 0) +
      (-Complex.I * (X 1 0 + X 0 1)/2) • q8Mat (xa 1) := by
    have v : (1 : ZMod (2*2)).val = 1 := rfl
    ext i j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [q8Mat,v] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  rw [e]
  exact add_mem (add_mem (add_mem (S.smul_mem _ (m _)) (S.smul_mem _ (m _)))
    (S.smul_mem _ (m _))) (S.smul_mem _ (m _))

lemma qt (E : Type) [Field E] [Algebra E ℂ] : HasTraceIn E q8Rep := by
  intro g
  change ∃ t : E, trace (q8Mat g) = algebraMap E ℂ t
  cases g with
  | xa k => exact ⟨0,by rw [trace,Fin.sum_univ_two,diag_apply,diag_apply]; simp [q8Mat]⟩
  | a k =>
    have hk : k.val < 4 := k.val_lt
    rw [trace,Fin.sum_univ_two,diag_apply,diag_apply]
    change ∃ t : E, Complex.I ^ k.val + (-Complex.I) ^ k.val = algebraMap E ℂ t
    generalize k.val = m at *
    interval_cases m
    · exact ⟨2,by norm_num [map_ofNat]⟩
    · exact ⟨0,by simp⟩
    · exact ⟨-2,by simp [Complex.I_sq,map_ofNat]; ring⟩
    · exact ⟨0,by rw [show (-Complex.I)^3 = -(Complex.I^3) by ring]; simp⟩

lemma qq (E : Type) [Field E] [Algebra E ℂ] : quat q8Rep (-1:E) (-1) := by
  let I : repAlgebra E q8Rep := ⟨_,gen E q8Rep (a 1)⟩
  let J : repAlgebra E q8Rep := ⟨_,gen E q8Rep (xa 0)⟩
  have v : (1 : ZMod (2*2)).val = 1 := rfl
  refine ⟨I,J,?_,?_,?_⟩
  · rw [map_neg,map_one]
    apply Subtype.ext
    change q8Mat (a 1) * q8Mat (a 1) = -1
    ext i j
    simp only [mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [q8Mat,v,Complex.I_mul_I]
  · rw [map_neg,map_one]
    apply Subtype.ext
    change q8Mat (xa 0) * q8Mat (xa 0) = -1
    ext i j
    simp only [mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [q8Mat]
  · apply Subtype.ext
    change q8Mat (a 1) * q8Mat (xa 0) = -(q8Mat (xa 0) * q8Mat (a 1))
    ext i j
    rw [Matrix.neg_apply,mul_apply,mul_apply]
    fin_cases i <;> fin_cases j <;> simp [q8Mat,v,Fin.sum_univ_two]

lemma modp (p : ℕ) (hp : Nat.Prime p) :
    ∃ x y : ZMod p, (-1)*x^2+(-1)*y^2=1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,_,_,e⟩ := Nat.sq_add_sq_zmodEq p (-1)
  have z := (ZMod.intCast_eq_intCast_iff _ _ p).mpr e
  push_cast at z
  exact ⟨x,y,by linear_combination -z⟩

end
end Descent

open Descent

theorem OMA.solution : type_of% @OMA.S_mo_342482.main := by
  refine ⟨?_,⟨?_,?_,?_⟩,⟨?_,?_⟩,qa,qt ℚ,qt ℝ,?_,?_,fun p hp _ => modp p hp,?_⟩
  · intro n E L G _ _ _ _ ρ h
    refine ⟨traces, fun t => ⟨dim h t,fun x => ⟨center h t x,?_⟩,split h t,ofSplit h t⟩⟩
    rintro ⟨c,rfl⟩ y
    exact Algebra.commutes c y
  · intro n E L G _ _ _ _ ρ
    exact rankOne
  · intro E L G _ _ _ _ σ
    exact Descent.odd
  · intro Λ G _ E L _ _ _ ρ two h t r
    obtain ⟨c,hc⟩ := r
    exact Set.eq_empty_of_forall_notMem fun l hl =>
      hl (Descent.odd (two l) (h l) (t l) ⟨c,hc l⟩)
  · intro E L G _ _ _ _ σ
    exact conic
  · intro Λ G _ E L _ _ _ ρ a b two ha hb h t q
    suffices eq : obstructionSet E L ρ =
        {l | ∀ x y : E l, a l*x^2+b l*y^2 ≠ 1} from ⟨eq,fun f => eq.symm ▸ f⟩
    ext l
    simp only [obstructionSet,Set.mem_setOf_eq,
      conic (a l) (b l) (two l) (ha l) (hb l) (h l) (t l) (q l),not_exists,ne_eq]
  · rw [conic (-1) (-1) (by norm_num : (2:ℝ) ≠ 0) (by norm_num) (by norm_num) qa (qt ℝ) (qq ℝ)]
    rintro ⟨x,y,e⟩
    nlinarith [sq_nonneg x,sq_nonneg y]
  · rw [conic (-1) (-1) (by norm_num : (2:ℚ) ≠ 0) (by norm_num) (by norm_num) qa (qt ℚ) (qq ℚ)]
    rintro ⟨x,y,e⟩
    nlinarith [sq_nonneg x,sq_nonneg y]
  · decide
