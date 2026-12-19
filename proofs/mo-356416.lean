import OMAStatements.S_mo_356416
import Mathlib

namespace OMA.Aux356416
open OMA.S_mo_356416 Function Set
open scoped DirectSum
section factor
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
abbrev Factors (f : Module.End A M) := ∃ (d : ℕ) (s : M →ₗ[A] (Fin d→A)) (t : (Fin d→A) →ₗ[A] M), t.comp s=f
theorem factorsOf {ι : Type*} [Fintype ι] (s : M →ₗ[A] (ι→A)) (t : (ι→A) →ₗ[A] M) : Factors (t.comp s) := by
  let e := LinearEquiv.piCongrLeft A (fun _ : Fin (Fintype.card ι)=>A) (Fintype.equivFin ι)
  exact ⟨_,e.toLinearMap.comp s,t.comp e.symm.toLinearMap,by ext; simp⟩
noncomputable def factorIdeal : TwoSidedIdeal (Module.End A M) :=
  TwoSidedIdeal.mk' {f | Factors f}
    ⟨0,0,0,by simp⟩
    (by
      rintro _ _ ⟨d,s,t,rfl⟩ ⟨e,v,w,rfl⟩
      let q := LinearEquiv.sumPiEquivProdPi A (Fin d) (Fin e) (fun _=>A)
      have h := factorsOf (q.symm.toLinearMap.comp (s.prod v)) ((t.coprod w).comp q.toLinearMap)
      change Factors (t.comp s + w.comp v)
      rwa [show ((t.coprod w).comp q.toLinearMap).comp (q.symm.toLinearMap.comp (s.prod v)) = t.comp s+w.comp v from by ext; simp [LinearMap.coprod_apply]] at h)
    (by rintro _ ⟨d,s,t,rfl⟩; exact ⟨d,s,-t,by simp⟩)
    (by rintro f _ ⟨d,s,t,rfl⟩; exact ⟨d,s,f.comp t,rfl⟩)
    (by rintro _ f ⟨d,s,t,rfl⟩; exact ⟨d,s.comp f,t,rfl⟩)
theorem factorSpan : TwoSidedIdeal.span {f : Module.End A M | Factors f}=factorIdeal := by
  refine le_antisymm (TwoSidedIdeal.span_le.mpr ?_) ?_
  · intro f hf; simpa [factorIdeal] using hf
  · intro f hf; exact TwoSidedIdeal.subset_span (by simpa [factorIdeal] using hf)
theorem cardStable : Nat.card (Module.End A M) = Nat.card (stableEnd A M)*Nat.card {f : Module.End A M // Factors f} := by
  let q := (TwoSidedIdeal.span {f : Module.End A M | Factors f}).ringCon.mk'.toAddMonoidHom
  have hs : Surjective q := Quotient.mk_surjective
  have he : ∀ f, f∈q.ker ↔ Factors f := by
    intro f
    change (TwoSidedIdeal.span {g : Module.End A M | Factors g}).ringCon.mk' f = 0 ↔ _
    rw [←TwoSidedIdeal.mem_ker]
    rw [TwoSidedIdeal.ker_ringCon_mk' (TwoSidedIdeal.span {g : Module.End A M | Factors g}),factorSpan]
    exact TwoSidedIdeal.mem_mk' ..
  rw [q.ker.card_eq_card_quotient_mul_card_addSubgroup,Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective q hs).toEquiv]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight he)
end factor
section entries
variable {A : Type*} [CommRing A]
abbrev cyclic (a : A) := ↥(Ideal.span {a})
def generator (a : A) : cyclic a := ⟨a,Ideal.subset_span (by simp)⟩
def annih (a z : A) := ∀ t, t*a=0 → t*z=0
def allowed (a b z : A) := b ∣ z ∧ annih a z
def freeEntry (a b z : A) := ∃ w, annih a w ∧ b*w=z
theorem freeAllowed {a b z : A} (h : freeEntry a b z) : allowed a b z := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨dvd_mul_right _ _,fun t ht=>by rw [mul_left_comm,hw _ ht,mul_zero]⟩
theorem cycExt {N : Type*} [AddCommGroup N] [Module A N] (a : A) (f g : cyclic a →ₗ[A] N)
    (h : f (generator a)=g (generator a)) : f=g := by
  ext v
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp v.prop
  have hv : v = r • generator a := Subtype.ext (by simpa [generator,mul_comm] using hr)
  rw [hv,map_smul,map_smul,h]
noncomputable def cycMap {N : Type*} [AddCommGroup N] [Module A N] (a : A) (z : N)
    (h : ∀t:A,t*a=0→t • z=0) : cyclic a →ₗ[A] N :=
  (LinearPMap.mkSpanSingleton' (σ:=RingHom.id A) a z h).toFun
theorem cycVal {N : Type*} [AddCommGroup N] [Module A N] (a : A) (z : N) (h) :
    cycMap a z h (generator a)=z := LinearPMap.mkSpanSingleton'_apply_self .. 
theorem annMap {a : A} {N : Type*} [AddCommGroup N] [Module A N] (f : cyclic a →ₗ[A] N) :
    ∀ t : A, t*a=0 → t • f (generator a)=0 := by
  intro t ht
  rw [←map_smul,show t • generator a=0 from Subtype.ext ht,map_zero]
noncomputable def entryEquiv (a b : A) : (cyclic a →ₗ[A] cyclic b) ≃ {z // allowed a b z} where
  toFun f := ⟨(f (generator a)).val,Ideal.mem_span_singleton.mp (f (generator a)).prop,
    fun t ht=>congrArg Subtype.val (annMap f t ht)⟩
  invFun z := cycMap a ⟨z.val,Ideal.mem_span_singleton.mpr z.prop.1⟩ (fun t ht=>Subtype.ext (z.prop.2 t ht))
  left_inv f := cycExt _ _ _ (cycVal ..)
  right_inv z := by
    apply Subtype.ext
    change ((cycMap a (⟨z.val, Ideal.mem_span_singleton.mpr z.prop.1⟩ : cyclic b) (fun t ht=>Subtype.ext (z.prop.2 t ht))) (generator a)).val = z.val
    rw [cycVal]
end entries

section matrix
variable {A ι M : Type*} [CommRing A] [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module A M]
variable (b : ι→A) (e : M ≃ₗ[A] ∀i,cyclic (b i))
noncomputable def table : Module.End A M ≃ (∀ i j, {z // allowed (b i) (b j) z}) :=
  (e.arrowCongr e).toEquiv.trans ((LinearMap.lsum A (fun i=>cyclic (b i)) A).toEquiv.symm.trans
    (Equiv.piCongrRight fun i=>(LinearEquiv.linearMapPi (R:=A) A).toEquiv.symm.trans
      (Equiv.piCongrRight fun j=>entryEquiv (b i) (b j))))
theorem tableVal (f : Module.End A M) (i j : ι) :
    (table b e f i j).val = (e (f (e.symm (Pi.single i (generator (b i))))) j).val := rfl
theorem factorTable (f : Module.End A M) : Factors f ↔ ∀ i j, freeEntry (b i) (b j) (table b e f i j).val := by
  constructor
  · rintro ⟨d,s,t,rfl⟩ i j
    let inc := e.symm.toLinearMap.comp (LinearMap.single A (fun l=>cyclic (b l)) i)
    let h (k : Fin d) := (LinearMap.proj k).comp (s.comp inc)
    let v := s (inc (generator (b i)))
    have hn (k : Fin d) : annih (b i) (v k) := annMap (h k)
    have dj (k : Fin d) := Ideal.mem_span_singleton.mp (e (t (Pi.single k 1)) j).prop
    choose c hc using dj
    refine ⟨∑ k, v k*c k,?_,?_⟩
    · intro l hl
      simp only [Finset.mul_sum,←mul_assoc,hn _ l hl,zero_mul,Finset.sum_const_zero]
    · rw [tableVal]
      change _ = (e (t v) j).val
      have hv : v=∑ k, v k • Pi.single k (1:A) := by
        conv_lhs => rw [←Finset.univ_sum_single v]
        congr 1; ext k
        rw [←Pi.single_smul',smul_eq_mul,mul_one]
      conv_rhs => rw [hv,map_sum,map_sum]
      simp only [Finset.sum_apply,Submodule.coe_sum,map_smul,Pi.smul_apply,Submodule.coe_smul_of_tower,smul_eq_mul]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro k _
      rw [hc]; ring
  · intro hf
    choose w hw he using hf
    let h (i j : ι) : cyclic (b i) →ₗ[A] A := cycMap (b i) (w i j) (hw i j)
    let s : M →ₗ[A] (ι × ι → A) := LinearMap.pi (fun ij=>(h ij.1 ij.2).comp ((LinearMap.proj ij.1).comp e.toLinearMap))
    let t : (ι × ι → A) →ₗ[A] M := e.symm.toLinearMap.comp (LinearMap.pi (fun j=>∑ i : ι,
      (LinearMap.proj (i,j) : (ι × ι → A) →ₗ[A] A).smulRight (generator (b j))))
    have ht : t.comp s=f := by
      apply (table b e).injective
      funext i j; apply Subtype.ext
      rw [tableVal,tableVal]
      simp only [t,s,LinearMap.comp_apply,LinearMap.pi_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
        LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,Submodule.coe_sum,
        Submodule.coe_smul_of_tower,smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same,show h i j (generator (b i))=w i j from cycVal ..]
        exact (mul_comm ..).trans (he i j)
      · intro i' _ hne
        rw [Pi.single_eq_of_ne hne,map_zero,zero_mul]
      · simp
    exact ht ▸ factorsOf s t
noncomputable def freeTable : {f : Module.End A M // Factors f} ≃ (∀ i j, {z // freeEntry (b i) (b j) z}) where
  toFun f i j := ⟨(table b e f.val i j).val,(factorTable b e _).mp f.prop i j⟩
  invFun g := ⟨(table b e).symm (fun i j=>⟨(g i j).val, freeAllowed (g i j).prop⟩),by
    apply (factorTable b e _).mpr
    intro i j; rw [Equiv.apply_symm_apply]; exact (g i j).prop⟩
  left_inv f := Subtype.ext ((table b e).symm_apply_apply f.val)
  right_inv g := by funext i j; apply Subtype.ext; simp
theorem cardTable (e : M ≃ₗ[A] ∀i,cyclic (b i)) : (∏ i, ∏ j, Nat.card {z // allowed (b i) (b j) z}) =
    Nat.card (stableEnd A M)*(∏ i, ∏ j, Nat.card {z // freeEntry (b i) (b j) z}) := by
  have h := cardStable (A:=A) (M:=M)
  rw [Nat.card_congr (table b e),Nat.card_congr (freeTable b e)] at h
  simpa only [Nat.card_pi] using h
end matrix


section model
open TrivSqZeroExt MvPolynomial
variable (K : Type*) [Field K]
abbrev R := DualNumber (DualNumber K)
def Xr : R K := TrivSqZeroExt.inl (DualNumber.eps : DualNumber K)
def Yr : R K := DualNumber.eps
def vlist (s : Bool) : Fin 4 → R K := ![1,if s then Xr K+Yr K else Xr K,Yr K,Xr K*Yr K]
def pack (a b c d : K) : R K := ((a,b),(c,d))
theorem packEq {a b c d e f g h : K} : pack K a b c d=pack K e f g h ↔ a=e ∧ b=f ∧ c=g ∧ d=h := by
  change (@Eq ((K×K)×(K×K)) ((a,b),(c,d)) ((e,f),(g,h))) ↔ _
  simp [and_assoc]
theorem packMul (a b c d e f g h : K) : pack K a b c d * pack K e f g h =
    pack K (a*e) (a*f+b*e) (a*g+c*e) (a*h+b*g+c*f+d*e) := by
  ext <;> simp only [fst_mul,DualNumber.snd_mul,fst_add,snd_add] <;> change _ = _ <;> first | rfl | (dsimp [pack,fst,snd]; ring)
theorem packList (s : Bool) (i : Fin 4) : vlist K s i =
    ![pack K 1 0 0 0,pack K 0 1 (if s then 1 else 0) 0,pack K 0 0 1 0,pack K 0 0 0 1] i := by
  cases s <;> fin_cases i <;> ext <;>
    simp [vlist,Xr,Yr,-DualNumber.inr_eq_smul_eps,DualNumber.eps,DualNumber.snd_mul] <;> rfl
def coeffs (s : Bool) : R K ≃ₗ[K] (Fin 4→K) where
  toFun u := ![u.fst.fst,u.fst.snd,u.snd.fst-(if s then u.fst.snd else 0),u.snd.snd]
  invFun u := ((u 0,u 1),(u 2+(if s then u 1 else 0),u 3))
  left_inv u := by cases s <;> ext <;> simp [fst,snd]
  right_inv u := by cases s <;> funext i <;> fin_cases i <;> simp [fst,snd]
  map_add' u v := by cases s <;> funext i <;> fin_cases i <;> simp <;> abel
  map_smul' c u := by cases s <;> funext i <;> fin_cases i <;> simp [mul_sub,smul_sub]
noncomputable def modelBasis (s : Bool) : Module.Basis (Fin 4) K (R K) :=
  (Pi.basisFun K (Fin 4)).map (coeffs K s).symm
theorem modelVal (s : Bool) (i : Fin 4) : modelBasis K s i = vlist K s i := by
  have hinv (v : Fin 4→K) : (coeffs K s).symm v = ((v 0,v 1),(v 2+(if s then v 1 else 0),v 3)) := rfl
  rw [modelBasis,Module.Basis.map_apply,hinv,Pi.basisFun_apply]
  rw [packList]
  cases s <;> fin_cases i <;> apply (packEq K).mpr <;> simp [Pi.single_apply]
abbrev Poly := MvPolynomial (Fin 2) K
noncomputable def value : Poly K →ₐ[K] R K := aeval ![Xr K,Yr K]
noncomputable def polys (s : Bool) : Fin 4 → Poly K := ![1,if s then X 0+X 1 else X 0,X 1,X 0*X 1]
theorem polyVal (s : Bool) (i : Fin 4) : value K (polys K s i)=vlist K s i := by
  cases s <;> fin_cases i <;> simp [value,polys,vlist]
theorem valueSurj : Surjective (value K) := by
  apply (LinearMap.range_eq_top.mp ?_ : Surjective (value K).toLinearMap)
  apply top_unique
  rw [←(modelBasis K false).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨polys K false i,(polyVal K false i).trans (modelVal K false i).symm⟩
noncomputable def I := RingHom.ker (value K)
noncomputable def J : Ideal (Poly K) := Ideal.span (Set.range MvPolynomial.X)
abbrev Q := Poly K ⧸ I K
noncomputable def eqR : Q K ≃ₐ[K] R K := Ideal.quotientKerAlgEquivOfSurjective (valueSurj K)
theorem powThree : J K ^ 3 ≤ I K := by
  rw [pow_succ,pow_two,J,Ideal.span_mul_span',Ideal.span_mul_span',Ideal.span_le]
  rintro _ ⟨_,⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩,_,⟨k,rfl⟩,rfl⟩
  change value K (_*_*_)=0
  fin_cases i <;> fin_cases j <;> fin_cases k <;> ext <;> simp [value,Xr,Yr,-DualNumber.inr_eq_smul_eps,DualNumber.eps]
theorem kerTwo : I K ≤ J K ^ 2 := by
  let q := Ideal.Quotient.mkₐ K (J K^2)
  have hs (i : Fin 2) : q (X i)*q (X i)=0 := by
    rw [←map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i,rfl⟩) (Ideal.subset_span ⟨i,rfl⟩)
  let l₁ := DualNumber.lift (R:=K) ⟨(Algebra.ofId K _,q (X 0)),hs 0,fun _=>Commute.all ..⟩
  let l₂ := DualNumber.lift (R:=K) ⟨(l₁,q (X 1)),hs 1,fun _=>Commute.all ..⟩
  have he : l₂.comp (value K)=q := by
    ext i; fin_cases i <;> simp [l₂,l₁,value,Xr,Yr]
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q p=0
  rw [←he,AlgHom.comp_apply,show value K p=0 from hp,map_zero]
noncomputable def qb (s : Bool) := (modelBasis K s).map (eqR K).symm.toLinearEquiv
noncomputable def qRing : Q K ≃+* R K := (eqR K).toRingEquiv
theorem qv (s : Bool) (i : Fin 4) : eqR K (qb K s i)=vlist K s i := by simp [qb,modelVal]
theorem homogeneous (s : Bool) : IsHomogeneousBasisContainingOne (I K) (qb K s) := by
  refine ⟨⟨0,(eqR K).injective (by simp [qv,vlist])⟩,?_⟩
  intro i
  have he : Ideal.Quotient.mk (I K) (polys K s i) = qb K s i := by
    apply (eqR K).injective
    exact (polyVal K s i).trans (qv K s i).symm
  refine ⟨![0,1,1,2] i,polys K s i,?_,he⟩
  cases s <;> fin_cases i <;> simp [polys] <;>
    first | exact isHomogeneous_one (Fin 2) K | exact isHomogeneous_X .. |
      exact (isHomogeneous_X ..).add (isHomogeneous_X ..) |
      exact (isHomogeneous_X ..).mul (isHomogeneous_X ..)
theorem qLocal : IsLocalRing (Q K) := by
  letI : Nontrivial (Q K) := (eqR K).surjective.nontrivial
  constructor
  intro a b hab
  have hh := congrArg (fun x : Q K=>(eqR K x).fst) hab
  simp only [map_add,fst_add,map_one,fst_one] at hh
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hh with h|h
  · left; simpa using (isUnit_iff_isUnit_fst.mpr h : IsUnit (eqR K a)).map (eqR K).symm
  · right; simpa using (isUnit_iff_isUnit_fst.mpr h : IsUnit (eqR K b)).map (eqR K).symm
theorem pairing : ∃ l : Q K →ₗ[K] K, (LinearMap.compr₂ (LinearMap.mul K (Q K)) l).Nondegenerate := by
  let l := (LinearMap.proj (3 : Fin 4)).comp ((coeffs K false).toLinearMap.comp (eqR K).toLinearMap)
  have hs (v : Q K) (hv : ∀ w, l (v*w)=0) : v=0 := by
    have hv' (w : R K) : ((eqR K v*w).snd).snd=0 := by
      have h := hv ((eqR K).symm w)
      change ((eqR K (v*(eqR K).symm w)).snd).snd=0 at h
      simpa using h
    apply (eqR K).injective
    rw [map_zero]; ext <;>
      first | simpa [Xr,Yr,-DualNumber.inr_eq_smul_eps,DualNumber.eps,DualNumber.snd_mul] using hv' (Xr K*Yr K)
            | simpa [Xr,Yr,-DualNumber.inr_eq_smul_eps,DualNumber.eps,DualNumber.snd_mul] using hv' (Yr K)
            | simpa [Xr,Yr,-DualNumber.inr_eq_smul_eps,DualNumber.eps,DualNumber.snd_mul] using hv' (Xr K)
            | simpa using hv' 1
  exact ⟨l,hs,fun w hw=>hs w (fun v=>by rw [mul_comm]; exact hw v)⟩
end model


section count
open TrivSqZeroExt
abbrev T := R (ZMod 3)
instance enumT : Fintype T := inferInstanceAs (Fintype (((ZMod 3)×(ZMod 3))×((ZMod 3)×(ZMod 3))))
instance eqT : DecidableEq T := inferInstanceAs (DecidableEq (((ZMod 3)×(ZMod 3))×((ZMod 3)×(ZMod 3))))
def multiples (a : T) := Finset.univ.image (fun t : T=>a*t)
theorem multipleIff {a z : T} : z∈multiples a ↔ a∣z := by simp [multiples,dvd_def,eq_comm]

def ix (s : Bool) : Fin 4 → Fin 6 := ![1,if s then 4 else 2,3,5]
def ip (s : Bool) (i j : Fin 4) : Fin 6 :=
  if i=0 then ix s j else if j=0 then ix s i else
  if (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) ∨ (s=true ∧ i=1 ∧ j=1) then 5 else 0
def valid (tag : Fin 6) (a b c d : ZMod 3) : Bool :=
  ![a=0 && b=0 && c=0 && d=0, true, a=0 && c=0, a=0 && b=0, a=0 && b=c, a=0 && b=0 && c=0] tag
def sub (tag : Fin 6) : Finset T :=
  Finset.univ.filter (fun z=>valid tag z.fst.fst z.fst.snd z.snd.fst z.snd.snd)
theorem memSub (tag : Fin 6) (a b c d : ZMod 3) :
    pack _ a b c d∈sub tag ↔ valid tag a b c d = true := by rw [sub,Finset.mem_filter]; simp only [Finset.mem_univ,true_and]; rfl
theorem annAndDvd (s : Bool) (i : Fin 4) (z : T) :
    (annih (vlist (ZMod 3) s i) z ↔ z∈sub (ix s i)) ∧
    (vlist (ZMod 3) s i ∣ z ↔ z∈sub (ix s i)) := by
  let K := ZMod 3
  obtain ⟨⟨a,b⟩,c,d⟩ := z
  change (annih _ (pack _ a b c d) ↔ _) ∧ (_ ∣ pack _ a b c d ↔ _)
  have back {g z : T} (h : g∣z) : annih g z := by rintro t ht; obtain ⟨k,rfl⟩ := h; rw [←mul_assoc,ht,zero_mul]
  suffices hn : annih (vlist (ZMod 3) s i) (pack _ a b c d) → valid (ix s i) a b c d=true by
    have hd : valid (ix s i) a b c d=true → vlist (ZMod 3) s i ∣ pack _ a b c d := by
      intro h
      let w : T := ![pack _ a b c d,(if s then pack _ b d 0 0 else pack _ b 0 d 0),pack _ c d 0 0,pack _ d 0 0 0] i
      refine ⟨w,?_⟩
      rw [packList]
      cases s <;> fin_cases i <;> simp [ix,valid] at h <;> simp [w,packMul,packEq] <;> grind
    change (annih _ (pack _ a b c d) ↔ pack _ a b c d ∈ sub _) ∧ (_ ∣ pack _ a b c d ↔ pack _ a b c d ∈ sub _)
    rw [memSub]
    exact ⟨⟨hn,back ∘ hd⟩,⟨hn ∘ back,hd⟩⟩
  intro h
  rw [annih,packList] at h
  have hx := h (pack _ 0 1 0 0)
  have hy := h (pack _ 0 0 1 0)
  have hm := h (pack _ 0 1 (-1) 0)
  have hzero : (0:T)=pack _ 0 0 0 0 := rfl
  cases s <;> fin_cases i <;>
    simp [packMul,hzero,packEq,ix,valid] at hx hy hm ⊢ <;> grind
theorem productSub (s : Bool) (i j : Fin 4) (z : T) :
    vlist (ZMod 3) s i*vlist (ZMod 3) s j ∣ z ↔ z∈sub (ip s i j) := by
  classical
  by_cases hi : i=0
  · subst i; simpa [ip,vlist] using (annAndDvd s j z).2
  by_cases hj : j=0
  · subst j; simpa [ip,hi,vlist] using (annAndDvd s i z).2
  have hzero : (0:T)=pack _ 0 0 0 0 := rfl
  have h₀ : (0:T) ∣ z ↔ z∈sub 0 := by
    obtain ⟨⟨a,b⟩,c,d⟩ := z
    change _ ∣ pack _ a b c d ↔ pack _ a b c d∈_
    rw [zero_dvd_iff,memSub,hzero,packEq]; simp [valid,and_assoc]
  have h₁ : pack (ZMod 3) 0 0 0 1 ∣ z ↔ z∈sub 5 := by
    simpa [packList,ix] using (annAndDvd false 3 z).2
  have h₂ : pack (ZMod 3) 0 0 0 2 ∣ z ↔ z∈sub 5 := by
    rw [←h₁]
    have h : pack (ZMod 3) 0 0 0 2 = -(pack (ZMod 3) 0 0 0 1) := by decide +kernel
    rw [h,neg_dvd]
  cases s <;> fin_cases i <;> fin_cases j <;> simp_all [ip,packList,packMul,hzero,one_add_one_eq_two]
def totals (s : Bool) : ℕ × ℕ :=
  (∏ i : Fin 4, ∏ j : Fin 4, (sub (ix s i) ∩ sub (ix s j)).card,
   ∏ i : Fin 4, ∏ j : Fin 4, (sub (ip s i j)).card)
theorem nums : totals false=(847288609443,43046721) ∧ totals true=(847288609443,129140163) := by
  have h (i j : Fin 6) : (sub i ∩ sub j).card =
    (![![1,1,1,1,1,1],![1,81,9,9,9,3],![1,9,9,3,3,3],![1,9,3,9,3,3],![1,9,3,3,9,3],![1,3,3,3,3,3]] : Fin 6 → Fin 6 → ℕ) i j := by
    have hset : sub i ∩ sub j = Finset.univ.filter (fun z : T =>
        valid i z.fst.fst z.fst.snd z.snd.fst z.snd.snd && valid j z.fst.fst z.fst.snd z.snd.fst z.snd.snd) := by
      ext z; simp [sub]
    rw [hset]
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hc (i : Fin 6) : (sub i).card=(![1,81,9,9,9,3] : Fin 6→ℕ) i := by
    have := h i i
    fin_cases i <;> simpa using this
  simp only [totals,h,hc]; decide +kernel
theorem annCongr {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (a z : A) :
    annih a z ↔ annih (e a) (e z) := by
  constructor
  · intro h t ht
    obtain ⟨l,rfl⟩ := e.surjective t
    rw [←map_mul,e.map_eq_zero_iff] at ht ⊢
    exact h l ht
  · intro h t ht
    apply e.injective; rw [map_mul,map_zero]
    exact h (e t) (by rw [←map_mul,ht,map_zero])
theorem freeCongr {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (a b z : A) :
    freeEntry a b z ↔ freeEntry (e a) (e b) (e z) := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨e w,(annCongr e ..).mp hw,(e.map_mul ..).symm⟩
  · rintro ⟨w,hw,he⟩
    obtain ⟨v,rfl⟩ := e.surjective w
    exact ⟨v,(annCongr e ..).mpr hw,e.injective (by simpa using he)⟩
theorem allowedCard {A : Type*} [CommRing A] (e : A ≃+* T) {a b : A} (s : Bool) (i j : Fin 4)
    (ha : e a=vlist (ZMod 3) s i) (hb : e b=vlist (ZMod 3) s j) :
    Nat.card {z // allowed a b z} = (sub (ix s i) ∩ sub (ix s j)).card := by
  rw [←Nat.card_eq_finsetCard]
  apply Nat.card_congr (Equiv.subtypeEquiv e.toEquiv ?_)
  intro z
  change _ ↔ e z ∈ _ ∩ _
  simp only [Finset.mem_inter]
  rw [←(annAndDvd ..).1,←(annAndDvd ..).2,←ha,←hb,←annCongr,map_dvd_iff e]
  exact and_comm
theorem freeCard {A : Type*} [CommRing A] (e : A ≃+* T) {a b : A} (s : Bool) (i j : Fin 4)
    (ha : e a=vlist (ZMod 3) s i) (hb : e b=vlist (ZMod 3) s j) :
    Nat.card {z // freeEntry a b z} = (sub (ip s i j)).card := by
  rw [←Nat.card_eq_finsetCard]
  apply Nat.card_congr (Equiv.subtypeEquiv e.toEquiv ?_)
  intro z; change _ ↔ e z∈sub _
  rw [freeCongr (B:=T) e,ha,hb,←productSub]
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨c,rfl⟩ := (annAndDvd ..).2.mpr ((annAndDvd ..).1.mp hw)
    exact ⟨c,by rw [←he]; ring⟩
  · rintro ⟨c,hc⟩
    refine ⟨_,(annAndDvd ..).1.mpr ((annAndDvd ..).2.mp (dvd_mul_right _ c)),?_⟩
    rw [hc]; ring
def dualCongr {K L : Type*} [CommRing K] [CommRing L] (e : K ≃+* L) : DualNumber K ≃+* DualNumber L where
  toFun x := (e x.fst,e x.snd)
  invFun x := (e.symm x.fst,e.symm x.snd)
  left_inv x := by ext <;> simp [fst,snd]
  right_inv x := by ext <;> simp [fst,snd]
  map_add' x y := by apply TrivSqZeroExt.ext <;> exact e.map_add _ _
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact e.map_mul _ _
    · change e (x.fst*y.snd+x.snd*y.fst) = e x.fst*e y.snd+e x.snd*e y.fst
      rw [map_add,map_mul,map_mul]
universe u
abbrev Fld := ULift.{u} (ZMod 3)
def downR : R Fld.{u} ≃+* T := dualCongr (dualCongr ULift.ringEquiv)
theorem downVal (s : Bool) (i : Fin 4) : downR (vlist Fld.{u} s i) = vlist (ZMod 3) s i := by
  rw [packList,packList]; cases s <;> fin_cases i <;> rfl
theorem stableNum (s : Bool) :
    (totals s).1 = Nat.card (stableEnd (Q Fld.{u}) (basisModule (qb Fld.{u} s)))*(totals s).2 := by
  let K := Fld.{u}
  let e : Q K ≃+* T := (qRing K).trans downR
  have hv (i : Fin 4) : e (qb K s i)=vlist (ZMod 3) s i := (congrArg downR (qv K s i)).trans (downVal s i)
  have h := cardTable (A:=Q K) (M:=basisModule (qb K s)) (qb K s) (DirectSum.linearEquivFunOnFintype (Q K) (Fin 4) (fun i=>cyclic (qb K s i)))
  simpa only [totals,allowedCard e s _ _ (hv _) (hv _),freeCard e s _ _ (hv _) (hv _)] using h
theorem unequalStable :
    Nat.card (stableEnd (Q Fld.{u}) (basisModule (qb Fld.{u} false))) ≠
    Nat.card (stableEnd (Q Fld.{u}) (basisModule (qb Fld.{u} true))) := by
  have h₁ := stableNum.{u} false
  have h₂ := stableNum.{u} true
  rw [nums.1] at h₁
  rw [nums.2] at h₂
  exact (show ∀ a b : ℕ, 847288609443 = a*43046721 → 847288609443 = b*129140163 → a≠b by omega) _ _ h₁ h₂
end count

end OMA.Aux356416
open OMA.Aux356416 OMA.S_mo_356416
universe u
set_option maxHeartbeats 600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356416.main) := by
  intro h
  let K := Fld
  letI := qLocal K
  letI := Module.Finite.of_basis (qb K false)
  have hh := h K 2 3 (I K) ⟨powThree K,kerTwo K⟩ (pairing K)
  have hf := Module.finrank_eq_card_basis (qb K false)
  rw [Fintype.card_fin] at hf
  rw [hf] at hh
  obtain ⟨iso⟩ := hh (qb K false) (qb K true) ⟨homogeneous K false,homogeneous K true⟩
  exact unequalStable (Nat.card_congr iso.toEquiv)

