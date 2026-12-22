import OMAStatements.S_mo_386859
import Mathlib

-- Problem: mo-386859
-- Upstream: https://mathoverflow.net/questions/386859
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_386859
open OMA.S_mo_386859 ComplexConjugate Filter Topology
noncomputable section

def pack (z : ℂ) : Cpx := ⟨z.re, -z.im⟩
def val (z : Cpx) : ℂ := ⟨z.re, z.im⟩
lemma inj : Function.Injective val := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  exact congrArg (fun z : ℂ => Cpx.mk z.re z.im) h

variable (H : ComplexHilbert)
local instance : Zero H.Carrier := ⟨H.zero⟩
local instance : Add H.Carrier := ⟨H.add⟩
local instance : Neg H.Carrier := ⟨H.neg⟩
instance ag : AddCommGroup H.Carrier where
  add := H.add
  neg := H.neg
  zero := H.zero
  add_assoc := H.add_assoc
  add_comm := H.add_comm
  zero_add := H.zero_add
  add_zero x := (H.add_comm _ _).trans (H.zero_add x)
  neg_add_cancel := H.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

instance md : Module ℂ H.Carrier where
  smul a := H.smul (pack a)
  one_smul x := by change H.smul ⟨1,-0⟩ x = x; rw [neg_zero]; exact H.one_smul x
  mul_smul a b x := by
    change H.smul (pack (a*b)) x = _
    have e : pack (a*b) = (pack a).mul (pack b) := by
      apply inj; apply Complex.ext <;> simp [pack,val,Cpx.mul]; ring
    rw [e]; exact H.mul_smul _ _ _
  smul_add a := H.smul_add _
  add_smul a b x := by
    have e : pack (a+b) = (pack a).add (pack b) := by
      apply inj; apply Complex.ext <;> simp [pack,val,Cpx.add,add_comm]
    change H.smul (pack (a+b)) x = _
    rw [e]; exact H.add_smul _ _ _
  zero_smul x := by
    have e : pack 0 = (pack 0).add (pack 0) := by
      apply inj; apply Complex.ext <;> simp [pack,val,Cpx.add]
    apply add_left_cancel (a := H.smul (pack 0) x)
    rw [add_zero]
    exact (H.add_smul _ _ _).symm.trans (congrArg (fun a => H.smul a x) e.symm)
  smul_zero a := by
    apply add_left_cancel (a := H.smul (pack a) H.zero)
    rw [add_zero]
    exact (H.smul_add _ _ _).symm.trans (congrArg (H.smul (pack a)) (H.zero_add _))

instance core : InnerProductSpace.Core ℂ H.Carrier where
  inner x y := val (H.inner x y)
  conj_inner_symm x y := by
    change conj (val (H.inner y x)) = _
    rw [H.inner_conj_symm x y]
    apply Complex.ext <;> simp [val,Cpx.conj]
  re_inner_nonneg := H.inner_self_re_nonneg
  add_left x y z := congrArg val (H.inner_add_left x y z)
  smul_left x y r := by
    change val (H.inner (H.smul (pack r) x) y) = _
    rw [H.inner_smul_left]
    rfl
  definite x h := (H.inner_self_eq_zero_iff x).mp (congrArg Complex.re h)

instance ng : NormedAddCommGroup H.Carrier :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
instance ip : InnerProductSpace ℂ H.Carrier :=
  InnerProductSpace.ofCore (core H).toCore

lemma ns (x : H.Carrier) : H.normSq x = ‖x‖ ^ 2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

lemma ds (x y : H.Carrier) : H.normSq (H.sub x y) = dist x y ^ 2 := by
  rw [ns, dist_eq_norm]; rfl

lemma lim (u : ℕ → H.Carrier) (x) (h : ConvergesTo H u x) : Tendsto u atTop (𝓝 x) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N,hN⟩ := h (ε^2) (by positivity)
  exact ⟨N,fun n hn => (sq_lt_sq₀ dist_nonneg he.le).mp ((ds H _ _).symm ▸ hN n hn)⟩

instance cp : CompleteSpace H.Carrier := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  suffices ∃ x, ConvergesTo H u x from this.imp (lim H u)
  apply H.complete
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (√ε) (by positivity)
  refine ⟨N,fun m n hm hn => ?_⟩
  change H.normSq (H.sub _ _) < ε
  rw [ds]
  exact (Real.lt_sqrt dist_nonneg).mp (hN m hm n hn)

variable {G : Type} (D : DirectIntegralSystem G)
lemma fixed (x) : InL D x ↔ D.J x = x := by
  constructor
  · intro h
    apply D.eval_inj
    intro y
    rw [D.eval_J, h, D.negI_negI]
  · intro h y
    simpa only [D.negI_negI] using (D.eval_J x (D.negI y)).symm.trans
      (congrArg (fun z => D.eval z (D.negI y)) h)

lemma jj (x) : D.J (D.J x) = x := by
  apply D.eval_inj
  intro y
  rw [D.eval_J,D.eval_J,D.negI_negI,D.M_involution]

lemma jnorm (x) : ‖D.J x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← ns, ← ns, ComplexHilbert.normSq, D.J_inner]; rfl

def jmap : D.Ltilde.Carrier →ₗᵢ[ℂ] D.Ltilde.Carrier where
  toFun := D.J
  map_add' := D.J_add
  map_smul' r := D.J_smul (pack r)
  norm_map' := jnorm D

def proj : D.Ltilde.Carrier →ₗ[ℂ] D.Ltilde.Carrier :=
  (2 : ℂ)⁻¹ • (LinearMap.id + (jmap D).toLinearMap)

lemma form (x) : symmetrize D x = (2 : ℂ)⁻¹ • (x + D.J x) := by
  have e : Cpx.half = pack (2 : ℂ)⁻¹ := by
    apply inj; apply Complex.ext <;> norm_num [val,pack,Cpx.half,Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
  unfold symmetrize
  rw [e]; rfl

lemma lands (x) : InL D (symmetrize D x) := by
  rw [fixed, symmetrize,D.J_smul,D.J_add,jj,D.Ltilde.add_comm]

lemma retract (x) (hx : InL D x) : symmetrize D x = x := by
  rw [form,(fixed D x).mp hx, ← two_smul ℂ x, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

lemma bound (x) : D.Ltilde.normSq (symmetrize D x) ≤ D.Ltilde.normSq x := by
  rw [ns,ns,form]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_smul,norm_inv]
  norm_num
  linarith [norm_add_le x (D.J x),jnorm D x]

lemma closedL : OMA.S_mo_386859.IsClosed D.Ltilde (InL D) := by
  intro u x hu hx
  rw [fixed]
  have h := lim _ _ _ hx
  have e : (jmap D) ∘ u = u := funext fun n => (fixed D _).mp (hu n)
  have t := ((jmap D).continuous.tendsto x).comp h
  rw [e] at t
  exact tendsto_nhds_unique t h

lemma adj (x y) : D.Ltilde.inner (symmetrize D x) y = D.Ltilde.inner x (symmetrize D y) := by
  apply inj
  change inner ℂ (symmetrize D x) y = inner ℂ x (symmetrize D y)
  have e : inner ℂ (D.J x) y = inner ℂ x (D.J y) := by
    have t := congrArg val (D.J_inner x (D.J y))
    rw [jj] at t
    exact t
  rw [form,form,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,e]
  rw [map_inv₀, show conj (2 : ℂ) = 2 by rw [← one_add_one_eq_two, map_add, map_one]]

variable (S : GelbartJacquetSetup G)

lemma dense (a) (ha : InL S.toDirectIntegralSystem a) (ε : ℝ) (he : 0 < ε) :
    ∃ F, S.Ltilde.normSq (S.Ltilde.sub a (S.Phi F)) < ε := by
  obtain ⟨x,hx,h⟩ := S.mellin_dense a ε he
  obtain ⟨F,hF⟩ := S.pseudo_eisenstein_formula x hx
  refine ⟨F,?_⟩
  rw [hF]
  have t := (bound S.toDirectIntegralSystem (S.Ltilde.sub a x)).trans_lt h
  have e (z) : symmetrize S.toDirectIntegralSystem z = proj S.toDirectIntegralSystem z :=
    form _ _
  rw [e] at t
  change S.Ltilde.normSq (proj _ (a - x)) < ε at t
  rw [map_sub, ← e, ← e, retract _ _ ha] at t
  exact t

def phi : S.Vperp.Carrier →L[ℂ] S.Ltilde.Carrier := by
  let f : S.Vperp.Carrier →ₗ[ℂ] S.Ltilde.Carrier :=
    { toFun := S.Phi
      map_add' := S.Phi_add
      map_smul' := fun r => S.Phi_smul (pack r) }
  exact f.mkContinuous √(Classical.choose S.Phi_bounded) (by
    intro x
    obtain ⟨hc,h⟩ := Classical.choose_spec S.Phi_bounded
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hc,← ns,← ns]
    exact h x)

def K := (phi S).ker

lemma vc (v) : Vcont S v ↔ v ∈ (K S)ᗮ := by
  rw [Submodule.mem_orthogonal']
  exact ⟨fun h w hw => congrArg val (h w hw),fun h w hw => inj (h w hw)⟩

lemma splitV (v) : ∃ w c, Vsp S w ∧ Vcont S c ∧ v = S.Vperp.add w c := by
  have : CompleteSpace (K S) := (phi S).isClosed_ker.completeSpace_coe
  obtain ⟨w,hw,c,hc,e⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K S) v
  exact ⟨w,c,hw,(vc S c).mpr hc,e⟩

def iso : (K S)ᗮ →ₗᵢ[ℂ] S.Ltilde.Carrier where
  toLinearMap := (phi S).toLinearMap.domRestrict (K S)ᗮ
  norm_map' x := by
    change ‖S.Phi x‖ = ‖(x : S.Vperp.Carrier)‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← ns,← ns]
    exact S.Phi_isometry_on_Vcont _ ((vc S _).mpr x.property)

lemma rangeEq (a) : InRangePhi S a ↔ a ∈ Set.range (iso S) := by
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨w,c,hw,hc,e⟩ := splitV S v
    refine ⟨⟨c,(vc S _).mp hc⟩,?_⟩
    unfold Vsp at hw
    rw [e,S.Phi_add,hw,S.Ltilde.zero_add]
    rfl
  · rintro ⟨x,rfl⟩
    exact ⟨x,rfl⟩

lemma onto (a) (ha : InL S.toDirectIntegralSystem a) : InRangePhi S a := by
  rw [rangeEq]
  apply (iso S).isometry.isUniformInducing.isComplete_range.isClosed.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨v,hv⟩ := dense S a ha (ε^2) (by positivity)
  rw [ds] at hv
  exact ⟨_,(rangeEq S _).mp ⟨v,rfl⟩,(sq_lt_sq₀ dist_nonneg he.le).mp hv⟩

lemma symProj (x) : symmetrize D x = proj D x := form D x

lemma perpProj (x) (hx : InL D x) :
    OrthComplement D.Ltilde (fun w => symmetrize D w = D.Ltilde.zero) x := by
  intro w hw
  have t := adj D x w
  rw [retract D x hx,hw] at t
  rw [t]
  apply inj
  exact inner_zero_right (𝕜 := ℂ) x

lemma fixProj (x) (hx : OrthComplement D.Ltilde
    (fun w => symmetrize D w = D.Ltilde.zero) x) : symmetrize D x = x := by
  let y := symmetrize D x
  have hy : InL D y := lands D x
  have h : symmetrize D (x-y) = D.Ltilde.zero := by
    rw [symProj,map_sub,← symProj,← symProj,retract D y hy]
    exact sub_self y
  have t : inner ℂ (x-y) (x-y) = 0 := by
    rw [inner_sub_left,show inner ℂ x (x-y) = 0 from congrArg val (hx _ h),
      show inner ℂ y (x-y) = 0 from congrArg val (perpProj D y hy _ h),sub_self]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp t)).symm

def setup : GelbartJacquetSetup G where
  toDirectIntegralSystem := D
  Vperp := D.Ltilde
  repV := D.rep
  Phi := symmetrize D
  Phi_add x y := by simp only [symProj]; exact map_add (proj D) x y
  Phi_smul a x := by
    have e : a = pack (conj (val a)) := by
      apply inj; apply Complex.ext <;> simp [pack,val]
    rw [e,symProj,symProj]
    exact map_smul (proj D) (conj (val a)) x
  Phi_equivariant g x := by
    rw [symmetrize,symmetrize,D.rep.act_smul,D.rep.act_add,D.J_equivariant]
  Phi_mem_L := lands D
  Phi_bounded := ⟨1,by norm_num,fun x => by rw [one_mul]; exact bound D x⟩
  Phi_isometry_on_Vcont x hx := by rw [fixProj D x hx]
  MellinImages _ := True
  mellin_dense x ε he := by
    refine ⟨x,trivial,?_⟩
    rw [ds,dist_self]; simpa
  pseudo_eisenstein_formula x _ := ⟨x,rfl⟩

def raw (z : ℂ) : Cpx := ⟨z.re,z.im⟩

def hilb (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    ComplexHilbert where
  Carrier := E
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul a x := conj (val a) • x
  inner x y := raw (inner ℂ x y)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  one_smul x := by change conj (1 : ℂ) • x = x; simp
  mul_smul a b x := by
    change conj (val a * val b) • x = _
    rw [map_mul,mul_smul]
  smul_add a := smul_add _
  add_smul a b x := by
    change conj (val a + val b) • x = _
    rw [map_add,add_smul]
  inner_add_left x y z := by rw [inner_add_left]; rfl
  inner_smul_left a x y := by
    rw [inner_smul_left, starRingEnd_self_apply]; rfl
  inner_conj_symm x y := by rw [← inner_conj_symm]; rfl
  inner_self_re_nonneg x := inner_self_nonneg (𝕜 := ℂ)
  inner_self_im_zero x := inner_self_im (𝕜 := ℂ) x
  inner_self_eq_zero_iff x := by
    change RCLike.re (inner ℂ x x) = 0 ↔ x = 0
    rw [← norm_sq_eq_re_inner]; simp
  complete u hu := by
    have e (x y : E) : (raw (inner ℂ (x + -y) (x + -y))).re = dist x y ^ 2 := by
      rw [dist_eq_norm,norm_sq_eq_re_inner (𝕜 := ℂ),sub_eq_add_neg]; rfl
    simp only [e] at hu ⊢
    have c : CauchySeq u := by
      apply Metric.cauchySeq_iff.mpr
      intro ε he
      obtain ⟨N,hN⟩ := hu (ε^2) (by positivity)
      exact ⟨N,fun m hm n hn => (sq_lt_sq₀ dist_nonneg he.le).mp (hN m n hm hn)⟩
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete c
    refine ⟨x,fun ε he => ?_⟩
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hx (√ε) (by positivity)
    exact ⟨N,fun n hn => (Real.lt_sqrt dist_nonneg).mp (hN n hn)⟩

abbrev PairC := WithLp 2 (ℂ × ℂ)
def flipC (x : PairC) : PairC := WithLp.toLp 2 (x.ofLp.2,x.ofLp.1)

lemma flipInner (x y : PairC) : inner ℂ (flipC x) (flipC y) = inner ℂ x y := by
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply,add_comm]
  rfl

def demo : DirectIntegralSystem Unit where
  Ltilde := hilb PairC
  rep := {
    act := fun _ x => x
    act_add := fun _ _ _ => rfl
    act_smul := fun _ _ _ => rfl
    act_inner := fun _ _ _ => rfl
    act_surj := fun _ x => ⟨x,rfl⟩ }
  I := Bool
  negI := Bool.not
  negI_negI := Bool.not_not
  Fiber := PairC
  eval x _ := x
  eval_inj _ _ h := h true
  M _ := flipC
  M_involution _ _ := rfl
  J := flipC
  eval_J _ _ := rfl
  J_add _ _ := rfl
  J_smul _ _ := rfl
  J_inner x y := congrArg raw (flipInner x y)
  J_equivariant _ _ := rfl

lemma killed (x) (hx : D.J x = -x) : symmetrize D x = D.Ltilde.zero := by
  rw [form,hx,add_neg_cancel,smul_zero]; rfl

lemma equivCont (g v) (hv : Vcont S v) : Vcont S (S.repV.act g v) := by
  intro w hw
  obtain ⟨u,rfl⟩ := S.repV.act_surj g w
  rw [S.repV.act_inner]
  apply hv
  unfold Vsp at *
  rw [S.Phi_equivariant] at hw
  apply (S.Ltilde.inner_self_eq_zero_iff _).mp
  rw [← S.rep.act_inner g,hw]
  exact (S.Ltilde.inner_self_eq_zero_iff _).mpr rfl

end
end OMA.Aux_mo_386859

open OMA.S_mo_386859 OMA.Aux_mo_386859

theorem OMA.solution : type_of% @OMA.S_mo_386859.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro G D
    refine ⟨lands D,retract D,fun h => retract D _ (lands D h),adj D,bound D,?_,closedL D⟩
    intro g x
    rw [symmetrize,symmetrize,D.rep.act_smul,D.rep.act_add,D.J_equivariant]
  · intro G S
    refine ⟨dense S,?_⟩
    intro a ha h
    apply (S.Ltilde.inner_self_eq_zero_iff a).mp
    rw [h a (onto S a ha)]
    rfl
  · intro G S
    refine ⟨splitV S,?_,onto S,?_,?_,fun g v hv => ⟨equivCont S g v hv,S.Phi_equivariant g v⟩⟩
    · intro u x hu hx
      apply onto
      apply closedL S.toDirectIntegralSystem u x _ hx
      intro n
      obtain ⟨v,e⟩ := hu n
      rw [← e]
      exact S.Phi_mem_L v
    · intro a ha
      obtain ⟨v,hv⟩ := (rangeEq S a).mp (onto S a ha)
      refine ⟨v,(vc S _).mpr v.property,hv,?_⟩
      intro w hw ew
      exact congrArg Subtype.val ((iso S).injective
        (show iso S ⟨w,(vc S _).mp hw⟩ = iso S v from ew.trans hv.symm))
    · intro x y hx hy
      apply inj
      exact (iso S).inner_map_map ⟨x,(vc S _).mp hx⟩ ⟨y,(vc S _).mp hy⟩
  · let x : PairC := WithLp.toLp 2 (1,1)
    let y : PairC := WithLp.toLp 2 (1,-1)
    have hx : InL demo x := (fixed demo x).mpr rfl
    have nx : x ≠ 0 := fun h => one_ne_zero (α := ℂ) (congrArg (fun z : PairC => z.ofLp.1) h)
    have ny : y ≠ 0 := fun h => one_ne_zero (α := ℂ) (congrArg (fun z : PairC => z.ofLp.1) h)
    have ne : flipC y ≠ y := by
      intro h
      have e : (-1 : ℂ) = 1 := congrArg (fun z : PairC => z.ofLp.1) h
      norm_num at e
    have hy : demo.J y = demo.Ltilde.neg y := by
      change WithLp.toLp 2 ((-1 : ℂ), (1 : ℂ)) = WithLp.toLp 2 (-1,-(-1))
      rw [neg_neg]
    exact ⟨Unit,setup demo,⟨true,by change false ≠ true; decide⟩,⟨true,y,ne⟩,
      ⟨y,killed demo y hy,ny⟩,⟨x,perpProj demo x hx,nx⟩,⟨x,hx,nx⟩,
      ⟨y,fun h => ne ((fixed demo y).mp h)⟩⟩
