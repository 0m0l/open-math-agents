import OMAStatements.S_mo_336869
import Mathlib
open OMA.S_mo_336869 Filter Topology OnePoint
namespace OMA_Helpers
abbrev M := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev D := DihedralGroup 8
abbrev H := M × D
abbrev Y := Sphere 1
abbrev X := OnePoint ℝ
noncomputable section
open scoped OnePoint
def e : X ≃ₜ Y := onePointEquivSphereOfFinrankEq (by simp)
abbrev V := Fin 2 → ℝ
abbrev B := Fin 2 → V
def r (g : H) : B := fun i j => g.1 i j
lemma det (g : H) : r g 0 0 * r g 1 1 - r g 0 1 * r g 1 0 = 1 := by
  have h := g.1.property
  rw [Matrix.det_fin_two] at h
  unfold r
  exact_mod_cast h
def p (v : V) : X := if v 1 = 0 then ∞ else ↑(v 0 / v 1)
def sec : X → V := OnePoint.rec ![1,0] (fun x => ![x,1])
@[simp] lemma si : sec ∞ = ![1,0] := rfl
@[simp] lemma sc (x : ℝ) : sec ↑x = ![x,1] := rfl
lemma ps (x : X) : p (sec x) = x := by
  induction x using OnePoint.rec with
  | infty => simp [p]
  | coe x => simp [p]
lemma sn (x : X) : sec x ≠ 0 := by
  induction x using OnePoint.rec with
  | infty => exact fun h => one_ne_zero (α := ℝ) (congrFun h 0)
  | coe x => exact fun h => one_ne_zero (α := ℝ) (congrFun h 1)
lemma scale (v : V) (c : ℝ) (hc : c ≠ 0) : p (c • v) = p v := by
  simp [p,hc,mul_div_mul_left _ _ hc]
lemma rep (v : V) (hv : v ≠ 0) : ∃ c : ℝ, c ≠ 0 ∧ v = c • sec (p v) := by
  by_cases h : v 1 = 0
  · have a : v 0 ≠ 0 := by
      intro hh
      apply hv
      funext i
      fin_cases i <;> simp [h,hh]
    refine ⟨_,a,?_⟩
    funext i
    fin_cases i <;> simp [p,h]
  refine ⟨_,h,?_⟩
  funext i
  fin_cases i <;> simp [p,h,mul_div_cancel₀ _ h]
def mv (m : B) (v : V) : V := fun i => m i 0 * v 0 + m i 1 * v 1
lemma mn (g : H) (v : V) (hv : v ≠ 0) : mv (r g) v ≠ 0 := by
  intro h
  have a := congrFun h 0
  have b := congrFun h 1
  simp only [mv,Pi.zero_apply] at a b
  apply hv
  funext i
  fin_cases i
  · change v 0 = 0
    linear_combination r g 1 1 * a - r g 0 1 * b - v 0 * det g
  · change v 1 = 0
    linear_combination r g 0 0 * b - r g 1 0 * a - v 1 * det g
def act (g : H) (x : X) := p (mv (r g) (sec x))
lemma ap (g : H) (v : V) (hv : v ≠ 0) : act g (p v) = p (mv (r g) v) := by
  obtain ⟨c,hc,h⟩ := rep v hv
  have hh : mv (r g) v = c • mv (r g) (sec (p v)) := by
    conv => lhs; rw [h]
    funext i
    simp [mv]
    ring
  rw [hh,scale _ _ hc]
  rfl
local instance : MulAction H X where
  smul := act
  one_smul x := by
    change p (mv _ _) = x
    have hh : mv (r 1) (sec x) = sec x := by
      funext i
      fin_cases i <;> simp [mv,r,Matrix.one_apply]
    rw [hh,ps]
  mul_smul g h x := by
    change p (mv (r (g*h)) (sec x)) = act g (p (mv (r h) (sec x)))
    rw [ap _ _ (mn _ _ (sn _))]
    congr 1
    funext i
    simp [mv,r,Matrix.mul_apply,Fin.sum_univ_two]
    ring
scoped instance : MulAction H Y := e.symm.toEquiv.mulAction H
lemma finAct (g : H) (x : ℝ) : g • (↑x : X) =
    if r g 1 0*x+r g 1 1 = 0 then ∞ else ↑((r g 0 0*x+r g 0 1)/(r g 1 0*x+r g 1 1)) := by
  change act g _ = _
  simp [act,mv,p]
lemma infAct (g : H) : g • (∞ : X) =
    if r g 1 0 = 0 then ∞ else ↑(r g 0 0/r g 1 0) := by
  change act g _ = _
  simp [act,mv,p]
lemma equivAct (g : H) (x : X) : g • e x = e (g • x) := by
  change e (g • e.symm (e x)) = _
  rw [e.symm_apply_apply]
lemma fg : Group.FG H := by
  have : Group.FG M := ⟨⟨{ModularGroup.S, ModularGroup.T}, by
    simpa using SpecialLinearGroup.SL2Z_generators⟩⟩
  infer_instance
local instance : Group.IsNilpotent D :=
  (show IsPGroup 2 D from IsPGroup.of_card (n := 4) (by rw [DihedralGroup.nat_card]; decide)).isNilpotent
lemma pc (v : V) (hv : v ≠ 0) : ContinuousAt p v := by
  by_cases h : v 1 = 0
  · have a : v 0 ≠ 0 := by
      intro hh
      apply hv
      funext i
      fin_cases i <;> simp [h,hh]
    intro U hu
    obtain ⟨O,ho,hop,hm⟩ := mem_nhds_iff.mp hu
    have hi : ∞ ∈ O := by simpa [p,h] using hm
    have hk := ((OnePoint.isOpen_iff_of_mem hi).mp hop).2
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
    have he : ∀ᶠ w : V in 𝓝 v, C * |w 1| < |w 0| :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp [h,a])
    change ∀ᶠ w in 𝓝 v, p w ∈ U
    filter_upwards [he] with w hw
    apply ho
    simp only [p]
    split
    · exact hi
    rename_i hn
    by_contra ht
    have hh : |w 0 / w 1| ≤ C := hC _ ht
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hn)] at hh
    exact hw.not_ge hh
  · apply ContinuousAt.congr (OnePoint.continuous_coe.continuousAt.comp
      ((continuous_apply (0 : Fin 2)).continuousAt.div (continuous_apply 1).continuousAt h))
    filter_upwards [(continuous_apply (1 : Fin 2)).continuousAt.eventually_ne h] with w hw
    simp [p,hw]
abbrev W := Metric.sphere (0 : V) 1
def qv (v : W) : Y := e (p v)
lemma vn (v : W) : v.val ≠ 0 := by
  have hh := v.property
  rw [Metric.mem_sphere,dist_zero_right] at hh
  exact norm_ne_zero_iff.mp (by rw [hh]; norm_num)
lemma qs : Function.Surjective qv := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  have hn := norm_ne_zero_iff.mpr (sn x)
  refine ⟨⟨‖sec x‖⁻¹ • sec x,by simp [norm_smul,hn]⟩,?_⟩
  simp [qv,scale _ _ (inv_ne_zero hn),ps]
lemma qc : Continuous qv := by
  apply e.continuous.comp
  exact continuous_iff_continuousAt.mpr fun v => (pc _ (vn v)).comp continuous_subtype_val.continuousAt
lemma aq (g : H) (v : W) : g • qv v = e (p (mv (r g) v)) := by
  rw [qv,equivAct]
  exact congrArg e (ap g _ (vn v))
lemma cc : ContinuousConstSMul H Y := by
  constructor
  intro g
  apply (IsQuotientMap.of_surjective_continuous qs qc).continuous_iff.mpr
  simp only [Function.comp_def,aq]
  apply e.continuous.comp
  apply continuous_iff_continuousAt.mpr
  intro v
  apply (pc _ (mn g _ (vn v))).comp (f := fun w : W => mv (r g) w.val)
  apply Continuous.continuousAt
  apply continuous_pi
  intro i
  exact (continuous_const.mul ((continuous_apply _).comp continuous_subtype_val)).add
    (continuous_const.mul ((continuous_apply _).comp continuous_subtype_val))
lemma escape (g : ℕ → H) (hg : Function.Injective g) :
    Tendsto (fun n => ‖r (g n)‖) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_int_gt b
  let S := {n | ‖r (g n)‖ < b}
  have bd (n : S) (i j : Fin 2) : (g n).1 i j ∈ Set.Icc (-k) k := by
    have hh := ((norm_le_pi_norm (r (g n) i) j).trans (norm_le_pi_norm _ i)).trans
      ((show ‖r (g n)‖ < b from n.property).trans hk).le
    rw [Real.norm_eq_abs,abs_le] at hh
    unfold r at hh
    exact_mod_cast hh
  let f : S → (Fin 2 → Fin 2 → Set.Icc (-k) k) × D :=
    fun n => (fun i j => ⟨_,bd n i j⟩, (g n).2)
  have hf : Function.Injective f := by
    intro n m h
    apply Subtype.ext
    apply hg
    apply Prod.ext
    · apply Subtype.ext
      ext i j
      exact congrArg (fun t => (t.1 i j).val) h
    have hh := congrArg Prod.snd h
    exact hh
  have hs : S.Finite := Finite.of_injective f hf
  obtain ⟨a,ha⟩ := hs.bddAbove
  filter_upwards [eventually_gt_atTop a] with i hi
  exact le_of_not_gt fun h => hi.not_ge (ha h)
lemma cross (v w : V) (hv : v ≠ 0) (hw : w ≠ 0)
    (he : v 0 * w 1 = w 0 * v 1) : p v = p w := by
  have aux (u : V) (hu : u ≠ 0) (h : u 1 = 0) : u 0 ≠ 0 := by
    intro ht
    apply hu
    funext i
    fin_cases i <;> simp [h,ht]
  by_cases a : v 1 = 0
  · rw [a,mul_zero] at he
    simp [p,a,(mul_eq_zero.mp he).resolve_left (aux v hv a)]
  have b : w 1 ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at he
    exact (mul_ne_zero (aux w hw hh) a) he.symm
  simp [p,a,b,(div_eq_div_iff a b).mpr he]
def dt (m : B) := m 0 0 * m 1 1 - m 0 1 * m 1 0
lemma rank (m : B) (hm : m ≠ 0) (hd : dt m = 0) :
    ∃ a b : X, ∀ v : V, v ≠ 0 → p v ≠ a → mv m v ≠ 0 ∧ p (mv m v) = b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hm
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  change m i j ≠ 0 at hj
  let k : V := ![-m i 1,m i 0]
  have hk : k ≠ 0 := by
    intro hh
    fin_cases j
    · exact hj (congrFun hh 1)
    · exact hj (neg_eq_zero.mp (congrFun hh 0))
  let w : V := fun l => m l j
  have hw : w ≠ 0 := fun h => hj (congrFun h i)
  refine ⟨p k,p w,fun v hv h => ?_⟩
  have hn : mv m v ≠ 0 := by
    intro he
    apply h
    apply cross _ _ hv hk
    have hh := congrFun he i
    simp [k,mv] at hh ⊢
    linarith
  refine ⟨hn,cross _ _ hn hw ?_⟩
  unfold dt at hd
  fin_cases j <;> simp [mv,w]
  · linear_combination -v 1 * hd
  · linear_combination v 0 * hd
def N (g : H) : B := ‖r g‖⁻¹ • r g
lemma rn (g : H) : ‖r g‖ ≠ 0 := by
  apply norm_ne_zero_iff.mpr
  intro h
  have hh := det g
  simp [h] at hh
lemma nact (g : H) (v : W) : g • qv v = e (p (mv (N g) v)) := by
  rw [aq]
  have h : mv (N g) v = ‖r g‖⁻¹ • mv (r g) v := by
    funext i
    simp [mv,N]
    ring
  rw [h,scale _ _ (inv_ne_zero (rn g))]
lemma cv : ConvergenceAction H Y := by
  refine ⟨cc,fun g hg => ?_⟩
  have hN (n : ℕ) : N (g n) ∈ Metric.sphere (0 : B) 1 := by
    simp [N,norm_smul,inv_mul_cancel₀ (rn _)]
  obtain ⟨m,hm,φ,hφ,ht⟩ := (isCompact_sphere (0 : B) 1).tendsto_subseq hN
  change Tendsto (fun n => N (g (φ n))) atTop (𝓝 m) at ht
  have hd : dt m = 0 := by
    have hc : Continuous dt := by unfold dt; fun_prop
    apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp ht)
    have h := ((escape g hg).comp hφ.tendsto_atTop).inv_tendsto_atTop
    have hh : Tendsto (fun i => (‖r (g (φ i))‖)⁻¹ * (‖r (g (φ i))‖)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def,zero_mul] using! h.mul h
    apply hh.congr' (show
        (fun i => (‖r (g (φ i))‖)⁻¹ * (‖r (g (φ i))‖)⁻¹) =ᶠ[atTop]
        (dt ∘ fun n => N (g (φ n))) from by
          filter_upwards with n
          simp [dt,N]
          linear_combination -(‖r (g (φ n))‖⁻¹)^2 * det (g (φ n)))
  have hn : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨a,b,hr⟩ := rank m hn hd
  refine ⟨φ,e a,e b,hφ,fun K hK ha U hU => ?_⟩
  let F : B × W → Y := fun t => e (p (mv t.1 t.2))
  have hsub : {m} ×ˢ (qv ⁻¹' K) ⊆ interior (F ⁻¹' U) := by
    rintro ⟨m',v⟩ ⟨(he : m' = m),hv⟩
    subst m'
    obtain ⟨hnv,hb⟩ := hr _ (vn v) (fun h => ha (by rw [← h]; exact hv))
    have hc : Continuous (fun t : B × W => mv t.1 t.2) := by
      apply continuous_pi
      intro i
      have a (j : Fin 2) : Continuous (fun t : B × W => t.1 i j * t.2.val j) :=
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
          ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
      exact (a 0).add (a 1)
    have hf : ContinuousAt F (m,v) := e.continuous.continuousAt.comp
      ((pc _ hnv).comp (x := (m,v)) (f := fun t : B × W => mv t.1 t.2) hc.continuousAt)
    exact mem_interior_iff_mem_nhds.mpr (hf (by simpa [F,hb] using hU))
  obtain ⟨L,R,hl,_,hml,hr',hLR⟩ := generalized_tube_lemma isCompact_singleton
    (hK.isClosed.preimage qc).isCompact isOpen_interior hsub
  filter_upwards [ht (hl.mem_nhds (hml (Set.mem_singleton m)))] with n hn'
  intro x hx
  obtain ⟨v,rfl⟩ := qs x
  rw [nact]
  exact interior_subset (s := F ⁻¹' U) (hLR (show (N (g (φ n)),v) ∈ L ×ˢ R from ⟨hn',hr' hx⟩))
open scoped commutatorElement
lemma big : 3 ≤ Group.nilpotencyClass D := by
  by_contra! h
  have he := (upperCentralSeries_eq_top_iff_nilpotencyClass_le (G := D) (n := 2)).mpr
    (by omega)
  let a : D := DihedralGroup.r 1
  let b : D := DihedralGroup.sr 0
  have ha : a ∈ Subgroup.upperCentralSeries D 2 := by rw [he]; trivial
  have hab := Subgroup.mem_upperCentralSeries_succ_iff.mp
    (Subgroup.mem_upperCentralSeries_succ_iff.mp ha b) b
  simp at hab
  revert hab
  decide

lemma nil (x : Y) (hc : ∀ g h : H, g • x = x → h • x = x → g.1*h.1 = h.1*g.1) :
    Group.IsNilpotent (MulAction.stabilizer H x) ∧
    3 ≤ Group.nilpotencyClass (MulAction.stabilizer H x) := by
  let f := (MonoidHom.snd M D).comp (MulAction.stabilizer H x).subtype
  have hs : Function.Surjective f := by
    intro d
    refine ⟨⟨(1,d),?_⟩,rfl⟩
    rw [MulAction.mem_stabilizer_iff]
    change (1 : H) • x = x
    exact one_smul _ _
  have hn : Group.IsNilpotent (MulAction.stabilizer H x) := by
    apply isNilpotent_of_ker_le_center f
    intro g hg
    rw [Subgroup.mem_center_iff]
    intro h
    apply Subtype.ext
    apply Prod.ext
    · exact hc h.val g.val h.property g.property
    · change g.val.2 = 1 at hg
      change h.val.2 * g.val.2 = g.val.2 * h.val.2
      simp [hg]
  exact ⟨hn,big.trans (Group.nilpotencyClass_le_of_surjective f hs)⟩

def t (n : ℤ) : H := (⟨!![1,n;0,1],by simp [Matrix.det_fin_two]⟩,1)
def z : Y := e ∞
def u (x : ℝ) : Y := e ↑x
lemma tz (n : ℤ) : t n • z = z := by simp [z,equivAct,infAct,r,t]
lemma tu (n : ℤ) (x : ℝ) : t n • u x = u (x+n) := by
  simp [u,equivAct,finAct,r,t]
lemma uz (x : ℝ) : u x ≠ z := by simp [u,z]
lemma cover {y : Y} (h : y ≠ z) : ∃ x, y = u x := by
  obtain ⟨x,rfl⟩ := e.surjective y
  induction x using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe x => exact ⟨x,rfl⟩

lemma fixZ (g : H) (hg : g • z = z) :
    g.1 1 0 = 0 ∧ g.1 0 0 = g.1 1 1 ∧ (g.1 1 1 = 1 ∨ g.1 1 1 = -1) := by
  have hc : g.1 1 0 = 0 := by simpa [z,equivAct,infAct,r] using hg
  have hd := g.1.property
  rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at hd
  have he := Int.isUnit_iff.mp (show IsUnit (g.1 1 1) from ⟨⟨_,_,(mul_comm _ _).trans hd,hd⟩,rfl⟩)
  rcases he with he | he <;> simp [he] at hd <;> simp [hc,he,hd]
  omega
lemma par : BoundedParabolic H z := by
  refine ⟨Infinite.of_injective (fun n : ℤ => (⟨t n,tz n⟩ : MulAction.stabilizer H z)) ?_,?_,?_⟩
  · intro i j h
    exact congrArg (fun g : MulAction.stabilizer H z => g.val.1 0 1) h
  · intro K hk hz
    have hc : IsCompact (u ⁻¹' K) := by
      have hh := (OnePoint.isOpen_iff_of_mem (s := (e ⁻¹' K)ᶜ) (show ∞ ∈ (e ⁻¹' K)ᶜ from hz)).mp
        (hk.isClosed.preimage e.continuous).isOpen_compl
      simpa +unfoldPartialApp [u,Set.preimage_compl,Set.preimage_preimage] using hh.2
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (f := id) continuousOn_id
    by_contra hin
    let f := Set.Infinite.natEmbedding _ hin
    let g : ℕ → H := fun n => (f n).val
    obtain ⟨n,hn⟩ := ((escape g (Subtype.val_injective.comp f.injective)).eventually
      (eventually_gt_atTop (max 1 (C+C)))).exists
    obtain ⟨hg,y,hy,hy'⟩ := (f n).property
    obtain ⟨x,rfl⟩ := cover (show y ≠ z from fun he => hz (he ▸ hy))
    have hx : |x| ≤ C := by simpa using hC x hy
    change g n • u x ∈ K at hy'
    obtain ⟨h0,h1,h2⟩ := fixZ (g n) hg
    apply hn.not_ge
    have hp : 0 ≤ max 1 (C+C) := le_trans zero_le_one (le_max_left _ _)
    have hb : |((g n).1 0 1 : ℝ)| ≤ C+C := by
      rcases h2 with h | h
      · have ht : u (x+(g n).1 0 1) ∈ K := by simpa [u,equivAct,finAct,r,h0,h1,h] using hy'
        have hh := hC _ (show _ ∈ u ⁻¹' K from ht)
        simp only [id_eq,Real.norm_eq_abs] at hh
        rw [abs_le] at hx hh ⊢
        constructor <;> linarith
      · have ht : u (x-(g n).1 0 1) ∈ K := by simpa [u,equivAct,finAct,r,h0,h1,h,sub_eq_add_neg,div_neg,neg_add,add_comm] using hy'
        have hh := hC _ (show _ ∈ u ⁻¹' K from ht)
        simp only [id_eq,Real.norm_eq_abs] at hh
        rw [abs_le] at hx hh ⊢
        constructor <;> linarith
    refine (pi_norm_le_iff_of_nonneg hp).mpr fun i => (pi_norm_le_iff_of_nonneg hp).mpr fun j => ?_
    fin_cases i <;> fin_cases j <;> rcases h2 with h|h <;>
      norm_num [r,h0,h1,h] <;> grind
  · refine ⟨u '' Set.Icc 0 1, isCompact_Icc.image (e.continuous.comp OnePoint.continuous_coe),?_,?_⟩
    · rintro ⟨x,_,h⟩
      exact uz x h
    intro y hy
    obtain ⟨x,rfl⟩ := cover hy
    refine ⟨t (-⌊x⌋),tz _,?_⟩
    rw [tu]
    exact ⟨_,⟨by push_cast; linarith [Int.floor_le x],by push_cast; linarith [Int.lt_floor_add_one x]⟩,rfl⟩

local instance : ContinuousConstSMul H Y := cc
lemma move (g : H) : BoundedParabolic H (g • z) := by
  obtain ⟨hi,hp,K,hk,hn,ht⟩ := par
  refine ⟨Infinite.of_injective _ (MulAction.stabilizerEquivStabilizer
    (show g • z = g • z from rfl)).injective,?_,?_⟩
  · intro L hl hm
    let f := MulAut.conj g⁻¹
    refine (hp ((fun y : Y => g • y) ⁻¹' L)
      (hl.isClosed.preimage (continuous_const_smul g)).isCompact hm).preimage
      (f.injective.injOn) |>.subset ?_
    rintro h ⟨hh,y,hy,hy'⟩
    refine ⟨?_,g⁻¹ • y,?_,?_⟩ <;> simp [f,MulAut.conj_apply,mul_smul,hh,hy,hy']
  · refine ⟨(fun y => g • y) '' K,hk.image (continuous_const_smul g),?_,?_⟩
    · simpa using hn
    intro y hy
    obtain ⟨h,hh,hh'⟩ := ht (g⁻¹ • y) (by simpa [inv_smul_eq_iff] using hy)
    exact ⟨g*h*g⁻¹, by simp [mul_smul,hh],_,hh',by simp [mul_smul]⟩
def mat (q : ℚ) : H :=
  let a := q.isCoprime_num_den.choose
  let b := q.isCoprime_num_den.choose_spec.choose
  (⟨!![-a,-b;(q.den : ℤ),-q.num],by
    simp only [Matrix.det_fin_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    dsimp [a,b]
    linear_combination q.isCoprime_num_den.choose_spec.choose_spec⟩,1)
lemma pole (q : ℚ) : mat q • u q = z := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : (q.den : ℝ) * (q : ℝ) = q.num := by rw [Rat.cast_def]; field_simp
  simp [u,z,equivAct,finAct,r,mat,he]

lemma sep (x : ℝ) (hx : Irrational x) (q : ℚ) (hq : |x - q| < 1 / (q.den : ℝ)^2) :
    ∃ (g : H) (a b : ℝ), g • u q = z ∧ g • u x = u a ∧ g • z = u b ∧
      a ∈ Set.Icc 0 1 ∧ 1 < |a-b| := by
  let g := mat q
  let c := r g 1 0
  let d := r g 1 1
  have hc : c = (q.den : ℝ) := by simp [c,r,g,mat]
  have hc' : 0 < c := by rw [hc]; exact_mod_cast q.den_pos
  have hd : d = -(q.num : ℝ) := by simp [d,r,g,mat]
  have he : c*x+d = c*(x-q) := by
    rw [hd,Rat.cast_def,← hc]
    field_simp
    <;> ring
  have hn : c*x+d ≠ 0 := by
    rw [he]
    exact mul_ne_zero hc'.ne' (sub_ne_zero.mpr (fun h => hx ⟨q,h.symm⟩))
  let a := (r g 0 0*x+r g 0 1)/(c*x+d)
  let b := r g 0 0/c
  have ha : g • u x = u a := by
    unfold u
    rw [equivAct,finAct,if_neg hn]
  have hb : g • z = u b := by
    unfold u z
    rw [equivAct,infAct,if_neg hc'.ne']
  let k := -⌊a⌋
  refine ⟨t k * g,a+k,b+k,by rw [mul_smul,pole,tz],by rw [mul_smul,ha,tu],
    by rw [mul_smul,hb,tu],?_,?_⟩
  · simp only [Set.mem_Icc,k,Int.cast_neg]
    constructor <;> linarith [Int.floor_le a, Int.lt_floor_add_one a]
  rw [add_sub_add_right_eq_sub]
  have hdet : r g 0 0*d-r g 0 1*c = 1 := det g
  have hf : (a-b)*(c*(c*x+d)) = -1 := by
    unfold a b
    rw [sub_mul,← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hn, ← mul_assoc,div_mul_cancel₀ _ hc'.ne']
    linear_combination -hdet
  have hlt : |c*(c*x+d)| < 1 := by
    rw [he,← mul_assoc,← sq,abs_mul,abs_of_nonneg (sq_nonneg _),hc]
    exact (lt_div_iff₀' (by positivity)).mp hq
  have hh := congrArg abs hf
  rw [abs_mul,abs_neg,abs_one] at hh
  nlinarith [abs_nonneg (c*(c*x+d))]
lemma commZ (g h : H) (hg : g • z = z) (hh : h • z = z) : g.1*h.1 = h.1*g.1 := by
  obtain ⟨a,b,_⟩ := fixZ g hg
  obtain ⟨c,d,_⟩ := fixZ h hh
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,a,b,c,d] <;> ring

lemma irreq (x : ℝ) (hx : Irrational x) (a b c d : ℤ)
    (h : a*x+b = c*x+d) : a = c ∧ b = d := by
  by_cases he : a = c
  · subst c
    simpa using h
  exfalso
  apply hx
  refine ⟨((d : ℚ)-b)/(a-c),?_⟩
  push_cast
  apply (div_eq_iff (sub_ne_zero.mpr (by exact_mod_cast he))).mpr
  linarith

lemma commI (x : ℝ) (hx : Irrational x) (g h : H) (hg : g • u x = u x) (hh : h • u x = u x) :
    g.1*h.1 = h.1*g.1 := by
  have aux (w : H) (hw : w • u x = u x) :
      r w 0 0*x+r w 0 1 = x*(r w 1 0*x+r w 1 1) := by
    simp only [u,equivAct,finAct,e.injective.eq_iff] at hw
    split at hw
    · simp at hw
    · rename_i hn
      exact (div_eq_iff hn).mp (OnePoint.coe_injective hw)
  have he (i : Fin 2) :
      (g.1*h.1).val i 0 = (h.1*g.1).val i 0 ∧
      (g.1*h.1).val i 1 = (h.1*g.1).val i 1 := by
    apply irreq x hx
    simp [Matrix.mul_apply,Fin.sum_univ_two]
    have a := aux g hg
    have b := aux h hh
    unfold r at a b
    fin_cases i
    · linear_combination (norm := ring!) ((g.1 0 0 : ℝ) - (g.1 1 0 : ℝ)*x - g.1 1 1) * b -
        ((h.1 0 0 : ℝ) - (h.1 1 0 : ℝ)*x - h.1 1 1) * a
    · linear_combination (norm := ring!) (g.1 1 0 : ℝ) * b - (h.1 1 0 : ℝ) * a
  apply Subtype.ext
  ext i j
  fin_cases j
  · exact (he i).1
  · exact (he i).2
lemma commR (q : ℚ) (g h : H) (hg : g • u q = u q) (hh : h • u q = u q) :
    g.1*h.1 = h.1*g.1 := by
  have aux (w : H) (hw : w • u q = u q) : (mat q * w * (mat q)⁻¹) • z = z := by
    rw [← pole q]
    simp [mul_smul,hw]
  have h' := commZ _ _ (aux g hg) (aux h hh)
  simp [mul_assoc] at h'
  simpa [← mul_assoc] using h'
lemma ue : IsEmbedding u := e.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
lemma cone (x : ℝ) (hx : Irrational x) : Conical H (u x) := by
  let f := (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx).natEmbedding
  let q : ℕ → ℚ := fun n => (f n).val
  have hq (n : ℕ) : |x - q n| < 1 / ((q n).den : ℝ)^2 := (f n).property
  choose g a b hp ha hb hi hs using fun n => sep x hx (q n) (hq n)
  have hg : Function.Injective g := by
    intro i j h
    apply f.injective
    apply Subtype.ext
    have he := hp i
    rw [h,← hp j] at he
    have hh := ue.injective (MulAction.injective _ he)
    exact_mod_cast hh
  obtain ⟨φ,A,B',hφ,ht⟩ := cv.2 g hg
  obtain ⟨l,_,ψ,hψ,hl⟩ := isCompact_Icc.tendsto_subseq (fun i => hi (φ i))
  let s := φ ∘ ψ
  let w := g ∘ s
  have hw : Function.Injective w := hg.comp (hφ.injective.comp hψ.injective)
  have hwx : Tendsto (fun n => w n • u x) atTop (𝓝 (u l)) := by
    simp only [w,s,Function.comp_apply,ha]
    exact ue.continuous.continuousAt.tendsto.comp hl
  have hw' (y : Y) (hy : y ≠ A) : Tendsto (fun n => w n • y) atTop (𝓝 B') := by
    intro U hU
    have ht' := ht {y} isCompact_singleton (by simpa using hy.symm) U hU
    change ∀ᶠ n in atTop, w n • y ∈ U
    filter_upwards [hψ.tendsto_atTop.eventually ht'] with n hn
    exact hn _ rfl
  have diff (hz : z ≠ A) : u l ≠ B' := by
    intro h
    have htz := hw' z hz
    rw [← h] at htz
    have htb : Tendsto (fun n => b (s n)) atTop (𝓝 l) := by
      apply ue.tendsto_nhds_iff.mpr
      simpa only [w,Function.comp_apply,hb,Function.comp_def] using htz
    have hh : Tendsto (fun n => |a (s n) - b (s n)|) atTop (𝓝 0) := by
      simpa [s,Function.comp_def] using (hl.sub htb).abs
    obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds zero_lt_one)).exists
    exact (hs _).not_ge (le_of_lt hn)
  have hex : u x = A := by
    by_contra h
    have he := tendsto_nhds_unique hwx (hw' _ h)
    have hz : z = A := by by_contra hh; exact diff hh he
    let K := u '' Set.Icc (x-1) (x+1)
    have hk : IsCompact K := isCompact_Icc.image ue.continuous
    have hn : A ∉ K := by
      rw [← hz]
      rintro ⟨t,_,ht'⟩
      exact uz _ ht'
    have ho : {z}ᶜ ∈ 𝓝 B' := by
      rw [← he]
      exact isClosed_singleton.isOpen_compl.mem_nhds (uz l)
    obtain ⟨i,hi'⟩ := (ht K hk hn _ ho).exists
    have hmem : (q (φ i) : ℝ) ∈ Set.Icc (x-1) (x+1) := by
      have hp' : (1 : ℝ) ≤ (q (φ i)).den := by exact_mod_cast (q (φ i)).den_pos
      have hd : (1 : ℝ) ≤ ((q (φ i)).den : ℝ)^2 := by nlinarith
      have ha' := (hq (φ i)).trans_le (one_div_le_one_div_of_le zero_lt_one hd)
      rw [abs_lt] at ha'
      constructor <;> linarith
    exact hi' _ ⟨_,hmem,rfl⟩ (hp _)
  subst A
  exact ⟨w,_,_,hw,diff (uz x).symm,hwx,hw'⟩
end
end OMA_Helpers
open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_336869.main := by
  refine ⟨1,H,inferInstance,inferInstance,by decide,fg,cv,?_,⟨z,par⟩,?_⟩
  · intro y
    by_cases h : y = z
    · exact Or.inr (h.symm ▸ par)
    obtain ⟨x,rfl⟩ := cover h
    by_cases hx : Irrational x
    · exact Or.inl (cone x hx)
    simp only [Irrational,not_not] at hx
    obtain ⟨q,rfl⟩ := hx
    right
    have hh := move (mat q)⁻¹
    rwa [← pole q,inv_smul_smul] at hh
  · intro y _
    apply nil
    by_cases h : y = z
    · subst y
      exact commZ
    obtain ⟨x,rfl⟩ := cover h
    by_cases hx : Irrational x
    · exact commI x hx
    simp only [Irrational,not_not] at hx
    obtain ⟨q,rfl⟩ := hx
    exact commR q
