import OMAStatements.S_mo_56379
import Mathlib
open Set Metric MeasureTheory Filter Topology OMA.S_mo_56379
open scoped RealInnerProductSpace Pointwise ENNReal
noncomputable section
namespace Mo
variable {K : Set Space}

lemma bound (h : Body K) (f : Space →L[ℝ] ℝ) (b : ℝ)
    (hf : ∀ x ∈ K, 0 ≤ f x + b) {D : Set Space} (hd : MeasurableSet D)
    (L : Space →ₗ[ℝ] Space) (p : Space) (hn : L.det ≠ 0)
    (hi : ∀ x ∈ D, L x + p ∈ K) :
    |L.det| * (∫ x in D, (f (L x + p) + b)) ≤ volume.real K * b := by
  let A := L.toContinuousLinearMap
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp
    (by by_contra e; exact hn (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr e))
  have sub : (fun x => L x + p) '' D ⊆ K := image_subset_iff.mpr hi
  have eq := integral_image_eq_integral_abs_det_fderiv_smul
    (f := fun x => L x + p) (f' := fun _ => A) volume hd
    (fun x _ => (A.hasFDerivAt.add_const p).hasFDerivWithinAt)
    (fun x _ y _ e => inj (add_right_cancel e)) (fun x => f x + b)
  simp only [smul_eq_mul, integral_const_mul] at eq
  have i : IntegrableOn (fun x => f x) K := f.continuous.continuousOn.integrableOn_compact h.compact
  have j : IntegrableOn (fun _ : Space => b) K :=
    continuous_const.continuousOn.integrableOn_compact h.compact
  have m := setIntegral_mono_set (i.add j)
    (ae_restrict_of_forall_mem h.compact.measurableSet hf) (ae_of_all _ sub)
  change (∫ x in (fun x => L x + p) '' D, f x + b) ≤ ∫ x in K, f x + b at m
  rw [eq, integral_add i j, f.integral_comp_comm (φ := fun x => x)
    (continuous_id.continuousOn.integrableOn_compact h.compact), h.centered, map_zero,
    zero_add, setIntegral_const, smul_eq_mul] at m
  exact m

lemma opp (h : Body K) {x : Space} (hx : x ∈ K) : (-1/3 : ℝ) • x ∈ K := by
  by_contra hn
  obtain ⟨f,u,a,c⟩ := geometric_hahn_banach_point_closed h.convex h.compact.isClosed hn
  rw [map_smul, smul_eq_mul] at a
  have hu := c 0 (interior_subset h.inside)
  rw [map_zero] at hu
  have hv : 0 < volume.real K := ENNReal.toReal_pos
    (volume.measure_pos_of_mem_nhds (mem_interior_iff_mem_nhds.mp h.inside)).ne'
    h.compact.measure_lt_top.ne
  have aux (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      t^3 * f x ≤ (-u) * (1+t+t^2 ) := by
    let L : Space →ₗ[ℝ] Space := t • LinearMap.id
    have d : L.det = t^3 := by simp [L,LinearMap.det_smul,Space]
    have m := bound h f (-u) (fun y hy => by linarith [c y hy])
      h.compact.measurableSet L ((1-t) • x) (by rw [d]; positivity)
      (fun y hy => h.convex hy hx ht.le (by linarith) (by ring))
    have i : IntegrableOn (fun y => t * f y) K :=
      (continuous_const.mul f.continuous).continuousOn.integrableOn_compact h.compact
    have j : IntegrableOn (fun _ : Space => (1-t)*f x + -u) K :=
      continuous_const.continuousOn.integrableOn_compact h.compact
    rw [d, abs_of_pos (by positivity)] at m
    simp only [L,LinearMap.smul_apply,LinearMap.id_apply,map_add,map_smul,smul_eq_mul,
      add_assoc,integral_add i j, integral_const_mul] at m
    rw [f.integral_comp_comm (φ := fun y => y) (continuous_id.continuousOn.integrableOn_compact h.compact),
      h.centered,map_zero,mul_zero,zero_add,setIntegral_const,smul_eq_mul] at m
    apply le_of_mul_le_mul_left _ (mul_pos hv (sub_pos.mpr ht'))
    linarith
  have z : (1:ℝ)^3 * f x ≤ (-u)*(1+1+1^2 ) :=
    le_of_tendsto_of_tendsto (f := fun t : ℝ => t^3*f x)
      (g := fun t : ℝ => (-u)*(1+t+t^2 ))
      (Continuous.continuousWithinAt (by fun_prop))
      (Continuous.continuousWithinAt (by fun_prop))
      (show ∀ᶠ t in 𝓝[<] (1:ℝ), _ from
        by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
        exact aux t ht' ht)
  linarith

lemma grow {x : Space} (hx : x ∈ interior K) : ∃ t : ℝ, 1 < t ∧ t • x ∈ K := by
  have e : ∀ᶠ t : ℝ in 𝓝[>] 1, t • x ∈ K :=
    (continuousWithinAt_id.smul continuousWithinAt_const).eventually
      (show K ∈ 𝓝 ((1:ℝ) • x) by simpa using mem_interior_iff_mem_nhds.mp hx)
  exact (eventually_mem_nhdsWithin.and e).exists

lemma axes (h : Body K) :
    ∃ x ∈ K, ∃ y ∈ K, 0 < ‖x‖ ∧ K ⊆ closedBall 0 ‖x‖ ∧
      ‖x‖ / 3 ≤ ‖y‖ ∧ ⟪x,y⟫ = 0 := by
  obtain ⟨x,hx,m⟩ := h.compact.exists_isMaxOn ⟨0,interior_subset h.inside⟩ continuous_norm.continuousOn
  have p : 0 < ‖x‖ := by
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h.inside)
    obtain ⟨v,hv⟩ := exists_norm_eq (E := Space) (show 0 ≤ r/2 by linarith)
    exact lt_of_lt_of_le (by rw [hv]; positivity : 0 < ‖v‖)
      (m (sub (by simpa [mem_ball,hv] using (show r/2 < r by linarith))))
  have xf : x ∈ frontier K := by
    refine ⟨subset_closure hx, fun hi => ?_⟩
    obtain ⟨t,ht,htx⟩ := grow hi
    have e : ‖t • x‖ ≤ ‖x‖ := m htx
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ t)] at e
    nlinarith
  let D := K ∩ {y | ⟪x,y⟫ ≤ 0}
  have neg : (-1/3 : ℝ) • x ∈ D := ⟨opp h hx, by
    simp only [mem_ofPred_eq,real_inner_smul_right,real_inner_self_eq_norm_sq]; nlinarith⟩
  obtain ⟨y,hy,n⟩ := (h.compact.inter_right
    (isClosed_le (continuous_const.inner continuous_id) continuous_const)).exists_isMaxOn
      ⟨_,neg⟩ continuous_norm.continuousOn
  have q : ‖x‖ / 3 ≤ ‖y‖ := by
    have e : ‖(-1/3 : ℝ) • x‖ ≤ ‖y‖ := n neg
    rw [norm_smul,Real.norm_eq_abs,abs_of_neg (by norm_num : (-1/3:ℝ)<0)] at e
    linarith
  refine ⟨x,hx,y,hy.1,p,fun z hz => by simpa [mem_closedBall] using (show ‖z‖ ≤ ‖x‖ from m hz),q,?_⟩
  by_contra hn
  have lt := lt_of_le_of_ne (show ⟪x,y⟫ ≤ 0 from hy.2) hn
  have yf : y ∈ frontier K := by
    refine ⟨subset_closure hy.1, fun hi => ?_⟩
    obtain ⟨t,ht,hty⟩ := grow hi
    have e : ‖t • y‖ ≤ ‖y‖ := n ⟨hty, by
      change ⟪x,t • y⟫ ≤ 0
      rw [real_inner_smul_right]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) lt.le⟩
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ t)] at e
    nlinarith
  have eq := h.unstable x xf y yf
    (IsMaxOn.localize (fun z hz => m (h.compact.isClosed.frontier_subset hz))) (by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (show Continuous (fun z => ⟪x,z⟫) by fun_prop) (continuous_const (y := (0:ℝ)))).mem_nhds lt)]
        with z hz hz'
      exact n ⟨h.compact.isClosed.frontier_subset hz, le_of_lt hz'⟩)
  rw [← eq, real_inner_self_eq_norm_sq] at lt
  nlinarith

lemma low (h : Body K) (v : Space) (hv : ‖v‖ = 1) (d : ℝ) (hd : 0 < d)
    (out : d • v ∉ K) (plane : ∀ x ∈ frontier K, ⟪v,x⟫ = 0 → d ≤ ‖x‖) :
    ∃ x ∈ frontier K, 0 < ⟪v,x⟫ ∧ IsLocalMinOn norm (frontier K) x := by
  obtain ⟨t,⟨⟨ht,le⟩,htv⟩,m⟩ := (isCompact_Icc.inter_right
    (h.compact.isClosed.preimage (show Continuous (fun t : ℝ => t • v) by fun_prop))).exists_isMaxOn
      (show (Icc 0 d ∩ _).Nonempty from ⟨0,⟨le_rfl,hd.le⟩,by simpa using interior_subset h.inside⟩)
      continuous_id.continuousOn
  have lt : t < d := lt_of_le_of_ne le (by rintro rfl; exact out htv)
  have tf : t • v ∈ frontier K := by
    refine ⟨subset_closure htv,fun hi => ?_⟩
    have e : ∀ᶠ s in 𝓝[>] t, s • v ∈ K ∧ s < d :=
      ((show Continuous (fun s : ℝ => s • v) by fun_prop).continuousWithinAt.eventually
        (mem_interior_iff_mem_nhds.mp hi)).and
          (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds lt))
    obtain ⟨s,hs,hk,hl⟩ := (eventually_mem_nhdsWithin.and e).exists
    exact (show t < s from hs).not_ge (m ⟨⟨ht.trans (le_of_lt hs),hl.le⟩,hk⟩)
  have fc := h.compact.of_isClosed_subset isClosed_frontier h.compact.isClosed.frontier_subset
  obtain ⟨x,hx,n⟩ := (fc.inter_right (isClosed_le continuous_const
    (continuous_const.inner continuous_id))).exists_isMinOn
      (show (frontier K ∩ {x | 0 ≤ ⟪v,x⟫}).Nonempty from ⟨_,tf,by
        simpa [real_inner_smul_right,real_inner_self_eq_norm_sq,hv] using ht⟩)
      continuous_norm.continuousOn
  have pos : 0 < ⟪v,x⟫ := lt_of_le_of_ne hx.2 (by
    intro he
    have l : ‖x‖ ≤ ‖t • v‖ := n ⟨tf,by simpa [real_inner_smul_right,real_inner_self_eq_norm_sq,hv] using ht⟩
    rw [norm_smul,hv,mul_one,Real.norm_of_nonneg ht] at l
    exact lt.not_ge ((plane x hx.1 he.symm).trans l))
  refine ⟨x,hx.1,pos,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt (continuous_const (y := (0:ℝ))) (show Continuous (fun z => ⟪v,z⟫) by fun_prop)).mem_nhds pos)] with z hz hz'
  exact n ⟨hz,le_of_lt hz'⟩

abbrev Basis3 := OrthonormalBasis (Fin 3) ℝ Space

lemma planeDist (h : Body K) (B : Basis3) {R S : ℝ} (p : 0 < R) (q : R/3 ≤ S)
    (a : R • B 0 ∈ K) (b : S • B 1 ∈ K)
    (x : Space) (hx : x ∈ frontier K) (e : ⟪B 2,x⟫ = 0) :
    R/(3*Real.sqrt 10) ≤ ‖x‖ := by
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point h.convex.interior isOpen_interior hx.2
  have pos := hf 0 h.inside
  rw [map_zero] at pos
  have m : ∀ y ∈ K, f y ≤ f x := by
    have sub : interior K ⊆ {y | f y ≤ f x} := fun y hy => (hf y hy).le
    have t := closure_minimal sub (isClosed_le f.continuous continuous_const)
    rw [h.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,h.inside⟩,
      h.compact.isClosed.closure_eq] at t
    exact fun _ hy => t hy
  have aux {r : ℝ} {y : Space} (pr : 0 < r) (hy : r • y ∈ K) :
      r * |f y| ≤ 3 * f x := by
    have i := m _ hy
    have j := m _ (opp h hy)
    simp only [map_smul,smul_eq_mul] at i j
    rw [← abs_of_pos pr, ← abs_mul, abs_le]
    constructor <;> linarith
  have i := aux p a
  have j : R * |f (B 1)| ≤ 9 * f x := by
    nlinarith [aux (by linarith : 0 < S) b, mul_le_mul_of_nonneg_right q (abs_nonneg (f (B 1)))]
  have sum := congrArg f (B.sum_repr x)
  simp only [Fin.sum_univ_three,OrthonormalBasis.repr_apply_apply,e,zero_smul,add_zero,
    map_add,map_smul,smul_eq_mul] at sum
  let u := ⟪B 0,x⟫
  let v := ⟪B 1,x⟫
  have l : R ≤ 3*|u| + 9*|v| := by
    apply le_of_mul_le_mul_right _ pos
    calc
      R * f x = R * |u * f (B 0) + v * f (B 1)| := by
        unfold u v; rw [sum,abs_of_pos pos]
      _ ≤ R * (|u * f (B 0)| + |v * f (B 1)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) p.le
      _ ≤ _ := by
        rw [abs_mul,abs_mul]
        linarith [mul_le_mul_of_nonneg_left i (abs_nonneg u),
          mul_le_mul_of_nonneg_left j (abs_nonneg v)]
  have s := B.sum_sq_norm_inner_right x
  simp only [Fin.sum_univ_three,e,Real.norm_eq_abs] at s
  have ss : |u|^2 + |v|^2 = ‖x‖^2 := by simpa [u,v] using s
  rw [div_le_iff₀ (by positivity)]
  have sq : (‖x‖ * (3 * Real.sqrt 10))^2 = 90 * ‖x‖^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10)]; ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq]
  nlinarith [sq_nonneg (9*|u|-3*|v|)]

lemma frame (h : Body K) :
    ∃ (B : Basis3) (R S T : ℝ), 0 < R ∧ K ⊆ closedBall 0 R ∧ R/3 ≤ S ∧
      R/(3*Real.sqrt 10) ≤ T ∧ R • B 0 ∈ K ∧ S • B 1 ∈ K ∧ T • B 2 ∈ K := by
  obtain ⟨x,hx,y,hy,p,m,q,e⟩ := axes h
  have py : 0 < ‖y‖ := by linarith
  let u := ‖x‖⁻¹ • x
  let v := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,p.ne']
  have hv : ‖v‖ = 1 := by simp [v,norm_smul,py.ne']
  have uv : ⟪u,v⟫ = 0 := by simp [u,v,real_inner_smul_left,real_inner_smul_right,e]
  have vu : ⟪v,u⟫ = 0 := by rw [real_inner_comm,uv]
  have dim : Module.finrank ℝ Space = Fintype.card (Fin 3) := by simp [Space]
  let w : Fin 3 → Space := ![u,v,0]
  have on : Orthonormal ℝ (({0,1} : Set (Fin 3)).domRestrict w) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    fin_cases i <;> fin_cases j <;>
      simp [w,hu,hv,uv,vu] at hi hj ⊢
  obtain ⟨B,hB⟩ := on.exists_orthonormalBasis_extension_of_card_eq dim
  have a : ‖x‖ • B 0 ∈ K := by
    rw [show B 0 = u from hB 0 (by simp)]
    simpa [u,smul_smul,p.ne'] using hx
  have b : ‖y‖ • B 1 ∈ K := by
    rw [show B 1 = v from hB 1 (by simp)]
    simpa [v,smul_smul,py.ne'] using hy
  let d := ‖x‖/(3*Real.sqrt 10)
  have pd : 0 < d := by unfold d; positivity
  by_cases c : d • B 2 ∈ K
  · exact ⟨B,_,_,d,p,m,q,le_rfl,a,b,c⟩
  have nc : d • (-B 2) ∈ K := by
    by_contra hn
    obtain ⟨z,hz,l,r⟩ := low h (B 2) (B.orthonormal.1 _) d pd c (planeDist h B p q a b)
    obtain ⟨z',hz',l',r'⟩ := low h (-B 2) (by rw [norm_neg,B.orthonormal.1]) d pd hn
      (fun t ht et => planeDist h B p q a b t ht (by simpa using et))
    rw [h.stable z hz z' hz' r r'] at l
    rw [inner_neg_left] at l'
    linarith
  let W : Fin 3 → Space := ![B 0,B 1,-B 2]
  have ow : Orthonormal ℝ ((univ : Set (Fin 3)).domRestrict W) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    fin_cases i <;> fin_cases j <;>
      simp [W,orthonormal_iff_ite.mp B.orthonormal]
  obtain ⟨C,hC⟩ := ow.exists_orthonormalBasis_extension_of_card_eq dim
  exact ⟨C,_,_,d,p,m,q,le_rfl,by rw [hC 0 (mem_univ _)]; exact a,
    by rw [hC 1 (mem_univ _)]; exact b,by rw [hC 2 (mem_univ _)]; exact nc⟩

variable (B : Basis3)

def cell : Set Space := {x | 0 ≤ ⟪B 0,x⟫ ∧ ⟪B 0,x⟫ ≤ ⟪B 1,x⟫ ∧
    ⟪B 1,x⟫ ≤ ⟪B 2,x⟫ ∧ ⟪B 2,x⟫ ≤ 1}

lemma compactCell : IsCompact (cell B) := by
  have cl : IsClosed (cell B) := by
    unfold cell
    simp only [ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop
  apply (show IsCompact (parallelepiped B) from B.toBasis.parallelepiped.isCompact).of_isClosed_subset cl
  intro x hx
  obtain ⟨a,b,c,d⟩ := hx
  refine (mem_parallelepiped_iff B x).mpr ⟨fun i => ⟪B i,x⟫,?_,?_⟩
  · constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
  · simpa only [OrthonormalBasis.repr_apply_apply] using (B.sum_repr x).symm

lemma cellVol : 1 ≤ 6 * volume.real (cell B) := by
  let D := fun e : Equiv.Perm (Fin 3) => (B.equiv B e).symm ⁻¹' cell B
  have cover : parallelepiped B ⊆ ⋃ e, D e := by
    intro x hx
    obtain ⟨t,ht,eq⟩ := (mem_parallelepiped_iff B x).mp hx
    let e := Tuple.sort t
    have val (i : Fin 3) : ⟪B i,(B.equiv B e).symm x⟫ = t (e i) := by
      rw [← (B.equiv B e).inner_map_map,LinearIsometryEquiv.apply_symm_apply,
        OrthonormalBasis.equiv_apply_basis,eq,B.orthonormal.inner_right_fintype]
    apply mem_iUnion.mpr
    refine ⟨e,?_⟩
    change (B.equiv B e).symm x ∈ cell B
    simp only [cell,mem_ofPred_eq,val]
    exact ⟨ht.1 _,Tuple.monotone_sort t (show (0:Fin 3) ≤ 1 by decide),
      Tuple.monotone_sort t (show (1:Fin 3) ≤ 2 by decide),ht.2 _⟩
  have m := (measure_mono (μ := volume) cover).trans (measure_iUnion_fintype_le volume D)
  have v (e) : volume (D e) = volume (cell B) :=
    (B.equiv B e).symm.measurePreserving.measure_preimage (compactCell B).measurableSet.nullMeasurableSet
  simp only [B.volume_parallelepiped,v,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul] at m
  have l := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (compactCell B).measure_lt_top.ne) m
  norm_num [ENNReal.toReal_mul, Nat.factorial,Measure.real] at l ⊢
  exact l

def chain (a b c d : Space) : Space →ₗ[ℝ] Space :=
  (innerₗ Space (B 0)).smulRight (a-b) +
  (innerₗ Space (B 1)).smulRight (b-c) +
  (innerₗ Space (B 2)).smulRight (c-d)

lemma chain_eval (a b c d x : Space) :
    chain B a b c d x = ⟪B 0,x⟫ • (a-b) + ⟪B 1,x⟫ • (b-c) + ⟪B 2,x⟫ • (c-d) := rfl

lemma chain_mem (h : Body K) {a b c d : Space} (ha : a ∈ K) (hb : b ∈ K)
    (hc : c ∈ K) (hd : d ∈ K) (x : Space) (hx : x ∈ cell B) :
    chain B a b c d x + d ∈ K := by
  obtain ⟨i,j,k,l⟩ := hx
  let w : Fin 4 → ℝ := ![⟪B 0,x⟫,⟪B 1,x⟫-⟪B 0,x⟫,⟪B 2,x⟫-⟪B 1,x⟫,1-⟪B 2,x⟫]
  have m := h.convex.sum_mem (t := Finset.univ) (w := w) (z := ![a,b,c,d])
    (by intro r _; fin_cases r <;> simp [w] <;> linarith)
    (by simp [Fin.sum_univ_succ,w])
    (by intro r _; fin_cases r <;> simp [ha,hb,hc,hd])
  convert m using 1
  simp [Fin.sum_univ_succ,w,chain_eval]
  module

def jac (a b c d : Space) : ℝ :=
  ⟪B 0,a-b⟫ * ⟪B 1,b-c⟫ * ⟪B 2,c-d⟫ -
  ⟪B 0,a-b⟫ * ⟪B 1,c-d⟫ * ⟪B 2,b-c⟫ -
  ⟪B 0,b-c⟫ * ⟪B 1,a-b⟫ * ⟪B 2,c-d⟫ +
  ⟪B 0,b-c⟫ * ⟪B 1,c-d⟫ * ⟪B 2,a-b⟫ +
  ⟪B 0,c-d⟫ * ⟪B 1,a-b⟫ * ⟪B 2,b-c⟫ -
  ⟪B 0,c-d⟫ * ⟪B 1,b-c⟫ * ⟪B 2,a-b⟫

lemma det_chain (a b c d : Space) : (chain B a b c d).det = jac B a b c d := by
  rw [← LinearMap.det_toMatrix B.toBasis,Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,chain_eval,orthonormal_iff_ite.mp B.orthonormal,jac,inner_sub_right]

lemma rotate (a b c d : Space) : |jac B b c d a| = |jac B a b c d| := by
  rw [show jac B b c d a = -jac B a b c d by
    simp only [jac,inner_sub_right]; ring,abs_neg]

lemma quad (h : Body K) (f : Space →L[ℝ] ℝ) (u : ℝ)
    (hf : ∀ x ∈ K, 0 ≤ f x + u) {a b c d : Space}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    {J : ℝ} (pos : 0 < J) (eq : |jac B a b c d| = J) :
    J * (volume.real (cell B) * (f a + f b + f c + f d + 4*u)) ≤
      4 * (volume.real K * u) := by
  let g := fun a b c d x => f (chain B a b c d x + d) + u
  have int (a b c d : Space) : IntegrableOn (g a b c d) (cell B) :=
    (show Continuous (g a b c d) by
      unfold g
      exact (f.continuous.comp ((chain B a b c d).continuous_of_finiteDimensional.add
        continuous_const)).add continuous_const).continuousOn.integrableOn_compact (compactCell B)
  have aux {w x y z : Space} (i : w ∈ K) (j : x ∈ K) (k : y ∈ K) (l : z ∈ K)
      (e : |jac B w x y z| = J) :
      J * (∫ t in cell B, g w x y z t) ≤ volume.real K * u := by
    have ne : (chain B w x y z).det ≠ 0 := by
      rw [det_chain]; exact abs_pos.mp (e.symm ▸ pos : 0 < |jac B w x y z|)
    have m := bound h f u hf (compactCell B).measurableSet _ _ ne (chain_mem B h i j k l)
    rw [det_chain,e] at m
    exact m
  have e₂ := (rotate B a b c d).trans eq
  have e₃ := (rotate B b c d a).trans e₂
  have e₄ := (rotate B c d a b).trans e₃
  have s : (∫ t in cell B, g a b c d t + g b c d a t + g c d a b t + g d a b c t) =
      volume.real (cell B) * (f a + f b + f c + f d + 4*u) := by
    have pt (t) : g a b c d t + g b c d a t + g c d a b t + g d a b c t =
        f a + f b + f c + f d + 4*u := by
      simp only [g,chain_eval,map_add,map_smul,map_sub,smul_eq_mul]; ring
    simp_rw [pt]
    rw [setIntegral_const,smul_eq_mul]
  erw [← s,integral_add (((int a b c d).add (int b c d a)).add (int c d a b)) (int d a b c),
    integral_add ((int a b c d).add (int b c d a)) (int c d a b),
    integral_add (int a b c d) (int b c d a)]
  linarith only [aux ha hb hc hd eq,aux hb hc hd ha e₂,aux hc hd ha hb e₃,aux hd ha hb hc e₄]

lemma pyramid (h : Body K) {R S T : ℝ} (p : 0 < R) (q : 0 < S) (r : 0 < T)
    (a : R • B 0 ∈ K) (b : S • B 1 ∈ K) (c : T • B 2 ∈ K) :
    R*S*T ≤ 2 * volume.real K := by
  let f : Space →L[ℝ] ℝ := (S*T) • innerSL ℝ (B 0) +
    (R*T) • innerSL ℝ (B 1) + (R*S) • innerSL ℝ (B 2)
  obtain ⟨z,hz,m⟩ := h.compact.exists_isMinOn ⟨_,a⟩ f.continuous.continuousOn
  let u := -f z
  have hf (x) (hx : x ∈ K) : 0 ≤ f x + u := by
    unfold u; linarith [show f z ≤ f x from m hx]
  have fa : f (R • B 0) = R*S*T := by
    simp [f,orthonormal_iff_ite.mp B.orthonormal]; ring
  have fb : f (S • B 1) = R*S*T := by
    simp [f,orthonormal_iff_ite.mp B.orthonormal]; ring
  have fc : f (T • B 2) = R*S*T := by
    simp [f,orthonormal_iff_ite.mp B.orthonormal]; ring
  have pu : 0 < u := by
    have l := hf _ (opp h a)
    rw [map_smul,smul_eq_mul,fa] at l
    linarith [show 0 < R*S*T by positivity]
  have pj : 0 < R*S*T + u := by positivity
  have j : jac B (R • B 0) (S • B 1) (T • B 2) z = R*S*T + u := by
    simp [jac,u,f,inner_sub_right,real_inner_smul_right,orthonormal_iff_ite.mp B.orthonormal]
    ring
  have l := quad B h f u hf a b c hz pj (by rw [j,abs_of_pos pj])
  rw [fa,fb,fc,show f z = -u by simp [u]] at l
  apply le_of_mul_le_mul_right _ pu
  linarith only [l,sq_nonneg (R*S*T-u),
    mul_le_mul_of_nonneg_right (cellVol B) (sq_nonneg (R*S*T+u))]

end Mo

theorem OMA.solution : type_of% @OMA.S_mo_56379.main := by
  intro K h
  obtain ⟨B,R,S,T,p,sub,q,r,a,b,c⟩ := Mo.frame h
  have ps : 0 < S := by linarith
  have pt : 0 < T := lt_of_lt_of_le (by positivity) r
  have m := Mo.pyramid B h p ps pt a b c
  have rt := r
  rw [div_le_iff₀ (by positivity : 0 < 3*Real.sqrt 10)] at r
  have l : R^3 ≤ 18 * Real.sqrt 10 * volume.real K := by
    linarith only [mul_le_mul_of_nonneg_left r (sq_nonneg R),
      mul_le_mul_of_nonneg_right q (show 0 ≤ R*T*Real.sqrt 10 by positivity),
      mul_le_mul_of_nonneg_left m (Real.sqrt_nonneg 10)]
  have v : volume.real (closedBall (0 : Space) R) ≤
      24 * Real.pi * Real.sqrt 10 * volume.real K := by
    rw [Measure.real,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal p.le,ENNReal.toReal_ofReal (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left l Real.pi_pos.le]
  refine ⟨⟨B,R,S,T,p,sub,q,rt,a,b,c,v⟩,?_⟩
  intro x t _ minimal
  apply le_trans _ v
  have le := minimal 0 R sub
  rw [Measure.real,Measure.real,EuclideanSpace.volume_closedBall_fin_three,
    EuclideanSpace.volume_closedBall_fin_three]
  apply ENNReal.toReal_mono
  · finiteness
  gcongr
