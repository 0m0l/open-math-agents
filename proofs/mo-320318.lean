import OMAStatements.S_mo_320318
import Mathlib
open OMA.S_mo_320318
namespace OMA_Helpers
open Set Filter Topology Real
noncomputable section


open scoped unitInterval
variable {T S : Type*} [TopologicalSpace T] [TopologicalSpace S]

lemma weak (f : C(T,S)) (c : S) (h : f.Homotopic (.const T c))
    (lift : ∀ p : C(I,S), ∃ q : C(I,T), (∀ i, f (q i) = p i) ∧
      (p 0 = p 1 → q 0 = q 1)) : SimplyConnectedSpace S := by
  obtain ⟨H⟩ := h
  have j (x : S) : Joined x c := by
    obtain ⟨q,hq,_⟩ := lift (.const I x)
    exact ⟨(H.evalAt (q 0)).cast (hq 0).symm rfl⟩
  refine simply_connected_iff_loops_nullhomotopic.mpr
    ⟨⟨⟨c⟩, fun x y => (j x).trans (j y).symm⟩, ?_⟩
  intro x p
  obtain ⟨q,hq,he⟩ := lift p.toContinuousMap
  let r : Path (q 0) (q 0) := ⟨q,rfl,(he (p.source.trans p.target.symm)).symm⟩
  have eq : f (q 0) = x := (hq 0).trans p.source
  subst x
  have E := Path.Homotopic.map_trans_evalAt H r
  have A : r.map f.continuous = p := by ext t; exact hq t
  have B : r.map (ContinuousMap.const T c).continuous = Path.refl ((ContinuousMap.const T c) (q 0)) := by ext; rfl
  rw [A,B] at E
  open Path.Homotopic.Quotient in
    have e := Path.Homotopic.Quotient.eq.mpr E
    rw [mk_trans, mk_trans, mk_refl, trans_refl] at e
    have e' := congrArg (fun z : Path.Homotopic.Quotient (f (q 0)) ((ContinuousMap.const T c) (q 0)) => z.trans (mk (H.evalAt (q 0))).symm) e
    rw [trans_assoc, trans_symm, trans_refl] at e'
    exact Path.Homotopic.Quotient.eq.mp e'

lemma triv (R : Type*) [TopologicalSpace R] [SimplyConnectedSpace R] (r : R) :
    Subsingleton (HomotopyGroup (Fin 1) R r) := by
  apply (HomotopyGroup.pi1EquivFundamentalGroup (X := R) (x := r)).injective.subsingleton

lemma one_equiv {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [SimplyConnectedSpace P] [SimplyConnectedSpace Q] (f : C(P,Q)) :
    nEquiv 1 f := by
  refine ⟨fun y => ⟨Classical.arbitrary P, PathConnectedSpace.joined _ _⟩,
    fun x x' _ => PathConnectedSpace.joined _ _, ?_⟩
  intro k hk hk' x
  have he : k = 1 := by omega
  subst k
  haveI := triv P x
  haveI := triv Q (f x)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩


universe u v
abbrev D := ULift.{u} (Fin 4)
local instance : OfNat D 2 := ⟨⟨2⟩⟩
local instance : OfNat D 3 := ⟨⟨3⟩⟩
abbrev K4 := PreAbstractSimplicialComplex (D)
abbrev Vec := D → ℝ
lemma coord (K : K4) (i : D) :
    Continuous (fun p : Realization K => p.val i) := by
  apply continuous_iSup_dom.mpr
  intro s
  apply continuous_coinduced_dom.mpr
  exact (continuous_apply i).comp
    (continuous_subtype_val : Continuous (fun p : simplex s.val => p.val))

lemma total {s : Finset (D)} {p : Vec} (hp : p ∈ simplex s) :
    ∑ i, p i = 1 :=
  (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hp.2.1 i hi)).symm.trans hp.2.2

lemma real_compact (K : K4) : CompactSpace (Realization K) := by
  classical
  have hc (s : K.faces) : CompactSpace (simplex s.val) := by
    apply isCompact_iff_compactSpace.mp
    have H : IsClosed (simplex s.val) := by
      simp only [simplex, setOf_and, setOf_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        ((isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const).inter
          (isClosed_eq (by fun_prop) continuous_const))
    apply (isCompact_stdSimplex ℝ (D)).of_isClosed_subset H
    exact fun p hp => ⟨hp.1, total hp⟩
  let g (s : K.faces) (p : simplex s.val) : Realization K := ⟨p.val,s.val,s.property,p.property⟩
  have cg (s : K.faces) : Continuous (g s) := by
    exact continuous_iff_coinduced_le.mpr (le_iSup (fun s : K.faces => TopologicalSpace.coinduced (g s) inferInstance) s)
  constructor
  rw [show (univ : Set (Realization K)) = ⋃ s, range (g s) by
    ext p
    obtain ⟨s,hs,hp⟩ := p.property
    exact iff_of_true trivial (mem_iUnion.mpr ⟨⟨s,hs⟩,⟨p.val,hp⟩,rfl⟩)]
  exact isCompact_iUnion fun s => isCompact_range (cg s)

lemma build {K : K4} {f : T → Realization K} (h : Continuous fun t => (f t).val) :
    Continuous f := by
  haveI := real_compact K
  have e := (continuous_pi (coord K)).isClosedEmbedding (fun a b h => Subtype.ext h)
  exact e.isInducing.continuous_iff.mpr h


def vec (x a b z : ℝ) : Vec := fun i => ![x,a,b,z] i.down
lemma sum4 (p : Vec) : ∑ i, p i = p 0 + p 1 + p 2 + p 3 := by
  rw [← Equiv.sum_comp (Equiv.ulift.symm : Fin 4 ≃ D), Fin.sum_univ_four]
  rfl
lemma vec_eta (p : Vec) : vec (p 0) (p 1) (p 2) (p 3) = p := by
  funext ⟨i⟩
  fin_cases i <;> rfl
lemma cvec {x a b z : T → ℝ} (hx : Continuous x) (ha : Continuous a)
    (hb : Continuous b) (hz : Continuous z) :
    Continuous (fun t => vec (x t) (a t) (b t) (z t) : T → Vec.{u}) := by
  apply continuous_pi
  rintro ⟨i⟩
  fin_cases i
  exact hx
  exact ha
  exact hb
  exact hz


def wave (x : ℝ) := x * Real.cos x⁻¹

lemma wave_cont : Continuous wave := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : x = 0
  · subst x
    unfold ContinuousAt
    simp only [wave, zero_mul]
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero (g := fun t : ℝ => |t|) (fun t => abs_nonneg _) (fun t => ?_) ?_
    · unfold wave
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · simpa using (continuous_abs.tendsto (0 : ℝ))
  · unfold wave
    fun_prop

def cut (x a b : ℝ) := wave x * (x^2 * a - b*(wave x)^2)

lemma sample {d c : ℝ} (hd : 0 < d) (hc : -1 ≤ c) (hc' : c ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ d ∧ wave r = r*c := by
  obtain ⟨z, hz, he⟩ := Real.cos_periodic.exists_mem_Ico
    (by positivity) (Real.arccos c) d⁻¹
  have hz' : 0 < z := lt_of_lt_of_le (by positivity) hz.1
  refine ⟨z⁻¹, by positivity, ?_, ?_⟩
  · simpa using (inv_anti₀ (by positivity) hz.1)
  · unfold wave
    rw [inv_inv, ← he, Real.cos_arccos hc hc']

lemma param_cont {x a b : I → ℝ} (hx : Continuous x) (ha : Continuous a)
    (hb : Continuous b) (hx0 : ∀ t, 0 ≤ x t) (hb0 : ∀ t, 0 ≤ b t)
    {sg : ℝ} (hs : sg = 1 ∨ sg = -1)
    (hf : ∀ t, 0 ≤ sg * cut (x t) (a t) (b t)) :
    Continuous (fun t => if x t = 0 then -b t else x t + 2*b t) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have h' := hx.add (continuous_const.mul hb : Continuous fun t => 2*b t)
  by_cases hu : x u = 0
  swap
  · exact h'.continuousAt.congr (by filter_upwards [hx.continuousAt.eventually_ne hu] with t ht using (if_neg ht).symm)
  by_cases hbu : b u = 0
  · unfold ContinuousAt
    simp only [hu, if_true,hbu,neg_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa [hbu] using hb.neg.tendsto u)
      (by simpa [hu,hbu] using h'.tendsto u) ?_ ?_ <;>
      intro t <;> simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply] <;> split <;> linarith [hb0 t,hx0 t]
  have aux (c : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1)
      (hn : sg*c*(a u - b u*c^2) < 0) : ∀ᶠ t in 𝓝 u, x t = 0 := by
    have H : Continuous fun t => sg*c*(a t - b t*c^2) := by fun_prop
    haveI : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    obtain ⟨s, ⟨hsu,hsc⟩, hsub⟩ := (path_connected_basis u).mem_iff.mp
      (H.continuousAt.preimage_mem_nhds (gt_mem_nhds hn))
    refine Filter.mem_of_superset hsu fun v hv => ?_
    by_contra hv'
    obtain ⟨r, hr, hrv, hw⟩ := sample (lt_of_le_of_ne (hx0 v) (Ne.symm hv')) hc hc'
    obtain ⟨t, ht, he⟩ := hsc.isConnected.isPreconnected.intermediate_value
      (mem_of_mem_nhds hsu) hv hx.continuousOn
      (show r ∈ Icc (x u) (x v) from ⟨by rw [hu]; exact hr.le, hrv⟩)
    have hneg : sg*c*(a t - b t*c^2) < 0 := hsub ht
    have hh := hf t
    unfold cut at hh
    rw [he, hw] at hh
    exact (not_lt.mpr hh) (by convert mul_neg_of_pos_of_neg (pow_pos hr 3) hneg using 1; ring)
  have he : ∀ᶠ t in 𝓝 u, x t = 0 := by
    by_cases h : a u < b u
    · apply aux sg <;> rcases hs with rfl|rfl <;> norm_num <;> linarith
    · apply aux (-sg/2) <;> rcases hs with rfl|rfl <;> norm_num <;> linarith [lt_of_le_of_ne (hb0 u) (Ne.symm hbu)]
  exact hb.neg.continuousAt.congr (by filter_upwards [he] with t ht using (if_pos ht).symm)


def X : K4 where
  faces := {s ∈ {s : Finset D | 3 ∈ s → 2 ∉ s ∧ (0 ∉ s ∨ 1 ∉ s)} | s.Nonempty}
  isRelLowerSet_faces := by
    apply IsLowerSet.isRelLowerSet_sep
    intro b a hab hb
    change a ⊆ b at hab
    intro h3
    obtain ⟨h2,h⟩ := hb (hab h3)
    exact ⟨fun ha => h2 (hab ha), h.imp (fun h ha => h (hab ha)) (fun h ha => h (hab ha))⟩

def edge (i : D) : K4 where
  faces := {s ∈ {s : Finset D | 2 ∉ s ∧ i ∉ s} | s.Nonempty}
  isRelLowerSet_faces := by
    apply IsLowerSet.isRelLowerSet_sep
    intro b a hab hb
    change a ⊆ b at hab
    exact ⟨fun h => hb.1 (hab h),fun h => hb.2 (hab h)⟩

def Y : K4 := edge 1 ⊔ edge 0

def Good (x a d z : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ a ∧ 0 ≤ d ∧ 0 ≤ z ∧ x+a+d+z = 1 ∧ (z=0 ∨ d=0 ∧ (x=0 ∨ a=0))

lemma dataX {p : Vec} (hp : p ∈ carrier X) : Good (p 0) (p 1) (p 2) (p 3) := by
  obtain ⟨s,hs,h⟩ := hp
  refine ⟨h.1 _, h.1 _, h.1 _, h.1 _, (sum4 p).symm.trans (total h), ?_⟩
  by_cases hz : 3 ∈ s
  · obtain ⟨hd,hx⟩ := hs.1 hz
    exact .inr ⟨h.2.1 _ hd,hx.imp (h.2.1 _) (h.2.1 _)⟩
  exact .inl (h.2.1 _ hz)

lemma support {K : K4.{u}} {x a d z : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hz : 0 ≤ z) (he : x+a+d+z = 1)
    (h : ∀ s : Finset D.{u}, s.Nonempty → (x=0 → 0 ∉ s) → (a=0 → 1 ∉ s) →
      (d=0 → 2 ∉ s) → (z=0 → 3 ∉ s) → s ∈ K.faces) :
    vec x a d z ∈ carrier K := by
  classical
  let p : D.{u} → ℝ := vec x a d z
  let s := Finset.univ.filter fun i => p i ≠ 0
  have hs : ∀ i, i ∉ s ↔ p i = 0 := by simp [s]
  have H : ∑ i ∈ s, p i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => (hs i).mp hi),sum4]
    exact he
  have hn : s.Nonempty := by
    by_contra! h'
    simp [h'] at H
  refine ⟨s,h s hn (hs 0).mpr (hs 1).mpr (hs 2).mpr (hs 3).mpr,?_,fun i => (hs i).mp,H⟩
  rintro ⟨i⟩
  fin_cases i
  exact hx
  exact ha
  exact hd
  exact hz

lemma mkX {x a d z : ℝ} (h : Good x a d z) : vec x a d z ∈ carrier X.{u} := by
  obtain ⟨hx,ha,hd,hz,he,h⟩ := h
  refine support hx ha hd hz he fun s hn h0 h1 h2 h3 => ⟨fun hm => ?_,hn⟩
  rcases h with h | ⟨h,h'⟩
  · exact (h3 h hm).elim
  exact ⟨h2 h,h'.imp h0 h1⟩


def L (r : ℝ) := max 0 (-r)
def U (r : ℝ) := max 0 (r-1)
def F (r : ℝ) := max 0 r - 2*U r
def M (r : ℝ) := L r + U r * Real.cos (2-r)⁻¹ ^ 2
def N (r : ℝ) := L r + U r
def Z (r : ℝ) := 1-F r-N r
def line (r : ℝ) : Vec := vec (F r) (M r) (N r-M r) (Z r)
lemma cline {r : T → ℝ} (hc : Continuous r) (hr : ∀ t, r t < 2) :
    Continuous (fun t => line (r t) : T → Vec.{u}) := by
  have hn : ∀ t, 2-r t ≠ 0 := fun t => sub_ne_zero.mpr (hr t).ne'
  have cL : Continuous fun t => L (r t) := by unfold L; fun_prop
  have cU : Continuous fun t => U (r t) := by unfold U; fun_prop
  have cF : Continuous fun t => F (r t) := by unfold F; fun_prop
  have cM : Continuous fun t => M (r t) := by unfold M; fun_prop (disch := exact hn _)
  have cN : Continuous fun t => N (r t) := cL.add cU
  exact cvec cF cM (cN.sub cM) ((continuous_const.sub cF).sub cN)

lemma low {r : ℝ} (hr : r ≤ 1) :
    line r = (vec (max 0 r) (max 0 (-r)) 0 (1-max 0 r-max 0 (-r)) : Vec.{u}) := by
  simp [line,M,N,Z,F,U,L,max_eq_left (sub_nonpos.mpr hr)]

lemma lineX {r : ℝ} (hl : -1 ≤ r) (hr : r < 2) :
    line r ∈ carrier X.{u} ∧ cut (F r) (M r) (N r) = 0 := by
  change vec _ _ _ _ ∈ _ ∧ _
  refine ⟨mkX ?_,?_⟩
  · have hcos : Real.cos (2-r)⁻¹ ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2-r)⁻¹, sq_nonneg (Real.sin (2-r)⁻¹)]
    have h1 := mul_le_of_le_one_right (show 0 ≤ U r from le_max_left _ _) hcos
    have h2 := mul_nonneg (show 0 ≤ U r from le_max_left _ _) (sq_nonneg (Real.cos (2-r)⁻¹))
    unfold Good Z M N F
    unfold U L at *
    rcases le_total r 0 with h|h
    · simp only [max_eq_left h,max_eq_right (neg_nonneg.mpr h),
        max_eq_left (show r-1 ≤ 0 by linarith),zero_mul]
      exact ⟨by linarith, by linarith,by linarith,by linarith,by ring,
        Or.inr ⟨by ring,Or.inl (by ring)⟩⟩
    rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
    rcases le_total r 1 with j|j
    · rw [max_eq_left (sub_nonpos.mpr j)]
      exact ⟨by linarith, by simp,by simp,by linarith,by ring,Or.inr ⟨by ring,Or.inr (by ring)⟩⟩
    rw [max_eq_right (sub_nonneg.mpr j)] at *
    exact ⟨by linarith,by linarith,by linarith,by linarith,by ring,Or.inl (by ring)⟩
  · unfold M N F U L
    rcases le_total r 0 with h|h
    · simp [max_eq_left h,max_eq_left (show r-1 ≤ 0 by linarith),cut,wave]
    rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
    rcases le_total r 1 with j|j
    · simp [max_eq_left (sub_nonpos.mpr j),cut]
    rw [max_eq_right (sub_nonneg.mpr j),show r-2*(r-1) = 2-r by ring]
    unfold cut wave
    ring


def param (p : Vec) : ℝ := if p 0 = 0 then -(p 1+p 2) else p 0+2*(p 1+p 2)
def ht (p : Vec) := cut (p 0) (p 1) (p 1+p 2)
def mix (t : ℝ) (p q : Vec) : Vec := fun i => (1-t)*p i+t*q i

lemma param_info {p : Vec} (hp : p ∈ carrier X) :
    -1 ≤ param p ∧ param p < 2 ∧ F (param p) = p 0 ∧ N (param p) = p 1+p 2 ∧
    Z (param p) = p 3 := by
  obtain ⟨hx,ha,hd,hz,he,h⟩ := dataX hp
  unfold Z F N U L param
  split
  · rw [max_eq_left (show -(p 1+p 2) ≤ 0 by linarith),
        max_eq_left (show -(p 1+p 2)-1 ≤ 0 by linarith),neg_neg,
        max_eq_right (show 0 ≤ p 1+p 2 by linarith)]
    constructor <;> [linarith; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]]
  · rename_i hp0
    have xp := lt_of_le_of_ne hx (Ne.symm hp0)
    have hh : 0 ≤ p 0+2*(p 1+p 2) := by linarith
    rw [max_eq_right hh,max_eq_left (neg_nonpos.mpr hh)]
    rcases h with h | ⟨h,h'|h'⟩
    · rw [max_eq_right (show 0 ≤ p 0+2*(p 1+p 2)-1 by linarith)]
      exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
    · contradiction
    · rw [max_eq_left (show p 0+2*(p 1+p 2)-1 ≤ 0 by linarith)]
      exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma mix_info {p q : Vec} (hp : p ∈ carrier X) (hq : q ∈ carrier X)
    (hx : q 0 = p 0) (hb : q 1+q 2 = p 1+p 2) (hz : q 3 = p 3)
    (t : I) : mix t p q ∈ carrier X ∧
    ht (mix t p q) = (1-t.val)*ht p + t.val*ht q := by
  obtain ⟨x,a,d,z,e,h⟩ := dataX hp
  obtain ⟨_,a',d',_,_,h'⟩ := dataX hq
  let m := mix t p q
  have E : m 0 = p 0 := by unfold m mix; rw [hx]; ring
  have B : m 1+m 2 = p 1+p 2 := by unfold m mix; linear_combination t.val * hb
  have Z' : m 3 = p 3 := by unfold m mix; rw [hz]; ring
  constructor
  · change m ∈ _
    rw [← vec_eta m]
    apply mkX
    rw [E,Z']
    have A := t.property.1
    have D' := sub_nonneg.mpr t.property.2
    refine ⟨x,add_nonneg (mul_nonneg D' a) (mul_nonneg A a'),
      add_nonneg (mul_nonneg D' d) (mul_nonneg A d'),z,by linarith,?_⟩
    by_cases h3 : p 3 = 0
    · exact .inl h3
    obtain ⟨h2,h0⟩ := h.resolve_left h3
    obtain ⟨k2,k0⟩ := h'.resolve_left (by rw [hz]; exact h3)
    right
    refine ⟨by simp [m,mix,h2,k2],?_⟩
    by_cases hv : p 0 = 0
    · exact .inl hv
    right
    simp [m,mix,h0.resolve_left hv,k0.resolve_left (by rw [hx]; exact hv)]
  · change ht m = _
    unfold ht
    rw [E,B,hx,hb]
    unfold cut
    simp only [m,mix]
    ring


lemma clval {K : K4} : Continuous (fun p : Realization K => p.val) :=
  continuous_pi (coord K)

lemma slide (t : I) {r : ℝ} (hl : -1 ≤ r) (hr : r < 2) :
    -1 ≤ (1-t.val)*r ∧ (1-t.val)*r < 2 := by
  constructor <;> nlinarith [t.property.1,t.property.2]

lemma simpleX (P : ℝ → Prop) (h0 : P 0)
    (sc : ∀ t : I, ∀ x, P x → P ((1-t.val)*x))
    {sg : ℝ} (hs : sg = 1 ∨ sg = -1) (hs' : ∀ x, P x → 0 ≤ sg*x) :
    SimplyConnectedSpace {p : Realization X.{u} | P (ht p.val)} := by
  let A := {p : Realization X.{u} | P (ht p.val)}
  let G := {q : A × ℝ | param q.1.val.val = q.2}
  let f : C(G,A) := ⟨fun q => q.val.1,continuous_fst.comp continuous_subtype_val⟩
  let r : G → ℝ := fun q => q.val.2
  have cr : Continuous r := continuous_snd.comp continuous_subtype_val
  have hr (q : G) : -1 ≤ r q ∧ r q < 2 := by
    change -1 ≤ q.val.2 ∧ q.val.2 < 2
    rw [← q.property]
    exact ⟨(param_info q.val.1.val.property).1,(param_info q.val.1.val.property).2.1⟩
  have hline (s : ℝ) (hl : -1 ≤ s) (hu : s < 2) :
      P (ht (line s : Vec.{u})) := by
    change P (cut (F s) (M s) (M s+(N s-M s)))
    rw [show M s+(N s-M s) = N s by ring,(lineX.{u} hl hu).2]
    exact h0
  let g : C(G,A) := ⟨fun q => ⟨⟨line (r q),(lineX.{u} (hr q).1 (hr q).2).1⟩,
    hline _ (hr q).1 (hr q).2⟩,
    Continuous.subtype_mk (build (cline cr fun q => (hr q).2)) _⟩
  let c : A := ⟨⟨line 0,(lineX.{u} (by norm_num) (by norm_num)).1⟩,hline 0 (by norm_num) (by norm_num)⟩
  have hm (t : I) (q : G) : mix t (f q).val.val (g q).val.val ∈ carrier X ∧
      P (ht (mix t (f q).val.val (g q).val.val)) := by
    have H := (param_info (f q).val.property).2.2
    rw [show param (f q).val.val = r q from q.property] at H
    have e : (g q).val.val 1 + (g q).val.val 2 = (f q).val.val 1 + (f q).val.val 2 := by
      change M (r q)+(N (r q)-M (r q)) = _
      linarith [H.2.1]
    have a := mix_info (f q).val.property (g q).val.property H.1 e H.2.2 t
    have z : ht (g q).val.val = 0 := by
      change cut (F (r q)) (M (r q)) (M (r q)+(N (r q)-M (r q))) = 0
      rw [show M (r q)+(N (r q)-M (r q)) = N (r q) by ring, (lineX.{u} (hr q).1 (hr q).2).2]
    refine ⟨a.1,?_⟩
    rw [a.2,z,mul_zero,add_zero]
    exact sc t _ (f q).property
  have H : f.Homotopic g := by
    refine ⟨⟨⟨fun w => ⟨⟨_,(hm w.1 w.2).1⟩,(hm w.1 w.2).2⟩,?_⟩,?_,?_⟩⟩
    · apply Continuous.subtype_mk
      apply build
      have cf := clval.comp (continuous_subtype_val.comp (f.continuous.comp (continuous_snd : Continuous (@Prod.snd I G))))
      have cg := clval.comp (continuous_subtype_val.comp (g.continuous.comp (continuous_snd : Continuous (@Prod.snd I G))))
      apply continuous_pi
      intro i
      have ct : Continuous fun w : I × G => w.1.val := continuous_subtype_val.comp continuous_fst
      have cf' : Continuous fun w : I × G => (f w.2).val.val i := (continuous_apply i).comp cf
      have cg' : Continuous fun w : I × G => (g w.2).val.val i := (continuous_apply i).comp cg
      exact ((continuous_const.sub ct).mul cf').add (ct.mul cg')
    · intro q
      apply Subtype.ext; apply Subtype.ext; funext i
      change mix 0 _ _ i = _
      simp [mix]
    · intro q
      apply Subtype.ext; apply Subtype.ext; funext i
      change mix 1 _ _ i = _
      simp [mix]
  refine weak f c (H.trans ?_) ?_
  · let d (w : I × G) := (1-w.1.val)*r w.2
    have h (w : I × G) : -1 ≤ d w ∧ d w < 2 := slide w.1 (hr w.2).1 (hr w.2).2
    have cd : Continuous d := by unfold d; fun_prop
    refine ⟨⟨⟨fun w => ⟨⟨line (d w),(lineX.{u} (h w).1 (h w).2).1⟩,
      hline _ (h w).1 (h w).2⟩,Continuous.subtype_mk (build (cline cd fun w => (h w).2)) _⟩,?_,?_⟩⟩
    · intro q
      apply Subtype.ext; apply Subtype.ext
      change line (d (0,q)) = (line (r q) : Vec.{u})
      simp [d]
    · intro q
      apply Subtype.ext; apply Subtype.ext
      change line (d (1,q)) = (line 0 : Vec.{u})
      simp [d]
  · intro p
    have h (i : D.{u}) := (coord X i).comp (continuous_subtype_val.comp p.continuous)
    have k (i : I) := dataX (p i).val.property
    have hp : Continuous fun i => param (p i).val.val :=
      param_cont (h 0) (h 1) ((h 1).add (h 2)) (fun i => (k i).1)
        (fun i => add_nonneg (k i).2.1 (k i).2.2.1) hs (fun i => hs' _ (p i).property)
    refine ⟨⟨fun i => ⟨(p i,param (p i).val.val),rfl⟩,
      Continuous.subtype_mk (p.continuous.prodMk hp) _⟩,fun i => rfl,?_⟩
    exact fun e => congrArg (fun x : A => (⟨(x,param x.val.val),rfl⟩ : G)) e


lemma edge_iff {p : Realization Y.{u}} (i : D.{u}) :
    p ∈ subspace Y (edge i) ↔ p.val i = 0 := by
  obtain ⟨s,hs,h⟩ := p.property
  have h2 : 2 ∉ s := by rcases hs with h|h <;> exact h.1.1
  constructor
  · rintro ⟨t,ht,ht'⟩
    exact ht'.2.1 _ ht.1.2
  intro hi
  change p.val ∈ carrier (edge i)
  rw [← vec_eta p.val]
  refine support (h.1 _) (h.1 _) (h.1 _) (h.1 _) ((sum4 _).symm.trans (total h))
    fun t hn h0 h1 hd h3 => ⟨⟨hd (h.2.1 _ h2),?_⟩,hn⟩
  rcases i with ⟨i⟩
  fin_cases i
  exact h0 hi
  exact h1 hi
  exact hd hi
  exact h3 hi

lemma mkY {x a z : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hz : 0 ≤ z)
    (he : x+a+z = 1) (h : x=0 ∨ a=0) :
    vec x a 0 z ∈ carrier Y.{u} := by
  refine support hx ha le_rfl hz (by linarith) fun t hn h0 h1 hd _ => ?_
  rcases h with h|h
  · exact Or.inr ⟨⟨hd rfl,h0 h⟩,hn⟩
  exact Or.inl ⟨⟨hd rfl,h1 h⟩,hn⟩

lemma dataY (p : Realization Y) :
    0 ≤ p.val 0 ∧ 0 ≤ p.val 1 ∧ p.val 2 = 0 ∧ p.val 0+p.val 1 ≤ 1 ∧
    p.val 0+p.val 1+p.val 3 = 1 ∧ (p.val 0=0 ∨ p.val 1=0) := by
  obtain ⟨s,hs,h⟩ := p.property
  have h2 : 2 ∉ s := by rcases hs with h|h <;> exact h.1.1
  have hz := h.2.1 _ h2
  have hh := (sum4 _).symm.trans (total h)
  refine ⟨h.1 _,h.1 _,hz,by linarith [h.1 3],by linarith,?_⟩
  rcases hs with k|k
  · exact Or.inr (h.2.1 _ k.1.2)
  exact Or.inl (h.2.1 _ k.1.2)

def ray (x : ℝ) := min 1 (max 0 x)
lemma ray0 (x : ℝ) : ray x = 0 ↔ x ≤ 0 := by
  unfold ray
  constructor
  · intro h
    rcases min_choice (1 : ℝ) (max 0 x) with e|e <;> linarith [le_max_right (0 : ℝ) x]
  intro h
  simp [max_eq_left h]

def f : C(Realization X.{u},Realization Y.{v}) where
  toFun p := ⟨vec (ray (ht p.val)) (ray (-ht p.val)) 0 (1-ray (ht p.val)-ray (-ht p.val)),by
    let x := ht p.val
    have H (r : ℝ) : 0 ≤ ray r := le_min zero_le_one (le_max_left _ _)
    have G (r : ℝ) : ray r ≤ 1 := min_le_left _ _
    have E : ray x = 0 ∨ ray (-x) = 0 :=
      (le_total x 0).imp (ray0 x).mpr (fun e => (ray0 _).mpr (neg_nonpos.mpr e))
    change vec (ray x) (ray (-x)) 0 (1-ray x-ray (-x)) ∈ carrier Y.{v}
    exact mkY (H x) (H (-x)) (by rcases E with h|h <;> linarith [G x,G (-x)])
      (by ring) E⟩
  continuous_toFun := by
    have hh : Continuous fun p : Realization X.{u} => ht p.val := by
      have hw := wave_cont.comp (coord X.{u} 0)
      unfold ht cut
      exact hw.mul (((coord X 0).pow 2 |>.mul (coord X 1)).sub
        (((coord X 1).add (coord X 2)).mul (hw.pow 2)))
    have hr : Continuous ray := by unfold ray; fun_prop
    apply build
    exact cvec (hr.comp hh) (hr.comp hh.neg) continuous_const
      ((continuous_const.sub (hr.comp hh)).sub (hr.comp hh.neg))


lemma simpleY (A : Set (Realization Y.{u}))
    (h : ∀ p : Realization Y.{u}, p.val 0 = 0 → p.val 1 = 0 → p ∈ A)
    (k : ∀ p ∈ A, ∀ q : Realization Y.{u},
      (p.val 0 = 0 → q.val 0 = 0) → (p.val 1 = 0 → q.val 1 = 0) → q ∈ A) :
    SimplyConnectedSpace A := by
  let c : Realization Y.{u} := ⟨vec 0 0 0 1,mkY le_rfl le_rfl zero_le_one (by norm_num) (.inl rfl)⟩
  let d : A := ⟨c,h c rfl rfl⟩
  let m (w : I × A) := mix w.1 w.2.val.val c.val
  have H (w : I × A) : m w ∈ carrier Y := by
    obtain ⟨x,a,b,h',e,j⟩ := dataY w.2.val
    rw [← vec_eta (m w)]
    change vec ((1-w.1.val)*w.2.val.val 0+w.1.val*0) ((1-w.1.val)*w.2.val.val 1+w.1.val*0)
      ((1-w.1.val)*w.2.val.val 2+w.1.val*0) ((1-w.1.val)*w.2.val.val 3+w.1.val*1) ∈ _
    simp only [b,mul_zero,add_zero,mul_one]
    have hn := sub_nonneg.mpr w.1.property.2
    exact mkY (mul_nonneg hn x) (mul_nonneg hn a)
      (add_nonneg (mul_nonneg hn (by linarith)) w.1.property.1)
      (by linear_combination (1-w.1.val)*e)
      (j.imp (fun a => by rw [a,mul_zero]) (fun a => by rw [a,mul_zero]))
  have J (w : I × A) : (⟨m w,H w⟩ : Realization Y) ∈ A := by
    apply k _ w.2.property
    · intro he
      change (1-w.1.val)*w.2.val.val 0+w.1.val*0 = 0
      simp [he]
    · intro he
      change (1-w.1.val)*w.2.val.val 1+w.1.val*0 = 0
      simp [he]
  refine weak (.id A) d ?_ (fun p => ⟨p,fun _ => rfl,id⟩)
  refine ⟨⟨⟨fun w => ⟨_,J w⟩,?_⟩,?_,?_⟩⟩
  · apply Continuous.subtype_mk
    apply build
    apply continuous_pi
    intro i
    have ct : Continuous fun w : I × A => w.1.val := continuous_subtype_val.comp continuous_fst
    have cp : Continuous fun w : I × A => w.2.val.val i :=
      (coord Y i).comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_const.sub ct).mul cp).add (ct.mul continuous_const)
  · intro p
    apply Subtype.ext; apply Subtype.ext; funext i
    change mix 0 p.val.val c.val i = p.val.val i
    simp [mix]
  · intro p
    apply Subtype.ext; apply Subtype.ext; funext i
    change mix 1 p.val.val c.val i = c.val i
    simp [mix]

lemma allY : SimplyConnectedSpace (Realization Y.{u}) := by
  haveI := simpleY (univ : Set (Realization Y.{u})) (by simp) (by simp)
  let e := Homeomorph.Set.univ (Realization Y.{u})
  haveI : PathConnectedSpace (Realization Y.{u}) := e.surjective.pathConnectedSpace e.continuous
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,fun x p => ?_⟩
  exact (SimplyConnectedSpace.paths_homotopic (p.map e.symm.continuous)
    (Path.refl (e.symm x))).map (⟨e,e.continuous⟩ : C(_,Realization Y.{u}))


abbrev Circ := AddCircle (1 : ℝ)
def winding : C(Realization X, Circ) where
  toFun p := if p.val 0 = 0 then 0 else ↑(p.val 3)
  continuous_toFun := by
    apply continuous_iSup_dom.mpr
    intro s
    apply continuous_coinduced_dom.mpr
    change Continuous (fun p : simplex s.val => if p.val 0 = 0 then (0 : Circ) else ↑(p.val 3))
    by_cases h : 0 ∈ s.val
    swap
    · convert (continuous_const : Continuous (fun _ : simplex s.val => (0 : Circ))) using 1
      ext1 p
      simp [p.property.2.1 0 h]
    have hc : Continuous fun p : simplex s.val => (↑(p.val 3) : Circ) :=
      (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous.comp ((continuous_apply 3).comp continuous_subtype_val)
    convert hc using 1
    ext1 p
    split
    · rename_i he
      by_cases h3 : 3 ∈ s.val
      · obtain ⟨hd,h01⟩ := s.property.1 h3
        have hv : p.val 3 = 1 := by
          have HH := (sum4 _).symm.trans (total p.property)
          rw [he,p.property.2.1 1 (h01.resolve_left (not_not.mpr h)),p.property.2.1 2 hd] at HH
          linarith
        rw [hv,AddCircle.coe_period]
      rw [p.property.2.1 3 h3,AddCircle.coe_zero]
    · rfl

lemma obstruction {x y : Realization X} (p q : Path x y)
    (hp : ∀ t, winding (p t) = ↑t.val) (hq : ∀ t, winding (q t) = 0)
    (hh : p.Homotopic q) : False := by
  let a : C(I,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  let b : C(I,ℝ) := .const _ 0
  have H := (AddCircle.isCoveringMap_coe (1 : ℝ)).homotopicRel_iff_comp
    (f₀ := a) (f₁ := b) (S := {0,1}) ⟨0,by simp,rfl⟩
  have E := hh.map winding
  change ContinuousMap.HomotopicRel (winding.comp p.toContinuousMap) (winding.comp q.toContinuousMap) {0,1} at E
  let w : C(ℝ,Circ) := ⟨_,(AddCircle.isCoveringMap_coe (1 : ℝ)).continuous⟩
  rw [show winding.comp p.toContinuousMap = w.comp a from ContinuousMap.ext hp,
      show winding.comp q.toContinuousMap = w.comp b from ContinuousMap.ext (fun t => (hq t).trans (AddCircle.coe_zero _).symm)] at E
  obtain ⟨G⟩ := H.mpr E
  have he : a 1 = b 1 := (G.eq_fst 0 (by simp : (1 : I) ∈ ({0,1} : Set I))).symm.trans
    (G.eq_snd 0 (by simp))
  exact one_ne_zero (show (1 : ℝ) = 0 from he)

lemma nontrivX (h : ∀ x : Realization X.{u}, Subsingleton (HomotopyGroup (Fin 1) _ x)) :
    False := by
  let x : Realization X.{u} := ⟨vec 1 0 0 0,mkX (by norm_num [Good])⟩
  let y : Realization X.{u} := ⟨vec 0 0 0 1,mkX (by norm_num [Good])⟩
  let p : Path x y := {
    toFun := fun t => ⟨vec (1-t.val) 0 0 t.val,
      mkX ⟨sub_nonneg.mpr t.property.2,le_rfl,le_rfl,t.property.1,by ring,.inr ⟨rfl,.inr rfl⟩⟩⟩
    continuous_toFun := build (cvec (continuous_const.sub continuous_subtype_val)
      continuous_const continuous_const continuous_subtype_val)
    source' := by apply Subtype.ext; change vec (1-0) 0 0 0 = x.val; rw [sub_zero]
    target' := by apply Subtype.ext; change vec (1-1) 0 0 1 = y.val; rw [sub_self] }
  let a (t : I) := max 0 (1-2*t.val)
  let b (t : I) := max 0 (2*t.val-1)
  have he (t : I) : a t = 0 ∨ b t = 0 := by
    rcases le_total 1 (2*t.val) with j|j
    · exact .inl (max_eq_left (by linarith))
    exact .inr (max_eq_left (by linarith))
  have hg (t : I) : Good (a t) (1-a t-b t) 0 (b t) := by
    refine ⟨le_max_left _ _,?_,le_rfl,le_max_left _ _,by ring,?_⟩
    · unfold a b
      rcases le_total 1 (2*t.val) with j|j
      · rw [max_eq_left (show 1-2*t.val ≤ 0 by linarith),max_eq_right (by linarith)]
        linarith [t.property.2]
      rw [max_eq_right (show 0 ≤ 1-2*t.val by linarith),max_eq_left (by linarith)]
      linarith [t.property.1]
    exact (he t).symm.imp_right fun h => ⟨rfl,.inl h⟩
  let q : Path x y := {
    toFun := fun t => ⟨_,mkX (hg t)⟩
    continuous_toFun := by apply build; apply cvec <;> (try simp only [a,b]) <;> fun_prop
    source' := by
      apply Subtype.ext
      change vec (a 0) (1-a 0-b 0) 0 (b 0) = (vec 1 0 0 0 : Vec.{u})
      norm_num [a,b]
    target' := by
      apply Subtype.ext
      change vec (a 1) (1-a 1-b 1) 0 (b 1) = (vec 0 0 0 1 : Vec.{u})
      norm_num [a,b] }
  refine obstruction p q ?_ ?_ ?_
  · intro t
    change (if 1-t.val = 0 then (0 : Circ) else ↑t.val) = _
    split
    · rename_i j
      rw [show t.val = 1 by linarith,AddCircle.coe_period]
    rfl
  · intro t
    change (if a t = 0 then (0 : Circ) else ↑(b t)) = 0
    rcases he t with j|j <;> simp [j]
  · haveI := h x
    haveI : Subsingleton (FundamentalGroup _ x) :=
      (HomotopyGroup.pi1EquivFundamentalGroup (x := x)).surjective.subsingleton
    haveI : Subsingleton (Path.Homotopic.Quotient x x) := inferInstanceAs (Subsingleton (FundamentalGroup _ x))
    open Path.Homotopic.Quotient in
      have E : (mk p).trans (mk q).symm = refl x := Subsingleton.elim _ _
      have A := congrArg (fun z : Path.Homotopic.Quotient x x => z.trans (mk q)) E
      rw [trans_assoc,symm_trans,trans_refl,refl_trans] at A
      exact Path.Homotopic.Quotient.eq.mp A


lemma rest (A : Set (Realization Y.{v})) [SimplyConnectedSpace A]
    (P : ℝ → Prop) (h0 : P 0) (sc : ∀ t : I, ∀ x, P x → P ((1-t.val)*x))
    {sg : ℝ} (hs : sg = 1 ∨ sg = -1) (hs' : ∀ x, P x → 0 ≤ sg*x)
    (e : ∀ p : Realization X.{u}, f p ∈ A ↔ P (ht p.val)) :
    nEquiv 1 (f.{u,v}.restrictPreimage A) := by
  haveI : SimplyConnectedSpace (f.{u,v} ⁻¹' A) := by
    rw [show f.{u,v} ⁻¹' A = {p : Realization X.{u} | P (ht p.val)} from Set.ext e]
    exact simpleX P h0 sc hs hs'
  exact one_equiv _

lemma bad : ¬ nEquiv 1 f.{u,v} := by
  intro H
  haveI := allY.{v}
  apply nontrivX.{u}
  intro x
  haveI := triv _ (f.{u,v} x)
  exact (H.2.2 1 one_pos le_rfl x).1.subsingleton

lemma pieces : nEquiv 1 (f.{u,v}.restrictPreimage (subspace Y (edge 1))) ∧
    nEquiv 1 (f.{u,v}.restrictPreimage (subspace Y (edge 0))) ∧
    nEquiv 1 (f.{u,v}.restrictPreimage (subspace Y (edge 1) ∩ subspace Y (edge 0))) := by
  let A := subspace Y.{v} (edge 1)
  let B := subspace Y.{v} (edge 0)
  have a (p : Realization Y.{v}) : p ∈ A ↔ p.val 1 = 0 := edge_iff 1
  have b (p : Realization Y.{v}) : p ∈ B ↔ p.val 0 = 0 := edge_iff 0
  haveI : SimplyConnectedSpace A := simpleY A (fun p _ h => (a p).mpr h)
    (fun p h q _ j => (a q).mpr (j ((a p).mp h)))
  haveI : SimplyConnectedSpace B := simpleY B (fun p h _ => (b p).mpr h)
    (fun p h q j _ => (b q).mpr (j ((b p).mp h)))
  haveI : SimplyConnectedSpace (A ∩ B : Set _) := simpleY (A ∩ B)
    (fun p i j => ⟨(a p).mpr j,(b p).mpr i⟩)
    (fun p h q i j => ⟨(a q).mpr (j ((a p).mp h.1)),(b q).mpr (i ((b p).mp h.2))⟩)
  have ha (p : Realization X.{u}) : f p ∈ A ↔ 0 ≤ ht p.val :=
    (a (f p)).trans ((ray0 (-ht p.val)).trans neg_nonpos)
  have hb (p : Realization X.{u}) : f p ∈ B ↔ ht p.val ≤ 0 :=
    (b (f p)).trans (ray0 (ht p.val))
  refine ⟨rest A (fun x => 0 ≤ x) le_rfl
      (fun t _ h => mul_nonneg (sub_nonneg.mpr t.property.2) h)
      (.inl rfl) (by simp) ha,
    rest B (fun x => x ≤ 0) le_rfl
      (fun t _ h => mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) h)
      (.inr rfl) (by simp) hb,
    rest (A ∩ B) (fun x => x = 0) rfl (by simp) (.inl rfl) (by simp) ?_⟩
  intro p
  rw [mem_inter_iff, ha, hb]
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

end
end OMA_Helpers
open OMA_Helpers
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320318.main) := by
  intro h
  exact bad (h X Y (edge 1) (edge 0) f 1 rfl pieces.1 pieces.2.1 pieces.2.2)
