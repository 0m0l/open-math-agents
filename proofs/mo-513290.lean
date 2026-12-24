import OMAStatements.S_mo_513290
import Mathlib
open Topology Set Complex TopologicalSpace OMA.S_mo_513290
noncomputable section
namespace OMA_Helpers
abbrev P := ℝ × ℝ
def rel : Setoid P where
  r x y := ∃ n : ℤ, y.1 = x.1 + n ∧ y.2 = (-1 : ℝ)^n * x.2
  iseqv := by
    constructor
    · intro x
      exact ⟨0, by simp⟩
    · rintro x y ⟨n,h,k⟩
      refine ⟨-n, by push_cast; linarith, ?_⟩
      rw [k, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      simp
    · rintro x y z ⟨n,h,k⟩ ⟨m,u,v⟩
      refine ⟨m+n, by push_cast; linarith, ?_⟩
      rw [v,k,zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), mul_assoc]

abbrev B := Quotient rel
def q : P → B := Quotient.mk rel
lemma qe (x y : P) : q x = q y ↔ ∃ n : ℤ, y.1 = x.1 + n ∧ y.2 = (-1 : ℝ)^n * x.2 :=
  Quotient.eq
lemma qm : IsQuotientMap q := isQuotientMap_quotient_mk'
lemma qc : Continuous q := qm.continuous
lemma qo : IsOpenMap q := by
  intro s hs
  rw [← qm.isOpen_preimage]
  have e : q ⁻¹' (q '' s) = ⋃ n : ℤ, (fun x : P => (x.1 + n, (-1 : ℝ)^n * x.2)) ⁻¹' s := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y,hy,h⟩
      obtain ⟨n,u,v⟩ := (qe x y).mp h.symm
      exact ⟨n, (Prod.ext u v : y = (_, _)) ▸ hy⟩
    · rintro ⟨n,h⟩
      exact ⟨_,h, ((qe _ _).mpr ⟨n,rfl,rfl⟩).symm⟩
  rw [e]
  exact isOpen_iUnion fun n => hs.preimage (by fun_prop)

instance : SecondCountableTopology B := qm.secondCountableTopology qo

instance : T2Space B := by
  have ho : IsOpenQuotientMap q := ⟨qm.surjective,qc,qo⟩
  rw [t2_iff_isClosed_diagonal, ← (ho.prodMap ho).isQuotientMap.isClosed_preimage]
  let d := fun p : P × P => p.2.1 - p.1.1
  have hd : Continuous d := by unfold d; fun_prop
  have e : Prod.map q q ⁻¹' diagonal B =
      (d ⁻¹' range ((↑) : ℤ → ℝ)) ∩ {p | p.2.2 = Real.cos (d p * Real.pi) * p.1.2} := by
    ext p
    change q p.1 = q p.2 ↔ (∃ n : ℤ, (n : ℝ) = d p) ∧ _
    rw [qe]
    constructor
    · rintro ⟨n,h,k⟩
      have u : (n : ℝ) = d p := by unfold d; linarith
      refine ⟨⟨n,u⟩, ?_⟩
      change p.2.2 = Real.cos (d p * Real.pi) * p.1.2
      rwa [← u,Real.cos_int_mul_pi]
    · rintro ⟨⟨n,h⟩,k⟩
      change p.2.2 = Real.cos (d p * Real.pi) * p.1.2 at k
      rw [← h,Real.cos_int_mul_pi] at k
      exact ⟨n,by unfold d at h; linarith,k⟩
  rw [e]
  exact (Real.isClosed_range_intCast.preimage hd).inter (isClosed_eq (by fun_prop) (by fun_prop))

lemma short {x y : P} (e : q x = q y) (l : -1 < y.1 - x.1) (r : y.1 - x.1 < 1) : x = y := by
  obtain ⟨n,h,k⟩ := (qe _ _).mp e
  have a : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have b : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  have : n = 0 := by omega
  subst n
  simp at h k
  exact Prod.ext h.symm k.symm

lemma ql : IsLocalHomeomorph q := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  let U := {z : P | x.1 - 1/2 < z.1 ∧ z.1 < x.1 + 1/2}
  have o : IsOpen U := isOpen_lt continuous_const continuous_fst |>.inter
    (isOpen_lt continuous_fst continuous_const)
  refine ⟨U, o.mem_nhds ⟨by linarith,by linarith⟩,
    .of_continuous_injective_isOpenMap (qc.comp continuous_subtype_val) ?_
      (qo.comp o.isOpenMap_subtype_val)⟩
  rintro ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩ e
  exact Subtype.ext (short (x := a) (y := b) e (by linarith) (by linarith))

lemma nc (x : B) : ¬ IsCompact (connectedComponent x) := by
  let f : B → ℝ := Quotient.lift (fun y : P => |y.2|) (by
    intro a b h
    obtain ⟨n,_,k⟩ := (qe a b).mp (Quotient.sound h)
    simp [k, abs_mul, abs_zpow])
  have hf : Continuous f := qm.continuous_iff.mpr (show Continuous (fun y : P => |y.2|) by fun_prop)
  have : PreconnectedSpace B := ⟨by rw [← qm.surjective.range_eq]; exact isPreconnected_range qc⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  intro hc
  obtain ⟨z,_,h⟩ := hc.exists_isMaxOn ⟨x,mem_univ _⟩ hf.continuousOn
  have hh : |f z + 1| ≤ f z := h (mem_univ (q (0,f z+1)))
  linarith [le_abs_self (f z + 1)]

abbrev J := unitInterval
open scoped unitInterval
lemma obstruction (g : J × J → ℂ) (hg : Continuous g) (hn : ∀ p, g p ≠ 0)
    (a : ∀ t, g (t,1) = -g (t,0)) (b : ∀ s, g (1,s) = -g (0,σ s)) : False := by
  have : ContractibleSpace J := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  have : LocallyPathConnectedSpace J := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨L,⟨_,hl⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨g,hg⟩ : C(J × J,ℂ)) (a₀ := (0,0)) (Complex.exp_log (hn _)) hn
  have E (p) : exp (L p) = g p := congrFun hl p
  have aux (u v : J → J × J) (hu : Continuous u) (hv : Continuous v)
      (h : ∀ t, g (u t) = -g (v t)) :
      L (u 0) - L (v 0) = L (u 1) - L (v 1) := by
    let D := fun t => L (u t) - L (v t)
    have hd : Continuous D := (L.continuous.comp hu).sub (L.continuous.comp hv)
    have he (t) : exp (D t) = -1 := by
      unfold D
      rw [exp_sub,E,E,h,neg_div,div_self (hn _)]
    exact Complex.isCoveringMap_exp.const_of_comp hd
      (fun t w => Subtype.ext ((he t).trans (he w).symm)) 0 1
  have ha := aux (fun t => (t,1)) (fun t => (t,0)) (by fun_prop) (by fun_prop) a
  have hb := aux (fun s => (1,s)) (fun s => (0,σ s)) (by fun_prop) (by fun_prop) b
  simp only [unitInterval.symm_zero,unitInterval.symm_one] at hb
  have e : L (0,1) = L (0,0) := by
    linear_combination (ha - hb) / 2
  have k := a 0
  rw [← E, ← E, e] at k
  apply hn (0,0)
  rw [← E]
  linear_combination k / 2

abbrev R2 := EuclideanSpace ℝ (Fin 2)
abbrev charts {X : Type} [TopologicalSpace X] (e : R2 ≃ₜ X) : ChartedSpace R2 X :=
  e.isLocalHomeomorph.chartedSpace e.surjective
abbrev cp : ChartedSpace R2 P :=
  charts (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := R2) (F := P)
    (by simp [R2,P,Module.finrank_prod])).toHomeomorph
abbrev cc : ChartedSpace R2 ℂ :=
  charts (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := R2) (F := ℂ)
    (by simp [R2,Complex.finrank_real_complex])).toHomeomorph

def pt (p : J × J) (r : ℝ) : P :=
  (p.1.val + r * (2*p.2.val-1), r * (p.2.val * (1-p.2.val)))

def pair (p : J × J) (r : ℝ) : B × B :=
  (q (p.1.val,0), q (pt p r))

lemma pairCont : Continuous (fun z : (J × J) × ℝ => pair z.1 z.2) := by
  unfold pair pt
  apply Continuous.prodMk <;> apply Continuous.comp qc <;> fun_prop

lemma apart (p : J × J) {r : ℝ} (hr : 0 < r) (hs : r < 1/2) :
    pair p r ≠ pair p (-r) := by
  intro e
  have h : q (pt p r) = q (pt p (-r)) := congrArg Prod.snd e
  have u := p.2.property.1
  have v := p.2.property.2
  have k := short h (by simp only [pt]; nlinarith) (by simp only [pt]; nlinarith)
  have f := congrArg Prod.fst k
  have g := congrArg Prod.snd k
  simp only [pt] at f g
  have t : p.2.val = 1/2 := by
    apply (mul_left_cancel₀ hr.ne' : ∀ {a b : ℝ}, r*a = r*b → a = b)
    linarith
  rw [t] at g
  linarith

lemma twist (s : J) (r : ℝ) : pair (1,s) r = pair (0,σ s) (-r) := by
  symm
  apply Prod.ext
  · apply (qe _ _).mpr
    exact ⟨1,by simp⟩
  · apply (qe _ _).mpr
    refine ⟨1, ?_, ?_⟩
    · simp [pt,unitInterval.coe_symm_eq]
      ring
    · simp [pt,unitInterval.coe_symm_eq]
      ring_nf
      simp

lemma edge (t : J) (r : ℝ) : pair (t,1) r = pair (t,0) (-r) := by
  norm_num [pair,pt]

lemma impossible (V : Set (B × B)) (ho : IsOpen V) (hd : ∀ x, (x,x) ∈ V)
    (F : V → B × ℂ) (hc : Continuous F) (hi : Function.Injective F)
    (hf : ∀ x, (F x).1 = x.val.1) : False := by
  have hh : (univ : Set (J × J)) ×ˢ ({0} : Set ℝ) ⊆
      (fun z : (J × J) × ℝ => pair z.1 z.2) ⁻¹' V := by
    rintro ⟨p,r⟩ ⟨_,hr⟩
    change r = 0 at hr
    subst r
    change pair p 0 ∈ V
    simpa [pair,pt] using hd (q (p.1.val,0))
  obtain ⟨U,W,_,hw,hu,hz,hw'⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (ho.preimage pairCont) hh
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hz (mem_singleton 0)))
  let r := min δ (1/2) / 2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < δ := by unfold r; linarith [min_le_left δ (1/2 : ℝ)]
  have hs : r < 1/2 := by unfold r; linarith [min_le_right δ (1/2 : ℝ)]
  have m (p : J × J) (z : ℝ) (h : |z| < δ) : pair p z ∈ V :=
    hw' (show (p,z) ∈ U ×ˢ W from ⟨hu (mem_univ _),hball (by simpa [Real.dist_eq] using h)⟩)
  let A (p : J × J) : V := ⟨pair p r,m p r (by rwa [abs_of_pos hr])⟩
  let D (p : J × J) : V := ⟨pair p (-r),m p (-r) (by rwa [abs_neg,abs_of_pos hr])⟩
  have ca : Continuous A := (pairCont.comp (continuous_id.prodMk (continuous_const (y := r)))).subtype_mk _
  have cd : Continuous D := (pairCont.comp (continuous_id.prodMk (continuous_const (y := -r)))).subtype_mk _
  apply obstruction (fun p => (F (A p)).2 - (F (D p)).2)
    ((hc.comp ca).snd.sub (hc.comp cd).snd)
  · intro p h
    apply apart p hr hs
    have e : F (A p) = F (D p) := Prod.ext (by rw [hf,hf]; rfl) (sub_eq_zero.mp h)
    exact congrArg Subtype.val (hi e)
  · intro t
    have e : A (t,1) = D (t,0) := Subtype.ext (edge t r)
    have f : D (t,1) = A (t,0) := Subtype.ext (by simpa using edge t (-r))
    rw [e,f,neg_sub]
  · intro s
    have e : A (1,s) = D (0,σ s) := Subtype.ext (twist s r)
    have f : D (1,s) = A (0,σ s) := Subtype.ext (by simpa using twist s (-r))
    rw [e,f,neg_sub]

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_513290.main := by
  intro h
  let : ChartedSpace R2 P := cp
  let : ChartedSpace R2 B := ql.chartedSpace qm.surjective
  let : ChartedSpace R2 ℂ := cc
  let A : TangentMap B ℂ :=
    ⟨0,univ,isOpen_univ,fun _ => mem_univ _,fun _ => 0,continuousOn_const,fun _ => rfl⟩
  obtain ⟨V,H,ho,_,hd,_,_,he⟩ := h 2 B ℂ nc A
  exact impossible V ho hd _ he.continuous he.injective (fun _ => rfl)
