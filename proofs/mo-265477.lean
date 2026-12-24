import OMAStatements.S_mo_265477

open scoped ContDiff Manifold Matrix Topology Interval
open Set Filter Function MeasureTheory intervalIntegral OMA.S_mo_265477

namespace OMAExt

abbrev Base := ℝ × ℝ × ℝ
abbrev Idx := Fin 2 ⊕ Fin 2
abbrev ia : Idx := Sum.inl 0
abbrev ib : Idx := Sum.inl 1
abbrev ic : Idx := Sum.inr 0
abbrev idd : Idx := Sum.inr 1
@[simp] lemma ixne : ia ≠ ib ∧ ib ≠ ia ∧ ic ≠ idd ∧ idd ≠ ic ∧ ia ≠ ic ∧ ia ≠ idd ∧ ib ≠ ic ∧ ib ≠ idd ∧ ic ≠ ia ∧ ic ≠ ib ∧ idd ≠ ia ∧ idd ≠ ib := by decide
noncomputable def basis4 (i : Idx) : PhaseSpace := Pi.single i 1
@[simp] lemma bval (i j : Idx) : basis4 i j = if j=i then 1 else 0 := by
  by_cases h : j=i <;> simp [basis4,h]
noncomputable def pat (f : PhaseSpace → ℝ) (i : Idx) (z : PhaseSpace) := fderiv ℝ f z (basis4 i)
lemma ps {f : PhaseSpace → ℝ} (hf : ContDiff ℝ ∞ f) (i : Idx) : ContDiff ℝ ∞ (pat f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
lemma projs (i : Idx) : ContDiff ℝ ∞ (fun z : PhaseSpace => z i) :=
  (ContinuousLinearMap.proj i : PhaseSpace →L[ℝ] ℝ).contDiff
noncomputable def bpL : PhaseSpace →L[ℝ] Base :=
  (ContinuousLinearMap.proj ia).prod ((ContinuousLinearMap.proj ib).prod (ContinuousLinearMap.proj idd))
noncomputable def bp (z : PhaseSpace) : Base := bpL z
lemma bp_s : ContDiff ℝ ∞ bp := bpL.contDiff
noncomputable def atC (z : Base) (p : ℝ) : PhaseSpace := Sum.elim ![z.1, z.2.1] ![p,z.2.2]
@[simp] lemma ca (z : Base) (p : ℝ) : atC z p ia = z.1 := rfl
@[simp] lemma cbp (z : Base) (p : ℝ) : atC z p ib = z.2.1 := rfl
@[simp] lemma cc (z : Base) (p : ℝ) : atC z p ic = p := rfl
@[simp] lemma cd (z : Base) (p : ℝ) : atC z p idd = z.2.2 := rfl
@[simp] lemma bpC (z : Base) (p : ℝ) : bp (atC z p) = z := rfl
lemma phase_rec (z : PhaseSpace) : atC (bp z) (z ic) = z := by
  ext i; rcases i with i|i <;> fin_cases i <;> rfl
lemma coord_eq {z w : PhaseSpace} (ha : z ia = w ia) (hb : z ib = w ib) (hc : z ic = w ic) (hd : z idd = w idd) : z = w := by
  ext i; rcases i with i|i <;> fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
lemma bp_norm (z : PhaseSpace) : ‖bp z‖ ≤ ‖z‖ := by
  change max ‖z ia‖ (max ‖z ib‖ ‖z idd‖) ≤ ‖z‖
  exact max_le (norm_le_pi_norm z ia) (max_le (norm_le_pi_norm z ib) (norm_le_pi_norm z idd))
noncomputable def bd (f : Base → ℝ) (i : Idx) (z : Base) := fderiv ℝ f z (bpL (basis4 i))
lemma bs {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) (i : Idx) : ContDiff ℝ ∞ (bd f i) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const
lemma bc {f : Base → ℝ} (hf : HasCompactSupport f) (i : Idx) : HasCompactSupport (bd f i) := hf.fderiv_apply ℝ _
@[simp] lemma bdC (f : Base → ℝ) (z : Base) : bd f ic z = 0 := by
  have h : bpL (basis4 ic) = 0 := by simp [bpL]
  simp [bd,h]
lemma bpA : bpL (basis4 ia) = (1,0,0) := by simp [bpL]
lemma deriv_B {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) (x y q : ℝ) :
    HasDerivAt (fun t => f (t,y,q)) (bd f ia (x,y,q)) x := by
  rw [bd,bpA]
  have hd : HasDerivAt (fun t : ℝ => (t,y,q)) (1,0,0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x (y,q))
  exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hd
lemma bd_vanish {f : Base → ℝ} {z : Base} (hz : z ∉ tsupport f) (i : Idx) : bd f i z = 0 := by
  simp [bd, fderiv_of_notMem_tsupport ℝ hz]

def IsSymp (f : PhaseSpace → PhaseSpace) : Prop :=
  ∀ z u v : PhaseSpace, symplecticForm (fderiv ℝ f z u) (fderiv ℝ f z v) = symplecticForm u v
lemma symp_comp {f g : PhaseSpace → PhaseSpace} (hf : IsSymp f) (hg : IsSymp g)
    (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g) : IsSymp (f ∘ g) := by
  intro z u v
  rw [fderiv_comp z (df.differentiable (by simp) _) (dg.differentiable (by simp) z)]
  simpa only [ContinuousLinearMap.comp_apply] using (hf (g z) _ _).trans (hg z u v)
lemma invsmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    (e : E ≃ E) (he : ContDiff ℝ ∞ e) (hi : ∀ p, Injective (fderiv ℝ e p)) : ContDiff ℝ ∞ e.symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let p := e.symm y
  let A := (LinearEquiv.ofInjectiveEndo (fderiv ℝ e p).toLinearMap (hi p)).toContinuousLinearEquiv
  have hA : HasFDerivAt e (A : E →L[ℝ] E) p := by
    convert (he.differentiable (by simp) p).hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun v => congrFun (LinearEquiv.coe_ofInjectiveEndo _ (hi p)) v
  have hup := he.contDiffAt (x := p)
  have hs := hup.hasStrictFDerivAt (by simp : ∞ ≠ (0 : ℕ∞ω))
  have ht := hup.to_localInverse hA (by simp)
  have hh : HasStrictFDerivAt e (A : E →L[ℝ] E) p := by rw [hA.fderiv] at hs; exact hs
  have hloc : hup.localInverse hA (by simp) =ᶠ[𝓝 (e p)] (e.symm : E → E) := by
    apply hh.eventually_right_inverse.mono
    intro z hz
    exact e.injective (hz.trans (e.apply_symm_apply z).symm)
  simpa [p] using ht.congr_of_eventuallyEq hloc.symm
lemma oneD {f : ℝ → ℝ} (hf : Continuous f) (hm : StrictMono f) (h : ∃ C : ℝ, ∀ x, |f x - x| ≤ C) : Bijective f := by
  obtain ⟨C,hC⟩ := h
  refine ⟨hm.injective, fun y => ?_⟩
  have hp : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hle : y-C ≤ y+C := by linarith
  have ht := intermediate_value_Icc hle hf.continuousOn
  have h₁ := (abs_le.mp (hC (y-C))).2
  have h₂ := (abs_le.mp (hC (y+C))).1
  exact image_subset_range _ _ (ht (show y ∈ Icc (f (y-C)) (f (y+C)) from ⟨by linarith, by linarith⟩))

lemma hdrow (i : Idx) (z : PhaseSpace) (t : ℝ) :
    HasDerivAt (fun x => Function.update z i x) (basis4 i) t := by
  apply hasDerivAt_pi.2
  intro j
  by_cases h : j = i
  · subst j; simpa using hasDerivAt_id' t
  · simpa [Function.update,h] using hasDerivAt_const t (z j)
lemma pdrow {f : PhaseSpace → ℝ} (hf : ContDiff ℝ ∞ f) (i : Idx) (z : PhaseSpace) (t : ℝ) :
    HasDerivAt (fun x => f (Function.update z i x)) (pat f i (Function.update z i t)) t :=
  (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hdrow i z t)
lemma coord_der {F : PhaseSpace → PhaseSpace} (hF : ContDiff ℝ ∞ F) (z : PhaseSpace) (i : Idx) (u : PhaseSpace) :
    fderiv ℝ F z u i = fderiv ℝ (fun x => F x i) z u := by
  exact congrArg (fun L : PhaseSpace →L[ℝ] ℝ => L u)
    (((ContinuousLinearMap.proj i : PhaseSpace →L[ℝ] ℝ).hasFDerivAt.comp z
      (hF.differentiable (by simp) z).hasFDerivAt).fderiv.symm)
lemma upd_smooth {f : PhaseSpace → ℝ} (hf : ContDiff ℝ ∞ f) (i : Idx) :
    ContDiff ℝ ∞ (fun z => Function.update z i (f z)) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i <;> simp [Function.update,h]
  · exact hf
  · exact projs j
lemma upd_bij {f : PhaseSpace → ℝ} {i : Idx} (hb : ∀ z : PhaseSpace, Bijective (fun t => f (Function.update z i t))) :
    Bijective (fun z => Function.update z i (f z)) := by
  constructor
  · intro z w he
    have hh (j : Idx) (hj : j ≠ i) : z j = w j := by simpa [Function.update,hj] using congrFun he j
    have hw : Function.update z i (w i) = w := by
      ext j; by_cases hj : j = i <;> simp [Function.update,hj,hh j]
    have h : z i = w i := (hb z).1 (by simpa [hw] using congrFun he i)
    ext j; by_cases hj : j = i
    · simpa [hj] using h
    · exact hh j hj
  · intro z
    obtain ⟨t,ht⟩ := (hb z).2 (z i)
    exact ⟨Function.update z i t, by ext j; by_cases hj : j = i <;> simp [Function.update,hj,ht]⟩
lemma dproj (i : Idx) (z u : PhaseSpace) : fderiv ℝ (fun z : PhaseSpace => z i) z u = u i := by
  change fderiv ℝ (ContinuousLinearMap.proj i : PhaseSpace →L[ℝ] ℝ) z u = u i
  simp
lemma upd_der {f : PhaseSpace → ℝ} (hf : ContDiff ℝ ∞ f) (i : Idx) (z u : PhaseSpace) :
    fderiv ℝ (fun z => Function.update z i (f z)) z u = Function.update u i (fderiv ℝ f z u) := by
  ext j
  rw [coord_der (upd_smooth hf i)]
  by_cases h : j = i <;> simp [Function.update,h,dproj]
lemma upd_inj {f : PhaseSpace → ℝ} (hf : ContDiff ℝ ∞ f) (i : Idx) (hp : ∀ z, pat f i z ≠ 0) (z : PhaseSpace) :
    Injective (fderiv ℝ (fun z => Function.update z i (f z)) z) := by
  intro u v he
  rw [upd_der hf, upd_der hf] at he
  have hu : u - v = (u i - v i) • basis4 i := by
    ext j
    by_cases h : j = i
    · simp [h]
    · have hh : u j = v j := by simpa [Function.update,h] using congrFun he j
      simp [h,hh]
  have hh : fderiv ℝ f z u = fderiv ℝ f z v := by simpa using congrFun he i
  have H := congrArg (fun x => fderiv ℝ f z x) hu
  simp [hh] at H
  apply sub_eq_zero.mp
  rw [hu,H.resolve_right (hp z),zero_smul]
noncomputable def two (i j : Idx) (f g : PhaseSpace → ℝ) (z : PhaseSpace) : PhaseSpace :=
  Function.update (Function.update z i (f z)) j (g z)
set_option maxHeartbeats 800000 in
lemma twomain {i j : Idx} (hij : i ≠ j) {f g : PhaseSpace → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hpos : ∀ z, 0 < pat f i z)
    (hdet : ∀ z, 0 < pat f i z * pat g j z - pat f j z * pat g i z)
    (hbf : ∀ z : PhaseSpace, ∃ C : ℝ, ∀ t, |f (Function.update z i t) - t| ≤ C)
    (hbg : ∃ C : ℝ, ∀ z, |g z - z j| ≤ C) :
    Bijective (two i j f g) ∧ ContDiff ℝ ∞ (two i j f g) ∧ ∀ z, Injective (fderiv ℝ (two i j f g) z) := by
  have hi : ∀ z : PhaseSpace, Bijective (fun t => f (Function.update z i t)) := by
    intro z
    have hd := pdrow hf i z
    have hdi : Differentiable ℝ (fun t => f (Function.update z i t)) := fun t => (hd t).differentiableAt
    refine oneD hdi.continuous (strictMono_of_deriv_pos (fun t => ?_)) (hbf z)
    rw [(hd t).deriv]; exact hpos _
  let e := Equiv.ofBijective (fun z => Function.update z i (f z)) (upd_bij hi)
  have he : ContDiff ℝ ∞ e := upd_smooth hf i
  have hei : ∀ z, Injective (fderiv ℝ e z) := upd_inj hf i fun z => (hpos z).ne'
  have hs := invsmooth e he hei
  have hr (z : PhaseSpace) : e.symm z j = z j := by
    have h := congrFun (e.apply_symm_apply z) j
    change Function.update (e.symm z) i (f (e.symm z)) j = z j at h
    simpa only [Function.update_of_ne hij.symm] using h
  let G : PhaseSpace → ℝ := g ∘ e.symm
  have hG : ContDiff ℝ ∞ G := hg.comp hs
  have hp (z : PhaseSpace) : 0 < pat G j z := by
    let w := e.symm z
    let v := fderiv ℝ e.symm z (basis4 j)
    have hv : fderiv ℝ e w v = basis4 j := by
      have hh := (he.differentiable (by simp) w).hasFDerivAt.comp z (hs.differentiable (by simp) z).hasFDerivAt
      have ee : (fun x => e (e.symm x)) = fun x => x := funext e.apply_symm_apply
      rw [Function.comp_def,ee] at hh
      have H := congrArg (fun L : PhaseSpace →L[ℝ] PhaseSpace => L (basis4 j)) hh.fderiv
      simpa [v] using H.symm
    change fderiv ℝ (fun z => Function.update z i (f z)) w v = basis4 j at hv
    rw [upd_der hf] at hv
    have hvd : fderiv ℝ f w v = 0 := by simpa [hij] using congrFun hv i
    have hvv : v = v i • basis4 i + basis4 j := by
      ext k
      by_cases hk : k = i
      · simp [hk,hij]
      · simpa [hk] using congrFun hv k
    have ha : v i * pat f i w + pat f j w = 0 := by
      conv at hvd => lhs; arg 2; rw [hvv]
      simpa [pat,smul_eq_mul] using hvd
    have hb : pat G j z = v i * pat g i w + pat g j w := by
      have H := (hg.differentiable (by simp) w).hasFDerivAt.comp z (hs.differentiable (by simp) z).hasFDerivAt
      have hgg : pat G j z = fderiv ℝ g w v := by simp [pat,G,H.fderiv,v,w]
      rw [hgg]
      conv => lhs; arg 2; rw [hvv]
      simp [pat,smul_eq_mul]
    have hmul : pat f i w * pat G j z = pat f i w * pat g j w - pat f j w * pat g i w := by
      rw [hb]; linear_combination pat g i w * ha
    exact pos_of_mul_pos_right (hmul ▸ hdet w) (hpos w).le
  obtain ⟨C,hC⟩ := hbg
  have hbG (z : PhaseSpace) : Bijective (fun t => G (Function.update z j t)) := by
    have hd := pdrow hG j z
    have hdi : Differentiable ℝ (fun t => G (Function.update z j t)) := fun t => (hd t).differentiableAt
    refine oneD hdi.continuous (strictMono_of_deriv_pos (fun t => ?_)) ⟨C,fun t => ?_⟩
    · rw [(hd t).deriv]; exact hp _
    · have h := hC (e.symm (Function.update z j t))
      rw [hr,Function.update_self] at h
      exact h
  have htwo : two i j f g = (fun z => Function.update z j (G z)) ∘ e := by
    funext z
    have hh : G (e z) = g z := congrArg g (e.symm_apply_apply z)
    change Function.update (e z) j (g z) = Function.update (e z) j (G (e z))
    rw [hh]
  rw [htwo]
  refine ⟨(upd_bij hbG).comp e.bijective,(upd_smooth hG j).comp he,fun z => ?_⟩
  rw [fderiv_comp z ((upd_smooth hG j).differentiable (by simp) _) (he.differentiable (by simp) z)]
  exact (upd_inj hG j (fun z => (hp z).ne') _).comp (hei z)

lemma symF (f : PhaseSpace → ℝ) (hf : ContDiff ℝ ∞ f) (z : PhaseSpace) (u v : PhaseSpace) :
    fderiv ℝ (fderiv ℝ f) z u v = fderiv ℝ (fderiv ℝ f) z v u := by
  apply hf.contDiffAt.isSymmSndFDerivAt _ u v
  simpa using (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
lemma pdF (f : PhaseSpace → ℝ) (hf : ContDiff ℝ ∞ f) (z : PhaseSpace) (u : PhaseSpace) (i : Idx) :
    fderiv ℝ (pat f i) z u = fderiv ℝ (fderiv ℝ f) z u (basis4 i) := by
  have hh := (ContinuousLinearMap.apply ℝ ℝ (basis4 i)).hasFDerivAt.comp z
    (((hf.fderiv_right (by simp) : ContDiff ℝ ∞ (fderiv ℝ f)).differentiable (by simp) z).hasFDerivAt)
  exact congrArg (fun L : PhaseSpace →L[ℝ] ℝ => L u) hh.fderiv
lemma patsym (f : PhaseSpace → ℝ) (hf : ContDiff ℝ ∞ f) (i j : Idx) (z : PhaseSpace) :
    pat (pat f i) j z = pat (pat f j) i z := by
  change fderiv ℝ (pat f i) z (basis4 j) = fderiv ℝ (pat f j) z (basis4 i)
  rw [pdF f hf,pdF f hf]; exact symF f hf z _ _
lemma basis_expand (u : PhaseSpace) : u = ∑ i : Idx, u i • basis4 i := by
  ext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp
lemma expand_right (A : PhaseSpace →L[ℝ] ℝ) (u : PhaseSpace) :
    A u = u ia * A (basis4 ia) + u ib * A (basis4 ib) + u ic * A (basis4 ic) + u idd * A (basis4 idd) := by
  conv => lhs; arg 2; rw [basis_expand u]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_two,map_add,map_smul,smul_eq_mul]
  ring
lemma formcoord (u v : PhaseSpace) : symplecticForm u v =
    -(u ia * v ic) - u ib * v idd + u ic * v ia + u idd * v ib := by
  simp [symplecticForm,dotProduct,Matrix.mulVec,Matrix.J,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.fromBlocks]
  ring
lemma two_hd {i j : Idx} (hij : i ≠ j) {f g : PhaseSpace → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : PhaseSpace) :
    HasFDerivAt (two i j f g)
      (ContinuousLinearMap.pi fun k => if k = j then fderiv ℝ g z else if k = i then fderiv ℝ f z else ContinuousLinearMap.proj k) z := by
  rw [hasFDerivAt_pi]
  intro k
  by_cases h : k = j
  · simpa [two,h] using (hg.differentiable (by simp) z).hasFDerivAt
  by_cases h' : k = i
  · simpa [two,Function.update,h,h',hij] using (hf.differentiable (by simp) z).hasFDerivAt
  · have hh : HasFDerivAt (fun x : PhaseSpace => x k) (ContinuousLinearMap.proj k : PhaseSpace →L[ℝ] ℝ) z :=
      (ContinuousLinearMap.proj k : PhaseSpace →L[ℝ] ℝ).hasFDerivAt
    simpa [two,Function.update,h,h'] using hh
lemma genSym (S : PhaseSpace → ℝ) (hS : ContDiff ℝ ∞ S) (z u v : PhaseSpace) :
    symplecticForm (fderiv ℝ (two ia ib (pat S ic) (pat S idd)) z u)
      (fderiv ℝ (two ia ib (pat S ic) (pat S idd)) z v) =
    symplecticForm (fderiv ℝ (two ic idd (pat S ia) (pat S ib)) z u)
      (fderiv ℝ (two ic idd (pat S ia) (pat S ib)) z v) := by
  rw [formcoord,formcoord,(two_hd (by decide : ia ≠ ib) (ps hS ic) (ps hS idd) z).fderiv,
    (two_hd (by decide : ic ≠ idd) (ps hS ia) (ps hS ib) z).fderiv]
  simp [pdF S hS]
  have H := symF S hS z u v
  rw [expand_right _ v,expand_right _ u] at H
  linear_combination -H
lemma pairlift {G H : PhaseSpace → PhaseSpace}
    (hG : Bijective G ∧ ContDiff ℝ ∞ G ∧ ∀ z, Injective (fderiv ℝ G z))
    (hH : Bijective H ∧ ContDiff ℝ ∞ H ∧ ∀ z, Injective (fderiv ℝ H z))
    (h : ∀ z u v, symplecticForm (fderiv ℝ H z u) (fderiv ℝ H z v) =
      symplecticForm (fderiv ℝ G z u) (fderiv ℝ G z v)) :
    ∃ Φ : PhaseSpace ≃ₘ[ℝ] PhaseSpace, IsSymp Φ ∧ ∀ z, Φ (G z) = H z := by
  let g := Equiv.ofBijective G hG.1
  let k := Equiv.ofBijective H hH.1
  have sg := invsmooth g hG.2.1 hG.2.2
  have sk := invsmooth k hH.2.1 hH.2.2
  let f := g.symm.trans k
  have sf : ContDiff ℝ ∞ f := hH.2.1.comp sg
  have si : ContDiff ℝ ∞ f.symm := hG.2.1.comp sk
  have hfg (z : PhaseSpace) : f (G z) = H z := congrArg k (g.symm_apply_apply z)
  refine ⟨⟨f,sf.contMDiff,si.contMDiff⟩, ?_,hfg⟩
  intro x U V
  change symplecticForm (fderiv ℝ f x U) (fderiv ℝ f x V) = _
  obtain ⟨z,rfl⟩ := hG.1.2 x
  have hs : Surjective (fderiv ℝ G z) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ G z).toLinearMap)).mp (hG.2.2 z)
  obtain ⟨u,rfl⟩ := hs U
  obtain ⟨v,rfl⟩ := hs V
  have he : (f : PhaseSpace → PhaseSpace) ∘ G = H := funext hfg
  have hL := fderiv_comp z (sf.differentiable (by simp) (G z)) (hG.2.1.differentiable (by simp) z)
  rw [he] at hL
  have H' := h z u v
  rw [hL] at H'
  exact H'

noncomputable def cb (t : ℝ) := Real.smoothTransition (2 - t^2)
lemma cbs : ContDiff ℝ ∞ cb := Real.smoothTransition.contDiff.comp (by fun_prop)
lemma cb_zero {t : ℝ} (h : 2 ≤ |t|) : cb t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [sq_abs t]
lemma cb_one {t : ℝ} (h : |t| ≤ 1) : cb t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [sq_abs t,abs_nonneg t]
lemma cb_bound (t : ℝ) : 0 ≤ cb t ∧ cb t ≤ 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma globbound {E : Type} [TopologicalSpace E] {f : E → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x, |f x| ≤ D := by
  obtain ⟨B,hB⟩ := (hc.image hf.abs).bddAbove
  refine ⟨max 1 B,le_max_left _ _,fun z => ?_⟩
  by_cases hz : f z = 0
  · simp [hz]
  · exact (hB (mem_image_of_mem _ (subset_closure hz))).trans (le_max_right _ _)
lemma cb_cs : HasCompactSupport cb := by
  apply (isCompact_Icc (α := ℝ) (a := -2) (b := 2)).of_isClosed_subset isClosed_closure
  apply closure_minimal ?_ isClosed_Icc
  intro z hz
  have hi : |z| < 2 := lt_of_not_ge (fun h => hz (cb_zero h))
  exact ⟨by linarith [(abs_lt.mp hi).1],(abs_lt.mp hi).2.le⟩
noncomputable def primCb (t : ℝ) := ∫ x in (0 : ℝ)..t, cb x
lemma primCb_d (t : ℝ) : HasDerivAt primCb (cb t) t :=
    (integral_hasStrictDerivAt_right (cbs.continuous.intervalIntegrable _ _)
      (cbs.continuous.stronglyMeasurableAtFilter _ _) cbs.continuous.continuousAt).hasDerivAt
lemma pCs : ContDiff ℝ ∞ primCb := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (primCb_d t).differentiableAt,?_⟩
  rw [show deriv primCb = cb from funext fun t => (primCb_d t).deriv]
  exact cbs
lemma pCbpos {t : ℝ} (ht : 2 ≤ t) : primCb t = primCb 2 := by
  apply sub_eq_zero.mp
  rw [primCb,primCb,← integral_add_adjacent_intervals (cbs.continuous.intervalIntegrable 0 2)
    (cbs.continuous.intervalIntegrable 2 t),add_sub_cancel_left]
  trans ∫ x in (2 : ℝ)..t, (0 : ℝ)
  · apply integral_congr
    intro x hx
    rw [uIcc_of_le ht] at hx
    exact cb_zero ((le_abs_self x).trans' hx.1)
  · simp
lemma pCbneg {t : ℝ} (ht : t ≤ -2) : primCb t = primCb (-2) := by
  apply sub_eq_zero.mp
  rw [primCb,primCb,← integral_add_adjacent_intervals (cbs.continuous.intervalIntegrable 0 (-2))
    (cbs.continuous.intervalIntegrable (-2) t),add_sub_cancel_left]
  trans ∫ x in (-2 : ℝ)..t, (0 : ℝ)
  · apply integral_congr
    intro x hx
    rw [uIcc_of_ge ht] at hx
    exact cb_zero ((neg_le_abs x).trans' (by linarith [hx.2]))
  · simp
lemma pCone {t : ℝ} (h : |t| ≤ 1) : primCb t = t := by
  unfold primCb
  trans ∫ x in (0 : ℝ)..t, (1 : ℝ)
  · apply integral_congr
    intro x hx
    have h0 : (0 : ℝ) ∈ Icc (-1) 1 := by norm_num
    have h1 : t ∈ Icc (-1) 1 := abs_le.mp h
    exact cb_one (abs_le.mpr (ordConnected_Icc.uIcc_subset h0 h1 hx))
  · simp
lemma normBase (x y q : ℝ) : ‖(x,y,q)‖ = max |x| (max |y| |q|) := by
  simp only [Prod.norm_def,Real.norm_eq_abs]
set_option maxHeartbeats 1000000 in
lemma baseapprox (φ : Base → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hp : ∀ x y q : ℝ, 0 < deriv (fun t => φ (t,y,q)) x) (R : ℝ) (hR : 0 < R) :
    ∃ h : Base → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      (∀ x y q : ℝ, 0 < deriv (fun t => t + h (t,y,q)) x) ∧
      ∀ z : Base, ‖z‖ ≤ R → z.1 + h z = φ z := by
  let cl := fun t => R * primCb (t/R)
  have hprim : ContDiff ℝ ∞ primCb := pCs
  have hcb : ContDiff ℝ ∞ cb := cbs
  have cls : ContDiff ℝ ∞ cl := by dsimp [cl]; fun_prop
  have cld (x : ℝ) : HasDerivAt cl (cb (x/R)) x := by
    have hx : HasDerivAt (fun t => t/R) (1/R) x := (hasDerivAt_id x).div_const R
    have H := ((primCb_d (x/R)).scomp x hx).const_mul R
    have he : R * ((1/R) • cb (x/R)) = cb (x/R) := by rw [smul_eq_mul]; field_simp
    rw [he] at H
    exact H
  have clb : ∃ C : ℝ, ∀ x, |cl x| ≤ C := by
    have H : Continuous (fun t : ℝ => R * primCb t) := continuous_const.mul pCs.continuous
    obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (-2:ℝ)) (b := 2)).image H.abs).bddAbove
    refine ⟨M,fun x => ?_⟩
    by_cases h : 2 ≤ x/R
    · exact hM ⟨2,by norm_num,by simp [cl,pCbpos h]⟩
    by_cases h' : x/R ≤ -2
    · exact hM ⟨-2,by norm_num,by simp [cl,pCbneg h']⟩
    · exact hM ⟨x/R,⟨(lt_of_not_ge h').le,(lt_of_not_ge h).le⟩,rfl⟩
  obtain ⟨C,hC⟩ := clb
  let v := fun z : Base => cb (z.2.1/R) * cb (z.2.2/R) * (φ (cl z.1,z.2) - cl z.1)
  have vs : ContDiff ℝ ∞ v := by dsimp [v]; fun_prop
  have vb : ∃ B : ℝ, 1 ≤ B ∧ ∀ z, |v z| ≤ B := by
    let K : Set Base := Metric.closedBall 0 (max C (2*R))
    have hkc : IsCompact K := isCompact_closedBall ..
    have hv : Continuous (fun z : Base => |φ z - z.1|) := (hφ.continuous.sub continuous_fst).abs
    obtain ⟨B,hB⟩ := (hkc.image hv).bddAbove
    refine ⟨max 1 B,le_max_left _ _,fun ⟨x,y,q⟩ => ?_⟩
    by_cases hy : 2 ≤ |y/R|
    · simp [v,cb_zero hy]
    by_cases hq : 2 ≤ |q/R|
    · simp [v,cb_zero hq]
    have hmem : (cl x,y,q) ∈ K := by
      change (cl x,y,q) ∈ Metric.closedBall 0 (max C (2*R))
      rw [Metric.mem_closedBall,dist_zero_right,normBase,max_le_iff,max_le_iff]
      rw [abs_div,abs_of_pos hR] at hy hq
      exact ⟨(hC x).trans (le_max_left ..),((div_lt_iff₀ hR).mp (lt_of_not_ge hy)).le.trans (le_max_right ..),
        ((div_lt_iff₀ hR).mp (lt_of_not_ge hq)).le.trans (le_max_right ..)⟩
    have hbb := (hB (mem_image_of_mem _ hmem)).trans (le_max_right 1 B)
    simp only [v,abs_mul,abs_of_nonneg (cb_bound _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (cb_bound _).2 (cb_bound _).1 (cb_bound _).2)).trans hbb
  obtain ⟨B,hB,hvb⟩ := vb
  obtain ⟨D,hD,hDb⟩ := globbound (cbs.continuous_deriv (by simp)) cb_cs.deriv
  let M := 2*R + 2*B*D + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hMR : 2*R < M := by dsimp [M]; nlinarith
  have hMB : B*D < M := by dsimp [M]; nlinarith
  let h := fun z : Base => cb (z.1/M) * v z
  have hh : ContDiff ℝ ∞ h := by dsimp [h]; fun_prop
  refine ⟨h,hh,?_,?_,?_⟩
  · apply (isCompact_closedBall (0 : Base) (2*M)).of_isClosed_subset isClosed_closure
    apply closure_minimal ?_ Metric.isClosed_closedBall
    rintro ⟨x,y,q⟩ hz
    rw [Metric.mem_closedBall,dist_zero_right,normBase,max_le_iff,max_le_iff]
    have aux (x m : ℝ) (hm : 0 < m) (hx : 2*m ≤ |x|) : 2 ≤ |x/m| := by
      rw [abs_div,abs_of_pos hm]; exact (le_div_iff₀ hm).2 hx
    refine ⟨?_,?_,?_⟩
    · by_contra! hx
      exact hz (by simp [h,cb_zero (aux x M hM hx.le)])
    · by_contra! hy
      exact hz (by simp [h,v,cb_zero (aux y R hR (by linarith))])
    · by_contra! hq
      exact hz (by simp [h,v,cb_zero (aux q R hR (by linarith))])
  · intro x y q
    let γ := cb (y/R) * cb (q/R)
    have hγ : 0 ≤ γ ∧ γ ≤ 1 := ⟨mul_nonneg (cb_bound _).1 (cb_bound _).1,
      mul_le_one₀ (cb_bound _).2 (cb_bound _).1 (cb_bound _).2⟩
    let A := deriv (fun t => φ (t,y,q)) (cl x)
    have hA : 0 < A := hp _ _ _
    have hdφ : HasDerivAt (fun t => φ (t,y,q)) A (cl x) :=
      ((hφ.comp (show ContDiff ℝ ∞ (fun t : ℝ => (t,y,q)) by fun_prop)).differentiable (by simp) _).hasDerivAt
    have hdv : HasDerivAt (fun t => v (t,y,q)) (γ * (cb (x/R)*A - cb (x/R))) x :=
      ((hdφ.scomp x (cld x)).sub (cld x)).const_mul γ
    have hdc : HasDerivAt (fun t => cb (t/M)) ((1/M)*deriv cb (x/M)) x := by
      have H := ((cbs.differentiable (by simp) (x/M)).hasDerivAt.scomp x ((hasDerivAt_id x).div_const M))
      exact H
    have hd : HasDerivAt (fun t => t + h (t,y,q))
        (1 + (((1/M)*deriv cb (x/M)) * v (x,y,q) + cb (x/M) * (γ * (cb (x/R)*A - cb (x/R))))) x :=
      (hasDerivAt_id x).add (hdc.mul hdv)
    rw [hd.deriv]
    by_cases hx : |x| < M
    · have he : ∀ᶠ t in 𝓝 (x/M), cb t = 1 := by
        have hx' : |x/M| < 1 := by rw [abs_div,abs_of_pos hM,div_lt_iff₀ hM]; linarith
        filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hx'] with t ht
        exact cb_one ht.le
      have hz := (hasDerivAt_const (x/M) (1:ℝ)).congr_of_eventuallyEq he
      rw [hz.deriv]
      let θ := cb (x/M) * γ * cb (x/R)
      have hθ : 0 ≤ θ ∧ θ ≤ 1 := ⟨mul_nonneg (mul_nonneg (cb_bound _).1 hγ.1) (cb_bound _).1,
        mul_le_one₀ (mul_le_one₀ (cb_bound _).2 hγ.1 hγ.2) (cb_bound _).1 (cb_bound _).2⟩
      have hE : 1 + ((1/M)*0*v (x,y,q) + cb (x/M) * (γ * (cb (x/R)*A - cb (x/R)))) = (1-θ)+θ*A := by dsimp [θ]; ring
      rw [hE]
      by_cases hzero : θ = 0
      · simp [hzero]
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hθ.2) (mul_pos (lt_of_le_of_ne hθ.1 (Ne.symm hzero)) hA)
    · have hz : cb (x/R) = 0 := cb_zero (by rw [abs_div,abs_of_pos hR,le_div_iff₀ hR]; linarith [le_of_not_gt hx])
      rw [hz]; simp only [zero_mul,sub_zero,mul_zero,add_zero]
      have H : |((1/M)*deriv cb (x/M)) * v (x,y,q)| < 1 := by
        rw [abs_mul,abs_mul,one_div,abs_inv,abs_of_pos hM,mul_assoc]
        have hh := mul_le_mul (hDb (x/M)) (hvb (x,y,q)) (abs_nonneg _) (by linarith)
        calc
          M⁻¹ * (|deriv cb (x/M)| * |v (x,y,q)|) ≤ M⁻¹ * (D*B) := mul_le_mul_of_nonneg_left hh (by positivity)
          _ < 1 := by rw [inv_mul_eq_div,div_lt_iff₀ hM]; linarith [mul_comm B D]
      linarith [(abs_lt.mp H).1]
  · rintro ⟨x,y,q⟩ hnorm
    rw [normBase,max_le_iff,max_le_iff] at hnorm
    have hv (t : ℝ) (ht : |t| ≤ R) : |t/R| ≤ 1 := by rw [abs_div,abs_of_pos hR,div_le_iff₀ hR]; linarith
    have hc : cl x = x := by dsimp [cl]; rw [pCone (hv x hnorm.1)]; field_simp
    have hx' : |x/M| ≤ 1 := by rw [abs_div,abs_of_pos hM,div_le_iff₀ hM]; linarith [hnorm.1]
    simp [h,v,hc,cb_one hx',cb_one (hv y hnorm.2.1),cb_one (hv q hnorm.2.2)]

lemma narrow (d r : ℝ) (hd : 0 < d) (hr : 0 < r) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ k 0 = 0 ∧ deriv k 0 = 1 ∧
      (∀ t, -d ≤ deriv k t ∧ deriv k t ≤ 1 ∧ |deriv k t| ≤ 1) ∧
      (∀ t, |k t| ≤ r) ∧ (∀ t, r ≤ |t| → k t = 0) := by
  let e := min (1/2 : ℝ) (d/2)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he' : e ≤ 1/2 := min_le_left ..
  have hed : e ≤ d/2 := min_le_right ..
  let a := r*e/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hden : 0 < 1-e := by linarith
  let k := fun t : ℝ => a/(1-e) * (primCb (t/a) - primCb (e*(t/a)))
  have hprim : ContDiff ℝ ∞ primCb := pCs
  have hk : ContDiff ℝ ∞ k := by dsimp [k]; fun_prop
  have hder (t : ℝ) : deriv k t = (cb (t/a) - e*cb (e*(t/a)))/(1-e) := by
    have h1 : HasDerivAt (fun t => t/a) (1/a) t := by simpa using (hasDerivAt_id t).div_const a
    have h2 := (primCb_d (t/a)).scomp t h1
    have h3 := (primCb_d (e*(t/a))).scomp t (h1.const_mul e)
    rw [show deriv k t = a/(1-e) * ((1/a)*cb (t/a) - (e*(1/a))*cb (e*(t/a))) by
      exact ((h2.sub h3).const_mul (a/(1-e))).deriv]
    field_simp
  have h0 : deriv k 0 = 1 := by rw [hder]; simp [cb,Real.smoothTransition.one_of_one_le,hden.ne']
  have hb (t : ℝ) : -d ≤ deriv k t ∧ deriv k t ≤ 1 ∧ |deriv k t| ≤ 1 := by
    rw [hder,abs_le,le_div_iff₀ hden,div_le_iff₀ hden]
    have hle : cb (t/a) ≤ cb (e*(t/a)) := by
      apply Real.smoothTransition.monotone
      have := mul_nonneg (show 0 ≤ 1-e^2 by nlinarith) (sq_nonneg (t/a))
      nlinarith
    have h₁ := (cb_bound (t/a)).1
    have h₂ := (cb_bound (e*(t/a))).2
    have hlow : -e ≤ cb (t/a) - e*cb (e*(t/a)) := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr h₂)]
    have hu : cb (t/a) - e*cb (e*(t/a)) ≤ 1*(1-e) := by
      nlinarith [mul_nonneg hden.le (sub_nonneg.mpr h₂)]
    refine ⟨?_,hu,(le_div_iff₀ hden).2 (by linarith),hu⟩
    nlinarith [mul_nonneg hd.le (show 0 ≤ 1/2-e by linarith)]
  have hz (t : ℝ) (ht : r ≤ |t|) : k t = 0 := by
    have hep : e ≤ 1 := by linarith
    have hs : 2*a = r*e := by dsimp [a]; ring
    by_cases h : 0 ≤ t
    · rw [abs_of_nonneg h] at ht
      have h1 : 2 ≤ t/a := (le_div_iff₀ ha).2 (by nlinarith)
      have h2 : 2 ≤ e*(t/a) := by rw [← mul_div_assoc]; exact (le_div_iff₀ ha).2 (by nlinarith)
      simp [k,pCbpos h1,pCbpos h2]
    · rw [abs_of_neg (lt_of_not_ge h)] at ht
      have h1 : t/a ≤ -2 := (div_le_iff₀ ha).2 (by nlinarith)
      have h2 : e*(t/a) ≤ -2 := by rw [← mul_div_assoc]; exact (div_le_iff₀ ha).2 (by nlinarith)
      simp [k,pCbneg h1,pCbneg h2]
  have hk0 : k 0 = 0 := by simp [k,primCb]
  refine ⟨k,hk,hk0,h0,hb,fun t => ?_,hz⟩
  by_cases ht : r ≤ |t|
  · simp [hz t ht,hr.le]
  · have hh : LipschitzWith 1 k := lipschitzWith_of_nnnorm_deriv_le (hk.differentiable (by simp)) (fun x => by
        exact_mod_cast (show ‖deriv k x‖ ≤ 1 by simpa only [Real.norm_eq_abs] using (hb x).2.2))
    have H := hh.dist_le_mul t 0
    simpa [Real.dist_eq,hk0] using H.trans (by simpa [Real.dist_eq] using (le_of_not_ge ht : |t| ≤ r))

lemma pat_bd {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) (i : Idx) (z : PhaseSpace) :
    pat (fun z => f (bp z)) i z = bd f i (bp z) := by
  change (fderiv ℝ (f ∘ bpL) z) (basis4 i) = _
  rw [fderiv_comp z (hf.differentiable (by simp) (bpL z)) bpL.differentiableAt]
  simp [bd,bp]
lemma pat_add {f g : PhaseSpace → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Idx) (z : PhaseSpace) :
    pat (fun z => f z + g z) i z = pat f i z + pat g i z := by
  exact congrArg (fun L : PhaseSpace →L[ℝ] ℝ => L (basis4 i))
    ((hf.differentiable (by simp) z).hasFDerivAt.add (hg.differentiable (by simp) z).hasFDerivAt).fderiv
lemma pat_mul {f g : PhaseSpace → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Idx) (z : PhaseSpace) :
    pat (fun z => f z * g z) i z = pat f i z * g z + f z * pat g i z := by
  change pat (f*g) i z = _
  have H := congrArg (fun L : PhaseSpace →L[ℝ] ℝ => L (basis4 i))
    ((hf.differentiable (by simp) z).hasFDerivAt.mul (hg.differentiable (by simp) z).hasFDerivAt).fderiv
  simpa [pat,smul_eq_mul,mul_comm,add_comm] using H
@[simp] lemma pat_proj (i j : Idx) (z : PhaseSpace) : pat (fun z => z j) i z = basis4 i j := dproj j z _
lemma pat_1D {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (i j : Idx) (z : PhaseSpace) :
    pat (fun z : PhaseSpace => k (z j)) i z = deriv k (z j) * basis4 i j := by
  have H := (hk.differentiable (by simp) (z j)).hasDerivAt.hasFDerivAt.comp z
    ((ContinuousLinearMap.proj j : PhaseSpace →L[ℝ] ℝ).hasFDerivAt (x := z))
  change fderiv ℝ (k ∘ (ContinuousLinearMap.proj j : PhaseSpace →L[ℝ] ℝ)) z (basis4 i) = _
  rw [H.fderiv]; simp [smul_eq_mul]
noncomputable def gen (h : Base → ℝ) (k : ℝ → ℝ) (z : PhaseSpace) :=
  z ia * z ic + z ib * z idd + k (z ic) * h (bp z)
lemma gens {h : Base → ℝ} {k : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k) : ContDiff ℝ ∞ (gen h k) :=
  ((projs ia).mul (projs ic) |>.add ((projs ib).mul (projs idd))).add ((hk.comp (projs ic)).mul (hh.comp bp_s))
lemma grad_gen {h : Base → ℝ} {k : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k) :
    (pat (gen h k) ia = fun z => z ic + k (z ic) * bd h ia (bp z)) ∧
    (pat (gen h k) ib = fun z => z idd + k (z ic) * bd h ib (bp z)) ∧
    (pat (gen h k) ic = fun z => z ia + deriv k (z ic) * h (bp z)) ∧
    (pat (gen h k) idd = fun z => z ib + k (z ic) * bd h idd (bp z)) := by
  have hk' : ContDiff ℝ ∞ (fun z : PhaseSpace => k (z ic)) := hk.comp (projs ic)
  have hg : ContDiff ℝ ∞ (fun z : PhaseSpace => h (bp z)) := hh.comp bp_s
  have H (i : Idx) (z : PhaseSpace) : pat (gen h k) i z =
      basis4 i ia * z ic + z ia * basis4 i ic + (basis4 i ib * z idd + z ib * basis4 i idd) +
      (deriv k (z ic) * basis4 i ic * h (bp z) + k (z ic) * bd h i (bp z)) := by
    unfold gen
    rw [pat_add (((projs ia).mul (projs ic)).add ((projs ib).mul (projs idd))) (hk'.mul hg),
      pat_add ((projs ia).mul (projs ic)) ((projs ib).mul (projs idd)),
      pat_mul (projs ia) (projs ic),pat_mul (projs ib) (projs idd),pat_mul hk' hg,
      pat_1D hk,pat_bd hh,pat_proj,pat_proj,pat_proj,pat_proj]
  refine ⟨funext fun z => ?_,funext fun z => ?_,funext fun z => ?_,funext fun z => ?_⟩ <;> simp [H]
lemma cross_gen {h : Base → ℝ} {k : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hk : ContDiff ℝ ∞ k) (z : PhaseSpace) :
    (pat (pat (gen h k) ia) ic z = 1 + deriv k (z ic) * bd h ia (bp z)) ∧
    (pat (pat (gen h k) ia) idd z = k (z ic) * bd (bd h ia) idd (bp z)) ∧
    (pat (pat (gen h k) ib) ic z = deriv k (z ic) * bd h ib (bp z)) ∧
    (pat (pat (gen h k) ib) idd z = 1 + k (z ic) * bd (bd h ib) idd (bp z)) := by
  obtain ⟨hA,hB,_,_⟩ := grad_gen hh hk
  have hK : ContDiff ℝ ∞ (fun z : PhaseSpace => k (z ic)) := hk.comp (projs ic)
  have H (i j l : Idx) : pat (fun z => z l + k (z ic) * bd h i (bp z)) j z =
      basis4 j l + (deriv k (z ic) * basis4 j ic * bd h i (bp z) + k (z ic) * bd (bd h i) j (bp z)) := by
    have hh' : ContDiff ℝ ∞ (fun z => bd h i (bp z)) := (bs hh i).comp bp_s
    rw [pat_add (projs l) (hK.mul hh'),pat_mul hK hh',pat_1D hk,pat_bd (bs hh i),pat_proj]
  simp [hA,hB,H]
lemma boundsFor {h : Base → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hp : ∀ z, 0 < 1 + bd h ia z) : ∃ D m : ℝ, 1 ≤ D ∧ 0 < m ∧ m ≤ 1/2 ∧
    (∀ z, m ≤ 1 + bd h ia z) ∧
    (∀ z, |h z| ≤ D ∧ ∀ i : Idx, |bd h i z| ≤ D ∧ ∀ j : Idx, |bd (bd h i) j z| ≤ D) := by
  obtain ⟨A,hA,hAv⟩ := globbound hh.continuous hc
  choose B hB hBv using fun i => globbound (bs hh i).continuous (bc hc i)
  choose C hC hCv using fun i j => globbound (bs (bs hh i) j).continuous (bc (bc hc i) j)
  let D := A + (∑ i : Idx, B i) + ∑ i : Idx, ∑ j : Idx, C i j
  have hb : 0 ≤ ∑ i : Idx, B i := Finset.sum_nonneg fun i _ => by linarith [hB i]
  have nc (i : Idx) : 0 ≤ ∑ j : Idx, C i j := Finset.sum_nonneg fun j _ => by linarith [hC i j]
  have hc' : 0 ≤ ∑ i : Idx, ∑ j : Idx, C i j := Finset.sum_nonneg fun i _ => nc i
  have d₁ : A ≤ D := by dsimp [D]; linarith
  have d₂ (i : Idx) : B i ≤ D := by
    have h₁ : B i ≤ ∑ j : Idx, B j := Finset.single_le_sum (f := B) (fun j _ => by linarith [hB j]) (Finset.mem_univ _)
    dsimp [D]; linarith
  have d₃ (i j : Idx) : C i j ≤ D := by
    have h₁ : C i j ≤ ∑ k : Idx, C i k := Finset.single_le_sum (f := C i) (fun j _ => by linarith [hC i j]) (Finset.mem_univ _)
    have h₂ : (∑ j : Idx, C i j) ≤ ∑ i : Idx, ∑ j : Idx, C i j := Finset.single_le_sum (fun i _ => nc i) (Finset.mem_univ _)
    dsimp [D]; linarith
  let T := insert (0 : Base) (tsupport h)
  have hcT : IsCompact T := hc.insert _
  have hnT : T.Nonempty := ⟨0,mem_insert _ _⟩
  have cs : Continuous (fun z => 1 + bd h ia z) := continuous_const.add (bs hh ia).continuous
  obtain ⟨z,hz,hm⟩ := hcT.exists_isMinOn hnT cs.continuousOn
  let m := min (1/2) (1 + bd h ia z)
  have hm₀ : 0 < m := lt_min (by norm_num) (hp z)
  have hm₁ : m ≤ 1/2 := min_le_left ..
  refine ⟨D,m,hA.trans d₁,hm₀,hm₁,fun w => ?_,fun w => ⟨(hAv w).trans d₁,fun i => ⟨(hBv i w).trans (d₂ i),fun j => (hCv i j w).trans (d₃ i j)⟩⟩⟩
  by_cases hw : w ∈ tsupport h
  · exact (min_le_right ..).trans (hm (mem_insert_of_mem _ hw))
  · rw [bd_vanish hw]; linarith
lemma detnum {D m r t s a b c e : ℝ} (hD : 1 ≤ D) (hm : 0 < m) (hm' : m ≤ 1/2)
    (hr : 0 < r) (hr' : r ≤ m/(8*D^2)) (ht : |t| ≤ r)
    (hs : -(1/(2*D)) ≤ s ∧ s ≤ 1 ∧ |s| ≤ 1)
    (ha : |a| ≤ D) (hb : |b| ≤ D) (hc : |c| ≤ D) (he : |e| ≤ D) (hma : m ≤ 1+a) :
    0 < 1+s*a ∧ 0 < (1+s*a)*(1+t*e) - (t*c)*(s*b) := by
  have Dp : 0 < D := by linarith
  have hA : m ≤ 1+s*a := by
    by_cases hh : 0 ≤ s
    · have h₁ := mul_nonneg (sub_nonneg.mpr hs.2.1) (show 0 ≤ 1-m by linarith)
      have h₂ := mul_nonneg hh (sub_nonneg.mpr hma)
      nlinarith
    · have hn := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hh) (sub_nonneg.mpr (abs_le.mp ha).2)
      have hn₂ := mul_nonneg (sub_nonneg.mpr hs.1) Dp.le
      have heq : 1/(2*D)*D = 1/2 := by field_simp
      nlinarith only [hn,hn₂,heq,hm']
  have hrD : r * (8*D^2) ≤ m := (le_div_iff₀ (by positivity : 0 < 8*D^2)).1 hr'
  have hrD' : r*D ≤ 1/2 := by
    have H := mul_nonneg (show 0 ≤ r*D by positivity) (show 0 ≤ D-1 by linarith)
    nlinarith only [H,hrD,hm']
  have htE : |t*e| ≤ r*D := by rw [abs_mul]; exact mul_le_mul ht he (abs_nonneg _) hr.le
  have hE : 1/2 ≤ 1+t*e := by linarith [(abs_le.mp (htE.trans hrD')).1]
  have hProd : m*(1/2) ≤ (1+s*a)*(1+t*e) := mul_le_mul hA hE (by norm_num) (hm.le.trans hA)
  have hErr : |(t*c)*(s*b)| ≤ r*D^2 := by
    simp only [abs_mul]
    calc
      |t| * |c| * (|s| * |b|) ≤ (r*D)*(1*D) := mul_le_mul
        (mul_le_mul ht hc (abs_nonneg _) hr.le) (mul_le_mul hs.2.2 hb (abs_nonneg _) zero_le_one)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  exact ⟨hm.trans_le hA,by linarith [(abs_le.mp hErr).2,hrD,hProd]⟩
noncomputable def Bmap (φ : Base → ℝ) (z : Base) : Base := (φ z,z.2)
set_option maxHeartbeats 1200000 in
lemma compactLift {h : Base → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hp : ∀ x y q : ℝ, 0 < deriv (fun t => t + h (t,y,q)) x) (ε : ℝ) (hε : 0 < ε) :
    ∃ Φ : PhaseSpace ≃ₘ[ℝ] PhaseSpace, IsSymp Φ ∧
      (∀ z : Base, Φ (atC z 0) = atC (Bmap (fun w => w.1 + h w) z) 0) ∧
      ∀ z : PhaseSpace, (bp z ∉ tsupport h ∨ ε ≤ |z ic|) → Φ z = z := by
  have hP (z : Base) : 0 < 1 + bd h ia z := by
    rcases z with ⟨x,y,q⟩
    have Hd : HasDerivAt (fun t => t + h (t,y,q)) (1+bd h ia (x,y,q)) x :=
      (hasDerivAt_id x).add (deriv_B hh x y q)
    simpa only [Hd.deriv] using hp x y q
  obtain ⟨D,m,hD,hm,hm',hmin,hbd⟩ := boundsFor hh hc hP
  have Dp : 0 < D := by linarith
  let r := min (ε/2) (m/(8*D^2))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hre : r < ε := (min_le_left ..).trans_lt (by linarith)
  obtain ⟨k,hk,hk0,hkd0,hkb,hkr,hkz⟩ := narrow (1/(2*D)) r (by positivity) hr
  let S := gen h k
  have hS : ContDiff ℝ ∞ S := gens hh hk
  obtain ⟨hA,hB,hC,hE⟩ := grad_gen hh hk
  have hdet (z : PhaseSpace) : 0 < pat (pat S ia) ic z ∧
      0 < pat (pat S ia) ic z * pat (pat S ib) idd z - pat (pat S ia) idd z * pat (pat S ib) ic z := by
    change 0 < pat (pat (gen h k) ia) ic z ∧ _
    obtain ⟨a,b,c,e⟩ := cross_gen hh hk z
    dsimp only [S]
    rw [a,b,c,e]
    exact detnum hD hm hm' hr (min_le_right ..) (hkr _) (hkb _) ((hbd _).2 ia).1 ((hbd _).2 ib).1
      (((hbd _).2 ia).2 idd) (((hbd _).2 ib).2 idd) (hmin _)
  have HB (z : PhaseSpace) (i : Idx) : |k (z ic) * bd h i (bp z)| ≤ r*D := by
    rw [abs_mul]; exact mul_le_mul (hkr _) ((hbd _).2 i).1 (abs_nonneg _) hr.le
  have HC (z : PhaseSpace) : |deriv k (z ic) * h (bp z)| ≤ D := by
    rw [abs_mul]; simpa using mul_le_mul (hkb (z ic)).2.2 (hbd (bp z)).1 (abs_nonneg _) zero_le_one
  have ga : Bijective (two ic idd (pat S ia) (pat S ib)) ∧ ContDiff ℝ ∞ (two ic idd (pat S ia) (pat S ib)) ∧
      ∀ z, Injective (fderiv ℝ (two ic idd (pat S ia) (pat S ib)) z) := by
    apply twomain (by decide : ic ≠ idd) (ps hS ia) (ps hS ib) (fun z => (hdet z).1) (fun z => (hdet z).2)
    · intro z; refine ⟨r*D,fun t => ?_⟩
      dsimp only [S]; rw [hA]; simpa only [Function.update_self,add_sub_cancel_left] using HB (Function.update z ic t) ia
    · exact ⟨r*D,fun z => by dsimp only [S]; rw [hB]; simpa only [add_sub_cancel_left] using HB z ib⟩
  have ha : Bijective (two ia ib (pat S ic) (pat S idd)) ∧ ContDiff ℝ ∞ (two ia ib (pat S ic) (pat S idd)) ∧
      ∀ z, Injective (fderiv ℝ (two ia ib (pat S ic) (pat S idd)) z) := by
    apply twomain (by decide : ia ≠ ib) (ps hS ic) (ps hS idd)
    · intro z; rw [patsym S hS ic ia]; exact (hdet z).1
    · intro z; rw [patsym S hS ic ia,patsym S hS idd ib,patsym S hS ic ib,patsym S hS idd ia,mul_comm (pat (pat S ib) ic z)]
      exact (hdet z).2
    · intro z; refine ⟨D,fun t => ?_⟩
      dsimp only [S]; rw [hC]; simpa only [Function.update_self,add_sub_cancel_left] using HC (Function.update z ia t)
    · exact ⟨r*D,fun z => by dsimp only [S]; rw [hE]; simpa only [add_sub_cancel_left] using HB z idd⟩
  obtain ⟨Φ,hΦ,he⟩ := pairlift ga ha (genSym S hS)
  refine ⟨Φ,hΦ,fun z => ?_,fun z hz => ?_⟩
  · have h0 : two ic idd (pat S ia) (pat S ib) (atC z 0) = atC z 0 := by
      apply coord_eq <;> simp [two,Function.update,S,hA,hB,hk0]
    rw [← h0,he]
    apply coord_eq <;> simp [two,Function.update,S,hC,hE,hk0,hkd0,Bmap]
  · have hz' : (∀ i, k (z ic) * bd h i (bp z) = 0) ∧ deriv k (z ic) * h (bp z) = 0 := by
      rcases hz with hn | hn
      · have hh' : h (bp z) = 0 := by by_contra hne; exact hn (subset_closure hne)
        simp [hh',bd_vanish hn]
      · have hr' : r < |z ic| := hre.trans_le hn
        have ev : ∀ᶠ t in 𝓝 (z ic), k t = 0 := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hr'] with t ht
          exact hkz t (show r < |t| from ht).le
        have hed : HasDerivAt k 0 (z ic) := (hasDerivAt_const (z ic) (0:ℝ)).congr_of_eventuallyEq ev
        simp [hkz _ hr'.le,hed.deriv]
    have h0 : two ic idd (pat S ia) (pat S ib) z = z := by
      apply coord_eq <;> simp [two,Function.update,S,hA,hB,hz'.1]
    calc
      Φ z = Φ (two ic idd (pat S ia) (pat S ib) z) := congrArg Φ h0.symm
      _ = two ia ib (pat S ic) (pat S idd) z := he z
      _ = z := by apply coord_eq <;> simp [two,Function.update,S,hC,hE,hz'.1,hz'.2]

lemma Bmap_bij {φ : Base → ℝ} (hb : ∀ y q : ℝ, Bijective (fun x => φ (x,y,q))) : Bijective (Bmap φ) := by
  constructor
  · rintro ⟨x,y,q⟩ ⟨x',y',q'⟩ h
    have h2 := congrArg Prod.snd h
    change (y,q) = (y',q') at h2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h2
    have hx : x = x' := (hb y q).1 (congrArg Prod.fst h)
    subst x'; rfl
  · rintro ⟨X,y,q⟩
    obtain ⟨x,hx⟩ := (hb y q).2 X
    exact ⟨(x,y,q),Prod.ext hx rfl⟩
lemma Bmap_d {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : Base) :
    HasFDerivAt (Bmap φ) ((fderiv ℝ φ z).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) z :=
  (hφ.differentiable (by simp) z).hasFDerivAt.prodMk
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := z))
lemma Bmap_inj {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hp : ∀ x y q : ℝ, deriv (fun t => φ (t,y,q)) x ≠ 0) (z : Base) : Injective (fderiv ℝ (Bmap φ) z) := by
  intro u v huv
  rw [(Bmap_d hφ z).fderiv] at huv
  have h₂ := congrArg (fun w : Base => w.2) huv
  change u.2 = v.2 at h₂
  have h₁ : fderiv ℝ φ z u = fderiv ℝ φ z v := congrArg Prod.fst huv
  have h : u-v = (u.1-v.1) • ((1,0,0):Base) := by
    apply Prod.ext
    · change u.1-v.1 = (u.1-v.1)*1; ring
    · change u.2-v.2 = (u.1-v.1) • (0 : ℝ × ℝ); simp [h₂]
  have hlin := congrArg (fun w => fderiv ℝ φ z w) h
  simp only [map_sub,h₁,sub_self,map_smul,smul_eq_mul] at hlin
  have hz : fderiv ℝ φ z (1,0,0) ≠ 0 := by
    rcases z with ⟨x,y,q⟩; simpa only [(deriv_B hφ x y q).deriv,bd,bpA] using hp x y q
  have H := (mul_eq_zero.mp hlin.symm).resolve_right hz
  exact sub_eq_zero.mp (by rw [h,H,zero_smul])
lemma mkBase {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hb : ∀ y q : ℝ, Bijective (fun t => φ (t,y,q)))
    (hp : ∀ x y q : ℝ, deriv (fun t => φ (t,y,q)) x ≠ 0) :
    ∃ e : Base ≃ Base, (e : Base → Base) = Bmap φ ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  let e := Equiv.ofBijective (Bmap φ) (Bmap_bij hb)
  have es : ContDiff ℝ ∞ e := hφ.prodMk contDiff_snd
  exact ⟨e,rfl,es,invsmooth e es (Bmap_inj hφ hp)⟩
lemma deq {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hG : ∀ y q : ℝ, ∃ G : ℝ ≃ₘ[ℝ] ℝ, ∀ x : ℝ, G x = φ (x,y,q)) :
    (∀ x y q : ℝ, 0 < deriv (fun t => φ (t,y,q)) x) ∨
      (∀ x y q : ℝ, deriv (fun t => φ (t,y,q)) x < 0) := by
  let A := bd φ ia
  have hA : ContDiff ℝ ∞ A := bs hφ ia
  have heq (x y q : ℝ) : deriv (fun t => φ (t,y,q)) x = A (x,y,q) := (deriv_B hφ x y q).deriv
  have hn (z : Base) : A z ≠ 0 := by
    rcases z with ⟨x,y,q⟩
    obtain ⟨G,h⟩ := hG y q
    rw [← heq,← funext h]
    have hcomp : (fun t => G.symm (G t)) = fun t => t := funext G.symm_apply_apply
    have hd := (G.symm.contDiff.differentiable (by simp) (G x)).hasDerivAt.scomp x
      (G.contDiff.differentiable (by simp) x).hasDerivAt
    rw [Function.comp_def] at hd
    intro hz
    rw [hz,zero_smul,hcomp] at hd
    have hh := hd.deriv
    simp at hh
  have hc := (isPreconnected_univ (α := Base)).image A hA.continuous.continuousOn
  have hs : ¬ ((∃ z, A z < 0) ∧ ∃ z, 0 < A z) := by
    rintro ⟨⟨z,hz⟩,w,hw⟩
    have hmm : 0 ∈ A '' univ := hc.ordConnected.out (mem_image_of_mem A (mem_univ z))
      (mem_image_of_mem A (mem_univ w)) ⟨hz.le,hw.le⟩
    obtain ⟨v,-,hv⟩ := hmm
    exact hn v hv
  simp only [heq]
  by_cases h : ∃ z, A z < 0
  · right; intro x y q
    exact lt_of_le_of_ne (le_of_not_gt (fun hh => hs ⟨h,⟨_,hh⟩⟩)) (hn _)
  · left; intro x y q
    exact lt_of_le_of_ne (le_of_not_gt (fun hh => h ⟨_,hh⟩)) (Ne.symm (hn _))
lemma corr {φ ψ : Base → ℝ} (e g : Base ≃ Base)
    (he : (e : Base → Base) = Bmap φ) (hg : (g : Base → Base) = Bmap ψ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hi : ContDiff ℝ ∞ e.symm)
    (hp : ∀ x y q : ℝ, 0 < deriv (fun t => φ (t,y,q)) x)
    (hq : ∀ x y q : ℝ, 0 < deriv (fun t => ψ (t,y,q)) x) :
    ∃ h : Base → ℝ, ContDiff ℝ ∞ h ∧
      (∀ x y q : ℝ, 0 < deriv (fun t => t + h (t,y,q)) x) ∧
      (∀ z, Bmap (fun w => w.1 + h w) (e z) = g z) := by
  let h := fun z : Base => ψ (e.symm z) - z.1
  have hn : ContDiff ℝ ∞ h := (hψ.comp hi).sub contDiff_fst
  have hφe (z : Base) : Bmap φ (e.symm z) = z := (congrFun he _).symm.trans (e.apply_symm_apply z)
  refine ⟨h,hn,?_,fun z => ?_⟩
  · intro x y q
    let l := fun t : ℝ => (e.symm (t,y,q)).1
    have ll : ContDiff ℝ ∞ l := contDiff_fst.comp (hi.comp (show ContDiff ℝ ∞ (fun t : ℝ => (t,y,q)) by fun_prop))
    have hL (t : ℝ) : e.symm (t,y,q) = (l t,y,q) := by
      have h₂ := congrArg (Prod.snd : Base → ℝ × ℝ) (hφe (t,y,q))
      change (e.symm (t,y,q)).2 = (y,q) at h₂
      exact Prod.ext rfl h₂
    have hll : HasDerivAt l (deriv l x) x := (ll.differentiable (by simp) x).hasDerivAt
    have H {f : Base → ℝ} (hf : ContDiff ℝ ∞ f) :
        HasDerivAt (fun t => f (e.symm (t,y,q))) (deriv l x * deriv (fun t => f (t,y,q)) (l x)) x := by
      have hh : ContDiff ℝ ∞ (fun t : ℝ => f (t,y,q)) := hf.comp (by fun_prop)
      have h2 := (hh.differentiable (by simp) (l x)).hasDerivAt.scomp x hll
      have E : (fun t => f (e.symm (t,y,q))) = (fun t => f (t,y,q)) ∘ l := by
        funext t; simp only [Function.comp_apply]; rw [hL t]
      rw [E]; exact h2
    have hh := H hφ
    have h1 : (fun t : ℝ => φ (e.symm (t,y,q))) = fun t => t := funext fun t => congrArg Prod.fst (hφe (t,y,q))
    rw [h1] at hh
    have hmul : deriv l x * deriv (fun t => φ (t,y,q)) (l x) = 1 := by simpa using hh.deriv.symm
    have hl : 0 < deriv l x := pos_of_mul_pos_left (by rw [hmul]; norm_num) (hp _ _ _).le
    have eq : (fun t : ℝ => t + h (t,y,q)) = fun t => ψ (e.symm (t,y,q)) := by funext t; simp [h]
    rw [eq,(H hψ).deriv]
    exact mul_pos hl (hq _ _ _)
  · have heq' := congrArg (Prod.snd : Base → ℝ × ℝ) (congrFun he z)
    change (e z).2 = z.2 at heq'
    rw [congrFun hg z]
    apply Prod.ext
    · simp [Bmap,h]
    · exact heq'

lemma compact_thin {K U : Set PhaseSpace} (hK : IsCompact K) (hU : IsOpen U)
    (h : ∀ z ∈ K, z ic = 0 → z ∈ U) : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, z ∈ U ∨ ε ≤ |z ic| := by
  let T := K \ U
  have hT : IsCompact T := hK.diff hU
  by_cases hn : T.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hT.exists_isMinOn hn (projs ic).continuous.abs.continuousOn
    refine ⟨|z ic|,abs_pos.mpr (fun hh => hz.2 (h z hz.1 hh)),fun w hw => ?_⟩
    by_cases hh : w ∈ U
    · exact Or.inl hh
    · exact Or.inr (hmin (show w ∈ T from ⟨hw,hh⟩))
  · exact ⟨1,zero_lt_one,fun z hz => Or.inl (by by_contra hh; exact hn ⟨z,hz,hh⟩)⟩
set_option maxHeartbeats 800000 in
lemma stepLift {e em en : Base ≃ Base} {h : Base → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hp : ∀ x y q : ℝ, 0 < deriv (fun t => t + h (t,y,q)) x)
    (hes : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ em.symm)
    (heq : ∀ z, Bmap (fun w => w.1 + h w) (em z) = en z)
    (n : ℕ) (hm : ∀ z : Base, ‖z‖ < (n:ℝ)+1 ∨ ‖e z‖ < (n:ℝ)+1 → em z = e z)
    (hn : ∀ z : Base, ‖z‖ < (n:ℝ)+1 ∨ ‖e z‖ < (n:ℝ)+1 → en z = e z)
    (F : PhaseSpace ≃ₘ[ℝ] PhaseSpace) (hF : IsSymp F) (hFC : ∀ z, F (atC z 0) = atC (em z) 0) :
    ∃ G : PhaseSpace ≃ₘ[ℝ] PhaseSpace, IsSymp G ∧ (∀ z, G (atC z 0) = atC (en z) 0) ∧
      ∀ z : PhaseSpace, ‖z‖ ≤ (n:ℝ) → G z = F z ∧ G.symm z = F.symm z := by
  let W : Set Base := {z | ‖z‖ < (n:ℝ)+1} ∪ {z | ‖e z‖ < (n:ℝ)+1}
  have hW : IsOpen W := (isOpen_lt continuous_norm continuous_const).union
    (isOpen_lt (continuous_norm.comp hes.continuous) continuous_const)
  let U := em.symm ⁻¹' W
  have hU : IsOpen U := hW.preimage hei.continuous
  have hu0 (z : Base) (hz : z ∈ U) : h z = 0 := by
    have H := heq (em.symm z)
    rw [em.apply_symm_apply,hn _ hz,← hm _ hz,em.apply_symm_apply] at H
    have hh' := congrArg Prod.fst H
    change z.1 + h z = z.1 at hh'
    linarith
  have sut : tsupport h ⊆ Uᶜ := closure_minimal (fun w hs hw => hs (hu0 w hw)) hU.isClosed_compl
  let V := bp ⁻¹' U
  have hV : IsOpen V := hU.preimage bp_s.continuous
  let B := Metric.closedBall (0 : PhaseSpace) (n:ℝ)
  have hB : IsCompact B := isCompact_closedBall _ _
  have bnorm (z : PhaseSpace) : z ∈ B ↔ ‖z‖ ≤ (n:ℝ) := by simp [B,Metric.mem_closedBall]
  let K := F '' B ∪ B
  have hK : IsCompact K := (hB.image F.continuous).union hB
  have hCZ (z : PhaseSpace) (hz : z ic = 0) : atC (bp z) 0 = z := by rw [← hz,phase_rec]
  have hC (z : PhaseSpace) (hz : z ∈ K) (hz0 : z ic = 0) : z ∈ V := by
    rcases hz with ⟨w,hw,rfl⟩ | hz
    · let u := em.symm (bp (F w))
      have he : F (atC u 0) = F w := by
        rw [hFC]; exact (congrArg (fun z => atC z 0) (em.apply_symm_apply _)).trans (hCZ _ hz0)
      have hw' := F.injective he
      have hb : ‖u‖ ≤ (n:ℝ) := by
        have hj := (bp_norm w).trans ((bnorm w).1 hw)
        rw [← hw',bpC] at hj
        exact hj
      change u ∈ W
      exact Or.inl (show ‖u‖ < (n:ℝ)+1 by linarith)
    · let w := e.symm (bp z)
      have hew : e w = bp z := e.apply_symm_apply _
      have hb : ‖e w‖ < (n:ℝ)+1 := by rw [hew]; linarith [(bp_norm z).trans ((bnorm z).1 hz)]
      have hh' : em w = bp z := (hm w (Or.inr hb)).trans hew
      change em.symm (bp z) ∈ W
      rw [← hh',em.symm_apply_apply]; exact Or.inr hb
  obtain ⟨ε,hε,hBε⟩ := compact_thin hK hV hC
  obtain ⟨D,hD,hDC,hDx⟩ := compactLift hh hc hp ε hε
  have hDK (z : PhaseSpace) (hz : z ∈ K) : D z = z := by
    rcases hBε z hz with h | h
    · exact hDx z (Or.inl (fun h' => sut h' h))
    · exact hDx z (Or.inr h)
  let G := F.trans D
  have H : IsSymp G := by
    change IsSymp ((D : PhaseSpace → PhaseSpace) ∘ F)
    exact symp_comp hD hF D.contDiff F.contDiff
  refine ⟨G,H,fun z => ?_,fun z hz => ?_⟩
  · change D (F (atC z 0)) = _
    rw [hFC,hDC,heq]
  · have hzB := (bnorm z).2 hz
    constructor
    · exact hDK _ (Or.inl (mem_image_of_mem _ hzB))
    · apply G.injective
      change G (G.symm z) = D (F (F.symm z))
      rw [G.apply_symm_apply,F.apply_symm_apply,hDK z (Or.inr hzB)]

lemma glue {F : ℕ → PhaseSpace ≃ₘ[ℝ] PhaseSpace}
    (hf : ∀ n, IsSymp (F n))
    (hfwd : ∀ (n : ℕ) z, ‖z‖ ≤ (n:ℝ) → F (n+1) z = F n z)
    (hbwd : ∀ (n : ℕ) z, ‖z‖ ≤ (n:ℝ) → (F (n+1)).symm z = (F n).symm z) :
    ∃ f : PhaseSpace ≃ₘ[ℝ] PhaseSpace, IsSymp f ∧
      ∀ (n : ℕ) z, ‖z‖ ≤ (n:ℝ) → f z = F n z := by
  classical
  have tail (G : ℕ → PhaseSpace → PhaseSpace)
      (hG : ∀ (n : ℕ) z, ‖z‖ ≤ (n:ℝ) → G (n+1) z = G n z) (n m : ℕ) (hnm : n ≤ m)
      (z : PhaseSpace) (hz : ‖z‖ ≤ (n:ℝ)) : G m z = G n z := by
    induction m,hnm using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (hG k z (hz.trans (by exact_mod_cast hk))).trans ih
  have hN (z : PhaseSpace) : ∃ n : ℕ, ‖z‖ < (n:ℝ) := exists_nat_gt _
  let N := fun z => (hN z).choose
  have hNb (z : PhaseSpace) : ‖z‖ < (N z:ℝ) := (hN z).choose_spec
  let f := fun z => F (N z) z
  let g := fun z => (F (N z)).symm z
  have aF (n : ℕ) (z : PhaseSpace) (hz : ‖z‖ ≤ (n:ℝ)) : f z = F n z := by
    rcases le_total n (N z) with h | h
    · exact tail (fun n => F n) hfwd n (N z) h z hz
    · exact (tail (fun n => F n) hfwd (N z) n h z (hNb z).le).symm
  have aG (n : ℕ) (z : PhaseSpace) (hz : ‖z‖ ≤ (n:ℝ)) : g z = (F n).symm z := by
    rcases le_total n (N z) with h | h
    · exact tail (fun n => (F n).symm) hbwd n (N z) h z hz
    · exact (tail (fun n => (F n).symm) hbwd (N z) n h z (hNb z).le).symm
  have hb (x y : PhaseSpace) : ∃ n : ℕ, ‖x‖ ≤ (n:ℝ) ∧ ‖y‖ ≤ (n:ℝ) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (max ‖x‖ ‖y‖)
    exact ⟨n,(le_max_left ..).trans hn.le,(le_max_right ..).trans hn.le⟩
  have gf (z : PhaseSpace) : g (f z) = z := by
    obtain ⟨n,hn,hm⟩ := hb z (f z)
    rw [aG n _ hm,aF n _ hn]; exact (F n).symm_apply_apply _
  have fg (z : PhaseSpace) : f (g z) = z := by
    obtain ⟨n,hn,hm⟩ := hb z (g z)
    rw [aF n _ hm,aG n _ hn]; exact (F n).apply_symm_apply _
  have ev (z : PhaseSpace) : ∀ᶠ w in 𝓝 z, ‖w‖ ≤ (N z:ℝ) :=
    (isOpen_lt continuous_norm continuous_const).eventually_mem (hNb z) |>.mono fun _ h => h.le
  have ef (z : PhaseSpace) : f =ᶠ[𝓝 z] (F (N z) : PhaseSpace → PhaseSpace) := (ev z).mono fun w hw => aF _ w hw
  have eg (z : PhaseSpace) : g =ᶠ[𝓝 z] ((F (N z)).symm : PhaseSpace → PhaseSpace) := (ev z).mono fun w hw => aG _ w hw
  have fs : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun z => (F (N z)).contDiff.contDiffAt.congr_of_eventuallyEq (ef z)
  have gs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun z => (F (N z)).symm.contDiff.contDiffAt.congr_of_eventuallyEq (eg z)
  refine ⟨⟨⟨f,g,gf,fg⟩,fs.contMDiff,gs.contMDiff⟩,?_,aF⟩
  intro z u v
  change symplecticForm (fderiv ℝ f z u) (fderiv ℝ f z v) = _
  rw [(ef z).fderiv_eq]; exact hf _ _ _ _

set_option maxHeartbeats 1200000 in
lemma positive {φ : Base → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hb : ∀ y q : ℝ, Bijective (fun x => φ (x,y,q)))
    (hp : ∀ x y q : ℝ, 0 < deriv (fun t => φ (t,y,q)) x) :
    ∃ Φ : PhaseSpace ≃ₘ[ℝ] PhaseSpace, IsSymp Φ ∧ ∀ z : Base, Φ (atC z 0) = atC (Bmap φ z) 0 := by
  obtain ⟨e,he,es,ei⟩ := mkBase hφ hb (fun x y q => (hp x y q).ne')
  have appr (n : ℕ) : ∃ h : Base → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧
      (∀ x y q : ℝ, 0 < deriv (fun t => t + h (t,y,q)) x) ∧
      ∀ z : Base, ‖z‖ < (n:ℝ)+1 ∨ ‖e z‖ < (n:ℝ)+1 → Bmap (fun w => w.1 + h w) z = e z := by
    let K := Metric.closedBall (0 : Base) ((n:ℝ)+1)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hc : IsCompact (K ∪ e.symm '' K) := hK.union (hK.image ei.continuous)
    obtain ⟨R,hR⟩ := (hc.image continuous_norm).bddAbove
    let S := max 1 R
    obtain ⟨h,hs,hcs,hp',ha⟩ := baseapprox φ hφ hp S (zero_lt_one.trans_le (le_max_left ..))
    refine ⟨h,hs,hcs,hp',fun z hz => ?_⟩
    have hz' : z ∈ K ∪ e.symm '' K := by
      rcases hz with hn | hn
      · exact Or.inl (by simpa [K,Metric.mem_closedBall] using hn.le)
      · exact Or.inr ⟨e z,by simpa [K,Metric.mem_closedBall] using hn.le,e.symm_apply_apply _⟩
    rw [congrFun he z]
    exact Prod.ext (ha z ((hR (mem_image_of_mem _ hz')).trans (le_max_right ..))) rfl
  choose h hs hc hp' ha using appr
  let ψ := fun (n : ℕ) (z : Base) => z.1 + h n z
  have ψs (n : ℕ) : ContDiff ℝ ∞ (ψ n) := contDiff_fst.add (hs n)
  have ex (n : ℕ) : ∃ g : Base ≃ Base, (g : Base → Base) = Bmap (ψ n) ∧ ContDiff ℝ ∞ g.symm := by
    obtain ⟨D,_,hD⟩ := globbound (hs n).continuous (hc n)
    have hb' (y q : ℝ) : Bijective (fun t => ψ n (t,y,q)) := by
      apply oneD ((ψs n).continuous.comp (show Continuous (fun t : ℝ => (t,y,q)) by fun_prop)) (strictMono_of_deriv_pos (fun x => hp' n x y q))
      refine ⟨D,fun t => ?_⟩
      simpa [ψ,add_sub_cancel_left] using hD (t,y,q)
    obtain ⟨g,hg,_,hi⟩ := mkBase (ψs n) hb' (fun x y q => (hp' n x y q).ne')
    exact ⟨g,hg,hi⟩
  choose g hg gi using ex
  let T (n : ℕ) := {F : PhaseSpace ≃ₘ[ℝ] PhaseSpace // IsSymp F ∧ ∀ z : Base, F (atC z 0) = atC (g n z) 0}
  have h0 : Nonempty (T 0) := by
    obtain ⟨F,hF,hFC,-⟩ := compactLift (hs 0) (hc 0) (hp' 0) 1 zero_lt_one
    refine ⟨⟨F,hF,fun z => ?_⟩⟩
    rw [hFC,congrFun (hg 0) z]
  have step (n : ℕ) (F : T n) : ∃ G : T (n+1), ∀ z : PhaseSpace, ‖z‖ ≤ (n:ℝ) →
      G.1 z = F.1 z ∧ G.1.symm z = F.1.symm z := by
    obtain ⟨d,ds,dp,hd⟩ := corr (g n) (g (n+1)) (hg n) (hg (n+1)) (ψs n) (ψs (n+1)) (gi n) (hp' n) (hp' (n+1))
    have dc : HasCompactSupport d := by
      apply ((hc n).union (hc (n+1))).of_isClosed_subset isClosed_closure
      apply closure_minimal ?_ (isClosed_closure.union isClosed_closure)
      intro z hz
      by_contra hn
      have h₁ : h n z = 0 := by by_contra hne; exact hn (Or.inl (subset_closure hne))
      have h₂ : h (n+1) z = 0 := by by_contra hne; exact hn (Or.inr (subset_closure hne))
      have H := hd z
      rw [congrFun (hg n) z,congrFun (hg (n+1)) z] at H
      have hm : Bmap (ψ n) z = z := Prod.ext (by change z.1+h n z=z.1; rw [h₁,add_zero]) rfl
      have hn' : Bmap (ψ (n+1)) z = z := Prod.ext (by change z.1+h (n+1) z=z.1; rw [h₂,add_zero]) rfl
      rw [hm,hn'] at H
      have hh := congrArg Prod.fst H
      change z.1+d z=z.1 at hh
      exact hz (by linarith)
    have eqn (z : Base) (hz : ‖z‖ < (n:ℝ)+1 ∨ ‖e z‖ < (n:ℝ)+1) : g n z = e z :=
      (congrFun (hg n) z).trans (ha n z hz)
    have eqs (z : Base) (hz : ‖z‖ < (n:ℝ)+1 ∨ ‖e z‖ < (n:ℝ)+1) : g (n+1) z = e z := by
      refine (congrFun (hg (n+1)) z).trans (ha (n+1) z ?_)
      push_cast
      rcases hz with hh | hh
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    obtain ⟨G,hG,hGC,hGZ⟩ := stepLift ds dc dp es (gi n) hd n eqn eqs F.1 F.2.1 F.2.2
    exact ⟨⟨G,hG,hGC⟩,hGZ⟩
  let Z : ∀ n, T n := Nat.rec (Classical.choice h0) (fun n F => (step n F).choose)
  have hZ (n : ℕ) (z : PhaseSpace) (hz : ‖z‖ ≤ (n:ℝ)) :
      (Z (n+1)).1 z = (Z n).1 z ∧ (Z (n+1)).1.symm z = (Z n).1.symm z := (step n (Z n)).choose_spec z hz
  obtain ⟨F,hF,hFZ⟩ := glue (F := fun n => (Z n).1) (fun n => (Z n).2.1)
    (fun n z hz => (hZ n z hz).1) (fun n z hz => (hZ n z hz).2)
  refine ⟨F,hF,fun z => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max ‖atC z 0‖ ‖z‖)
  rw [hFZ n _ ((le_max_left ..).trans hn.le),(Z n).2.2,congrFun (hg n) z,
    ha n z (Or.inl (by linarith [(le_max_right ‖atC z 0‖ ‖z‖).trans hn.le])),congrFun he z]

noncomputable def reflL : PhaseSpace →L[ℝ] PhaseSpace :=
  ContinuousLinearMap.pi fun i => if i = ia ∨ i = ic then -(ContinuousLinearMap.proj i) else ContinuousLinearMap.proj i
lemma refl_inv (z : PhaseSpace) : reflL (reflL z) = z := by
  ext i
  by_cases h : i = ia ∨ i = ic <;> simp [reflL,h]
noncomputable def reflD : PhaseSpace ≃ₘ[ℝ] PhaseSpace :=
  ⟨⟨reflL,reflL,refl_inv,refl_inv⟩,reflL.contDiff.contMDiff,reflL.contDiff.contMDiff⟩
lemma refl_symp : IsSymp reflD := by
  intro z u v
  change symplecticForm (fderiv ℝ reflL z u) (fderiv ℝ reflL z v) = _
  rw [ContinuousLinearMap.fderiv,formcoord,formcoord]
  simp [reflL]
lemma refl_C (z : Base) : reflD (atC z 0) = atC (-z.1,z.2) 0 := by
  change reflL (atC z 0) = _
  apply coord_eq <;> simp [reflL]

end OMAExt

open OMAExt

theorem OMA.solution : type_of% @OMA.S_mo_265477.main := by
  intro φ hφ hG
  have hb (y q : ℝ) : Bijective (fun x => φ (x,y,q)) := by
    obtain ⟨G,h⟩ := hG y q
    rw [← funext h]
    exact G.bijective
  rcases deq hφ hG with hp | hn
  · obtain ⟨F,hF,hFC⟩ := positive hφ hb hp
    exact ⟨F,hF,fun x y q => hFC (x,y,q)⟩
  · let ψ : Base → ℝ := fun z => -φ z
    have hψ : ContDiff ℝ ∞ ψ := hφ.neg
    have negB : Bijective (fun x : ℝ => -x) := ⟨neg_injective,fun z => ⟨-z,neg_neg z⟩⟩
    have hb' (y q : ℝ) : Bijective (fun x => ψ (x,y,q)) := negB.comp (hb y q)
    have hp (x y q : ℝ) : 0 < deriv (fun t => ψ (t,y,q)) x := by
      have H : HasDerivAt (fun t => ψ (t,y,q)) (-(deriv (fun t => φ (t,y,q)) x)) x := by
        rw [(deriv_B hφ x y q).deriv]
        exact (deriv_B hφ x y q).neg
      rw [H.deriv]
      exact neg_pos.mpr (hn x y q)
    obtain ⟨F,hF,hFC⟩ := positive hψ hb' hp
    refine ⟨F.trans reflD,?_,fun x y q => ?_⟩
    · change IsSymp ((reflD : PhaseSpace → PhaseSpace) ∘ F)
      exact symp_comp refl_symp hF reflD.contDiff F.contDiff
    · change reflD (F (atC (x,y,q) 0)) = atC (φ (x,y,q),y,q) 0
      rw [hFC,refl_C]
      simp [Bmap,ψ]
