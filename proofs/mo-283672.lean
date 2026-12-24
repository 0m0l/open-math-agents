import OMAStatements.S_mo_283672
import Mathlib

namespace OMA_H_C
open Topology
open OMA.S_mo_283672.Silva
open scoped BoundedContinuousFunction Distributions ContDiff RealInnerProductSpace
noncomputable section

variable {n : ℕ} {O : Set (E n)}

def jetMap (m : ℕ) (x y : E n) : H O →ₗ[ℂ] Jet n m where
  toFun f := liftJet m f x y
  map_add' f g := by
    funext i
    have hf : ContDiff ℝ ∞ (f : E n → ℂ) := f.property.1
    have hg : ContDiff ℝ ∞ (g : E n → ℂ) := g.property.1
    change Real.exp ⟪x, y⟫ • iteratedFDeriv ℝ i.val ((f : E n → ℂ) + (g : E n → ℂ)) x = _
    simp only [liftJet, Pi.add_apply, iteratedFDeriv_add_apply
      (contDiff_infty.mp hf i.val).contDiffAt (contDiff_infty.mp hg i.val).contDiffAt, smul_add]
  map_smul' c f := by
    funext i
    have hf : ContDiff ℝ ∞ (f : E n → ℂ) := f.property.1
    change Real.exp ⟪x, y⟫ • iteratedFDeriv ℝ i.val (c • (f : E n → ℂ)) x =
      c • (Real.exp ⟪x, y⟫ • iteratedFDeriv ℝ i.val (f : E n → ℂ) x)
    rw [iteratedFDeriv_const_smul_apply (contDiff_infty.mp hf i.val).contDiffAt, smul_comm]

def sec (K : Body O) (m : ℕ) (f : Test n) :
    (OnePoint (E n) × K.carrier) →ᵇ Jet n m :=
  BoundedContinuousFunction.mkOfCompact ⟨fun p => p.1.elim 0 (fun x => liftJet m f x p.2), by
    let g : (OnePoint (E n) × K.carrier) → Jet n m :=
      fun p => p.1.elim 0 (fun x => liftJet m f x p.2)
    change Continuous g
    rw [continuous_iff_continuousAt]
    rintro ⟨p,y⟩
    induction p using OnePoint.rec with
    | infty =>
      have ho : IsOpen (((↑) : E n → OnePoint (E n)) '' tsupport (⇑f))ᶜ :=
        OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_closure, f.hasCompactSupport⟩
      have hn : Prod.fst ⁻¹' (((↑) : E n → OnePoint (E n)) '' tsupport (⇑f))ᶜ ∈
          nhds ((OnePoint.infty : OnePoint (E n)), y) :=
        (ho.preimage continuous_fst).mem_nhds OnePoint.infty_notMem_image_coe
      have he : g =ᶠ[nhds ((OnePoint.infty : OnePoint (E n)), y)] (fun _ => 0) := by
        filter_upwards [hn] with q hq
        rcases q with ⟨q,z⟩
        induction q using OnePoint.rec with
        | infty => rfl
        | coe x =>
          have hx : x ∉ tsupport (⇑f) := fun hx => hq ⟨x,hx,rfl⟩
          funext i
          have hz : iteratedFDeriv ℝ i.val (⇑f) x = 0 := by
            by_contra h
            exact hx (support_iteratedFDeriv_subset i.val h)
          change Real.exp ⟪x, (z : E n)⟫ • iteratedFDeriv ℝ i.val (⇑f) x = 0
          rw [hz, smul_zero]
      exact continuousAt_const.congr he.symm
    | coe x =>
      let e : E n × K.carrier → OnePoint (E n) × K.carrier := fun p => (p.1,p.2)
      have he : IsOpenEmbedding e := OnePoint.isOpenEmbedding_coe.prodMap IsOpenEmbedding.id
      apply (he.continuousAt_iff (x := (x,y))).mp
      apply Continuous.continuousAt
      apply continuous_pi
      intro i
      change Continuous (fun p : E n × K.carrier =>
        Real.exp ⟪p.1, (p.2 : E n)⟫ • iteratedFDeriv ℝ i.val (⇑f) p.1)
      exact (Real.continuous_exp.comp (continuous_fst.inner
        (continuous_subtype_val.comp continuous_snd))).smul
        (((contDiff_infty.mp f.contDiff i.val).continuous_iteratedFDeriv').comp continuous_fst)⟩

def intoH : Test n →ₗ[ℂ] H O where
  toFun f := ⟨f, f.contDiff, fun K m => ⟨‖sec K m f‖, fun x y =>
    BoundedContinuousFunction.norm_coe_le_norm (sec K m f) (x,y)⟩⟩
  map_add' f g := by apply Subtype.ext; rfl
  map_smul' c f := by apply Subtype.ext; rfl

def intoSec (K : Body O) (m : ℕ) : Test n →ₗ[ℂ]
    ((OnePoint (E n) × K.carrier) →ᵇ Jet n m) where
  toFun := sec K m
  map_add' f g := by
    ext ⟨p,y⟩ : 1
    induction p using OnePoint.rec with
    | infty => change (0 : Jet n m) = 0 + 0; simp
    | coe x =>
      let j := jetMap (O := O) m x (y : E n)
      change j (intoH (f + g)) = j (intoH f) + j (intoH g)
      rw [map_add, map_add]
  map_smul' c f := by
    ext ⟨p,y⟩ : 1
    induction p using OnePoint.rec with
    | infty => change (0 : Jet n m) = (RingHom.id ℂ c) • 0; exact (show c • (0 : Jet n m) = 0 from smul_zero (A := Jet n m) c).symm
    | coe x =>
      let j := jetMap (O := O) m x (y : E n)
      change j (intoH (c • f)) = c • j (intoH f)
      rw [map_smul, map_smul]

theorem extend {A V : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup V] [Module ℂ V] (j : A →ₗ[ℂ] V) (t : A →ₗ[ℂ] ℂ)
    (p : Seminorm ℂ V) (h : ∀ a, ‖t a‖ ≤ p (j a)) :
    ∃ l : V →ₗ[ℂ] ℂ, (∀ a, l (j a) = t a) ∧ ∀ v, ‖l v‖ ≤ p v := by
  have hk : LinearMap.ker j ≤ LinearMap.ker t := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    have hh := h a
    rw [ha, map_zero] at hh
    exact norm_le_zero_iff.mp hh
  let d := ((LinearMap.ker j).liftQ t hk).comp j.quotKerEquivRange.symm.toLinearMap
  have hd (a : A) (ha : j a ∈ LinearMap.range j) : d ⟨j a, ha⟩ = t a := by
    simp [d]
  obtain ⟨l, hl, hb⟩ := Module.Dual.exists_extension_of_le_seminorm (LinearMap.range j) d
    (p := p) (by
      rintro ⟨v, hv⟩
      obtain ⟨a, rfl⟩ := hv
      exact (hd a (LinearMap.mem_range_self j a)) ▸ h a)
  exact ⟨l, fun a => (hl ⟨j a, ⟨a,rfl⟩⟩).trans (hd a _), hb⟩

def evalNorm (K : Body O) (m : ℕ) (z : E n × K.carrier) : Seminorm ℂ (H O) :=
  (normSeminorm ℂ (Jet n m)).comp (jetMap m z.1 z.2)

def jetNorm (K : Body O) (m : ℕ) : Seminorm ℂ (H O) :=
  ⨆ z, evalNorm K m z

theorem jetNorm_spec (K : Body O) (m : ℕ) (f : H O) (B : ℝ) (hB : 0 ≤ B) :
    jetNorm K m f ≤ B ↔ Bound K m f B := by
  have hb : ∀ g : H O, BddAbove (Set.range fun z => evalNorm K m z g) := by
    intro g
    obtain ⟨b, hb⟩ := g.property.2 K m
    exact ⟨b, by rintro _ ⟨⟨x,y⟩,rfl⟩; exact hb x y⟩
  unfold jetNorm
  rw [Seminorm.coe_iSup_eq (Seminorm.bddAbove_range_iff.mpr hb), iSup_apply]
  constructor
  · intro h x y
    exact (le_ciSup (hb f) (x,y)).trans h
  · intro h
    exact Real.iSup_le (fun z => h z.1 z.2) hB

end
end OMA_H_C

open OMA_H_C OMA.S_mo_283672.Silva
open scoped BoundedContinuousFunction Distributions ContDiff RealInnerProductSpace

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_283672.main := by
  intro n O ho hc T
  constructor
  · rintro ⟨F, hF, K, m, C, hC, h⟩
    have ht (f : Test n) : F (intoH f) = T f := by
      obtain ⟨hf, hh⟩ := hF f
      exact hh
    let j := intoSec K m
    let V := (OnePoint (E n) × K.carrier) →ᵇ Jet n m
    let c : NNReal := ⟨C, hC⟩
    obtain ⟨l, hl, hb⟩ := extend (V := V) j T.toLinearMap
      (c • normSeminorm ℂ V) (by
        intro f
        change ‖T f‖ ≤ C * ‖j f‖
        rw [← ht f]
        exact h (intoH f) ‖j f‖ (norm_nonneg (j f)) fun x y =>
          BoundedContinuousFunction.norm_coe_le_norm (j f) (x,y))
    have hb' : ∀ v, ‖l v‖ ≤ C * ‖v‖ := hb
    let lc : V →L[ℂ] ℂ := l.mkContinuous C hb'
    exact ⟨K, m, lc, fun f => ⟨j f, fun _ => rfl, fun _ _ => rfl, hl f⟩⟩
  · rintro ⟨K, m, L, hL⟩
    let V := (OnePoint (E n) × K.carrier) →ᵇ Jet n m
    let l : V →L[ℂ] ℂ := L
    obtain ⟨C, hC, hCb⟩ := ContinuousLinearMap.bound (𝕜 := ℂ) (𝕜₂ := ℂ) (E := V) (F := ℂ) l
    have hmatch (f : Test n) : L (sec K m f) = T f := by
      obtain ⟨s, hi, hx, hs⟩ := hL f
      have he : sec K m f = s := by
        ext ⟨p,y⟩ : 1
        induction p using OnePoint.rec with
        | infty => exact (hi y).symm
        | coe x => exact (hx x y).symm
      rw [he, hs]
    let c : NNReal := ⟨C, hC.le⟩
    obtain ⟨F, hF, hb⟩ := extend (intoH (O := O)) T.toLinearMap
      (c • jetNorm K m) (by
        intro f
        change ‖T f‖ ≤ C * jetNorm K m (intoH f)
        rw [← hmatch f]
        change ‖l (sec K m f)‖ ≤ C * jetNorm K m (intoH f)
        apply (hCb (sec K m f)).trans
        apply mul_le_mul_of_nonneg_left _ hC.le
        have hn : 0 ≤ jetNorm K m (intoH f) := apply_nonneg (jetNorm K m) (intoH f)
        apply (BoundedContinuousFunction.norm_le (f := sec K m f) hn).mpr
        rintro ⟨p,y⟩
        induction p using OnePoint.rec with
        | infty => exact ((norm_zero (E := Jet n m)).trans_le hn)
        | coe x =>
          exact (jetNorm_spec K m _ _ hn).mp le_rfl x y)
    refine ⟨F, fun f => ⟨(intoH (O := O) f).property, hF f⟩, K, m, C, hC.le, ?_⟩
    intro f B hB hh
    have hf := hb f
    change ‖F f‖ ≤ C * jetNorm K m f at hf
    exact hf.trans (mul_le_mul_of_nonneg_left ((jetNorm_spec K m f B hB).mpr hh) hC.le)
