import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.Analysis.LocallyConvex.Separation

-- Reduction Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1 of step Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2
-- Credit: @Stratkoss

/-!
# Reduction `Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1` by strictly positive pinned self-stress

Credit: `@Stratkoss`

A contact descent preserves the separation, diameter, pins, and near-degree
bound. Stiemke's alternative then gives a strictly positive pinned self-stress.
The rim case covers representatives with no truss bars. The remaining
hypothesis uses the equivalent formulation without a short-arc witness,
which the existing geometric lemma supplies on a diameter minimizer.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  ∀ A : Finset ℝ², A.card = n → let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
  D < Real.sqrt (2 * Real.sqrt 3 / Real.pi * n) →
  (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∈ V) →
  (∃ ω lam : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1) ∧
    (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D) ∧
    (∑ p ∈ A, ∑ q ∈ A, lam p q = 1) ∧
    (∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))) →
  (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
  ∃ B : Finset ℝ², B.card = n ∧ (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
  let t := Real.sqrt 3; let D0 := Real.sqrt (2*t/Real.pi*n)
  let K := (Real.pi/t*D0+Real.pi/3)/(Real.pi/18-t/12)
  ∀ A : Finset ℝ², A.card=n →let D := diam (A : Set ℝ²)
  let V := A.filter (fun p => ∃ q∈A, dist p q = D)
  let I := A.filter (fun p => p∉V ∧ ∃ q∈A, dist p q = 1)
  (∀ p∈A, ∀ q∈A, p ≠ q →1 ≤ dist p q)→D0-2/t ≤ D →D < D0→
  (n-K ≤ ((A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2/t)).card)).card : ℝ))→
  ((V.card : ℝ) ≤ K)→
  (∀ w : ℝ² →ℝ², (∀ p∈V, w p = 0)→
    (∀ p∈A, ∀ q∈A, dist p q = 1 →⟪p-q, w p-w q⟫_ℝ = 0)→
    ∀ p∈A, ∀ q∈A, dist p q = 1 →w p = w q)→
  (∃ ω lam : ℝ² →ℝ² →ℝ, (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
    (∀ p∈A, ∀ q∈A, ω p q ≠ 0 →dist p q = 1) ∧
    (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
    (∀ p∈A, ∀ q∈A, lam p q ≠ 0 →dist p q = D) ∧
    (∑ p∈A, ∑ q∈A, lam p q = 1) ∧
    (∀ p∈A, ∑ q∈A, ω p q • (p-q) = ∑ q∈A, lam p q • (p-q)))→
  (4*I.card+2 ≤ ((A ×ˢ A).filter fun z => dist z.1 z.2=1 ∧ (z.1∉V ∨ z.2∉V)).card)→
  (∃ p∈A, p∉V ∧ ∃ q∈A, ∃ r∈A, dist p q = 1 ∧ dist p r = 1 ∧
    (p-q) 0*(p-r) 1-(p-q) 1*(p-r) 0 ≠ 0)→
  (∃ s : ℝ² →ℝ² →ℝ, (∀ p q, 0 ≤ s p q ∧ s p q=s q p) ∧
    (∀ p∈A, ∀ q∈A, s p q ≠ 0 →dist p q=1 ∧ (p∉V ∨ q∉V)) ∧
    (∀ p∈A, ∀ q∈A, dist p q=1→p∉V∨q∉V→0<s p q) ∧
    ∀ p∈A, p∉V →∑ q∈A, s p q • (p-q)=0)→
  (¬ ∃ p∈A, ∃ q∈A, ∃ r∈A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)→
  ∃ B : Finset ℝ², B.card=n ∧ (∀ p∈B, ∀ q∈B, p ≠ q →1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

lemma gordan {X ι : Type*} [AddCommGroup X] [Module ℝ X] [Fintype ι]
    (R : X →ₗ[ℝ] (ι → ℝ)) :
    (∃ v, ∀ i, 0 < R v i) ∨
    ∃ s : ι → ℝ, (∀ i, 0 ≤ s i) ∧ (∃ i, 0 < s i) ∧
      ∀ v, ∑ i, s i * R v i = 0 := by
  classical
  by_cases h : ∃ v, ∀ i, 0 < R v i
  · exact Or.inl h
  right
  let S : Set (ι → ℝ) := ⋂ i, (fun v => v i) ⁻¹' Set.Ioi 0
  have hs : ∀ v : ι → ℝ, v ∈ S ↔ ∀ i, 0 < v i := by
    intro v
    simp [S]
  have hopen : IsOpen S := isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)
  have hc : Convex ℝ S := convex_iInter fun i =>
    (convex_Ioi (𝕜 := ℝ) (0 : ℝ)).is_linear_preimage
      (LinearMap.isLinear (LinearMap.proj i))
  have hd : Disjoint S (R.range : Set (ι → ℝ)) := Set.disjoint_left.mpr
    (fun _ hx ⟨v,hv⟩ => h ⟨v, hv.symm ▸ (hs _).mp hx⟩)
  obtain ⟨f,u,hf,hu⟩ := geometric_hahn_banach_open hc hopen R.range.convex hd
  have hu0 : u ≤ 0 := by simpa using hu 0 R.range.zero_mem
  have hneg (v : ι → ℝ) (hv : ∀ i, 0 < v i) : f v < 0 :=
    (hf v ((hs v).mpr hv)).trans_le hu0
  have hzero (v : X) : f (R v) = 0 := by
    by_contra hn
    have hh := hu (R (((u-1) / f (R v)) • v)) (LinearMap.mem_range_self _ _)
    rw [map_smul, map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hh
    linarith
  let unit (i : ι) : ι → ℝ := Pi.single i 1
  let s (i : ι) := -f (unit i)
  have hrepr (v : ι → ℝ) : -f v = ∑ i, s i * v i := by
    have he : (∑ i, v i • unit i) = v := by
      convert Finset.univ_sum_single v using 1
      apply Finset.sum_congr rfl
      intro i _
      ext j
      by_cases hj : j = i
      · subst j; simp [unit]
      · simp [unit,Pi.single_eq_of_ne hj]
    calc
      _ = -f (∑ i, v i • unit i) := by rw [he]
      _ = _ := by
        rw [map_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul]
        dsimp [s]
        ring
  have hnn (i : ι) : 0 ≤ s i := by
    by_contra! hi
    have hone := hneg (fun _ => 1) (fun _ => zero_lt_one)
    let t := f (unit i) / (-2 * f (fun _ => 1))
    have ht : 0 < t := div_pos (by dsimp [s] at hi; linarith) (by linarith)
    have hpos : ∀ j, 0 < (unit i + t • (fun _ : ι => (1 : ℝ))) j := by
      intro j
      have hh : 0 ≤ unit i j := by
        by_cases hj : j = i
        · subst j; simp [unit]
        · simp [unit,Pi.single_eq_of_ne hj]
      simpa using add_pos_of_nonneg_of_pos hh ht
    have hc := hneg _ hpos
    rw [map_add,map_smul,smul_eq_mul] at hc
    have ht' : t * (-2 * f (fun _ => 1)) = f (unit i) :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  refine ⟨s,hnn,?_,?_⟩
  · by_contra! hz
    have hone := hneg (fun _ => 1) (fun _ => zero_lt_one)
    have hw := hrepr (fun _ => 1)
    have he : ∑ i, s i * (1 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [le_antisymm (hz i) (hnn i),zero_mul]
    rw [he] at hw
    linarith
  · intro v
    rw [← hrepr, hzero, neg_zero]

lemma stiemke {X ι : Type*} [AddCommGroup X] [Module ℝ X] [Fintype ι]
    (R : X →ₗ[ℝ] (ι → ℝ))
    (h : ∀ v, (∀ i, 0 ≤ R v i) → R v = 0) :
    ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ ∀ v, ∑ i, s i * R v i = 0 := by
  classical
  let S := R.range.dualAnnihilator
  let unit (i : ι) : ι → ℝ := Pi.single i 1
  let L : S →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun f i => f.val (unit i)
      map_add' := by intro f g; rfl
      map_smul' := by intro c f; rfl }
  have repr (f : Module.Dual ℝ (ι → ℝ)) (v : ι → ℝ) :
      f v = ∑ i, f (unit i) * v i := by
    have hu : (∑ i, v i • unit i) = v := by
      convert Finset.univ_sum_single v using 1
      apply Finset.sum_congr rfl
      intro i _
      ext j
      by_cases hj : j = i
      · subst j; simp [unit]
      · simp [unit,Pi.single_eq_of_ne hj]
    rw [← hu] at ⊢
    conv_lhs => rw [map_sum]
    rw [hu]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
  rcases gordan (X := ↥S) (ι := ι) L with ⟨f,hf⟩ | ⟨z,hz,⟨i,hi⟩,hwork⟩
  · exact ⟨L f,hf,fun v => (repr f.val (R v)).symm.trans
      ((Submodule.mem_dualAnnihilator f.val).mp f.property _ (LinearMap.mem_range_self _ _))⟩
  · have hzR : z ∈ R.range := by
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff R.range z).mp
      intro f hf
      rw [repr]
      simpa [L,mul_comm] using hwork ⟨f,hf⟩
    obtain ⟨v,hv⟩ := hzR
    have hn := h v (by rwa [hv])
    rw [hv] at hn
    simp [hn] at hi


lemma positive_pinned_stress (A V : Finset ℝ²)
    (hstable : ∀ w : ℝ² → ℝ², (∀ p ∈ V, w p = 0) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p-q,w p-w q⟫_ℝ) →
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q) :
    ∃ s : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ s p q ∧ s p q = s q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0 → dist p q = 1 ∧ (p ∉ V ∨ q ∉ V)) ∧
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∉ V ∨ q ∉ V → 0 < s p q) ∧
      ∀ p ∈ A, p ∉ V → ∑ q ∈ A, s p q • (p - q) = 0 := by
  classical
  let E := (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V))
  let v (w : ℝ² → ℝ²) (p : ℝ²) := if p ∈ V then 0 else w p
  let R : (ℝ² → ℝ²) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun w e => ⟪e.1.1-e.1.2,v w e.1.1-v w e.1.2⟫_ℝ
      map_add' := by
        intro a b
        have hh (p : ℝ²) : v (a+b) p = v a p+v b p := by by_cases hp : p ∈ V <;> simp [v,hp]
        funext e
        simp only [Pi.add_apply,hh]
        rw [show v a e.1.1 + v b e.1.1 - (v a e.1.2 + v b e.1.2) =
          (v a e.1.1-v a e.1.2)+(v b e.1.1-v b e.1.2) by abel,inner_add_right]
      map_smul' := by
        intro a b
        have hh (p : ℝ²) : v (a • b) p = a • v b p := by by_cases hp : p ∈ V <;> simp [v,hp]
        funext e
        simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,hh]
        rw [← smul_sub,inner_smul_right] }
  obtain ⟨s0,hs0,hwork⟩ := stiemke R (by
    intro w hw
    funext e
    have hv (p : ℝ²) (hp : p ∈ V) : v w p = 0 := by simp [v,hp]
    have hn (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) (hu : dist p q = 1) :
        0 ≤ ⟪p-q,v w p-v w q⟫_ℝ := by
      by_cases hh : p ∉ V ∨ q ∉ V
      · exact hw ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hu,hh⟩⟩
      · push Not at hh
        simp [hv p hh.1,hv q hh.2]
    obtain ⟨hm,hu,_⟩ := Finset.mem_filter.mp e.property
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hm
    change ⟪e.val.1-e.val.2,v w e.val.1-v w e.val.2⟫_ℝ = 0
    rw [hstable (v w) hv hn _ hp _ hq hu,sub_self,inner_zero_right])
  let b (z : ℝ² × ℝ²) : ℝ := if h : z ∈ E then s0 ⟨z,h⟩ else 0
  let s (p q : ℝ²) := b (p,q) + b (q,p)
  have hbn (z : ℝ² × ℝ²) : 0 ≤ b z := by
    by_cases hz : z ∈ E <;> simp [b,hz,fun e => (hs0 e).le]
  have hbs (z : ℝ² × ℝ²) (h : b z ≠ 0) : z ∈ E := by
    by_contra hn
    simp [b,hn] at h
  have heSym (p q : ℝ²) (he : (q,p) ∈ E) : (p,q) ∈ E := by
    obtain ⟨hpq,hd,hv⟩ := Finset.mem_filter.mp he
    obtain ⟨hq,hp⟩ := Finset.mem_product.mp hpq
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,by simpa [dist_comm p q] using hd,hv.symm⟩
  refine ⟨s,fun p q => ⟨add_nonneg (hbn _) (hbn _),add_comm _ _⟩,?_,?_,?_⟩
  · intro p _ q _ hn
    have hh : (p,q) ∈ E := by
      by_cases h : b (p,q) = 0
      · exact heSym _ _ (hbs _ (by simpa [s,h] using hn))
      · exact hbs _ h
    exact (Finset.mem_filter.mp hh).2
  · intro p hp q hq hu hv
    have hm : (p,q) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hu,hv⟩
    exact add_pos_of_pos_of_nonneg (by simpa [b,hm] using hs0 ⟨(p,q),hm⟩) (hbn _)
  · intro p hp hpV
    let W := ∑ q ∈ A, s p q • (p-q)
    let w : ℝ² → ℝ² := fun x => if x = p then W else 0
    have hv (x : ℝ²) : v w x = w x := by
      by_cases hx : x ∈ V
      · have hn : x ≠ p := fun h => hpV (h ▸ hx)
        simp [v,hx,w,hn]
      · simp [v,hx]
    have hsum : ∑ a ∈ A, ∑ q ∈ A, b (a,q) * ⟪a-q,w a-w q⟫_ℝ = 0 := by
      let g (z : ℝ² × ℝ²) := b z * ⟪z.1-z.2,w z.1-w z.2⟫_ℝ
      have hh : ∑ e : E, g e.val = 0 := by
        simpa [g,b,R,hv] using hwork w
      rw [← Finset.sum_product']
      change ∑ z ∈ A ×ˢ A, g z = 0
      rw [← Finset.sum_filter_of_ne (p := fun z : ℝ² × ℝ² =>
        dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V))]
      · change ∑ z ∈ E, g z = 0
        rw [← Finset.sum_attach]
        simpa only [Finset.univ_eq_attach] using hh
      · intro z hz hne
        have hmem : z ∈ E := hbs z (fun he => hne (by simp [g,he]))
        exact (Finset.mem_filter.mp hmem).2
    have hterm (a q : ℝ²) :
        b (a,q) * ⟪a-q,w a-w q⟫_ℝ =
          (if a = p then b (a,q) * ⟪p-q,W⟫_ℝ else 0) +
          (if q = p then b (a,q) * ⟪p-a,W⟫_ℝ else 0) := by
      by_cases ha : a = p <;> by_cases hq : q = p
      · subst a; subst q; simp [w]
      · subst a; simp [w,hq]
      · subst q
        simp only [w,ha,if_false,if_true,zero_sub,inner_neg_right,zero_add]
        rw [← inner_neg_left,neg_sub]
      · simp [w,ha,hq]
    have ht : ∑ a ∈ A, ∑ q ∈ A, b (a,q) * ⟪a-q,w a-w q⟫_ℝ =
        ∑ q ∈ A, s p q * ⟪p-q,W⟫_ℝ := by
      simp only [hterm,Finset.sum_add_distrib]
      have hrow : ∑ a ∈ A, ∑ q ∈ A, (if a = p then b (a,q) * ⟪p-q,W⟫_ℝ else 0) =
          ∑ q ∈ A, b (p,q) * ⟪p-q,W⟫_ℝ := by
        rw [Finset.sum_comm]
        simp [Finset.sum_ite_eq',hp]
      have hcol : ∑ a ∈ A, ∑ q ∈ A, (if q = p then b (a,q) * ⟪p-a,W⟫_ℝ else 0) =
          ∑ q ∈ A, b (q,p) * ⟪p-q,W⟫_ℝ := by simp [Finset.sum_ite_eq',hp]
      rw [hrow,hcol,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by dsimp [s]; ring
    have hz : ⟪W,W⟫_ℝ = 0 := by
      calc
        ⟪W,W⟫_ℝ = ∑ q ∈ A, s p q * ⟪p-q,W⟫_ℝ := by
          change ⟪∑ q ∈ A, s p q • (p-q), W⟫_ℝ = _
          simp [sum_inner,inner_smul_left]
        _ = 0 := ht.symm.trans hsum
    exact inner_self_eq_zero.mp hz


lemma unilateral_contact_breaking_step (B : Finset ℝ²) (hD_gt1 : 1 < diam (B : Set ℝ²))
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q)
    (htri : ¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (w : ℝ² → ℝ²)
    (hpin : ∀ p ∈ B, (∃ q ∈ B, dist p q = diam (B : Set ℝ²)) → w p = 0)
    (horth : ∀ p ∈ B, ∀ q ∈ B, dist p q = 1 → 0 ≤ ⟪p - q, w p - w q⟫_ℝ)
    (hmov : ∃ p0 ∈ B, ∃ q0 ∈ B, dist p0 q0 = 1 ∧ w p0 ≠ w q0) :
    ∃ B' : Finset ℝ²,
      B'.card = B.card ∧
      (∀ p ∈ B', ∀ q ∈ B', p ≠ q → 1 ≤ dist p q) ∧
      diam (B' : Set ℝ²) = diam (B : Set ℝ²) ∧
      B'.filter (fun p => ∃ q ∈ B', dist p q = diam (B' : Set ℝ²)) =
        B.filter (fun p => ∃ q ∈ B, dist p q = diam (B : Set ℝ²)) ∧
      ((B' ×ˢ B').filter (fun z => dist z.1 z.2 = 1)).card <
        ((B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)).card ∧
      (¬ ∃ p ∈ B', ∃ q ∈ B', ∃ r ∈ B', dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) ∧
      (B.filter (fun p => 6 ≤ ((B.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card ≤
        (B'.filter (fun p => 6 ≤ ((B'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card := by
  classical
  let D : ℝ := diam (B : Set ℝ²)
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  let f : ℝ → ℝ² → ℝ² := fun t p => p + t • w p
  have hcont_dist : ∀ p q : ℝ², Continuous (fun t : ℝ => dist (f t p) (f t q)) := by
    intro p q; dsimp only [f]; fun_prop
  have hev_gt1 : ∀ z ∈ (B ×ˢ B).filter (fun z => 1 < dist z.1 z.2),
      ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < dist (f t z.1) (f t z.2) := by
    intro z hz
    have h1 : 1 < dist (f 0 z.1) (f 0 z.2) := by simpa [f] using (Finset.mem_filter.mp hz).2
    exact nhdsWithin_le_nhds ((hcont_dist z.1 z.2).continuousAt.eventually (isOpen_Ioi.mem_nhds h1))
  have hev_ltD : ∀ z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 < D),
      ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t z.1) (f t z.2) < D := by
    intro z hz
    have h1 : dist (f 0 z.1) (f 0 z.2) < D := by simpa [f] using (Finset.mem_filter.mp hz).2
    exact nhdsWithin_le_nhds ((hcont_dist z.1 z.2).continuousAt.eventually (isOpen_Iio.mem_nhds h1))
  have hev_near : ∀ z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 < 2 / Real.sqrt 3),
      ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t z.1) (f t z.2) < 2 / Real.sqrt 3 := by
    intro z hz
    have h1 : dist (f 0 z.1) (f 0 z.2) < 2 / Real.sqrt 3 := by
      simpa [f] using (Finset.mem_filter.mp hz).2
    exact nhdsWithin_le_nhds ((hcont_dist z.1 z.2).continuousAt.eventually (isOpen_Iio.mem_nhds h1))
  have fin_ev : ∀ (S : Finset (ℝ² × ℝ²)) (P : ℝ² × ℝ² → ℝ → Prop),
      (∀ z ∈ S, ∀ᶠ t : ℝ in 𝓝[>] 0, P z t) → ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ S, P z t := by
    intro S P h
    induction S using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall fun _ _ hz => (Finset.notMem_empty _ hz).elim
    | insert a s _ ih =>
      have ha := h a (Finset.mem_insert_self a s)
      have hs := ih fun z hz => h z (Finset.mem_insert_of_mem hz)
      filter_upwards [ha, hs] with t hat hst z hz
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · exact hat
      · exact hst z hzs
  have hall1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ (B ×ˢ B).filter (fun z => 1 < dist z.1 z.2),
      1 < dist (f t z.1) (f t z.2) := fin_ev _ _ hev_gt1
  have hallD : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 < D),
      dist (f t z.1) (f t z.2) < D := fin_ev _ _ hev_ltD
  have hallN : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 < 2 / Real.sqrt 3),
      dist (f t z.1) (f t z.2) < 2 / Real.sqrt 3 := fin_ev _ _ hev_near
  have ht_pos_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 : ℝ) < t := self_mem_nhdsWithin
  have hcomb : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 < t ∧
      (∀ z ∈ (B ×ˢ B).filter (fun z => 1 < dist z.1 z.2), 1 < dist (f t z.1) (f t z.2)) ∧
      (∀ z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 < D), dist (f t z.1) (f t z.2) < D) ∧
      (∀ z ∈ (B ×ˢ B).filter (fun z => dist z.1 z.2 < 2 / Real.sqrt 3),
        dist (f t z.1) (f t z.2) < 2 / Real.sqrt 3) :=
    ht_pos_ev.and (hall1.and (hallD.and hallN))
  obtain ⟨t, ht_pos, hgt1, hltD, hnear⟩ := hcomb.exists
  let B' : Finset ℝ² := B.image (f t)
  have hunit_sq : ∀ p ∈ B, ∀ q ∈ B, dist p q = 1 →
      dist (f t p) (f t q) ^ 2 = 1 + 2 * t * ⟪p - q, w p - w q⟫_ℝ + t ^ 2 * ‖w p - w q‖ ^ 2 := by
    intro p hp q hq hpq
    have hdiff : f t p - f t q = (p - q) + t • (w p - w q) := by
      dsimp only [f]; rw [smul_sub]; abel
    rw [dist_eq_norm, hdiff, norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow, ← dist_eq_norm, hpq]
    ring
  have hsep_pair : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist (f t p) (f t q) := by
    intro p hp q hq hne
    have hle := hsep p hp q hq hne
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (hgt1 (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hlt⟩)).le
    · have hsq := hunit_sq p hp q hq heq.symm
      nlinarith [mul_nonneg ht_pos.le (horth p hp q hq heq.symm),
        sq_nonneg (t * ‖w p - w q‖), dist_nonneg (x := f t p) (y := f t q)]
  have hinj : Set.InjOn (f t) (B : Set ℝ²) := by
    intro p hp q hq heq
    by_contra hne
    have h1 := hsep_pair p hp q hq hne
    rw [heq, dist_self] at h1
    linarith
  have hcard : B'.card = B.card := Finset.card_image_of_injOn hinj
  have hsep' : ∀ p ∈ B', ∀ q ∈ B', p ≠ q → 1 ≤ dist p q := by
    intro p hp q hq hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    exact hsep_pair a ha b hb (fun hab => hne (by rw [hab]))
  have hfix_diam : ∀ p ∈ B, (∃ q ∈ B, dist p q = D) → f t p = p := by
    intro p hp hq
    dsimp only [f]
    rw [hpin p hp hq, smul_zero, add_zero]
  have hpair_diam_iff : ∀ p ∈ B, ∀ q ∈ B, dist (f t p) (f t q) = D ↔ dist p q = D := by
    intro p hp q hq
    constructor
    · intro heq
      have hle : dist p q ≤ D := dist_le_diam_of_mem B.finite_toSet.isBounded hp hq
      rcases lt_or_eq_of_le hle with hlt | hEq
      · exfalso
        have := hltD (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hlt⟩)
        linarith
      · exact hEq
    · intro heq
      rw [hfix_diam p hp ⟨q, hq, heq⟩, hfix_diam q hq ⟨p, hp, by rw [dist_comm]; exact heq⟩]
      exact heq
  have hpair_leD : ∀ p ∈ B, ∀ q ∈ B, dist (f t p) (f t q) ≤ D := by
    intro p hp q hq
    have hle : dist p q ≤ D := dist_le_diam_of_mem B.finite_toSet.isBounded hp hq
    rcases lt_or_eq_of_le hle with hlt | hEq
    · exact (hltD (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hlt⟩)).le
    · rw [(hpair_diam_iff p hp q hq).mpr hEq]
  have hex_diam : ∃ p ∈ B, ∃ q ∈ B, dist p q = D := by
    have hBne : B.Nonempty := by
      obtain ⟨p0, hp0, _⟩ := hmov; exact ⟨p0, hp0⟩
    have hprod_ne : (B ×ˢ B).Nonempty := hBne.product hBne
    obtain ⟨⟨p, q⟩, hpq_mem, hpq_max⟩ :=
      Finset.exists_max_image (B ×ˢ B) (fun z : ℝ² × ℝ² => dist z.1 z.2) hprod_ne
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq_mem
    have hle : dist p q ≤ D := dist_le_diam_of_mem B.finite_toSet.isBounded hp hq
    have hge : D ≤ dist p q :=
      Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
        hpq_max (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
    exact ⟨p, hp, q, hq, le_antisymm hle hge⟩
  have hdiam' : diam (B' : Set ℝ²) = D := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le hD_pos.le fun x hx y hy => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      exact hpair_leD p hp q hq
    · obtain ⟨p, hp, q, hq, hpq⟩ := hex_diam
      calc D = dist (f t p) (f t q) := ((hpair_diam_iff p hp q hq).mpr hpq).symm
        _ ≤ diam (B' : Set ℝ²) := dist_le_diam_of_mem B'.finite_toSet.isBounded
            (Finset.mem_image_of_mem _ hp) (Finset.mem_image_of_mem _ hq)
  have hVD_eq : B'.filter (fun p => ∃ q ∈ B', dist p q = diam (B' : Set ℝ²)) =
      B.filter (fun p => ∃ q ∈ B, dist p q = D) := by
    ext x
    simp only [Finset.mem_filter, hdiam']
    constructor
    · rintro ⟨hx', y, hy', hxy⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy'
      have hpq : dist p q = D := (hpair_diam_iff p hp q hq).mp hxy
      rw [hfix_diam p hp ⟨q, hq, hpq⟩]
      exact ⟨hp, q, hq, hpq⟩
    · rintro ⟨hx, q, hq, hxq⟩
      have hfx : f t x = x := hfix_diam x hx ⟨q, hq, hxq⟩
      have hfq : f t q = q := hfix_diam q hq ⟨x, hx, by rw [dist_comm]; exact hxq⟩
      refine ⟨hfx ▸ Finset.mem_image_of_mem _ hx, q, hfq ▸ Finset.mem_image_of_mem _ hq, hxq⟩
  have hunit_back : ∀ p ∈ B, ∀ q ∈ B, dist (f t p) (f t q) = 1 → dist p q = 1 ∧ w p = w q := by
    intro p hp q hq h1
    have hne : p ≠ q := by
      intro heq; rw [heq, dist_self] at h1; norm_num at h1
    have hge := hsep p hp q hq hne
    rcases lt_or_eq_of_le hge with hlt | heq
    · exfalso
      have := hgt1 (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hlt⟩)
      linarith
    · refine ⟨heq.symm, ?_⟩
      have hsq := hunit_sq p hp q hq heq.symm
      rw [h1] at hsq
      have hprod0 : t ^ 2 * ‖w p - w q‖ ^ 2 = 0 := by
        nlinarith [mul_nonneg ht_pos.le (horth p hp q hq heq.symm),
          mul_nonneg (sq_nonneg t) (sq_nonneg ‖w p - w q‖)]
      have hsq0 : ‖w p - w q‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hprod0).resolve_left (sq_pos_of_pos ht_pos).ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have hE1_lt : ((B' ×ˢ B').filter (fun z => dist z.1 z.2 = 1)).card <
      ((B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)).card := by
    let gmap : ℝ² × ℝ² → ℝ² × ℝ² := fun z => (f t z.1, f t z.2)
    let E1 := (B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)
    let E1' := (B' ×ˢ B').filter (fun z => dist z.1 z.2 = 1)
    let S := E1.filter (fun z => w z.1 = w z.2)
    have hE1'_sub : E1' ⊆ S.image gmap := by
      intro z hz
      obtain ⟨hz_prod, hz1⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz1_mem, hz2_mem⟩ := Finset.mem_product.mp hz_prod
      obtain ⟨p, hp, hp_eq⟩ := Finset.mem_image.mp hz1_mem
      obtain ⟨q, hq, hq_eq⟩ := Finset.mem_image.mp hz2_mem
      have hfpq : dist (f t p) (f t q) = 1 := by rw [hp_eq, hq_eq]; exact hz1
      obtain ⟨hpq1, hw_eq⟩ := hunit_back p hp q hq hfpq
      refine Finset.mem_image.mpr ⟨(p, q), ?_, Prod.ext hp_eq hq_eq⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq1⟩, hw_eq⟩
    have hS_ssub : S ⊂ E1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      obtain ⟨p0, hp0, q0, hq0, hpq0, hwne⟩ := hmov
      have hmemE1 : (p0, q0) ∈ E1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp0, hq0⟩, hpq0⟩
      rw [← heq] at hmemE1
      exact hwne (Finset.mem_filter.mp hmemE1).2
    calc E1'.card ≤ (S.image gmap).card := Finset.card_le_card hE1'_sub
      _ ≤ S.card := Finset.card_image_le
      _ < E1.card := Finset.card_lt_card hS_ssub
  have htri' : ¬ ∃ p ∈ B', ∃ q ∈ B', ∃ r ∈ B', dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1 := by
    rintro ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    exact htri ⟨p, hp, q, hq, r, hr, (hunit_back p hp q hq hxy).1,
      (hunit_back q hq r hr hyz).1, (hunit_back p hp r hr hxz).1⟩
  have hnear_card : (B.filter (fun p => 6 ≤ ((B.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card ≤
      (B'.filter (fun p => 6 ≤ ((B'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card := by
    let P := B.filter (fun p => 6 ≤ ((B.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)
    let P' := B'.filter (fun p => 6 ≤ ((B'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)
    have himg_sub : P.image (f t) ⊆ P' := by
      intro x hx
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hpB, hdeg6⟩ := Finset.mem_filter.mp hpP
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpB, ?_⟩
      let N := (B.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)
      let N' := (B'.erase (f t p)).filter (fun q => dist (f t p) q < 2 / Real.sqrt 3)
      have hN_sub : N.image (f t) ⊆ N' := by
        intro y hy
        obtain ⟨q, hqN, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hq_er, hlt⟩ := Finset.mem_filter.mp hqN
        obtain ⟨hqp_ne, hqB⟩ := Finset.mem_erase.mp hq_er
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨fun heq => hqp_ne (hinj hqB hpB heq), Finset.mem_image_of_mem _ hqB⟩, ?_⟩
        exact hnear (p, q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpB, hqB⟩, hlt⟩)
      have hinjN : Set.InjOn (f t) (N : Set ℝ²) := hinj.mono (by
        intro q hq; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2)
      calc 6 ≤ N.card := hdeg6
        _ = (N.image (f t)).card := (Finset.card_image_of_injOn hinjN).symm
        _ ≤ N'.card := Finset.card_le_card hN_sub
    have hinjP : Set.InjOn (f t) (P : Set ℝ²) := hinj.mono (by
      intro p hp; exact (Finset.mem_filter.mp hp).1)
    calc P.card = (P.image (f t)).card := (Finset.card_image_of_injOn hinjP).symm
      _ ≤ P'.card := Finset.card_le_card himg_sub
  exact ⟨B', hcard, hsep', hdiam', hVD_eq, hE1_lt, htri', hnear_card⟩

lemma exists_unilateral_representative (A : Finset ℝ²) (hD_gt1 : 1 < diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) :
    ∃ A' : Finset ℝ²,
      A'.card = A.card ∧
      (∀ p ∈ A', ∀ q ∈ A', p ≠ q → 1 ≤ dist p q) ∧
      diam (A' : Set ℝ²) = diam (A : Set ℝ²) ∧
      A'.filter (fun p => ∃ q ∈ A', dist p q = diam (A' : Set ℝ²)) =
        A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²)) ∧
      (¬ ∃ p ∈ A', ∃ q ∈ A', ∃ r ∈ A', dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) ∧
      (A.filter (fun p => 6 ≤ ((A.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card ≤
        (A'.filter (fun p => 6 ≤ ((A'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card ∧
      (∀ w : ℝ² → ℝ²,
        (∀ p ∈ A', (∃ q ∈ A', dist p q = diam (A' : Set ℝ²)) → w p = 0) →
        (∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → 0 ≤ ⟪p - q, w p - w q⟫_ℝ) →
        ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → w p = w q) := by
  classical
  suffices h : ∀ k : ℕ, ∀ B : Finset ℝ²,
      ((B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)).card = k →
      1 < diam (B : Set ℝ²) →
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) →
      (¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
      ∃ A' : Finset ℝ²,
        A'.card = B.card ∧
        (∀ p ∈ A', ∀ q ∈ A', p ≠ q → 1 ≤ dist p q) ∧
        diam (A' : Set ℝ²) = diam (B : Set ℝ²) ∧
        A'.filter (fun p => ∃ q ∈ A', dist p q = diam (A' : Set ℝ²)) =
          B.filter (fun p => ∃ q ∈ B, dist p q = diam (B : Set ℝ²)) ∧
        (¬ ∃ p ∈ A', ∃ q ∈ A', ∃ r ∈ A', dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) ∧
        (B.filter (fun p => 6 ≤ ((B.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card ≤
          (A'.filter (fun p => 6 ≤ ((A'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card ∧
        (∀ w : ℝ² → ℝ²,
          (∀ p ∈ A', (∃ q ∈ A', dist p q = diam (A' : Set ℝ²)) → w p = 0) →
          (∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → 0 ≤ ⟪p - q, w p - w q⟫_ℝ) →
          ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → w p = w q) by
    exact h _ A rfl hD_gt1 hsep htri
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B hk hBD hBsep hBtri
    by_cases hrigid : ∀ w : ℝ² → ℝ²,
        (∀ p ∈ B, (∃ q ∈ B, dist p q = diam (B : Set ℝ²)) → w p = 0) →
        (∀ p ∈ B, ∀ q ∈ B, dist p q = 1 → 0 ≤ ⟪p - q, w p - w q⟫_ℝ) →
        ∀ p ∈ B, ∀ q ∈ B, dist p q = 1 → w p = w q
    · exact ⟨B, rfl, hBsep, rfl, rfl, hBtri, le_rfl, hrigid⟩
    · push Not at hrigid
      obtain ⟨w, hpin, horth, p0, hp0, q0, hq0, hpq0, hwne⟩ := hrigid
      obtain ⟨B', hcard', hsep', hdiam', hVD', hlt', htri', hnear'⟩ :=
        unilateral_contact_breaking_step B hBD hBsep hBtri w hpin horth ⟨p0, hp0, q0, hq0, hpq0, hwne⟩
      rw [hk] at hlt'
      obtain ⟨A', hcardA, hsepA, hdiamA, hVDA, htriA, hnearA, hrigidA⟩ :=
        ih _ hlt' B' rfl (by rw [hdiam']; exact hBD) hsep' htri'
      exact ⟨A', hcardA.trans hcard', hsepA, hdiamA.trans hdiam', hVDA.trans hVD', htriA,
        le_trans hnear' hnearA, hrigidA⟩

lemma isostatic_velocity (A : Finset ℝ²)
    (hrigid : ∀ w : ℝ² → ℝ²,
      (∀ p ∈ A, (∃ q ∈ A, dist p q = diam (A : Set ℝ²)) → w p = 0) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, w p - w q⟫_ℝ = 0) →
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → w p = w q) :
    let V := A.filter (fun p => ∃ q ∈ A, dist p q = diam (A : Set ℝ²))
    let I := A.filter (fun p => p ∉ V ∧ ∃ q ∈ A, dist p q = 1)
    let EC := (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1 ∧ (z.1 ∉ V ∨ z.2 ∉ V))
    EC.card < 4 * I.card + 2 →
    ∃ w : ℝ² → ℝ², (∀ p ∈ V, w p = 0) ∧
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∉ V ∨ q ∉ V →
        ⟪p - q, w p - w q⟫_ℝ = 1 := by
  classical
  intro V I EC hcount
  let lex : ℝ² × ℝ² → Prop := fun z => z.1 0 < z.2 0 ∨ (z.1 0 = z.2 0 ∧ z.1 1 < z.2 1)
  let Epos := EC.filter lex
  let Eneg := EC.filter (fun z => ¬ lex z)
  have hrev (p q : ℝ²) (hne : p ≠ q) (h : ¬ lex (p,q)) : lex (q,p) := by
    dsimp only [lex] at h ⊢
    rcases lt_trichotomy (p 0) (q 0) with hlt | heq | hgt
    · exact (h (Or.inl hlt)).elim
    · refine Or.inr ⟨heq.symm, ?_⟩
      rcases lt_trichotomy (p 1) (q 1) with hlt | heq1 | hgt
      · exact (h (Or.inr ⟨heq,hlt⟩)).elim
      · exfalso; apply hne; ext i; fin_cases i
        · exact heq
        · exact heq1
      · exact hgt
    · exact Or.inl hgt
  have hswap (p q : ℝ²) (h : (p,q) ∈ EC) : (q,p) ∈ EC := by
    obtain ⟨hpq, hdist, hV⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq,hp⟩, ⟨by simpa only [dist_comm q p] using hdist, hV.symm⟩⟩
  have hne (p q : ℝ²) (h : (p,q) ∈ EC) : p ≠ q := by
    intro heq
    have hu := (Finset.mem_filter.mp h).2.1
    rw [heq, dist_self] at hu
    norm_num at hu
  have hpart : EC.card = Epos.card + Eneg.card := by
    have hd : Disjoint Epos Eneg := Finset.disjoint_left.mpr
      fun _ h₁ h₂ => (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2
    have hu : Epos ∪ Eneg = EC := by
      ext z
      by_cases hl : lex z <;> simp [Epos,Eneg,hl]
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hsym : Epos.card = Eneg.card := by
    refine Finset.card_bij (fun z _ => (z.2,z.1)) ?_ ?_ ?_
    · intro z hz
      obtain ⟨he,hl⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hswap _ _ he, ?_⟩
      dsimp only [lex] at hl ⊢
      intro hr
      rcases hl with h | ⟨h₁,h₂⟩ <;> rcases hr with h' | ⟨h₁',h₂'⟩ <;> linarith
    · intro x _ y _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro z hz
      obtain ⟨he,hl⟩ := Finset.mem_filter.mp hz
      exact ⟨(z.2,z.1), Finset.mem_filter.mpr ⟨hswap _ _ he, hrev _ _ (hne _ _ he) hl⟩, rfl⟩
  let extW : (I → ℝ²) → (ℝ² → ℝ²) := fun f x => if h : x ∈ I then f ⟨x, h⟩ else 0
  let R : (I → ℝ²) →ₗ[ℝ] (Epos → ℝ) :=
    { toFun := fun f e => ⟪e.1.1 - e.1.2, extW f e.1.1 - extW f e.1.2⟫_ℝ
      map_add' := fun f g => by
        ext e
        have h1 : ∀ x, extW (f + g) x = extW f x + extW g x := by
          intro x; dsimp only [extW]; split_ifs <;> simp
        simp only [Pi.add_apply, h1]
        rw [show extW f e.1.1 + extW g e.1.1 - (extW f e.1.2 + extW g e.1.2) =
          (extW f e.1.1 - extW f e.1.2) + (extW g e.1.1 - extW g e.1.2) by abel, inner_add_right]
      map_smul' := fun c f => by
        ext e
        have h1 : ∀ x, extW (c • f) x = c • extW f x := by
          intro x; dsimp only [extW]; split_ifs <;> simp
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, h1]
        rw [← smul_sub, inner_smul_right] }
  have hpin (f : I → ℝ²) (p : ℝ²) (hp : p ∈ V) : extW f p = 0 := by
    have hn : p ∉ I := fun hi => (Finset.mem_filter.mp hi).2.1 hp
    simp [extW,hn]
  have hrow (f : I → ℝ²) (b : ℝ) (hf : R f = fun _ => b) (p q : ℝ²)
      (he : (p,q) ∈ EC) : ⟪p-q, extW f p - extW f q⟫_ℝ = b := by
    by_cases hl : lex (p,q)
    · exact congrFun hf ⟨(p,q),Finset.mem_filter.mpr ⟨he,hl⟩⟩
    · have h := congrFun hf ⟨(q,p),Finset.mem_filter.mpr
          ⟨hswap _ _ he,hrev _ _ (hne _ _ he) hl⟩⟩
      change ⟪q-p, extW f q - extW f p⟫_ℝ = b at h
      rw [← neg_sub p q, ← neg_sub (extW f p) (extW f q), inner_neg_left, inner_neg_right, neg_neg] at h
      exact h
  have hinj : Function.Injective R := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hz (p : ℝ²) (hp : p ∈ A) (hv : ∃ q ∈ A, dist p q = diam (A : Set ℝ²)) :
        extW f p = 0 := hpin f p (Finset.mem_filter.mpr ⟨hp,hv⟩)
    have ho (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) (hu : dist p q = 1) :
        ⟪p-q, extW f p - extW f q⟫_ℝ = 0 := by
      by_cases hh : p ∉ V ∨ q ∉ V
      · exact hrow f 0 hf p q (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hu,hh⟩)
      · push Not at hh
        simp [hpin f p hh.1,hpin f q hh.2]
    funext x
    obtain ⟨hp,_,q,hq,hu⟩ := Finset.mem_filter.mp x.property
    obtain ⟨d,hd,hpath,hdD⟩ :=
      OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1.non_isolated_reaches_diam A hrigid x.val hp q hq hu
    have propagate (a b : ℝ²) (hab : Relation.ReflTransGen
        (fun p q => p ∈ A ∧ q ∈ A ∧ dist p q = 1) a b) : extW f a = extW f b := by
      induction hab with
      | refl => rfl
      | tail _ he ih => exact ih.trans (hrigid _ hz ho _ he.1 _ he.2.1 he.2.2)
    simpa [extW,x.property] using (propagate _ _ hpath).trans (hz d hd hdD)
  have hdom : Module.finrank ℝ (I → ℝ²) = 2 * I.card := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, finrank_euclideanSpace_fin]
    ring
  have hcod : Module.finrank ℝ (Epos → ℝ) = Epos.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [hdom,hcod] at hle
  have heq : Module.finrank ℝ (I → ℝ²) = Module.finrank ℝ (Epos → ℝ) := by
    rw [hdom,hcod]
    omega
  have hsurj : Function.Surjective R := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hinj).trans heq))
  obtain ⟨f,hf⟩ := hsurj (fun _ => 1)
  exact ⟨extW f,hpin f,fun p hp q hq hu hv =>
    hrow f 1 hf p q (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hu,hv⟩)⟩

lemma stress_off_pins_zero (A V : Finset ℝ²) (w : ℝ² → ℝ²)
    (ω : ℝ² → ℝ² → ℝ)
    (hω : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p)
    (hωs : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1)
    (heq : ∀ p ∈ A, p ∉ V → ∑ q ∈ A, ω p q • (p - q) = 0)
    (hpin : ∀ p ∈ V, w p = 0)
    (hw : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∉ V ∨ q ∉ V →
        0 < ⟪p - q, w p - w q⟫_ℝ) :
    ∀ p ∈ A, ∀ q ∈ A, (p ∉ V ∨ q ∉ V) → ω p q = 0 := by
  classical
  have work (p : ℝ²) (hp : p ∈ A) :
      ∑ q ∈ A, ω p q * ⟪p-q, w p⟫_ℝ = 0 := by
    by_cases hv : p ∈ V
    · simp [hpin p hv]
    · have h := congrArg (fun z : ℝ² => ⟪z,w p⟫_ℝ) (heq p hp hv)
      simpa only [sum_inner, inner_smul_left, RCLike.conj_to_real, inner_zero_left] using h
  have total : ∑ p ∈ A, ∑ q ∈ A, ω p q * ⟪p-q,w p-w q⟫_ℝ = 0 := by
    simp only [inner_sub_right,mul_sub,Finset.sum_sub_distrib]
    have h₁ : ∑ p ∈ A, ∑ q ∈ A, ω p q * ⟪p-q,w p⟫_ℝ = 0 := Finset.sum_eq_zero work
    have h₂ : ∑ p ∈ A, ∑ q ∈ A, ω p q * ⟪p-q,w q⟫_ℝ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro q hq
      calc
        _ = -(∑ p ∈ A, ω q p * ⟪q-p,w q⟫_ℝ) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro p _
          rw [(hω p q).2, ← neg_sub q p, inner_neg_left, mul_neg]
        _ = 0 := by rw [work q hq,neg_zero]
    rw [h₁,h₂,sub_zero]
  have nn (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) :
      0 ≤ ω p q * ⟪p-q,w p-w q⟫_ℝ := by
    by_cases hz : ω p q = 0
    · simp [hz]
    by_cases hh : p ∉ V ∨ q ∉ V
    · exact mul_nonneg (hω p q).1 (hw p hp q hq (hωs p hp q hq hz) hh).le
    · push Not at hh
      simp [hpin p hh.1,hpin q hh.2]
  intro p hp q hq hv
  by_contra hn
  have h₁ := Finset.single_le_sum (fun b hb => nn p hp b hb) hq
  have h₂ := Finset.single_le_sum (fun a ha => Finset.sum_nonneg fun b hb => nn a ha b hb) hp
  rw [total] at h₂
  have hpos := mul_pos (lt_of_le_of_ne (hω p q).1 (Ne.symm hn))
    (hw p hp q hq (hωs p hp q hq hn) hv)
  exact (not_lt_of_ge (h₁.trans h₂)) hpos


lemma noncollinear_contact : OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro A D V hrig p hp hpV q hq hpq
  by_contra hno
  push Not at hno
  let J : ℝ² := WithLp.toLp 2 ![-(p - q) 1, (p - q) 0]
  let w : ℝ² → ℝ² := fun x => if x = p then J else 0
  have hqp : q ≠ p := by
    intro h; rw [h, dist_self] at hpq; norm_num at hpq
  have hpin : ∀ x ∈ V, w x = 0 := by
    intro x hx
    have hxp : x ≠ p := fun h => hpV (h ▸ hx)
    simp [w, hxp]
  have hinnerJ : ∀ y : ℝ², ⟪p - y, J⟫_ℝ = (p - q) 0 * (p - y) 1 - (p - q) 1 * (p - y) 0 := by
    intro y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [J, dotProduct, Fin.sum_univ_two]; ring
  have horth : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → ⟪x - y, w x - w y⟫_ℝ = 0 := by
    intro x hx y hy hxy
    by_cases hxp : x = p
    · have hyp : y ≠ p := by
        intro h; rw [hxp, h, dist_self] at hxy; norm_num at hxy
      have hpy : dist p y = 1 := by rw [← hxp]; exact hxy
      simp only [w, hxp, hyp, if_true, if_false, sub_zero]
      rw [hinnerJ]; exact hno y hy hpy
    · by_cases hyp : y = p
      · have hpx : dist p x = 1 := by rw [← hyp, dist_comm]; exact hxy
        simp only [w, hxp, hyp, if_true, if_false, zero_sub]
        rw [inner_neg_right, ← inner_neg_left, neg_sub, hinnerJ]; exact hno x hx hpx
      · simp [w, hxp, hyp]
  have heq := hrig w hpin horth p hp q hq hpq
  simp only [w, if_true, hqp, if_false] at heq
  have h0 := congrArg (fun v : ℝ² => v 0) heq
  have h1 := congrArg (fun v : ℝ² => v 1) heq
  simp [J] at h0 h1
  apply hqp
  ext i; fin_cases i
  · change q 0 = p 0; linarith
  · change q 1 = p 1; linarith

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro h1 h2
  filter_upwards [eventually_ge_atTop 40000, h1, h2] with n hn40k h1n h2n
  intro s3 D0 K A hcard D V I hsep hd_lb hd_ub hhigh_lb hVD_ub _hrig _hstress _hC _hexcess _hcorner _hsigma htri
  have hD_ge200 : 200 ≤ diam (A : Set ℝ²) := by
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_gt : (173 : ℝ) / 100 < Real.sqrt 3 := by
      have : ((173 : ℝ) / 100) ^ 2 < 3 := by norm_num
      nlinarith
    have hpi_lt : Real.pi < 3.15 := lt_trans Real.pi_lt_d4 (by norm_num)
    have hn_ge : (40000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40k
    have hfrac : (109 : ℝ) / 100 < 2 * Real.sqrt 3 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; linarith
    have hrad : (202 : ℝ) ^ 2 ≤ 2 * Real.sqrt 3 / Real.pi * (n : ℝ) := by nlinarith
    have hD0_ge : (202 : ℝ) ≤ Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) := by
      have h := Real.sqrt_le_sqrt hrad
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 202)] at h
    have h2s3_lt : 2 / Real.sqrt 3 < 2 := by
      rw [div_lt_iff₀ hs3_pos]; linarith
    linarith
  have hD_gt1 : 1 < diam (A : Set ℝ²) := by linarith
  have hD_pos : 0 < diam (A : Set ℝ²) := by linarith
  by_cases hbetter : ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧ diam (B : Set ℝ²) < diam (A : Set ℝ²)
  · exact hbetter
  · obtain ⟨A', hcard', hsep', hdiam', hVD_eq', htri', hnear', hstable⟩ :=
      exists_unilateral_representative A hD_gt1 hsep htri
    have hpin_rigid' (w : ℝ² → ℝ²)
        (hp : ∀ p ∈ A', (∃ q ∈ A', dist p q = diam (A' : Set ℝ²)) → w p = 0)
        (ho : ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → ⟪p-q,w p-w q⟫_ℝ = 0) :
        ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → w p = w q :=
      hstable w hp (fun p hp q hq hu => (ho p hp q hq hu).ge)
    have hD'_gt1 : 1 < diam (A' : Set ℝ²) := by rw [hdiam']; exact hD_gt1
    have hD'_pos : 0 < diam (A' : Set ℝ²) := by rw [hdiam']; exact hD_pos
    have hmin' : ∀ B : Finset ℝ², B.card = A'.card →
        (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) →
        diam (A' : Set ℝ²) ≤ diam (B : Set ℝ²) := by
      intro B hBc hBsep
      by_contra! hlt
      rw [hdiam'] at hlt
      exact hbetter ⟨B, hBc.trans (hcard'.trans hcard), hBsep, hlt⟩
    have hrigid2' :=
      OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1.global_second_order_rigidity_core
        A' hsep' hD'_pos hmin'
    have hprimal' := OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1.primal_from_second_order A' hD'_pos hrigid2'
    have hstress' := OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1.farkas_equilibrium_stress A' hD'_gt1 hprimal'
    obtain ⟨ω, lam, hω_ns, hω_supp, hlam_ns, hlam_supp, hlam_sum, hω_sum, hequil⟩ := hstress'
    let V' : Finset ℝ² := A'.filter (fun p => ∃ q ∈ A', dist p q = diam (A' : Set ℝ²))
    have hVD'_ub : (V'.card : ℝ) ≤
        (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + Real.pi / 3) /
          (Real.pi / 18 - Real.sqrt 3 / 12) := by
      dsimp only [V']; rw [hVD_eq']; exact hVD_ub
    have hhigh_lb' : (n : ℝ) -
        (Real.pi / Real.sqrt 3 * Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + Real.pi / 3) /
          (Real.pi / 18 - Real.sqrt 3 / 12) ≤
        ((A'.filter (fun p => 6 ≤ ((A'.erase p).filter (fun q => dist p q < 2 / Real.sqrt 3)).card)).card : ℝ) := by
      exact le_trans hhigh_lb (by exact_mod_cast hnear')
    have hpin_rigidV' (w : ℝ² → ℝ²) (hp : ∀ p ∈ V', w p = 0)
        (ho : ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → ⟪p-q,w p-w q⟫_ℝ = 0) :
        ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → w p = w q :=
      hpin_rigid' w (fun p ha hd => hp p (Finset.mem_filter.mpr ⟨ha,hd⟩)) ho
    have hstress'' : ∃ ω lam : ℝ² → ℝ² → ℝ,
        (∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p) ∧
        (∀ p ∈ A', ∀ q ∈ A', ω p q ≠ 0 → dist p q = 1) ∧
        (∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p) ∧
        (∀ p ∈ A', ∀ q ∈ A', lam p q ≠ 0 → dist p q = diam (A' : Set ℝ²)) ∧
        (∑ p ∈ A', ∑ q ∈ A', lam p q = 1) ∧
        (∀ p ∈ A', ∑ q ∈ A', ω p q • (p-q) = ∑ q ∈ A', lam p q • (p-q)) :=
      ⟨ω,lam,hω_ns,hω_supp,hlam_ns,fun p hp q hq h => (hlam_supp p hp q hq h).1,
        hlam_sum,hequil⟩
    have hcardn := hcard'.trans hcard
    have hub' : diam (A' : Set ℝ²) < D0 := hdiam'.trans_lt hd_ub
    by_cases hrim : ∀ p ∈ A', ∀ q ∈ A', dist p q = 1 → p ∈ V'
    · simpa only [hdiam'] using h1n A' hcardn hsep' hub' hrim hstress'' htri'
    push Not at hrim
    obtain ⟨p,hp,q,hq,hu,hpV⟩ := hrim
    obtain ⟨r,hr,hpr,hdet⟩ := noncollinear_contact A' hpin_rigidV' p hp hpV q hq hu
    obtain ⟨s,hs,hss,hspos,hseq⟩ := positive_pinned_stress A' V'
      (fun w hp ho => hstable w (fun a ha hd => hp a (Finset.mem_filter.mpr ⟨ha,hd⟩)) ho)
    let I' := A'.filter (fun p => p ∉ V' ∧ ∃ q ∈ A', dist p q = 1)
    have hexcess : 4 * I'.card + 2 ≤ ((A' ×ˢ A').filter (fun z =>
        dist z.1 z.2 = 1 ∧ (z.1 ∉ V' ∨ z.2 ∉ V'))).card := by
      by_contra! hn
      obtain ⟨w,hpin,hw⟩ := isostatic_velocity A' hpin_rigid' hn
      have hz := stress_off_pins_zero A' V' w s hs
        (fun a ha b hb hz => (hss a ha b hb hz).1)
        hseq
        hpin (fun a ha b hb hu hv => by rw [hw a ha b hb hu hv]; norm_num)
      exact (hspos p hp q hq hu (Or.inl hpV)).ne' (hz p hp q hq (Or.inl hpV))
    have hres := h2n A' hcardn hsep' (by rw [hdiam']; exact hd_lb) hub'
      hhigh_lb' hVD'_ub hpin_rigidV' hstress''
      hexcess ⟨p,hp,hpV,q,hq,r,hr,hu,hpr,hdet⟩ ⟨s,hs,hss,hspos,hseq⟩ htri'
    simpa only [hdiam'] using hres


end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
