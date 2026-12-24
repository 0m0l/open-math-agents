import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Analysis.LocallyConvex.Separation

-- Reduction Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1 of step Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2
-- Credit: @Stratkoss

/-!
# Reduction `Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1` of the overbraced truss case

Credit: `@Stratkoss`

The strict orthant alternative gives either a pinned velocity opening all
truss contacts or a nonnegative pinned self-stress. The velocity preserves
the diameter and equilibrium stress and reduces the configuration to the rim case.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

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
  (∃ C : Finset ℝ², C ⊆ A ∧ let B := C.filter (fun p => p∈V)
    4*(C \ B).card ≤ ((C ×ˢ C).filter (fun z => dist z.1 z.2 = 1)).card ∧
    ((Real.sqrt 2-1)/2*D+1 ≤ (B.card : ℝ)) ∧
    ∃ (m : ℕ) (k : Fin (m+1)) (w : Fin (m+1)→ℝ²),
      w 0∈B ∧ w k∈B ∧ w (Fin.last m)∈B ∧ m ≤ 8 ∧ 0 < k.val ∧ k.val < m ∧
      (∀ i, w i∈C) ∧ (∀ i : Fin m, dist (w i.castSucc) (w i.succ) = 1) ∧
      let u := w k-w 0; let v := w (Fin.last m)-w k
      0 < |u 0*v 1-u 1*v 0| ∧ 0 < ⟪u, v⟫_ℝ ∧
      |u 0*v 1-u 1*v 0| ≤ (14*Real.pi/(B.card+8))*‖u‖*‖v‖)→
  (4*I.card+2 ≤ ((A ×ˢ A).filter fun z => dist z.1 z.2=1 ∧ (z.1∉V ∨ z.2∉V)).card)→
  (∃ p∈A, p∉V ∧ ∃ q∈A, ∃ r∈A, dist p q = 1 ∧ dist p r = 1 ∧
    (p-q) 0*(p-r) 1-(p-q) 1*(p-r) 0 ≠ 0)→
  (∃ s : ℝ² →ℝ² →ℝ, (∀ p q, 0 ≤ s p q ∧ s p q=s q p) ∧
    (∀ p∈A, ∀ q∈A, s p q ≠ 0 →dist p q=1 ∧ (p∉V ∨ q∉V)) ∧
    (∃ p∈A, ∃ q∈A, 0 < s p q) ∧
    ∀ p∈A, p∉V →∑ q∈A, s p q • (p-q)=0)→
  (¬ ∃ p∈A, ∃ q∈A, ∃ r∈A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)→
  ∃ B : Finset ℝ², B.card=n ∧ (∀ p∈B, ∀ q∈B, p ≠ q →1 ≤ dist p q) ∧ diam (B : Set ℝ²) < D

/-- The strict orthant alternative for finitely many linear inequalities. -/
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

lemma pinned_alternative (A V : Finset ℝ²) :
    (∃ w : ℝ² → ℝ², (∀ p ∈ V, w p = 0) ∧
      ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∉ V ∨ q ∉ V →
        0 < ⟪p - q, w p - w q⟫_ℝ) ∨
    (∃ s : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ s p q ∧ s p q = s q p) ∧
      (∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0 → dist p q = 1 ∧ (p ∉ V ∨ q ∉ V)) ∧
      (∃ p ∈ A, ∃ q ∈ A, 0 < s p q) ∧
      ∀ p ∈ A, p ∉ V → ∑ q ∈ A, s p q • (p - q) = 0) := by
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
  rcases gordan R with ⟨w,hw⟩ | ⟨s0,hs0,⟨e0,he0⟩,hwork⟩
  · exact Or.inl ⟨v w,fun p hp => by simp [v,hp],fun p hp q hq hu hv =>
      hw ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hu,hv⟩⟩⟩
  right
  let b (z : ℝ² × ℝ²) : ℝ := if h : z ∈ E then s0 ⟨z,h⟩ else 0
  let s (p q : ℝ²) := b (p,q) + b (q,p)
  have hbn (z : ℝ² × ℝ²) : 0 ≤ b z := by
    by_cases hz : z ∈ E <;> simp [b,hz,hs0]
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
  · obtain ⟨hp,hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp e0.property).1
    refine ⟨e0.1.1,hp,e0.1.2,hq,add_pos_of_pos_of_nonneg ?_ (hbn _)⟩
    simpa [b,e0.property] using he0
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

lemma stress_off_pins_zero (A V : Finset ℝ²) (w : ℝ² → ℝ²)
    (ω lam : ℝ² → ℝ² → ℝ)
    (hω : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p)
    (hωs : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1)
    (hls : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → p ∈ V)
    (heq : ∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))
    (hpin : ∀ p ∈ V, w p = 0)
    (hw : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∉ V ∨ q ∉ V →
        0 < ⟪p - q, w p - w q⟫_ℝ) :
    ∀ p ∈ A, ∀ q ∈ A, (p ∉ V ∨ q ∉ V) → ω p q = 0 := by
  classical
  have work (p : ℝ²) (hp : p ∈ A) :
      ∑ q ∈ A, ω p q * ⟪p-q, w p⟫_ℝ = 0 := by
    have h := congrArg (fun z : ℝ² => ⟪z,w p⟫_ℝ) (heq p hp)
    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real] at h
    rw [h]
    apply Finset.sum_eq_zero
    intro q hq
    by_cases hz : lam p q = 0
    · simp [hz]
    · simp [hpin p (hls p hp q hq hz)]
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

lemma open_contacts (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (htri : ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hD : 1 < diam (A : Set ℝ²))
    (w : ℝ² → ℝ²) :
    let D := diam (A : Set ℝ²)
    let V := A.filter (fun p => ∃ q ∈ A, dist p q = D)
    (∀ p ∈ V, w p = 0) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → p ∉ V ∨ q ∉ V →
        0 < ⟪p - q, w p - w q⟫_ℝ) →
    ∃ B : Finset ℝ², B.card = A.card ∧ diam (B : Set ℝ²) = D ∧ V ⊆ B ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      (∀ p ∈ B, ∀ q ∈ B, dist p q = 1 → p ∈ V ∧ q ∈ V) ∧
      (∀ p ∈ V, ∃ q ∈ B, dist p q = D) ∧
      (¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) := by
  classical
  intro D V hpin hw
  let f (t : ℝ) (p : ℝ²) := p + t • w p
  have hcont (p q : ℝ²) : Continuous (fun t => dist (f t p) (f t q)) := by
    dsimp [f]; fun_prop
  have hev1 : ∀ z ∈ (A ×ˢ A).filter (fun z => 1 < dist z.1 z.2),
      ∀ᶠ t : ℝ in 𝓝[>] 0, 1 < dist (f t z.1) (f t z.2) := by
    intro z hz
    exact nhdsWithin_le_nhds ((hcont z.1 z.2).continuousAt.eventually
      (isOpen_Ioi.mem_nhds (by simpa [f] using (Finset.mem_filter.mp hz).2)))
  have hevD : ∀ z ∈ (A ×ˢ A).filter (fun z => dist z.1 z.2 < D),
      ∀ᶠ t : ℝ in 𝓝[>] 0, dist (f t z.1) (f t z.2) < D := by
    intro z hz
    exact nhdsWithin_le_nhds ((hcont z.1 z.2).continuousAt.eventually
      (isOpen_Iio.mem_nhds (by simpa [f] using (Finset.mem_filter.mp hz).2)))
  have ev {α : Type} (S : Finset α) (P : α → ℝ → Prop)
      (hp : ∀ z ∈ S, ∀ᶠ t in 𝓝[>] (0 : ℝ), P z t) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ S, P z t := by
    induction S using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall (by simp)
    | insert a s _ ih =>
      filter_upwards [hp a (Finset.mem_insert_self a s),
        ih (fun z hz => hp z (Finset.mem_insert_of_mem hz))] with t ha hs
      simpa only [Finset.forall_mem_insert] using And.intro ha hs
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht1,htD⟩ := (ht.and ((ev _ _ hev1).and (ev _ _ hevD))).exists
  have hfix (p : ℝ²) (hp : p ∈ V) : f t p = p := by simp [f,hpin p hp]
  have hstrict (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) (hu : dist p q = 1)
      (hv : p ∉ V ∨ q ∉ V) : 1 < dist (f t p) (f t q) := by
    have hs : dist (f t p) (f t q) ^ 2 =
        1 + 2*t*⟪p-q,w p-w q⟫_ℝ + t^2 * ‖w p-w q‖^2 := by
      have hh : f t p - f t q = (p-q) + t • (w p-w q) := by dsimp [f]; rw [smul_sub]; abel
      rw [dist_eq_norm,hh,norm_add_sq_real,inner_smul_right,norm_smul,
        Real.norm_of_nonneg ht.le,← dist_eq_norm,hu]
      ring
    nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖w p-w q‖),
      mul_pos ht (hw p hp q hq hu hv),dist_nonneg (x := f t p) (y := f t q)]
  have hsep' (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) (hne : p ≠ q) :
      1 ≤ dist (f t p) (f t q) := by
    rcases (hsep p hp q hq hne).lt_or_eq with hu | hu
    · exact (ht1 (p,q) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hu⟩)).le
    · by_cases hv : p ∉ V ∨ q ∉ V
      · exact (hstrict p hp q hq hu.symm hv).le
      · push Not at hv
        rw [hfix p hv.1,hfix q hv.2,hu]
  have hinj : Set.InjOn (f t) (A : Set ℝ²) := by
    intro p hp q hq he
    by_contra hn
    have h := hsep' p hp q hq hn
    rw [he,dist_self] at h
    norm_num at h
  let B := A.image (f t)
  have hcard : B.card = A.card := Finset.card_image_of_injOn hinj
  have hone (p : ℝ²) (hp : p ∈ B) (q : ℝ²) (hq : q ∈ B) (hu : dist p q = 1) :
      p ∈ V ∧ q ∈ V := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    have hne : x ≠ y := by
      intro he; rw [he,dist_self] at hu; norm_num at hu
    rcases (hsep x hx y hy hne).lt_or_eq with hxy | hxy
    · have h := ht1 (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩)
      linarith
    · by_cases hv : x ∉ V ∨ y ∉ V
      · have h := hstrict x hx y hy hxy.symm hv
        linarith
      · push Not at hv
        simpa [hfix x hv.1,hfix y hv.2] using hv
  have hsub : V ⊆ B := by
    intro p hp
    exact Finset.mem_image.mpr ⟨p,(Finset.mem_filter.mp hp).1,hfix p hp⟩
  have hVpair (p : ℝ²) (hp : p ∈ V) : ∃ q ∈ B, dist p q = D := by
    obtain ⟨hpA,q,hq,hpq⟩ := Finset.mem_filter.mp hp
    exact ⟨q,hsub (Finset.mem_filter.mpr ⟨hq,p,hpA,by rwa [dist_comm]⟩),hpq⟩
  have hex : ∃ p ∈ A, ∃ q ∈ A, dist p q = D := by
    by_contra! h
    have hne : A.Nonempty := by
      by_contra hn
      have he := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [he] at hD
      linarith
    obtain ⟨⟨p,q⟩,hpq,hm⟩ :=
      Finset.exists_max_image (A ×ˢ A) (fun z => dist z.1 z.2) (hne.product hne)
    have h₁ : D ≤ dist p q := Metric.diam_le_of_forall_dist_le dist_nonneg
      fun x hx y hy => hm (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
    have h₂ := (Finset.mem_product.mp hpq)
    exact h p h₂.1 q h₂.2 (le_antisymm (dist_le_diam_of_mem A.finite_toSet.isBounded h₂.1 h₂.2) h₁)
  have hdiam : diam (B : Set ℝ²) = D := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by linarith : 0 ≤ D) ?_
      intro p hp q hq
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
      rcases (dist_le_diam_of_mem A.finite_toSet.isBounded hx hy).lt_or_eq with hlt | he
      · exact (htD (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hlt⟩)).le
      · rw [hfix x (Finset.mem_filter.mpr ⟨hx,y,hy,he⟩),
          hfix y (Finset.mem_filter.mpr ⟨hy,x,hx,by rwa [dist_comm]⟩), he]
    · obtain ⟨p,hp,q,hq,he⟩ := hex
      have hv : p ∈ V := Finset.mem_filter.mpr ⟨hp,q,hq,he⟩
      obtain ⟨z,hz,hpz⟩ := hVpair p hv
      rw [← hpz]
      exact dist_le_diam_of_mem B.finite_toSet.isBounded (hsub hv) hz
  refine ⟨B,hcard,hdiam,hsub,?_,hone,hVpair,?_⟩
  · intro p hp q hq hn
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
    exact hsep' x hx y hy (fun he => hn (congrArg (f t) he))
  · rintro ⟨p,hp,q,hq,r,hr,hpq,hqr,hpr⟩
    exact htri ⟨p,(Finset.mem_filter.mp (hone p hp q hq hpq).1).1,
      q,(Finset.mem_filter.mp (hone p hp q hq hpq).2).1,
      r,(Finset.mem_filter.mp (hone q hq r hr hqr).2).1,hpq,hqr,hpr⟩

lemma transfer_stress (A B V : Finset ℝ²) (D : ℝ)
    (hVA : V ⊆ A) (hVB : V ⊆ B)
    (ω lam : ℝ² → ℝ² → ℝ)
    (hω : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p)
    (hωs : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1)
    (hl : ∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p)
    (hls : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 → dist p q = D)
    (hl1 : ∑ p ∈ A, ∑ q ∈ A, lam p q = 1)
    (heq : ∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q))
    (hωV : ∀ p ∈ A, ∀ q ∈ A, (p ∉ V ∨ q ∉ V) → ω p q = 0)
    (hlV : ∀ p ∈ A, ∀ q ∈ A, (p ∉ V ∨ q ∉ V) → lam p q = 0) :
    ∃ ω' lam' : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ ω' p q ∧ ω' p q = ω' q p) ∧
      (∀ p ∈ B, ∀ q ∈ B, ω' p q ≠ 0 → dist p q = 1) ∧
      (∀ p q, 0 ≤ lam' p q ∧ lam' p q = lam' q p) ∧
      (∀ p ∈ B, ∀ q ∈ B, lam' p q ≠ 0 → dist p q = D) ∧
      (∑ p ∈ B, ∑ q ∈ B, lam' p q = 1) ∧
      (∀ p ∈ B, ∑ q ∈ B, ω' p q • (p - q) = ∑ q ∈ B, lam' p q • (p - q)) := by
  classical
  let cut (g : ℝ² → ℝ² → ℝ) (p q : ℝ²) := if p ∈ V ∧ q ∈ V then g p q else 0
  have hn (g : ℝ² → ℝ² → ℝ) (hg : ∀ p q, 0 ≤ g p q ∧ g p q = g q p) (p q : ℝ²) :
      0 ≤ cut g p q ∧ cut g p q = cut g q p := by
    by_cases hp : p ∈ V <;> by_cases hq : q ∈ V <;> simp [cut,hp,hq,(hg p q).2,(hg q p).1]
  have hs (g : ℝ² → ℝ² → ℝ) (p q : ℝ²) (h : cut g p q ≠ 0) :
      p ∈ V ∧ q ∈ V ∧ g p q ≠ 0 := by
    by_cases hV : p ∈ V ∧ q ∈ V
    · exact ⟨hV.1,hV.2,by simpa [cut,hV] using h⟩
    · simp [cut,hV] at h
  have hmass (S : Finset ℝ²) (hVS : V ⊆ S) :
      ∑ p ∈ S, ∑ q ∈ S, cut lam p q = ∑ p ∈ V, ∑ q ∈ V, lam p q := by
    rw [← Finset.sum_subset hVS (fun p _ hp => Finset.sum_eq_zero fun q _ => by simp [cut,hp])]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.sum_subset hVS (fun q _ hq => by simp [cut,hq])]
    exact Finset.sum_congr rfl fun q hq => by simp [cut,hp,hq]
  have hforce (g : ℝ² → ℝ² → ℝ) (S : Finset ℝ²) (hVS : V ⊆ S) (p : ℝ²) (hp : p ∈ V) :
      ∑ q ∈ S, cut g p q • (p-q) = ∑ q ∈ V, g p q • (p-q) := by
    rw [← Finset.sum_subset hVS (fun q _ hq => by simp [cut,hq])]
    exact Finset.sum_congr rfl fun q hq => by simp [cut,hp,hq]
  have hold (g : ℝ² → ℝ² → ℝ)
      (hg : ∀ p ∈ A, ∀ q ∈ A, (p ∉ V ∨ q ∉ V) → g p q = 0)
      (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) : cut g p q = g p q := by
    by_cases hpV : p ∈ V <;> by_cases hqV : q ∈ V
    · simp [cut,hpV,hqV]
    · simp [cut,hqV,hg p hp q hq (Or.inr hqV)]
    · simp [cut,hpV,hg p hp q hq (Or.inl hpV)]
    · simp [cut,hpV,hg p hp q hq (Or.inl hpV)]
  refine ⟨cut ω,cut lam,hn ω hω,?_,hn lam hl,?_,?_,?_⟩
  · intro p _ q _ h
    obtain ⟨hp,hq,hn⟩ := hs ω p q h
    exact hωs p (hVA hp) q (hVA hq) hn
  · intro p _ q _ h
    obtain ⟨hp,hq,hn⟩ := hs lam p q h
    exact hls p (hVA hp) q (hVA hq) hn
  · rw [hmass B hVB,← hmass A hVA,← hl1]
    exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hold lam hlV p hp q hq
  · intro p _
    by_cases hp : p ∈ V
    · rw [hforce ω B hVB p hp,hforce lam B hVB p hp,
          ← hforce ω A hVA p hp,← hforce lam A hVA p hp]
      calc
        _ = ∑ q ∈ A, ω p q • (p-q) :=
          Finset.sum_congr rfl fun q hq => by rw [hold ω hωV p (hVA hp) q hq]
        _ = ∑ q ∈ A, lam p q • (p-q) := heq p (hVA hp)
        _ = _ := Finset.sum_congr rfl fun q hq => by rw [hold lam hlV p (hVA hp) q hq]
    · simp [cut,hp]

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2
  filter_upwards [h1,h2] with n h1n h2n
  intro s3 D0 K A hcard D V I hsep hlb hub hnear hVK hrig hstress hC hexcess hcorner htri
  rcases pinned_alternative A V with ⟨w,hpin,hw⟩ | hself
  swap
  · exact h2n A hcard hsep hlb hub hnear hVK hrig hstress hC hexcess hcorner hself htri
  have hD : 1 < D := by
    by_contra! hle
    obtain ⟨p,hp,_,q,hq,r,hr,hpq,hpr,hdet⟩ := hcorner
    have hne : q ≠ r := by
      intro he
      subst r
      apply hdet
      ring
    have hqr : dist q r = 1 := le_antisymm
      ((dist_le_diam_of_mem A.finite_toSet.isBounded hq hr).trans hle) (hsep q hq r hr hne)
    exact htri ⟨p,hp,q,hq,r,hr,hpq,hqr,hpr⟩
  obtain ⟨ω,lam,hω,hωs,hl,hls,hl1,heq⟩ := hstress
  have hlamPins (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) (h : lam p q ≠ 0) :
      p ∈ V ∧ q ∈ V :=
    ⟨Finset.mem_filter.mpr ⟨hp,q,hq,hls p hp q hq h⟩,
      Finset.mem_filter.mpr ⟨hq,p,hp,by rw [dist_comm]; exact hls p hp q hq h⟩⟩
  have hlV (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A)
      (hv : p ∉ V ∨ q ∉ V) : lam p q = 0 := by
    by_contra hn
    obtain ⟨hpV,hqV⟩ := hlamPins p hp q hq hn
    exact hv.elim (fun h => h hpV) (fun h => h hqV)
  have hωV := stress_off_pins_zero A V w ω lam hω hωs
    (fun p hp q hq hn => (hlamPins p hp q hq hn).1) heq hpin hw
  obtain ⟨B,hBc,hBd,hVB,hBs,hunit,hVp,hBt⟩ := open_contacts A hsep htri hD w hpin hw
  have hstressB := transfer_stress A B V D (Finset.filter_subset _ _) hVB ω lam
    hω hωs hl hls hl1 heq hωV hlV
  change diam (B : Set ℝ²) = D at hBd
  rw [← hBd] at hstressB
  have hubB : diam (B : Set ℝ²) < Real.sqrt (2 * Real.sqrt 3 / Real.pi * n) := hBd.trans_lt hub
  obtain ⟨P,hPc,hPs,hPd⟩ := h1n B (hBc.trans hcard) hBs hubB
    (fun p hp q hq hu => Finset.mem_filter.mpr
      ⟨hp,by simpa only [hBd] using hVp p (hunit p hp q hq hu).1⟩) hstressB hBt
  exact ⟨P,hPc,hPs,hPd.trans_le hBd.le⟩

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
