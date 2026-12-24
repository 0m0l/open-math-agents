import OMAReductions.R_Erdos213_erdos_213_R1

-- Reduction Erdos213.erdos_213.R1.H2.R2 of step Erdos213.erdos_213.R1.H2
-- Credit: @connoranderson

/-! # A density criterion for integral distances in general position

The arithmetic search permits repeated rows and exceptional pairs. Sample four rows
with replacement. The first pair should have positive square distance, and the four
lifted rows (x,y,x²+D y²) should span affine three-space, with error tending to zero.
No separate line test is needed in the search. With fixed initial pair, two collinear
extensions force a bad quadruple. The second step is a finite selection principle.
-/

namespace OMA.R_Erdos213_erdos_213_R1_H2_R2

open Finset EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ L : ℕ, ∃ (m : ℕ) (D : ℤ) (x y : Fin m → ℤ), 0 < D ∧
    let z := fun i => x i ^ 2 + D * y i ^ 2
    let a := fun i j k => (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)
    let V := fun i j k l =>
      (z j - z i) * a i k l - (z k - z i) * a i j l + (z l - z i) * a i j k
    let P := fun i j => ∃ d : ℕ, 0 < d ∧
      (x i - x j)^2 + D * (y i - y j)^2 = (d : ℤ)^2
    L * (∑ i, ∑ j, ∑ k, ∑ l,
      @ite ℕ (P i j ∧ V i j k l ≠ 0) (Classical.propDecidable _) 0 1) < m^4

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ L : ℕ,
    ∀ (m : ℕ) (P : Fin m → Fin m → Prop) (T : Fin m → Fin m → Fin m → Prop)
      (G : Fin m → Fin m → Fin m → Fin m → Prop),
    (∀ i j k l, T i j k → T i j l → ¬ G i j k l) →
    L * (∑ i, ∑ j, ∑ k, ∑ l,
      @ite ℕ (P i j ∧ G i j k l) (Classical.propDecidable _) 0 1) < m^4 →
    ∃ f : Fin n → Fin m,
      (∀ i j, i ≠ j → P (f i) (f j)) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → ¬ T (f i) (f j) (f k)) ∧
      ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        G (f i) (f j) (f k) (f l)

lemma two_extensions {m : ℕ} (D : ℤ) (x y : Fin m → ℤ) (i j k l : Fin m) :
    let z := fun i => x i ^ 2 + D * y i ^ 2
    let a := fun i j k => (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)
    a i j k = 0 → a i j l = 0 →
      (z j - z i) * a i k l - (z k - z i) * a i j l + (z l - z i) * a i j k = 0 := by
  intro z a hk hl
  rw [hk, hl, mul_zero, mul_zero, sub_zero, add_zero]
  by_cases h : x j - x i = 0
  · by_cases h' : y j - y i = 0
    · unfold z
      rw [sub_eq_zero.mp h, sub_eq_zero.mp h', sub_self, zero_mul]
    refine mul_eq_zero.mpr (Or.inr ?_)
    apply (mul_eq_zero.mp (show (y j - y i) * a i k l = 0 from ?_)).resolve_left h'
    unfold a at hk hl ⊢
    linear_combination (y k - y i) * hl - (y l - y i) * hk
  refine mul_eq_zero.mpr (Or.inr ?_)
  apply (mul_eq_zero.mp (show (x j - x i) * a i k l = 0 from ?_)).resolve_left h
  unfold a at hk hl ⊢
  linear_combination (x k - x i) * hl - (x l - x i) * hk

lemma line_area {m : ℕ} (D : ℤ) (hD : 0 < D) (x y : Fin m → ℤ) (i j k : Fin m) :
    let p := fun i => !₂[(x i : ℝ), (y i : ℝ) * Real.sqrt D]
    Collinear ℝ ({p i,p j,p k} : Set ℝ²) →
      (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i) = 0 := by
  intro p hc
  obtain ⟨v,hv⟩ := (collinear_iff_of_mem (Set.mem_insert _ _)).mp hc
  obtain ⟨s,hs⟩ := hv (p j) (by simp)
  obtain ⟨t,ht⟩ := hv (p k) (by simp)
  have he : (p j 0 - p i 0) * (p k 1 - p i 1) -
      (p j 1 - p i 1) * (p k 0 - p i 0) = 0 := by
    rw [hs,ht]
    simp
    ring
  simp [p] at he
  have hz : ((x j : ℝ) - x i) * (y k - (y i : ℝ)) -
      (y j - (y i : ℝ)) * (x k - (x i : ℝ)) = 0 := by
    apply (mul_eq_zero.mp (show _ * Real.sqrt (D : ℝ) = 0 from ?_)).resolve_right (by positivity)
    linear_combination he
  exact_mod_cast hz

lemma circle_volume {m : ℕ} (D : ℤ) (hD : 0 < D) (x y : Fin m → ℤ) (i j k l : Fin m) :
    let z := fun i => x i ^ 2 + D * y i ^ 2
    let a := fun i j k => (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)
    let p := fun i => !₂[(x i : ℝ), (y i : ℝ) * Real.sqrt D]
    Cospherical ({p i,p j,p k,p l} : Set ℝ²) →
      (z j - z i) * a i k l - (z k - z i) * a i j l + (z l - z i) * a i j k = 0 := by
  intro z a p hc
  obtain ⟨c,r,hr⟩ := hc
  have lift (u) (hu : p u ∈ ({p i,p j,p k,p l} : Set ℝ²)) :
      (z u : ℝ) = 2*c 0*x u + (2*c 1*Real.sqrt D)*y u + (r^2 - c 0^2 - c 1^2) := by
    have hs := congrArg (fun d : ℝ => d^2) (hr (p u) hu)
    simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at hs
    rw [Real.sq_sqrt (by positivity)] at hs
    simp [p] at hs
    unfold z
    push_cast
    linear_combination hs - (y u : ℝ)^2 * Real.sq_sqrt (show 0 ≤ (D : ℝ) by positivity)
  apply Int.cast_injective (α := ℝ)
  unfold a
  push_cast
  rw [lift j (by simp), lift k (by simp), lift l (by simp), lift i (by simp)]
  ring

lemma int_dist {m : ℕ} (D : ℤ) (hD : 0 < D) (x y : Fin m → ℤ) (i j : Fin m)
    (d : ℕ) (hd : (x i - x j)^2 + D * (y i - y j)^2 = (d : ℤ)^2) :
    let p := fun i => !₂[(x i : ℝ), (y i : ℝ) * Real.sqrt D]
    dist (p i) (p j) = d := by
  intro p
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  refine (congrArg Real.sqrt ?_).trans (Real.sqrt_sq (Nat.cast_nonneg d))
  have hs : ((x i : ℝ) - x j)^2 + (D : ℝ) * ((y i : ℝ) - y j)^2 = (d : ℝ)^2 := by
    exact_mod_cast hd
  simp [p]
  linear_combination hs + ((y i : ℝ) - y j)^2 *
    Real.sq_sqrt (show 0 ≤ (D : ℝ) by positivity)

set_option maxHeartbeats 750000 in
theorem main : H1 → H2 → OMA.R_Erdos213_erdos_213_R1.H2 := by
  intro harith hselect n hn _
  obtain ⟨L,hL⟩ := hselect n hn
  obtain ⟨m,D,x,y,hD,h⟩ := harith L
  let z := fun i => x i ^ 2 + D * y i ^ 2
  let a := fun i j k => (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)
  let V := fun i j k l =>
    (z j - z i) * a i k l - (z k - z i) * a i j l + (z l - z i) * a i j k
  let P := fun i j => ∃ d : ℕ, 0 < d ∧ (x i - x j)^2 + D * (y i - y j)^2 = (d : ℤ)^2
  obtain ⟨f,hp,ht,hg⟩ := hL m P (fun i j k => a i j k = 0)
    (fun i j k l => V i j k l ≠ 0)
    (fun i j k l hk hl hv => hv (two_extensions D x y i j k l hk hl)) h
  let q := fun i => !₂[(x (f i) : ℝ), (y (f i) : ℝ) * Real.sqrt D]
  have hd (i j) (hij : i ≠ j) : ∃ d : ℕ, 0 < d ∧ dist (q i) (q j) = d := by
    obtain ⟨d,hpos,he⟩ := hp i j hij
    exact ⟨d,hpos,int_dist D hD x y _ _ d he⟩
  have hi : Function.Injective q := by
    intro i j he
    by_contra hne
    obtain ⟨d,hd,heq⟩ := hd i j hne
    rw [he, dist_self] at heq
    exact (show 0 < (d : ℝ) by exact_mod_cast hd).ne heq
  refine ⟨Set.range q, Set.finite_range q, ?_, ?_, ?_, ?_⟩
  · simp [Set.ncard_range_of_injective hi]
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ hij hjk hik hc
    exact ht i j k (ne_of_apply_ne q hij) (ne_of_apply_ne q hjk) (ne_of_apply_ne q hik)
      (line_area D hD x y (f i) (f j) (f k) hc)
  · rintro S ⟨hs,h4⟩ hc
    obtain ⟨u,v,w,t,huv,huw,hut,hvw,hvt,hwt,rfl⟩ := Set.ncard_eq_four.mp h4
    obtain ⟨i,rfl⟩ := hs (show u ∈ ({u,v,w,t} : Set ℝ²) by simp)
    obtain ⟨j,rfl⟩ := hs (show v ∈ ({q i,v,w,t} : Set ℝ²) by simp)
    obtain ⟨k,rfl⟩ := hs (show w ∈ ({q i,q j,w,t} : Set ℝ²) by simp)
    obtain ⟨l,rfl⟩ := hs (show t ∈ ({q i,q j,q k,t} : Set ℝ²) by simp)
    exact hg i j k l (ne_of_apply_ne q huv) (ne_of_apply_ne q huw) (ne_of_apply_ne q hut)
      (ne_of_apply_ne q hvw) (ne_of_apply_ne q hvt) (ne_of_apply_ne q hwt)
      (circle_volume D hD x y (f i) (f j) (f k) (f l) hc)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
    obtain ⟨d,_,he⟩ := hd i j (ne_of_apply_ne q hij)
    exact ⟨(d : ℤ),by simpa using he.symm⟩

end OMA.R_Erdos213_erdos_213_R1_H2_R2
