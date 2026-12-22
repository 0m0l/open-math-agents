import OMAReductions.R_wp_falconer_s_conjecture_R1_H1_R1
import Mathlib

/-!
Discretize the set at arbitrarily fine scales. The finite estimate allows
a new coupling at every scale, with no constraint on either marginal.
Only collisions in the same half-open interval are counted.
-/

namespace OMA.R_wp_falconer_s_conjecture_R1_H1_R1_H2_R1
open MeasureTheory Set Metric

/-- Finite probability samples with scale-independent ball bounds. -/
def H1 : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin 2)), IsCompact E → 1 < dimH E →
    ∃ s C : ℝ, 1 < s ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∃ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 2))
      (w : Fin n → ℝ), (∀ i, x i ∈ E) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ z : EuclideanSpace ℝ (Fin 2), ∀ r : ℝ, δ ≤ r →
        (∑ i with dist (x i) z < r, w i) ≤ C * r ^ s

/-- A finite collision estimate, uniform in sample size and mesh. -/
def H2 : Prop :=
  ∀ s C : ℝ, 1 < s → 0 < C → ∃ K : ℝ, 0 < K ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 2))
      (w : Fin n → ℝ), (∀ i, x i ∈ closedBall 0 1) → (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      (∀ z : EuclideanSpace ℝ (Fin 2), ∀ r : ℝ, δ ≤ r →
        (∑ i with dist (x i) z < r, w i) ≤ C * r ^ s) →
      let b := fun p : Fin n × Fin n => ⌊dist (x p.1) (x p.2) / δ⌋₊
      ∃ a : Fin n × Fin n → ℝ, (∀ p, 0 ≤ a p) ∧ (∑ p, a p) = 1 ∧
        (∑ j ∈ Finset.univ.image b, (∑ p with b p = j, a p) ^ 2) ≤ K * δ

theorem main : H1 → H2 → OMA.R_wp_falconer_s_conjecture_R1_H1_R1.H2 := by
  intro sample collision E hc _ hunit _ hdim
  obtain ⟨s,C,hs,hC,hsamp⟩ := sample E hc hdim
  obtain ⟨K,hK,hcol⟩ := collision s C hs hC
  let D := {r : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = r}
  have compactD : IsCompact D := by
    have eq : D = (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        dist p.1 p.2) '' (E ×ˢ E) := by
      ext r
      constructor
      · rintro ⟨x,hx,y,hy,e⟩
        exact ⟨(x,y), ⟨hx,hy⟩, e⟩
      · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,e⟩
        exact ⟨x,hx,y,hy,e⟩
    rw [eq]
    exact (hc.prod hc).image (continuous_fst.dist continuous_snd)
  change 0 < volume D
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (show 0 < 1 / K by positivity)) ?_
  by_contra! h
  obtain ⟨U,hDU,ho,hu⟩ := D.exists_isOpen_lt_of_lt _ h
  obtain ⟨ε,hε,hsub⟩ := compactD.exists_thickening_subset_open ho hDU
  obtain ⟨δ,hd,hdm,n,x,w,hx,hw,hw1,hball⟩ := hsamp (min ε 1) (by positivity)
  obtain ⟨hde,hd1⟩ := lt_min_iff.mp hdm
  let b := fun p : Fin n × Fin n => ⌊dist (x p.1) (x p.2) / δ⌋₊
  let S := Finset.univ.image b
  obtain ⟨a,_,ha,he⟩ := hcol δ hd hd1 n x w (fun i => hunit (hx i)) hw hw1 hball
  let m := fun j : ℕ => ∑ p with b p = j, a p
  have hm : ∑ j ∈ S, m j = 1 :=
    (Finset.sum_fiberwise_of_maps_to (g := b) (s := Finset.univ) (t := S)
      (fun p hp => Finset.mem_image_of_mem b hp) a).trans ha
  have bound : 1 / K ≤ (S.card : ℝ) * δ := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) m
    simp only [one_mul, hm, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cs
    apply (div_le_iff₀ hK).mpr
    calc
      1 ≤ (S.card : ℝ) * ∑ j ∈ S, m j ^ 2 := cs
      _ ≤ (S.card : ℝ) * (K * δ) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  let I := fun j : ℕ => Ico ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)
  have inside : (⋃ j ∈ S, I j) ⊆ U := by
    intro t ht
    obtain ⟨j,hj,ht⟩ := mem_iUnion₂.mp ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hj
    let d := dist (x p.1) (x p.2)
    have lo : (b p : ℝ) * δ ≤ d :=
      (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg dist_nonneg hd.le))
    have hi : d < ((b p : ℝ) + 1) * δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    apply hsub
    refine mem_thickening_iff.mpr ⟨d, ⟨_,hx p.1,_,hx p.2,rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    rcases ht with ⟨htl,htr⟩
    constructor <;> linarith
  have sep : ∀ i j : ℕ, i < j → Disjoint (I i) (I j) := by
    intro i j hij
    have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    exact Set.disjoint_left.mpr fun _ hi hj =>
      (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_right hle hd.le) hj.1)) hi.2
  have dis : (S : Set ℕ).PairwiseDisjoint I := by
    intro i _ j _ hne
    exact (lt_or_gt_of_ne hne).elim (sep i j) (fun hji => (sep j i hji).symm)
  apply hu.not_ge
  calc
    ENNReal.ofReal (1 / K) ≤ ENNReal.ofReal ((S.card : ℝ) * δ) := ENNReal.ofReal_le_ofReal bound
    _ = volume (⋃ j ∈ S, I j) := by
      rw [measure_biUnion_finset dis (fun _ _ => measurableSet_Ico)]
      simp [I, Real.volume_Ico, add_mul, ENNReal.ofReal_mul, nsmul_eq_mul]
    _ ≤ volume U := measure_mono inside

end OMA.R_wp_falconer_s_conjecture_R1_H1_R1_H2_R1
