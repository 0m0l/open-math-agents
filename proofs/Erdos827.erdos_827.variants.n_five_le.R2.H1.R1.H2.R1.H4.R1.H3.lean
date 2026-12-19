import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1
import Mathlib

/-!
# Conic support of all apexes over a four-cycle base

The geometry up to the label lemma adapts bnb9001's R1 fan geometry,
in particular #60703 (Apache-2.0). We take the union with the entire base.
-/
namespace OMA.FanHyperbolaB
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma ext2 {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1

theorem reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

theorem chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p+q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

theorem distinct4 {b₁ b₂ b₃ b₄ : ℝ²} (h : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : ℝ²) : ({x, y, z} : Finset ℝ²).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset ℝ²) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

theorem centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e
  subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma coord_of_sum {a b p q : ℝ²} (h : a + b = p + q) (i : Fin 2) : b i = p i + q i - a i := by
  have := congrArg (fun z : ℝ² => z i) h
  simp only [PiLp.add_apply] at this
  linarith

/-- First coordinate of the complex square of `4 x - M`. -/
noncomputable def sqx (M x : ℝ²) : ℝ := (4 * x 0 - M 0) ^ 2 - (4 * x 1 - M 1) ^ 2
/-- Second coordinate of the complex square of `4 x - M`. -/
noncomputable def sqy (M x : ℝ²) : ℝ := 2 * (4 * x 0 - M 0) * (4 * x 1 - M 1)
/-- Collinearity of the squares of `4a - M`, `4x - M`, `4y - M`. -/
noncomputable def colz (M a x y : ℝ²) : ℝ :=
  (sqx M x - sqx M a) * (sqy M y - sqy M a) - (sqy M x - sqy M a) * (sqx M y - sqx M a)

theorem core (a0 a1 p1 p2 p3 p4 q1 q2 q3 q4 r : ℝ)
    (h1 : (p1 - a0) ^ 2 + (q1 - a1) ^ 2 = r ^ 2)
    (h2 : (p2 - a0) ^ 2 + (q2 - a1) ^ 2 = r ^ 2)
    (h3 : (p3 - a0) ^ 2 + (q3 - a1) ^ 2 = r ^ 2)
    (h4 : (p4 - a0) ^ 2 + (q4 - a1) ^ 2 = r ^ 2) (M0 M1 : ℝ)
    (hM0 : M0 = (p1 + p2 - a0) + (p1 + p3 - a0) + (p3 + p4 - a0) + (p2 + p4 - a0))
    (hM1 : M1 = (q1 + q2 - a1) + (q1 + q3 - a1) + (q3 + q4 - a1) + (q2 + q4 - a1)) :
    (((4 * (p1 + p2 - a0) - M0) ^ 2 - (4 * (q1 + q2 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) *
      (2 * (4 * (p1 + p3 - a0) - M0) * (4 * (q1 + q3 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) -
    (2 * (4 * (p1 + p2 - a0) - M0) * (4 * (q1 + q2 - a1) - M1) -
        2 * (4 * a0 - M0) * (4 * a1 - M1)) *
      (((4 * (p1 + p3 - a0) - M0) ^ 2 - (4 * (q1 + q3 - a1) - M1) ^ 2) -
        ((4 * a0 - M0) ^ 2 - (4 * a1 - M1) ^ 2)) = 0 := by
  subst hM0 hM1
  linear_combination
    (-256 * (2*a0*q2 - 2*a0*q3 - 2*a1*p2 + 2*a1*p3 + p2*q3 + p2*q4 - p3*q2 - p3*q4
      - p4*q2 + p4*q3)) * h1
    + (-256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q3 + p1*q4 - p3*q1 + p3*q4
      - p4*q1 - p4*q3)) * h2
    + (256 * (2*a0*q1 - 2*a0*q4 - 2*a1*p1 + 2*a1*p4 + p1*q2 + p1*q4 - p2*q1 + p2*q4
      - p4*q1 - p4*q2)) * h3
    + (-256 * (-2*a0*q2 + 2*a0*q3 + 2*a1*p2 - 2*a1*p3 + p1*q2 - p1*q3 - p2*q1 - p2*q3
      + p3*q1 + p3*q2)) * h4

/-- A fan four-cycle `b₁ b₂ b₃ b₄` at `a` is a parallelogram, and `a` lies on its rectangular
hyperbola: with `M = b₁ + b₂ + b₃ + b₄`, the squares of `4a - M`, `4b₁ - M`, `4b₂ - M` are
collinear. -/
theorem apex_geom {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    b₁ + b₃ = b₂ + b₄ ∧ colz (b₁ + b₂ + b₃ + b₄) a b₁ b₂ = 0 := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34)
      (fun p hp => ?_) (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp))
    (k₂ b₁ (by simp))
  have hc := chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp))
    (k₃ b₂ (by simp))
  have hd := chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp))
    (k₄ b₄ (by simp))
  have he := chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp))
    (k₄ b₃ (by simp))
  refine ⟨?_, ?_⟩
  · have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by
      rw [hb, hc, hd, he]; abel
    have k := congrArg (fun z => z - (a + a)) this
    have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
    have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
    change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
    rw [l, m] at k
    exact k
  · have sq (o : ℝ²) (h : dist a o = r) : (o 0 - a 0) ^ 2 + (o 1 - a 1) ^ 2 = r ^ 2 := by
      rw [← h, dist_comm, dist_sq]
    have K := core (a 0) (a 1) (o₁ 0) (o₂ 0) (o₃ 0) (o₄ 0) (o₁ 1) (o₂ 1) (o₃ 1) (o₄ 1) r
      (sq o₁ (k₁ a (by simp))) (sq o₂ (k₂ a (by simp))) (sq o₃ (k₃ a (by simp)))
      (sq o₄ (k₄ a (by simp))) ((b₁ + b₂ + b₃ + b₄) 0) ((b₁ + b₂ + b₃ + b₄) 1)
      (by simp only [PiLp.add_apply]; rw [coord_of_sum hb 0, coord_of_sum hc 0,
        coord_of_sum he 0, coord_of_sum hd 0])
      (by simp only [PiLp.add_apply]; rw [coord_of_sum hb 1, coord_of_sum hc 1,
        coord_of_sum he 1, coord_of_sum hd 1])
    simp only [colz, sqx, sqy]
    rw [coord_of_sum hb 0, coord_of_sum hb 1, coord_of_sum hc 0, coord_of_sum hc 1]
    linear_combination K


/-- Collinearity determinant of three planar points. -/
def col3 (Z0 Z1 U0 U1 W0 W1 : ℝ) : ℝ := (U0 - Z0) * (W1 - Z1) - (U1 - Z1) * (W0 - Z0)

lemma col3_rep {Z0 Z1 U0 U1 W0 W1 X0 X1 Y0 Y1 : ℝ} (h : col3 Z0 Z1 U0 U1 W0 W1 = 0)
    (hX : (X0 = U0 ∧ X1 = U1) ∨ (X0 = W0 ∧ X1 = W1))
    (hY : (Y0 = U0 ∧ Y1 = U1) ∨ (Y0 = W0 ∧ Y1 = W1)) : col3 Z0 Z1 X0 X1 Y0 Y1 = 0 := by
  simp only [col3] at h ⊢
  rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · ring
  · exact h
  · linear_combination -h
  · ring

lemma col3_vert {U0 U1 W0 W1 Z0 Z1 X0 X1 Y0 Y1 : ℝ}
    (hZ : (Z0 = U0 ∧ Z1 = U1) ∨ (Z0 = W0 ∧ Z1 = W1))
    (hX : (X0 = U0 ∧ X1 = U1) ∨ (X0 = W0 ∧ X1 = W1))
    (hY : (Y0 = U0 ∧ Y1 = U1) ∨ (Y0 = W0 ∧ Y1 = W1)) : col3 Z0 Z1 X0 X1 Y0 Y1 = 0 := by
  simp only [col3]
  rcases hZ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

lemma colz_eq (M a x y : ℝ²) :
    colz M a x y = col3 (sqx M a) (sqy M a) (sqx M x) (sqy M x) (sqx M y) (sqy M y) := by
  simp only [colz, col3]

/-- In a parallelogram the four vertices have only two squares. -/
lemma sq_rep {b₁ b₂ b₃ b₄ : ℝ²} (par : b₁ + b₃ = b₂ + b₄) :
    ∀ x ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²),
      (sqx (b₁ + b₂ + b₃ + b₄) x = sqx (b₁ + b₂ + b₃ + b₄) b₁ ∧
        sqy (b₁ + b₂ + b₃ + b₄) x = sqy (b₁ + b₂ + b₃ + b₄) b₁) ∨
      (sqx (b₁ + b₂ + b₃ + b₄) x = sqx (b₁ + b₂ + b₃ + b₄) b₂ ∧
        sqy (b₁ + b₂ + b₃ + b₄) x = sqy (b₁ + b₂ + b₃ + b₄) b₂) := by
  have p0 := congrArg (fun z : ℝ² => z 0) par
  have p1 := congrArg (fun z : ℝ² => z 1) par
  simp only [PiLp.add_apply] at p0 p1
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  simp only [sqx, sqy, PiLp.add_apply]
  rcases hx with rfl | rfl | rfl | rfl
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩
  · left
    have e0 : 4 * x 0 - (b₁ 0 + b₂ 0 + x 0 + b₄ 0) = -(4 * b₁ 0 - (b₁ 0 + b₂ 0 + x 0 + b₄ 0)) := by
      linarith
    have e1 : 4 * x 1 - (b₁ 1 + b₂ 1 + x 1 + b₄ 1) = -(4 * b₁ 1 - (b₁ 1 + b₂ 1 + x 1 + b₄ 1)) := by
      linarith
    rw [e0, e1]; constructor <;> ring
  · right
    have e0 : 4 * x 0 - (b₁ 0 + b₂ 0 + b₃ 0 + x 0) = -(4 * b₂ 0 - (b₁ 0 + b₂ 0 + b₃ 0 + x 0)) := by
      linarith
    have e1 : 4 * x 1 - (b₁ 1 + b₂ 1 + b₃ 1 + x 1) = -(4 * b₂ 1 - (b₁ 1 + b₂ 1 + b₃ 1 + x 1)) := by
      linarith
    rw [e0, e1]; constructor <;> ring

lemma sum4 {b₁ b₂ b₃ b₄ : ℝ²} (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄) :
    ∑ z ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²), z = b₁ + b₂ + b₃ + b₄ := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  rw [sum_insert (by simp [d12, d13, d14]), sum_insert (by simp [d23, d24]),
    sum_pair d34]
  abel

/-- Apexes and vertices of a fan four-cycle lie on its hyperbola, in label-free form. -/
theorem on_hyp {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {Q : Finset ℝ²}
    (hQ : Q ∈ X.powersetCard 4) {a : ℝ²} (ha : a ∈ X) (haQ : a ∉ Q)
    (hc : ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧
      OnCircleOfRadius {a, b₂, b₃} r ∧ OnCircleOfRadius {a, b₃, b₄} r ∧
      OnCircleOfRadius {a, b₄, b₁} r) :
    (∀ x ∈ Q, ∀ y ∈ Q, colz (∑ z ∈ Q, z) a x y = 0) ∧
    (∀ v ∈ Q, ∀ x ∈ Q, ∀ y ∈ Q, colz (∑ z ∈ Q, z) v x y = 0) := by
  obtain ⟨r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := hc
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have d := distinct4 Q4
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun e => haQ (by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (by rw [e]; simp)
  obtain ⟨par, col⟩ := apex_geom gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4 d c12 c23 c34 c41
  rw [sum4 d]
  have rep := sq_rep par
  refine ⟨fun x hx y hy => ?_, fun v hv x hx y hy => ?_⟩
  · rw [colz_eq] at col ⊢
    exact col3_rep col (rep x hx) (rep y hy)
  · rw [colz_eq]
    exact col3_vert (rep v hv) (rep x hx) (rep y hy)

/-- The hyperbola of a parallelogram is a genuine conic. -/
lemma nondeg {b₁ b₂ b₃ b₄ : ℝ²} (par : b₁ + b₃ = b₂ + b₄) (d12 : b₁ ≠ b₂) (d23 : b₂ ≠ b₃) :
    (sqy (b₁ + b₂ + b₃ + b₄) b₁ - sqy (b₁ + b₂ + b₃ + b₄) b₂) ^ 2 +
      (sqx (b₁ + b₂ + b₃ + b₄) b₂ - sqx (b₁ + b₂ + b₃ + b₄) b₁) ^ 2 ≠ 0 := by
  have p0 := congrArg (fun z : ℝ² => z 0) par
  have p1 := congrArg (fun z : ℝ² => z 1) par
  simp only [PiLp.add_apply] at p0 p1
  have e4 : b₄ 0 = b₁ 0 + b₃ 0 - b₂ 0 := by linarith
  have f4 : b₄ 1 = b₁ 1 + b₃ 1 - b₂ 1 := by linarith
  have iden : (sqy (b₁ + b₂ + b₃ + b₄) b₁ - sqy (b₁ + b₂ + b₃ + b₄) b₂) ^ 2 +
      (sqx (b₁ + b₂ + b₃ + b₄) b₂ - sqx (b₁ + b₂ + b₃ + b₄) b₁) ^ 2 =
      256 * ((b₁ 0 - b₂ 0) ^ 2 + (b₁ 1 - b₂ 1) ^ 2) * ((b₂ 0 - b₃ 0) ^ 2 + (b₂ 1 - b₃ 1) ^ 2) := by
    simp only [sqx, sqy, PiLp.add_apply]
    rw [e4, f4]
    ring
  rw [iden]
  have n1 : (b₁ 0 - b₂ 0) ^ 2 + (b₁ 1 - b₂ 1) ^ 2 ≠ 0 := by
    intro h
    apply d12
    apply ext2
    · nlinarith [sq_nonneg (b₁ 0 - b₂ 0), sq_nonneg (b₁ 1 - b₂ 1)]
    · nlinarith [sq_nonneg (b₁ 0 - b₂ 0), sq_nonneg (b₁ 1 - b₂ 1)]
  have n2 : (b₂ 0 - b₃ 0) ^ 2 + (b₂ 1 - b₃ 1) ^ 2 ≠ 0 := by
    intro h
    apply d23
    apply ext2
    · nlinarith [sq_nonneg (b₂ 0 - b₃ 0), sq_nonneg (b₂ 1 - b₃ 1)]
    · nlinarith [sq_nonneg (b₂ 0 - b₃ 0), sq_nonneg (b₂ 1 - b₃ 1)]
  positivity

def cycP (a : ℝ²) (Q : Finset ℝ²) : Prop :=
  ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ OnCircleOfRadius {a, b₁, b₂} r ∧
    OnCircleOfRadius {a, b₂, b₃} r ∧ OnCircleOfRadius {a, b₃, b₄} r ∧
    OnCircleOfRadius {a, b₄, b₁} r

/-- Labelled data of a fan four-cycle: a parallelogram whose hyperbola is a genuine conic. -/
lemma label {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {Q : Finset ℝ²}
    (hQ : Q ∈ X.powersetCard 4) (w : ∃ a ∈ X, a ∉ Q ∧ cycP a Q) :
    ∃ b₁ b₂ : ℝ², b₁ ∈ Q ∧ b₂ ∈ Q ∧
      (sqy (∑ z ∈ Q, z) b₁ - sqy (∑ z ∈ Q, z) b₂) ^ 2 +
        (sqx (∑ z ∈ Q, z) b₂ - sqx (∑ z ∈ Q, z) b₁) ^ 2 ≠ 0 := by
  obtain ⟨a, ha, haQ, r, b₁, b₂, b₃, b₄, rfl, c12, c23, c34, c41⟩ := w
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have d := distinct4 Q4
  have h₁ : b₁ ∈ X := QX (by simp)
  have h₂ : b₂ ∈ X := QX (by simp)
  have h₃ : b₃ ∈ X := QX (by simp)
  have h₄ : b₄ ∈ X := QX (by simp)
  have a1 : a ≠ b₁ := fun e => haQ (by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (by rw [e]; simp)
  obtain ⟨par, -⟩ := apex_geom gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4 d c12 c23 c34 c41
  refine ⟨b₁, b₂, by simp, by simp, ?_⟩
  rw [sum4 d]
  exact nondeg par d.1 d.2.2.2.1

end OMA.FanHyperbolaB
open Erdos827 EuclideanGeometry Finset OMA.FanHyperbolaB
open scoped Classical

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H2_R1_H4_R1.H3 := by
  intro X gp apex Bases ap Q h
  obtain ⟨hQ,a,ha⟩ := mem_filter.mp h
  have w : ∃ x ∈ X, x ∉ Q ∧ cycP x Q := ⟨a,mem_filter.mp ha⟩
  obtain ⟨b,c,hb,hc,nd⟩ := label gp hQ w
  let M := ∑ x ∈ Q, x
  let P := X.filter (fun a => a ∉ Q ∧ cycP a Q)
  have QX := (mem_powersetCard.mp hQ).1
  have Q4 := (mem_powersetCard.mp hQ).2
  have dis : Disjoint P Q := Finset.disjoint_left.mpr (fun _ hx => (mem_filter.mp hx).2.1)
  refine ⟨P ∪ Q, union_subset (show P ⊆ X from filter_subset _ _) QX, ?_, M,
    sqy M b-sqy M c, sqx M c-sqx M b, sqy M b*sqx M c-sqx M b*sqy M c, nd, ?_⟩
  · rw [card_union_of_disjoint dis,Q4]
    exact le_rfl
  intro p hp
  have eq : colz M p b c = 0 := by
    rcases mem_union.mp hp with h|h
    · obtain ⟨hx,hn,ha⟩ := mem_filter.mp h
      exact (on_hyp gp hQ hx hn ha).1 _ hb _ hc
    · obtain ⟨a,ha,hn,hw⟩ := w
      exact (on_hyp gp hQ ha hn hw).2 p h _ hb _ hc
  unfold colz sqx sqy at eq
  unfold sqx sqy
  linear_combination eq
