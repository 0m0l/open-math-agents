import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1
import Mathlib

/-
An infinitesimal rotation of a Clifford curvature tensor in each direction, with the cyclic
(second Bianchi) identity, is zero: even dimension n >= 6, n different from 8 and 16.

Proved here: the action of a skew matrix A on the curvature tensor only moves the complex
structures, by K = J A - A J, so the constant a and the tensor R disappear. The cases with no
or one complex structure are proved in every dimension. Two complex structures are completed to
a quaternionic triple with coefficient zero.

Remaining hypotheses:
* H1: a quaternionic triple (one of the products of two structures is plus or minus the third).
* H2: at least three structures, and not a quaternionic triple.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1

/-- Three complex structures that form a quaternionic triple up to sign, with any coefficients:
a cyclic family of infinitesimal rotations is zero. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ∀ (c : Fin 3 → ℝ) (J : Fin 3 → Matrix (Fin n) (Fin n) ℝ)
      (A : Fin n → Matrix (Fin n) (Fin n) ℝ)
      (D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
      (∀ s, (J s).transpose = -J s) →
      (∀ s, J s * J s = -1) →
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) →
      (∃ s t r, s ≠ t ∧ t ≠ r ∧ s ≠ r ∧ (J s * J t = J r ∨ J s * J t = -J r)) →
      (∀ q, (A q).transpose = -A q) →
      (∀ q i j k l, D q i j k l =
        ∑ s, c s * ((J s * A q - A q * J s) i l * J s j k + J s i l * (J s * A q - A q * J s) j k -
          ((J s * A q - A q * J s) j l * J s i k + J s j l * (J s * A q - A q * J s) i k) -
          2 * ((J s * A q - A q * J s) i j * J s k l + J s i j * (J s * A q - A q * J s) k l))) →
      (∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) →
      ∀ q i j k l, D q i j k l = 0

/-- At least three anticommuting complex structures that are not a quaternionic triple: a cyclic
family of infinitesimal rotations is zero. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → n ≠ 8 → n ≠ 16 → ∀ (m : ℕ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin n) (Fin n) ℝ)
      (A : Fin n → Matrix (Fin n) (Fin n) ℝ)
      (D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ),
      3 ≤ m →
      (∀ s, (J s).transpose = -J s) →
      (∀ s, J s * J s = -1) →
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) →
      (m = 3 → ∀ s t r, s ≠ t → t ≠ r → s ≠ r → J s * J t ≠ J r ∧ J s * J t ≠ -J r) →
      (∀ q, (A q).transpose = -A q) →
      (∀ q i j k l, D q i j k l =
        ∑ s, c s * ((J s * A q - A q * J s) i l * J s j k + J s i l * (J s * A q - A q * J s) j k -
          ((J s * A q - A q * J s) j l * J s i k + J s j l * (J s * A q - A q * J s) i k) -
          2 * ((J s * A q - A q * J s) i j * J s k l + J s i j * (J s * A q - A q * J s) k l))) →
      (∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) →
      ∀ q i j k l, D q i j k l = 0

open scoped BigOperators
open Matrix

variable {n m : ℕ}

/-- The action of a skew matrix on a Clifford curvature tensor. -/
lemma act_phi {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.transpose = -A) (a : ℝ) (c : Fin m → ℝ)
    (J : Fin m → Matrix (Fin n) (Fin n) ℝ) {R : Fin n → Fin n → Fin n → Fin n → ℝ}
    (hR : ∀ i j k l, R i j k l = a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
        (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)))
    (i j k l : Fin n) :
    ∑ w, (A w i * R w j k l + A w j * R i w k l + A w k * R i j w l + A w l * R i j k w) =
      ∑ s, c s * ((J s * A - A * J s) i l * J s j k + J s i l * (J s * A - A * J s) j k -
        ((J s * A - A * J s) j l * J s i k + J s j l * (J s * A - A * J s) i k) -
        2 * ((J s * A - A * J s) i j * J s k l + J s i j * (J s * A - A * J s) k l)) := by
  have sk : ∀ i j, A i j = -A j i := fun i j => by
    have := congrFun (congrFun hA j) i
    simpa using this
  have e1 : ∀ (M : Matrix (Fin n) (Fin n) ℝ) i l, ∑ w, A w i * M w l + ∑ w, A w l * M i w =
      (M * A - A * M) i l := by
    intro M i l
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun w _ => by rw [sk w i]; ring
  have e2 : ∀ i l, ∑ w, A w i * (if w = l then (1 : ℝ) else 0) +
      ∑ w, A w l * (if i = w then 1 else 0) = 0 := by
    intro i l
    simp [sk l i]
  have h0 : ∑ w, (A w i * R w j k l + A w j * R i w k l + A w k * R i j w l + A w l * R i j k w) =
      a * ((∑ w, A w i * (if w = l then (1 : ℝ) else 0) + ∑ w, A w l * (if i = w then 1 else 0)) *
          (if j = k then 1 else 0) +
        (if i = l then 1 else 0) * (∑ w, A w j * (if w = k then (1 : ℝ) else 0) +
          ∑ w, A w k * (if j = w then 1 else 0)) -
        ((∑ w, A w j * (if w = l then (1 : ℝ) else 0) + ∑ w, A w l * (if j = w then 1 else 0)) *
          (if i = k then 1 else 0) +
        (if j = l then 1 else 0) * (∑ w, A w i * (if w = k then (1 : ℝ) else 0) +
          ∑ w, A w k * (if i = w then 1 else 0)))) +
      ∑ s, c s * ((∑ w, A w i * J s w l + ∑ w, A w l * J s i w) * J s j k +
        J s i l * (∑ w, A w j * J s w k + ∑ w, A w k * J s j w) -
        ((∑ w, A w j * J s w l + ∑ w, A w l * J s j w) * J s i k +
        J s j l * (∑ w, A w i * J s w k + ∑ w, A w k * J s i w)) -
        2 * ((∑ w, A w i * J s w j + ∑ w, A w j * J s i w) * J s k l +
        J s i j * (∑ w, A w k * J s w l + ∑ w, A w l * J s k w))) := by
    simp only [← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hR, mul_add, Finset.mul_sum]
    have e4 : ∀ p q r t x y z v : ℝ, p + x + (q + y) + (r + z) + (t + v) =
      (p + q + r + t) + (x + y + z + v) := by intros; ring
    rw [e4]
    congr 1
    · ring
    · simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
  rw [h0]
  simp only [e2, e1]
  simp

lemma lin0 {f : (Fin n → ℝ) →ₗ[ℝ] ℝ} (h : ∀ i, f (Pi.single i 1) = 0) (x : Fin n → ℝ) :
    f x = 0 := by
  have : f = 0 := LinearMap.pi_ext' fun i => by
    ext
    simpa using h i
  rw [this, LinearMap.zero_apply]

lemma lin1 {f : (Fin n → ℝ) → ℝ} (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (r : ℝ) x, f (r • x) = r * f x) (h : ∀ i, f (Pi.single i 1) = 0) (x : Fin n → ℝ) :
    f x = 0 :=
  lin0 (f := { toFun := f, map_add' := ha, map_smul' := hs }) h x

lemma ext5 {F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (a1 : ∀ x y p q r b, F (x + y) p q r b = F x p q r b + F y p q r b)
    (a2 : ∀ x p y q r b, F x (p + y) q r b = F x p q r b + F x y q r b)
    (a3 : ∀ x p q y r b, F x p (q + y) r b = F x p q r b + F x p y r b)
    (a4 : ∀ x p q r y b, F x p q (r + y) b = F x p q r b + F x p q y b)
    (a5 : ∀ x p q r b y, F x p q r (b + y) = F x p q r b + F x p q r y)
    (s1 : ∀ (t : ℝ) x p q r b, F (t • x) p q r b = t * F x p q r b)
    (s2 : ∀ (t : ℝ) x p q r b, F x (t • p) q r b = t * F x p q r b)
    (s3 : ∀ (t : ℝ) x p q r b, F x p (t • q) r b = t * F x p q r b)
    (s4 : ∀ (t : ℝ) x p q r b, F x p q (t • r) b = t * F x p q r b)
    (s5 : ∀ (t : ℝ) x p q r b, F x p q r (t • b) = t * F x p q r b)
    (h : ∀ l i j k w, F (Pi.single l 1) (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)
      (Pi.single w 1) = 0) (x p q r b : Fin n → ℝ) : F x p q r b = 0 :=
  lin1 (f := fun x => F x p q r b) (fun _ _ => a1 _ _ _ _ _ _) (fun _ _ => s1 _ _ _ _ _ _)
    (fun l => lin1 (f := fun p => F _ p q r b) (fun _ _ => a2 _ _ _ _ _ _)
      (fun _ _ => s2 _ _ _ _ _ _)
      (fun i => lin1 (f := fun q => F _ _ q r b) (fun _ _ => a3 _ _ _ _ _ _)
        (fun _ _ => s3 _ _ _ _ _ _)
        (fun j => lin1 (f := fun r => F _ _ _ r b) (fun _ _ => a4 _ _ _ _ _ _)
          (fun _ _ => s4 _ _ _ _ _ _)
          (fun k => lin1 (f := fun b => F _ _ _ _ b) (fun _ _ => a5 _ _ _ _ _ _)
            (fun _ _ => s5 _ _ _ _ _ _) (fun w => h l i j k w) b) r) q) p) x

/-- The cyclic identity for one complex structure, on vectors. -/
lemma vec (J : Matrix (Fin n) (Fin n) ℝ) (K : Fin n → Matrix (Fin n) (Fin n) ℝ)
    {D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hD : ∀ q i j k l, D q i j k l = K q i l * J j k + J i l * K q j k -
        (K q j l * J i k + J j l * K q i k) - 2 * (K q i j * J k l + J i j * K q k l))
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) :
    ∃ (w : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ)
      (κ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ),
      (∀ u v, w u v = u ⬝ᵥ J *ᵥ v) ∧ (∀ x u v, κ x u v = ∑ l, x l * (u ⬝ᵥ K l *ᵥ v)) ∧
      ∀ x p q r b, (κ x p b * w q r + w p b * κ x q r - (κ x q b * w p r + w q b * κ x p r) -
          2 * (κ x p q * w r b + w p q * κ x r b)) +
        (κ p q b * w x r + w q b * κ p x r - (κ p x b * w q r + w x b * κ p q r) -
          2 * (κ p q x * w r b + w q x * κ p r b)) +
        (κ q x b * w p r + w x b * κ q p r - (κ q p b * w x r + w p b * κ q x r) -
          2 * (κ q x p * w r b + w x p * κ q r b)) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ u v, w u v = u ⬝ᵥ J *ᵥ v :=
    ⟨Matrix.toBilin' J, fun u v => Matrix.toBilin'_apply' J u v⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ,
      ∀ x u v, κ x u v = ∑ l, x l * (u ⬝ᵥ K l *ᵥ v) := by
    refine ⟨∑ l, (LinearMap.proj l : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight (Matrix.toBilin' (K l)),
      fun x u v => ?_⟩
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => congrArg _ (Matrix.toBilin'_apply' (K l) u v)
  refine ⟨w, κ, hw, hκ, ?_⟩
  have w1 : ∀ i j, w (Pi.single i 1) (Pi.single j 1) = J i j := fun i j => by
    rw [hw]; simp
  have k1 : ∀ l i j, κ (Pi.single l 1) (Pi.single i 1) (Pi.single j 1) = K l i j :=
    fun l i j => by
      rw [hκ]
      simp [Pi.single_apply]
  refine ext5 (F := fun x p q r b =>
      (κ x p b * w q r + w p b * κ x q r - (κ x q b * w p r + w q b * κ x p r) -
          2 * (κ x p q * w r b + w p q * κ x r b)) +
        (κ p q b * w x r + w q b * κ p x r - (κ p x b * w q r + w x b * κ p q r) -
          2 * (κ p q x * w r b + w q x * κ p r b)) +
        (κ q x b * w p r + w x b * κ q p r - (κ q p b * w x r + w p b * κ q x r) -
          2 * (κ q x p * w r b + w x p * κ q r b))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 5 (intros; simp only [map_add, LinearMap.add_apply]; ring)
  iterate 5 (intros; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
  intro l i j k b
  simp only [w1, k1]
  have h := hB l i j k b
  simp only [hD] at h
  exact h

/-- One complex structure: the cyclic identity forces K to vanish. -/
lemma one {J : Matrix (Fin n) (Fin n) ℝ} (hJ : J.transpose = -J) (hJJ : J * J = -1)
    {K : Fin n → Matrix (Fin n) (Fin n) ℝ} (hK : ∀ q, (K q).transpose = -K q)
    (hKJ : ∀ q, K q * J = -(J * K q)) {D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ}
    (hD : ∀ q i j k l, D q i j k l = K q i l * J j k + J i l * K q j k -
        (K q j l * J i k + J j l * K q i k) - 2 * (K q i j * J k l + J i j * K q k l))
    (hB : ∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) (q : Fin n) : K q = 0 := by
  obtain ⟨w, κ, hw, hκ, B⟩ := vec J K hD hB
  have sd : ∀ {A : Matrix (Fin n) (Fin n) ℝ}, A.transpose = -A → ∀ u v,
      u ⬝ᵥ A *ᵥ v = -(v ⬝ᵥ A *ᵥ u) := by
    intro A hA u v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  have ws : ∀ u v, w u v = -w v u := fun u v => by rw [hw, hw]; exact sd hJ u v
  have ks : ∀ x u v, κ x u v = -κ x v u := fun x u v => by
    rw [hκ, hκ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [sd (hK l) u v]; ring
  have wJ : ∀ u v, w u (J *ᵥ v) = -(u ⬝ᵥ v) := fun u v => by
    rw [hw, Matrix.mulVec_mulVec, hJJ, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg]
  have kJ : ∀ x u v, κ x u (J *ᵥ v) = κ x (J *ᵥ u) v := fun x u v => by
    rw [hκ, hκ]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [Matrix.mulVec_mulVec, hKJ, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec,
      sd hJ u, neg_neg, dotProduct_comm]
  have k0 : ∀ x u, κ x u u = 0 := fun x u => by linarith [ks x u u]
  have w0 : ∀ u, w u u = 0 := fun u => by linarith [ws u u]
  have kJ0 : ∀ x u, κ x u (J *ᵥ u) = 0 := fun x u => by linarith [kJ x u u, ks x u (J *ᵥ u)]
  have pos : ∀ u : Fin n → ℝ, u ≠ 0 → u ⬝ᵥ u ≠ 0 := fun u hu h => hu (dotProduct_self_eq_zero.1 h)
  -- the diagonal part vanishes
  have d1 : ∀ x u, u ⬝ᵥ x = 0 → w u x = 0 → κ x u x = 0 := by
    intro x u h1 h2
    by_cases hu : u = 0
    · rw [hu]; simp
    have h := B (J *ᵥ u) x u u x
    have e1 := ws x u
    have e2 := wJ x u
    have e3 := wJ u u
    have e4 := ws (J *ᵥ u) x
    have e5 := ws (J *ᵥ u) u
    have e6 := w0 x
    have e7 := w0 u
    rw [dotProduct_comm] at h1
    rw [h1, neg_zero] at e2
    rw [h2, neg_zero] at e1
    rw [e2, neg_zero] at e4
    rw [e3, neg_neg] at e5
    have e8 := ks x u x
    simp only [e1, e2, e3, e4, e5, e6, e7, h2, k0] at h
    have h3 : κ x u x * (u ⬝ᵥ u) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_right (pos u hu)
  have d2 : ∀ x u, κ x u x = 0 := by
    intro x u
    by_cases hx : x = 0
    · rw [hx]; simp
    have hp := pos x hx
    have h := d1 x (u - ((u ⬝ᵥ x) / (x ⬝ᵥ x)) • x - ((w u x) / (x ⬝ᵥ x)) • (J *ᵥ x)) (by
        have e1 : J *ᵥ x ⬝ᵥ x = 0 := by
          rw [dotProduct_comm, ← hw]; exact w0 x
        rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, e1]
        simp only [smul_eq_mul]
        field_simp
        ring) (by
        have e1 : w (J *ᵥ x) x = x ⬝ᵥ x := by rw [ws, wJ, neg_neg]
        simp only [map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply, smul_eq_mul, e1, w0]
        rw [div_mul_cancel₀ _ hp]
        ring)
    have e1 : κ x (J *ᵥ x) x = 0 := by rw [ks, kJ0, neg_zero]
    simpa only [map_sub, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, e1, k0, mul_zero, sub_zero] using h
  have d3 : ∀ x y u, κ x u y = -κ y u x := by
    intro x y u
    have h := d2 (x + y) u
    simp only [map_add, LinearMap.add_apply, d2] at h
    linarith
  -- the totally skew part vanishes
  have d4 : ∀ z u x, κ z u x * w u x = 0 := by
    intro z u x
    have h := B z x u u x
    have e1 := ws x u
    have e2 := ks z x u
    have e3 : κ x u z = -κ z u x := d3 x z u
    have e4 : κ x z u = κ z u x := by rw [ks, e3, neg_neg]
    have e5 : κ u z x = -κ z u x := by rw [ks, d3 u z x, e2, neg_neg]
    have e9 := d2 x u
    have e10 := d2 u x
    have e11 : κ u u x = 0 := by rw [ks, e10, neg_zero]
    simp only [k0, w0, e1, e2, e3, e4, e5, e9, e10, e11] at h
    linarith
  have d5 : ∀ z u x, κ z u x = 0 := by
    intro z u x
    by_cases hu : u = 0
    · rw [hu]; simp
    have h1 := d4 z u x
    have h2 := d4 z u (x + J *ᵥ u)
    simp only [map_add, kJ0, wJ, add_zero] at h2
    have h3 : κ z u x * (u ⬝ᵥ u) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_right (pos u hu)
  ext i j
  have h := d5 (Pi.single q 1) (Pi.single i 1) (Pi.single j 1)
  rw [hκ] at h
  simpa [Pi.single_apply] using h


theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2
  intro n hn he hn8 hn16 m a c J R A D hJ1 hJ2 hJ3 hR hA hD hB
  have hD' := fun q i j k l => (hD q i j k l).trans (act_phi (hA q) a c J hR i j k l)
  have hs : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
  rcases hs with rfl | rfl | rfl | hm
  · intro q i j k l
    rw [hD']
    simp
  · by_cases hc : c 0 = 0
    · intro q i j k l
      rw [hD']
      simp [hc]
    · have hK := one (hJ1 0) (hJ2 0) (K := fun q => J 0 * A q - A q * J 0)
        (fun q => by
          simp only [Matrix.transpose_sub, Matrix.transpose_mul, hA, hJ1]
          noncomm_ring)
        (fun q => by
          calc (J 0 * A q - A q * J 0) * J 0 = J 0 * A q * J 0 - A q * (J 0 * J 0) := by
                noncomm_ring
            _ = -((J 0 * J 0) * A q - J 0 * A q * J 0) := by rw [hJ2]; noncomm_ring
            _ = -(J 0 * (J 0 * A q - A q * J 0)) := by noncomm_ring)
        (D := fun q i j k l => (c 0)⁻¹ * D q i j k l)
        (fun q i j k l => by
          simp only [hD', Fin.sum_univ_one]
          rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
        (fun q i j k l => by linear_combination (c 0)⁻¹ * hB q i j k l)
      intro q i j k l
      simp only [hD', Fin.sum_univ_one, hK q]
      simp
  · have h01 : J 0 * J 1 = -(J 1 * J 0) := hJ3 0 1 (by decide)
    have e0 : J 0 * (J 0 * J 1) = -J 1 := by rw [← mul_assoc, hJ2]; simp
    have e1 : (J 0 * J 1) * J 0 = J 1 := by
      rw [h01, neg_mul, mul_assoc, hJ2]; simp
    have e2 : J 1 * (J 0 * J 1) = J 0 := by
      rw [h01, mul_neg, ← mul_assoc, hJ2]; simp
    have e3 : (J 0 * J 1) * J 1 = -J 0 := by rw [mul_assoc, hJ2]; simp
    refine h1 n hn he ![c 0, c 1, 0] ![J 0, J 1, J 0 * J 1] A D ?_ ?_ ?_
      ⟨0, 1, 2, by decide, by decide, by decide, Or.inl rfl⟩ hA ?_ hB
    · intro s
      fin_cases s
      · exact hJ1 0
      · exact hJ1 1
      · change (J 0 * J 1).transpose = -(J 0 * J 1)
        rw [Matrix.transpose_mul, hJ1, hJ1, neg_mul_neg, h01, neg_neg]
    · intro s
      fin_cases s
      · exact hJ2 0
      · exact hJ2 1
      · change (J 0 * J 1) * (J 0 * J 1) = -1
        rw [← mul_assoc, e1, hJ2]
    · intro s t hst
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact h01
      · change J 0 * (J 0 * J 1) = -((J 0 * J 1) * J 0)
        rw [e0, e1]
      · exact hJ3 1 0 (by decide)
      · exact absurd rfl hst
      · change J 1 * (J 0 * J 1) = -((J 0 * J 1) * J 1)
        rw [e2, e3, neg_neg]
      · change (J 0 * J 1) * J 0 = -(J 0 * (J 0 * J 1))
        rw [e0, e1, neg_neg]
      · change (J 0 * J 1) * J 1 = -(J 1 * (J 0 * J 1))
        rw [e2, e3]
      · exact absurd rfl hst
    · intro q i j k l
      rw [hD', Fin.sum_univ_two, Fin.sum_univ_three]
      simp
  · by_cases hq : m = 3 → ∀ s t r, s ≠ t → t ≠ r → s ≠ r → J s * J t ≠ J r ∧ J s * J t ≠ -J r
    · exact h2 n hn he hn8 hn16 m c J A D hm hJ1 hJ2 hJ3 hq hA hD' hB
    · push Not at hq
      obtain ⟨rfl, s, t, r, hst, htr, hsr, h⟩ := hq
      refine h1 n hn he c J A D hJ1 hJ2 hJ3 ⟨s, t, r, hst, htr, hsr, ?_⟩ hA hD' hB
      by_cases h' : J s * J t = J r
      · exact Or.inl h'
      · exact Or.inr (h h')

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H3_R1_H3_R1
