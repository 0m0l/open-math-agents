import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1
import Mathlib

/-
Dimension 16, Clifford case: a metric whose curvature has this structure at each point and a constant
Jacobi spectrum has parallel curvature.

Proved here: the second Bianchi identity for the chart formulas, and the passage from the chart
formulas to an orthonormal frame at one point. The covariant derivative of the curvature becomes a
family D of algebraic tensors with a cyclic identity.

Remaining hypotheses: H1 is differential (the derivative of the curvature is an infinitesimal
rotation). The other hypotheses are linear algebra in dimension 16.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H2_R1

open Manifold
open scoped Manifold ContDiff BigOperators
open OMA.S_wp_osserman_conjecture
open OMA.R_wp_osserman_conjecture_R2_H3_R1

/-- With a Clifford structure at each point of an open set in dimension 16 and constant Jacobi
characteristic polynomial, in an orthonormal frame E at x the covariant derivative of the curvature in
each frame direction is the action of a skew symmetric matrix on the curvature. -/
def H1 : Prop :=
  ∀ (U : Set (Model 16)) (G : Model 16 → Matrix (Fin 16) (Fin 16) ℝ) (P : Polynomial ℝ),
    IsOpen U → (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) →
    (∀ x i j, G x i j = G x j i) →
    (∀ x ∈ U, ∀ c : Fin 16 → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j) →
    (∀ x ∈ U, ∀ u : Model 16, (∑ i, ∑ j, u i * u j * G x i j) = 1 →
      (jacobi G x u).charpoly = P) →
    (∀ x ∈ U, ∃ E : Matrix (Fin 16) (Fin 16) ℝ, E.transpose * G x * E = 1 ∧
      ∃ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 16) (Fin 16) ℝ),
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b l *
          ∑ d, G x d b * curvature G x d p q r) =
        a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) →
    ∀ x ∈ U, ∀ E : Matrix (Fin 16) (Fin 16) ℝ, E.transpose * G x * E = 1 → ∀ v : Fin 16,
      ∃ A : Matrix (Fin 16) (Fin 16) ℝ, A.transpose = -A ∧ ∀ i j k l,
        (∑ u, E u v * ∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b l *
          ∑ d, G x d b * covariantCurvature G x d u p q r) =
        ∑ w, (A w i * (∑ p, ∑ q, ∑ r, ∑ b, E p w * E q j * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) +
            A w j * (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q w * E r k * E b l *
              ∑ d, G x d b * curvature G x d p q r) +
            A w k * (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r w * E b l *
              ∑ d, G x d b * curvature G x d p q r) +
            A w l * (∑ p, ∑ q, ∑ r, ∑ b, E p i * E q j * E r k * E b w *
              ∑ d, G x d b * curvature G x d p q r))

/-- At most five complex structures. A family D of infinitesimal rotations of a Clifford curvature
tensor R in dimension 16, one for each direction, with the second Bianchi identity is zero. -/
def H2 : Prop :=
  ∀ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 16) (Fin 16) ℝ)
      (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (A : Fin 16 → Matrix (Fin 16) (Fin 16) ℝ)
      (D : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ),
      m ≤ 5 →
      (∀ s, (J s).transpose = -J s) →
      (∀ s, J s * J s = -1) →
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) →
      (∀ i j k l, R i j k l =
          a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) →
      (∀ q, (A q).transpose = -A q) →
      (∀ q i j k l, D q i j k l =
        ∑ p, (A q p i * R p j k l + A q p j * R i p k l + A q p k * R i j p l + A q p l * R i j k p)) →
      (∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) →
      ∀ q i j k l, D q i j k l = 0

/-- At least six complex structures. A family D of infinitesimal rotations of a Clifford curvature
tensor R in dimension 16, one for each direction, with the second Bianchi identity is zero. -/
def H3 : Prop :=
  ∀ (m : ℕ) (a : ℝ) (c : Fin m → ℝ) (J : Fin m → Matrix (Fin 16) (Fin 16) ℝ)
      (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (A : Fin 16 → Matrix (Fin 16) (Fin 16) ℝ)
      (D : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ),
      6 ≤ m →
      (∀ s, (J s).transpose = -J s) →
      (∀ s, J s * J s = -1) →
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) →
      (∀ i j k l, R i j k l =
          a * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
            (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
          ∑ s, c s * (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) →
      (∀ q, (A q).transpose = -A q) →
      (∀ q i j k l, D q i j k l =
        ∑ p, (A q p i * R p j k l + A q p j * R i p k l + A q p k * R i j p l + A q p l * R i j k p)) →
      (∀ q i j k l, D q i j k l + D i j q k l + D j q i k l = 0) →
      ∀ q i j k l, D q i j k l = 0

variable {n : ℕ}

lemma cd_curv {f g : Model n → ℝ} {p q r s : Fin n → Model n → ℝ} {x : Model n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hp : ∀ b, DifferentiableAt ℝ (p b) x) (hq : ∀ b, DifferentiableAt ℝ (q b) x)
    (hr : ∀ b, DifferentiableAt ℝ (r b) x) (hs : ∀ b, DifferentiableAt ℝ (s b) x) (l : Fin n) :
    coordinateDerivative l (fun y => f y - g y + ∑ b, (p b y * q b y - r b y * s b y)) x =
      coordinateDerivative l f x - coordinateDerivative l g x +
        ∑ b, ((p b x * coordinateDerivative l (q b) x + coordinateDerivative l (p b) x * q b x) -
          (r b x * coordinateDerivative l (s b) x + coordinateDerivative l (r b) x * s b x)) := by
  unfold coordinateDerivative
  have h' : fderiv ℝ (fun y => f y - g y + ∑ b, (p b y * q b y - r b y * s b y)) x = _ :=
    ((hf.hasFDerivAt.sub hg.hasFDerivAt).add (HasFDerivAt.fun_sum (u := Finset.univ)
      (fun b _ => ((hp b).hasFDerivAt.mul (hq b).hasFDerivAt).sub
        ((hr b).hasFDerivAt.mul (hs b).hasFDerivAt)))).fderiv
  rw [h', add_apply, sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

/-- The second Bianchi identity for the chart formulas. -/
lemma bianchi2 {G : Model n → Matrix (Fin n) (Fin n) ℝ} {U : Set (Model n)}
    (h : IsOpen U ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) ∧
      (∀ x i j, G x i j = G x j i) ∧
      ∀ x ∈ U, ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * G x i j)
    {x : Model n} (hx : x ∈ U) (a l i j k : Fin n) :
    covariantCurvature G x a l i j k + covariantCurvature G x a i j l k +
      covariantCurvature G x a j l i k = 0 := by
  have hU := h.1
  have sm := fun a i j => loc_chr_smooth h a i j
  have dC : ∀ a b c, DifferentiableAt ℝ (fun y => christoffel G y a b c) x :=
    fun a b c => cd_diff hU (sm a b c) hx
  have dD : ∀ l a b c, DifferentiableAt ℝ
      (fun y => coordinateDerivative l (fun z => christoffel G z a b c) y) x :=
    fun l a b c => cd_diff hU (cd_smooth hU (sm a b c) l) hx
  obtain ⟨g, hg⟩ : ∃ g : Fin n → Matrix (Fin n) (Fin n) ℝ, ∀ i a b, g i a b =
    christoffel G x a i b := ⟨fun i a b => christoffel G x a i b, fun _ _ _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ, ∀ l i a b, d l i a b =
    coordinateDerivative l (fun y => christoffel G y a i b) x :=
      ⟨fun l i a b => coordinateDerivative l (fun y => christoffel G y a i b) x, fun _ _ _ _ => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n → Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ, ∀ l i j a b, e l i j a b =
    coordinateDerivative l (fun y => coordinateDerivative i (fun z => christoffel G z a j b) y) x :=
      ⟨fun l i j a b => coordinateDerivative l
        (fun y => coordinateDerivative i (fun z => christoffel G z a j b) y) x,
        fun _ _ _ _ _ => rfl⟩
  have es : ∀ l i j, e l i j = e i l j := by
    intro l i j
    ext a b
    rw [he, he]
    exact cd_comm hU (sm a j b) hx i l
  have hO : ∀ i j a b, curvature G x a i j b = (d i j - d j i + (g i * g j - g j * g i)) a b := by
    intro i j a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, hg, hd, curvature,
      Finset.sum_sub_distrib]
  have hdO : ∀ l i j a b, coordinateDerivative l (fun y => curvature G y a i j b) x =
      (e l i j - e l j i + (g i * d l j + d l i * g j - (g j * d l i + d l j * g i))) a b := by
    intro l i j a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, hg, hd, he,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact cd_curv (dD i a j b) (dD j a i b) (fun c => dC a i c) (fun c => dC c j b)
      (fun c => dC a j c) (fun c => dC c i b) l
  have hc : ∀ l i j, covariantCurvature G x a l i j k =
      ((e l i j - e l j i + (g i * d l j + d l i * g j - (g j * d l i + d l j * g i))) +
        (g l * (d i j - d j i + (g i * g j - g j * g i)) -
          (d i j - d j i + (g i * g j - g j * g i)) * g l)) a k -
        ∑ b, (christoffel G x b l i * curvature G x a b j k +
          christoffel G x b l j * curvature G x a i b k) := by
    intro l i j
    unfold covariantCurvature
    have key : ∀ X Y Z : Matrix (Fin n) (Fin n) ℝ, (X + (Y * Z - Z * Y)) a k =
        X a k + ∑ b, (Y a b * Z b k - Z a b * Y b k) := by
      intro X Y Z
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib]
    rw [hdO, key]
    refine Eq.trans (congrArg _ ?_) (add_sub_assoc _ _ _).symm
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hO, ← hO, hg, hg]
    ring
  have hz : (∑ b, (christoffel G x b l i * curvature G x a b j k +
          christoffel G x b l j * curvature G x a i b k)) +
      (∑ b, (christoffel G x b i j * curvature G x a b l k +
          christoffel G x b i l * curvature G x a j b k)) +
      (∑ b, (christoffel G x b j l * curvature G x a b i k +
          christoffel G x b j i * curvature G x a l b k)) = 0 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [loc_chr_symm h hx b i l, loc_chr_symm h hx b j l, loc_chr_symm h hx b j i,
      curv_anti x a j b k, curv_anti x a i b k, curv_anti x a l b k]
    ring
  have hm : ((e l i j - e l j i + (g i * d l j + d l i * g j - (g j * d l i + d l j * g i))) +
        (g l * (d i j - d j i + (g i * g j - g j * g i)) -
          (d i j - d j i + (g i * g j - g j * g i)) * g l)) +
      ((e i j l - e i l j + (g j * d i l + d i j * g l - (g l * d i j + d i l * g j))) +
        (g i * (d j l - d l j + (g j * g l - g l * g j)) -
          (d j l - d l j + (g j * g l - g l * g j)) * g i)) +
      ((e j l i - e j i l + (g l * d j i + d j l * g i - (g i * d j l + d j i * g l))) +
        (g j * (d l i - d i l + (g l * g i - g i * g l)) -
          (d l i - d i l + (g l * g i - g i * g l)) * g j)) = 0 := by
    rw [es l i j, es l j i, es i j l]
    noncomm_ring
  have hm' := congrFun (congrFun hm a) k
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.zero_apply] at hm'
  rw [hc, hc, hc]
  linarith


/-- A cyclic identity in the first three indices is preserved by a change of frame. -/
lemma cyc_frame {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (Y : Fin n → Fin n → Fin n → ℝ)
    (hY : ∀ u p q, Y u p q + Y p q u + Y q u p = 0) (v i j : Fin n) :
    (∑ u, ∑ p, ∑ q, E u v * E p i * E q j * Y u p q) +
      (∑ u, ∑ p, ∑ q, E u i * E p j * E q v * Y u p q) +
      (∑ u, ∑ p, ∑ q, E u j * E p v * E q i * Y u p q) = 0 := by
  have r1 : ∀ f : Fin n → Fin n → Fin n → ℝ, ∑ u, ∑ p, ∑ q, f u p q = ∑ u, ∑ p, ∑ q, f p q u := by
    intro f
    calc ∑ u, ∑ p, ∑ q, f u p q = ∑ u, ∑ q, ∑ p, f u p q :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q, ∑ u, ∑ p, f u p q := Finset.sum_comm
  rw [r1 fun u p q => E u i * E p j * E q v * Y u p q,
    r1 fun u p q => E u j * E p v * E q i * Y u p q,
    r1 fun u p q => E p j * E q v * E u i * Y p q u]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by
    linear_combination E u v * E p i * E q j * hY u p q

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H3_R1.H2 := by
  intro h1 h2 h3 U G P hU hG hs hp hP hC x hx a l i j k
  obtain ⟨E, hE, m, b, c, J, hJ1, hJ2, hJ3, hR⟩ := hC x hx
  have hEF : E * (E.transpose * G x) = 1 := mul_eq_one_comm.1 hE
  choose A hA hD using fun v => h1 U G P hU hG hs hp hP hC x hx E hE v
  have hB : ∀ d u p q r, covariantCurvature G x d u p q r + covariantCurvature G x d p q u r +
      covariantCurvature G x d q u p r = 0 := fun d u p q r => bianchi2 (n := 16) ⟨hU, hG, hs, hp⟩ hx d u p q r
  obtain ⟨X, hX⟩ : ∃ X : Fin 16 → Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ u p q r b,
      X u p q r b = ∑ d, G x d b * covariantCurvature G x d u p q r := ⟨_, fun _ _ _ _ _ => rfl⟩
  have hXB : ∀ u p q r b, X u p q r b + X p q u r b + X q u p r b = 0 := by
    intro u p q r b
    simp only [hX, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun d _ => by linear_combination G x d b * hB d u p q r
  obtain ⟨T4, hT⟩ : ∃ T4 : Matrix (Fin 16) (Fin 16) ℝ → (Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) →
      Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ, ∀ E X p q r s, T4 E X p q r s =
      ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b :=
    ⟨fun E X p q r s => ∑ i, ∑ j, ∑ k, ∑ b, E i p * E j q * E k r * E b s * X i j k b,
      fun _ _ _ _ _ _ => rfl⟩
  have hcyc : ∀ v i j k l, (∑ u, E u v * T4 E (X u) i j k l) + (∑ u, E u i * T4 E (X u) j v k l) +
      (∑ u, E u j * T4 E (X u) v i k l) = 0 := by
    intro v i j k l
    have key : ∀ v i j, (∑ u, E u v * T4 E (X u) i j k l) =
        ∑ u, ∑ p, ∑ q, E u v * E p i * E q j * ∑ r, ∑ b, E r k * E b l * X u p q r b := by
      intro v i j
      simp only [hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [key, key, key]
    refine cyc_frame E (fun u p q => ∑ r, ∑ b, E r k * E b l * X u p q r b) (fun u p q => ?_) v i j
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun b _ => by
      linear_combination E r k * E b l * hXB u p q r b
  have hD0 : ∀ v i j k l, (∑ u, E u v * T4 E (X u) i j k l) = 0 := by
    have hDf : ∀ v i j k l, (∑ u, E u v * T4 E (X u) i j k l) = ∑ w,
        (A v w i * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) w j k l +
          A v w j * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i w k l +
          A v w k * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i j w l +
          A v w l * T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i j k w) := by
      intro v i j k l
      simp only [hT, hX]
      exact hD v i j k l
    have hR' : ∀ i j k l, T4 E (fun p q r b => ∑ d, G x d b * curvature G x d p q r) i j k l =
        _ := fun i j k l => (hT _ _ _ _ _ _).trans (hR i j k l)
    rcases Nat.lt_or_ge 5 m with h5 | h5
    · exact h3 m b c J _ A (fun v i j k l => ∑ u, E u v * T4 E (X u) i j k l) h5 hJ1 hJ2 hJ3 hR' hA
        hDf hcyc
    · exact h2 m b c J _ A (fun v i j k l => ∑ u, E u v * T4 E (X u) i j k l) h5 hJ1 hJ2 hJ3 hR' hA
        hDf hcyc
  have hX0 : ∀ u p q r b, X u p q r b = 0 := by
    intro u
    exact T4_inj hT hEF (fun i j k l => contract_inj hEF (f := fun u => T4 E (X u) i j k l)
      (fun v => hD0 v i j k l) u)
  have hdet := loc_isUnit ⟨hU, hG, hs, hp⟩ hx
  exact contract_inj (Matrix.mul_nonsing_inv _ hdet)
    (f := fun d => covariantCurvature G x d l i j k) (fun b => by rw [← hX]; exact hX0 l i j k b) a


end OMA.R_wp_osserman_conjecture_R2_H3_R1_H2_R1
