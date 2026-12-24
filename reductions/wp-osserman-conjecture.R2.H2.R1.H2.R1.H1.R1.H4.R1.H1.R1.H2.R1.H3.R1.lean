import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-
Tangent fields on the unit sphere of R^n with n = 2^k m, m odd: from fields to homotopy theory.

Proved here: orthonormal tangent fields give a section of the bundle of orthonormal frames. Cellular
approximation moves it into the frames obtained by one reflection of the standard frame, and these
frames form a stunted real projective space. So the pinch onto the sphere gets a homotopy section.
A join of nine copies of the sphere moves every dimension into the stable range 4 k + 6 <= n.

Remaining hypotheses:
* H1: Whitehead's cell structure on orthonormal p-frames in R^n for 2 p <= n.
* H2: cellular approximation for a map from a sphere to a finite-dimensional complex.
* H3: the pinch of a stunted projective space has no homotopy section in the stable range. This is
  the K-theory part: the reduced K-group of RP^(2k+2) is cyclic of order 2^(k+1).
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1

open scoped BigOperators ContinuousMap
open unitInterval Topology Topology.RelCWComplex

noncomputable section

/-- Whitehead's finite cell structure on orthonormal p-frames, for 2 p <= n. All cells of
dimension below n consist of frames obtained by a single reflection. -/
def H1 : Prop :=
  ∀ n p : ℕ, 1 ≤ p → 2 * p ≤ n →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let V := {v : Fin p → Fin n → ℝ //
      ∀ a b, dotProduct (v a) (v b) = if a = b then 1 else 0}
    ∃ c : RelCWComplex (Set.univ : Set V) ∅,
      letI := c
      RelCWComplex.FiniteDimensional (Set.univ : Set V) (D := ∅) ∧
        ∀ v : V, v ∈ skeletonLT (Set.univ : Set V) n →
          ∃ x : U, ∀ a : Fin p,
            v.val a = (1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec
              (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0)

/-- Cellular approximation into the skeleton of the sphere dimension, for a
map from a sphere to a finite-dimensional CW complex. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ K : Type, ∀ [TopologicalSpace K] [T2Space K]
    [RelCWComplex (Set.univ : Set K) ∅],
    RelCWComplex.FiniteDimensional (Set.univ : Set K) (D := ∅) →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    ∀ f : C(U, K), ∃ g : C(U, K), f.Homotopic g ∧
      ∀ u, g u ∈ skeletonLT (Set.univ : Set K) n

/-- For n = 2^k m with m odd, the pinch onto the top cell of the stunted projective space
RP^(n-1) / RP^(n-2k-4) has no homotopy section. -/
def H3 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → Odd m → 4 * k + 6 ≤ 2 ^ k * m →
    let U := {u : Fin (2 ^ k * m) → ℝ // dotProduct u u = 1}
    let W := Quot fun (x y : U) =>
      x.val = y.val ∨ x.val = -y.val ∨
      ∀ j : Fin (2 ^ k * m), (j : ℕ) < 2 * k + 3 → x.val j = 0 ∧ y.val j = 0
    ∀ p : C(W, U),
      (∀ x : U, (p (Quot.mk _ x)).val =
        (1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec
          (fun j => if (j : ℕ) = 0 then 1 else 0)) →
      ∀ b : C(U, W), ¬ (ContinuousMap.id U).Homotopic (p.comp b)

section Reflection

variable {n p : ℕ}

lemma isCompact_unitSphere : IsCompact {u : Fin n → ℝ | ∑ i, u i * u i = 1} := by
  have hclosed : IsClosed {u : Fin n → ℝ | ∑ i, u i * u i = 1} :=
    isClosed_eq
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
      continuous_const
  refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hclosed fun u hu => ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : u i * u i ≤ ∑ j : Fin n, u j * u j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  rw [hu] at hi
  rw [Real.norm_eq_abs]
  have hsq : |u i| ^ 2 ≤ 1 := by
    rw [sq_abs, sq]
    exact hi
  nlinarith [abs_nonneg (u i)]

lemma householder_orth {x : Fin n → ℝ} (hx : ∑ i, x i * x i = 1) :
    (1 - (2 : ℝ) • Matrix.vecMulVec x x).transpose = 1 - (2 : ℝ) • Matrix.vecMulVec x x ∧
    (1 - (2 : ℝ) • Matrix.vecMulVec x x) * (1 - (2 : ℝ) • Matrix.vecMulVec x x) = 1 := by
  have hx' : dotProduct x x = 1 := hx
  have hsq : Matrix.vecMulVec x x * Matrix.vecMulVec x x = Matrix.vecMulVec x x := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hx', one_smul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
    congr 2
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hsq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    ring

lemma reflection_entry (hn : p ≤ n) (x : Fin n → ℝ) (a : Fin p) (j : Fin n) :
    ((1 - (2 : ℝ) • Matrix.vecMulVec x x).mulVec
      (fun i => if (i : ℕ) = (a : ℕ) then 1 else 0)) j =
      (if (j : ℕ) = (a : ℕ) then 1 else 0) - 2 * x j * x ⟨a, by omega⟩ := by
  let b : Fin n := ⟨a, by omega⟩
  have hb : (fun i : Fin n => if (i : ℕ) = (a : ℕ) then (1 : ℝ) else 0) =
      Pi.single b 1 := by
    funext i
    simp [Pi.single_apply, b, Fin.ext_iff]
  rw [hb, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    dotProduct_single_one]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul,
    Pi.single_apply, Fin.ext_iff, b]
  ring

/-- The fibers of the reflection-frame map identify antipodes and collapse the unit
normals perpendicular to the standard frame vectors. -/
lemma reflection_fibers (hn : p ≤ n) (x y : Fin n → ℝ) :
    (∀ a : Fin p, (1 - (2 : ℝ) • Matrix.vecMulVec x x).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0) =
      (1 - (2 : ℝ) • Matrix.vecMulVec y y).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0)) ↔
    x = y ∨ x = -y ∨ ∀ j : Fin n, (j : ℕ) < p → x j = 0 ∧ y j = 0 := by
  have eqv : (∀ a : Fin p, (1 - (2 : ℝ) • Matrix.vecMulVec x x).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0) =
      (1 - (2 : ℝ) • Matrix.vecMulVec y y).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0)) ↔
      ∀ a : Fin n, (a : ℕ) < p → ∀ j, x j * x a = y j * y a := by
    constructor
    · intro h a ha j
      have he := congrFun (h ⟨a, ha⟩) j
      rw [reflection_entry hn, reflection_entry hn] at he
      change (if (j : ℕ) = (a : ℕ) then (1 : ℝ) else 0) - 2 * x j * x a =
        (if (j : ℕ) = (a : ℕ) then (1 : ℝ) else 0) - 2 * y j * y a at he
      linarith only [he]
    · intro h a
      funext j
      rw [reflection_entry hn, reflection_entry hn, mul_assoc, mul_assoc,
        h ⟨a, by omega⟩ a.isLt j]
  rw [eqv]
  constructor
  · intro h
    by_cases hex : ∃ a : Fin n, (a : ℕ) < p ∧ x a ≠ 0
    · obtain ⟨a, ha, hax⟩ := hex
      rcases mul_self_eq_mul_self_iff.1 (h a ha a) with he | he
      · left
        funext j
        exact mul_right_cancel₀ hax ((h a ha j).trans (by rw [← he]))
      · right; left
        funext j
        apply mul_right_cancel₀ hax
        simpa only [Pi.neg_apply, he, neg_mul_neg] using h a ha j
    · right; right
      intro a ha
      have hx : x a = 0 := by
        by_contra hax
        exact hex ⟨a, ha, hax⟩
      refine ⟨hx, mul_self_eq_zero.1 ?_⟩
      simpa [hx] using (h a ha a).symm
  · rintro (rfl | h | h) a ha j
    · rfl
    · simp [h]
    · rw [(h a ha).1, (h a ha).2, mul_zero, mul_zero]

end Reflection

/-- Orthonormal tangent fields give a homotopy section of the pinch of the stunted space. -/
lemma fields_section (h₁ : H1) (h₂ : H2) (n r : ℕ) (hn : 2 * (r + 1) ≤ n)
    (hs : let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let W := Quot fun (x y : U) =>
      x.val = y.val ∨ x.val = -y.val ∨
      ∀ j : Fin n, (j : ℕ) < r + 1 → x.val j = 0 ∧ y.val j = 0
    ∀ p : C(W, U),
      (∀ x : U, (p (Quot.mk _ x)).val =
        (1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec
          (fun j => if (j : ℕ) = 0 then 1 else 0)) →
      ∀ b : C(U, W), ¬ (ContinuousMap.id U).Homotopic (p.comp b)) :
    ¬ ∃ w : Fin (r) → (Fin n → ℝ) → (Fin n → ℝ),
      (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
      (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
      ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0 := by
  rintro ⟨w, hwc, hwu, hww⟩
  let U := {u : Fin n → ℝ // dotProduct u u = 1}
  let V := {v : Fin (r + 1) → Fin n → ℝ //
    ∀ a b, dotProduct (v a) (v b) = if a = b then 1 else 0}
  let F : U → Fin (r + 1) → Fin n → ℝ := fun u => Fin.cons u.val (fun a => w a u.val)
  have hF : Continuous F := by
    apply continuous_pi
    intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact continuous_subtype_val
    · exact continuousOn_iff_continuous_domRestrict.1 (hwc b)
  have hFV (u : U) : ∀ a b, dotProduct (F u a) (F u b) = if a = b then 1 else 0 := by
    have h00 : dotProduct u.val u.val = 1 := u.property
    intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · simpa [F] using h00
    · have h : dotProduct u.val (w b u.val) = 0 := hwu b _ h00
      simpa [F, (Fin.succ_ne_zero b).symm] using h
    · have h : dotProduct u.val (w a u.val) = 0 := hwu a _ h00
      rw [dotProduct_comm] at h
      simpa [F, Fin.succ_ne_zero a] using h
    · have h : dotProduct (w a u.val) (w b u.val) = if a = b then 1 else 0 := hww a b _ h00
      simpa [F, Fin.succ_inj] using h
  let f : C(U, V) := ⟨fun u => ⟨F u, hFV u⟩, hF.subtype_mk hFV⟩
  obtain ⟨cw, hcw⟩ := h₁ n (r + 1) (by omega) hn
  letI : RelCWComplex (Set.univ : Set V) ∅ := cw
  obtain ⟨hdim, hske⟩ := hcw
  obtain ⟨g, ⟨D⟩, hg⟩ := h₂ n (by omega) V hdim f
  have hn0 (v : V) : dotProduct (v.val 0) (v.val 0) = 1 := by
    simpa using v.property 0 0
  let eval : C(V, U) :=
    ⟨fun v => ⟨v.val 0, hn0 v⟩,
      ((continuous_apply 0).comp continuous_subtype_val).subtype_mk hn0⟩
  let R : U → U → Prop := fun x y =>
    x.val = y.val ∨ x.val = -y.val ∨
      ∀ j : Fin n, (j : ℕ) < r + 1 → x.val j = 0 ∧ y.val j = 0
  let W := Quot R
  let A : U → Fin (r + 1) → Fin n → ℝ := fun x a =>
    (1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0)
  have hA : Continuous A := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro j
    simp_rw [A, reflection_entry (show r + 1 ≤ n by omega)]
    exact continuous_const.sub
      ((continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)).mul
        ((continuous_apply _).comp continuous_subtype_val))
  have hker (x y : U) : A x = A y ↔ R x y :=
    ⟨fun h => (reflection_fibers (by omega) x.val y.val).1 (congrFun h),
      fun h => funext ((reflection_fibers (by omega) x.val y.val).2 h)⟩
  let A' : U → Set.range A := fun x => ⟨A x, ⟨x, rfl⟩⟩
  have hA' : ∀ x y, R x y → A' x = A' y :=
    fun x y hr => Subtype.ext ((hker x y).2 hr)
  let L : W → Set.range A := Quot.lift A' hA'
  have hLc : Continuous L := continuous_quot_lift hA' (hA.subtype_mk _)
  have hLb : Function.Bijective L := by
    constructor
    · intro w z
      induction w using Quot.inductionOn with
      | _ x =>
        induction z using Quot.inductionOn with
        | _ y =>
          intro he
          exact Quot.sound ((hker x y).1 (congrArg Subtype.val he))
    · rintro ⟨v, x, rfl⟩
      exact ⟨Quot.mk R x, rfl⟩
  let : CompactSpace U := isCompact_iff_compactSpace.1 isCompact_unitSphere
  let e : W ≃ₜ Set.range A :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective L hLb) hLc
  have hAn (x : U) : dotProduct (A x 0) (A x 0) = 1 := by
    obtain ⟨ht, hs⟩ := householder_orth x.property
    let v : Fin n → ℝ := fun j => if (j : ℕ) = 0 then 1 else 0
    have hv : v = Pi.single (⟨0, by omega⟩ : Fin n) 1 := by
      funext j
      simp [v, Pi.single_apply, Fin.ext_iff]
    change dotProduct ((1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec v)
      ((1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec v) = 1
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, Matrix.mulVec_mulVec,
      hs, Matrix.one_mulVec, hv, dotProduct_single_one, Pi.single_eq_same]
  have hPn (v : Set.range A) : dotProduct (v.val 0) (v.val 0) = 1 := by
    obtain ⟨x, hx⟩ := v.property
    rw [← hx]
    exact hAn x
  let P : C(Set.range A, U) :=
    ⟨fun v => ⟨v.val 0, hPn v⟩,
      ((continuous_apply 0).comp continuous_subtype_val).subtype_mk hPn⟩
  let p : C(W, U) := P.comp (e : C(W, Set.range A))
  have hBg (u : U) : (g u).val ∈ Set.range A := by
    obtain ⟨x, hx⟩ := hske (g u) (hg u)
    exact ⟨x, (funext hx).symm⟩
  let B : C(U, Set.range A) :=
    ⟨fun u => ⟨(g u).val, hBg u⟩,
      (continuous_subtype_val.comp g.continuous).subtype_mk hBg⟩
  let b : C(U, W) := (e.symm : C(Set.range A, W)).comp B
  have hid : eval.comp f = ContinuousMap.id U := by ext u; rfl
  have hpb : eval.comp g = p.comp b := by
    apply ContinuousMap.ext
    intro u
    change eval (g u) = P (e (e.symm (B u)))
    rw [e.apply_symm_apply]
    rfl
  exact hs p (fun _ => rfl) b
    ⟨((ContinuousMap.Homotopy.refl eval).comp D).cast hid hpb⟩

/-- Tangent fields on the unit sphere of R^N give tangent fields on the unit sphere of R^(9 N):
use the given fields in each of nine blocks, scaled by the length of the block. -/
lemma fields_join (N r : ℕ)
    (hw : ∃ w : Fin (r) → (Fin N → ℝ) → (Fin N → ℝ),
      (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
      (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
      ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0) :
    ∃ w : Fin (r) → (Fin (N * 9) → ℝ) → (Fin (N * 9) → ℝ),
      (∀ a, ContinuousOn (w a) {u | ∑ i, u i * u i = 1}) ∧
      (∀ a u, ∑ i, u i * u i = 1 → ∑ i, u i * w a u i = 0) ∧
      ∀ a b u, ∑ i, u i * u i = 1 → ∑ i, w a u i * w b u i = if a = b then 1 else 0 := by
  obtain ⟨w, hwc, hwu, hww⟩ := hw
  let e : Fin N × Fin 9 ≃ Fin (N * 9) := finProdFinEquiv
  let nn : (Fin N → ℝ) → ℝ := fun v => Real.sqrt (∑ i, v i * v i)
  have nn_sq (v : Fin N → ℝ) : nn v * nn v = ∑ i, v i * v i :=
    Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have nn_c : Continuous nn := Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
  have nn_zero {v : Fin N → ℝ} (h : nn v = 0) : v = 0 := by
    have h1 := nn_sq v
    rw [h, mul_zero] at h1
    funext i
    exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)).1 h1.symm i
        (Finset.mem_univ i))
  have unit {v : Fin N → ℝ} (h : nn v ≠ 0) :
      ∑ i, ((nn v)⁻¹ • v) i * ((nn v)⁻¹ • v) i = 1 := by
    have h1 : ∑ i, ((nn v)⁻¹ • v) i * ((nn v)⁻¹ • v) i = (nn v)⁻¹ * (nn v)⁻¹ * ∑ i, v i * v i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, ← nn_sq]
    field_simp
  let g : Fin r → (Fin N → ℝ) → (Fin N → ℝ) := fun a v => nn v • w a ((nn v)⁻¹ • v)
  have g_orth (a b : Fin r) (v : Fin N → ℝ) :
      ∑ i, g a v i * g b v i = if a = b then ∑ i, v i * v i else 0 := by
    have h1 : ∑ i, g a v i * g b v i =
        nn v * nn v * ∑ i, w a ((nn v)⁻¹ • v) i * w b ((nn v)⁻¹ • v) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [g, Pi.smul_apply, smul_eq_mul]
      ring
    by_cases h : nn v = 0
    · rw [h1, h, nn_zero h]
      simp
    · rw [h1, hww a b _ (unit h), nn_sq]
      split_ifs <;> simp
  have g_tan (a : Fin r) (v : Fin N → ℝ) : ∑ i, v i * g a v i = 0 := by
    by_cases h : nn v = 0
    · rw [nn_zero h]
      simp
    · have h1 : ∑ i, v i * g a v i =
          nn v * nn v * ∑ i, ((nn v)⁻¹ • v) i * w a ((nn v)⁻¹ • v) i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [g, Pi.smul_apply, smul_eq_mul]
        field_simp
      rw [h1, hwu a _ (unit h), mul_zero]
  have g_bound (a : Fin r) (v : Fin N → ℝ) (i : Fin N) : |g a v i| ≤ nn v := by
    have h1 := g_orth a a v
    rw [if_pos rfl, ← nn_sq v] at h1
    have h2 : g a v i * g a v i ≤ nn v * nn v := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun j => g a v j * g a v j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (by simpa only [sq] using h2) (Real.sqrt_nonneg _)
  have g_cont (a : Fin r) : Continuous (g a) := by
    apply continuous_iff_continuousAt.2
    intro v
    by_cases h : nn v = 0
    · have hv := nn_zero h
      subst hv
      apply tendsto_pi_nhds.2
      intro i
      have h0 : g a 0 i = 0 := by
        have := g_bound a 0 i
        rw [h] at this
        exact abs_nonpos_iff.1 this
      rw [h0]
      apply squeeze_zero_norm (a := nn) (fun v => g_bound a v i)
      have := nn_c.tendsto 0
      rwa [h] at this
    · have hi : ContinuousAt (fun v => (nn v)⁻¹ • v) v :=
        (nn_c.continuousAt.inv₀ h).smul continuousAt_id
      have hopen : ∀ᶠ z in nhds v, nn z ≠ 0 := nn_c.continuousAt.eventually_ne h
      have hc : ContinuousAt (fun z => w a ((nn z)⁻¹ • z)) v := by
        have h2 := (hwc a) _ (unit h)
        exact Filter.Tendsto.comp h2 (tendsto_nhdsWithin_iff.2
          ⟨hi, hopen.mono fun z hz => unit hz⟩)
      exact nn_c.continuousAt.smul hc
  let bl : Fin 9 → (Fin (N * 9) → ℝ) → (Fin N → ℝ) := fun c u i => u (e (i, c))
  have bl_c (c : Fin 9) : Continuous (bl c) := continuous_pi fun i => continuous_apply _
  have split (f : Fin (N * 9) → ℝ) : ∑ x, f x = ∑ c, ∑ i, f (e (i, c)) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine ⟨fun a u x => g a (bl (e.symm x).2 u) (e.symm x).1, fun a => ?_, fun a u _ => ?_,
    fun a b u hu => ?_⟩
  · exact (continuous_pi fun x =>
      (continuous_apply _).comp ((g_cont a).comp (bl_c _))).continuousOn
  · rw [split]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [Equiv.symm_apply_apply]
    exact g_tan a (bl c u)
  · rw [split]
    simp only [Equiv.symm_apply_apply]
    simp_rw [g_orth]
    split_ifs with h
    · rw [split] at hu
      exact hu
    · simp

theorem main : H1 → H2 → H3 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro h₁ h₂ h₃ k m hk hm hw
  have hj := fields_join (2 ^ k * m) (2 * k + 2) hw
  have e : 2 ^ k * m * 9 = 2 ^ k * (m * 9) := by ring
  rw [e] at hj
  have hm9 : Odd (m * 9) := hm.mul (by decide)
  have hb : 4 * k + 6 ≤ 2 ^ k * (m * 9) := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 1 ≤ m := hm.pos
    have h3 : 2 ^ k * 9 ≤ 2 ^ k * (m * 9) := Nat.mul_le_mul_left _ (by omega)
    omega
  exact fields_section h₁ h₂ _ (2 * k + 2) (by omega) (h₃ k (m * 9) hk hm9 hb) hj

end

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
