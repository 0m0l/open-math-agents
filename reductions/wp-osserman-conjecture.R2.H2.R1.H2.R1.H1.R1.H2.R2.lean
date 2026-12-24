import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2

open scoped BigOperators ContinuousMap
open unitInterval Topology Topology.RelCWComplex

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ r : ℕ, 2 ≤ r → 2 * r + 2 ≤ n →
    ∀ Q : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ,
    ContinuousOn Q {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).mulVec u = 0) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).trace = r) →
    ∃ u₁ u₂ : (Fin n → ℝ) → (Fin n → ℝ),
      ContinuousOn u₁ {u | ∑ i, u i * u i = 1} ∧
      ContinuousOn u₂ {u | ∑ i, u i * u i = 1} ∧
      (∀ u, ∑ i, u i * u i = 1 → ∑ i, u₁ u i * u₁ u i = 1) ∧
      (∀ u, ∑ i, u i * u i = 1 → ∑ i, u₂ u i * u₂ u i = 1) ∧
      (∀ u, ∑ i, u i * u i = 1 → ∑ i, u i * u₁ u i = 0) ∧
      (∀ u, ∑ i, u i * u i = 1 → ∑ i, u i * u₂ u i = 0) ∧
      (∀ u, ∑ i, u i * u i = 1 → ∑ i, u₁ u i * u₂ u i = 0)

/-- Whitehead's finite cell structure on orthonormal three-frames. All cells of
dimension below n consist of frames obtained by a single reflection. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let V := {v : Fin 3 → Fin n → ℝ //
      ∀ a b, dotProduct (v a) (v b) = if a = b then 1 else 0}
    ∃ c : RelCWComplex (Set.univ : Set V) ∅,
      letI := c
      RelCWComplex.FiniteDimensional (Set.univ : Set V) (D := ∅) ∧
        ∀ v : V, v ∈ skeletonLT (Set.univ : Set V) n →
          ∃ x : U, ∀ a : Fin 3,
            v.val a = (1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec
              (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0)

/-- Cellular approximation into the skeleton of the sphere dimension, for a
map from a sphere to a finite-dimensional CW complex. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ K : Type, ∀ [TopologicalSpace K] [T2Space K]
    [RelCWComplex (Set.univ : Set K) ∅],
    RelCWComplex.FiniteDimensional (Set.univ : Set K) (D := ∅) →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    ∀ f : C(U, K), ∃ g : C(U, K), f.Homotopic g ∧
      ∀ u, g u ∈ skeletonLT (Set.univ : Set K) n

/-- The top-cell pinch of the stunted real projective space has no homotopy right
inverse when the Steenrod square from degree n - 3 to degree n - 1 is nonzero. -/
def H4 : Prop :=
  ∀ n : ℕ, 6 ≤ n → (n - 3).choose 2 % 2 = 1 →
    let U := {u : Fin n → ℝ // dotProduct u u = 1}
    let W := Quot fun (x y : U) =>
      x.val = y.val ∨ x.val = -y.val ∨
      ∀ j : Fin n, (j : ℕ) < 3 → x.val j = 0 ∧ y.val j = 0
    ∀ p : C(W, U),
      (∀ x : U, (p (Quot.mk _ x)).val =
        (1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec
          (fun j => if (j : ℕ) = 0 then 1 else 0)) →
      ∀ b : C(U, W), ¬ (ContinuousMap.id U).Homotopic (p.comp b)

section Reflection

variable {n : ℕ}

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

lemma reflection_entry (hn : 3 ≤ n) (x : Fin n → ℝ) (a : Fin 3) (j : Fin n) :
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
normals perpendicular to the three standard frame vectors. -/
lemma reflection_fibers (hn : 3 ≤ n) (x y : Fin n → ℝ) :
    (∀ a : Fin 3, (1 - (2 : ℝ) • Matrix.vecMulVec x x).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0) =
      (1 - (2 : ℝ) • Matrix.vecMulVec y y).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0)) ↔
    x = y ∨ x = -y ∨ ∀ j : Fin n, (j : ℕ) < 3 → x j = 0 ∧ y j = 0 := by
  have eqv : (∀ a : Fin 3, (1 - (2 : ℝ) • Matrix.vecMulVec x x).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0) =
      (1 - (2 : ℝ) • Matrix.vecMulVec y y).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0)) ↔
      ∀ a : Fin n, (a : ℕ) < 3 → ∀ j, x j * x a = y j * y a := by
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
    by_cases hex : ∃ a : Fin n, (a : ℕ) < 3 ∧ x a ≠ 0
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

lemma choose_parity {n : ℕ} (hn : 6 ≤ n) (hm : n % 4 = 2) :
    (n - 3).choose 2 % 2 = 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := n - 3) (k := 2) (p := 2)
  have e : (n - 3).choose 2 % 2 = ((n - 3) / 2) % 2 := by
    simpa [Nat.ModEq] using h
  rw [e]
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n hn hmod r hr hrn Q hQc hQt hQi hQu hQr
  obtain ⟨v₁, v₂, hv₁c, hv₂c, hv₁n, hv₂n, hv₁u, hv₂u, hv₁₂⟩ :=
    h₁ n hn r hr hrn Q hQc hQt hQi hQu hQr
  let U := {u : Fin n → ℝ // dotProduct u u = 1}
  let V := {v : Fin 3 → Fin n → ℝ //
    ∀ a b, dotProduct (v a) (v b) = if a = b then 1 else 0}
  let F : U → Fin 3 → Fin n → ℝ := fun u => ![u.val, v₁ u.val, v₂ u.val]
  have hF : Continuous F := by
    apply continuous_pi
    intro a
    fin_cases a
    · exact continuous_subtype_val
    · exact continuousOn_iff_continuous_domRestrict.1 hv₁c
    · exact continuousOn_iff_continuous_domRestrict.1 hv₂c
  have hFV (u : U) : ∀ a b, dotProduct (F u a) (F u b) = if a = b then 1 else 0 := by
    have h00 := u.property
    have h11 : dotProduct (v₁ u.val) (v₁ u.val) = 1 := hv₁n _ h00
    have h22 : dotProduct (v₂ u.val) (v₂ u.val) = 1 := hv₂n _ h00
    have h01 : dotProduct u.val (v₁ u.val) = 0 := hv₁u _ h00
    have h02 : dotProduct u.val (v₂ u.val) = 0 := hv₂u _ h00
    have h12 : dotProduct (v₁ u.val) (v₂ u.val) = 0 := hv₁₂ _ h00
    have h10 := (dotProduct_comm (v₁ u.val) u.val).trans h01
    have h20 := (dotProduct_comm (v₂ u.val) u.val).trans h02
    have h21 := (dotProduct_comm (v₂ u.val) (v₁ u.val)).trans h12
    intro a b
    fin_cases a <;> fin_cases b <;>
      first
      | exact h00 | exact h01 | exact h02 | exact h10 | exact h11
      | exact h12 | exact h20 | exact h21 | exact h22
  let f : C(U, V) := ⟨fun u => ⟨F u, hFV u⟩, hF.subtype_mk hFV⟩
  obtain ⟨cw, hcw⟩ := h₂ n hn
  letI : RelCWComplex (Set.univ : Set V) ∅ := cw
  obtain ⟨hdim, hske⟩ := hcw
  obtain ⟨g, ⟨D⟩, hg⟩ := h₃ n (by omega) V hdim f
  have hn0 (v : V) : dotProduct (v.val 0) (v.val 0) = 1 := by
    simpa using v.property 0 0
  let eval : C(V, U) :=
    ⟨fun v => ⟨v.val 0, hn0 v⟩,
      ((continuous_apply 0).comp continuous_subtype_val).subtype_mk hn0⟩
  let R : U → U → Prop := fun x y =>
    x.val = y.val ∨ x.val = -y.val ∨
      ∀ j : Fin n, (j : ℕ) < 3 → x.val j = 0 ∧ y.val j = 0
  let W := Quot R
  let A : U → Fin 3 → Fin n → ℝ := fun x a =>
    (1 - (2 : ℝ) • Matrix.vecMulVec x.val x.val).mulVec
      (fun j => if (j : ℕ) = (a : ℕ) then 1 else 0)
  have hA : Continuous A := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro j
    simp_rw [A, reflection_entry (show 3 ≤ n by omega)]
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
  exact h₄ n hn (choose_parity hn hmod) p (fun _ => rfl) b
    ⟨((ContinuousMap.Homotopy.refl eval).comp D).cast hid hpb⟩

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R2
