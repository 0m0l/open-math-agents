import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2

section
section fano
open Matrix

abbrev M8 := Matrix (Fin 8) (Fin 8) ℝ
abbrev V8 := Fin 8 → ℝ

def ls (s j : ℕ) : ℤ := bif Nat.testBit 14102874057655919609090916352106 (16 * s + j) then -1 else 1

lemma swp {a b : M8} (h : a * b = -(b * a)) (X : M8) : a * (b * X) = -(b * (a * X)) := by
  rw [← mul_assoc, h, neg_mul, mul_assoc]
lemma sqq {a : M8} (h : a * a = -1) (X : M8) : a * (a * X) = -X := by rw [← mul_assoc, h, neg_mul, one_mul]
lemma swv {a b : M8} (h : a * b = -(b * a)) (X : V8) : a *ᵥ (b *ᵥ X) = -(b *ᵥ (a *ᵥ X)) := by
  rw [Matrix.mulVec_mulVec, h, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
lemma sqv {a : M8} (h : a * a = -1) (X : V8) : a *ᵥ (a *ᵥ X) = -X := by
  rw [Matrix.mulVec_mulVec, h, Matrix.neg_mulVec, Matrix.one_mulVec]

lemma sk_dot {J : M8} (h : Jᵀ = -J) (u v : V8) : (J *ᵥ u) ⬝ᵥ v = -(u ⬝ᵥ (J *ᵥ v)) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, Matrix.neg_mulVec, neg_dotProduct, neg_neg]
lemma iso_dot {J : M8} (h : Jᵀ = -J) (h2 : J * J = -1) (u v : V8) : (J *ᵥ u) ⬝ᵥ (J *ᵥ v) = u ⬝ᵥ v := by
  rw [sk_dot h, sqv h2, dotProduct_neg, neg_neg]

/-- One projection step inside an invariant subspace. -/
lemma step (P F : M8) (hP : P * P = 1) (hF : F * F = -1) (hPF : P * F = -(F * P)) (W : Submodule ℝ V8)
    (WP : ∀ x ∈ W, P *ᵥ x ∈ W) (WF : ∀ x ∈ W, F *ᵥ x ∈ W) (v : V8) (hv : v ≠ 0) (vW : v ∈ W) :
    ∃ u, u ≠ 0 ∧ u ∈ W ∧ P *ᵥ u = u ∧ ∀ C : M8, C * P = P * C → C * F = F * C → C *ᵥ v = v → C *ᵥ u = u := by
  by_cases h : v + P *ᵥ v = 0
  · refine ⟨F *ᵥ v, fun h0 => hv ?_, WF v vW, ?_, fun C _ h2 h3 => ?_⟩
    · have := congrArg (fun w => F *ᵥ w) h0
      simp only [sqv hF, Matrix.mulVec_zero] at this
      exact neg_eq_zero.1 this
    · have h1 : P *ᵥ v = -v := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
      rw [Matrix.mulVec_mulVec, hPF, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_neg, neg_neg]
    · rw [Matrix.mulVec_mulVec, h2, ← Matrix.mulVec_mulVec, h3]
  · refine ⟨v + P *ᵥ v, h, W.add_mem vW (WP v vW), ?_, fun C h1 _ h3 => ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec, add_comm]
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, h3]

lemma line {a b c : M8} (qa : a * a = -1) (qb : b * b = -1) (qc : c * c = -1) (ba : b * a = -(a * b))
    (ca : c * a = -(a * c)) (cb : c * b = -(b * c)) (σ : ℤ) {v : V8}
    (h : a *ᵥ (b *ᵥ (c *ᵥ v)) = (σ : ℝ) • v) :
    a *ᵥ (b *ᵥ v) = ((-σ : ℤ) : ℝ) • (c *ᵥ v) ∧ b *ᵥ (a *ᵥ v) = (σ : ℝ) • (c *ᵥ v) ∧
    a *ᵥ (c *ᵥ v) = (σ : ℝ) • (b *ᵥ v) ∧ c *ᵥ (a *ᵥ v) = ((-σ : ℤ) : ℝ) • (b *ᵥ v) ∧
    b *ᵥ (c *ᵥ v) = ((-σ : ℤ) : ℝ) • (a *ᵥ v) ∧ c *ᵥ (b *ᵥ v) = (σ : ℝ) • (a *ᵥ v) := by
  have e1 : b *ᵥ (c *ᵥ v) = -((σ : ℝ) • (a *ᵥ v)) := by
    have := congrArg (fun w => a *ᵥ w) h
    simp only [sqv qa, Matrix.mulVec_smul] at this
    rw [← this, neg_neg]
  have e2 : c *ᵥ v = (σ : ℝ) • (b *ᵥ (a *ᵥ v)) := by
    have := congrArg (fun w => b *ᵥ w) e1
    simp only [sqv qb, Matrix.mulVec_smul, Matrix.mulVec_neg] at this
    exact neg_inj.1 this
  have hσ : (σ : ℝ) * σ = 1 ∨ v = 0 := by
    by_cases hv : v = 0
    · exact Or.inr hv
    · left
      have t : (a * (b * c)) * (a * (b * c)) = 1 := by
        calc (a * (b * c)) * (a * (b * c)) = a * b * (c * a) * b * c := by noncomm_ring
          _ = -(a * (b * a) * (c * b) * c) := by rw [ca]; noncomm_ring
          _ = -(a * a * (b * b) * (c * c)) := by rw [ba, cb]; noncomm_ring
          _ = 1 := by rw [qa, qb, qc]; noncomm_ring
      have h2 : (a * (b * c)) *ᵥ v = (σ : ℝ) • v := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact h
      have h3 : ((σ : ℝ) * σ) • v = v := by
        rw [← smul_smul, ← h2, ← Matrix.mulVec_smul, ← h2, Matrix.mulVec_mulVec, t, Matrix.one_mulVec]
      have h4 : ((σ : ℝ) * σ - 1) • v = 0 := by rw [sub_smul, h3, one_smul, sub_self]
      linarith [(smul_eq_zero.1 h4).resolve_right hv]
  rcases hσ with hσ | rfl
  · have e3 : b *ᵥ (a *ᵥ v) = (σ : ℝ) • (c *ᵥ v) := by rw [e2, smul_smul, hσ, one_smul]
    have e4 : a *ᵥ (c *ᵥ v) = (σ : ℝ) • (b *ᵥ v) := by
      rw [e2, Matrix.mulVec_smul, swv ba, Matrix.mulVec_neg, sqv qa, neg_neg]
    refine ⟨?_, e3, e4, ?_, ?_, ?_⟩
    · have := swv ba v
      rw [e3] at this
      rw [Int.cast_neg, neg_smul, this, neg_neg]
    · rw [swv ca, e4, Int.cast_neg, neg_smul]
    · rw [e1, Int.cast_neg, neg_smul]
    · rw [swv cb, e1, neg_neg]
  · simp

def bs (I : Fin 7 → M8) (v : V8) (j : ℕ) : V8 :=
  bif Nat.beq j 0 then v else I ⟨(j - 1) % 7, Nat.mod_lt _ (by norm_num)⟩ *ᵥ v

lemma cst {u w : V8} {c d : ℤ} (h : u = (c : ℝ) • w) (e : d = c) : u = (d : ℝ) • w := by rw [e]; exact h

lemma rel (I : Fin 7 → M8) (hq : ∀ s, I s * I s = -1) (ha : ∀ s t, s ≠ t → I s * I t = -(I t * I s)) (v : V8)
    (h012 : I 0 *ᵥ (I 1 *ᵥ (I 2 *ᵥ v)) = ((-1 : ℤ) : ℝ) • v)
    (h034 : I 0 *ᵥ (I 3 *ᵥ (I 4 *ᵥ v)) = ((-1 : ℤ) : ℝ) • v)
    (h056 : I 0 *ᵥ (I 5 *ᵥ (I 6 *ᵥ v)) = ((1 : ℤ) : ℝ) • v)
    (h135 : I 1 *ᵥ (I 3 *ᵥ (I 5 *ᵥ v)) = ((-1 : ℤ) : ℝ) • v)
    (h146 : I 1 *ᵥ (I 4 *ᵥ (I 6 *ᵥ v)) = ((-1 : ℤ) : ℝ) • v)
    (h236 : I 2 *ᵥ (I 3 *ᵥ (I 6 *ᵥ v)) = ((-1 : ℤ) : ℝ) • v)
    (h245 : I 2 *ᵥ (I 4 *ᵥ (I 5 *ᵥ v)) = ((1 : ℤ) : ℝ) • v) :
    ∀ (s : Fin 7) (j : Fin 8), I s *ᵥ bs I v j = (ls s j : ℝ) • bs I v (j ^^^ (s + 1)) := by
  obtain ⟨t0_1, t1_0, t0_2, t2_0, t1_2, t2_1⟩ := line (hq 0) (hq 1) (hq 2) (ha 1 0 (by decide)) (ha 2 0 (by decide)) (ha 2 1 (by decide)) _ h012
  obtain ⟨t0_3, t3_0, t0_4, t4_0, t3_4, t4_3⟩ := line (hq 0) (hq 3) (hq 4) (ha 3 0 (by decide)) (ha 4 0 (by decide)) (ha 4 3 (by decide)) _ h034
  obtain ⟨t0_5, t5_0, t0_6, t6_0, t5_6, t6_5⟩ := line (hq 0) (hq 5) (hq 6) (ha 5 0 (by decide)) (ha 6 0 (by decide)) (ha 6 5 (by decide)) _ h056
  obtain ⟨t1_3, t3_1, t1_5, t5_1, t3_5, t5_3⟩ := line (hq 1) (hq 3) (hq 5) (ha 3 1 (by decide)) (ha 5 1 (by decide)) (ha 5 3 (by decide)) _ h135
  obtain ⟨t1_4, t4_1, t1_6, t6_1, t4_6, t6_4⟩ := line (hq 1) (hq 4) (hq 6) (ha 4 1 (by decide)) (ha 6 1 (by decide)) (ha 6 4 (by decide)) _ h146
  obtain ⟨t2_3, t3_2, t2_6, t6_2, t3_6, t6_3⟩ := line (hq 2) (hq 3) (hq 6) (ha 3 2 (by decide)) (ha 6 2 (by decide)) (ha 6 3 (by decide)) _ h236
  obtain ⟨t2_4, t4_2, t2_5, t5_2, t4_5, t5_4⟩ := line (hq 2) (hq 4) (hq 5) (ha 4 2 (by decide)) (ha 5 2 (by decide)) (ha 5 4 (by decide)) _ h245
  intro s j
  fin_cases s <;> fin_cases j
  · exact cst (show I 0 *ᵥ v = ((1 : ℤ) : ℝ) • (I 0 *ᵥ v) by rw [Int.cast_one, one_smul]) rfl
  · exact cst (show I 0 *ᵥ (I 0 *ᵥ v) = ((-1 : ℤ) : ℝ) • v by rw [sqv (hq 0), Int.cast_neg, Int.cast_one, neg_smul, one_smul]) rfl
  · exact cst t0_1 rfl
  · exact cst t0_2 rfl
  · exact cst t0_3 rfl
  · exact cst t0_4 rfl
  · exact cst t0_5 rfl
  · exact cst t0_6 rfl
  · exact cst (show I 1 *ᵥ v = ((1 : ℤ) : ℝ) • (I 1 *ᵥ v) by rw [Int.cast_one, one_smul]) rfl
  · exact cst t1_0 rfl
  · exact cst (show I 1 *ᵥ (I 1 *ᵥ v) = ((-1 : ℤ) : ℝ) • v by rw [sqv (hq 1), Int.cast_neg, Int.cast_one, neg_smul, one_smul]) rfl
  · exact cst t1_2 rfl
  · exact cst t1_3 rfl
  · exact cst t1_4 rfl
  · exact cst t1_5 rfl
  · exact cst t1_6 rfl
  · exact cst (show I 2 *ᵥ v = ((1 : ℤ) : ℝ) • (I 2 *ᵥ v) by rw [Int.cast_one, one_smul]) rfl
  · exact cst t2_0 rfl
  · exact cst t2_1 rfl
  · exact cst (show I 2 *ᵥ (I 2 *ᵥ v) = ((-1 : ℤ) : ℝ) • v by rw [sqv (hq 2), Int.cast_neg, Int.cast_one, neg_smul, one_smul]) rfl
  · exact cst t2_3 rfl
  · exact cst t2_4 rfl
  · exact cst t2_5 rfl
  · exact cst t2_6 rfl
  · exact cst (show I 3 *ᵥ v = ((1 : ℤ) : ℝ) • (I 3 *ᵥ v) by rw [Int.cast_one, one_smul]) rfl
  · exact cst t3_0 rfl
  · exact cst t3_1 rfl
  · exact cst t3_2 rfl
  · exact cst (show I 3 *ᵥ (I 3 *ᵥ v) = ((-1 : ℤ) : ℝ) • v by rw [sqv (hq 3), Int.cast_neg, Int.cast_one, neg_smul, one_smul]) rfl
  · exact cst t3_4 rfl
  · exact cst t3_5 rfl
  · exact cst t3_6 rfl
  · exact cst (show I 4 *ᵥ v = ((1 : ℤ) : ℝ) • (I 4 *ᵥ v) by rw [Int.cast_one, one_smul]) rfl
  · exact cst t4_0 rfl
  · exact cst t4_1 rfl
  · exact cst t4_2 rfl
  · exact cst t4_3 rfl
  · exact cst (show I 4 *ᵥ (I 4 *ᵥ v) = ((-1 : ℤ) : ℝ) • v by rw [sqv (hq 4), Int.cast_neg, Int.cast_one, neg_smul, one_smul]) rfl
  · exact cst t4_5 rfl
  · exact cst t4_6 rfl
  · exact cst (show I 5 *ᵥ v = ((1 : ℤ) : ℝ) • (I 5 *ᵥ v) by rw [Int.cast_one, one_smul]) rfl
  · exact cst t5_0 rfl
  · exact cst t5_1 rfl
  · exact cst t5_2 rfl
  · exact cst t5_3 rfl
  · exact cst t5_4 rfl
  · exact cst (show I 5 *ᵥ (I 5 *ᵥ v) = ((-1 : ℤ) : ℝ) • v by rw [sqv (hq 5), Int.cast_neg, Int.cast_one, neg_smul, one_smul]) rfl
  · exact cst t5_6 rfl
  · exact cst (show I 6 *ᵥ v = ((1 : ℤ) : ℝ) • (I 6 *ᵥ v) by rw [Int.cast_one, one_smul]) rfl
  · exact cst t6_0 rfl
  · exact cst t6_1 rfl
  · exact cst t6_2 rfl
  · exact cst t6_3 rfl
  · exact cst t6_4 rfl
  · exact cst t6_5 rfl
  · exact cst (show I 6 *ᵥ (I 6 *ᵥ v) = ((-1 : ℤ) : ℝ) • v by rw [sqv (hq 6), Int.cast_neg, Int.cast_one, neg_smul, one_smul]) rfl


lemma sel (I : Fin 7 → M8) (hq : ∀ s, I s * I s = -1) (ha : ∀ s t, s ≠ t → I s * I t = -(I t * I s))
    (W : Submodule ℝ V8) (hW : ∀ s, ∀ x ∈ W, I s *ᵥ x ∈ W)
    (hP : ∀ x ∈ W, (I 0 * I 1 * I 2 * I 3 * I 4 * I 5 * I 6) *ᵥ x = -x) (u : V8) (hu : u ≠ 0) (uW : u ∈ W) :
    ∃ v, v ≠ 0 ∧ v ∈ W ∧ ∀ (s : Fin 7) (j : Fin 8), I s *ᵥ bs I v j = (ls s j : ℝ) • bs I v (j ^^^ (s + 1)) := by
  have q0 := hq 0
  have q1 := hq 1
  have q2 := hq 2
  have q3 := hq 3
  have q4 := hq 4
  have q5 := hq 5
  have q6 := hq 6
  have a10 := ha 1 0 (by decide)
  have a20 := ha 2 0 (by decide)
  have a21 := ha 2 1 (by decide)
  have a30 := ha 3 0 (by decide)
  have a31 := ha 3 1 (by decide)
  have a32 := ha 3 2 (by decide)
  have a40 := ha 4 0 (by decide)
  have a41 := ha 4 1 (by decide)
  have a42 := ha 4 2 (by decide)
  have a43 := ha 4 3 (by decide)
  have a50 := ha 5 0 (by decide)
  have a51 := ha 5 1 (by decide)
  have a52 := ha 5 2 (by decide)
  have a53 := ha 5 3 (by decide)
  have a54 := ha 5 4 (by decide)
  have a60 := ha 6 0 (by decide)
  have a61 := ha 6 1 (by decide)
  have a62 := ha 6 2 (by decide)
  have a63 := ha 6 3 (by decide)
  have a64 := ha 6 4 (by decide)
  have a65 := ha 6 5 (by decide)
  have mem : ∀ a b c : Fin 7, ∀ x ∈ W, (-(I a * I b * I c)) *ᵥ x ∈ W := by
    intro a b c x hx
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact W.neg_mem (hW _ _ (hW _ _ (hW _ _ hx)))
  obtain ⟨T1, hT1⟩ : ∃ T, T = -(I 0 * I 1 * I 2) := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T, T = -(I 0 * I 3 * I 4) := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ T, T = -(I 1 * I 3 * I 5) := ⟨_, rfl⟩
  have p1 : T1 * T1 = 1 := by rw [hT1]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  have p2 : T2 * T2 = 1 := by rw [hT2]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  have p3 : T3 * T3 = 1 := by rw [hT3]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  have f1 : T1 * I 3 = -(I 3 * T1) := by rw [hT1]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  have f2 : T2 * I 1 = -(I 1 * T2) := by rw [hT2]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  have f3 : T3 * I 0 = -(I 0 * T3) := by rw [hT3]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  have c12 : T1 * T2 = T2 * T1 := by rw [hT1, hT2]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  have c13 : T1 * T3 = T3 * T1 := by rw [hT1, hT3]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  have c23 : T2 * T3 = T3 * T2 := by rw [hT2, hT3]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  have g1 : T1 * I 1 = I 1 * T1 := by rw [hT1]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  have g2 : T1 * I 0 = I 0 * T1 := by rw [hT1]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  have g3 : T2 * I 0 = I 0 * T2 := by rw [hT2]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  obtain ⟨v1, n1, w1, e1, -⟩ := step T1 (I 3) p1 q3 f1 W (hT1 ▸ mem 0 1 2) (hW 3) u hu uW
  obtain ⟨v2, n2, w2, e2, k2⟩ := step T2 (I 1) p2 q1 f2 W (hT2 ▸ mem 0 3 4) (hW 1) v1 n1 w1
  have e12 := k2 _ c12 g1 e1
  obtain ⟨v, n3, w3, e3, k3⟩ := step T3 (I 0) p3 q0 f3 W (hT3 ▸ mem 1 3 5) (hW 0) v2 n2 w2
  have e13 := k3 _ c13 g2 e12
  have e23 := k3 _ c23 g3 e2
  have eR := hP v w3
  obtain ⟨R, hR⟩ : ∃ R, R = I 0 * I 1 * I 2 * I 3 * I 4 * I 5 * I 6 := ⟨_, rfl⟩
  rw [← hR] at eR
  have mk : ∀ a b c : Fin 7, ∀ X : M8, ∀ σ : ℤ, I a * I b * I c = X → X *ᵥ v = (σ : ℝ) • v →
      I a *ᵥ (I b *ᵥ (I c *ᵥ v)) = (σ : ℝ) • v := by
    intro a b c X σ h1 h2
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, h2]
  refine ⟨v, n3, w3, rel I hq ha v (mk 0 1 2 (-T1) _ ?_ ?_) (mk 0 3 4 (-T2) _ ?_ ?_)
    (mk 0 5 6 (-(T1 * T2 * R)) _ ?_ ?_) (mk 1 3 5 (-T3) _ ?_ ?_) (mk 1 4 6 (T1 * T3 * R) _ ?_ ?_)
    (mk 2 3 6 (T2 * T3 * R) _ ?_ ?_) (mk 2 4 5 (T1 * T2 * T3) _ ?_ ?_)⟩
  · rw [hT1, neg_neg]
  · rw [Matrix.neg_mulVec, e13]; simp
  · rw [hT2, neg_neg]
  · rw [Matrix.neg_mulVec, e23]; simp
  · rw [hT1, hT2, hR]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  · rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, eR, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec, e23, e13]; simp
  · rw [hT3, neg_neg]
  · rw [Matrix.neg_mulVec, e3]; simp
  · rw [hT1, hT3, hR]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  · rw [← Matrix.mulVec_mulVec, eR, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec, e3, e13]; simp
  · rw [hT2, hT3, hR]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  · rw [← Matrix.mulVec_mulVec, eR, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec, e3, e23]; simp
  · rw [hT1, hT2, hT3]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e3, e23, e13]; simp

lemma ls_ne (s j : ℕ) : (ls s j : ℝ) ≠ 0 := by
  unfold ls; cases Nat.testBit 14102874057655919609090916352106 (16 * s + j) <;> simp

/-- The standard basis of an octonionic summand. -/
lemma oct (I : Fin 7 → M8) (hs : ∀ s, (I s)ᵀ = -I s) (hq : ∀ s, I s * I s = -1)
    (ha : ∀ s t, s ≠ t → I s * I t = -(I t * I s))
    (W : Submodule ℝ V8) (hW : ∀ s, ∀ x ∈ W, I s *ᵥ x ∈ W)
    (hP : ∀ x ∈ W, (I 0 * I 1 * I 2 * I 3 * I 4 * I 5 * I 6) *ᵥ x = -x) (u : V8) (hu : u ≠ 0) (uW : u ∈ W) :
    ∃ b : ℕ → V8, (∀ j < 8, b j ∈ W) ∧ (∀ i < 8, ∀ j < 8, b i ⬝ᵥ b j = if i = j then 1 else 0) ∧
      ∀ (s : Fin 7), ∀ j < 8, I s *ᵥ b j = (ls s j : ℝ) • b (j ^^^ (s + 1)) := by
  obtain ⟨v, hv, vW, h⟩ := sel I hq ha W hW hP u hu uW
  have hvv : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    (fun h0 => hv (dotProduct_self_eq_zero.1 h0.symm))
  set r : ℝ := (Real.sqrt (v ⬝ᵥ v))⁻¹ with hr
  have hrr : r * (r * (v ⬝ᵥ v)) = 1 := by
    rw [← mul_assoc, hr, ← mul_inv, Real.mul_self_sqrt hvv.le, inv_mul_cancel₀ hvv.ne']
  have rl : ∀ (s : Fin 7), ∀ j < 8, I s *ᵥ (r • bs I v j) = (ls s j : ℝ) • (r • bs I v (j ^^^ (s + 1))) := by
    intro s j hj
    rw [Matrix.mulVec_smul, h s ⟨j, hj⟩, smul_comm]
  refine ⟨fun j => r • bs I v j, fun j _ => W.smul_mem _ ?_, fun i hi j hj => ?_, rl⟩
  · unfold bs
    cases Nat.beq j 0
    · exact hW _ _ vW
    · exact vW
  · beta_reduce
    split_ifs with hij
    · subst hij
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have : bs I v i ⬝ᵥ bs I v i = v ⬝ᵥ v := by
        unfold bs
        cases Nat.beq i 0
        · exact iso_dot (hs _) (hq _) v v
        · rfl
      rw [this, hrr]
    · obtain ⟨s, hsj⟩ : ∃ s : Fin 7, i ^^^ ((s : ℕ) + 1) = j := by
        clear * - hi hj hij
        revert i j; decide
      have h2 := rl s i hi
      rw [hsj] at h2
      have h3 := sk_dot (hs s) (r • bs I v i) (r • bs I v i)
      rw [dotProduct_comm (r • bs I v i) (I _ *ᵥ _)] at h3
      have h4 : (I s *ᵥ (r • bs I v i)) ⬝ᵥ (r • bs I v i) = 0 := by linarith
      rw [h2, smul_dotProduct, smul_eq_mul, dotProduct_comm] at h4
      exact (mul_eq_zero.1 h4).resolve_left (ls_ne _ _)

end fano
end

section
section cliff
open Matrix

/-- Entries of the standard matrices. -/
def Le (s p q : Fin 8) : ℤ := bif Nat.beq (q.val ^^^ (s.val + 1)) p.val then ls s q else 0
def Lz (s : Fin 7) (p q : Fin 8) : ℤ := bif Nat.beq (q.val ^^^ (s.val + 1)) p.val then ls s q else 0
def Lz2 (s t : Fin 7) (p q : Fin 8) : ℤ :=
  bif Nat.beq (q.val ^^^ (t.val + 1) ^^^ (s.val + 1)) p.val then ls s (q.val ^^^ (t.val + 1)) * ls t q else 0

def S7 (f : Fin 7 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

lemma nbeq {m n : ℕ} (h : ¬m = n) : Nat.beq m n = false :=
  Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)

def rhs (a b p q : Fin 8) : ℤ :=
  8 * ((bif Nat.beq p.val a.val && Nat.beq q.val b.val then 1 else 0) -
        (bif Nat.beq p.val b.val && Nat.beq q.val a.val then 1 else 0))

def tm (s t : Fin 7) (a b p q : Fin 8) : ℤ :=
  bif Nat.beq s.val t.val then 0 else Lz2 s t p q * Lz2 s t a b

def lhs (a b p q : Fin 8) : ℤ :=
  S7 (fun s => 2 * (Lz s p q * Lz s a b)) + S7 (fun s => S7 fun t => tm s t a b p q)

lemma chk1 : ∀ a b p q : Fin 8, (bif Nat.beq (p.val ^^^ q.val) (a.val ^^^ b.val) then
    decide (lhs a b p q = rhs a b p q) else true) = true := by
  decide +kernel

lemma nz1 : ∀ (s : Fin 7) (p q : Fin 8), Lz s p q = 0 ∨ p.val ^^^ q.val = s.val + 1 := by decide +kernel
lemma nz2 : ∀ (s t : Fin 7) (p q : Fin 8), Lz2 s t p q = 0 ∨ p.val ^^^ q.val = (s.val + 1) ^^^ (t.val + 1) := by
  decide +kernel

lemma compl_int0 (a b p q : Fin 8) : lhs a b p q = rhs a b p q := by
  by_cases h : p.val ^^^ q.val = a.val ^^^ b.val
  · have := chk1 a b p q
    rw [h] at this
    simpa using this
  · have r : rhs a b p q = 0 := by
      have e1 : (Nat.beq p.val a.val && Nat.beq q.val b.val) = false := by
        by_cases h1 : p.val = a.val
        · rw [nbeq (fun h2 => h (by rw [h1, h2]) : ¬q.val = b.val), Bool.and_false]
        · rw [nbeq h1, Bool.false_and]
      have e2 : (Nat.beq p.val b.val && Nat.beq q.val a.val) = false := by
        by_cases h1 : p.val = b.val
        · rw [nbeq (fun h2 => h (by rw [h1, h2, Nat.xor_comm]) : ¬q.val = a.val), Bool.and_false]
        · rw [nbeq h1, Bool.false_and]
      unfold rhs; rw [e1, e2]; rfl
    have l1 : ∀ s, Lz s p q * Lz s a b = 0 := by
      intro s
      rcases nz1 s p q with e | e
      · rw [e, zero_mul]
      · rcases nz1 s a b with f | f
        · rw [f, mul_zero]
        · exact absurd (e.trans f.symm) h
    have l2 : ∀ s t, tm s t a b p q = 0 := by
      intro s t
      unfold tm
      have : Lz2 s t p q * Lz2 s t a b = 0 := by
        rcases nz2 s t p q with e | e
        · rw [e, zero_mul]
        · rcases nz2 s t a b with f | f
          · rw [f, mul_zero]
          · exact absurd (e.trans f.symm) h
      rw [this]; cases Nat.beq s.val t.val <;> rfl
    rw [r]; unfold lhs; simp only [l1, l2]; rfl

lemma compl_int (a b p q : Fin 8) :
    ∑ s, 2 * (Lz s p q * Lz s a b) + ∑ s, ∑ t, (if s = t then 0 else Lz2 s t p q * Lz2 s t a b) =
      8 * ((if p = a then 1 else 0) * (if q = b then 1 else 0) -
        (if p = b then 1 else 0) * (if q = a then 1 else 0)) := by
  have h := compl_int0 a b p q
  unfold lhs rhs tm at h
  have e : ∀ (m n : ℕ) (x y : ℤ), (bif Nat.beq m n then x else y) = if m = n then x else y := by
    intro m n x y
    by_cases h : m = n
    · simp [h]
    · simp [h, nbeq h]
  have e2 : ∀ (m n m' n' : ℕ), (bif Nat.beq m n && Nat.beq m' n' then (1 : ℤ) else 0) =
      (if m = n then 1 else 0) * (if m' = n' then 1 else 0) := by
    intro m n m' n'
    by_cases h : m = n
    · by_cases h' : m' = n'
      · simp [h, h']
      · simp [h, h', nbeq h']
    · simp [h, nbeq h]
  simp only [e, e2, ← Fin.ext_iff] at h
  simp only [Fin.sum_univ_seven]
  exact h

lemma Lz2_eq : ∀ (s t : Fin 7) (p q : Fin 8), Lz2 s t p q = ∑ r, Lz s p r * Lz t r q := by
  decide +kernel

end cliff
end

section
section cliff
open Matrix
noncomputable def Lr (s : Fin 7) : M8 := Matrix.of fun p q => (Lz s p q : ℝ)

lemma Lr2 (s t : Fin 7) (p q : Fin 8) : (Lr s * Lr t) p q = (Lz2 s t p q : ℝ) := by
  rw [Lz2_eq, Matrix.mul_apply]; push_cast; rfl

lemma compl_std (M : M8) (hM : Mᵀ = -M) :
    (16 : ℝ) • M = ∑ s, (2 * ((Lr s)ᵀ * M).trace) • Lr s +
      ∑ s, ∑ t, (if s = t then (0 : ℝ) else ((Lr s * Lr t)ᵀ * M).trace) • (Lr s * Lr t) := by
  ext a b
  have tr : ∀ X : M8, (Xᵀ * M).trace = ∑ p, ∑ q, X p q * M p q := by
    intro X
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  have hs : M b a = - M a b := by
    have := congrFun (congrFun hM a) b
    simpa using this
  have e : (16 : ℝ) * M a b = ∑ p, ∑ q, ((∑ s, 2 * (Lz s p q * Lz s a b) +
      ∑ s, ∑ t, (if s = t then 0 else Lz2 s t p q * Lz2 s t a b) : ℤ) : ℝ) * M p q := by
    simp only [compl_int]
    push_cast
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have : ∀ (c d : Fin 8), ∑ x : Fin 8, ∑ y : Fin 8, (if y = d then if x = c then 8 * M x y else 0 else 0) = 8 * M c d := by
      intro c d; simp
    simp [hs]
    ring
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tr, Lr2]
  rw [e]
  push_cast
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul]
  congr 1
  · rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [Lr, Matrix.of_apply]; ring
  · rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : s = t
    · simp [hst]
    · simp only [hst, if_false, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      ring

end cliff
end

section
section cliff
open Matrix
variable (I : Fin 7 → M8) (hs : ∀ s, (I s)ᵀ = -I s) (hq : ∀ s, I s * I s = -1)
  (ha : ∀ s t, s ≠ t → I s * I t = -(I t * I s))
include hs hq ha

lemma frame_of (ε : ℝ) (hε : ε * ε = 1) (b : ℕ → V8)
    (h1 : ∀ i < 8, ∀ j < 8, b i ⬝ᵥ b j = if i = j then 1 else 0)
    (h2 : ∀ (s : Fin 7), ∀ j < 8, (ε • I s) *ᵥ b j = (ls s j : ℝ) • b (j ^^^ (s + 1))) :
    ∃ Q : M8, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ ∀ s, I s = ε • (Q * Lr s * Qᵀ) := by
  obtain ⟨Q, hQ⟩ : ∃ Q : M8, Q = Matrix.of fun (a j : Fin 8) => b (j : ℕ) a := ⟨_, rfl⟩
  have q1 : Qᵀ * Q = 1 := by
    ext i j
    have := h1 i i.2 j j.2
    rw [Matrix.one_apply, hQ]
    simpa [Matrix.mul_apply, dotProduct, Fin.ext_iff] using this
  have q2 := mul_eq_one_comm.1 q1
  refine ⟨Q, q1, q2, fun s => ?_⟩
  have key : (ε • I s) * Q = Q * Lr s := by
    ext a j
    have := congrFun (h2 s j j.2) a
    have hl : ((ε • I s) * Q) a j = ((ε • I s) *ᵥ b j) a := by
      rw [hQ]; rfl
    rw [hl, this, Matrix.mul_apply]
    have hlt : j.val ^^^ (s.val + 1) < 8 := by
      have := j.2; have := s.2
      exact Nat.xor_lt_two_pow (n := 3) (by omega) (by omega)
    rw [Finset.sum_eq_single (⟨j.val ^^^ (s.val + 1), hlt⟩ : Fin 8)]
    · rw [hQ]; simp [Lr, Lz, mul_comm]
    · intro r _ hr
      have : Nat.beq (j.val ^^^ (s.val + 1)) r.val = false := by
        exact nbeq fun h => hr (Fin.ext h.symm)
      simp [Lr, Lz, this]
    · simp
  calc I s = ε • ((ε • I s) * Q * Qᵀ) := by
        rw [Matrix.mul_assoc, q2, Matrix.mul_one, smul_smul, hε, one_smul]
    _ = _ := by rw [key]

lemma frame8 : ∃ (ε : ℝ) (Q : M8), ε * ε = 1 ∧ Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ ∀ s, I s = ε • (Q * Lr s * Qᵀ) := by
  have q0 := hq 0
  have q1 := hq 1
  have q2 := hq 2
  have q3 := hq 3
  have q4 := hq 4
  have q5 := hq 5
  have q6 := hq 6
  have a10 := ha 1 0 (by decide)
  have a20 := ha 2 0 (by decide)
  have a21 := ha 2 1 (by decide)
  have a30 := ha 3 0 (by decide)
  have a31 := ha 3 1 (by decide)
  have a32 := ha 3 2 (by decide)
  have a40 := ha 4 0 (by decide)
  have a41 := ha 4 1 (by decide)
  have a42 := ha 4 2 (by decide)
  have a43 := ha 4 3 (by decide)
  have a50 := ha 5 0 (by decide)
  have a51 := ha 5 1 (by decide)
  have a52 := ha 5 2 (by decide)
  have a53 := ha 5 3 (by decide)
  have a54 := ha 5 4 (by decide)
  have a60 := ha 6 0 (by decide)
  have a61 := ha 6 1 (by decide)
  have a62 := ha 6 2 (by decide)
  have a63 := ha 6 3 (by decide)
  have a64 := ha 6 4 (by decide)
  have a65 := ha 6 5 (by decide)
  obtain ⟨w, hw⟩ : ∃ w, w = I 0 * I 1 * I 2 * I 3 * I 4 * I 5 * I 6 := ⟨_, rfl⟩
  have ww : w * w = 1 := by rw [hw]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65]
  have wc : ∀ s, w * I s = I s * w := by
    intro s; rw [hw]; fin_cases s <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; simp only [mul_assoc, neg_mul, mul_neg, neg_neg, mul_one, one_mul, neg_inj, q0, sqq q0, q1, sqq q1, a10, swp a10, q2, sqq q2, a20, swp a20, a21, swp a21, q3, sqq q3, a30, swp a30, a31, swp a31, a32, swp a32, q4, sqq q4, a40, swp a40, a41, swp a41, a42, swp a42, a43, swp a43, q5, sqq q5, a50, swp a50, a51, swp a51, a52, swp a52, a53, swp a53, a54, swp a54, q6, sqq q6, a60, swp a60, a61, swp a61, a62, swp a62, a63, swp a63, a64, swp a64, a65, swp a65])
  by_cases h : ∃ u : V8, u ≠ 0 ∧ w *ᵥ u = -u
  · obtain ⟨u, hu, hwu⟩ := h
    let W : Submodule ℝ V8 :=
      { carrier := {x | w *ᵥ x = -x}
        add_mem' := fun {x y} hx hy => by
          simp only [Set.mem_setOf_eq] at *; rw [Matrix.mulVec_add, hx, hy, neg_add]
        zero_mem' := by simp
        smul_mem' := fun c x hx => by
          simp only [Set.mem_setOf_eq] at *; rw [Matrix.mulVec_smul, hx, smul_neg] }
    obtain ⟨b, -, h1, h2⟩ := oct I hs hq ha W (fun s x hx => by
      change w *ᵥ (I s *ᵥ x) = -(I s *ᵥ x)
      rw [Matrix.mulVec_mulVec, wc, ← Matrix.mulVec_mulVec, (hx : w *ᵥ x = -x), Matrix.mulVec_neg])
      (fun x hx => by rw [← hw]; exact hx) u hu hwu
    obtain ⟨Q, q1, q2, q3⟩ := frame_of I hs hq ha 1 (one_mul 1) b h1 (fun s j hj => by rw [one_smul]; exact h2 s j hj)
    exact ⟨1, Q, one_mul 1, q1, q2, q3⟩
  · push Not at h
    have w1 : ∀ x : V8, w *ᵥ x = x := by
      intro x
      by_contra hx
      refine h (x - w *ᵥ x) (fun h0 => hx (sub_eq_zero.1 h0).symm) ?_
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ww, Matrix.one_mulVec, neg_sub]
    obtain ⟨b, -, h1, h2⟩ := oct (fun s => -I s) (fun s => by rw [Matrix.transpose_neg, hs])
      (fun s => by rw [neg_mul_neg, hq]) (fun s t hst => by rw [neg_mul_neg, neg_mul_neg, ha s t hst])
      ⊤ (fun _ _ _ => trivial) (fun x _ => by
        have : -I 0 * -I 1 * -I 2 * -I 3 * -I 4 * -I 5 * -I 6 = -w := by rw [hw]; noncomm_ring
        rw [this, Matrix.neg_mulVec, w1]) (Pi.single 0 1) (by simp) trivial
    obtain ⟨Q, q1, q2, q3⟩ := frame_of I hs hq ha (-1) (by norm_num) b h1
      (fun s j hj => by rw [neg_one_smul]; exact h2 s j hj)
    exact ⟨-1, Q, by norm_num, q1, q2, q3⟩

end cliff
end

section
section cliff
open Matrix
variable (I : Fin 7 → M8) (hs : ∀ s, (I s)ᵀ = -I s) (hq : ∀ s, I s * I s = -1)
  (ha : ∀ s t, s ≠ t → I s * I t = -(I t * I s))
include hs hq ha

omit hs hq ha in
lemma trc (A M Q : M8) : (A * (Qᵀ * M * Q)).trace = (Q * A * Qᵀ * M).trace := by
  have e : A * (Qᵀ * M * Q) = (A * Qᵀ * M) * Q := by simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The products of at most two structures span the skew matrices. -/
lemma compl (M : M8) (hM : Mᵀ = -M) :
    (16 : ℝ) • M = ∑ s, (2 * -(I s * M).trace) • I s +
      ∑ s, ∑ t, (if s = t then (0 : ℝ) else -(I s * I t * M).trace) • (I s * I t) := by
  obtain ⟨ε, Q, hε, q1, q2, h⟩ := frame8 I hs hq ha
  have c := compl_std (Qᵀ * M * Q) (by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hM, Matrix.transpose_transpose]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc])
  have t1 : ∀ s, ε • ((Lr s)ᵀ * (Qᵀ * M * Q)).trace = -(I s * M).trace := by
    intro s
    have : -(I s) = ε • (Q * (Lr s)ᵀ * Qᵀ) := by
      rw [← hs, h]; simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.trace_neg, ← Matrix.neg_mul, this, Matrix.smul_mul, Matrix.trace_smul]
    congr 1
    exact trc _ _ _
  have I2 : ∀ s t, I s * I t = Q * (Lr s * Lr t) * Qᵀ := by
    intro s t
    rw [h s, h t, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε, one_smul]
    calc _ = Q * Lr s * (Qᵀ * Q) * Lr t * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [q1]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  have t2 : ∀ s t, s ≠ t → ((Lr s * Lr t)ᵀ * (Qᵀ * M * Q)).trace = -(I s * I t * M).trace := by
    intro s t hst
    have : -(I s * I t) = Q * (Lr s * Lr t)ᵀ * Qᵀ := by
      have e : (I s * I t)ᵀ = -(I s * I t) := by
        rw [Matrix.transpose_mul, hs, hs, neg_mul_neg, ha t s (Ne.symm hst)]
      rw [← e, I2]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.trace_neg, ← Matrix.neg_mul, this]
    exact trc _ _ _
  have back : M = Q * (Qᵀ * M * Q) * Qᵀ := by
    calc M = (Q * Qᵀ) * M * (Q * Qᵀ) := by rw [q2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have c2 := congrArg (fun X => Q * X * Qᵀ) c
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_sum, Matrix.sum_mul] at c2
  rw [← back] at c2
  rw [c2]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [← t1, h s, smul_smul]
    congr 1
    rw [smul_eq_mul]
    linear_combination (-2 * ((Lr s)ᵀ * (Qᵀ * M * Q)).trace) * hε
  · refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases hst : s = t
    · simp [hst]
    · rw [if_neg hst, if_neg hst, t2 s t hst, I2]

end cliff
end

section
section cliff
open Matrix
variable (I : Fin 7 → M8) (hs : ∀ s, (I s)ᵀ = -I s) (hq : ∀ s, I s * I s = -1)
  (ha : ∀ s t, s ≠ t → I s * I t = -(I t * I s))
include hs hq ha

omit hs hq ha in
lemma tr0 {J Y M : M8} (h1 : J * J = -1) (h2 : Y * J = J * Y) (h3 : M * J = -(J * M)) : (Y * M).trace = 0 := by
  have a : (J * (Y * M * J)).trace = (Y * M * J * J).trace := Matrix.trace_mul_comm _ _
  have b : Y * M * J * J = -(Y * M) := by rw [Matrix.mul_assoc _ J J, h1]; simp
  have c : J * (Y * M * J) = Y * M := by
    calc J * (Y * M * J) = J * Y * (M * J) := by simp only [Matrix.mul_assoc]
      _ = -(Y * (J * J) * M) := by rw [h3, ← h2]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = _ := by rw [h1]; simp
  rw [b, c, Matrix.trace_neg] at a
  linarith

lemma comp (i j : Fin 7) (hij : i ≠ j) (M : M8) (hM : Mᵀ = -M) (mi : M * I i = -(I i * M))
    (mj : M * I j = -(I j * M)) :
    M = (-(I i * I j * M).trace / 8) • (I i * I j) + ∑ s, (-(I s * M).trace / 8) • I s ∧
      (I i * M).trace = 0 ∧ (I j * M).trace = 0 := by
  have c := compl I hs hq ha M hM
  have z : ∀ s t k, s ≠ t → k ≠ s → k ≠ t → M * I k = -(I k * M) → (I s * I t * M).trace = 0 := by
    intro s t k _ h2 h3 h4
    refine tr0 (hq k) ?_ h4
    rw [Matrix.mul_assoc, ha t k (Ne.symm h3), Matrix.mul_neg, ← Matrix.mul_assoc, ha s k (Ne.symm h2)]
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  refine ⟨?_, tr0 (hq i) rfl mi, tr0 (hq j) rfl mj⟩
  have e2 : ∑ s, ∑ t, (if s = t then (0 : ℝ) else -(I s * I t * M).trace) • (I s * I t) =
      (2 * -(I i * I j * M).trace) • (I i * I j) := by
    rw [← Finset.sum_product', ← Finset.sum_subset (s₁ := {(i, j), (j, i)}) (fun _ _ => by simp)]
    · rw [Finset.sum_pair (by simp [hij])]
      simp only [hij, Ne.symm hij, if_false]
      rw [ha j i (Ne.symm hij)]
      simp only [Matrix.neg_mul, Matrix.trace_neg, neg_neg, smul_neg]
      module
    · rintro ⟨s, t⟩ - hst
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hst
      by_cases h : s = t
      · simp [h]
      · simp only [h, if_false]
        have : (I s * I t * M).trace = 0 := by
          by_cases h1 : i = s
          · have h2 : j ≠ t := fun e => hst.1 h1.symm e.symm
            exact z s t j h (fun e => hij (h1.trans e.symm)) h2 mj
          · by_cases h2 : i = t
            · refine z s t j h (fun e => hst.2 e.symm h2.symm) (fun e => hij (h2.trans e.symm)) mj
            · exact z s t i h h1 h2 mi
        rw [this]; simp
  rw [e2] at c
  have c3 : M = (16 : ℝ)⁻¹ • ((16 : ℝ) • M) := by rw [smul_smul]; norm_num
  rw [c, smul_add, Finset.smul_sum, add_comm] at c3
  refine c3.trans ?_
  congr 1
  · rw [smul_smul]; congr 1; ring
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul]; congr 1; ring

/-- The dichotomy. -/
lemma dich (T : Fin 7 → Fin 7 → M8) (t1 : ∀ i j, (T i j)ᵀ = -T i j) (t2 : ∀ i j, T i j = -T j i)
    (t3 : ∀ i j, i ≠ j → T i j * T i j = -1) (t4 : ∀ i j, i ≠ j → T i j * I i = -(I i * T i j))
    (t5 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      I k * T i j + T i j * I k + (I j * T i k + T i k * I j) = 0) :
    (∃ σ : ℝ, σ * σ = 1 ∧ ∀ i j, i ≠ j → T i j = σ • (I i * I j)) ∨
    (∃ β : Fin 7 → Fin 7 → Fin 7 → ℝ, ∀ i j, T i j = ∑ s, β i j s • I s) := by
  have t4' : ∀ i j, i ≠ j → T i j * I j = -(I j * T i j) := by
    intro i j h
    have := t4 j i (Ne.symm h)
    rw [t2 j i] at this
    simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_inj] using this
  obtain ⟨a, haa⟩ : ∃ a : Fin 7 → Fin 7 → ℝ, a = fun i j => -(I i * I j * T i j).trace / 8 := ⟨_, rfl⟩
  have as : ∀ i j, i ≠ j → a i j = a j i := by
    intro i j h
    rw [haa]; beta_reduce
    rw [ha i j h, t2 i j, neg_mul_neg]
  have half : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (I i * I j * I k * (I k * T i j + T i j * I k)).trace = -2 * (I i * I j * T i j).trace := by
    intro i j k h1 h2 h3
    have e1 : I i * I j * I k * (I k * T i j) = -(I i * I j * T i j) := by
      calc _ = I i * I j * (I k * I k) * T i j := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hq]; simp
    have e2 : (I i * I j * I k * (T i j * I k)).trace = -(I i * I j * T i j).trace := by
      have : (I i * I j * I k * T i j * I k).trace = (I k * (I i * I j * I k * T i j)).trace :=
        Matrix.trace_mul_comm _ _
      rw [← Matrix.mul_assoc, this, ← Matrix.trace_neg]
      congr 1
      have e3 : I k * (I i * I j) = I i * I j * I k := by
        rw [← Matrix.mul_assoc, ha k i (Ne.symm h2), Matrix.neg_mul, Matrix.mul_assoc, ha k j (Ne.symm h3)]
        simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      calc _ = I k * (I i * I j) * I k * T i j := by simp only [Matrix.mul_assoc]
        _ = I i * I j * (I k * I k) * T i j := by rw [e3]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hq]; simp
    rw [Matrix.mul_add, Matrix.trace_add, e1, e2, Matrix.trace_neg]; ring
  have ac : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → a i j = a i k := by
    intro i j k h1 h2 h3
    have e := congrArg (fun X => (I i * I j * I k * X).trace) (t5 i j k h1 h2 h3)
    simp only [Matrix.mul_add (I i * I j * I k) (_ + _) (_ + _), Matrix.trace_add, Matrix.mul_zero, Matrix.trace_zero] at e
    rw [half i j k h1 h2 h3] at e
    have : I i * I j * I k = -(I i * I k * I j) := by
      rw [Matrix.mul_assoc, ha j k h3]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
    rw [this, Matrix.neg_mul, Matrix.trace_neg, half i k j h2 h1 (Ne.symm h3)] at e
    rw [haa]; beta_reduce; linarith
  have ac' : ∀ i j k l, i ≠ j → k ≠ l → a i j = a k l := by
    have st : ∀ i j k, i ≠ j → i ≠ k → a i j = a i k := by
      intro i j k h1 h2
      by_cases h : j = k
      · rw [h]
      · exact ac i j k h1 h2 h
    intro i j k l h1 h2
    by_cases h : i = k
    · subst h; exact st i j l h1 h2
    · rw [st i j k h1 h, as i k h, st k i l (Ne.symm h) h2]
  have main : ∀ i j, i ≠ j → ∃ B : M8, ∃ c : ℝ, T i j = a i j • (I i * I j) + B ∧
      B = ∑ s, (-(I s * T i j).trace / 8) • I s ∧ (I i * I j) * B = B * (I i * I j) ∧ B * B = -(c • (1 : M8)) ∧
      ((I i * I j) * B).trace = 0 := by
    intro i j hij
    obtain ⟨m, zi, zj⟩ := comp I hs hq ha i j hij (T i j) (t1 i j) (t4 i j hij) (t4' i j hij)
    obtain ⟨β, hβ⟩ : ∃ β : Fin 7 → ℝ, β = fun s => -(I s * T i j).trace / 8 := ⟨_, rfl⟩
    have b1 : β i = 0 := by rw [hβ]; simp [zi]
    have b2 : β j = 0 := by rw [hβ]; simp [zj]
    have hB : ∑ s, (-(I s * T i j).trace / 8) • I s = ∑ s, β s • I s := by rw [hβ]
    have hXX : I i * I j * (I i * I j) = -1 := by
      calc _ = I i * (I j * I i) * I j := by simp only [Matrix.mul_assoc]
        _ = -((I i * I i) * (I j * I j)) := by
            rw [ha j i (Ne.symm hij)]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = _ := by rw [hq, hq]; simp
    refine ⟨∑ s, β s • I s, ∑ s, β s * β s, ?_, hB.symm, ?_, ?_, ?_⟩
    · rw [← hB, haa]; exact m
    · rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases h1 : s = i
      · rw [h1, b1]; simp
      · by_cases h2 : s = j
        · rw [h2, b2]; simp
        · rw [Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          rw [Matrix.mul_assoc, ha j s (Ne.symm h2), Matrix.mul_neg, ← Matrix.mul_assoc, ha i s (Ne.symm h1)]
          simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    · have e : ∀ s t, (β s • I s) * (β t • I t) + (β t • I t) * (β s • I s) =
          if s = t then -((2 * (β s * β s)) • (1 : M8)) else 0 := by
        intro s t
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        split_ifs with h
        · subst h; rw [hq]; module
        · rw [ha s t h]; module
      have : (2 : ℝ) • ((∑ s, β s • I s) * ∑ s, β s • I s) = (2 : ℝ) • -((∑ s, β s * β s) • (1 : M8)) := by
        have d : (2 : ℝ) • ((∑ s, β s • I s) * ∑ s, β s • I s) =
            ∑ s, ∑ t, ((β s • I s) * (β t • I t) + (β t • I t) * (β s • I s)) := by
          simp only [Finset.sum_add_distrib]
          rw [two_smul, Finset.sum_mul_sum]
          congr 1
          exact Finset.sum_comm
        rw [d]
        simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_neg_distrib, ← Finset.sum_smul,
          ← Finset.mul_sum]
        module
      exact smul_right_injective _ (two_ne_zero) this
    · have mm := congrArg (fun X => (I i * I j * X).trace) m
      simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, hXX, hB] at mm
      have t : (-1 : M8).trace = -8 := by rw [Matrix.trace_neg, Matrix.trace_one]; simp
      rw [t, smul_eq_mul] at mm
      linarith
  by_cases h0 : a 0 1 = 0
  · right
    refine ⟨fun i j s => -(I s * T i j).trace / 8, fun i j => ?_⟩
    by_cases hij : i = j
    · have : T i j = 0 := by
        subst hij
        have := t2 i i
        have h : (2 : ℝ) • T i i = 0 := by rw [two_smul]; nth_rewrite 1 [this]; simp
        exact (smul_eq_zero.1 h).resolve_left two_ne_zero
      simp [this]
    · obtain ⟨B, c, m1, m2, -⟩ := main i j hij
      rw [ac' i j 0 1 hij (by decide), h0, zero_smul, zero_add] at m1
      rw [← m2]; exact m1
  · left
    have z : ∀ i j, i ≠ j → T i j = a 0 1 • (I i * I j) ∧ a 0 1 * a 0 1 = 1 := by
      intro i j hij
      obtain ⟨B, c, m1, -, m3, m4, m5⟩ := main i j hij
      rw [ac' i j 0 1 hij (by decide)] at m1
      have hXX : I i * I j * (I i * I j) = -1 := by
        calc _ = I i * (I j * I i) * I j := by simp only [Matrix.mul_assoc]
          _ = -((I i * I i) * (I j * I j)) := by
              rw [ha j i (Ne.symm hij)]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = _ := by rw [hq, hq]; simp
      obtain ⟨X, hX⟩ : ∃ X, X = I i * I j := ⟨_, rfl⟩
      obtain ⟨α, hα⟩ : ∃ α, α = a 0 1 := ⟨_, rfl⟩
      rw [← hX] at hXX m1 m3 m5
      rw [← hα] at m1 h0
      rw [← hX, ← hα]
      have sq := t3 i j hij
      rw [m1] at sq
      have k : (2 * α) • (X * B) = (α * α + c - 1) • (1 : M8) := by
        have : (α • X + B) * (α • X + B) = (α * α) • (X * X) + α • (X * B) + α • (B * X) + B * B := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]; abel
        rw [this, hXX, m4, ← m3] at sq
        linear_combination (norm := module) sq
      have tk := congrArg Matrix.trace k
      rw [Matrix.trace_smul, m5, Matrix.trace_smul, Matrix.trace_one] at tk
      simp only [smul_eq_mul, mul_zero, Fintype.card_fin] at tk
      have c0 : α * α + c - 1 = 0 := by push_cast at tk; linarith
      rw [c0, zero_smul] at k
      have xb : X * B = 0 := (smul_eq_zero.1 k).resolve_left (mul_ne_zero two_ne_zero h0)
      have B0 : B = 0 := by
        have := congrArg (fun Y => X * Y) xb
        simp only [← Matrix.mul_assoc, hXX, Matrix.mul_zero, Matrix.neg_mul, Matrix.one_mul, neg_eq_zero] at this
        exact this
      have cz : c = 0 := by
        rw [B0, Matrix.zero_mul] at m4
        have := congrFun (congrFun m4 0) 0
        simpa using this
      exact ⟨by rw [m1, B0, add_zero], by linarith⟩
    exact ⟨a 0 1, (z 0 1 (by decide)).2, fun i j h => (z i j h).1⟩

end cliff
end

section
open Matrix
section formA
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Jac (R : ι → ι → ι → ι → ℝ) (u : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l

/-- The polar form of the Jacobi operators. -/
def Pol (R : ι → ι → ι → ι → ℝ) (u v : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun l i => ∑ j, ∑ k, (u j * v k + v j * u k) * R i j k l

lemma Jac_add (R : ι → ι → ι → ι → ℝ) (t : ℝ) (u v : ι → ℝ) :
    Jac R (u + t • v) = Jac R u + t • Pol R u v + (t * t) • Jac R v := by
  ext l i
  simp only [Jac, Pol, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma Jac_smul (R : ι → ι → ι → ι → ℝ) (t : ℝ) (u : ι → ℝ) : Jac R (t • u) = (t * t) • Jac R u := by
  ext l i
  simp only [Jac, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

lemma homog {R : ι → ι → ι → ι → ℝ}
    (hP : ∀ u : ι → ℝ, ∑ i, u i * u i = 1 → Jac R u * Jac R u = Jac R u) (u : ι → ℝ) :
    Jac R u * Jac R u = (u ⬝ᵥ u) • Jac R u := by
  by_cases h0 : u ⬝ᵥ u = 0
  · have : u = 0 := dotProduct_self_eq_zero.1 h0
    subst this
    have : Jac R 0 = 0 := by have := Jac_smul R 0 0; simpa using this
    rw [this]; simp
  · have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)) (Ne.symm h0)
    obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (u ⬝ᵥ u) := ⟨_, rfl⟩
    have r0 : 0 < r := hr ▸ Real.sqrt_pos.2 hp
    have r2 : r * r = u ⬝ᵥ u := hr ▸ Real.mul_self_sqrt hp.le
    have hw : ∑ i, (r⁻¹ • u) i * (r⁻¹ • u) i = 1 := by
      change (r⁻¹ • u) ⬝ᵥ (r⁻¹ • u) = 1
      rw [smul_dotProduct, dotProduct_smul, ← r2, smul_eq_mul, smul_eq_mul]
      field_simp
    have e := hP _ hw
    rw [Jac_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at e
    have e2 := congrArg (fun X => (r * r * (r * r)) • X) e
    simp only [smul_smul] at e2
    have a1 : r * r * (r * r) * (r⁻¹ * r⁻¹ * (r⁻¹ * r⁻¹)) = 1 := by field_simp
    have a2 : r * r * (r * r) * (r⁻¹ * r⁻¹) = r * r := by field_simp
    rw [a1, a2, one_smul, r2] at e2
    exact e2

lemma polar_facts {R : ι → ι → ι → ι → ℝ} (h : ∀ u, Jac R u * Jac R u = (u ⬝ᵥ u) • Jac R u)
    (a b : ι → ℝ) (hab : a ⬝ᵥ b = 0) :
    Jac R a * Pol R a b + Pol R a b * Jac R a = (a ⬝ᵥ a) • Pol R a b ∧
    Pol R a b * Pol R a b + Jac R a * Jac R b + Jac R b * Jac R a = (a ⬝ᵥ a) • Jac R b + (b ⬝ᵥ b) • Jac R a := by
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  have E : ∀ t : ℝ, (Jac R a + t • Pol R a b + (t * t) • Jac R b) * (Jac R a + t • Pol R a b + (t * t) • Jac R b) =
      (a ⬝ᵥ a + t * t * (b ⬝ᵥ b)) • (Jac R a + t • Pol R a b + (t * t) • Jac R b) := by
    intro t
    rw [← Jac_add, h]
    congr 1
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hab, hba]; ring
  have ha := h a
  have hb := h b
  obtain ⟨A, hA⟩ : ∃ A, A = Jac R a := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Jac R b := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Pol R a b := ⟨_, rfl⟩
  rw [← hA] at ha; rw [← hB] at hb
  simp only [← hA, ← hB, ← hC] at E ⊢
  have X : ∀ t : ℝ, (A + t • C + (t * t) • B) * (A + t • C + (t * t) • B) =
      A * A + t • (A * C + C * A) + (t * t) • (C * C + A * B + B * A) + (t * t * t) • (B * C + C * B) +
        (t * t * t * t) • (B * B) := by
    intro t
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    module
  have e1 := E 1
  have e2 := E (-1)
  have e3 := E 2
  have e4 := E (-2)
  rw [X, ha, hb] at e1 e2 e3 e4
  constructor
  · linear_combination (norm := module) (2/3 : ℝ) • e1 - (2/3 : ℝ) • e2 - (1/12 : ℝ) • e3 + (1/12 : ℝ) • e4
  · linear_combination (norm := module) (1/2 : ℝ) • e1 + (1/2 : ℝ) • e2
end formA

section comps
variable {R : (Fin 8 ⊕ Fin 8) → (Fin 8 ⊕ Fin 8) → (Fin 8 ⊕ Fin 8) → (Fin 8 ⊕ Fin 8) → ℝ}

abbrev I2 := Fin 8 ⊕ Fin 8

/-- Data of a curvature tensor whose Jacobi operators are projections of rank 7. -/
structure Dat (R : I2 → I2 → I2 → I2 → ℝ) : Prop where
  r1 : ∀ i j k l, R i j k l = -R j i k l
  r2 : ∀ i j k l, R i j k l = -R i j l k
  r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0
  sq : ∀ u : I2 → ℝ, Jac R u * Jac R u = (u ⬝ᵥ u) • Jac R u
  tr : ∀ a : I2, (Jac R (Pi.single a 1)).trace = 7

lemma Dat.pair (h : Dat R) (i j k l : I2) : R i j k l = R k l i j := by
  have r1 := h.r1; have r2 := h.r2; have r3 := h.r3
  linarith [r3 i j k l, r3 j k l i, r3 k l i j, r3 l i j k, r1 i j k l, r2 i j k l, r1 j k i l,
    r2 j k i l, r1 k i j l, r2 k i j l, r1 j k l i, r2 j k l i, r1 k l j i, r2 k l j i,
    r1 l j k i, r2 l j k i, r1 k l i j, r2 k l i j, r1 l i k j, r2 l i k j, r1 i k l j,
    r2 i k l j, r1 l i j k, r2 l i j k, r1 i j l k, r2 i j l k, r1 j l i k, r2 j l i k]

lemma Dat.flip (h : Dat R) (i j k l : I2) : R i j k l = R j i l k := by
  rw [h.r1, h.r2, neg_neg]

lemma Js (a l i : I2) : Jac R (Pi.single a 1) l i = R i a a l := by
  simp only [Jac, of_apply]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single a] <;> simp +contextual [Pi.single_apply]

lemma Ps (a b l i : I2) : Pol R (Pi.single a 1) (Pi.single b 1) l i = R i a b l + R i b a l := by
  simp only [Pol, of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single a, Finset.sum_eq_single b] <;> simp +contextual [Pi.single_apply]
  · rw [Finset.sum_eq_single b, Finset.sum_eq_single a] <;> simp +contextual [Pi.single_apply]

lemma Dat.jsymm (h : Dat R) (a l i : I2) : R i a a l = R l a a i := by
  rw [h.flip, h.pair]

/-- squares of the columns -/
lemma Dat.col (h : Dat R) (a i : I2) : R i a a i = ∑ l, R i a a l * R i a a l := by
  have := congrFun (congrFun (h.sq (Pi.single a 1)) i) i
  rw [Matrix.mul_apply] at this
  simp only [Js, Matrix.smul_apply, smul_eq_mul] at this
  have o : (Pi.single a (1 : ℝ) : I2 → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by simp
  rw [o, one_mul] at this
  rw [← this]
  exact Finset.sum_congr rfl fun l _ => by rw [h.jsymm a i l]

lemma Dat.nn (h : Dat R) (a i : I2) : 0 ≤ R i a a i := by
  rw [h.col]; exact Finset.sum_nonneg fun l _ => mul_self_nonneg _

lemma Dat.zero_of (h : Dat R) {a i : I2} (h0 : R i a a i = 0) (l : I2) : R i a a l = 0 := by
  rw [h.col] at h0
  have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (R i a a l)).1 h0 l (Finset.mem_univ _)
  exact mul_self_eq_zero.1 this

lemma Dat.le (h : Dat R) (a i : I2) : R i a a i ≤ 1 := by
  have := Finset.single_le_sum (f := fun l => R i a a l * R i a a l) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [← h.col] at this
  beta_reduce at this
  nlinarith [h.nn a i]

lemma Dat.diag (h : Dat R) (a l : I2) : R a a a l = 0 ∧ R l a a a = 0 := by
  have := h.r1 a a a l
  have e : R a a a l = 0 := by linarith
  exact ⟨e, by rw [h.jsymm, e]⟩

lemma Dat.one_of (h : Dat R) {a i : I2} (h1 : R i a a i = 1) (l : I2) : R i a a l = if l = i then 1 else 0 := by
  split_ifs with hl
  · rw [hl, h1]
  · have e := h.col a i
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h1] at e
    have e0 : ∑ l ∈ Finset.univ.erase i, R i a a l * R i a a l = 0 := by linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (R i a a l)).1 e0 l
      (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)
    exact mul_self_eq_zero.1 this

/-- A clique: eight vectors, each a fixed vector of the Jacobi operators of the others. -/
def Clq (R : I2 → I2 → I2 → I2 → ℝ) (g : Fin 8 → I2) : Prop :=
  ∀ i j, i ≠ j → R (g j) (g i) (g i) (g j) = 1

lemma trs (h : Dat R) (a : I2) : ∑ j : Fin 8, R (.inl j) a a (.inl j) + ∑ p : Fin 8, R (.inr p) a a (.inr p) = 7 := by
  rw [← h.tr a, Matrix.trace, Fintype.sum_sum_type]
  simp only [Matrix.diag, Js]

lemma sum_clq {g : Fin 8 → I2} (h : Dat R) (c : Clq R g) (i : Fin 8) : ∑ j, R (g j) (g i) (g i) (g j) = 7 := by
  have : ∀ j, R (g j) (g i) (g i) (g j) = 1 - if j = i then (1 : ℝ) else 0 := by
    intro j
    split_ifs with hj
    · rw [hj, (h.diag _ _).1]; ring
    · rw [c i j (Ne.symm hj)]; ring
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp; norm_num

/-- The complement of a clique is a clique, and the two cliques do not see each other. -/
lemma cross (h : Dat R) (c : Clq R Sum.inl) (i p : Fin 8) : R (.inr p) (.inl i) (.inl i) (.inr p) = 0 := by
  have t := trs h (.inl i)
  rw [sum_clq h c] at t
  have : ∑ p : Fin 8, R (.inr p) (.inl i) (.inl i) (.inr p) = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun p _ => h.nn _ _).1 this p (Finset.mem_univ _)

lemma cross' (h : Dat R) (c : Clq R Sum.inl) (i p : Fin 8) : R (.inl i) (.inr p) (.inr p) (.inl i) = 0 := by
  rw [h.flip]; exact cross h c i p

lemma clq' (h : Dat R) (c : Clq R Sum.inl) : Clq R Sum.inr := by
  intro p q hpq
  have t := trs h (.inr p)
  simp only [cross' h c, Finset.sum_const_zero, zero_add] at t
  by_contra hne
  have hlt : R (.inr q) (.inr p) (.inr p) (.inr q) < 1 := lt_of_le_of_ne (h.le _ _) hne
  have hle : ∀ r : Fin 8, R (.inr r) (.inr p) (.inr p) (.inr r) ≤ 1 - if r = p then (1 : ℝ) else 0 := by
    intro r
    split_ifs with hr
    · rw [hr, (h.diag _ _).1]; norm_num
    · rw [sub_zero]; exact h.le _ _
  have := Finset.sum_lt_sum (fun r _ => hle r) ⟨q, Finset.mem_univ q, by rw [if_neg (Ne.symm hpq), sub_zero]; exact hlt⟩
  rw [t, Finset.sum_sub_distrib] at this
  simp at this
  norm_num at this

/-- The polar operators of a clique, on the clique and on the complement. -/
lemma polz (h : Dat R) {a b c : I2} (hab : a ≠ b)
    (h1 : ∀ l, R c a a l = if l = c then 1 else 0) (h2 : ∀ l, R c b b l = if l = c then 1 else 0) (l : I2) :
    R c a b l + R c b a l = 0 := by
  have ab : (Pi.single a (1 : ℝ) : I2 → ℝ) ⬝ᵥ Pi.single b 1 = 0 := by simp [hab]
  have oa : ∀ a : I2, (Pi.single a (1 : ℝ) : I2 → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by intro a; simp
  obtain ⟨-, f⟩ := polar_facts h.sq _ _ ab
  have e := congrFun (congrFun f c) c
  simp only [Matrix.add_apply, Matrix.smul_apply, oa, one_smul, smul_eq_mul, one_mul, Matrix.mul_apply, Js, Ps, h1, h2,
    h.jsymm a c, h.jsymm b c] at e
  have s : ∑ x, (R c a b x + R c b a x) * (R c a b x + R c b a x) = 0 := by
    have : ∀ x, (R x a b c + R x b a c) = (R c a b x + R c b a x) := by
      intro x; rw [h.flip x a b c, h.pair a x c b, h.flip x b a c, h.pair b x c a]; ring
    simp only [this] at e
    simp at e
    rw [Fintype.sum_sum_type]; exact e
  have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (R c a b l + R c b a l)).1 s l (Finset.mem_univ _)
  exact mul_self_eq_zero.1 this

lemma polz0 (h : Dat R) {a b c : I2} (hab : a ≠ b)
    (h1 : ∀ l, R c a a l = 0) (h2 : ∀ l, R c b b l = 0) (l : I2) : R c a b l + R c b a l = 0 := by
  have ab : (Pi.single a (1 : ℝ) : I2 → ℝ) ⬝ᵥ Pi.single b 1 = 0 := by simp [hab]
  have oa : ∀ a : I2, (Pi.single a (1 : ℝ) : I2 → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by intro a; simp
  obtain ⟨-, f⟩ := polar_facts h.sq _ _ ab
  have e := congrFun (congrFun f c) c
  simp only [Matrix.add_apply, Matrix.smul_apply, oa, one_smul, smul_eq_mul, one_mul, Matrix.mul_apply, Js, Ps, h1, h2,
    h.jsymm a c, h.jsymm b c] at e
  have s : ∑ x, (R c a b x + R c b a x) * (R c a b x + R c b a x) = 0 := by
    have : ∀ x, (R x a b c + R x b a c) = (R c a b x + R c b a x) := by
      intro x; rw [h.flip x a b c, h.pair a x c b, h.flip x b a c, h.pair b x c a]; ring
    simp only [this] at e
    simpa using e
  have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (R c a b l + R c b a l)).1 s l (Finset.mem_univ _)
  exact mul_self_eq_zero.1 this

end comps
end

section
open Matrix
section comps2
variable {R : I2 → I2 → I2 → I2 → ℝ}

/-- On a clique the tensor has constant curvature one, for every last argument. -/
lemma cst3 (h : Dat R) {g : Fin 8 → I2} (hg : Function.Injective g) (c : Clq R g) (i j k : Fin 8) (l : I2) :
    R (g i) (g j) (g k) l = (if l = g i ∧ j = k then 1 else 0) - (if l = g j ∧ i = k then 1 else 0) := by
  have S : ∀ k i j : Fin 8, R (g k) (g i) (g j) l + R (g k) (g j) (g i) l =
      2 * (if l = g k ∧ i = j then 1 else 0) - (if l = g j ∧ i = k then 1 else 0) - (if l = g i ∧ j = k then 1 else 0) := by
    intro k i j
    have d : ∀ a b, a ≠ b → ∀ l, R (g b) (g a) (g a) l = if l = g b then 1 else 0 := fun a b hab l => h.one_of (c a b hab) l
    by_cases hij : i = j
    · subst hij
      by_cases hik : i = k
      · subst hik
        rw [(h.diag _ _).1]
        simp only [and_true]; ring
      · rw [d i k hik]; simp only [hik, and_true, and_false, if_false]; ring
    · by_cases hik : i = k
      · subst hik
        have h1 : R (g i) (g i) (g j) l = 0 := by have := h.r1 (g i) (g i) (g j) l; linarith
        rw [h1, h.r1 (g i) (g j), d i j hij]
        simp [hij, Ne.symm hij]
      · by_cases hjk : j = k
        · subst hjk
          have h1 : R (g j) (g j) (g i) l = 0 := by have := h.r1 (g j) (g j) (g i) l; linarith
          rw [h1, h.r1 (g j) (g i), d j i (Ne.symm hij)]
          simp [hij, Ne.symm hij]
        · rw [polz h (fun e => hij (hg e)) (d i k hik) (d j k hjk) l]
          simp [hij, hik, hjk]
  have e1 := S i j k
  have e2 := S j k i
  have e3 := S k i j
  have a1 := h.r1 (g i) (g j) (g k) l
  have a2 := h.r1 (g j) (g k) (g i) l
  have a3 := h.r1 (g k) (g i) (g j) l
  have b := h.r3 (g i) (g j) (g k) l
  simp only [eq_comm (a := k) (b := j), eq_comm (a := k) (b := i), eq_comm (a := j) (b := i)] at e1 e2 e3 ⊢
  linarith

lemma mixL (h : Dat R) (c : Clq R Sum.inl) (p i j : Fin 8) (l : I2) :
    R (.inr p) (.inl i) (.inl j) l + R (.inr p) (.inl j) (.inl i) l = 0 := by
  by_cases hij : i = j
  · subst hij; rw [h.zero_of (cross h c i p)]; ring
  · exact polz0 h (fun e => hij (Sum.inl_injective e)) (h.zero_of (cross h c i p)) (h.zero_of (cross h c j p)) l

lemma mixR (h : Dat R) (c : Clq R Sum.inl) (i p q : Fin 8) (l : I2) :
    R (.inl i) (.inr p) (.inr q) l + R (.inl i) (.inr q) (.inr p) l = 0 := by
  by_cases hij : p = q
  · subst hij; rw [h.zero_of (cross' h c i p)]; ring
  · exact polz0 h (fun e => hij (Sum.inr_injective e)) (h.zero_of (cross' h c i p)) (h.zero_of (cross' h c i q)) l

/-- The mixed part of the tensor. -/
def TT (R : I2 → I2 → I2 → I2 → ℝ) (i j : Fin 8) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun q p => R (.inl j) (.inl i) (.inr p) (.inr q) + R (.inl j) (.inr p) (.inl i) (.inr q)

lemma TT_anti (h : Dat R) (c : Clq R Sum.inl) (i j : Fin 8) : TT R i j = -TT R j i := by
  ext q p
  simp only [TT, of_apply, Matrix.neg_apply]
  have a := mixL h c p i j (.inr q)
  linarith [h.r1 (.inl j) (.inl i) (.inr p) (.inr q), h.r1 (.inl j) (.inr p) (.inl i) (.inr q),
    h.r1 (.inl i) (.inr p) (.inl j) (.inr q)]

lemma TT_skew (h : Dat R) (c : Clq R Sum.inl) (i j : Fin 8) : (TT R i j)ᵀ = -TT R i j := by
  ext p q
  simp only [TT, of_apply, Matrix.neg_apply, Matrix.transpose_apply]
  have a := mixR h c j p q (.inl i)
  linarith [h.r2 (.inl j) (.inl i) (.inr p) (.inr q), h.r2 (.inl j) (.inr p) (.inl i) (.inr q),
    h.r2 (.inl j) (.inr q) (.inl i) (.inr p)]

/-- The bilinear form of the mixed part. -/
def Tt (T : Fin 8 → Fin 8 → Matrix (Fin 8) (Fin 8) ℝ) (x x' : Fin 8 → ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  ∑ i, ∑ j, (x i * x' j) • T i j

lemma Jmv (u v : I2 → ℝ) (l : I2) : (Jac R u *ᵥ v) l = ∑ a, ∑ b, ∑ c, v a * (u b * u c) * R a b c l := by
  simp only [mulVec, dotProduct, Jac, of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

lemma anti_sum (y : Fin 8 → ℝ) (m : Fin 8 → Fin 8 → ℝ) (hm : ∀ p q, m p q + m q p = 0) :
    ∑ p, ∑ q, y p * y q * m p q = 0 := by
  have e : ∑ p, ∑ q, y p * y q * m p q = ∑ p, ∑ q, y p * y q * m q p := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have : ∑ p, ∑ q, y p * y q * m p q + ∑ p, ∑ q, y p * y q * m q p = 0 := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by rw [← mul_add, hm, mul_zero]
  linarith

lemma cc_sum (x x' : Fin 8 → ℝ) (k : Fin 8) :
    ∑ a, ∑ b, ∑ c, x' a * (x b * x c) * ((if k = a ∧ b = c then (1 : ℝ) else 0) - (if k = b ∧ a = c then 1 else 0)) =
      (x ⬝ᵥ x) * x' k - (x ⬝ᵥ x') * x k := by
  simp only [mul_sub, Finset.sum_sub_distrib, ite_and, mul_ite, mul_one, mul_zero]
  congr 1
  · rw [Finset.sum_eq_single k]
    · simp [dotProduct, Finset.sum_mul, Finset.mul_sum, mul_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · simp only [dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp

/-- Normal form of the Jacobi operators, first component. -/
lemma nf1 (h : Dat R) (c : Clq R Sum.inl) (x y x' y' : Fin 8 → ℝ) (k : Fin 8) :
    (Jac R (Sum.elim x y) *ᵥ Sum.elim x' y') (.inl k) =
      (x ⬝ᵥ x) * x' k - (x ⬝ᵥ x') * x k + ∑ i, x i * (y' ⬝ᵥ (TT R i k *ᵥ y)) := by
  have c' := clq' h c
  rw [Jmv]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  have t0 : ∑ a : Fin 8, ∑ b : Fin 8, ∑ d : Fin 8, x' a * (x b * x d) * R (.inl a) (.inl b) (.inl d) (.inl k) =
      (x ⬝ᵥ x) * x' k - (x ⬝ᵥ x') * x k := by
    rw [← cc_sum]
    simp only [cst3 h Sum.inl_injective c, Sum.inl.injEq]
  have z1 : ∀ a b p : Fin 8, R (.inl a) (.inl b) (.inr p) (.inl k) = 0 := fun a b p => by
    rw [h.r2, cst3 h Sum.inl_injective c]; simp
  have z2 : ∀ a b p : Fin 8, R (.inl a) (.inr p) (.inl b) (.inl k) = 0 := fun a b p => by
    rw [h.pair, cst3 h Sum.inl_injective c]; simp
  have z3 : ∀ a b p : Fin 8, R (.inr p) (.inl a) (.inl b) (.inl k) = 0 := fun a b p => by
    rw [h.r1, z2, neg_zero]
  have z4 : ∀ p q r : Fin 8, R (.inr p) (.inr q) (.inr r) (.inl k) = 0 := fun a b p => by
    rw [cst3 h Sum.inr_injective c']; simp
  have z5 : ∑ a : Fin 8, ∑ p : Fin 8, ∑ q : Fin 8, x' a * (y p * y q) * R (.inl a) (.inr p) (.inr q) (.inl k) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [mul_assoc (x' a), ← Finset.mul_sum]
    rw [anti_sum y _ fun p q => mixR h c a p q _, mul_zero]
  have key : ∑ p : Fin 8, ∑ q : Fin 8, ∑ i : Fin 8, y' p * (y q * x i) * R (.inr p) (.inr q) (.inl i) (.inl k) +
      ∑ p : Fin 8, ∑ i : Fin 8, ∑ q : Fin 8, y' p * (x i * y q) * R (.inr p) (.inl i) (.inr q) (.inl k) =
      ∑ i, x i * (y' ⬝ᵥ (TT R i k *ᵥ y)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, TT, of_apply]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (i p : Fin 8) => ∑ q, x i * (y' p * _)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm (f := fun (q i : Fin 8) => y' p * (y q * x i) * _), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [h.pair (.inr p) (.inr q), h.flip (.inl i) (.inl k), h.flip (.inr p) (.inl i), h.pair (.inl i) (.inr p)]
    ring
  rw [← key, t0, z5]
  simp only [z1, z2, z3, z4, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  ring

lemma nf2 (h : Dat R) (c : Clq R Sum.inl) (x y x' y' : Fin 8 → ℝ) (k : Fin 8) :
    (Jac R (Sum.elim x y) *ᵥ Sum.elim x' y') (.inr k) =
      (y ⬝ᵥ y) * y' k - (y ⬝ᵥ y') * y k + (Tt (TT R) x x' *ᵥ y) k := by
  have c' := clq' h c
  rw [Jmv]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  have t0 : ∑ a : Fin 8, ∑ b : Fin 8, ∑ d : Fin 8, y' a * (y b * y d) * R (.inr a) (.inr b) (.inr d) (.inr k) =
      (y ⬝ᵥ y) * y' k - (y ⬝ᵥ y') * y k := by
    rw [← cc_sum]
    simp only [cst3 h Sum.inr_injective c', Sum.inr.injEq]
  have z1 : ∀ a b p : Fin 8, R (.inr a) (.inr b) (.inl p) (.inr k) = 0 := fun a b p => by
    rw [h.r2, cst3 h Sum.inr_injective c']; simp
  have z2 : ∀ a b p : Fin 8, R (.inr a) (.inl p) (.inr b) (.inr k) = 0 := fun a b p => by
    rw [h.pair, cst3 h Sum.inr_injective c']; simp
  have z3 : ∀ a b p : Fin 8, R (.inl p) (.inr a) (.inr b) (.inr k) = 0 := fun a b p => by
    rw [h.r1, z2, neg_zero]
  have z4 : ∀ p q r : Fin 8, R (.inl p) (.inl q) (.inl r) (.inr k) = 0 := fun a b p => by
    rw [cst3 h Sum.inl_injective c]; simp
  have z5 : ∑ a : Fin 8, ∑ p : Fin 8, ∑ q : Fin 8, y' a * (x p * x q) * R (.inr a) (.inl p) (.inl q) (.inr k) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    simp only [mul_assoc (y' a), ← Finset.mul_sum]
    rw [anti_sum x _ fun p q => mixL h c a p q _, mul_zero]
  have key : ∑ j : Fin 8, ∑ i : Fin 8, ∑ q : Fin 8, x' j * (x i * y q) * R (.inl j) (.inl i) (.inr q) (.inr k) +
      ∑ j : Fin 8, ∑ q : Fin 8, ∑ i : Fin 8, x' j * (y q * x i) * R (.inl j) (.inr q) (.inl i) (.inr k) =
      (Tt (TT R) x x' *ᵥ y) k := by
    have ex : (Tt (TT R) x x' *ᵥ y) k = ∑ i, ∑ j, x i * x' j * (TT R i j *ᵥ y) k := by
      simp only [Tt, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [ex]
    simp only [mulVec, dotProduct, Finset.mul_sum, TT, of_apply]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (i j : Fin 8) => ∑ q, x i * x' j * _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm (f := fun (q i : Fin 8) => x' j * (y q * x i) * _), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [← key, t0, z5]
  simp only [z1, z2, z3, z4, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  ring
end comps2
end

section
open Matrix
section fin1
variable {R : I2 → I2 → I2 → I2 → ℝ}

lemma sumdot (x x' y y' : Fin 8 → ℝ) : (Sum.elim x y : I2 → ℝ) ⬝ᵥ Sum.elim x' y' = x ⬝ᵥ x' + y ⬝ᵥ y' := by
  simp [dotProduct, Fintype.sum_sum_type]

lemma nrm (h : Dat R) (c : Clq R Sum.inl) (x x' y : Fin 8 → ℝ) :
    (Tt (TT R) x x' *ᵥ y) ⬝ᵥ (Tt (TT R) x x' *ᵥ y) = ((x ⬝ᵥ x) * (x' ⬝ᵥ x') - (x ⬝ᵥ x') * (x ⬝ᵥ x')) * (y ⬝ᵥ y) := by
  obtain ⟨u, hu⟩ : ∃ u : I2 → ℝ, u = Sum.elim x y := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : I2 → ℝ, v = Sum.elim x' 0 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin 8 → ℝ, p = (x ⬝ᵥ x) • x' - (x ⬝ᵥ x') • x := ⟨_, rfl⟩
  have hw : Jac R u *ᵥ v = Sum.elim p (Tt (TT R) x x' *ᵥ y) := by
    ext l
    rw [hu, hv]
    rcases l with k | k
    · rw [nf1 h c, hp]; simp
    · rw [nf2 h c]; simp
  have sy : (Jac R u)ᵀ = Jac R u := by
    ext l i
    simp only [Jac, transpose_apply, of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [h.flip, h.pair]; ring
  have e : (Jac R u *ᵥ v) ⬝ᵥ (Jac R u *ᵥ v) = (u ⬝ᵥ u) * (v ⬝ᵥ (Jac R u *ᵥ v)) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, sy, mulVec_mulVec, h.sq, smul_mulVec, smul_dotProduct, dotProduct_comm]
    rw [smul_eq_mul, dotProduct_comm v]
  rw [hw, hu, hv, sumdot, sumdot, sumdot, hp] at e
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, zero_dotProduct] at e
  have : x' ⬝ᵥ x = x ⬝ᵥ x' := dotProduct_comm _ _
  rw [this] at e
  linear_combination e

lemma sq_of_nrm {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} {c : ℝ}
    (h : ∀ y, (M *ᵥ y) ⬝ᵥ (M *ᵥ y) = c * (y ⬝ᵥ y)) : Mᵀ * M = c • (1 : Matrix n n ℝ) := by
  have p : ∀ y z, (M *ᵥ y) ⬝ᵥ (M *ᵥ z) = c * (y ⬝ᵥ z) := by
    intro y z
    have a := h (y + z)
    simp only [mulVec_add, add_dotProduct, dotProduct_add, h y, h z] at a
    rw [dotProduct_comm (M *ᵥ z), dotProduct_comm z y] at a
    linarith
  ext i j
  have := p (Pi.single i 1) (Pi.single j 1)
  simp only [mulVec_single_one] at this
  rw [mul_apply, Matrix.smul_apply, one_apply]
  simp only [dotProduct, Matrix.col_apply, Pi.single_apply] at this
  simpa [eq_comm] using this

lemma Tt_single (T : Fin 8 → Fin 8 → Matrix (Fin 8) (Fin 8) ℝ) (i j : Fin 8) :
    Tt T (Pi.single i 1) (Pi.single j 1) = T i j := by
  unfold Tt
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j] <;> simp +contextual [Pi.single_apply]

lemma Tt_add1 (T : Fin 8 → Fin 8 → Matrix (Fin 8) (Fin 8) ℝ) (x z x' : Fin 8 → ℝ) :
    Tt T (x + z) x' = Tt T x x' + Tt T z x' := by
  simp only [Tt, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
lemma Tt_add2 (T : Fin 8 → Fin 8 → Matrix (Fin 8) (Fin 8) ℝ) (x z x' : Fin 8 → ℝ) :
    Tt T x (x' + z) = Tt T x x' + Tt T x z := by
  simp only [Tt, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

lemma Tt_skew {T : Fin 8 → Fin 8 → Matrix (Fin 8) (Fin 8) ℝ} (h : ∀ i j, (T i j)ᵀ = -T i j) (x x' : Fin 8 → ℝ) :
    (Tt T x x')ᵀ = -Tt T x x' := by
  simp only [Tt, Matrix.transpose_sum, Matrix.transpose_smul, h, smul_neg, Finset.sum_neg_distrib]

lemma Tt_anti {T : Fin 8 → Fin 8 → Matrix (Fin 8) (Fin 8) ℝ} (h : ∀ i j, T i j = -T j i) (x x' : Fin 8 → ℝ) :
    Tt T x x' = -Tt T x' x := by
  simp only [Tt]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j i, smul_neg, mul_comm]

/-- The square of the mixed part. -/
lemma Tsq (h : Dat R) (c : Clq R Sum.inl) (x x' : Fin 8 → ℝ) :
    Tt (TT R) x x' * Tt (TT R) x x' = -(((x ⬝ᵥ x) * (x' ⬝ᵥ x') - (x ⬝ᵥ x') * (x ⬝ᵥ x')) • (1 : Matrix (Fin 8) (Fin 8) ℝ)) := by
  have := sq_of_nrm (nrm h c x x')
  rw [Tt_skew (TT_skew h c), Matrix.neg_mul] at this
  rw [← this, neg_neg]

lemma T_sq (h : Dat R) (c : Clq R Sum.inl) {i j : Fin 8} (hij : i ≠ j) : TT R i j * TT R i j = -1 := by
  have := Tsq h c (Pi.single i 1) (Pi.single j 1)
  rw [Tt_single] at this
  simpa [hij] using this

lemma T_ac (h : Dat R) (c : Clq R Sum.inl) {i j k : Fin 8} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    TT R i j * TT R i k + TT R i k * TT R i j = 0 := by
  have a := Tsq h c (Pi.single i 1) (Pi.single j 1 + Pi.single k 1)
  rw [Tt_add2, Tt_single, Tt_single] at a
  have o : (Pi.single j (1 : ℝ) + Pi.single k 1 : Fin 8 → ℝ) ⬝ᵥ (Pi.single j 1 + Pi.single k 1) = 2 := by
    simp [dotProduct_add, hjk, Ne.symm hjk]; norm_num
  have o2 : (Pi.single i (1 : ℝ) : Fin 8 → ℝ) ⬝ᵥ (Pi.single j 1 + Pi.single k 1) = 0 := by
    simp [dotProduct_add, hij, hik]
  have o3 : (Pi.single i (1 : ℝ) : Fin 8 → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp
  rw [o, o2, o3] at a
  have b := T_sq h c hij
  have d := T_sq h c hik
  simp only [Matrix.add_mul, Matrix.mul_add] at a
  linear_combination (norm := module) a - b - d

lemma T_four (h : Dat R) (c : Clq R Sum.inl) {a b i j : Fin 8} (h1 : a ≠ b) (h2 : i ≠ j) (h3 : a ≠ i) (h4 : a ≠ j)
    (h5 : b ≠ i) (h6 : b ≠ j) :
    TT R a i * TT R b j + TT R b j * TT R a i + (TT R a j * TT R b i + TT R b i * TT R a j) = 0 := by
  have e := Tsq h c (Pi.single a 1 + Pi.single b 1) (Pi.single i 1 + Pi.single j 1)
  simp only [Tt_add2, Tt_add1, Tt_single] at e
  have o : ∀ {j k : Fin 8}, j ≠ k → (Pi.single j (1 : ℝ) + Pi.single k 1 : Fin 8 → ℝ) ⬝ᵥ (Pi.single j 1 + Pi.single k 1) = 2 := by
    intro j k hjk
    simp [dotProduct_add, hjk, Ne.symm hjk]; norm_num
  have o2 : (Pi.single a (1 : ℝ) + Pi.single b 1 : Fin 8 → ℝ) ⬝ᵥ (Pi.single i 1 + Pi.single j 1) = 0 := by
    simp [dotProduct_add, h3, h4, h5, h6, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]
  rw [o h1, o h2, o2] at e
  have s1 := T_sq h c h3
  have s2 := T_sq h c h4
  have s3 := T_sq h c h5
  have s4 := T_sq h c h6
  have c1 := T_ac h c h3 h4 h2
  have c2 := T_ac h c h5 h6 h2
  have an : ∀ i, TT R a i * TT R b i + TT R b i * TT R a i = TT R i a * TT R i b + TT R i b * TT R i a := by
    intro i
    rw [TT_anti h c a i, TT_anti h c b i]; simp only [neg_mul_neg]
  have c3 := (an i).trans (T_ac h c (Ne.symm h3) (Ne.symm h5) h1)
  have c4 := (an j).trans (T_ac h c (Ne.symm h4) (Ne.symm h6) h1)
  simp only [Matrix.add_mul, Matrix.mul_add] at e
  linear_combination (norm := module) e - s1 - s2 - s3 - s4 - c1 - c2 - c3 - c4

end fin1
end

section
open Matrix
section ends
variable {R : I2 → I2 → I2 → I2 → ℝ}

abbrev M8' := Matrix (Fin 8) (Fin 8) ℝ

def Sm (s : Fin 8 → M8') (x : Fin 8 → ℝ) : M8' := ∑ i, x i • s i

lemma Sm_add (s : Fin 8 → M8') (x z : Fin 8 → ℝ) : Sm s (x + z) = Sm s x + Sm s z := by
  simp only [Sm, Pi.add_apply, add_smul, Finset.sum_add_distrib]

lemma dd (M : M8') (a b : Fin 8 → ℝ) : (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
  rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]

/-- An orthogonal system `s` of eight matrices. -/
structure Sys (s : Fin 8 → M8') : Prop where
  l : ∀ i j, (s i)ᵀ * s j + (s j)ᵀ * s i = (if i = j then (2 : ℝ) else 0) • (1 : M8')
  r : ∀ i j, s i * (s j)ᵀ + s j * (s i)ᵀ = (if i = j then (2 : ℝ) else 0) • (1 : M8')

lemma dbl_sum (x z : Fin 8 → ℝ) (f : Fin 8 → Fin 8 → M8')
    (h : ∀ i j, f i j + f j i = (if i = j then (2 : ℝ) else 0) • (1 : M8')) :
    ∑ i, ∑ j, (x i * z j) • f i j + ∑ i, ∑ j, (z i * x j) • f i j = (2 * (x ⬝ᵥ z)) • (1 : M8') := by
  have e : ∑ i, ∑ j, (z i * x j) • f i j = ∑ i, ∑ j, (x i * z j) • f j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]
  rw [e]
  simp only [← Finset.sum_add_distrib, ← smul_add, h]
  rw [dotProduct, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, smul_smul]; congr 1; ring
  · intro b _ hb; rw [if_neg (Ne.symm hb), zero_smul, smul_zero]
  · simp

lemma Sys.pl {s : Fin 8 → M8'} (h : Sys s) (x z : Fin 8 → ℝ) :
    (Sm s x)ᵀ * Sm s z + (Sm s z)ᵀ * Sm s x = (2 * (x ⬝ᵥ z)) • (1 : M8') := by
  rw [← dbl_sum x z (fun i j => (s i)ᵀ * s j) h.l]
  simp only [Sm, Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]

lemma Sys.pr {s : Fin 8 → M8'} (h : Sys s) (x z : Fin 8 → ℝ) :
    Sm s x * (Sm s z)ᵀ + Sm s z * (Sm s x)ᵀ = (2 * (x ⬝ᵥ z)) • (1 : M8') := by
  rw [← dbl_sum x z (fun i j => s i * (s j)ᵀ) h.r]
  simp only [Sm, Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1 <;> exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]

lemma Sys.sl {s : Fin 8 → M8'} (h : Sys s) (x : Fin 8 → ℝ) : (Sm s x)ᵀ * Sm s x = (x ⬝ᵥ x) • (1 : M8') := by
  linear_combination (norm := module) (1/2 : ℝ) • h.pl x x
lemma Sys.sr {s : Fin 8 → M8'} (h : Sys s) (x : Fin 8 → ℝ) : Sm s x * (Sm s x)ᵀ = (x ⬝ᵥ x) • (1 : M8') := by
  linear_combination (norm := module) (1/2 : ℝ) • h.pr x x

lemma Sm_single (s : Fin 8 → M8') (k : Fin 8) : Sm s (Pi.single k 1) = s k := by
  unfold Sm
  rw [Finset.sum_eq_single k] <;> simp +contextual [Pi.single_apply]

lemma Tt_of {T : Fin 8 → Fin 8 → M8'} {s : Fin 8 → M8'} {σ : ℝ}
    (hT : ∀ i j, T i j = σ • (s j * (s i)ᵀ - (if i = j then (1 : ℝ) else 0) • (1 : M8'))) (x z : Fin 8 → ℝ) :
    Tt T x z = σ • (Sm s z * (Sm s x)ᵀ - (x ⬝ᵥ z) • (1 : M8')) := by
  simp only [Tt, hT, smul_comm _ σ, ← Finset.smul_sum]
  congr 1
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  · simp only [Sm, Matrix.transpose_sum, Matrix.transpose_smul, Finset.sum_mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_comm]
    first | done | exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]
  · rw [dotProduct, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl, one_smul]
    · intro b _ hb; rw [if_neg (Ne.symm hb), zero_smul, smul_zero]
    · simp

lemma sum_mid (T : Fin 8 → Fin 8 → M8') (x y y' : Fin 8 → ℝ) (k : Fin 8) :
    ∑ i, x i * (y' ⬝ᵥ (T i k *ᵥ y)) = y' ⬝ᵥ (Tt T x (Pi.single k 1) *ᵥ y) := by
  have : Tt T x (Pi.single k 1) = ∑ i, x i • T i k := by
    unfold Tt
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single k] <;> simp +contextual [Pi.single_apply]
  rw [this, Matrix.sum_mulVec, dotProduct_sum]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma single_dot (x : Fin 8 → ℝ) (k : Fin 8) : x ⬝ᵥ Pi.single k 1 = x k := by simp

lemma parsev {V : M8'} {c : ℝ} (h : Vᵀ * V = c • (1 : M8')) : V * Vᵀ = c • (1 : M8') := by
  by_cases hc : c = 0
  · rw [hc, zero_smul] at h ⊢
    have := (conjTranspose_mul_self_eq_zero (A := V)).1 (by rw [conjTranspose_eq_transpose_of_trivial]; exact h)
    rw [this, Matrix.zero_mul]
  · have a : (c⁻¹ • Vᵀ) * V = 1 := by rw [Matrix.smul_mul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have b := mul_eq_one_comm.1 a
    rw [Matrix.mul_smul] at b
    rw [← b, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Sign +1: the spaces are the fibres of one splitting. -/
lemma end_plus (h : Dat R) (c : Clq R Sum.inl) {s : Fin 8 → M8'} (hs : Sys s)
    (hT : ∀ i j, TT R i j = (1 : ℝ) • (s j * (s i)ᵀ - (if i = j then (1 : ℝ) else 0) • (1 : M8')))
    (u v w : I2 → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hvw : v ⬝ᵥ w = 0)
    (h1 : Jac R u *ᵥ v = v) (h2 : Jac R u *ᵥ w = w) : Jac R v *ᵥ w = w := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 8 → ℝ, u = Sum.elim x y := ⟨fun i => u (.inl i), fun i => u (.inr i), by ext i; cases i <;> rfl⟩
  have rd : ∀ v : I2 → ℝ, Jac R (Sum.elim x y) *ᵥ v = v →
      ∃ x' y', v = Sum.elim x' y' ∧ (Sm s x' * (Sm s x)ᵀ) *ᵥ y = (x ⬝ᵥ x) • y' ∧
        ∀ k, y' ⬝ᵥ ((s k * (Sm s x)ᵀ) *ᵥ y) = (y ⬝ᵥ y) * x' k := by
    intro v hv
    obtain ⟨x', y', rfl⟩ : ∃ x' y' : Fin 8 → ℝ, v = Sum.elim x' y' :=
      ⟨fun i => v (.inl i), fun i => v (.inr i), by ext i; cases i <;> rfl⟩
    have orth : x ⬝ᵥ x' + y ⬝ᵥ y' = 0 := by
      have z : ∀ z : I2 → ℝ, (Sum.elim x y : I2 → ℝ) ⬝ᵥ (Jac R (Sum.elim x y) *ᵥ z) = 0 := by
        intro z
        have a1 : ∀ a b c : I2 → ℝ, True := fun _ _ _ => trivial
        simp only [dotProduct, Jmv, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm]
        rw [Finset.sum_comm]
        have : ∀ b : I2, ∑ l : I2, ∑ a : I2, ∑ c : I2, (Sum.elim x y : I2 → ℝ) l * (z a * ((Sum.elim x y : I2 → ℝ) b * (Sum.elim x y : I2 → ℝ) c) * R a b c l) =
            (Sum.elim x y : I2 → ℝ) b * ∑ a : I2, z a * ∑ l : I2, ∑ c : I2, (Sum.elim x y : I2 → ℝ) l * (Sum.elim x y : I2 → ℝ) c * R a b c l := by
          intro b
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [this]
        have q : ∀ a, ∑ l : I2, ∑ c : I2, (Sum.elim x y : I2 → ℝ) l * (Sum.elim x y : I2 → ℝ) c * R a b c l = 0 := by
          intro a
          have e : ∑ l : I2, ∑ c : I2, (Sum.elim x y : I2 → ℝ) l * (Sum.elim x y : I2 → ℝ) c * R a b c l =
              ∑ l : I2, ∑ c : I2, (Sum.elim x y : I2 → ℝ) l * (Sum.elim x y : I2 → ℝ) c * R a b l c := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          have e2 : ∑ l : I2, ∑ c : I2, (Sum.elim x y : I2 → ℝ) l * (Sum.elim x y : I2 → ℝ) c * R a b c l =
              -∑ l : I2, ∑ c : I2, (Sum.elim x y : I2 → ℝ) l * (Sum.elim x y : I2 → ℝ) c * R a b l c := by
            simp only [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by rw [h.r2 a b c l]; ring
          linarith
        simp only [q, mul_zero, Finset.sum_const_zero]
      have := z (Sum.elim x' y')
      rwa [hv, sumdot] at this
    have un : x ⬝ᵥ x + y ⬝ᵥ y = 1 := by rwa [sumdot] at hu
    refine ⟨x', y', rfl, ?_, fun k => ?_⟩
    · ext k
      have e := congrFun hv (.inr k)
      rw [nf2 h c, Tt_of hT] at e
      simp only [one_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Sum.elim_inr] at e ⊢
      linear_combination e + y k * orth - y' k * un
    · have e := congrFun hv (.inl k)
      rw [nf1 h c, sum_mid, Tt_of hT, Sm_single, single_dot] at e
      simp only [one_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, Sum.elim_inl] at e
      rw [dotProduct_comm y' y] at e
      linear_combination e + x k * orth - x' k * un
  obtain ⟨x', y', rfl, a1, a2⟩ := rd v h1
  obtain ⟨x'', y'', rfl, b1, b2⟩ := rd w h2
  rw [sumdot] at hv hvw
  have goal1 : (Sm s x'' * (Sm s x')ᵀ) *ᵥ y' = (x' ⬝ᵥ x') • y'' ∧
      ∀ k, y'' ⬝ᵥ ((s k * (Sm s x')ᵀ) *ᵥ y') = (y' ⬝ᵥ y') * x'' k := by
    by_cases hr : x ⬝ᵥ x = 0
    · have x0 : x = 0 := dotProduct_self_eq_zero.1 hr
      have s0 : Sm s 0 = 0 := by simp [Sm]
      have y1 : y ⬝ᵥ y = 1 := by rw [sumdot, hr, zero_add] at hu; exact hu
      have x1 : x' = 0 := by
        ext k; have := a2 k
        rw [x0, s0, y1] at this; simp at this; simpa using this.symm
      have x2 : x'' = 0 := by
        ext k; have := b2 k
        rw [x0, s0, y1] at this; simp at this; simpa using this.symm
      rw [x1, x2, s0]
      simp
    · obtain ⟨m, hm⟩ : ∃ m, m = (x ⬝ᵥ x)⁻¹ • ((Sm s x)ᵀ *ᵥ y) := ⟨_, rfl⟩
      have y1 : y' = Sm s x' *ᵥ m := by
        rw [hm, mulVec_smul, mulVec_mulVec, a1, smul_smul, inv_mul_cancel₀ hr, one_smul]
      have y2 : y'' = Sm s x'' *ᵥ m := by
        rw [hm, mulVec_smul, mulVec_mulVec, b1, smul_smul, inv_mul_cancel₀ hr, one_smul]
      have t : (Sm s x')ᵀ *ᵥ y' = (x' ⬝ᵥ x') • m := by
        rw [y1, mulVec_mulVec, hs.sl, smul_mulVec, one_mulVec]
      have ny : y' ⬝ᵥ y' = (x' ⬝ᵥ x') * (m ⬝ᵥ m) := by
        conv_lhs => rw [y1, dd, ← y1, t, dotProduct_smul, smul_eq_mul]
      refine ⟨?_, fun k => ?_⟩
      · rw [← mulVec_mulVec, t, mulVec_smul, ← y2]
      · rw [← mulVec_mulVec, t, mulVec_smul, dotProduct_smul, smul_eq_mul, ny, y2]
        have p := congrArg (fun X => m ⬝ᵥ (X *ᵥ m)) (hs.pl x'' (Pi.single k 1))
        simp only [Sm_single, Matrix.add_mulVec, dotProduct_add, ← mulVec_mulVec, ← dd, smul_mulVec, one_mulVec,
          dotProduct_smul, smul_eq_mul, single_dot] at p
        rw [dotProduct_comm (s k *ᵥ m)] at p
        have : (Sm s x'' *ᵥ m) ⬝ᵥ (s k *ᵥ m) = x'' k * (m ⬝ᵥ m) := by linarith
        rw [this]; ring
  obtain ⟨g1, g2⟩ := goal1
  ext l
  rcases l with k | k
  · rw [nf1 h c, sum_mid, Tt_of hT, Sm_single, single_dot]
    simp only [one_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Sum.elim_inl, g2]
    rw [dotProduct_comm y'' y']
    linear_combination x'' k * hv - x' k * hvw
  · rw [nf2 h c, Tt_of hT]
    have := congrFun g1 k
    simp only [one_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Sum.elim_inr] at this ⊢
    rw [this]
    linear_combination y'' k * hv - y' k * hvw

/-- Sign -1: linear sections of the kernel. -/
lemma end_minus (h : Dat R) (c : Clq R Sum.inl) {s : Fin 8 → M8'} (hs : Sys s)
    (hT : ∀ i j, TT R i j = (-1 : ℝ) • (s j * (s i)ᵀ - (if i = j then (1 : ℝ) else 0) • (1 : M8')))
    (m : Fin 8 → ℝ) (A : M8') (hA : A = Matrix.of fun q i => (s i *ᵥ m) q) (u : I2 → ℝ) :
    Jac R u *ᵥ (Matrix.fromBlocks 0 (-Aᵀ) A 0 *ᵥ u) = 0 := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 8 → ℝ, u = Sum.elim x y := ⟨fun i => u (.inl i), fun i => u (.inr i), by ext i; cases i <;> rfl⟩
  have Ax : A *ᵥ x = Sm s x *ᵥ m := by
    ext q
    simp only [hA, Sm, Matrix.sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [mulVec, dotProduct, of_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨z, hz⟩ : ∃ z, z = Aᵀ *ᵥ y := ⟨_, rfl⟩
  have zk : ∀ k, z k = y ⬝ᵥ (s k *ᵥ m) := by
    intro k; rw [hz, hA, dotProduct_comm]; rfl
  have xz : x ⬝ᵥ z = y ⬝ᵥ (Sm s x *ᵥ m) := by
    rw [hz, ← dd, Ax, dotProduct_comm]
  have eu : Matrix.fromBlocks 0 (-Aᵀ) A 0 *ᵥ (Sum.elim x y : I2 → ℝ) = Sum.elim (-z) (Sm s x *ᵥ m) := by
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, add_zero, Matrix.neg_mulVec, hz, Ax]
  -- Parseval
  have P : (Sm s z)ᵀ *ᵥ y = (y ⬝ᵥ y) • m := by
    obtain ⟨V, hV⟩ : ∃ V : M8', V = Matrix.of fun a i => ((s i)ᵀ *ᵥ y) a := ⟨_, rfl⟩
    have h1 : Vᵀ * V = (y ⬝ᵥ y) • (1 : M8') := by
      ext i j
      have e1 : (Vᵀ * V) i j = ((s i)ᵀ *ᵥ y) ⬝ᵥ ((s j)ᵀ *ᵥ y) := by rw [hV]; rfl
      have e2 := congrArg (fun X => y ⬝ᵥ (X *ᵥ y)) (hs.r i j)
      have dt : ∀ a b, y ⬝ᵥ ((s a * (s b)ᵀ) *ᵥ y) = ((s a)ᵀ *ᵥ y) ⬝ᵥ ((s b)ᵀ *ᵥ y) := by
        intro a b
        rw [← mulVec_mulVec, dd, transpose_transpose]
      simp only [Matrix.add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, dt] at e2
      rw [dotProduct_comm ((s j)ᵀ *ᵥ y)] at e2
      rw [e1, Matrix.smul_apply, one_apply, smul_eq_mul]
      split_ifs at e2 ⊢ <;> linarith
    have h2 := parsev h1
    have h3 : z = Vᵀ *ᵥ m := by
      ext k
      rw [zk, dotProduct_comm, dd, dotProduct_comm]
      rw [hV]; rfl
    have h4 : (Sm s z)ᵀ *ᵥ y = V *ᵥ z := by
      ext q
      simp only [Sm, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.sum_mulVec, smul_mulVec, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [hV]; simp only [mulVec, dotProduct, of_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h4, h3, mulVec_mulVec, h2, smul_mulVec, one_mulVec]
  rw [eu]
  ext l
  rcases l with k | k
  · rw [nf1 h c, sum_mid, Tt_of hT, Sm_single, single_dot]
    have e1 : (Sm s x *ᵥ m) ⬝ᵥ ((s k * (Sm s x)ᵀ) *ᵥ y) = 2 * x k * (y ⬝ᵥ (Sm s x *ᵥ m)) - (x ⬝ᵥ x) * z k := by
      have p := congrArg (fun X => (Sm s x *ᵥ m) ⬝ᵥ (X *ᵥ y)) (hs.pr (Pi.single k 1) x)
      simp only [Sm_single, Matrix.add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (Pi.single k 1) x, single_dot] at p
      have q : (Sm s x *ᵥ m) ⬝ᵥ ((Sm s x * (s k)ᵀ) *ᵥ y) = (x ⬝ᵥ x) * z k := by
        rw [dd, mulVec_mulVec, ← Matrix.mul_assoc, hs.sl, Matrix.smul_mul, Matrix.one_mul, smul_mulVec, dotProduct_smul,
          smul_eq_mul, ← dd, zk, dotProduct_comm (s k *ᵥ m)]
      rw [q, dotProduct_comm (Sm s x *ᵥ m) y] at p
      linarith
    simp only [smul_mulVec, Matrix.sub_mulVec, one_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul, e1,
      dotProduct_neg, xz, Pi.neg_apply, Pi.zero_apply]
    rw [dotProduct_comm (Sm s x *ᵥ m) y]
    ring
  · rw [nf2 h c, Tt_anti (TT_anti h c), Tt_of hT]
    have e : (Sm s x * (Sm s (-z))ᵀ) *ᵥ y = -((y ⬝ᵥ y) • (Sm s x *ᵥ m)) := by
      have : Sm s (-z) = - Sm s z := by simp [Sm, Finset.sum_neg_distrib]
      rw [this, Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mulVec, ← mulVec_mulVec, P, mulVec_smul]
    have e' := congrFun e k
    simp only [Matrix.neg_mulVec, smul_mulVec, Matrix.sub_mulVec, one_mulVec, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, neg_dotProduct, dotProduct_comm z x, xz, Pi.zero_apply] at e' ⊢
    rw [e']
    ring
end ends
end

section
open Matrix
section beta
variable {R : I2 → I2 → I2 → I2 → ℝ}

lemma lin_sq (I : Fin 7 → M8) (hq : ∀ s, I s * I s = -1) (ha : ∀ s t, s ≠ t → I s * I t = -(I t * I s))
    (β : Fin 7 → ℝ) : (∑ s, β s • I s) * (∑ s, β s • I s) = -((∑ s, β s * β s) • (1 : M8)) := by
  have e : ∀ s t, (β s • I s) * (β t • I t) + (β t • I t) * (β s • I s) =
      if s = t then -((2 * (β s * β s)) • (1 : M8)) else 0 := by
    intro s t
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    split_ifs with h
    · subst h; rw [hq]; module
    · rw [ha s t h]; module
  have : (2 : ℝ) • ((∑ s, β s • I s) * ∑ s, β s • I s) = (2 : ℝ) • -((∑ s, β s * β s) • (1 : M8)) := by
    have d : (2 : ℝ) • ((∑ s, β s • I s) * ∑ s, β s • I s) =
        ∑ s, ∑ t, ((β s • I s) * (β t • I t) + (β t • I t) * (β s • I s)) := by
      simp only [Finset.sum_add_distrib]
      rw [two_smul, Finset.sum_mul_sum]
      congr 1
      exact Finset.sum_comm
    rw [d]
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_neg_distrib, ← Finset.sum_smul,
      ← Finset.mul_sum]
    module
  exact smul_right_injective _ (two_ne_zero) this

lemma tr_ortho (I : Fin 7 → M8) (hq : ∀ s, I s * I s = -1) (ha : ∀ s t, s ≠ t → I s * I t = -(I t * I s))
    (β : Fin 7 → ℝ) (t : Fin 7) : (I t * ∑ s, β s • I s).trace = -8 * β t := by
  rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single t]
  · rw [Matrix.mul_smul, hq, Matrix.trace_smul, Matrix.trace_neg, Matrix.trace_one]; simp; ring
  · intro s _ hst
    have a : (I t * I s).trace = (I s * I t).trace := Matrix.trace_mul_comm _ _
    rw [ha s t hst, Matrix.trace_neg] at a
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have : (I t * I s).trace = 0 := by linarith
    rw [this, mul_zero]
  · simp

/-- The case of a cross product: a linear section of the image. -/
lemma end_beta (h : Dat R) (c : Clq R Sum.inl) (I : Fin 7 → M8) (hs : ∀ s, (I s)ᵀ = -I s) (hq : ∀ s, I s * I s = -1)
    (ha : ∀ s t, s ≠ t → I s * I t = -(I t * I s))
    (hβ : ∀ i j, ∃ b : Fin 7 → ℝ, TT R i j = ∑ s, b s • I s) :
    ∃ K : Matrix I2 I2 ℝ, K ≠ 0 ∧ ∀ u : I2 → ℝ, u ⬝ᵥ u = 1 → Jac R u *ᵥ (K *ᵥ u) = K *ᵥ u := by
  choose γ hγ using hβ
  obtain ⟨A, hA⟩ : ∃ A : Fin 7 → M8, A = fun s => Matrix.of fun j i => γ i j s := ⟨_, rfl⟩
  have Ttk : ∀ x x', Tt (TT R) x x' = ∑ s, (x' ⬝ᵥ (A s *ᵥ x)) • I s := by
    intro x x'
    simp only [Tt, hγ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [← Finset.sum_smul]
    congr 1
    rw [hA]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have N : ∀ x x', ∑ s, (x' ⬝ᵥ (A s *ᵥ x)) * (x' ⬝ᵥ (A s *ᵥ x)) = (x ⬝ᵥ x) * (x' ⬝ᵥ x') - (x ⬝ᵥ x') * (x ⬝ᵥ x') := by
    intro x x'
    have e := Tsq h c x x'
    rw [Ttk, lin_sq I hq ha] at e
    have := congrFun (congrFun e 0) 0
    simp only [Matrix.neg_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at this
    linarith
  have sk : ∀ x s, x ⬝ᵥ (A s *ᵥ x) = 0 := by
    intro x s
    have e := N x x
    rw [sub_self] at e
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_self_nonneg _).1 e s (Finset.mem_univ _))
  have key : ∀ x s t, s ≠ t → (A s *ᵥ x) ⬝ᵥ (A t *ᵥ x) = 0 ∧ (A s *ᵥ x) ⬝ᵥ (A s *ᵥ x) = x ⬝ᵥ x := by
    intro x
    have r0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have nn : ∀ s, 0 ≤ (A s *ᵥ x) ⬝ᵥ (A s *ᵥ x) := fun s => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have p : ∀ s, ∑ t, ((A s *ᵥ x) ⬝ᵥ (A t *ᵥ x)) * ((A s *ᵥ x) ⬝ᵥ (A t *ᵥ x)) = (x ⬝ᵥ x) * ((A s *ᵥ x) ⬝ᵥ (A s *ᵥ x)) := by
      intro s; rw [N, sk]; ring
    have le : ∀ s, (A s *ᵥ x) ⬝ᵥ (A s *ᵥ x) ≤ x ⬝ᵥ x := by
      intro s
      have a := Finset.single_le_sum (f := fun t => ((A s *ᵥ x) ⬝ᵥ (A t *ᵥ x)) * ((A s *ᵥ x) ⬝ᵥ (A t *ᵥ x)))
        (fun t _ => mul_self_nonneg _) (Finset.mem_univ s)
      rw [p] at a
      by_contra hc
      push Not at hc
      nlinarith [nn s]
    have tot : ∑ s, (A s *ᵥ x) ⬝ᵥ (A s *ᵥ x) = 7 * (x ⬝ᵥ x) := by
      have e : ∑ j : Fin 8, ∑ s, ((Pi.single j (1 : ℝ) : Fin 8 → ℝ) ⬝ᵥ (A s *ᵥ x)) * ((Pi.single j (1 : ℝ) : Fin 8 → ℝ) ⬝ᵥ (A s *ᵥ x)) =
          ∑ j : Fin 8, ((x ⬝ᵥ x) - x j * x j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [N]; simp
      rw [Finset.sum_comm] at e
      have l : ∀ s, ∑ j : Fin 8, ((Pi.single j (1 : ℝ) : Fin 8 → ℝ) ⬝ᵥ (A s *ᵥ x)) * ((Pi.single j (1 : ℝ) : Fin 8 → ℝ) ⬝ᵥ (A s *ᵥ x)) =
          (A s *ᵥ x) ⬝ᵥ (A s *ᵥ x) := by
        intro s
        simp only [single_dotProduct, one_mul]
        rfl
      simp only [l] at e
      rw [e, Finset.sum_sub_distrib]
      have : ∑ j, x j * x j = x ⬝ᵥ x := rfl
      rw [this]; simp; ring
    have eqr : ∀ s, (A s *ᵥ x) ⬝ᵥ (A s *ᵥ x) = x ⬝ᵥ x := by
      intro s
      by_contra hne
      have := Finset.sum_lt_sum (fun t _ => le t) ⟨s, Finset.mem_univ s, lt_of_le_of_ne (le s) hne⟩
      rw [tot] at this
      simp at this
    intro s t hst
    refine ⟨?_, eqr s⟩
    have q := p s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), eqr s] at q
    have q0 : ∑ t ∈ Finset.univ.erase s, ((A s *ᵥ x) ⬝ᵥ (A t *ᵥ x)) * ((A s *ᵥ x) ⬝ᵥ (A t *ᵥ x)) = 0 := by linarith
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => mul_self_nonneg _).1 q0 t
      (Finset.mem_erase.2 ⟨Ne.symm hst, Finset.mem_univ _⟩))
  have dI : ∀ (M : M8) (a b : Fin 8 → ℝ), (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Mᵀ *ᵥ b) := by
    intro M a b
    rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec, dotProduct_comm]
  have I0 : ∀ y s, (I 0 *ᵥ y) ⬝ᵥ (I s *ᵥ y) = if s = 0 then y ⬝ᵥ y else 0 := by
    intro y s
    have a : ∀ s t, (I s *ᵥ y) ⬝ᵥ (I t *ᵥ y) = -(y ⬝ᵥ ((I s * I t) *ᵥ y)) := by
      intro s t
      rw [dI, hs, mulVec_mulVec, Matrix.neg_mul, Matrix.neg_mulVec, dotProduct_neg]
    split_ifs with h0
    · rw [h0, a, hq, Matrix.neg_mulVec, one_mulVec, dotProduct_neg, neg_neg]
    · have b := a 0 s
      have d := a s 0
      rw [ha s 0 h0, Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm] at d
      linarith
  have yI : ∀ y, y ⬝ᵥ (I 0 *ᵥ y) = 0 := by
    intro y
    have := dI (I 0) y y
    rw [hs, Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm] at this
    linarith
  refine ⟨Matrix.fromBlocks (A 0) 0 0 (I 0), ?_, fun u hu => ?_⟩
  · intro hK
    have : I 0 = 0 := by
      ext i j
      have := congrFun (congrFun hK (.inr i)) (.inr j)
      simpa using this
    have e := hq 0
    rw [this, Matrix.zero_mul] at e
    have := congrFun (congrFun e 0) 0
    simp at this
  obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 8 → ℝ, u = Sum.elim x y := ⟨fun i => u (.inl i), fun i => u (.inr i), by ext i; cases i <;> rfl⟩
  rw [sumdot] at hu
  have eu : Matrix.fromBlocks (A 0) 0 0 (I 0) *ᵥ (Sum.elim x y : I2 → ℝ) = Sum.elim (A 0 *ᵥ x) (I 0 *ᵥ y) := by
    rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, add_zero]
  rw [eu]
  ext l
  rcases l with k | k
  · rw [nf1 h c, sk]
    have : ∑ i, x i * ((I 0 *ᵥ y) ⬝ᵥ (TT R i k *ᵥ y)) = (y ⬝ᵥ y) * (A 0 *ᵥ x) k := by
      have e : ∀ i, (I 0 *ᵥ y) ⬝ᵥ (TT R i k *ᵥ y) = γ i k 0 * (y ⬝ᵥ y) := by
        intro i
        rw [hγ, Matrix.sum_mulVec, dotProduct_sum]
        simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, I0, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [e]
      have e2 : (A 0 *ᵥ x) k = ∑ i, γ i k 0 * x i := by rw [hA]; rfl
      rw [e2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, Sum.elim_inl]
    linear_combination (A 0 *ᵥ x) k * hu
  · rw [nf2 h c, yI]
    have : Tt (TT R) x (A 0 *ᵥ x) = (x ⬝ᵥ x) • I 0 := by
      rw [Ttk, Finset.sum_eq_single 0]
      · rw [(key x 0 1 (by decide)).2]
      · intro s _ h0; rw [(key x 0 s (Ne.symm h0)).1, zero_smul]
      · simp
    rw [this, smul_mulVec, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
    linear_combination (I 0 *ᵥ y) k * hu
end beta
end

section
open Matrix
section start
variable {R : I2 → I2 → I2 → I2 → ℝ}

lemma I_skew (h : Dat R) (c : Clq R Sum.inl) (s : Fin 7) : (TT R 0 s.succ)ᵀ = -TT R 0 s.succ := TT_skew h c _ _
lemma I_sq (h : Dat R) (c : Clq R Sum.inl) (s : Fin 7) : TT R 0 s.succ * TT R 0 s.succ = -1 :=
  T_sq h c (Ne.symm (Fin.succ_ne_zero s))
lemma I_ac (h : Dat R) (c : Clq R Sum.inl) (s t : Fin 7) (hst : s ≠ t) :
    TT R 0 s.succ * TT R 0 t.succ = -(TT R 0 t.succ * TT R 0 s.succ) :=
  eq_neg_of_add_eq_zero_left (T_ac h c (Ne.symm (Fin.succ_ne_zero s)) (Ne.symm (Fin.succ_ne_zero t))
    (fun e => hst (Fin.succ_injective _ e)))

lemma dich2 (h : Dat R) (c : Clq R Sum.inl) :
    (∃ σ : ℝ, σ * σ = 1 ∧ ∀ i j : Fin 7, i ≠ j → TT R i.succ j.succ = σ • (TT R 0 i.succ * TT R 0 j.succ)) ∨
    (∀ i j, ∃ b : Fin 7 → ℝ, TT R i j = ∑ s, b s • TT R 0 s.succ) := by
  have n0 : ∀ s : Fin 7, (0 : Fin 8) ≠ s.succ := fun s => Ne.symm (Fin.succ_ne_zero s)
  have nn : ∀ {s t : Fin 7}, s ≠ t → s.succ ≠ t.succ := fun hst e => hst (Fin.succ_injective _ e)
  rcases dich (fun s => TT R 0 s.succ) (I_skew h c) (I_sq h c) (I_ac h c) (fun i j => TT R i.succ j.succ)
    (fun i j => TT_skew h c _ _) (fun i j => TT_anti h c _ _) (fun i j hij => T_sq h c (nn hij))
    (fun i j hij => by
      have := T_ac h c (nn hij) (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
      rw [TT_anti h c i.succ 0, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, neg_eq_zero] at this
      exact eq_neg_of_add_eq_zero_left this)
    (fun i j k h1 h2 h3 => T_four h c (n0 i) (nn (Ne.symm h3)) (n0 k) (n0 j) (nn h2) (nn h1)) with d | ⟨β, d⟩
  · exact Or.inl d
  · right
    intro i j
    refine Fin.cases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun i => ?_) i
      · refine ⟨0, ?_⟩
        have e := TT_anti h c 0 0
        have : (2 : ℝ) • TT R 0 0 = 0 := by rw [two_smul]; nth_rewrite 1 [e]; simp
        rw [(smul_eq_zero.1 this).resolve_left two_ne_zero]; simp
      · refine ⟨fun s => if s = i then -1 else 0, ?_⟩
        rw [TT_anti h c]; simp
    · refine Fin.cases ?_ (fun i => ?_) i
      · refine ⟨fun s => if s = j then 1 else 0, ?_⟩
        simp
      · exact ⟨β i j, d i j⟩

/-- In the first case the tensor comes from a system. -/
lemma sys_of (h : Dat R) (c : Clq R Sum.inl) {σ : ℝ} (hσ : σ * σ = 1)
    (hT : ∀ i j : Fin 7, i ≠ j → TT R i.succ j.succ = σ • (TT R 0 i.succ * TT R 0 j.succ)) :
    ∃ s : Fin 8 → M8, (∀ i j, (s i)ᵀ * s j + (s j)ᵀ * s i = (if i = j then (2 : ℝ) else 0) • (1 : M8)) ∧
      (∀ i j, s i * (s j)ᵀ + s j * (s i)ᵀ = (if i = j then (2 : ℝ) else 0) • (1 : M8)) ∧
      (∀ i j, TT R i j = σ • (s j * (s i)ᵀ - (if i = j then (1 : ℝ) else 0) • (1 : M8))) ∧ s 0 = 1 := by
  have hs := I_skew h c
  have hq := I_sq h c
  have ha := I_ac h c
  have z : ∀ i, TT R i i = 0 := by
    intro i
    have e := TT_anti h c i i
    have : (2 : ℝ) • TT R i i = 0 := by rw [two_smul]; nth_rewrite 1 [e]; simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨s, s0, s1⟩ : ∃ s : Fin 8 → M8, s 0 = 1 ∧ ∀ j : Fin 7, s j.succ = σ • TT R 0 j.succ :=
    ⟨Fin.cons 1 fun j => σ • TT R 0 j.succ, rfl, fun j => rfl⟩
  have n0 : ∀ s : Fin 7, ¬ (0 : Fin 8) = s.succ := fun s => Ne.symm (Fin.succ_ne_zero s)
  have n1 : ∀ s : Fin 7, ¬ s.succ = (0 : Fin 8) := fun s => Fin.succ_ne_zero s
  have two : ∀ i j : Fin 7, TT R 0 i.succ * TT R 0 j.succ + TT R 0 j.succ * TT R 0 i.succ =
      (if i = j then (-2 : ℝ) else 0) • (1 : M8) := by
    intro i j
    split_ifs with hij
    · rw [hij, hq]; module
    · rw [ha i j hij]; module
  refine ⟨s, fun i j => ?_, fun i j => ?_, fun i j => ?_, s0⟩
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rw [s0, if_pos rfl]; simp only [transpose_one, Matrix.one_mul]; module
    · rw [s0, s1, if_neg (n0 j)]; simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_smul, hs]; module
    · rw [s0, s1, if_neg (n1 i)]; simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_smul, hs]; module
    · rw [s1, s1]; simp only [transpose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hσ, one_smul, Matrix.neg_mul, smul_neg, Fin.succ_inj]
      rw [← neg_add, two]; split_ifs <;> module
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rw [s0, if_pos rfl]; simp only [transpose_one, Matrix.one_mul]; module
    · rw [s0, s1, if_neg (n0 j)]; simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_smul, hs]; module
    · rw [s0, s1, if_neg (n1 i)]; simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_smul, hs]; module
    · rw [s1, s1]; simp only [transpose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hσ, one_smul, Matrix.mul_neg, smul_neg, Fin.succ_inj]
      rw [← neg_add, two]; split_ifs <;> module
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rw [z, s0, if_pos rfl]; simp
    · rw [s0, s1, if_neg (n0 j)]
      simp only [transpose_one, Matrix.mul_one, zero_smul, sub_zero, smul_smul, hσ, one_smul]
    · rw [s0, s1, if_neg (n1 i), TT_anti h c]
      simp only [Matrix.one_mul, transpose_smul, hs, smul_neg, zero_smul, sub_zero, smul_smul, hσ, one_smul]
    · by_cases hij : i = j
      · rw [hij, z, s1, if_pos rfl]
        simp only [transpose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hσ, one_smul, Matrix.mul_neg, hq]
        have e : σ • -(σ • (-1 : M8)) = 1 := by rw [smul_neg, smul_smul, hσ, one_smul, neg_neg]
        rw [e, sub_self, smul_zero]
      · rw [hT i j hij, s1, s1, if_neg (fun e => hij (Fin.succ_injective _ e)), ha i j hij]
        simp only [transpose_smul, hs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hσ, one_smul, Matrix.mul_neg, smul_neg, zero_smul, sub_zero]
end start
end

section
open Matrix
/-- The curvature tensor as a form in four vectors. -/
def F (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c d : Fin 16 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * R i j k l

section form
variable (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ)

lemma F_congr {f g : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (h : ∀ i j k l, f i j k l = g i j k l) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, g i j k l :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => h i j k l

lemma F_add1 (a a' b c d : Fin 16 → ℝ) : F R (a + a') b c d = F R a b c d + F R a' b c d := by
  simp only [F, ← Finset.sum_add_distrib]
  exact F_congr fun i j k l => by simp only [Pi.add_apply]; ring
lemma F_add2 (a b b' c d : Fin 16 → ℝ) : F R a (b + b') c d = F R a b c d + F R a b' c d := by
  simp only [F, ← Finset.sum_add_distrib]
  exact F_congr fun i j k l => by simp only [Pi.add_apply]; ring
lemma F_add3 (a b c c' d : Fin 16 → ℝ) : F R a b (c + c') d = F R a b c d + F R a b c' d := by
  simp only [F, ← Finset.sum_add_distrib]
  exact F_congr fun i j k l => by simp only [Pi.add_apply]; ring
lemma F_smul1 (t : ℝ) (a b c d : Fin 16 → ℝ) : F R (t • a) b c d = t * F R a b c d := by
  simp only [F, Finset.mul_sum]
  exact F_congr fun i j k l => by simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma F_smul2 (t : ℝ) (a b c d : Fin 16 → ℝ) : F R a (t • b) c d = t * F R a b c d := by
  simp only [F, Finset.mul_sum]
  exact F_congr fun i j k l => by simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma F_smul3 (t : ℝ) (a b c d : Fin 16 → ℝ) : F R a b (t • c) d = t * F R a b c d := by
  simp only [F, Finset.mul_sum]
  exact F_congr fun i j k l => by simp only [Pi.smul_apply, smul_eq_mul]; ring
lemma F_smul4 (t : ℝ) (a b c d : Fin 16 → ℝ) : F R a b c (t • d) = t * F R a b c d := by
  simp only [F, Finset.mul_sum]
  exact F_congr fun i j k l => by simp only [Pi.smul_apply, smul_eq_mul]; ring

variable {R}

lemma pair_symm (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin 16) :
    R i j k l = R k l i j := by
  linarith [r3 i j k l, r3 j k l i, r3 k l i j, r3 l i j k, r1 i j k l, r2 i j k l, r1 j k i l,
    r2 j k i l, r1 k i j l, r2 k i j l, r1 j k l i, r2 j k l i, r1 k l j i, r2 k l j i,
    r1 l j k i, r2 l j k i, r1 k l i j, r2 k l i j, r1 l i k j, r2 l i k j, r1 i k l j,
    r2 i k l j, r1 l i j k, r2 l i j k, r1 i j l k, r2 i j l k, r1 j l i k, r2 j l i k]

lemma F_flip (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (a b c d : Fin 16 → ℝ) : F R a b c d = F R b a d c := by
  have e : F R b a d c = ∑ j, ∑ i, ∑ l, ∑ k, b j * a i * d l * c k * R j i l k := rfl
  rw [e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [r1 i j k l, r2 j i k l]
  ring

lemma F_pair (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (a b c d : Fin 16 → ℝ) : F R a b c d = F R c d a b := by
  have h : ∀ f : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    intro f
    have := Finset.sum_comm (s := (Finset.univ : Finset (Fin 16 × Fin 16)))
      (t := (Finset.univ : Finset (Fin 16 × Fin 16))) (f := fun p q => f p.1 p.2 q.1 q.2)
    simpa only [Fintype.sum_prod_type] using this
  rw [F, h, F]
  exact F_congr fun k l i j => by rw [pair_symm r1 r2 r3 i j k l]; ring

lemma F_jac (u x y : Fin 16 → ℝ) : F R x u u y = y ⬝ᵥ (Jac R u).mulVec x := by
  have e : y ⬝ᵥ (Jac R u).mulVec x = ∑ l, ∑ i, ∑ j, ∑ k, x i * u j * u k * y l * R i j k l := by
    simp only [dotProduct, mulVec, of_apply, Finset.sum_mul, Finset.mul_sum]
    exact F_congr fun l i j k => by ring
  rw [e, F]
  exact (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun j _ => Finset.sum_comm))).symm

end form


section transport
variable (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ)

lemma F_n1 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (r1 : ∀ i j k l, R i j k l = -R j i k l)
    (a b c d : Fin 16 → ℝ) : F R a b c d = -F R b a c d := by
  have e : F R b a c d = ∑ j, ∑ i, ∑ k, ∑ l, b j * a i * c k * d l * R j i k l := rfl
  rw [e, Finset.sum_comm]
  simp only [F, ← Finset.sum_neg_distrib]
  exact F_congr fun i j k l => by rw [r1 i j k l]; ring

lemma F_n2 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (r1 : ∀ i j k l, R i j k l = -R j i k l)
    (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (a b c d : Fin 16 → ℝ) : F R a b c d = -F R a b d c := by
  rw [F_flip r1 r2, F_n1 r1]

lemma F_cyc {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ} (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (a b c d : Fin 16 → ℝ) : F R a b c d + F R b c a d + F R c a b d = 0 := by
  have e1 : F R b c a d = ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * R j k i l := by
    have : F R b c a d = ∑ j, ∑ k, ∑ i, ∑ l, b j * c k * a i * d l * R j k i l := rfl
    rw [this, Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
    exact F_congr fun i j k l => by ring
  have e2 : F R c a b d = ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * R k i j l := by
    have : F R c a b d = ∑ k, ∑ i, ∑ j, ∑ l, c k * a i * b j * d l * R k i j l := rfl
    rw [this, Finset.sum_comm, Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    exact F_congr fun i j k l => by ring
  rw [e1, e2, F]
  simp only [← Finset.sum_add_distrib, ← mul_add, r3, mul_zero, Finset.sum_const_zero]

lemma F_sum2 {ι : Type} (s : Finset ι) (a c d : Fin 16 → ℝ) (b : ι → Fin 16 → ℝ) :
    F R a (∑ j ∈ s, b j) c d = ∑ j ∈ s, F R a (b j) c d :=
  map_sum (IsLinearMap.mk' (fun b => F R a b c d) ⟨fun x y => F_add2 R a x y c d, fun t x => F_smul2 R t a x c d⟩) b s
lemma F_sum3 {ι : Type} (s : Finset ι) (a b d : Fin 16 → ℝ) (c : ι → Fin 16 → ℝ) :
    F R a b (∑ j ∈ s, c j) d = ∑ j ∈ s, F R a b (c j) d :=
  map_sum (IsLinearMap.mk' (fun c => F R a b c d) ⟨fun x y => F_add3 R a b x y d, fun t x => F_smul3 R t a b x d⟩) c s

/-- The tensor in an orthonormal frame. -/
def Fr (Q : Matrix (Fin 16) I2 ℝ) (a b c d : I2) : ℝ := F R (Qᵀ a) (Qᵀ b) (Qᵀ c) (Qᵀ d)

lemma Jac_Fr (Q : Matrix (Fin 16) I2 ℝ) (u : I2 → ℝ) : Jac (Fr R Q) u = Qᵀ * Jac R (Q *ᵥ u) * Q := by
  ext l i
  have e : (Qᵀ * Jac R (Q *ᵥ u) * Q) l i = Qᵀ l ⬝ᵥ (Jac R (Q *ᵥ u) *ᵥ Qᵀ i) := by
    rw [Matrix.mul_assoc]; rfl
  have q : Q *ᵥ u = ∑ j, u j • Qᵀ j := by
    ext a; simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transpose_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e, ← F_jac]
  nth_rewrite 1 [q]
  rw [q, F_sum2]
  simp only [Jac, of_apply, Fr, F_smul2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F_sum3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [F_smul3]; ring

variable {R}

lemma frame_ext (e : Fin 8 → Fin 16 → ℝ) (he : ∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) :
    ∃ Q : Matrix (Fin 16) I2 ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ ∀ i, Qᵀ (.inl i) = e i := by
  obtain ⟨v, hv⟩ : ∃ v : I2 → EuclideanSpace ℝ (Fin 16), v = fun a => Sum.elim (fun i => WithLp.toLp 2 (e i)) (fun _ => 0) a := ⟨_, rfl⟩
  have ho : Orthonormal ℝ ((Set.range (Sum.inl : Fin 8 → I2)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    have := he j i
    rw [hv]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Set.domRestrict_apply, Sum.elim_inl, dotProduct, star_trivial, Subtype.mk.injEq, Sum.inl.injEq]
    rw [this]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg]
      exact fun h => hij (Sum.inl_injective (congrArg Subtype.val h))
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp [I2])
  have q1 : (Matrix.of fun s a => (b a).ofLp s : Matrix (Fin 16) I2 ℝ)ᵀ * (Matrix.of fun s a => (b a).ofLp s) = 1 := by
    ext r t
    have h := orthonormal_iff_ite.1 b.orthonormal t r
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [mul_apply, one_apply]
    simp only [of_apply, transpose_apply]
    simp only [dotProduct, star_trivial] at h
    rw [h]; simp [eq_comm]
  refine ⟨_, q1, (Matrix.mul_eq_one_comm_of_card_eq I2 (Fin 16) ℝ (by simp)).1 q1, fun i => ?_⟩
  ext s
  rw [transpose_apply, of_apply, hb (.inl i) ⟨i, rfl⟩, hv]
  rfl

theorem leaf (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hP : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac R u * Jac R u = Jac R u ∧ (Jac R u).trace = 7)
    (hl : ¬ (∀ u v w : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∑ i, v i * v i = 1 → ∑ i, v i * w i = 0 →
      (Jac R u).mulVec v = v → (Jac R u).mulVec w = w → (Jac R v).mulVec w = w))
    (hc : ∃ e : Fin 8 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ i j, i ≠ j → (Jac R (e i)).mulVec (e j) = e j) :
    (∃ K : Matrix (Fin 16) (Fin 16) ℝ, K ≠ 0 ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (Jac R u).mulVec (K.mulVec u) = K.mulVec u) ∨
    (∃ K L : Matrix (Fin 16) (Fin 16) ℝ, K.transpose = -K ∧ L.transpose = -L ∧
      (∀ a b : ℝ, a • K + b • L = 0 → a = 0 ∧ b = 0) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Jac R u).mulVec (K.mulVec u) = 0 ∧ (Jac R u).mulVec (L.mulVec u) = 0) := by
  obtain ⟨e, he, hce⟩ := hc
  obtain ⟨Q, q1, q2, qe⟩ := frame_ext e he
  have hsq := homog (R := R) fun u hu => (hP u hu).1
  have dq : ∀ u v : I2 → ℝ, (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, q1, one_mulVec]
  have dq' : ∀ u v : Fin 16 → ℝ, (Qᵀ *ᵥ u) ⬝ᵥ (Qᵀ *ᵥ v) = u ⬝ᵥ v := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, q2, one_mulVec]
  have D : Dat (Fr R Q) := by
    refine ⟨fun i j k l => F_n1 r1 _ _ _ _, fun i j k l => F_n2 r1 r2 _ _ _ _, fun i j k l => F_cyc r3 _ _ _ _,
      fun u => ?_, fun a => ?_⟩
    · rw [Jac_Fr]
      calc _ = Qᵀ * Jac R (Q *ᵥ u) * (Q * Qᵀ) * Jac R (Q *ᵥ u) * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * (Jac R (Q *ᵥ u) * Jac R (Q *ᵥ u)) * Q := by rw [q2]; simp only [Matrix.mul_assoc, Matrix.one_mul]
        _ = _ := by rw [hsq, dq, Matrix.mul_smul, Matrix.smul_mul]
    · rw [Jac_Fr, Matrix.trace_mul_comm, ← Matrix.mul_assoc, q2, Matrix.one_mul]
      refine (hP _ ?_).2
      have := dq (Pi.single a 1) (Pi.single a 1)
      have o : (Pi.single a (1 : ℝ) : I2 → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by simp
      exact this.trans o
  have C : Clq (Fr R Q) Sum.inl := by
    intro i j hij
    change F R (Qᵀ (.inl j)) (Qᵀ (.inl i)) (Qᵀ (.inl i)) (Qᵀ (.inl j)) = 1
    rw [F_jac, qe, qe, hce i j hij]
    have := he j j
    rw [if_pos rfl] at this
    exact this
  have JR : ∀ u : Fin 16 → ℝ, Jac R u = Q * Jac (Fr R Q) (Qᵀ *ᵥ u) * Qᵀ := by
    intro u
    rw [Jac_Fr, mulVec_mulVec, q2, one_mulVec]
    calc _ = (Q * Qᵀ) * Jac R u * (Q * Qᵀ) := by rw [q2, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have conj : ∀ (K : Matrix I2 I2 ℝ) (u : Fin 16 → ℝ), (Q * K * Qᵀ) *ᵥ u = Q *ᵥ (K *ᵥ (Qᵀ *ᵥ u)) := by
    intro K u; simp only [mulVec_mulVec, Matrix.mul_assoc]
  have JK : ∀ (K : Matrix I2 I2 ℝ) (u : Fin 16 → ℝ), (Jac R u) *ᵥ ((Q * K * Qᵀ) *ᵥ u) =
      Q *ᵥ (Jac (Fr R Q) (Qᵀ *ᵥ u) *ᵥ (K *ᵥ (Qᵀ *ᵥ u))) := by
    intro K u
    rw [conj, JR, conj, mulVec_mulVec _ Qᵀ Q, q1, one_mulVec]
  rcases dich2 D C with ⟨σ, hσ, hT⟩ | hβ
  · obtain ⟨s, sl, sr, sT, s0⟩ := sys_of D C hσ hT
    have hs : Sys s := ⟨sl, sr⟩
    have : (σ - 1) * (σ + 1) = 0 := by linear_combination hσ
    rcases mul_eq_zero.1 this with h1 | h1
    · have h1 : σ = 1 := by linarith
      subst h1
      refine absurd (fun u v w hu hv hvw a b => ?_) hl
      have back : ∀ u z : Fin 16 → ℝ, Jac R u *ᵥ z = z → Jac (Fr R Q) (Qᵀ *ᵥ u) *ᵥ (Qᵀ *ᵥ z) = Qᵀ *ᵥ z := by
        intro u z h
        have := congrArg (fun x => Qᵀ *ᵥ x) h
        beta_reduce at this
        rw [JR, conj, mulVec_mulVec _ Qᵀ Q, q1, one_mulVec] at this
        exact this
      have := end_plus D C hs sT _ _ _ ((dq' u u).trans hu) ((dq' v v).trans hv) ((dq' v w).trans hvw) (back u v a) (back u w b)
      rw [JR, conj, this, mulVec_mulVec, q2, one_mulVec]
    · have h1 : σ = -1 := by linarith
      subst h1
      right
      obtain ⟨A, hA⟩ : ∃ A : (Fin 8 → ℝ) → M8', A = fun m => Matrix.of fun q i => (s i *ᵥ m) q := ⟨_, rfl⟩
      have tk : ∀ A : M8', (Q * Matrix.fromBlocks 0 (-Aᵀ) A 0 * Qᵀ)ᵀ = -(Q * Matrix.fromBlocks 0 (-Aᵀ) A 0 * Qᵀ) := by
        intro A
        have : (Matrix.fromBlocks 0 (-Aᵀ) A 0)ᵀ = -(Matrix.fromBlocks 0 (-Aᵀ) A 0 : Matrix I2 I2 ℝ) := by
          rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]; simp
        rw [Matrix.transpose_mul, Matrix.transpose_mul, this, transpose_transpose]
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      refine ⟨Q * Matrix.fromBlocks 0 (-(A (Pi.single 0 1))ᵀ) (A (Pi.single 0 1)) 0 * Qᵀ,
        Q * Matrix.fromBlocks 0 (-(A (Pi.single 1 1))ᵀ) (A (Pi.single 1 1)) 0 * Qᵀ, tk _, tk _, fun a b hab => ?_,
        fun u hu => ⟨?_, ?_⟩⟩
      · have e1 := congrArg (fun X => Qᵀ * X * Q) hab
        beta_reduce at e1
        have cj : ∀ K : Matrix I2 I2 ℝ, Qᵀ * (Q * K * Qᵀ) * Q = K := by
          intro K
          calc _ = (Qᵀ * Q) * K * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
            _ = K := by rw [q1, Matrix.one_mul, Matrix.mul_one]
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, cj, cj,
          Matrix.mul_zero, Matrix.zero_mul] at e1
        have f0 := congrFun (congrFun e1 (.inr 0)) (.inl 0)
        have f1 := congrFun (congrFun e1 (.inr 1)) (.inl 0)
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.fromBlocks_apply₂₁, hA, of_apply, s0, one_mulVec,
          smul_eq_mul, Matrix.zero_apply] at f0 f1
        constructor
        · simpa using f0
        · simpa using f1
      · rw [JK, end_minus D C hs sT _ _ (by rw [hA]), mulVec_zero]
      · rw [JK, end_minus D C hs sT _ _ (by rw [hA]), mulVec_zero]
  · left
    obtain ⟨K, k0, hK⟩ := end_beta D C _ (I_skew D C) (I_sq D C) (I_ac D C) hβ
    refine ⟨Q * K * Qᵀ, fun h0 => k0 ?_, fun u hu => ?_⟩
    · calc K = (Qᵀ * Q) * K * (Qᵀ * Q) := by rw [q1, Matrix.one_mul, Matrix.mul_one]
        _ = Qᵀ * (Q * K * Qᵀ) * Q := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
    · rw [JK, hK _ ((dq' u u).trans hu), conj]
end transport
end

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro R r1 r2 r3 hP hl hc
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2.leaf r1 r2 r3 hP hl hc
