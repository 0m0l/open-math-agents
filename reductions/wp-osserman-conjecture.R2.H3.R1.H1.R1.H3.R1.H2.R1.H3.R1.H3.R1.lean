import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-
Sharp order of L - 1 in KO(RP^(8c+1)): 2^(4c+1), not 2^(4c).

Let F be an odd real clutching function on S^(8c+1) with odd block 2^(4c) m.
1. The class of F has order at most two (pi_(8c+1)(O) = Z/2), so F + F extends over the ball. This gives
   an odd clutching function on S^(8c+2) with odd block 2^(4c+1) m.
2. This contradicts the sharp order on RP^(8c+2). To see this order, extend once more because
   pi_(8c+2)(O) = 0, correct the even class on S^(8c+3), and use the complex order on RP^(8c+4).

Remaining hypotheses:
* H1: the double of a real matrix function on S^(8c+1) is stably trivial.
* H2: pi_(8c+2) of the stable real general linear group is zero.
* H3: the complexification of a real matrix function on S^(8c+3) has an even class.
* H4: the complex order of L - 1 on RP^(2k+2) does not divide an odd multiple of 2^k.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1

open scoped BigOperators ContinuousMap Kronecker
open Matrix

/-- Real Bott periodicity: pi_(8c+1) of the stable real general linear group has exponent two. The double
of an invertible real matrix function on S^(8c+1) extends, after adding an identity block, to an
invertible matrix function on the ball. -/
def H1 : Prop :=
  ∀ c : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
    let S := {a : Fin (8 * c + 2) → ℝ // dotProduct a a = 1}
    let B := {x : Fin (8 * c + 2) → ℝ // dotProduct x x ≤ 1}
    ∀ w : C(S, Matrix κ κ ℝ), (∀ a, IsUnit (w a).det) →
      ∃ t : ℕ, ∃ W : C(B, Matrix ((κ ⊕ κ) ⊕ Fin t) ((κ ⊕ κ) ⊕ Fin t) ℝ), (∀ x, IsUnit (W x).det) ∧
        ∀ (a : S) (x : B), x.val = a.val → W x = fromBlocks (fromBlocks (w a) 0 0 (w a)) 0 0 1

/-- Real Bott periodicity: pi_(8c+2) of the stable real general linear group is zero. An invertible real
matrix function on S^(8c+2) extends, after adding an identity block, to an invertible matrix function on
the ball. -/
def H2 : Prop :=
  ∀ c : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
    let S := {a : Fin (8 * c + 3) → ℝ // dotProduct a a = 1}
    let B := {x : Fin (8 * c + 3) → ℝ // dotProduct x x ≤ 1}
    ∀ w : C(S, Matrix κ κ ℝ), (∀ a, IsUnit (w a).det) →
      ∃ t : ℕ, ∃ W : C(B, Matrix (κ ⊕ Fin t) (κ ⊕ Fin t) ℝ), (∀ x, IsUnit (W x).det) ∧
        ∀ (a : S) (x : B), x.val = a.val → W x = fromBlocks (w a) 0 0 1

/-- Real matrix functions on S^(8c+3) have an even class in complex K-theory (the complexification of the
real generator is twice the complex generator). An even complex matrix function g on the sphere has an
even class, and each even class occurs, so the statement is: the complexification of w, plus a suitable
g with g (-a) = g a, plus an identity block, extends over the ball. -/
def H3 : Prop :=
  ∀ c : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
    let S := {a : Fin (8 * c + 4) → ℝ // dotProduct a a = 1}
    let B := {x : Fin (8 * c + 4) → ℝ // dotProduct x x ≤ 1}
    ∀ w : C(S, Matrix κ κ ℝ), (∀ a, IsUnit (w a).det) →
      ∃ (n t : ℕ) (g : C(S, Matrix (Fin n) (Fin n) ℂ)), (∀ a b : S, b.val = -a.val → g b = g a) ∧
        ∃ W : C(B, Matrix ((κ ⊕ Fin n) ⊕ Fin t) ((κ ⊕ Fin n) ⊕ Fin t) ℂ), (∀ x, IsUnit (W x).det) ∧
          ∀ (a : S) (x : B), x.val = a.val →
            W x = fromBlocks (fromBlocks ((w a).map (fun y : ℝ => (y : ℂ))) 0 0 (g a)) 0 0 1

/-- Order of L - 1 in complex K-theory: an odd multiple of 2^k copies of the complexified tautological
line bundle on RP^(2k+2) is not stably trivial. -/
def H4 : Prop :=
  ∀ k m q : ℕ, Odd m →
    let S := {a : Fin (2 * k + 3) → ℝ // dotProduct a a = 1}
    ¬ ∃ F : C(S, Matrix (Fin (2 ^ k * m) ⊕ Fin q) (Fin (2 ^ k * m) ⊕ Fin q) ℂ),
      (∀ a, IsUnit (F a).det) ∧
      ∀ a b : S, b.val = -a.val → F b = F a * Matrix.fromBlocks (-1) 0 0 1

/-- One more cell: an odd clutching function on S^(n-1) that extends over the ball gives an odd clutching
function on S^n. -/
lemma ext_odd {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (D : Matrix κ κ 𝕜)
    (hD : D * D = 1) (W : {x : Fin n → ℝ // dotProduct x x ≤ 1} → Matrix κ κ 𝕜) (hW : Continuous W)
    (hu : ∀ x, IsUnit (W x).det)
    (hb : ∀ x y : {x : Fin n → ℝ // dotProduct x x ≤ 1}, dotProduct x.val x.val = 1 → y.val = -x.val →
      W y = W x * D) :
    ∃ F : {a : Fin (n + 1) → ℝ // dotProduct a a = 1} → Matrix κ κ 𝕜, Continuous F ∧
      (∀ a, IsUnit (F a).det) ∧ ∀ a b, b.val = -a.val → F b = F a * D := by
  have hs : ∀ a : {a : Fin (n + 1) → ℝ // dotProduct a a = 1},
      a.val 0 * a.val 0 + (fun i : Fin n => a.val i.succ) ⬝ᵥ (fun i : Fin n => a.val i.succ) = 1 := by
    intro a
    have := a.property
    simp only [dotProduct] at this ⊢
    rwa [Fin.sum_univ_succ] at this
  let tl : {a : Fin (n + 1) → ℝ // dotProduct a a = 1} → {x : Fin n → ℝ // dotProduct x x ≤ 1} := fun a =>
    ⟨fun i => a.val i.succ, by nlinarith [hs a, mul_self_nonneg (a.val 0)]⟩
  let tn : {a : Fin (n + 1) → ℝ // dotProduct a a = 1} → {x : Fin n → ℝ // dotProduct x x ≤ 1} := fun a =>
    ⟨-(tl a).val, by rw [neg_dotProduct_neg]; exact (tl a).property⟩
  have htl : Continuous tl := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
  have htn : Continuous tn := (continuous_subtype_val.comp htl).neg.subtype_mk _
  have h0 : Continuous fun a : {a : Fin (n + 1) → ℝ // dotProduct a a = 1} => a.val 0 :=
    (continuous_apply 0).comp continuous_subtype_val
  have dD : IsUnit D.det := (isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ hD)
  have eq0 : ∀ a : {a : Fin (n + 1) → ℝ // dotProduct a a = 1}, a.val 0 = 0 → W (tn a) = W (tl a) * D := by
    intro a ha
    refine hb _ _ ?_ rfl
    have := hs a
    rw [ha, mul_zero, zero_add] at this
    exact this
  have DD : ∀ A : Matrix κ κ 𝕜, A * D * D = A := fun A => by rw [Matrix.mul_assoc, hD, Matrix.mul_one]
  refine ⟨fun a => if 0 ≤ a.val 0 then W (tl a) else W (tn a) * D, ?_, fun a => ?_, fun a b hab => ?_⟩
  · refine Continuous.if_le (hW.comp htl) ((hW.comp htn).matrix_mul continuous_const) continuous_const h0 ?_
    intro a ha
    rw [eq0 a ha.symm, DD]
  · beta_reduce
    split_ifs
    · exact hu _
    · rw [det_mul]; exact (hu _).mul dD
  · beta_reduce
    have e0 : b.val 0 = -a.val 0 := by rw [hab]; rfl
    have e1 : tl b = tn a := Subtype.ext (by funext i; change b.val i.succ = -a.val i.succ; rw [hab]; rfl)
    have e2 : tn b = tl a := Subtype.ext (by funext i; change -b.val i.succ = a.val i.succ; rw [hab]; simp)
    rw [e0, e1, e2]
    rcases lt_trichotomy (a.val 0) 0 with h | h | h
    · rw [if_pos (by linarith), if_neg (not_le.2 h), DD]
    · rw [if_pos (by rw [h]; simp), if_pos h.ge, eq0 a h]
    · rw [if_neg (by linarith), if_pos h.le]

lemma bk_sq {𝕜 : Type} [RCLike 𝕜] {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α 𝕜} (hA : A * A = 1) :
    (fromBlocks A 0 0 1 : Matrix (α ⊕ β) (α ⊕ β) 𝕜) * fromBlocks A 0 0 1 = 1 := by
  rw [fromBlocks_multiply]; simp [hA]

lemma reix {α β γ δ ε : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype δ] [DecidableEq δ] [Fintype ε] [DecidableEq ε] :
    ∃ (r : ℕ) (φ : α ⊕ Fin r ≃ (((α ⊕ β) ⊕ γ) ⊕ δ) ⊕ ε),
      (fromBlocks (fromBlocks (fromBlocks (fromBlocks (-1) 0 0 1) 0 0 1) 0 0 1) 0 0 1 :
        Matrix ((((α ⊕ β) ⊕ γ) ⊕ δ) ⊕ ε) ((((α ⊕ β) ⊕ γ) ⊕ δ) ⊕ ε) ℂ).submatrix φ φ = fromBlocks (-1) 0 0 1 := by
  let ψ : α ⊕ (((β ⊕ γ) ⊕ δ) ⊕ ε) ≃ (((α ⊕ β) ⊕ γ) ⊕ δ) ⊕ ε :=
    { toFun := fun x => match x with
        | .inl a => .inl (.inl (.inl (.inl a)))
        | .inr (.inl (.inl (.inl b))) => .inl (.inl (.inl (.inr b)))
        | .inr (.inl (.inl (.inr b))) => .inl (.inl (.inr b))
        | .inr (.inl (.inr b)) => .inl (.inr b)
        | .inr (.inr b) => .inr b
      invFun := fun x => match x with
        | .inl (.inl (.inl (.inl a))) => .inl a
        | .inl (.inl (.inl (.inr b))) => .inr (.inl (.inl (.inl b)))
        | .inl (.inl (.inr b)) => .inr (.inl (.inl (.inr b)))
        | .inl (.inr b) => .inr (.inl (.inr b))
        | .inr b => .inr (.inr b)
      left_inv := by rintro (a | ((b | b) | b) | b) <;> rfl
      right_inv := by rintro ((((b | b) | b) | b) | b) <;> rfl }
  have h1 : (fromBlocks (fromBlocks (fromBlocks (fromBlocks (-1) 0 0 1) 0 0 1) 0 0 1) 0 0 1 :
        Matrix ((((α ⊕ β) ⊕ γ) ⊕ δ) ⊕ ε) ((((α ⊕ β) ⊕ γ) ⊕ δ) ⊕ ε) ℂ).submatrix ψ ψ = fromBlocks (-1) 0 0 1 := by
    ext i j
    rcases i with (a | ((b | b) | b) | b) <;> rcases j with (a' | ((b' | b') | b') | b') <;>
      simp [ψ, Matrix.one_apply]
  let e := Fintype.equivFin (((β ⊕ γ) ⊕ δ) ⊕ ε)
  refine ⟨_, ((Equiv.refl α).sumCongr e.symm).trans ψ, ?_⟩
  have h2 := congrArg (fun M => M.submatrix ((Equiv.refl α).sumCongr e.symm) ((Equiv.refl α).sumCongr e.symm)) h1
  refine Eq.trans h2 ?_
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

/-- Sharp order on RP^(8c+2). -/
lemma ord2 (h1 : H2) (h2 : H3) (h3 : H4) : ∀ c m q : ℕ, Odd m →
    ¬ ∃ F : C({a : Fin (8 * c + 3) → ℝ // dotProduct a a = 1},
        Matrix (Fin (2 ^ (4 * c + 1) * m) ⊕ Fin q) (Fin (2 ^ (4 * c + 1) * m) ⊕ Fin q) ℝ),
      (∀ a, IsUnit (F a).det) ∧
      ∀ a b : {a : Fin (8 * c + 3) → ℝ // dotProduct a a = 1}, b.val = -a.val →
        F b = F a * Matrix.fromBlocks (-1) 0 0 1 := by
  intro c m q hm
  rintro ⟨F, hF, ho⟩
  obtain ⟨t, W, hW, Wb⟩ := h1 c _ F hF
  let D1 : Matrix ((Fin (2 ^ (4 * c + 1) * m) ⊕ Fin q) ⊕ Fin t) ((Fin (2 ^ (4 * c + 1) * m) ⊕ Fin q) ⊕ Fin t) ℝ :=
    fromBlocks (fromBlocks (-1) 0 0 1) 0 0 1
  have hD1 : D1 * D1 = 1 := bk_sq (bk_sq (by simp))
  obtain ⟨F1, cF1, uF1, oF1⟩ := ext_odd (𝕜 := ℝ) D1 hD1 W W.continuous hW (by
    intro x y hx hy
    have hy1 : y.val ⬝ᵥ y.val = 1 := by rw [hy, neg_dotProduct_neg, hx]
    rw [Wb ⟨x.val, hx⟩ x rfl, Wb ⟨y.val, hy1⟩ y rfl, ho ⟨x.val, hx⟩ ⟨y.val, hy1⟩ hy, fromBlocks_multiply]
    simp)
  obtain ⟨n, s, g, ge, V, uV, Vb⟩ := h2 c _ ⟨F1, cF1⟩ uF1
  let D2 : Matrix ((((Fin (2 ^ (4 * c + 1) * m) ⊕ Fin q) ⊕ Fin t) ⊕ Fin n) ⊕ Fin s) ((((Fin (2 ^ (4 * c + 1) * m) ⊕ Fin q) ⊕ Fin t) ⊕ Fin n) ⊕ Fin s) ℂ :=
    fromBlocks (fromBlocks (fromBlocks (fromBlocks (-1) 0 0 1) 0 0 1) 0 0 1) 0 0 1
  have hD2 : D2 * D2 = 1 := bk_sq (bk_sq (bk_sq (bk_sq (by simp))))
  have mD : D1.map (fun y : ℝ => (y : ℂ)) = fromBlocks (fromBlocks (-1) 0 0 1) 0 0 1 := by
    ext i j
    rcases i with (i | i) | i <;> rcases j with (j | j) | j <;> simp [D1, Matrix.one_apply, apply_ite]
  obtain ⟨F2, cF2, uF2, oF2⟩ := ext_odd (𝕜 := ℂ) D2 hD2 V V.continuous uV (by
    intro x y hx hy
    have hy1 : y.val ⬝ᵥ y.val = 1 := by rw [hy, neg_dotProduct_neg, hx]
    have e : (F1 ⟨x.val, hx⟩ * D1).map (fun y : ℝ => (y : ℂ)) =
        (F1 ⟨x.val, hx⟩).map (fun y : ℝ => (y : ℂ)) * D1.map (fun y : ℝ => (y : ℂ)) :=
      Matrix.map_mul (f := Complex.ofRealHom)
    rw [Vb ⟨x.val, hx⟩ x rfl, Vb ⟨y.val, hy1⟩ y rfl, ge ⟨x.val, hx⟩ ⟨y.val, hy1⟩ hy]
    change fromBlocks (fromBlocks ((F1 ⟨y.val, hy1⟩).map _) 0 0 _) 0 0 1 =
      fromBlocks (fromBlocks ((F1 ⟨x.val, hx⟩).map _) 0 0 _) 0 0 1 * _
    rw [oF1 ⟨x.val, hx⟩ ⟨y.val, hy1⟩ hy, e, mD, fromBlocks_multiply, fromBlocks_multiply]
    simp)
  obtain ⟨r, φ, hφ⟩ := reix (α := Fin (2 ^ (4 * c + 1) * m)) (β := Fin q) (γ := Fin t) (δ := Fin n) (ε := Fin s)
  change D2.submatrix φ φ = _ at hφ
  have hd : 2 * (4 * c + 1) + 3 = 8 * c + 4 + 1 := by ring
  have := h3 (4 * c + 1) m r hm
  rw [hd] at this
  refine this ⟨⟨fun a => (F2 a).submatrix φ φ, cF2.matrix_submatrix _ _⟩, fun a => ?_, fun a b hab => ?_⟩
  · change IsUnit ((F2 a).submatrix φ φ).det
    rw [det_submatrix_equiv_self]; exact uF2 a
  · change (F2 b).submatrix φ φ = (F2 a).submatrix φ φ * _
    rw [oF2 a b hab, ← hφ, submatrix_mul_equiv]

lemma reix2 (a b q t : ℕ) (hb : b = a + a) :
    ∃ (r : ℕ) (φ : Fin b ⊕ Fin r ≃ ((Fin a ⊕ Fin q) ⊕ (Fin a ⊕ Fin q)) ⊕ Fin t),
      (fromBlocks (fromBlocks (fromBlocks (-1) 0 0 1) 0 0 (fromBlocks (-1) 0 0 1)) 0 0 1 :
        Matrix (((Fin a ⊕ Fin q) ⊕ (Fin a ⊕ Fin q)) ⊕ Fin t) (((Fin a ⊕ Fin q) ⊕ (Fin a ⊕ Fin q)) ⊕ Fin t) ℝ).submatrix
          φ φ = fromBlocks (-1) 0 0 1 := by
  subst hb
  let ψ : (Fin a ⊕ Fin a) ⊕ ((Fin q ⊕ Fin q) ⊕ Fin t) ≃ ((Fin a ⊕ Fin q) ⊕ (Fin a ⊕ Fin q)) ⊕ Fin t :=
    { toFun := fun x => match x with
        | .inl (.inl i) => .inl (.inl (.inl i))
        | .inl (.inr i) => .inl (.inr (.inl i))
        | .inr (.inl (.inl i)) => .inl (.inl (.inr i))
        | .inr (.inl (.inr i)) => .inl (.inr (.inr i))
        | .inr (.inr i) => .inr i
      invFun := fun x => match x with
        | .inl (.inl (.inl i)) => .inl (.inl i)
        | .inl (.inr (.inl i)) => .inl (.inr i)
        | .inl (.inl (.inr i)) => .inr (.inl (.inl i))
        | .inl (.inr (.inr i)) => .inr (.inl (.inr i))
        | .inr i => .inr (.inr i)
      left_inv := by rintro ((i | i) | ((i | i) | i)) <;> rfl
      right_inv := by rintro (((i | i) | (i | i)) | i) <;> rfl }
  have h1 : (fromBlocks (fromBlocks (fromBlocks (-1) 0 0 1) 0 0 (fromBlocks (-1) 0 0 1)) 0 0 1 :
        Matrix (((Fin a ⊕ Fin q) ⊕ (Fin a ⊕ Fin q)) ⊕ Fin t) (((Fin a ⊕ Fin q) ⊕ (Fin a ⊕ Fin q)) ⊕ Fin t) ℝ).submatrix
          ψ ψ = fromBlocks (-1) 0 0 1 := by
    ext i j
    rcases i with ((i | i) | ((i | i) | i)) <;> rcases j with ((j | j) | ((j | j) | j)) <;>
      simp [ψ, Matrix.one_apply]
  let e := Fintype.equivFin ((Fin q ⊕ Fin q) ⊕ Fin t)
  let s : Fin (a + a) ⊕ Fin (Fintype.card ((Fin q ⊕ Fin q) ⊕ Fin t)) ≃ (Fin a ⊕ Fin a) ⊕ ((Fin q ⊕ Fin q) ⊕ Fin t) :=
    finSumFinEquiv.symm.sumCongr e.symm
  refine ⟨_, s.trans ψ, ?_⟩
  refine Eq.trans (congrArg (fun M => M.submatrix s s) h1) ?_
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [s, Matrix.one_apply]

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 c m q hm S
  rintro ⟨F, hF, ho⟩
  obtain ⟨t, W, hW, Wb⟩ := h1 c _ F hF
  let D1 : Matrix (((Fin (2 ^ (4 * c) * m) ⊕ Fin q) ⊕ (Fin (2 ^ (4 * c) * m) ⊕ Fin q)) ⊕ Fin t)
      (((Fin (2 ^ (4 * c) * m) ⊕ Fin q) ⊕ (Fin (2 ^ (4 * c) * m) ⊕ Fin q)) ⊕ Fin t) ℝ :=
    fromBlocks (fromBlocks (fromBlocks (-1) 0 0 1) 0 0 (fromBlocks (-1) 0 0 1)) 0 0 1
  have hD1 : D1 * D1 = 1 := bk_sq (by
    have h5 : (fromBlocks (-1) 0 0 1 : Matrix (Fin (2 ^ (4 * c) * m) ⊕ Fin q) (Fin (2 ^ (4 * c) * m) ⊕ Fin q) ℝ) *
        fromBlocks (-1) 0 0 1 = 1 := bk_sq (by simp)
    rw [fromBlocks_multiply, h5]; simp)
  obtain ⟨F1, cF1, uF1, oF1⟩ := ext_odd (𝕜 := ℝ) D1 hD1 W W.continuous hW (by
    intro x y hx hy
    have hy1 : y.val ⬝ᵥ y.val = 1 := by rw [hy, neg_dotProduct_neg, hx]
    rw [Wb ⟨x.val, hx⟩ x rfl, Wb ⟨y.val, hy1⟩ y rfl, ho ⟨x.val, hx⟩ ⟨y.val, hy1⟩ hy]
    simp only [D1, fromBlocks_multiply (l := (Fin (2 ^ (4 * c) * m) ⊕ Fin q) ⊕ (Fin (2 ^ (4 * c) * m) ⊕ Fin q)),
      fromBlocks_multiply (l := Fin (2 ^ (4 * c) * m) ⊕ Fin q), Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one])
  obtain ⟨r, φ, hφ⟩ := reix2 (2 ^ (4 * c) * m) (2 ^ (4 * c + 1) * m) q t (by ring)
  change D1.submatrix φ φ = _ at hφ
  refine ord2 h2 h3 h4 c m r hm ⟨⟨fun a => (F1 a).submatrix φ φ, cF1.matrix_submatrix _ _⟩, fun a => ?_, fun a b hab => ?_⟩
  · change IsUnit ((F1 a).submatrix φ φ).det
    rw [det_submatrix_equiv_self]; exact uF1 a
  · change (F1 b).submatrix φ φ = (F1 a).submatrix φ φ * _
    rw [oF1 a b hab, ← hφ, submatrix_mul_equiv]

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
