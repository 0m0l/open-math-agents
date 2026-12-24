import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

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
variable {R : (Fin 7 ⊕ Fin 9) → (Fin 7 ⊕ Fin 9) → (Fin 7 ⊕ Fin 9) → (Fin 7 ⊕ Fin 9) → ℝ}

abbrev I2 := Fin 7 ⊕ Fin 9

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

def Clq (R : I2 → I2 → I2 → I2 → ℝ) (g : Fin 7 → I2) : Prop :=
  ∀ i j, i ≠ j → R (g j) (g i) (g i) (g j) = 1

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

end comps
section c7
variable {R : I2 → I2 → I2 → I2 → ℝ}
/-- On a clique the tensor has constant curvature one, for every last argument. -/
lemma cst3 (h : Dat R) {g : Fin 7 → I2} (hg : Function.Injective g) (c : Clq R g) (i j k : Fin 7) (l : I2) :
    R (g i) (g j) (g k) l = (if l = g i ∧ j = k then 1 else 0) - (if l = g j ∧ i = k then 1 else 0) := by
  have S : ∀ k i j : Fin 7, R (g k) (g i) (g j) l + R (g k) (g j) (g i) l =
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

lemma Jmv (u v : I2 → ℝ) (l : I2) : (Jac R u *ᵥ v) l = ∑ a, ∑ b, ∑ c, v a * (u b * u c) * R a b c l := by
  simp only [mulVec, dotProduct, Jac, of_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

end c7
end

section
open Matrix
section rank1
abbrev M9 := Matrix (Fin 9) (Fin 9) ℝ
abbrev V9 := Fin 9 → ℝ

lemma vm (a b v : V9) : vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i; simp only [vecMulVec, mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma vv (a b c d : V9) : vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j; simp only [vecMulVec, mul_apply, dotProduct, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sd {M : M9} (h : Mᵀ = M) (a b : V9) : (M *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (M *ᵥ b) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h]

lemma rank_one {P : M9} (h1 : Pᵀ = P) (h2 : P * P = P) (h3 : P.trace = 1) :
    ∃ p : V9, p ⬝ᵥ p = 1 ∧ P = vecMulVec p p := by
  obtain ⟨i, hi⟩ : ∃ i, P i i ≠ 0 := by
    by_contra hn
    push Not at hn
    rw [Matrix.trace] at h3
    simp [hn] at h3
  have col : P i i = ∑ l, P l i * P l i := by
    have := congrFun (congrFun h2 i) i
    rw [mul_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => by rw [← congrFun (congrFun h1 i) l]; rfl
  have pos : 0 < P i i := lt_of_le_of_ne (by rw [col]; exact Finset.sum_nonneg fun l _ => mul_self_nonneg _) (Ne.symm hi)
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (P i i) := ⟨_, rfl⟩
  have r0 : 0 < r := hr ▸ Real.sqrt_pos.2 pos
  have rr : r * r = P i i := hr ▸ Real.mul_self_sqrt pos.le
  obtain ⟨p, hp⟩ : ∃ p : V9, p = r⁻¹ • (fun l => P l i) := ⟨_, rfl⟩
  have pp : p ⬝ᵥ p = 1 := by
    have : (fun l => P l i) ⬝ᵥ (fun l => P l i) = r * r := by rw [rr, col]; rfl
    rw [hp, smul_dotProduct, dotProduct_smul, this, smul_eq_mul, smul_eq_mul]; field_simp
  have Pp : P *ᵥ p = p := by
    rw [hp, mulVec_smul]
    congr 1
    ext l
    exact congrFun (congrFun h2 l) i
  refine ⟨p, pp, ?_⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P - vecMulVec p p := ⟨_, rfl⟩
  have a1 : P * vecMulVec p p = vecMulVec p p := by
    rw [Matrix.mul_vecMulVec, Pp]
  have a2 : vecMulVec p p * P = vecMulVec p p := by
    rw [Matrix.vecMulVec_mul, ← mulVec_transpose, h1, Pp]
  have qt : Qᵀ = Q := by rw [hQ, transpose_sub, h1, transpose_vecMulVec]
  have qq : Q * Q = Q := by
    rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2, a1, a2, vv, pp, one_smul]; abel
  have q0 : Q.trace = 0 := by
    rw [hQ, trace_sub, h3, trace_vecMulVec, pp, sub_self]
  have : Q = 0 := by
    have e : (Qᵀ * Q).trace = 0 := by rw [qt, qq, q0]
    have := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := Q)).1 (by rw [conjTranspose_eq_transpose_of_trivial]; exact e)
    exact this
  rw [hQ] at this
  exact sub_eq_zero.1 this

/-- Two points of a quadratic family of lines: constant or linear. -/
lemma two_lines {P Q B : M9} {p q : V9} (pp : p ⬝ᵥ p = 1) (qq : q ⬝ᵥ q = 1) (hP : P = vecMulVec p p)
    (hQ : Q = vecMulVec q q) (Bt : Bᵀ = B) (e1 : P * B + B * P = B) (e1' : Q * B + B * Q = B)
    (e2 : B * B + P * Q + Q * P = P + Q) :
    P = Q ∨ ∃ b : V9, b ⬝ᵥ b = 1 ∧ Q = vecMulVec b b ∧ B = vecMulVec p b + vecMulVec b p := by
  obtain ⟨b, hb⟩ : ∃ b, b = B *ᵥ p := ⟨_, rfl⟩
  have Pp : P *ᵥ p = p := by rw [hP, vm, pp, one_smul]
  have Qq : Q *ᵥ q = q := by rw [hQ, vm, qq, one_smul]
  have gen : ∀ {P : M9} {p : V9}, P = vecMulVec p p → p ⬝ᵥ p = 1 → P * B + B * P = B → p ⬝ᵥ (B *ᵥ p) = 0 := by
    intro P p hP pp e
    have := congrArg (fun X => p ⬝ᵥ (X *ᵥ p)) e
    simp only [Matrix.add_mulVec, ← mulVec_mulVec, dotProduct_add] at this
    rw [hP, vm, vm, pp, one_smul, dotProduct_smul, pp, smul_eq_mul] at this
    linarith
  have pb : p ⬝ᵥ b = 0 := by rw [hb]; exact gen hP pp e1
  have qB := gen hQ qq e1'
  have BB : B = vecMulVec p b + vecMulVec b p := by
    have a1 : P * B = vecMulVec p b := by rw [hP, Matrix.vecMulVec_mul, ← mulVec_transpose, Bt, hb]
    have a2 : B * P = vecMulVec b p := by rw [hP, Matrix.mul_vecMulVec, hb]
    rw [← a1, ← a2, e1]
  have bp : b ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact pb
  have k : (p ⬝ᵥ q) * (b ⬝ᵥ q) = 0 := by
    rw [BB, Matrix.add_mulVec, vm, vm, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm q p, dotProduct_comm q b] at qB
    linarith
  have sq : B * B = (b ⬝ᵥ b) • vecMulVec p p + vecMulVec b b := by
    rw [BB, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, vv, vv, vv, vv, bp, pb, pp]; simp
  rw [sq, hP, hQ, vv, vv, dotProduct_comm q p] at e2
  have ep := congrArg (fun X => p ⬝ᵥ (X *ᵥ p)) e2
  simp only [Matrix.add_mulVec, smul_mulVec, vm, dotProduct_add, dotProduct_smul, smul_eq_mul, pp, bp, dotProduct_comm q p] at ep
  have nb : b ⬝ᵥ b = 1 - (p ⬝ᵥ q) * (p ⬝ᵥ q) := by linarith
  by_cases h0 : p ⬝ᵥ q = 0
  · right
    have b1 : b ⬝ᵥ b = 1 := by rw [nb, h0]; ring
    refine ⟨b, b1, ?_, BB⟩
    rw [h0, b1] at e2
    simp only [one_smul, zero_smul, add_zero] at e2
    rw [hQ]; exact (add_left_cancel e2).symm
  · left
    have bq : b ⬝ᵥ q = 0 := (mul_eq_zero.1 k).resolve_left h0
    have eq := congrArg (fun X => q ⬝ᵥ (X *ᵥ q)) e2
    simp only [Matrix.add_mulVec, smul_mulVec, vm, dotProduct_add, dotProduct_smul, smul_eq_mul, qq, bq, dotProduct_comm q p] at eq
    rw [nb] at eq
    have t1 : ((p ⬝ᵥ q) * (p ⬝ᵥ q) - 1) * ((p ⬝ᵥ q) * (p ⬝ᵥ q) - 1) = 0 := by linear_combination -eq
    have t2 : (p ⬝ᵥ q) * (p ⬝ᵥ q) = 1 := by linarith [mul_self_eq_zero.1 t1]
    have z : q - (p ⬝ᵥ q) • p = 0 := by
      apply dotProduct_self_eq_zero.1
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, pp, qq, dotProduct_comm q p]
      linear_combination -t2
    have z' : q = (p ⬝ᵥ q) • p := sub_eq_zero.1 z
    obtain ⟨t, ht⟩ : ∃ t, t = p ⬝ᵥ q := ⟨_, rfl⟩
    rw [← ht] at z' t2
    rw [hP, hQ, z', smul_vecMulVec, vecMulVec_smul, smul_smul, t2, one_smul]

/-- In odd dimension there is no two-dimensional linear family of isometries. -/
lemma odd_contra {S S' : M9} (h1 : Sᵀ * S = 1) (h2 : S'ᵀ * S' = 1) (h : Sᵀ * S' + S'ᵀ * S = 0) : False := by
  have t : (Sᵀ * S')ᵀ = -(Sᵀ * S') := by
    rw [transpose_mul, transpose_transpose]; exact eq_neg_of_add_eq_zero_right h
  have d := congrArg det t
  rw [det_transpose, det_neg, det_mul, det_transpose] at d
  have a := congrArg det h1
  have b := congrArg det h2
  rw [det_mul, det_transpose, det_one] at a b
  simp only [Fintype.card_fin] at d
  have z : S.det * S'.det = 0 := by nlinarith
  have : (S.det * S.det) * (S'.det * S'.det) = 0 := by linear_combination (S.det * S'.det) * z
  rw [a, b] at this
  norm_num at this
end rank1
end

section
open Matrix
section seven
variable {R : I2 → I2 → I2 → I2 → ℝ}

def Pp (R : I2 → I2 → I2 → I2 → ℝ) (i : Fin 7) : M9 := Matrix.of fun q p => R (.inr p) (.inl i) (.inl i) (.inr q)
def Bb (R : I2 → I2 → I2 → I2 → ℝ) (i j : Fin 7) : M9 :=
  Matrix.of fun q p => R (.inr p) (.inl i) (.inl j) (.inr q) + R (.inr p) (.inl j) (.inl i) (.inr q)
def Tk (R : I2 → I2 → I2 → I2 → ℝ) (k i : Fin 7) : M9 :=
  Matrix.of fun q p => R (.inl i) (.inl k) (.inr p) (.inr q) + R (.inl i) (.inr p) (.inl k) (.inr q)

lemma z3 (h : Dat R) (c : Clq R Sum.inl) (i j k : Fin 7) (p : Fin 9) : R (.inl i) (.inl j) (.inl k) (.inr p) = 0 := by
  rw [cst3 h Sum.inl_injective c]; simp
lemma z3' (h : Dat R) (c : Clq R Sum.inl) (i j k : Fin 7) (p : Fin 9) : R (.inr p) (.inl i) (.inl j) (.inl k) = 0 := by
  rw [h.pair, h.r2, z3 h c, neg_zero]
lemma z3'' (h : Dat R) (c : Clq R Sum.inl) (i j k : Fin 7) (p : Fin 9) : R (.inl i) (.inr p) (.inl j) (.inl k) = 0 := by
  rw [h.r1, z3' h c, neg_zero]
lemma z3b (h : Dat R) (c : Clq R Sum.inl) (i j k : Fin 7) (p : Fin 9) : R (.inl i) (.inl j) (.inr p) (.inl k) = 0 := by
  rw [h.r2, z3 h c, neg_zero]

lemma oo (a : I2) : (Pi.single a (1 : ℝ) : I2 → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by simp

lemma Pp_symm (h : Dat R) (i : Fin 7) : (Pp R i)ᵀ = Pp R i := by
  ext q p; exact h.jsymm _ _ _
lemma Bb_symm (h : Dat R) (i j : Fin 7) : (Bb R i j)ᵀ = Bb R i j := by
  ext q p
  simp only [Bb, transpose_apply, of_apply]
  rw [h.pair (.inr q), h.flip (.inl j), h.pair (.inr q) (.inl j), h.flip (.inl i) (.inr p)]; ring

lemma Pp_sq (h : Dat R) (c : Clq R Sum.inl) (i : Fin 7) : Pp R i * Pp R i = Pp R i := by
  ext q p
  have := congrFun (congrFun (h.sq (Pi.single (.inl i) 1)) (.inr q)) (.inr p)
  rw [oo, one_smul, mul_apply, Fintype.sum_sum_type] at this
  simp only [Js, z3' h c, mul_zero, Finset.sum_const_zero, zero_add] at this
  rw [mul_apply]; exact this

lemma Pp_tr (h : Dat R) (c : Clq R Sum.inl) (i : Fin 7) : (Pp R i).trace = 1 := by
  have t := h.tr (.inl i)
  rw [Matrix.trace, Fintype.sum_sum_type] at t
  simp only [diag, Js, cst3 h Sum.inl_injective c] at t
  have : ∑ x : Fin 7, ((if True ∧ True then (1 : ℝ) else 0) - if (Sum.inl x : I2) = Sum.inl i ∧ x = i then 1 else 0) = 6 := by
    simp; norm_num
  rw [this] at t
  have e : (Pp R i).trace = ∑ x : Fin 9, R (.inr x) (.inl i) (.inl i) (.inr x) := rfl
  rw [e]; linarith

lemma pol12 (h : Dat R) (c : Clq R Sum.inl) {i j : Fin 7} (hij : i ≠ j) :
    Pp R i * Bb R i j + Bb R i j * Pp R i = Bb R i j ∧
    Bb R i j * Bb R i j + Pp R i * Pp R j + Pp R j * Pp R i = Pp R i + Pp R j := by
  have ab : (Pi.single (.inl i) (1 : ℝ) : I2 → ℝ) ⬝ᵥ Pi.single (.inl j) 1 = 0 := by simp [hij]
  obtain ⟨f1, f2⟩ := polar_facts h.sq _ _ ab
  constructor
  · ext q p
    have := congrFun (congrFun f1 (.inr q)) (.inr p)
    rw [oo, one_smul, Matrix.add_apply, mul_apply, mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Js, Ps, z3' h c, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, zero_add] at this
    rw [Matrix.add_apply, mul_apply, mul_apply]; exact this
  · ext q p
    have := congrFun (congrFun f2 (.inr q)) (.inr p)
    rw [oo, oo, one_smul, one_smul, Matrix.add_apply, Matrix.add_apply, mul_apply, mul_apply, mul_apply,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Js, Ps, z3' h c, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, zero_add, Matrix.add_apply] at this
    rw [Matrix.add_apply, Matrix.add_apply, mul_apply, mul_apply, mul_apply, add_comm (Pp R i)]; exact this

lemma Pol_k (k : Fin 7) (y : V9) (l i : I2) :
    Pol R (Pi.single (.inl k) 1) (Sum.elim 0 y) l i = ∑ p, y p * (R i (.inl k) (.inr p) l + R i (.inr p) (.inl k) l) := by
  simp only [Pol, of_apply, add_mul, Finset.sum_add_distrib, mul_add]
  congr 1
  · rw [Finset.sum_eq_single (.inl k)]
    · simp [Fintype.sum_sum_type]
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  · rw [Finset.sum_comm, Finset.sum_eq_single (.inl k)]
    · simp [Fintype.sum_sum_type]
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp

lemma Tk_mv (k i : Fin 7) (y : V9) (q : Fin 9) :
    ∑ p, y p * (R (.inl i) (.inl k) (.inr p) (.inr q) + R (.inl i) (.inr p) (.inl k) (.inr q)) = (Tk R k i *ᵥ y) q := by
  simp only [Tk, mulVec, dotProduct, of_apply]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

lemma Jy (y : V9) (l i : I2) : Jac R (Sum.elim 0 y) l i = ∑ p, ∑ q, y p * y q * R i (.inr p) (.inr q) l := by
  simp [Jac, Fintype.sum_sum_type]

lemma PT (h : Dat R) (c : Clq R Sum.inl) {i k : Fin 7} (hik : i ≠ k) (y : V9) : Pp R k *ᵥ (Tk R k i *ᵥ y) = 0 := by
  have ab : (Pi.single (.inl k) (1 : ℝ) : I2 → ℝ) ⬝ᵥ Sum.elim 0 y = 0 := by simp
  obtain ⟨f1, -⟩ := polar_facts h.sq _ _ ab
  ext q
  have := congrFun (congrFun f1 (.inr q)) (.inl i)
  rw [oo, one_smul, Matrix.add_apply, mul_apply, mul_apply, Fintype.sum_sum_type] at this
  simp only [Js, h.one_of (c k i (Ne.symm hik)), mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  simp only [z3 h c, zero_mul, Finset.sum_const_zero, zero_add] at this
  have e2 : ∀ q, Pol R (Pi.single (.inl k) 1) (Sum.elim 0 y) (.inr q) (.inl i) = (Tk R k i *ᵥ y) q := by
    intro q; rw [Pol_k, ← Tk_mv]
  simp only [e2] at this
  have e : (Pp R k *ᵥ (Tk R k i *ᵥ y)) q = ∑ x, R (.inr x) (.inl k) (.inl k) (.inr q) * (Tk R k i *ᵥ y) x := rfl
  rw [e, Pi.zero_apply]; linarith

lemma TT_quad (h : Dat R) (c : Clq R Sum.inl) {i j k : Fin 7} (hik : i ≠ k) (hjk : j ≠ k) (y : V9) :
    (Tk R k i *ᵥ y) ⬝ᵥ (Tk R k j *ᵥ y) =
      (if i = j then y ⬝ᵥ y else 0) - ∑ p, ∑ q, y p * y q * R (.inl j) (.inr p) (.inr q) (.inl i) := by
  have ab : (Pi.single (.inl k) (1 : ℝ) : I2 → ℝ) ⬝ᵥ Sum.elim 0 y = 0 := by simp
  obtain ⟨-, f2⟩ := polar_facts h.sq _ _ ab
  have := congrFun (congrFun f2 (.inl i)) (.inl j)
  have ny : (Sum.elim 0 y : I2 → ℝ) ⬝ᵥ Sum.elim 0 y = y ⬝ᵥ y := by simp [dotProduct, Fintype.sum_sum_type]
  have sy : ∀ q, Pol R (Pi.single (.inl k) 1) (Sum.elim 0 y) (.inl i) (.inr q) = (Tk R k i *ᵥ y) q := by
    intro q
    rw [Pol_k, ← Tk_mv]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h.flip (.inr q), h.pair (.inl k), h.flip (.inr q) (.inr p), h.pair (.inr p) (.inr q)]; ring
  have zz : ∀ a, Pol R (Pi.single (.inl k) 1) (Sum.elim 0 y) (.inl i) (.inl a) = 0 := by
    intro a
    rw [Pol_k]
    exact Finset.sum_eq_zero fun p _ => by rw [z3b h c, z3'' h c]; ring
  have J1 : ∀ x, Jac R (Pi.single (.inl k) 1) (.inl i) x = if x = .inl i then 1 else 0 := by
    intro x; rw [Js, h.jsymm]; exact h.one_of (c k i (Ne.symm hik)) x
  have J2 : ∀ x, Jac R (Pi.single (.inl k) 1) x (.inl j) = if x = .inl j then 1 else 0 := by
    intro x; rw [Js]; exact h.one_of (c k j (Ne.symm hjk)) x
  rw [oo, one_smul, ny, Matrix.add_apply, Matrix.add_apply, mul_apply, mul_apply, mul_apply, Fintype.sum_sum_type] at this
  simp only [zz, zero_mul, Finset.sum_const_zero, zero_add, sy, J1, J2, ite_mul, mul_ite, one_mul, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Sum.inl.injEq] at this
  have e : ∀ q, Pol R (Pi.single (.inl k) 1) (Sum.elim 0 y) (.inr q) (.inl j) = (Tk R k j *ᵥ y) q := by
    intro q; rw [Pol_k, ← Tk_mv]
  simp only [e] at this
  rw [← Jy]
  have e3 : (Tk R k i *ᵥ y) ⬝ᵥ (Tk R k j *ᵥ y) = ∑ q, (Tk R k i *ᵥ y) q * (Tk R k j *ᵥ y) q := rfl
  rw [e3]
  simp only [eq_comm (a := j) (b := i)] at this
  linarith

lemma sym_zero {M : M9} (h : Mᵀ = M) (q : ∀ y, y ⬝ᵥ (M *ᵥ y) = 0) : M = 0 := by
  ext i j
  have s : ∀ a b, (Pi.single a (1 : ℝ) : V9) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b := by intro a b; simp
  have a := q (Pi.single i 1 + Pi.single j 1)
  have b := q (Pi.single i 1)
  have d := q (Pi.single j 1)
  simp only [mulVec_add, add_dotProduct, dotProduct_add, s] at a b d
  have : M j i = M i j := congrFun (congrFun h i) j
  rw [Matrix.zero_apply]; linarith

lemma TTB (h : Dat R) (c : Clq R Sum.inl) {i j k : Fin 7} (hik : i ≠ k) (hjk : j ≠ k) :
    (Tk R k i)ᵀ * Tk R k j + (Tk R k j)ᵀ * Tk R k i = (if i = j then (2 : ℝ) else 0) • (1 : M9) - Bb R i j := by
  rw [← sub_eq_zero]
  apply sym_zero
  · simp only [transpose_sub, transpose_add, transpose_mul, transpose_transpose, transpose_smul, transpose_one, Bb_symm h]
    abel
  · intro y
    have mv : ∀ A B : M9, y ⬝ᵥ ((Aᵀ * B) *ᵥ y) = (A *ᵥ y) ⬝ᵥ (B *ᵥ y) := by
      intro A B
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have b : y ⬝ᵥ (Bb R i j *ᵥ y) = ∑ p, ∑ q, y p * y q * R (.inl j) (.inr p) (.inr q) (.inl i) +
        ∑ p, ∑ q, y p * y q * R (.inl i) (.inr p) (.inr q) (.inl j) := by
      simp only [dotProduct, mulVec, Bb, of_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [h.flip (.inl j) (.inr p), h.flip (.inl i) (.inr p)]; ring
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add, mv, b, TT_quad h c hik hjk, TT_quad h c hjk hik,
      smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp only [if_true]; ring
    · simp only [hij, Ne.symm hij, if_false]; ring

/-- Seven vectors of a clique always have an eighth one. -/
lemma eighth (h : Dat R) (c : Clq R Sum.inl) : ∃ p : V9, p ⬝ᵥ p = 1 ∧ ∀ i, Pp R i *ᵥ p = p := by
  have same : ∀ i j, Pp R i = Pp R j := by
    intro i j
    by_cases hij : i = j
    · rw [hij]
    · by_contra hne
      obtain ⟨k, hik, hjk⟩ : ∃ k : Fin 7, i ≠ k ∧ j ≠ k := by
        clear * -
        revert i j; decide
      obtain ⟨p, pp, hp⟩ := rank_one (Pp_symm h i) (Pp_sq h c i) (Pp_tr h c i)
      obtain ⟨q, qq, hq⟩ := rank_one (Pp_symm h j) (Pp_sq h c j) (Pp_tr h c j)
      obtain ⟨r, rr, hr⟩ := rank_one (Pp_symm h k) (Pp_sq h c k) (Pp_tr h c k)
      have f := pol12 h c hij
      have g := pol12 h c (Ne.symm hij)
      have bs : Bb R j i = Bb R i j := by
        ext a b; simp only [Bb, of_apply]; ring
      rw [bs] at g
      rcases two_lines pp qq hp hq (Bb_symm h i j) f.1 g.1 f.2 with e | ⟨b, bb, e1, e2⟩
      · exact hne e
      · have rT : ∀ i, i ≠ k → vecMulVec p r * Tk R k i = 0 ∧ vecMulVec b r * Tk R k i = 0 ∧
            (Tk R k i)ᵀ * vecMulVec r p = 0 ∧ (Tk R k i)ᵀ * vecMulVec r b = 0 := by
          intro i hi
          have z : (Tk R k i)ᵀ *ᵥ r = 0 := by
            ext a
            have t := PT h c hi (Pi.single a 1)
            rw [hr, vm] at t
            have t2 : r ⬝ᵥ (Tk R k i *ᵥ Pi.single a 1) = 0 := by
              have := congrArg (fun v => r ⬝ᵥ v) t
              simp only [dotProduct_smul, rr, dotProduct_zero, smul_eq_mul, mul_one] at this
              exact this
            rw [dotProduct_mulVec, ← mulVec_transpose] at t2
            simpa using t2
          have w0 : ∀ x : V9, vecMulVec x (0 : V9) = 0 := by intro x; ext a b; simp [vecMulVec]
          have w1 : ∀ x : V9, vecMulVec (0 : V9) x = 0 := by intro x; ext a b; simp [vecMulVec]
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [Matrix.vecMulVec_mul, ← mulVec_transpose, z, w0]
          · rw [Matrix.vecMulVec_mul, ← mulVec_transpose, z, w0]
          · rw [Matrix.mul_vecMulVec, z, w1]
          · rw [Matrix.mul_vecMulVec, z, w1]
        obtain ⟨i1, i2, i3, i4⟩ := rT i hik
        obtain ⟨j1, j2, j3, j4⟩ := rT j hjk
        have ii := TTB h c hik hik
        have jj := TTB h c hjk hjk
        have ij := TTB h c hik hjk
        rw [if_pos rfl] at ii jj
        rw [if_neg hij, zero_smul, zero_sub, e2] at ij
        have di : ∀ i, Bb R i i = (2 : ℝ) • Pp R i := by
          intro i; ext a b; simp only [Bb, Pp, of_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [di, hp] at ii
        rw [di, e1] at jj
        refine odd_contra (S := Tk R k i + vecMulVec r p) (S' := Tk R k j + vecMulVec r b) ?_ ?_ ?_
        · simp only [transpose_add, transpose_vecMulVec, Matrix.add_mul, Matrix.mul_add, i1, i3, vv, rr, one_smul]
          linear_combination (norm := module) (1/2 : ℝ) • ii
        · simp only [transpose_add, transpose_vecMulVec, Matrix.add_mul, Matrix.mul_add, j2, j4, vv, rr, one_smul]
          linear_combination (norm := module) (1/2 : ℝ) • jj
        · simp only [transpose_add, transpose_vecMulVec, Matrix.add_mul, Matrix.mul_add, i2, i4, j1, j3, vv, rr, one_smul]
          linear_combination (norm := module) ij
  obtain ⟨p, pp, hp⟩ := rank_one (Pp_symm h 0) (Pp_sq h c 0) (Pp_tr h c 0)
  exact ⟨p, pp, fun i => by rw [same i 0, hp, vm, pp, one_smul]⟩
end seven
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

lemma frame_ext (e : Fin 7 → Fin 16 → ℝ) (he : ∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) :
    ∃ Q : Matrix (Fin 16) I2 ℝ, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ ∀ i, Qᵀ (.inl i) = e i := by
  obtain ⟨v, hv⟩ : ∃ v : I2 → EuclideanSpace ℝ (Fin 16), v = fun a => Sum.elim (fun i => WithLp.toLp 2 (e i)) (fun _ => 0) a := ⟨_, rfl⟩
  have ho : Orthonormal ℝ ((Set.range (Sum.inl : Fin 7 → I2)).domRestrict v) := by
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


theorem leaf7 (r1 : ∀ i j k l, R i j k l = -R j i k l) (r2 : ∀ i j k l, R i j k l = -R i j l k)
    (r3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hP : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → Jac R u * Jac R u = Jac R u ∧ (Jac R u).trace = 7)
    (hc : ∃ e : Fin 7 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ i j, i ≠ j → (Jac R (e i)).mulVec (e j) = e j) :
    ∃ e : Fin 8 → Fin 16 → ℝ, (∀ i j, ∑ a, e i a * e j a = if i = j then 1 else 0) ∧
      ∀ i j, i ≠ j → (Jac R (e i)).mulVec (e j) = e j := by
  obtain ⟨e, he, hce⟩ := hc
  obtain ⟨Q, q1, q2, qe⟩ := frame_ext e he
  have hsq := homog (R := R) fun u hu => (hP u hu).1
  have dq : ∀ u v : I2 → ℝ, (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, q1, one_mulVec]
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
  obtain ⟨p, pp, hp⟩ := eighth D C
  have Qe : ∀ i, Q *ᵥ Pi.single (.inl i) 1 = e i := by
    intro i; rw [← qe]; ext a; simp
  obtain ⟨w, hw⟩ : ∃ w, w = Q *ᵥ (Sum.elim 0 p : I2 → ℝ) := ⟨_, rfl⟩
  have ww : w ⬝ᵥ w = 1 := by
    rw [hw, dq, ← pp]; simp [dotProduct, Fintype.sum_sum_type]
  have we : ∀ i, w ⬝ᵥ e i = 0 := by
    intro i; rw [hw, ← Qe, dq]; simp
  have J1 : ∀ i, Jac R (e i) *ᵥ w = w := by
    intro i
    have a : Jac (Fr R Q) (Pi.single (.inl i) 1) *ᵥ (Sum.elim 0 p : I2 → ℝ) = (Sum.elim 0 p : I2 → ℝ) := by
      ext l
      rcases l with l | l
      · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Js, z3' D C, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
        simp
      · have := congrFun (hp i) l
        simp only [mulVec, dotProduct, Fintype.sum_sum_type, Js, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
          Finset.sum_const_zero, zero_add]
        exact this
    rw [Jac_Fr, Qe] at a
    have b := congrArg (fun x => Q *ᵥ x) a
    beta_reduce at b
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, q2, Matrix.one_mul, ← mulVec_mulVec, ← hw] at b
    exact b
  have J2 : ∀ i, Jac R w *ᵥ e i = e i := by
    intro i
    have ei : e i ⬝ᵥ e i = 1 := by have := he i i; rw [if_pos rfl] at this; exact this
    have f : e i ⬝ᵥ (Jac R w *ᵥ e i) = 1 := by
      rw [← F_jac, F_flip r1 r2, F_jac, J1, ww]
    have sy : ∀ x y, y ⬝ᵥ (Jac R w *ᵥ x) = x ⬝ᵥ (Jac R w *ᵥ y) := by
      intro x y
      rw [← F_jac, ← F_jac, F_pair r1 r2 r3, F_flip r1 r2]
    have g : (Jac R w *ᵥ e i) ⬝ᵥ (Jac R w *ᵥ e i) = 1 := by
      rw [sy, mulVec_mulVec, (hP w ww).1, f]
    have z : (Jac R w *ᵥ e i - e i) ⬝ᵥ (Jac R w *ᵥ e i - e i) = 0 := by
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, g, f, ei, dotProduct_comm (Jac R w *ᵥ e i), f]; ring
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 z)
  refine ⟨Fin.cons w e, fun i j => ?_, fun i j => ?_⟩
  · change (Fin.cons w e : Fin 8 → Fin 16 → ℝ) i ⬝ᵥ (Fin.cons w e : Fin 8 → Fin 16 → ℝ) j = _
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simpa using ww
    · rw [Fin.cons_zero, Fin.cons_succ, we, if_neg (Ne.symm (Fin.succ_ne_zero j))]
    · rw [Fin.cons_zero, Fin.cons_succ, dotProduct_comm, we, if_neg (Fin.succ_ne_zero i)]
    · rw [Fin.cons_succ, Fin.cons_succ]
      simp only [Fin.succ_inj]; exact he i j
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _; rw [Fin.cons_zero, Fin.cons_succ]; exact J2 j
    · intro _; rw [Fin.cons_zero, Fin.cons_succ]; exact J1 i
    · intro h; rw [Fin.cons_succ, Fin.cons_succ]; exact hce i j (fun e => h (by rw [e]))
end transport
end

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro R r1 r2 r3 hP hc
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.leaf7 r1 r2 r3 hP hc
