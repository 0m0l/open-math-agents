import OMAStatements.S_mo_394092
import Mathlib
open OMA.S_mo_394092
namespace OMA_H_S
lemma lim (f q : ℝ → ℝ) (hq : Continuous q) (h : ∀ t, f t = t^4 * q t) :
    Filter.Tendsto (fun t : ℝ => f t / t ^ 3) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have h1 : Filter.Tendsto (fun t : ℝ => t * q t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have := ((continuous_id.mul hq).tendsto 0)
    simp only [id, Pi.mul_apply, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  rw [h]; field_simp
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
def J (f : ℝ → M) (a b c d : M) : Prop :=
  ∃ r : ℝ → M, Continuous r ∧ ∀ t : ℝ, f t = a + t • b + t^2 • c + t^3 • d + t^4 • r t
lemma J.base (a b c d : M) : J (fun t => a + t • b + t^2 • c + t^3 • d) a b c d :=
  ⟨fun _ => 0, continuous_const, fun t => by simp⟩
lemma J.add {f g a b c d a' b' c' d'} (h : J f a b c d) (k : J g a' b' c' d') :
    J (fun t => f t + g t) (a+a') (b+b') (c+c') (d+d') := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, e'⟩ := k
  refine ⟨fun t => r t + s t, by fun_prop, fun t => ?_⟩
  simp only [e, e']; module
lemma J.smul {f a b c d} (x : ℝ) (h : J f a b c d) :
    J (fun t => x • f t) (x•a) (x•b) (x•c) (x•d) := by
  obtain ⟨r, hr, e⟩ := h
  refine ⟨fun t => x • r t, by fun_prop, fun t => ?_⟩
  simp only [e]; module
lemma J.mul {f g a b c d a' b' c' d'} (h : J f a b c d) (k : J g a' b' c' d') :
    J (fun t => f t * g t) (a*a') (a*b'+b*a') (a*c'+b*b'+c*a') (a*d'+b*c'+c*b'+d*a') := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨s, hs, e'⟩ := k
  refine ⟨fun t => (b*d' + c*c' + d*b') + t • (c*d' + d*c') + t^2 • (d*d')
    + (a + t • b + t^2 • c + t^3 • d) * s t + r t * (a' + t • b' + t^2 • c' + t^3 • d')
    + t^4 • (r t * s t), by fun_prop, fun t => ?_⟩
  simp only [e, e', mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  module
lemma J.exp {f b c d} (h : J f 0 b c d) :
    J (fun t => exp3 (f t)) 1 b (c + (1/2:ℝ) • (b*b)) (d + (1/2:ℝ) • (b*c + c*b) + (1/6:ℝ) • (b*b*b)) := by
  have h1 : J (fun _ => (1:M)) 1 0 0 0 := ⟨fun _ => 0, continuous_const, fun t => by simp⟩
  have := ((h1.add h).add ((h.mul h).smul (1/2))).add (((h.mul h).mul h).smul (1/6))
  unfold exp3
  simpa only [mul_zero, zero_mul, add_zero, zero_add, smul_zero] using this
end OMA_H_S
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_394092.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ R dR h1 h2 h3 h4 h5 h6 h7
    refine ⟨?_, ?_, ?_⟩
    · intro v u
      simp only [gavrilov3, h3, h1 u v]
      module
    · intro v
      have a : ∀ w, R (-v) v w = -R v v w := fun w => h2 v v w
      have b : ∀ w, R v (-v) w = R v v w := fun w => by rw [h1 (-v) v, a, neg_neg]
      have d : ∀ w, R v 0 w = 0 := fun w => by rw [h1 0 v, h6, neg_zero]
      have e : R v v (-v) = 0 := h4 v (-v)
      refine ⟨?_, ?_, ?_⟩
      · simp only [gavrilov3]; rw [a, a, h4, e]; simp
      · simp only [gavrilov3, h6, smul_zero, add_zero]
      · simp only [gavrilov3, d, h5, smul_zero, add_zero, zero_add]
    · intro v u
      simp only [gavrilov4, gavrilov3, h3, h1 u v, h7 v u v, h7 u u v]
      module
  · intro u v w z
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [curvSO3, cross] <;> ring
    · ext i; fin_cases i <;> simp [curvSO3, cross] <;> ring
    · simp [curvSO3, cross, inner3]; ring
  · intro v u
    ext i; fin_cases i <;> simp [pt3, gavrilov3, curvSO3, cross, Matrix.vecHead, Matrix.vecTail] <;> ring
  · intro x y
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [skew3, cross, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;> simp [skew3]
  · intro v u i j LHS RHS
    have sk : ∀ x y : Fin 3 → ℝ, skew3 (cross x y) = skew3 x * skew3 y - skew3 y * skew3 x := by
      intro x y
      ext i j; fin_cases i <;> fin_cases j <;> simp [skew3, cross, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    have sa : ∀ x y : Fin 3 → ℝ, skew3 (x + y) = skew3 x + skew3 y := by
      intro x y; ext i j; fin_cases i <;> fin_cases j <;> simp [skew3] <;> ring
    have ss : ∀ (r : ℝ) (x : Fin 3 → ℝ), skew3 (r • x) = r • skew3 x := by
      intro r x; ext i j; fin_cases i <;> fin_cases j <;> simp [skew3]
    have sb : ∀ x y : Fin 3 → ℝ, skew3 (x - y) = skew3 x - skew3 y := by
      intro x y; ext i j; fin_cases i <;> fin_cases j <;> simp [skew3] <;> ring
    set A := skew3 v with hA
    set B := skew3 u with hB
    set C := A*B - B*A with hC
    set D := A*C - C*A with hD
    set E := (-1/24:ℝ) • D - (1/12:ℝ) • (B*C - C*B) with hE
    have g : ∀ t : ℝ, gavrilov3 curvSO3 (t • v) (t • u)
        = t • (v+u) + t^3 • ((-1/24:ℝ) • cross v (cross v u) - (1/12:ℝ) • cross u (cross v u)) := by
      intro t
      ext i; fin_cases i <;> simp [gavrilov3, curvSO3, cross, Matrix.vecHead, Matrix.vecTail] <;> ring
    have h1 := (OMA_H_S.J.base 0 A 0 0).exp
    have h2 := (OMA_H_S.J.base 0 B ((-1/2:ℝ) • C) ((1/8:ℝ) • D)).exp
    have h3 := (OMA_H_S.J.base 0 (A+B) 0 E).exp
    obtain ⟨r, hr, e⟩ := (h1.mul h2).add (h3.smul (-1))
    refine OMA_H_S.lim _ (fun t => r t i j) (hr.matrix_elem i j) (fun t => ?_)
    have key : LHS t - RHS t = t^4 • r t := by
      have l : LHS t = exp3 (0 + t • A + t^2 • (0:OMA_H_S.M) + t^3 • (0:OMA_H_S.M)) *
          exp3 (0 + t • B + t^2 • ((-1/2:ℝ) • C) + t^3 • ((1/8:ℝ) • D)) := by
        simp only [LHS, sa, sb, ss, sk, ← hA, ← hB, ← hC, ← hD]
        congr 2
        · simp
        · module
      have m : RHS t = exp3 (0 + t • (A+B) + t^2 • (0:OMA_H_S.M) + t^3 • E) := by
        simp only [RHS, g, sa, sb, ss, sk, ← hA, ← hB, ← hC, ← hD, ← hE]
        congr 1
        simp
      have et := e t
      beta_reduce at et
      rw [← l, ← m] at et
      rw [sub_eq_add_neg, ← neg_one_smul ℝ (RHS t), et]
      have c3 : ∀ a b c d : OMA_H_S.M, a = 0 → b = 0 → c = 0 → d = 0 →
          a + t • b + t^2 • c + t^3 • d + t^4 • r t = t^4 • r t := by
        intro a b c d ha hb hc hd; simp [ha, hb, hc, hd]
      apply c3
      all_goals
        simp only [hE, hD, hC, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_assoc, mul_one, one_mul, mul_zero, zero_mul, smul_zero, add_zero, zero_add]
        module
    have := congrFun (congrFun key i) j
    simpa using this
  · intro v u
    have a : bch3 v u - bch3 u v = cross v u := by
      ext i; fin_cases i <;> simp [bch3, cross] <;> ring
    refine ⟨a, ?_⟩
    rw [a]
    ext i; fin_cases i <;> simp [gavrilov3, curvSO3, cross, Matrix.vecHead, Matrix.vecTail] <;> ring
