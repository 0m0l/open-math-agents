import OMAStatements.S_mo_10783
import Mathlib

/-!
The value at 0 of a rational function regular at 0 is well defined (cross-multiplication and
injectivity of the map from polynomials). P is the set of functions that are 0 or regular at 0 with
positive value there; it is closed under sums and products and meets its negative only in 0.
A nonzero element of P times X vanishes at 0, so is not in P. This forces every linear form that
is in P on C to kill (1,0), hence also w = X(1,0), while w is not in C.
-/

open OMA.S_mo_10783 in
theorem OMA.solution : type_of% @OMA.S_mo_10783.main := by
  have hinj : Function.Injective (algebraMap (Polynomial ℚ) K) := RatFunc.algebraMap_injective ℚ
  have hXdef : X = algebraMap (Polynomial ℚ) K Polynomial.X := rfl
  have hne : ∀ q : Polynomial ℚ, q.eval 0 ≠ 0 → algebraMap (Polynomial ℚ) K q ≠ 0 := by
    intro q hq h
    apply hq
    have : q = 0 := hinj (by rw [h, map_zero])
    rw [this, Polynomial.eval_zero]
  have W : ∀ p q p' q' : Polynomial ℚ, q.eval 0 ≠ 0 → q'.eval 0 ≠ 0 →
      algebraMap (Polynomial ℚ) K p / algebraMap (Polynomial ℚ) K q =
        algebraMap (Polynomial ℚ) K p' / algebraMap (Polynomial ℚ) K q' →
      p.eval 0 / q.eval 0 = p'.eval 0 / q'.eval 0 := by
    intro p q p' q' hq hq' h
    rw [div_eq_div_iff (hne q hq) (hne q' hq'), ← map_mul, ← map_mul] at h
    have h2 := congrArg (Polynomial.eval 0) (hinj h)
    rw [Polynomial.eval_mul, Polynomial.eval_mul] at h2
    rw [div_eq_div_iff hq hq']
    exact h2
  have V0 : ∀ (f : K) (p q : Polynomial ℚ), q.eval 0 ≠ 0 → p.eval 0 = 0 → f ≠ 0 →
      f = algebraMap (Polynomial ℚ) K p / algebraMap (Polynomial ℚ) K q → ¬ P f := by
    intro f p q hq hp hf hfe hP
    rcases hP with h | ⟨p', q', hq', he, hpos⟩
    · exact hf h
    · have := W p q p' q' hq hq' (hfe.symm.trans he)
      rw [hp, zero_div] at this
      rw [← this] at hpos
      exact lt_irrefl _ hpos
  have hX0 : X ≠ 0 := by
    intro h
    exact Polynomial.X_ne_zero (hinj (by rw [← hXdef, h, map_zero]))
  have V1 : ∀ f : K, P f → f ≠ 0 → ¬ P (-(f * X)) ∧ ¬ P (f * X) := by
    intro f hf hf0
    rcases hf with h | ⟨p, q, hq, he, -⟩
    · exact absurd h hf0
    have hfX : f * X ≠ 0 := mul_ne_zero hf0 hX0
    constructor
    · apply V0 _ (-(p * Polynomial.X)) q hq (by simp) (neg_ne_zero.mpr hfX)
      rw [he, hXdef, map_neg, map_mul, neg_div, div_mul_eq_mul_div]
    · apply V0 _ (p * Polynomial.X) q hq (by simp) hfX
      rw [he, hXdef, map_mul, div_mul_eq_mul_div]
  have hP0 : P 0 := Or.inl rfl
  have hP1 : P 1 := by
    right
    refine ⟨1, 1, by simp, by simp, by simp⟩
  have hadd : ∀ x y : K, P x → P y → P (x + y) := by
    intro x y hx hy
    rcases hx with rfl | ⟨p, q, hq, rfl, hpq⟩
    · rwa [zero_add]
    rcases hy with rfl | ⟨p', q', hq', rfl, hpq'⟩
    · rw [add_zero]
      exact Or.inr ⟨p, q, hq, rfl, hpq⟩
    right
    refine ⟨p * q' + q * p', q * q', ?_, ?_, ?_⟩
    · rw [Polynomial.eval_mul]
      exact mul_ne_zero hq hq'
    · rw [map_mul, map_add, map_mul, map_mul, div_add_div _ _ (hne q hq) (hne q' hq')]
    · have : (p * q' + q * p').eval 0 / (q * q').eval 0 =
          p.eval 0 / q.eval 0 + p'.eval 0 / q'.eval 0 := by
        rw [div_add_div _ _ hq hq']
        simp only [Polynomial.eval_add, Polynomial.eval_mul]
      rw [this]
      exact add_pos hpq hpq'
  have hmul : ∀ x y : K, P x → P y → P (x * y) := by
    intro x y hx hy
    rcases hx with rfl | ⟨p, q, hq, rfl, hpq⟩
    · left
      exact zero_mul _
    rcases hy with rfl | ⟨p', q', hq', rfl, hpq'⟩
    · left
      exact mul_zero _
    right
    refine ⟨p * p', q * q', ?_, ?_, ?_⟩
    · rw [Polynomial.eval_mul]
      exact mul_ne_zero hq hq'
    · rw [map_mul, map_mul, div_mul_div_comm]
    · rw [Polynomial.eval_mul, Polynomial.eval_mul, ← div_mul_div_comm]
      exact mul_pos hpq hpq'
  have hneg : ∀ x : K, P x → P (-x) → x = 0 := by
    intro x hx hnx
    by_contra hx0
    rcases hx with h | ⟨p, q, hq, rfl, hpq⟩
    · exact hx0 h
    rcases hnx with h | ⟨p', q', hq', he, hpq'⟩
    · exact hx0 (neg_eq_zero.mp h)
    have := W (-p) q p' q' hq hq' (by rw [map_neg, neg_div]; exact he)
    rw [Polynomial.eval_neg, neg_div] at this
    linarith
  have h8 : w ∉ C := by
    intro hw
    obtain ⟨r1, r2, r3, h1, h2, h3, he⟩ := hw
    have e1 : X = r1 + r3 * X := congrArg Prod.fst he
    have e2 : (0 : K) = r2 + r3 * X := congrArg Prod.snd he
    have hr3 : r3 = 0 := by
      by_contra h0
      have : r2 = -(r3 * X) := by linear_combination -e2
      rw [this] at h2
      exact (V1 r3 h3 h0).1 h2
    rw [hr3, zero_mul, add_zero] at e1
    rw [← e1] at h1
    exact V0 _ Polynomial.X 1 (by simp) (by simp) hX0 (by rw [map_one, div_one, hXdef]) h1
  have h9 : ∀ f : (K × K) →ₗ[K] K, (∀ c : K × K, c ∈ C → P (f c)) → P (f w) := by
    intro f hf
    have hα := hf (1, 0) ⟨1, 0, 0, hP1, hP0, hP0, by simp⟩
    have hβ := hf (0, 1) ⟨0, 1, 0, hP0, hP1, hP0, by simp⟩
    have hγ := hf (X, X) ⟨0, 0, 1, hP0, hP0, hP1, by simp⟩
    have hXX : f (X, X) = X * (f (1, 0) + f (0, 1)) := by
      have : ((X, X) : K × K) = X • ((1, 0) : K × K) + X • ((0, 1) : K × K) := by
        ext <;> simp
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add]
    have hs : f (1, 0) + f (0, 1) = 0 := by
      by_contra h0
      rw [hXX, mul_comm] at hγ
      exact (V1 _ (hadd _ _ hα hβ) h0).2 hγ
    have hβ' : f (0, 1) = -f (1, 0) := by linear_combination hs
    have hα0 : f (1, 0) = 0 := hneg _ hα (by rw [← hβ']; exact hβ)
    have hw : f w = X * f (1, 0) := by
      have : w = X • ((1, 0) : K × K) := by
        ext <;> simp [w]
      rw [this, map_smul, smul_eq_mul]
    rw [hw, hα0, mul_zero]
    exact hP0
  refine ⟨hP0, hP1, hadd, hmul, hneg, ?_, ?_, h8, h9, ?_⟩
  · refine ⟨(1, 0), (0, 1), (X, X), ?_⟩
    have key : ∀ r1 r2 r3 : K,
        r1 • ((1, 0) : K × K) + r2 • ((0, 1) : K × K) + r3 • ((X, X) : K × K) =
          (r1 + r3 * X, r2 + r3 * X) := by
      intro r1 r2 r3
      ext <;> simp
    ext v
    simp only [C, Set.mem_ofPred_eq, key]
  · intro v hv hnv
    obtain ⟨r1, r2, r3, h1, h2, h3, rfl⟩ := hv
    obtain ⟨s1, s2, s3, g1, g2, g3, he⟩ := hnv
    have f1 : -(r1 + r3 * X) = s1 + s3 * X := congrArg Prod.fst he
    have f2 : -(r2 + r3 * X) = s2 + s3 * X := congrArg Prod.snd he
    have hb0 : r3 + s3 = 0 := by
      by_contra hb0
      have ha := hadd _ _ h1 g1
      have e1 : r1 + s1 = -((r3 + s3) * X) := by linear_combination -f1
      rw [e1] at ha
      exact (V1 _ (hadd _ _ h3 g3) hb0).1 ha
    have hs3 : s3 = -r3 := by linear_combination hb0
    have hr3 : r3 = 0 := hneg r3 h3 (by rw [← hs3]; exact g3)
    have hs1 : s1 = -r1 := by linear_combination -f1 - X * hb0
    have hs2 : s2 = -r2 := by linear_combination -f2 - X * hb0
    have hr1 : r1 = 0 := hneg r1 h1 (by rw [← hs1]; exact g1)
    have hr2 : r2 = 0 := hneg r2 h2 (by rw [← hs2]; exact g2)
    rw [hr1, hr2, hr3]
    simp
  · intro h
    apply h8
    rw [h]
    exact h9
