import OMAStatements.S_mo_407342
import Mathlib

open OMA.S_mo_407342

namespace OMAH

lemma rootsum0 (N : ℕ) (ω : ℂ) (hp : IsPrimitiveRoot ω N) (k : ℕ) (hk : k < N) :
    ∑ j ∈ Finset.range N, ω ^ (j * k) = if k = 0 then (N : ℂ) else 0 := by
  split_ifs with h0
  · subst h0; simp
  · have hx1 : ω ^ k ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by omega) hk
    have : ∑ j ∈ Finset.range N, ω ^ (j * k) = ∑ j ∈ Finset.range N, (ω ^ k) ^ j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← pow_mul, Nat.mul_comm]
    rw [this]
    have hxN : (ω ^ k) ^ N = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hp.pow_eq_one, one_pow]
    have := geom_sum_mul (ω ^ k) N
    rw [hxN, sub_self] at this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hx1

lemma rootsum (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k < N) :
    ∑ j ∈ Finset.range N, (Complex.exp (2 * Real.pi * Complex.I / N)) ^ (j * k) =
      if k = 0 then (N : ℂ) else 0 :=
  rootsum0 N _ (Complex.isPrimitiveRoot_exp N (by omega)) k hk

lemma evalPoly_avg {d : ℕ} (c : Fin (d + 1) → ℂ) :
    ∑ j ∈ Finset.range (d + 1),
      ((1 : ℝ) / (d + 1 : ℕ)) • evalPoly c ((Complex.exp (2 * Real.pi * Complex.I / (d + 1 : ℕ))) ^ j)
      = evalPoly c 0 := by
  set ω := Complex.exp (2 * Real.pi * Complex.I / (d + 1 : ℕ))
  simp only [evalPoly]
  have h0 : ∑ k : Fin (d + 1), c k * (0 : ℂ) ^ (k : ℕ) = c 0 := by
    rw [Fin.sum_univ_succ]
    simp
  rw [h0]
  simp_rw [Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ k : Fin (d + 1), ∑ j ∈ Finset.range (d + 1),
      ((((1 : ℝ) / (d + 1 : ℕ) : ℝ) : ℂ) * (c k * (ω ^ j) ^ (k : ℕ))) =
      ((((1 : ℝ) / (d + 1 : ℕ) : ℝ) : ℂ) * c k) * (if (k : ℕ) = 0 then ((d + 1 : ℕ) : ℂ) else 0) := by
    intro k
    rw [← rootsum (d + 1) (by omega) k k.isLt, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← pow_mul]; ring
  simp_rw [this]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, if_true, Fin.val_succ]
  simp only [Nat.succ_ne_zero, if_false, mul_zero, Finset.sum_const_zero, add_zero]
  push_cast
  field_simp

lemma convex_polyClosed {m : ℕ} (U : Set (ℂ × (Fin m → ℂ))) (hU : Convex ℝ U) :
    PolyDiscClosed U := by
  intro d c₁ c' h
  set ω := Complex.exp (2 * Real.pi * Complex.I / (d + 1 : ℕ))
  have hω : ∀ j : ℕ, Complex.normSq (ω ^ j) = 1 := by
    intro j
    rw [map_pow]
    have : Complex.normSq ω = 1 := by
      rw [Complex.normSq_eq_norm_sq]
      have : ‖ω‖ = 1 := by
        simp only [ω, Complex.norm_exp]
        simp [Complex.div_re]
      rw [this]; norm_num
    rw [this, one_pow]
  have heq : evalPolyDisc c₁ c' 0 = ∑ j ∈ Finset.range (d + 1),
      ((1 : ℝ) / (d + 1 : ℕ)) • evalPolyDisc c₁ c' (ω ^ j) := by
    simp only [evalPolyDisc]
    ext i
    · simp only [Prod.fst_sum, Prod.smul_fst]
      exact (evalPoly_avg c₁).symm
    · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply]
      exact (evalPoly_avg (c' i)).symm
  rw [heq]
  apply hU.sum_mem
  · intro j _; positivity
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  · intro j _; exact h _ (hω j)

end OMAH

namespace OMAH

lemma cvxC (u v : ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Complex.normSq ((a : ℂ) * u + (b : ℂ) * v) ≤ a * Complex.normSq u + b * Complex.normSq v := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg ha hb, sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im),
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (u.re - v.re)) (sq_nonneg (u.im - v.im)))]

lemma cvxQ {m : ℕ} (z w c d : ℂ × (Fin m → ℂ)) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    distSqCn (a • z + b • w) (a • c + b • d) ≤ a * distSqCn z c + b * distSqCn w d := by
  simp only [distSqCn, normSqVec]
  have h1 : (a • z + b • w).1 - (a • c + b • d).1 = (a : ℂ) * (z.1 - c.1) + (b : ℂ) * (w.1 - d.1) := by
    simp only [Prod.fst_add, Prod.smul_fst, Complex.real_smul]; ring
  have h2 : ∀ i, (a • z + b • w).2 i - (a • c + b • d).2 i =
      (a : ℂ) * (z.2 i - c.2 i) + (b : ℂ) * (w.2 i - d.2 i) := by
    intro i
    simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, Complex.real_smul]; ring
  rw [h1]
  simp_rw [h2]
  have := cvxC (z.1 - c.1) (w.1 - d.1) a b ha hb hab
  have h3 : ∑ i : Fin m, Complex.normSq ((a : ℂ) * (z.2 i - c.2 i) + (b : ℂ) * (w.2 i - d.2 i)) ≤
      ∑ i : Fin m, (a * Complex.normSq (z.2 i - c.2 i) + b * Complex.normSq (w.2 i - d.2 i)) :=
    Finset.sum_le_sum (fun i _ => cvxC _ _ a b ha hb hab)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
  linarith

lemma comb_lt (a b X Y M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hX : X < M) (hY : Y < M) :
    a * X + b * Y < M := by
  rcases ha.lt_or_eq with ha' | ha'
  · have hM : M = a * M + b * M := by rw [← add_mul, hab, one_mul]
    linarith [mul_lt_mul_of_pos_left hX ha', mul_le_mul_of_nonneg_left hY.le hb]
  · subst ha'; simp at hab; subst hab; linarith

lemma ball_convex {m : ℕ} (c : ℂ × (Fin m → ℂ)) (R : ℝ) : Convex ℝ (openBallCn c R) := by
  intro x hx y hy a b ha hb hab
  simp only [openBallCn, Set.mem_ofPred_eq] at *
  have := cvxQ x y c c a b ha hb hab
  rw [← add_smul, hab, one_smul] at this
  linarith [comb_lt a b _ _ _ ha hb hab hx hy]

lemma capsule_convex (m : ℕ) (a R : ℝ) : Convex ℝ (symmetricCapsule m a R) := by
  intro x hx y hy p q hp hq hpq
  obtain ⟨t, ht1, ht2, ht⟩ := hx
  obtain ⟨s, hs1, hs2, hs⟩ := hy
  refine ⟨p * t + q * s, by nlinarith, by nlinarith, ?_⟩
  have := cvxQ x y ((t : ℂ), fun _ => 0) ((s : ℂ), fun _ => 0) p q hp hq hpq
  have he : p • (((t : ℂ), fun _ => 0) : ℂ × (Fin m → ℂ)) + q • ((s : ℂ), fun _ => 0) =
      (((p * t + q * s : ℝ) : ℂ), fun _ => 0) := by
    ext i
    · simp [Complex.real_smul]
    · simp [Complex.real_smul]
  rw [he] at this
  linarith [comb_lt p q _ _ _ hp hq hpq ht hs]

end OMAH


namespace OMAH

lemma normSqVec_nonneg {m : ℕ} (w : Fin m → ℂ) : 0 ≤ normSqVec w :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

lemma exp_ballPot (a : ℂ) (r : ℝ) (z : ℂ) (h : Complex.normSq (z - a) < r ^ 2) :
    Real.exp (-2 * ballPotential a r z) = r ^ 2 - Complex.normSq (z - a) := by
  unfold ballPotential
  rw [show -2 * (-(1 / 2 : ℝ) * Real.log (r ^ 2 - Complex.normSq (z - a))) =
    Real.log (r ^ 2 - Complex.normSq (z - a)) by ring]
  exact Real.exp_log (by linarith)

lemma key1 (a₁ a₂ : ℂ) (r₁ r₂ : ℝ) (z : ℂ) (w : ℝ) (hw : 0 ≤ w) :
    (Complex.normSq (z - a₁) + w < r₁ ^ 2 ∨ Complex.normSq (z - a₂) + w < r₂ ^ 2) ↔
    ((Complex.normSq (z - a₁) < r₁ ^ 2 ∨ Complex.normSq (z - a₂) < r₂ ^ 2) ∧
      w < Real.exp (-2 * twoBallsPotential a₁ r₁ a₂ r₂ z)) := by
  unfold twoBallsPotential
  by_cases h1 : Complex.normSq (z - a₁) < r₁ ^ 2
  · rw [if_pos h1]
    by_cases h2 : Complex.normSq (z - a₂) < r₂ ^ 2
    · rw [if_pos h2]
      have e1 := exp_ballPot _ _ _ h1
      have e2 := exp_ballPot _ _ _ h2
      rcases le_total (ballPotential a₁ r₁ z) (ballPotential a₂ r₂ z) with h | h
      · rw [min_eq_left h, e1]
        have : Real.exp (-2 * ballPotential a₂ r₂ z) ≤ Real.exp (-2 * ballPotential a₁ r₁ z) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [e1, e2] at this
        constructor
        · rintro (h | h)
          · exact ⟨Or.inl h1, by linarith⟩
          · exact ⟨Or.inl h1, by linarith⟩
        · rintro ⟨_, h⟩; left; linarith
      · rw [min_eq_right h, e2]
        have : Real.exp (-2 * ballPotential a₁ r₁ z) ≤ Real.exp (-2 * ballPotential a₂ r₂ z) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [e1, e2] at this
        constructor
        · rintro (h | h)
          · exact ⟨Or.inl h1, by linarith⟩
          · exact ⟨Or.inl h1, by linarith⟩
        · rintro ⟨_, h⟩; right; linarith
    · rw [if_neg h2, exp_ballPot _ _ _ h1]
      constructor
      · rintro (h | h)
        · exact ⟨Or.inl h1, by linarith⟩
        · exact absurd (by linarith : Complex.normSq (z - a₂) < r₂ ^ 2) h2
      · rintro ⟨_, h⟩; left; linarith
  · rw [if_neg h1]
    constructor
    · rintro (h | h)
      · exact absurd (by linarith : Complex.normSq (z - a₁) < r₁ ^ 2) h1
      · have h2 : Complex.normSq (z - a₂) < r₂ ^ 2 := by linarith
        rw [exp_ballPot _ _ _ h2]
        exact ⟨Or.inr h2, by linarith⟩
    · rintro ⟨h | h2, h⟩
      · exact absurd h h1
      · rw [exp_ballPot _ _ _ h2] at h
        right; linarith

lemma part1 : ∀ (m : ℕ) (a₁ a₂ : ℂ) (r₁ r₂ : ℝ),
      twoBallsUnion m a₁ r₁ a₂ r₂ =
        hartogsDomain m (openDisc a₁ r₁ ∪ openDisc a₂ r₂) (twoBallsPotential a₁ r₁ a₂ r₂) := by
  intro m a₁ a₂ r₁ r₂
  ext z
  have hv : normSqVec (fun i => z.2 i - (fun _ => (0 : ℂ)) i) = normSqVec z.2 := by
    simp [normSqVec]
  have hn := normSqVec_nonneg z.2
  simp only [twoBallsUnion, hartogsDomain, openBallCn, openDisc, distSqCn, Set.mem_union,
    Set.mem_ofPred_eq, hv]
  exact key1 a₁ a₂ r₁ r₂ z.1 _ hn

end OMAH


namespace OMAH

lemma normSqVec_single {m : ℕ} (hm : 0 < m) (w : ℂ) :
    normSqVec (fun i : Fin m => (if (i : ℕ) = 0 then w else 0) - 0) = Complex.normSq w := by
  unfold normSqVec
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · simp
  · intro i _ hi
    have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [this]
  · simp

lemma normSqVec_zero {m : ℕ} :
    normSqVec (fun i : Fin m => (0 : ℂ) - 0) = 0 := by
  simp [normSqVec]

lemma real3 (a R s A κ x y : ℝ) (ha : 0 < a) (hs : 0 < s) (hA : A = R ^ 2 - a ^ 2)
    (hAp : 0 < A) (hκ : A * κ = s ^ 2) (hκ1 : κ < 1) (hsa : 2 * s ≤ a)
    (hxy : x ^ 2 + y ^ 2 = 1) (hx : 0 ≤ x) :
    (s * x - a) ^ 2 + (s * y) ^ 2 + A * ((1 + κ * (x ^ 2 - y ^ 2)) ^ 2 + (2 * κ * x * y) ^ 2)
      < R ^ 2 := by
  have e1 : (1 + κ * (x ^ 2 - y ^ 2)) ^ 2 + (2 * κ * x * y) ^ 2 = 1 + 2 * κ * (2 * x ^ 2 - 1) + κ ^ 2 := by
    linear_combination (-2 * κ + κ ^ 2 * (x ^ 2 + y ^ 2 + 1)) * hxy
  have e2 : (s * x - a) ^ 2 + (s * y) ^ 2 = s ^ 2 - 2 * a * s * x + a ^ 2 := by
    linear_combination s ^ 2 * hxy
  rw [e1, e2]
  have hx1 : x ≤ 1 := by nlinarith
  have hxx : x ^ 2 ≤ x := by nlinarith
  have e3 : A * (1 + 2 * κ * (2 * x ^ 2 - 1) + κ ^ 2) = A + 2 * s ^ 2 * (2 * x ^ 2 - 1) + s ^ 2 * κ := by
    linear_combination (2 * (2 * x ^ 2 - 1) + κ) * hκ
  rw [e3, hA]
  have h1 : s ^ 2 * κ < s ^ 2 := by nlinarith [mul_lt_mul_of_pos_left hκ1 (by positivity : (0:ℝ) < s ^ 2)]
  have h2 : 4 * s ^ 2 * x ^ 2 ≤ 2 * a * s * x := by
    have : 4 * s ^ 2 * x ^ 2 ≤ 4 * s ^ 2 * x := by nlinarith
    nlinarith [mul_nonneg hs.le hx]
  nlinarith

lemma ev1 (s ζ : ℂ) : evalPoly (d := 2) ![0, s, 0] ζ = s * ζ := by
  simp [evalPoly, Fin.sum_univ_succ]

lemma ev2 (b c ζ : ℂ) : evalPoly (d := 2) ![b, 0, c] ζ = b + c * ζ ^ 2 := by
  simp [evalPoly, Fin.sum_univ_succ]

lemma init_ineq (a R s x y : ℝ) (ha : 0 < a) (hs : 0 < s) (hsR : s < R - a)
    (h : x * x + y * y ≤ 1) : (s * x + a) * (s * x + a) + s * y * (s * y) < R ^ 2 := by
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1)]
  have h1 : 2 * a * s * x ≤ 2 * a * s := by
    have := mul_le_mul_of_nonneg_left hx1 (by positivity : (0:ℝ) ≤ 2 * a * s)
    linarith
  have h2 : s ^ 2 * (x * x + y * y) ≤ s ^ 2 := by
    have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ s ^ 2)
    linarith
  nlinarith

lemma part3 : ∀ (m : ℕ), 0 < m → ∀ (a R : ℝ), 0 < a → a < R →
      ∃ (d : ℕ) (c₁ : Fin (d + 1) → ℂ) (c' : ℝ → Fin m → Fin (d + 1) → ℂ),
        (∀ ζ : ℂ, Complex.normSq ζ ≤ 1 →
          evalPolyDisc c₁ (c' 0) ζ ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R) ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ζ : ℂ, Complex.normSq ζ = 1 →
          evalPolyDisc c₁ (c' t) ζ ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R) ∧
        evalPolyDisc c₁ (c' 1) 0 ∉ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R := by
  intro m hm a R ha haR
  set A : ℝ := R ^ 2 - a ^ 2 with hA
  have hAp : 0 < A := by rw [hA]; nlinarith
  set s : ℝ := a * (R - a) / (2 * R) with hs
  have hR : 0 < R := by linarith
  have hs0 : 0 < s := by rw [hs]; apply div_pos; nlinarith; linarith
  have hsa : 2 * s ≤ a := by
    rw [hs, mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hsR : s < R - a := by
    rw [hs, div_lt_iff₀ (by positivity)]; nlinarith
  set κ : ℝ := s ^ 2 / A with hκ
  have hκA : A * κ = s ^ 2 := by rw [hκ]; field_simp
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one hAp, hA]; nlinarith
  set b : ℝ := Real.sqrt A with hb
  have hb2 : b ^ 2 = A := Real.sq_sqrt hAp.le
  refine ⟨2, ![0, (s : ℂ), 0], fun t i => if t = 0 then 0 else
    (if (i : ℕ) = 0 then ![(b : ℂ), 0, (b : ℂ) * κ] else 0), ?_, ?_, ?_⟩
  · intro ζ hζ
    left
    simp only [openBallCn, distSqCn, evalPolyDisc, Set.mem_ofPred_eq, if_true, ev1]
    have : (fun i : Fin m => evalPoly (0 : Fin (2+1) → ℂ) ζ - 0) = fun i => (0:ℂ) - 0 := by
      ext i; simp [evalPoly]
    rw [this, normSqVec_zero]
    simp only [Complex.normSq_apply] at hζ ⊢
    simp
    exact init_ineq a R s ζ.re ζ.im ha hs0 hsR hζ
  · intro t _ _ ζ hζ
    by_cases ht : t = 0
    · subst ht
      left
      simp only [openBallCn, distSqCn, evalPolyDisc, Set.mem_ofPred_eq, if_true, ev1]
      have : (fun i : Fin m => evalPoly (0 : Fin (2+1) → ℂ) ζ - 0) = fun i => (0:ℂ) - 0 := by
        ext i; simp [evalPoly]
      rw [this, normSqVec_zero]
      simp only [Complex.normSq_apply] at hζ ⊢
      simp
      exact init_ineq a R s ζ.re ζ.im ha hs0 hsR hζ.le
    · simp only [twoBallsUnion, openBallCn, distSqCn, evalPolyDisc, Set.mem_union,
        Set.mem_ofPred_eq, if_neg ht, ev1]
      have : (fun i : Fin m => evalPoly (if (i : ℕ) = 0 then ![(b : ℂ), 0, (b : ℂ) * κ] else 0) ζ - 0)
          = fun i : Fin m => (if (i : ℕ) = 0 then ((b : ℂ) + (b : ℂ) * κ * ζ ^ 2) else 0) - 0 := by
        ext i
        split_ifs
        · rw [ev2]
        · simp [evalPoly]
      rw [this, normSqVec_single hm]
      have hxy : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [← hζ, Complex.normSq_apply]; ring
      have hB : Complex.normSq ((b : ℂ) + (b : ℂ) * κ * ζ ^ 2) =
          A * ((1 + κ * (ζ.re ^ 2 - ζ.im ^ 2)) ^ 2 + (2 * κ * ζ.re * ζ.im) ^ 2) := by
        rw [← hb2, Complex.normSq_apply]
        simp [pow_two]
        ring
      rw [hB]
      rcases le_total 0 ζ.re with hx | hx
      · right
        have := real3 a R s A κ ζ.re ζ.im ha hs0 hA hAp hκA hκ1 hsa hxy hx
        have e : Complex.normSq ((s : ℂ) * ζ - a) = (s * ζ.re - a) ^ 2 + (s * ζ.im) ^ 2 := by
          rw [Complex.normSq_apply]; simp; ring
        rw [e]; exact this
      · left
        have := real3 a R s A κ (-ζ.re) ζ.im ha hs0 hA hAp hκA hκ1 hsa (by linarith) (by linarith)
        have e : Complex.normSq ((s : ℂ) * ζ - -a) = (s * (-ζ.re) - a) ^ 2 + (s * ζ.im) ^ 2 := by
          rw [Complex.normSq_apply]; simp; ring
        rw [e]
        have e2 : (-ζ.re) ^ 2 - ζ.im ^ 2 = ζ.re ^ 2 - ζ.im ^ 2 := by ring
        have e3 : (2 * κ * (-ζ.re) * ζ.im) ^ 2 = (2 * κ * ζ.re * ζ.im) ^ 2 := by ring
        rw [e2, e3] at this
        exact this
  · have h10 : (1 : ℝ) ≠ 0 := one_ne_zero
    simp only [twoBallsUnion, openBallCn, distSqCn, evalPolyDisc, Set.mem_union,
      Set.mem_ofPred_eq, if_neg h10, ev1]
    have : (fun i : Fin m => evalPoly (if (i : ℕ) = 0 then ![(b : ℂ), 0, (b : ℂ) * κ] else 0) 0 - 0)
        = fun i : Fin m => (if (i : ℕ) = 0 then ((b : ℂ) + (b : ℂ) * κ * 0 ^ 2) else 0) - 0 := by
      ext i
      split_ifs
      · rw [ev2]
      · simp [evalPoly]
    rw [this, normSqVec_single hm]
    have hB : Complex.normSq ((b : ℂ) + (b : ℂ) * κ * 0 ^ 2) = A := by
      rw [← hb2]; simp [Complex.normSq_ofReal, pow_two]
    rw [hB]
    simp only [mul_zero, zero_sub, sub_neg_eq_add, zero_add, Complex.normSq_neg, Complex.normSq_ofReal]
    rw [hA]
    push Not
    constructor <;> nlinarith

end OMAH


namespace OMAH

lemma poly4 (A a r u : ℝ) (hA : 0 < A) (ha : 0 < a) (hr : 0 < r) (hra : 8 * r ≤ a)
    (hAr : 24 * a * r ≤ A) (hu0 : 0 ≤ u) (hur : u ≤ r) :
    a * (2 * u ^ 2 - r ^ 2 / 2) * (A - r ^ 2 + 2 * a * u) < A * r * (2 * a * u - r ^ 2) := by
  have hP1 : 2 * a * u - r ^ 2 ≤ 2 * a * r := by nlinarith
  have hP2 : -r ^ 2 ≤ 2 * a * u - r ^ 2 := by nlinarith
  have hQ1 : 2 * u ^ 2 - r ^ 2 / 2 ≤ 3 * r ^ 2 / 2 := by nlinarith
  have hQ2 : -r ^ 2 / 2 ≤ 2 * u ^ 2 - r ^ 2 / 2 := by nlinarith
  have hPQ : (2 * a * u - r ^ 2) * (2 * u ^ 2 - r ^ 2 / 2) ≤ 3 * a * r ^ 3 := by
    rcases le_total 0 (2 * u ^ 2 - r ^ 2 / 2) with hQ | hQ
    · have := mul_le_mul_of_nonneg_right hP1 hQ
      have h2 : 2 * a * r * (2 * u ^ 2 - r ^ 2 / 2) ≤ 2 * a * r * (3 * r ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hQ1 (by positivity)
      nlinarith
    · have := mul_le_mul_of_nonpos_right hP2 hQ
      have h2 : -r ^ 2 * (2 * u ^ 2 - r ^ 2 / 2) ≤ -r ^ 2 * (-r ^ 2 / 2) := by
        apply mul_le_mul_of_nonpos_left hQ2; nlinarith
      have h3 : r ^ 4 ≤ a * r ^ 3 := by
        have : r * r ^ 3 ≤ a * r ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith
      nlinarith
  have hT1 : 0 ≤ A * a * (2 * r * u - 2 * u ^ 2) := by
    apply mul_nonneg (by positivity); nlinarith
  have hT2 : A * r ^ 3 ≤ A * a * r ^ 2 / 8 := by
    have : r ^ 3 ≤ a * r ^ 2 / 8 := by nlinarith [sq_nonneg r]
    nlinarith
  have hT3 : a * (3 * a * r ^ 3) ≤ A * a * r ^ 2 / 8 := by
    have : 24 * a * r * (a * r ^ 2) ≤ A * (a * r ^ 2) :=
      mul_le_mul_of_nonneg_right hAr (by positivity)
    nlinarith
  have hPQa : a * ((2 * a * u - r ^ 2) * (2 * u ^ 2 - r ^ 2 / 2)) ≤ a * (3 * a * r ^ 3) :=
    mul_le_mul_of_nonneg_left hPQ ha.le
  have hpos : 0 < A * a * r ^ 2 := by positivity
  nlinarith

lemma core4 (A a r u : ℝ) (hA : 0 < A) (ha : 0 < a) (hr : 0 < r) (hra : 8 * r ≤ a)
    (hAr : 24 * a * r ≤ A) (hu0 : 0 ≤ u) (hur : u ≤ r) :
    -(1 / 2 : ℝ) * Real.log (A - r ^ 2 + 2 * a * u) <
      (-(1 / 2 : ℝ) * Real.log A - a * r / (4 * A)) - a / (2 * A * r) * (2 * u ^ 2 - r ^ 2) := by
  set Y := A - r ^ 2 + 2 * a * u with hY
  have hYp : 0 < Y := by
    have : r ^ 2 < A := by nlinarith
    nlinarith
  have hlog : Real.log (A / Y) ≤ A / Y - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hA.ne' hYp.ne'] at hlog
  have hp := poly4 A a r u hA ha hr hra hAr hu0 hur
  rw [← hY] at hp
  -- want: 2 δ + 2 λ (2u² - r²) < 1 - A/Y
  have key : a * r / (2 * A) + a / (A * r) * (2 * u ^ 2 - r ^ 2) < 1 - A / Y := by
    have e : a * r / (2 * A) + a / (A * r) * (2 * u ^ 2 - r ^ 2) =
        (a * (2 * u ^ 2 - r ^ 2 / 2)) / (A * r) := by field_simp; ring
    have e2 : 1 - A / Y = (Y - A) / Y := by field_simp
    rw [e, e2, div_lt_div_iff₀ (by positivity) hYp]
    have : Y - A = 2 * a * u - r ^ 2 := by rw [hY]; ring
    rw [this]; linarith
  have e3 : a / (2 * A * r) = (a / (A * r)) / 2 := by rw [div_div]; ring_nf
  have e4 : a * r / (4 * A) = (a * r / (2 * A)) / 2 := by rw [div_div]; ring_nf
  rw [e3, e4]
  nlinarith

lemma part4 : ∀ (a R : ℝ), 0 < a → a < R →
      ∃ (r C lam : ℝ), 0 < r ∧ 0 < lam ∧
        (∀ z₁ : ℂ, Complex.normSq z₁ = r ^ 2 →
          z₁ ∈ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R ∧
          twoBallsPotential (-(a : ℂ)) R (a : ℂ) R z₁ < C - lam * (z₁ ^ 2).re) ∧
        C < twoBallsPotential (-(a : ℂ)) R (a : ℂ) R 0 := by
  intro a R ha haR
  have hR : 0 < R := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = R ^ 2 - a ^ 2 := ⟨_, rfl⟩
  have hAp : 0 < A := by rw [hA]; nlinarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = a * (R - a) / (20 * R) := ⟨_, rfl⟩
  have hRa : 0 < R - a := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrR' : r * (20 * R) = a * (R - a) := by rw [hr]; field_simp
  have hra : 8 * r ≤ a := by nlinarith
  have hrR : 2 * r ≤ R - a := by nlinarith
  have hAr : 24 * a * r ≤ A := by
    have : 24 * a * r * (20 * R) ≤ A * (20 * R) := by
      rw [mul_assoc, hrR', hA]
      have h1 : 24 * a ^ 2 ≤ 20 * R * (R + a) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 hRa.le
      linarith
    exact le_of_mul_le_mul_right this (by positivity)
  refine ⟨r, -(1 / 2 : ℝ) * Real.log A - a * r / (4 * A), a / (2 * A * r), hr0,
    by positivity, ?_, ?_⟩
  · intro z hz
    have hxy : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by rw [← hz, Complex.normSq_apply]; ring
    have hxr : z.re ≤ r := by nlinarith [sq_nonneg z.im]
    have hxr' : -r ≤ z.re := by nlinarith [sq_nonneg z.im]
    have e1 : Complex.normSq (z - -(a : ℂ)) = r ^ 2 + 2 * a * z.re + a ^ 2 := by
      rw [Complex.normSq_apply]; simp; linear_combination hxy
    have e2 : Complex.normSq (z - (a : ℂ)) = r ^ 2 - 2 * a * z.re + a ^ 2 := by
      rw [Complex.normSq_apply]; simp; linear_combination hxy
    have hb : (r + a) ^ 2 < R ^ 2 := by nlinarith
    have h1 : Complex.normSq (z - -(a : ℂ)) < R ^ 2 := by
      rw [e1]; nlinarith [mul_le_mul_of_nonneg_left hxr (by positivity : (0:ℝ) ≤ 2 * a)]
    have h2 : Complex.normSq (z - (a : ℂ)) < R ^ 2 := by
      rw [e2]; nlinarith [mul_le_mul_of_nonneg_left hxr' (by positivity : (0:ℝ) ≤ 2 * a)]
    refine ⟨Or.inl h1, ?_⟩
    have hre : (z ^ 2).re = 2 * z.re ^ 2 - r ^ 2 := by
      rw [pow_two, Complex.mul_re]; linear_combination (-1 : ℝ) * hxy
    rw [hre]
    unfold twoBallsPotential
    rw [if_pos h1, if_pos h2]
    rcases le_total 0 z.re with hx | hx
    · apply lt_of_le_of_lt (min_le_right _ _)
      unfold ballPotential
      have : R ^ 2 - Complex.normSq (z - (a : ℂ)) = A - r ^ 2 + 2 * a * z.re := by
        rw [e2, hA]; ring
      rw [this]
      exact core4 A a r z.re hAp ha hr0 hra hAr hx hxr
    · apply lt_of_le_of_lt (min_le_left _ _)
      unfold ballPotential
      have : R ^ 2 - Complex.normSq (z - -(a : ℂ)) = A - r ^ 2 + 2 * a * (-z.re) := by
        rw [e1, hA]; ring
      rw [this]
      have := core4 A a r (-z.re) hAp ha hr0 hra hAr (by linarith) (by linarith)
      rw [neg_sq] at this
      exact this
  · unfold twoBallsPotential
    have e1 : Complex.normSq (0 - -(a : ℂ)) = a ^ 2 := by simp [Complex.normSq_ofReal, pow_two]
    have e2 : Complex.normSq (0 - (a : ℂ)) = a ^ 2 := by simp [Complex.normSq_ofReal, pow_two]
    have h1 : a ^ 2 < R ^ 2 := by nlinarith
    rw [e1, if_pos h1, e2, if_pos h1]
    unfold ballPotential
    rw [e1, e2, min_self, ← hA]
    have : 0 < a * r / (4 * A) := by positivity
    linarith

end OMAH


namespace OMAH

lemma mono_fwd (α β P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h1 : α ≤ 1) (h2 : β ≤ 1)
    (h3 : α + β ≤ 1) : α * P + β * Q ≤ max Q P := by
  have hM1 : Q ≤ max Q P := le_max_left _ _
  have hM2 : P ≤ max Q P := le_max_right _ _
  rcases le_total 0 α with ha | ha
  · rcases le_total 0 β with hb | hb
    · have := mul_le_mul_of_nonneg_left hM2 ha
      have := mul_le_mul_of_nonneg_left hM1 hb
      have : 0 ≤ max Q P := le_trans hQ hM1
      nlinarith
    · have : β * Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb hQ
      have : α * P ≤ P := by nlinarith
      linarith
  · have : α * P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hP
    have : β * Q ≤ Q := by nlinarith
    linarith

lemma mono_bwd (α β D1 D2 : ℝ) (hD1 : 0 < D1) (hD2 : 0 < D2)
    (h : ∀ p q : ℕ, (p : ℝ) * α * D1 + q * β * D2 ≤ max (q * D2) (p * D1)) :
    α ≤ 1 ∧ β ≤ 1 ∧ α + β ≤ 1 := by
  have h1 : α ≤ 1 := by
    have := h 1 0
    simp at this
    rcases le_total D1 0 with h' | h'
    · linarith
    · rcases this with h'' | h''
      · nlinarith
      · nlinarith
  have h2 : β ≤ 1 := by
    have := h 0 1
    simp at this
    rcases le_total D2 0 with h' | h'
    · linarith
    · rcases this with h'' | h''
      · nlinarith
      · nlinarith
  refine ⟨h1, h2, ?_⟩
  by_contra hc
  push Not at hc
  set γ := α + β - 1 with hγ
  have hγ0 : 0 < γ := by linarith
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  set K := D2 / D1 with hK
  have hK0 : 0 < K := div_pos hD2 hD1
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show (1 - γ) * K < (1 + γ) * K by nlinarith)
  have hx0 : (0 : ℝ) < x := lt_of_le_of_lt (mul_nonneg (by linarith) hK0.le) hx1
  have hxq : (0 : ℚ) < x := by exact_mod_cast hx0
  have hnum : 0 < x.num := Rat.num_pos.mpr hxq
  set p : ℕ := x.num.toNat with hp
  set q : ℕ := x.den with hq
  have hpR : (p : ℝ) = (x.num : ℝ) := by
    rw [hp]; exact_mod_cast Int.toNat_of_nonneg hnum.le
  have hqpos : (0 : ℝ) < q := by rw [hq]; exact_mod_cast x.den_pos
  have hxpq : (x : ℝ) * q = p := by
    rw [hpR, hq, Rat.cast_def]; field_simp
  -- P = p D1, Q = q D2 ; |P - Q| < γ Q
  have hQ : 0 < (q : ℝ) * D2 := by positivity
  have hD2K : D2 = K * D1 := by rw [hK]; field_simp
  have hPQ1 : (p : ℝ) * D1 - q * D2 < γ * (q * D2) := by
    rw [← hxpq, hD2K]
    have := mul_lt_mul_of_pos_right hx2 (by positivity : (0:ℝ) < q * D1)
    nlinarith
  have hPQ2 : -(γ * (q * D2)) < (p : ℝ) * D1 - q * D2 := by
    rw [← hxpq, hD2K]
    have := mul_lt_mul_of_pos_right hx1 (by positivity : (0:ℝ) < q * D1)
    nlinarith
  have hh := h p q
  set P := (p : ℝ) * D1
  set Q := (q : ℝ) * D2
  have e : (p : ℝ) * α * D1 + q * β * D2 = α * P + β * Q := by ring
  rw [e] at hh
  -- α P + β Q - Q = α (P - Q) + γ Q > 0 ; α P + β Q - P = (β - 1 + α ... )
  have c1 : Q < α * P + β * Q := by
    have : α * (P - Q) + γ * Q = α * P + β * Q - Q := by rw [hγ]; ring
    have h3 : -(γ * Q) * α < α * (P - Q) := by nlinarith
    have h4 : -(γ * Q) * α ≥ -(γ * Q) := by nlinarith [mul_pos hγ0 hQ]
    nlinarith
  have c2 : P < α * P + β * Q := by
    have : (1 - α) * (Q - P) + γ * Q = α * P + β * Q - P := by rw [hγ]; ring
    have h1a : 0 ≤ 1 - α := by linarith
    have h3 : (1 - α) * (-(γ * Q)) ≤ (1 - α) * (Q - P) :=
      mul_le_mul_of_nonneg_left (by linarith) h1a
    have h4 : (1 - α) * (-(γ * Q)) > -(γ * Q) := by nlinarith [mul_pos hγ0 hQ]
    nlinarith
  rcases le_total Q P with hm | hm
  · rw [max_eq_right hm] at hh; linarith
  · rw [max_eq_left hm] at hh; linarith

lemma mono_log (ρ σ r₁ s₁ r₂ s₂ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (h1 : 0 < r₁) (h2 : 0 < s₁)
    (h3 : 0 < r₂) (h4 : 0 < s₂) (p q : ℕ) :
    ρ ^ p * σ ^ q ≤ max (r₁ ^ p * s₁ ^ q) (r₂ ^ p * s₂ ^ q) ↔
    p * Real.log ρ + q * Real.log σ ≤
      max (p * Real.log r₁ + q * Real.log s₁) (p * Real.log r₂ + q * Real.log s₂) := by
  have hl : ∀ x y : ℝ, 0 < x → 0 < y → Real.log (x ^ p * y ^ q) = p * Real.log x + q * Real.log y := by
    intro x y hx hy
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rw [← hl ρ σ hρ hσ, ← hl r₁ s₁ h1 h2, ← hl r₂ s₂ h3 h4]
  rcases le_total (r₁ ^ p * s₁ ^ q) (r₂ ^ p * s₂ ^ q) with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log (by positivity) h)]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).symm
  · rw [max_eq_left h, max_eq_left (Real.log_le_log (by positivity) h)]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).symm

lemma hull_iff_real (ρ σ r₁ s₁ r₂ s₂ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (h1 : 0 < r₁) (h12 : r₁ < r₂)
    (h4 : 0 < s₂) (h21 : s₂ < s₁) :
    (ρ ^ 2 ≤ r₂ ^ 2 ∧ σ ^ 2 ≤ s₁ ^ 2 ∧
      Real.log (ρ / r₁) / Real.log (r₂ / r₁) + Real.log (σ / s₂) / Real.log (s₁ / s₂) ≤ 1) ↔
    ∀ p q : ℕ, ρ ^ p * σ ^ q ≤ max (r₁ ^ p * s₁ ^ q) (r₂ ^ p * s₂ ^ q) := by
  have h3 : 0 < r₂ := by linarith
  have h2 : 0 < s₁ := by linarith
  set D1 := Real.log (r₂ / r₁) with hD1
  set D2 := Real.log (s₁ / s₂) with hD2
  have hD1p : 0 < D1 := Real.log_pos ((one_lt_div h1).mpr h12)
  have hD2p : 0 < D2 := Real.log_pos ((one_lt_div h4).mpr h21)
  set α := Real.log (ρ / r₁) / D1 with hα
  set β := Real.log (σ / s₂) / D2 with hβ
  have eα : Real.log ρ = Real.log r₁ + α * D1 := by
    rw [hα, div_mul_cancel₀ _ hD1p.ne', Real.log_div hρ.ne' h1.ne']; ring
  have eβ : Real.log σ = Real.log s₂ + β * D2 := by
    rw [hβ, div_mul_cancel₀ _ hD2p.ne', Real.log_div hσ.ne' h4.ne']; ring
  have eD1 : Real.log r₂ = Real.log r₁ + D1 := by
    rw [hD1, Real.log_div h3.ne' h1.ne']; ring
  have eD2 : Real.log s₁ = Real.log s₂ + D2 := by
    rw [hD2, Real.log_div h2.ne' h4.ne']; ring
  have key : ∀ p q : ℕ, (ρ ^ p * σ ^ q ≤ max (r₁ ^ p * s₁ ^ q) (r₂ ^ p * s₂ ^ q) ↔
      (p : ℝ) * α * D1 + q * β * D2 ≤ max (q * D2) (p * D1)) := by
    intro p q
    rw [mono_log ρ σ r₁ s₁ r₂ s₂ hρ hσ h1 h2 h3 h4, eα, eβ, eD1, eD2]
    have e1 : (p : ℝ) * (Real.log r₁ + α * D1) + q * (Real.log s₂ + β * D2) =
        (p * Real.log r₁ + q * Real.log s₂) + (p * α * D1 + q * β * D2) := by ring
    have e2 : (p : ℝ) * Real.log r₁ + q * (Real.log s₂ + D2) =
        (p * Real.log r₁ + q * Real.log s₂) + q * D2 := by ring
    have e3 : (p : ℝ) * (Real.log r₁ + D1) + q * Real.log s₂ =
        (p * Real.log r₁ + q * Real.log s₂) + p * D1 := by ring
    rw [e1, e2, e3, max_add_add_left]
    exact add_le_add_iff_left _
  have hA1 : ρ ^ 2 ≤ r₂ ^ 2 ↔ α ≤ 1 := by
    rw [pow_le_pow_iff_left₀ hρ.le h3.le two_ne_zero, ← Real.log_le_log_iff hρ h3, eα, eD1]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have hB1 : σ ^ 2 ≤ s₁ ^ 2 ↔ β ≤ 1 := by
    rw [pow_le_pow_iff_left₀ hσ.le h2.le two_ne_zero, ← Real.log_le_log_iff hσ h2, eβ, eD2]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  rw [hA1, hB1]
  constructor
  · rintro ⟨ha, hb, hab⟩ p q
    rw [key]
    have := mono_fwd α β (p * D1) (q * D2) (by positivity) (by positivity) ha hb hab
    have e : (p : ℝ) * α * D1 + q * β * D2 = α * (p * D1) + β * (q * D2) := by ring
    rw [e]; exact this
  · intro h
    exact mono_bwd α β D1 D2 hD1p hD2p (fun p q => (key p q).mp (h p q))

lemma sqrt_normSq_lt {z : ℂ} {r : ℝ} (hr : 0 < r) (h : Complex.normSq z < r ^ 2) :
    Real.sqrt (Complex.normSq z) < r := (Real.sqrt_lt' hr).mpr h

lemma pt_choice (r₁ r₂ : ℝ) (h1 : 0 < r₁) (h12 : r₁ < r₂) :
    ∃ ρ : ℝ, r₁ < ρ ∧ ρ < r₂ ∧ Real.log (ρ / r₁) / Real.log (r₂ / r₁) < 1 / 2 := by
  set t := Real.sqrt (r₂ / r₁) with ht
  have hq : 1 < r₂ / r₁ := (one_lt_div h1).mpr h12
  have ht1 : 1 < t := by rw [ht]; rw [Real.lt_sqrt zero_le_one]; simpa using hq
  have ht2 : t ^ 2 = r₂ / r₁ := Real.sq_sqrt (by linarith)
  refine ⟨r₁ * (1 + t) / 2, by nlinarith, ?_, ?_⟩
  · have : r₂ = r₁ * t ^ 2 := by rw [ht2]; field_simp
    rw [this]; nlinarith
  · have hD : 0 < Real.log (r₂ / r₁) := Real.log_pos hq
    rw [div_lt_iff₀ hD]
    have e : r₁ * (1 + t) / 2 / r₁ = (1 + t) / 2 := by field_simp
    rw [e]
    have : Real.log ((1 + t) / 2) < Real.log t := Real.log_lt_log (by positivity) (by linarith)
    have e2 : Real.log t = Real.log (r₂ / r₁) / 2 := by rw [ht, Real.log_sqrt (by linarith)]
    linarith

lemma part6 : ∀ (r₁ s₁ r₂ s₂ : ℝ), 0 < r₁ → r₁ < r₂ → 0 < s₂ → s₂ < s₁ →
      (∀ z : ℂ × ℂ, z.1 ≠ 0 → z.2 ≠ 0 →
        (brosGlaserClosedLogHull r₁ s₁ r₂ s₂ z ↔ bidiscMonomialHull r₁ s₁ r₂ s₂ z)) ∧
      openBidisc r₁ s₁ ∪ openBidisc r₂ s₂ ⊆ brosGlaserOpenLogHull r₁ s₁ r₂ s₂ ∧
      ∃ z : ℂ × ℂ, z ∈ brosGlaserOpenLogHull r₁ s₁ r₂ s₂ ∧
        z ∉ openBidisc r₁ s₁ ∪ openBidisc r₂ s₂ := by
  intro r₁ s₁ r₂ s₂ h1 h12 h4 h21
  have h3 : 0 < r₂ := by linarith
  have h2 : 0 < s₁ := by linarith
  have hD1p : 0 < Real.log (r₂ / r₁) := Real.log_pos ((one_lt_div h1).mpr h12)
  have hD2p : 0 < Real.log (s₁ / s₂) := Real.log_pos ((one_lt_div h4).mpr h21)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz1 hz2
    unfold brosGlaserClosedLogHull bidiscMonomialHull
    have e1 : Complex.normSq z.1 = Real.sqrt (Complex.normSq z.1) ^ 2 :=
      (Real.sq_sqrt (Complex.normSq_nonneg _)).symm
    have e2 : Complex.normSq z.2 = Real.sqrt (Complex.normSq z.2) ^ 2 :=
      (Real.sq_sqrt (Complex.normSq_nonneg _)).symm
    set ρ := Real.sqrt (Complex.normSq z.1) with hρ
    set σ := Real.sqrt (Complex.normSq z.2) with hσ
    have hρp : 0 < ρ := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hz1)
    have hσp : 0 < σ := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hz2)
    rw [e1, e2]
    exact hull_iff_real ρ σ r₁ s₁ r₂ s₂ hρp hσp h1 h12 h4 h21
  · rintro z (⟨hz1, hz2⟩ | ⟨hz1, hz2⟩)
    · refine ⟨by nlinarith, hz2, ?_⟩
      by_cases ha : z.1 = 0
      · exact Or.inl ha
      by_cases hb : z.2 = 0
      · exact Or.inr (Or.inl hb)
      right; right
      have hρ := sqrt_normSq_lt h1 hz1
      have hσ := sqrt_normSq_lt h2 hz2
      have hρp : 0 < Real.sqrt (Complex.normSq z.1) := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr ha)
      have hσp : 0 < Real.sqrt (Complex.normSq z.2) := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hb)
      have l1 : Real.log (Real.sqrt (Complex.normSq z.1) / r₁) < 0 :=
        Real.log_neg (by positivity) ((div_lt_one h1).mpr hρ)
      have l2 : Real.log (Real.sqrt (Complex.normSq z.2) / s₂) < Real.log (s₁ / s₂) :=
        Real.log_lt_log (by positivity) (div_lt_div_of_pos_right hσ h4)
      have q1 : Real.log (Real.sqrt (Complex.normSq z.1) / r₁) / Real.log (r₂ / r₁) < 0 :=
        div_neg_of_neg_of_pos l1 hD1p
      have q2 : Real.log (Real.sqrt (Complex.normSq z.2) / s₂) / Real.log (s₁ / s₂) < 1 :=
        (div_lt_one hD2p).mpr l2
      linarith
    · refine ⟨hz1, by nlinarith, ?_⟩
      by_cases ha : z.1 = 0
      · exact Or.inl ha
      by_cases hb : z.2 = 0
      · exact Or.inr (Or.inl hb)
      right; right
      have hρ := sqrt_normSq_lt h3 hz1
      have hσ := sqrt_normSq_lt h4 hz2
      have hρp : 0 < Real.sqrt (Complex.normSq z.1) := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr ha)
      have hσp : 0 < Real.sqrt (Complex.normSq z.2) := Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hb)
      have l1 : Real.log (Real.sqrt (Complex.normSq z.2) / s₂) < 0 :=
        Real.log_neg (by positivity) ((div_lt_one h4).mpr hσ)
      have l2 : Real.log (Real.sqrt (Complex.normSq z.1) / r₁) < Real.log (r₂ / r₁) :=
        Real.log_lt_log (by positivity) (div_lt_div_of_pos_right hρ h1)
      have q1 : Real.log (Real.sqrt (Complex.normSq z.2) / s₂) / Real.log (s₁ / s₂) < 0 :=
        div_neg_of_neg_of_pos l1 hD2p
      have q2 : Real.log (Real.sqrt (Complex.normSq z.1) / r₁) / Real.log (r₂ / r₁) < 1 :=
        (div_lt_one hD1p).mpr l2
      linarith
  · obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := pt_choice r₁ r₂ h1 h12
    obtain ⟨σ, hσ1, hσ2, hσ3⟩ := pt_choice s₂ s₁ h4 h21
    have hρp : 0 < ρ := by linarith
    have hσp : 0 < σ := by linarith
    have n1 : Complex.normSq (ρ : ℂ) = ρ ^ 2 := by rw [Complex.normSq_ofReal]; ring
    have n2 : Complex.normSq (σ : ℂ) = σ ^ 2 := by rw [Complex.normSq_ofReal]; ring
    refine ⟨((ρ : ℂ), (σ : ℂ)), ?_, ?_⟩
    · simp only [brosGlaserOpenLogHull, Set.mem_ofPred_eq, n1, n2,
        Real.sqrt_sq hρp.le, Real.sqrt_sq hσp.le]
      refine ⟨by nlinarith, by nlinarith, Or.inr (Or.inr ?_)⟩
      linarith
    · simp only [openBidisc, Set.mem_union, Set.mem_ofPred_eq, n1, n2, not_or, not_and_or, not_lt]
      exact ⟨Or.inl (by nlinarith), Or.inr (by nlinarith)⟩

end OMAH

namespace OMAH

lemma part5 : ∀ (m : ℕ) (a R : ℝ), 0 < a → a < R →
      twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R ⊆ symmetricCapsule m a R ∧
      PolyDiscClosed (symmetricCapsule m a R) ∧
      ∃ q : ℂ,
        (q, fun _ : Fin m => (0 : ℂ)) ∈ symmetricCapsule m a R ∧
        q ∉ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R ∧
        (∀ z ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R, z.1 - q ≠ 0) := by
  intro m a R ha haR
  have hRa : 0 < R - a := by linarith
  refine ⟨?_, convex_polyClosed _ (capsule_convex m a R), ?_⟩
  · rintro z (hz | hz)
    · refine ⟨-a, le_refl _, by linarith, ?_⟩
      have : (((-a : ℝ) : ℂ), fun _ : Fin m => (0 : ℂ)) = (-(a : ℂ), fun _ => 0) := by
        push_cast; rfl
      rw [this]; exact hz
    · exact ⟨a, by linarith, le_refl _, hz⟩
  · obtain ⟨A, hA⟩ : ∃ A : ℝ, A = R ^ 2 - a ^ 2 := ⟨_, rfl⟩
    have hAp : 0 < A := by rw [hA]; nlinarith
    have hb2 : Real.sqrt A ^ 2 = A := Real.sq_sqrt hAp.le
    set q : ℂ := Complex.I * (Real.sqrt A : ℂ) with hq
    have n1 : Complex.normSq (q - -(a : ℂ)) = R ^ 2 := by
      rw [hq, Complex.normSq_apply]; simp; nlinarith
    have n2 : Complex.normSq (q - (a : ℂ)) = R ^ 2 := by
      rw [hq, Complex.normSq_apply]; simp; nlinarith
    refine ⟨q, ⟨0, by linarith, ha.le, ?_⟩, ?_, ?_⟩
    · simp only [distSqCn, normSqVec, sub_zero, Complex.ofReal_zero, Complex.normSq_zero,
        Finset.sum_const_zero, add_zero]
      rw [hq, Complex.normSq_apply]; simp; nlinarith
    · simp only [openDisc, Set.mem_union, Set.mem_ofPred_eq, n1, n2, lt_irrefl, or_self,
        not_false_eq_true]
    · rintro z (hz | hz) he
      · have hz1 : z.1 = q := sub_eq_zero.mp he
        simp only [openBallCn, distSqCn, Set.mem_ofPred_eq] at hz
        have := normSqVec_nonneg (fun i => z.2 i - (fun _ : Fin m => (0 : ℂ)) i)
        rw [hz1, n1] at hz; linarith
      · have hz1 : z.1 = q := sub_eq_zero.mp he
        simp only [openBallCn, distSqCn, Set.mem_ofPred_eq] at hz
        have := normSqVec_nonneg (fun i => z.2 i - (fun _ : Fin m => (0 : ℂ)) i)
        rw [hz1, n2] at hz; linarith

end OMAH

open OMA.S_mo_407342 in
theorem OMA.solution : type_of% @OMA.S_mo_407342.main := by
  exact ⟨OMAH.part1, fun m c R => OMAH.convex_polyClosed _ (OMAH.ball_convex c R),
    OMAH.part3, OMAH.part4, OMAH.part5, OMAH.part6⟩
