import OMAStatements.S_mo_433468
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_433468

lemma normSq_comb {n : ℕ} (A B : ℝ) (u x : Fin n → ℝ) :
    normSq (fun i => A * u i + B * x i) = A^2 * normSq u + 2*A*B * dot x u + B^2 * normSq x := by
  simp only [normSq, dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_comb {n : ℕ} (A B C : ℝ) (u x : Fin n → ℝ) :
    dot (fun i => C * x i) (fun i => A * u i + B * x i) = C * A * dot x u + C * B * normSq x := by
  simp only [normSq, dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_smul_left {n : ℕ} (C : ℝ) (u x : Fin n → ℝ) :
    dot (fun i => C * x i) u = C * dot x u := by
  simp only [dot, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma normSq_smul {n : ℕ} (C : ℝ) (x : Fin n → ℝ) :
    normSq (fun i => C * x i) = C^2 * normSq x := by
  simp only [normSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma dot_self {n : ℕ} (x : Fin n → ℝ) : dot x x = normSq x := by
  simp only [normSq, dot]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma normSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

lemma pars {p q : ℕ} (e : Fin (p + q + 1) → (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ))
    (n1 : Fin (p + 1) → ℝ) (n2 : Fin (q + 1) → ℝ) (hn : normSq n1 + normSq n2 = 1)
    (hen : ∀ k, dot n1 (e k).1 + dot n2 (e k).2 = 0)
    (ho : ∀ k l, dot (e k).1 (e l).1 + dot (e k).2 (e l).2 = if k = l then 1 else 0) :
    (∑ k, normSq (e k).1 = p + 1 - normSq n1) ∧ (∑ k, normSq (e k).2 = q + 1 - normSq n2) ∧
    ∀ a b, ∑ k, (dot (e k).1 a + dot (e k).2 b)^2 =
      normSq a + normSq b - (dot n1 a + dot n2 b)^2 := by
  let M : Matrix (Fin (p+q+1) ⊕ Unit) (Fin (p+1) ⊕ Fin (q+1)) ℝ :=
    Matrix.of (Sum.elim (fun k => Sum.elim (e k).1 (e k).2) (fun _ => Sum.elim n1 n2))
  have h1 : M * M.transpose = 1 := by
    ext k l
    rcases k with k | k <;> rcases l with l | l
    · simpa [M, Matrix.mul_apply, Matrix.one_apply, dot] using ho k l
    · have := hen k
      simp only [dot] at this
      simpa [M, Matrix.mul_apply, Matrix.one_apply, mul_comm] using this
    · have := hen l
      simp only [dot] at this
      simpa [M, Matrix.mul_apply, Matrix.one_apply] using this
    · simpa [M, Matrix.mul_apply, Matrix.one_apply, normSq, pow_two] using hn
  have hcard : Fintype.card (Fin (p+q+1) ⊕ Unit) = Fintype.card (Fin (p+1) ⊕ Fin (q+1)) := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
  have h2 : M.transpose * M = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).mp h1
  have h3 : ∀ a b, ∑ k, (dot (e k).1 a + dot (e k).2 b)^2 =
      normSq a + normSq b - (dot n1 a + dot n2 b)^2 := by
    intro a b
    have h : (M.mulVec (Sum.elim a b)) ⬝ᵥ (M.mulVec (Sum.elim a b))
        = (Sum.elim a b) ⬝ᵥ (Sum.elim a b) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h2,
        Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, M, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton] at h
    simp only [dot, normSq, pow_two]
    linarith
  refine ⟨?_, ?_, h3⟩
  · have hd : ∀ i, ∑ k, (e k).1 i ^ 2 = 1 - n1 i ^ 2 := by
      intro i
      have := h3 (Pi.single i 1) 0
      simpa [dot, normSq, Pi.single_apply] using this
    simp only [normSq]
    rw [Finset.sum_comm]
    simp [hd]
  · have hd : ∀ i, ∑ k, (e k).2 i ^ 2 = 1 - n2 i ^ 2 := by
      intro i
      have := h3 0 (Pi.single i 1)
      simpa [dot, normSq, Pi.single_apply] using this
    simp only [normSq]
    rw [Finset.sum_comm]
    simp [hd]

lemma facts {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (x : Fin (p + 1) → ℝ) (y : Fin (q + 1) → ℝ)
    (h : inLawson x y) : ∃ t : ℝ, 0 < t ∧ normSq x = p * t ∧ normSq y = q * t := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨h1, h2⟩ := h
  have hx := normSq_nonneg x
  have hy := normSq_nonneg y
  refine ⟨normSq x / p, ?_, by field_simp, by field_simp; linarith⟩
  apply div_pos _ hp'
  rcases hx.lt_or_eq with h | h
  · exact h
  · rw [← h] at h1 h2
    have : normSq y = 0 := by
      have : (p:ℝ) * normSq y = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    linarith

lemma part1 (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
      (x : Fin (p + 1) → ℝ) (y : Fin (q + 1) → ℝ) (hxy : inLawson x y) :
        let ν := lawsonNormal x y
        let r := Real.sqrt (normSq x + normSq y)
        let g := lawsonDen x y
        normSq ν.1 + normSq ν.2 = 1 ∧
        g = Real.sqrt ((p : ℝ) * (q : ℝ)) * r ∧
        ((∑ i : Fin (p + 1), (lawsonDNormal x (Pi.single i 1) y 0).1 i) +
         (∑ j : Fin (q + 1), (lawsonDNormal x 0 y (Pi.single j 1)).2 j) = 0) ∧
        lawsonDNormal x x y y = (0, 0) ∧
        (∀ u : Fin (p + 1) → ℝ, dot x u = 0 →
          lawsonDNormal x u y 0 = (fun i => Real.sqrt ((q : ℝ) / (p : ℝ)) / r * u i, 0)) ∧
        (∀ w : Fin (q + 1) → ℝ, dot y w = 0 →
          lawsonDNormal x 0 y w = (0, fun j => -Real.sqrt ((p : ℝ) / (q : ℝ)) / r * w j)) ∧
        (∀ u w, isTangentLawson x u y w →
          dot ν.1 (lawsonDNormal x u y w).1 + dot ν.2 (lawsonDNormal x u y w).2 = 0) ∧
        (∀ e : Fin (p + q + 1) → (Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ),
          isOrthonormalTangent x y e →
            ∑ k : Fin (p + q + 1),
              (normSq (lawsonDNormal x (e k).1 y (e k).2).1 +
               normSq (lawsonDNormal x (e k).1 y (e k).2).2) = ((p : ℝ) + (q : ℝ)) / r ^ 2) := by
  obtain ⟨t, ht, hX, hY⟩ := facts hp hq x y hxy
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  intro ν r g
  have hg2 : g^2 = p*q*(p+q)*t := by
    simp only [g, lawsonDen]
    rw [Real.sq_sqrt (by rw [hX, hY]; positivity), hX, hY]; ring
  have hg : 0 < g := by
    simp only [g, lawsonDen]
    rw [hX, hY]; positivity
  have hr2 : r^2 = (p+q)*t := by
    simp only [r]
    rw [Real.sq_sqrt (by rw [hX, hY]; positivity), hX, hY]; ring
  have hr : 0 < r := by
    simp only [r]
    rw [hX, hY]; positivity
  have hgr : g = Real.sqrt ((p : ℝ) * (q : ℝ)) * r := by
    rw [← Real.sqrt_sq hg.le, ← Real.sqrt_sq hr.le, ← Real.sqrt_mul (by positivity), hg2, hr2]
    congr 1; ring
  have hqg : (q:ℝ) / g = Real.sqrt ((q : ℝ) / (p : ℝ)) / r := by
    rw [div_eq_div_iff hg.ne' hr.ne', hgr, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [show (q:ℝ)/p*(p*q) = q^2 by field_simp, Real.sqrt_sq hq'.le]
  have hpg : (p:ℝ) / g = Real.sqrt ((p : ℝ) / (q : ℝ)) / r := by
    rw [div_eq_div_iff hg.ne' hr.ne', hgr, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
    congr 1
    rw [show (p:ℝ)/q*(p*q) = p^2 by field_simp, Real.sqrt_sq hp'.le]
  have hν1 : ν.1 = fun i => (q/g) * x i := by
    funext i; simp only [ν, lawsonNormal, g]; ring
  have hν2 : ν.2 = fun i => (-p/g) * y i := by
    funext i; simp only [ν, lawsonNormal, g]; ring
  have hn1 : normSq ν.1 = q/(p+q) := by
    rw [hν1, normSq_smul, hX, div_pow, hg2]; field_simp
  have hn2 : normSq ν.2 = p/(p+q) := by
    rw [hν2, normSq_smul, hY, div_pow, hg2]; field_simp
  have hn : normSq ν.1 + normSq ν.2 = 1 := by
    rw [hn1, hn2]; field_simp; ring
  -- derivative at tangent vectors
  have hD : ∀ u w, isTangentLawson x u y w →
      lawsonDNormal x u y w =
        (fun i => (q/g) * u i + (-(q/g) * (dot x u / (p*t))) * x i,
         fun j => (-p/g) * w j + ((p/g) * (dot x u / (p*t))) * y j) := by
    intro u w h
    have h' : dot y w = q * dot x u / p := by
      unfold isTangentLawson at h; field_simp; linarith
    have hk : ((q : ℝ) ^ 2 * dot x u + (p : ℝ) ^ 2 * dot y w) / g ^ 3
        = (1/g) * (dot x u / (p*t)) := by
      rw [show g^3 = g^2*g by ring, hg2, h']; field_simp; ring
    change ((fun i => (q : ℝ) * u i / g - (q : ℝ) * x i * (((q : ℝ) ^ 2 * dot x u + (p : ℝ) ^ 2 * dot y w) / g ^ 3)), (fun j => -(p : ℝ) * w j / g + (p : ℝ) * y j * (((q : ℝ) ^ 2 * dot x u + (p : ℝ) ^ 2 * dot y w) / g ^ 3))) = _
    rw [hk]
    refine Prod.ext ?_ ?_
    · funext i; simp only []; ring
    · funext i; simp only []; ring
  refine ⟨hn, hgr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : ∀ i, (lawsonDNormal x (Pi.single i 1) y 0).1 i = q/g - q^3/g^3 * x i^2 := by
      intro i
      simp only [lawsonDNormal, dot, g]
      simp [Pi.single_apply]; ring
    have e2 : ∀ i, (lawsonDNormal x 0 y (Pi.single i 1)).2 i = -p/g + p^3/g^3 * y i^2 := by
      intro i
      simp only [lawsonDNormal, dot, g]
      simp [Pi.single_apply]; ring
    simp only [e1, e2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    change _ - _ * normSq x + (_ + _ * normSq y) = 0
    rw [hX, hY, show g^3 = g^2*g by ring, hg2]
    simp
    field_simp
    ring
  · rw [hD x y (by unfold isTangentLawson; rw [dot_self, dot_self, hX, hY]; ring), dot_self, hX]
    refine Prod.ext ?_ ?_
    · funext i; simp only [Pi.zero_apply]; field_simp; ring
    · funext i; simp only [Pi.zero_apply]; field_simp; ring
  · intro u hu
    rw [hD u 0 (by unfold isTangentLawson; rw [hu]; simp [dot]), hu, hqg]
    refine Prod.ext ?_ ?_
    · funext i; simp
    · funext i; simp
  · intro w hw
    have h0 : dot x 0 = 0 := by simp [dot]
    rw [hD 0 w (by unfold isTangentLawson; rw [hw, h0]; simp), h0, neg_div, hpg]
    refine Prod.ext ?_ ?_
    · funext i; simp
    · funext i; simp only [zero_div, mul_zero, zero_mul, add_zero]; ring
  · intro u w h
    have h' : dot y w = q * dot x u / p := by
      unfold isTangentLawson at h; field_simp; linarith
    rw [hD u w h, hν1, hν2]
    simp only [dot_comb]
    rw [hX, hY, h']
    field_simp
    ring
  · intro e he
    have hen : ∀ k, dot ν.1 (e k).1 + dot ν.2 (e k).2 = 0 := by
      intro k
      have := he.1 k
      unfold isTangentLawson at this
      rw [hν1, hν2, dot_smul_left, dot_smul_left]
      field_simp
      linarith
    obtain ⟨s1, s2, s3⟩ := pars e ν.1 ν.2 hn hen he.2
    have s3 := s3 x y
    have hz : dot ν.1 x + dot ν.2 y = 0 := by
      rw [hν1, hν2, dot_smul_left, dot_smul_left, dot_self, dot_self, hX, hY]; ring
    rw [hz, hX, hY] at s3
    rw [hn1] at s1
    rw [hn2] at s2
    have key : ∀ k, normSq (lawsonDNormal x (e k).1 y (e k).2).1 +
               normSq (lawsonDNormal x (e k).1 y (e k).2).2
        = q^2/g^2 * normSq (e k).1 + p^2/g^2 * normSq (e k).2
          - p*q/((p+q)*t)/g^2 * (dot (e k).1 x + dot (e k).2 y)^2 := by
      intro k
      have h := he.1 k
      have h' : dot y (e k).2 = q * dot x (e k).1 / p := by
        unfold isTangentLawson at h; field_simp; linarith
      have c1 : dot (e k).1 x = dot x (e k).1 := by simp [dot, mul_comm]
      have c2 : dot (e k).2 y = dot y (e k).2 := by simp [dot, mul_comm]
      rw [hD _ _ h]
      simp only [normSq_comb]
      rw [c1, c2, h', hX, hY]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun k _ => key k, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, s1, s2, s3, hr2, hg2]
    field_simp
    ring

lemma hardy (m : ℕ) (hm : 6 ≤ m) (a b : ℝ) (φ : ℝ → ℝ) (ha : 0 < a) (hab : a < b)
    (hφ : ContDiff ℝ 1 φ) (h0 : φ a = 0) (h1 : φ b = 0) :
    0 ≤ ∫ r in a..b, ((deriv φ r) ^ 2 - (m : ℝ) / r ^ 2 * (φ r) ^ 2) * r ^ m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have hn : (4:ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hd : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hc := hφ.continuous
  let F : ℝ → ℝ := fun r => 2 * (((n+1 : ℕ):ℝ) * r^n * φ r^2 + r^(n+1) * (2 * φ r * deriv φ r))
  have hF : Continuous F := by simp only [F]; fun_prop
  have hI : ∫ r in a..b, F r = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => 2 * (r^(n+1) * φ r^2))
      _ (hF.intervalIntegrable _ _)]
    · simp [h0, h1]
    · intro r _
      have e1 := (hφ.differentiable (by norm_num) r).hasDerivAt
      have := ((hasDerivAt_pow (n+1) r).mul (e1.pow 2)).const_mul 2
      refine this.congr_deriv ?_
      simp [F]
  have hle : ∫ r in a..b, (-F r) ≤
      ∫ r in a..b, ((deriv φ r) ^ 2 - ((n+2 : ℕ) : ℝ) / r ^ 2 * (φ r) ^ 2) * r ^ (n+2) := by
    apply intervalIntegral.integral_mono_on hab.le (hF.neg.intervalIntegrable _ _)
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hab.le]
      have : ∀ r ∈ Set.Icc a b, r^2 ≠ 0 := fun r hr =>
        pow_ne_zero _ (lt_of_lt_of_le ha hr.1).ne'
      fun_prop (disch := assumption)
    · intro r hr
      have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
      have : ((deriv φ r) ^ 2 - ((n+2 : ℕ) : ℝ) / r ^ 2 * (φ r) ^ 2) * r ^ (n+2) - (-F r)
        = r^n * ((r * deriv φ r + 2 * φ r)^2 + (n - 4) * φ r^2) := by
        simp only [F]; push_cast; field_simp; ring
      have h2 : 0 ≤ r^n * ((r * deriv φ r + 2 * φ r)^2 + (n - 4) * φ r^2) := by
        have : (0:ℝ) ≤ n - 4 := by linarith
        positivity
      change -F r ≤ _
      linarith
  rw [intervalIntegral.integral_neg, hI] at hle
  simpa using hle

lemma lin (r u ur uz urr urz uzz : ℝ) (hr : 0 < r) :
       HasDerivAt
         (fun ε : ℝ => cylEL r (ε * u) (ε * ur) (ε * uz) (ε * urr) (ε * urz) (ε * uzz))
         (r ^ 6 * (urr + 6 / r * ur + uzz + 6 / r ^ 2 * u)) 0 := by
  let W : ℝ → ℝ := fun ε => Real.sqrt (1 + (ε*ur) ^ 2 + (ε*uz) ^ 2)
  have hW : Continuous W := by simp only [W]; fun_prop
  have hW0 : ∀ ε, W ε ≠ 0 := fun ε => (Real.sqrt_pos.mpr (by positivity)).ne'
  let F : ℝ → ℝ := fun ε =>
    6 * (r^2-(ε*u)^2) ^ 2 * (r * ur - ε * u * (ε * ur ^ 2 + ε * uz ^ 2)) / W ε +
    (r^2-(ε*u)^2) ^ 3 * ((urr + uzz) * W ε ^ 2 - ε^2 * (ur ^ 2 * urr + 2 * ur * uz * urz + uz ^ 2 * uzz)) / W ε ^ 3 +
    6 * (r^2-(ε*u)^2) ^ 2 * u * W ε
  have hF : Continuous F := by
    simp only [F]
    fun_prop (disch := intro ε; first | exact hW0 ε | exact pow_ne_zero _ (hW0 ε))
  have hE : (fun ε : ℝ => cylEL r (ε * u) (ε * ur) (ε * uz) (ε * urr) (ε * urz) (ε * uzz))
      = fun ε => ε * F ε := by
    funext ε
    simp only [cylEL, F]
    change _ / W ε + _ * (_ * W ε ^ 2 - _) / W ε ^ 3 + _ * W ε = _
    ring
  have hF0 : F 0 = r ^ 6 * (urr + 6 / r * ur + uzz + 6 / r ^ 2 * u) := by
    simp [F, W]; field_simp; ring
  rw [hE, ← hF0, hasDerivAt_iff_tendsto_slope_zero]
  have := (hF.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have : ε ≠ 0 := hε
  simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]; field_simp

lemma dz (k : ℤ) (c r : ℝ) :
    deriv (fun t : ℝ => c * t ^ k) r = c * (k * r ^ (k-1)) := by
  simp

lemma ddz (k : ℤ) (c r : ℝ) :
    deriv (fun s => deriv (fun t : ℝ => c * t ^ k) s) r
      = c * (k * ((k-1 : ℤ) * r ^ (k-1-1))) := by
  have : (fun s => deriv (fun t : ℝ => c * t ^ k) s) = fun s => (c * k) * s^(k-1) := by
    funext s; rw [dz]; ring
  rw [this, dz]; ring

end OMA_Helpers

open OMA_Helpers OMA.S_mo_433468 in
theorem OMA.solution : type_of% @OMA.S_mo_433468.main := by
  refine ⟨part1, ?_, hardy, ?_, ?_, ?_, lin⟩
  · intro p q hp hq
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    constructor
    · intro h
      by_contra hc
      have : (p:ℝ) + q ≤ 5 := by exact_mod_cast (by omega : p + q ≤ 5)
      nlinarith
    · intro h
      have : (6:ℝ) ≤ p + q := by exact_mod_cast h
      nlinarith
  · intro x y h
    obtain ⟨h1, -, h3, -, -, -, -, h8⟩ := part1 3 3 (by norm_num) (by norm_num) x y h
    refine ⟨by simpa using h1, by simpa using h3, ?_⟩
    intro e he
    have := h8 e he
    refine this.trans ?_
    norm_num
  · refine Set.infinite_of_injective_forall_mem (f := fun z : ℝ => ((0 : Fin 4 → ℝ), (0 : Fin 4 → ℝ), z)) ?_ ?_
    · intro a b h
      simpa using h
    · intro z
      simp
  · intro r z hr
    have a1 := dz (-2) 1 r
    have a2 := ddz (-2) 1 r
    have b1 := dz (-3) 1 r
    have b2 := ddz (-3) 1 r
    have c1 := dz (-2) z r
    have c2 := ddz (-2) z r
    have d1 := dz (-3) z r
    have d2 := ddz (-3) z r
    simp only [one_mul] at a1 a2 b1 b2
    have p2 : r ^ (-2:ℤ) = 1/r^2 := by rw [zpow_neg, one_div]; norm_cast
    have p3 : r ^ (-3:ℤ) = 1/r^3 := by rw [zpow_neg, one_div]; norm_cast
    have p4 : r ^ (-4:ℤ) = 1/r^4 := by rw [zpow_neg, one_div]; norm_cast
    have p5 : r ^ (-5:ℤ) = 1/r^5 := by rw [zpow_neg, one_div]; norm_cast
    have l1 : ∀ c : ℝ, deriv (fun s : ℝ => deriv (fun t : ℝ => t * c) s) z = 0 := by
      intro c; simp
    intro L
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [L]
      rw [a1, a2]
      norm_num [p2, p3, p4, p5]
      field_simp
      try ring
    · simp only [L]
      rw [b1, b2]
      norm_num [p2, p3, p4, p5]
      field_simp
      try ring
    · simp only [L]
      rw [c1, c2, l1]
      norm_num [p2, p3, p4, p5]
      field_simp
      try ring
    · simp only [L]
      rw [d1, d2, l1]
      norm_num [p2, p3, p4, p5]
      field_simp
      try ring
