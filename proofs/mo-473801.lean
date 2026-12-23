import OMAStatements.S_mo_473801

open OMA.S_mo_473801
open scoped InnerProductSpace ComplexConjugate LinearAlgebra.Projectivization

namespace Wig

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma inner_onb_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (B : OrthonormalBasis ι ℂ V)
    (c : ι → ℂ) (l : ι) : ⟪B l, ∑ j, c j • B j⟫_ℂ = c l := by
  rw [inner_sum]
  simp [inner_smul_right, B.inner_eq_ite]

lemma inner_eq_sum_coord {ι : Type*} [Fintype ι] (B : OrthonormalBasis ι ℂ V) (u v : V) :
    ⟪u, v⟫_ℂ = ∑ j, conj ⟪B j, u⟫_ℂ * ⟪B j, v⟫_ℂ := by
  rw [← B.sum_inner_mul_inner u v]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_conj_symm]

lemma normSq_eq_of_norm_eq {z w : ℂ} (h : ‖z‖ = ‖w‖) : Complex.normSq z = Complex.normSq w := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]

/-- The semilinear isometry `x ↦ ∑ σ ⟪b l, x⟫ • B l`. -/
noncomputable def mkT (σ : ℂ →+* ℂ) [RingHomIsometric σ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b B : OrthonormalBasis ι ℂ V) : V →ₛₗᵢ[σ] V where
  toFun x := ∑ l, σ ⟪b l, x⟫_ℂ • B l
  map_add' x y := by
    simp only [inner_add_right, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [inner_smul_right, map_mul, mul_smul, Finset.smul_sum]
  norm_map' x := by
    show ‖∑ l, σ ⟪b l, x⟫_ℂ • B l‖ = ‖x‖
    have h1 := B.sum_sq_norm_inner_right (∑ l, σ ⟪b l, x⟫_ℂ • B l)
    have h2 := b.sum_sq_norm_inner_right x
    simp only [inner_onb_sum, RingHomIsometric.norm_map] at h1
    rw [h2] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1.symm

lemma mkT_apply (σ : ℂ →+* ℂ) [RingHomIsometric σ] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b B : OrthonormalBasis ι ℂ V) (x : V) : mkT σ b B x = ∑ l, σ ⟪b l, x⟫_ℂ • B l := rfl

section Core

variable {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℂ V) (g : V → V)

lemma g_norm (hg : ∀ x y, ‖⟪g x, g y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (x : V) : ‖g x‖ = ‖x‖ := by
  have h := hg x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖g x‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa [norm_pow] using h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

lemma inner_b_pair (j k : Fin (n + 1)) :
    ⟪b j, b 0 + b k⟫_ℂ = (if j = 0 then 1 else 0) + (if j = k then 1 else 0) := by
  rw [inner_add_right, b.inner_eq_ite, b.inner_eq_ite]

/-- `c0 k = ⟪g b₀, g (b₀ + b_k)⟫`. -/
noncomputable def c0 (k : Fin (n + 1)) : ℂ := ⟪g (b 0), g (b 0 + b k)⟫_ℂ

/-- `ck k = ⟪g b_k, g (b₀ + b_k)⟫`. -/
noncomputable def ck (k : Fin (n + 1)) : ℂ := ⟪g (b k), g (b 0 + b k)⟫_ℂ

/-- the phase correction -/
noncomputable def ph (k : Fin (n + 1)) : ℂ := conj (c0 b g k / ck b g k)

/-- the rephased image basis -/
noncomputable def Bv (k : Fin (n + 1)) : V := ph b g k • g (b k)

lemma sum_two (F : Fin (n + 1) → ℂ) (a c : Fin (n + 1)) (hac : a ≠ c)
    (h : ∀ l, l ≠ a → l ≠ c → F l = 0) : ∑ l, F l = F a + F c := by
  rw [Finset.sum_eq_add a c hac (fun l _ hl => h l hl.1 hl.2)
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]

lemma sum_three (F : Fin (n + 1) → ℂ) (a c d : Fin (n + 1)) (hac : a ≠ c) (had : a ≠ d)
    (hcd : c ≠ d) (h : ∀ l, l ≠ a → l ≠ c → l ≠ d → F l = 0) :
    ∑ l, F l = F a + F c + F d := by
  rw [← Finset.sum_subset (Finset.subset_univ {a, c, d}) (fun l _ hl => ?_)]
  · rw [Finset.sum_insert (by simp [hac, had]), Finset.sum_pair hcd, add_assoc]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact h l hl.1 hl.2.1 hl.2.2

lemma inner_b_pairI (j k : Fin (n + 1)) :
    ⟪b j, b 0 + Complex.I • b k⟫_ℂ =
      (if j = 0 then 1 else 0) + Complex.I * (if j = k then 1 else 0) := by
  rw [inner_add_right, inner_smul_right, b.inner_eq_ite, b.inner_eq_ite]

variable (hg : ∀ x y, ‖⟪g x, g y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖)
include hg

lemma norm_c0 (k : Fin (n + 1)) : ‖c0 b g k‖ = if k = 0 then 2 else 1 := by
  unfold c0
  rw [hg, inner_b_pair]
  by_cases hk : k = 0
  · subst hk; norm_num
  · rw [if_neg hk, if_pos rfl, if_neg (Ne.symm hk)]; norm_num

lemma norm_ck (k : Fin (n + 1)) : ‖ck b g k‖ = if k = 0 then 2 else 1 := by
  unfold ck
  rw [hg, inner_b_pair]
  by_cases hk : k = 0
  · subst hk; norm_num
  · rw [if_neg hk, if_neg hk, if_pos rfl]; norm_num

lemma ck_ne_zero (k : Fin (n + 1)) : ck b g k ≠ 0 := by
  intro h
  have := norm_ck b g hg k
  rw [h, norm_zero] at this
  split_ifs at this <;> norm_num at this

lemma norm_ph (k : Fin (n + 1)) : ‖ph b g k‖ = 1 := by
  unfold ph
  rw [Complex.norm_conj, norm_div, norm_c0 b g hg, norm_ck b g hg]
  split_ifs <;> norm_num

lemma ph_zero : ph b g 0 = 1 := by
  unfold ph
  have h : c0 b g 0 = ck b g 0 := rfl
  rw [h, div_self (ck_ne_zero b g hg 0), map_one]

lemma Bv_zero : Bv b g 0 = g (b 0) := by
  unfold Bv
  rw [ph_zero b g hg, one_smul]

lemma Bv_orth : Orthonormal ℂ (Bv b g) := by
  refine ⟨fun k => ?_, fun i j hij => ?_⟩
  · unfold Bv
    rw [norm_smul, norm_ph b g hg, g_norm g hg, b.norm_eq_one, one_mul]
  · unfold Bv
    dsimp only
    rw [inner_smul_left, inner_smul_right]
    have h : ⟪g (b i), g (b j)⟫_ℂ = 0 := by
      rw [← norm_eq_zero, hg, b.inner_eq_zero hij, norm_zero]
    rw [h, mul_zero, mul_zero]

/-- the orthonormal basis built from the rephased images -/
noncomputable def Bo : OrthonormalBasis (Fin (n + 1)) ℂ V :=
  (basisOfOrthonormalOfCardEqFinrank (Bv_orth b g hg)
    (Module.finrank_eq_card_basis b.toBasis).symm).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact Bv_orth b g hg)

lemma Bo_apply (k : Fin (n + 1)) : Bo b g hg k = Bv b g k := by
  unfold Bo
  rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

lemma norm_Bo_inner (k : Fin (n + 1)) (x : V) : ‖⟪Bo b g hg k, g x⟫_ℂ‖ = ‖⟪b k, x⟫_ℂ‖ := by
  rw [Bo_apply, Bv, inner_smul_left, norm_mul, Complex.norm_conj, norm_ph b g hg, one_mul, hg]

lemma Bo_inner_eq_zero (j : Fin (n + 1)) (x : V) (h : ⟪b j, x⟫_ℂ = 0) :
    ⟪Bo b g hg j, g x⟫_ℂ = 0 := by
  rw [← norm_eq_zero, norm_Bo_inner b g hg, h, norm_zero]

lemma inner_Bo_pair (k j : Fin (n + 1)) (hk : k ≠ 0) :
    ⟪Bo b g hg j, g (b 0 + b k)⟫_ℂ = if j = 0 ∨ j = k then c0 b g k else 0 := by
  by_cases hj0 : j = 0
  · subst hj0
    rw [if_pos (Or.inl rfl), Bo_apply, Bv_zero b g hg]
    rfl
  · by_cases hjk : j = k
    · subst hjk
      rw [if_pos (Or.inr rfl), Bo_apply]
      unfold Bv ph
      rw [inner_smul_left, Complex.conj_conj]
      show c0 b g j / ck b g j * ck b g j = c0 b g j
      rw [div_mul_cancel₀ _ (ck_ne_zero b g hg j)]
    · rw [if_neg (by rintro (h | h) <;> contradiction)]
      apply Bo_inner_eq_zero b g hg
      rw [inner_b_pair, if_neg hj0, if_neg hjk, add_zero]

lemma inner_ghk (k : Fin (n + 1)) (hk : k ≠ 0) (x : V) :
    ⟪g (b 0 + b k), g x⟫_ℂ =
      conj (c0 b g k) * (⟪Bo b g hg 0, g x⟫_ℂ + ⟪Bo b g hg k, g x⟫_ℂ) := by
  rw [inner_eq_sum_coord (Bo b g hg), sum_two _ 0 k (Ne.symm hk)]
  · rw [inner_Bo_pair b g hg k 0 hk, inner_Bo_pair b g hg k k hk, if_pos (Or.inl rfl),
      if_pos (Or.inr rfl)]
    ring
  · intro l hl0 hlk
    rw [inner_Bo_pair b g hg k l hk, if_neg (by rintro (h | h) <;> contradiction), map_zero,
      zero_mul]

lemma lemB (k : Fin (n + 1)) (hk : k ≠ 0) (x : V) :
    (conj ⟪Bo b g hg 0, g x⟫_ℂ * ⟪Bo b g hg k, g x⟫_ℂ).re =
      (conj ⟪b 0, x⟫_ℂ * ⟪b k, x⟫_ℂ).re := by
  have h0 := normSq_eq_of_norm_eq (norm_Bo_inner b g hg 0 x)
  have hk' := normSq_eq_of_norm_eq (norm_Bo_inner b g hg k x)
  have hs : ‖⟪Bo b g hg 0, g x⟫_ℂ + ⟪Bo b g hg k, g x⟫_ℂ‖ = ‖⟪b 0, x⟫_ℂ + ⟪b k, x⟫_ℂ‖ := by
    have := hg (b 0 + b k) x
    rw [inner_ghk b g hg k hk x, inner_add_left, norm_mul, Complex.norm_conj, norm_c0 b g hg,
      if_neg hk, one_mul] at this
    exact this
  have hs2 := normSq_eq_of_norm_eq hs
  rw [Complex.normSq_add, Complex.normSq_add, h0, hk'] at hs2
  have e1 : ∀ z w : ℂ, (conj z * w).re = (z * conj w).re := by
    intro z w; simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [e1, e1]
  linarith

/-- the sign attached to the index `k` -/
noncomputable def mu (k : Fin (n + 1)) : ℂ :=
  conj ⟪Bo b g hg 0, g (b 0 + Complex.I • b k)⟫_ℂ * ⟪Bo b g hg k, g (b 0 + Complex.I • b k)⟫_ℂ

lemma inner_gh'k (k : Fin (n + 1)) (hk : k ≠ 0) (x : V) :
    ⟪g (b 0 + Complex.I • b k), g x⟫_ℂ =
      conj ⟪Bo b g hg 0, g (b 0 + Complex.I • b k)⟫_ℂ * ⟪Bo b g hg 0, g x⟫_ℂ +
      conj ⟪Bo b g hg k, g (b 0 + Complex.I • b k)⟫_ℂ * ⟪Bo b g hg k, g x⟫_ℂ := by
  rw [inner_eq_sum_coord (Bo b g hg), sum_two _ 0 k (Ne.symm hk)]
  intro l hl0 hlk
  rw [Bo_inner_eq_zero b g hg l _ (by rw [inner_b_pairI, if_neg hl0, if_neg hlk]; simp),
    map_zero, zero_mul]

lemma mu_re (k : Fin (n + 1)) (hk : k ≠ 0) : (mu b g hg k).re = 0 := by
  unfold mu
  rw [lemB b g hg k hk, inner_b_pairI, inner_b_pairI, if_pos rfl, if_neg hk, if_neg (Ne.symm hk),
    if_pos rfl]
  simp

lemma mu_normSq (k : Fin (n + 1)) (hk : k ≠ 0) : Complex.normSq (mu b g hg k) = 1 := by
  unfold mu
  rw [Complex.normSq_mul, Complex.normSq_conj,
    normSq_eq_of_norm_eq (norm_Bo_inner b g hg 0 _), normSq_eq_of_norm_eq (norm_Bo_inner b g hg k _),
    inner_b_pairI, inner_b_pairI, if_pos rfl, if_neg hk, if_neg (Ne.symm hk), if_pos rfl]
  simp

lemma mu_im_sq (k : Fin (n + 1)) (hk : k ≠ 0) : (mu b g hg k).im ^ 2 = 1 := by
  have h1 := mu_normSq b g hg k hk
  rw [Complex.normSq_apply, mu_re b g hg k hk] at h1
  nlinarith

lemma lemC (k : Fin (n + 1)) (hk : k ≠ 0) (x : V) :
    (conj ⟪Bo b g hg 0, g x⟫_ℂ * ⟪Bo b g hg k, g x⟫_ℂ).im =
      (mu b g hg k).im * (conj ⟪b 0, x⟫_ℂ * ⟪b k, x⟫_ℂ).im := by
  set E0 := ⟪Bo b g hg 0, g (b 0 + Complex.I • b k)⟫_ℂ with hE0
  set Ek := ⟪Bo b g hg k, g (b 0 + Complex.I • b k)⟫_ℂ with hEk
  set D0 := ⟪Bo b g hg 0, g x⟫_ℂ with hD0
  set Dk := ⟪Bo b g hg k, g x⟫_ℂ with hDk
  set A0 := ⟪b 0, x⟫_ℂ with hA0
  set Ak := ⟪b k, x⟫_ℂ with hAk
  have hmu : mu b g hg k = conj E0 * Ek := rfl
  have nE0 : Complex.normSq E0 = 1 := by
    rw [hE0, normSq_eq_of_norm_eq (norm_Bo_inner b g hg 0 _), inner_b_pairI, if_pos rfl,
      if_neg (Ne.symm hk)]
    simp
  have nEk : Complex.normSq Ek = 1 := by
    rw [hEk, normSq_eq_of_norm_eq (norm_Bo_inner b g hg k _), inner_b_pairI, if_neg hk,
      if_pos rfl]
    simp
  have nD0 : Complex.normSq D0 = Complex.normSq A0 := normSq_eq_of_norm_eq (norm_Bo_inner b g hg 0 x)
  have nDk : Complex.normSq Dk = Complex.normSq Ak := normSq_eq_of_norm_eq (norm_Bo_inner b g hg k x)
  have hs : ‖conj E0 * D0 + conj Ek * Dk‖ = ‖A0 + -(Complex.I * Ak)‖ := by
    have := hg (b 0 + Complex.I • b k) x
    rw [inner_gh'k b g hg k hk x, inner_add_left, inner_smul_left, Complex.conj_I] at this
    rw [this]
    congr 1
    ring
  have hs2 := normSq_eq_of_norm_eq hs
  rw [Complex.normSq_add, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_conj, Complex.normSq_conj, nE0, nEk, Complex.normSq_neg, Complex.normSq_mul,
    Complex.normSq_I, nD0, nDk] at hs2
  have c1 : conj E0 * D0 * conj (conj Ek * Dk) = (conj E0 * Ek) * (D0 * conj Dk) := by
    simp only [map_mul, Complex.conj_conj]; ring
  have c2 : A0 * conj (-(Complex.I * Ak)) = Complex.I * (A0 * conj Ak) := by
    simp only [map_neg, map_mul, Complex.conj_I]; ring
  rw [c1, c2, ← hmu] at hs2
  have key : (mu b g hg k * (D0 * conj Dk)).re = (Complex.I * (A0 * conj Ak)).re := by linarith
  have e3 : (mu b g hg k * (D0 * conj Dk)).re = -(mu b g hg k).im * (D0 * conj Dk).im := by
    rw [Complex.mul_re, mu_re b g hg k hk]; ring
  have e4 : (Complex.I * (A0 * conj Ak)).re = -(A0 * conj Ak).im := by
    rw [Complex.mul_re, Complex.I_re, Complex.I_im]; ring
  rw [e3, e4] at key
  have hsq := mu_im_sq b g hg k hk
  have i1 : (conj D0 * Dk).im = -(D0 * conj Dk).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have i2 : (conj A0 * Ak).im = -(A0 * conj Ak).im := by
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [i1, i2]
  have key' : (mu b g hg k).im * (D0 * conj Dk).im = (A0 * conj Ak).im := by linarith
  rw [← key']
  linear_combination (D0 * conj Dk).im * hsq

lemma relk (k : Fin (n + 1)) (hk : k ≠ 0) (x : V) :
    conj ⟪Bo b g hg 0, g x⟫_ℂ * ⟪Bo b g hg k, g x⟫_ℂ =
      ⟨(conj ⟪b 0, x⟫_ℂ * ⟪b k, x⟫_ℂ).re, (mu b g hg k).im * (conj ⟪b 0, x⟫_ℂ * ⟪b k, x⟫_ℂ).im⟩ :=
  Complex.ext (lemB b g hg k hk x) (lemC b g hg k hk x)

lemma lemD (j k : Fin (n + 1)) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) :
    (mu b g hg j).im = (mu b g hg k).im := by
  set s : V := b 0 + b j - b k with hs
  set t : V := b 0 + Complex.I • b j + Complex.I • b k with ht
  have cs : ∀ l, ⟪b l, s⟫_ℂ =
      (if l = 0 then 1 else 0) + (if l = j then 1 else 0) - (if l = k then 1 else 0) := by
    intro l; rw [hs, inner_sub_right, inner_add_right, b.inner_eq_ite, b.inner_eq_ite,
      b.inner_eq_ite]
  have ct : ∀ l, ⟪b l, t⟫_ℂ = (if l = 0 then 1 else 0) + Complex.I * (if l = j then 1 else 0) +
      Complex.I * (if l = k then 1 else 0) := by
    intro l; rw [ht, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      b.inner_eq_ite, b.inner_eq_ite, b.inner_eq_ite]
  set a := ⟪Bo b g hg 0, g s⟫_ℂ with ha
  set a' := ⟪Bo b g hg 0, g t⟫_ℂ with ha'
  have na : a * conj a = 1 := by
    rw [Complex.mul_conj, ha, normSq_eq_of_norm_eq (norm_Bo_inner b g hg 0 _), cs, if_pos rfl,
      if_neg (Ne.symm hj), if_neg (Ne.symm hk)]
    simp
  have na' : a' * conj a' = 1 := by
    rw [Complex.mul_conj, ha', normSq_eq_of_norm_eq (norm_Bo_inner b g hg 0 _), ct, if_pos rfl,
      if_neg (Ne.symm hj), if_neg (Ne.symm hk)]
    simp
  have recon : ∀ (y : V) (d : ℂ) (l : Fin (n + 1)), d * conj d = 1 → ⟪Bo b g hg 0, g y⟫_ℂ = d →
      ⟪Bo b g hg l, g y⟫_ℂ = d * (conj ⟪Bo b g hg 0, g y⟫_ℂ * ⟪Bo b g hg l, g y⟫_ℂ) := by
    intro y d l hd hy
    rw [hy, ← mul_assoc, hd, one_mul]
  have sj : ⟪Bo b g hg j, g s⟫_ℂ = a := by
    rw [recon s a j na rfl, relk b g hg j hj s, cs, cs, if_pos rfl, if_neg hj, if_neg (Ne.symm hj),
      if_pos rfl, if_neg (Ne.symm hk), if_neg hjk]
    apply mul_eq_left₀ ?_ |>.2
    · apply Complex.ext <;> simp
    · intro h0; rw [h0, zero_mul] at na; exact zero_ne_one na
  have sk : ⟪Bo b g hg k, g s⟫_ℂ = -a := by
    rw [recon s a k na rfl, relk b g hg k hk s, cs, cs, if_pos rfl, if_neg hk, if_neg (Ne.symm hk),
      if_neg (Ne.symm hjk), if_neg (Ne.symm hj), if_pos rfl]
    have : (⟨(conj ((1 : ℂ) + 0 - 0) * (0 + 0 - 1)).re,
        (mu b g hg k).im * (conj ((1 : ℂ) + 0 - 0) * (0 + 0 - 1)).im⟩ : ℂ) = -1 := by
      apply Complex.ext <;> simp
    rw [this, mul_neg_one]
  have tj : ⟪Bo b g hg j, g t⟫_ℂ = a' * ((mu b g hg j).im * Complex.I) := by
    rw [recon t a' j na' rfl, relk b g hg j hj t, ct, ct, if_pos rfl, if_neg hj, if_neg (Ne.symm hj),
      if_pos rfl, if_neg (Ne.symm hk), if_neg hjk]
    congr 1
    apply Complex.ext <;> simp
  have tk : ⟪Bo b g hg k, g t⟫_ℂ = a' * ((mu b g hg k).im * Complex.I) := by
    rw [recon t a' k na' rfl, relk b g hg k hk t, ct, ct, if_pos rfl, if_neg hk, if_neg (Ne.symm hk),
      if_neg (Ne.symm hjk), if_neg (Ne.symm hj), if_pos rfl]
    congr 1
    apply Complex.ext <;> simp
  have hst : ⟪s, t⟫_ℂ = 1 := by
    rw [inner_eq_sum_coord b, sum_three _ 0 j k (Ne.symm hj) (Ne.symm hk) hjk]
    · rw [cs, cs, cs, ct, ct, ct]
      simp [hj, hk, hjk, Ne.symm hj, Ne.symm hk, Ne.symm hjk]
    · intro l h0 h1 h2
      rw [cs, if_neg h0, if_neg h1, if_neg h2]
      simp
  have hgst : ⟪g s, g t⟫_ℂ = conj a * a' * (1 + ((mu b g hg j).im - (mu b g hg k).im) * Complex.I) := by
    rw [inner_eq_sum_coord (Bo b g hg), sum_three _ 0 j k (Ne.symm hj) (Ne.symm hk) hjk]
    · rw [sj, sk, tj, tk, ← ha, ← ha', map_neg]
      ring
    · intro l h0 h1 h2
      rw [Bo_inner_eq_zero b g hg l s (by rw [cs, if_neg h0, if_neg h1, if_neg h2]; simp),
        map_zero, zero_mul]
  have hn := hg s t
  rw [hgst, hst, norm_one, norm_mul, norm_mul, Complex.norm_conj] at hn
  have h1 : ‖a‖ = 1 := by
    have h' : (Complex.normSq a : ℂ) = 1 := by rw [← Complex.mul_conj]; exact na
    have : Complex.normSq a = 1 := by exact_mod_cast h'
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg a]
  have h2 : ‖a'‖ = 1 := by
    have h' : (Complex.normSq a' : ℂ) = 1 := by rw [← Complex.mul_conj]; exact na'
    have : Complex.normSq a' = 1 := by exact_mod_cast h'
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg a']
  rw [h1, h2, one_mul, one_mul] at hn
  have hn' : ‖1 + ((mu b g hg j).im - (mu b g hg k).im) * Complex.I‖ = ‖(1 : ℂ)‖ := by
    rw [hn, norm_one]
  have hn2 := normSq_eq_of_norm_eq hn'
  rw [Complex.normSq_apply, Complex.normSq_one] at hn2
  simp at hn2
  nlinarith

lemma final (σ : ℂ →+* ℂ) [RingHomIsometric σ] (m : ℝ) (hσ : ∀ z : ℂ, σ z = ⟨z.re, m * z.im⟩)
    (hm : ∀ k, k ≠ 0 → (mu b g hg k).im = m) :
    ∀ x, ∃ c : ℂ, g x = c • mkT σ b (Bo b g hg) x := by
  have rel : ∀ x l, conj ⟪Bo b g hg 0, g x⟫_ℂ * ⟪Bo b g hg l, g x⟫_ℂ =
      σ (conj ⟪b 0, x⟫_ℂ * ⟪b l, x⟫_ℂ) := by
    intro x l
    by_cases hl : l = 0
    · subst hl
      rw [← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self,
        normSq_eq_of_norm_eq (norm_Bo_inner b g hg 0 x), hσ]
      apply Complex.ext <;> simp
    · rw [relk b g hg l hl x, hσ, hm l hl]
  have h2 : ∀ x, ⟪b 0, x⟫_ℂ ≠ 0 → ∃ c : ℂ, g x = c • mkT σ b (Bo b g hg) x := by
    intro x hx
    have hn : (Complex.normSq ⟪b 0, x⟫_ℂ : ℂ) ≠ 0 := by
      exact_mod_cast (Complex.normSq_pos.2 hx).ne'
    refine ⟨⟪Bo b g hg 0, g x⟫_ℂ * σ (conj ⟪b 0, x⟫_ℂ) / (Complex.normSq ⟪b 0, x⟫_ℂ : ℂ), ?_⟩
    rw [mkT_apply, Finset.smul_sum]
    conv_lhs => rw [← (Bo b g hg).sum_repr' (g x)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]
    congr 1
    have hr := rel x l
    rw [map_mul] at hr
    have hd : ⟪Bo b g hg 0, g x⟫_ℂ * conj ⟪Bo b g hg 0, g x⟫_ℂ =
        (Complex.normSq ⟪b 0, x⟫_ℂ : ℂ) := by
      rw [Complex.mul_conj, normSq_eq_of_norm_eq (norm_Bo_inner b g hg 0 x)]
    field_simp
    rw [← hd]
    linear_combination ⟪Bo b g hg 0, g x⟫_ℂ * hr
  intro x
  by_cases hx : ⟪b 0, x⟫_ℂ = 0
  · set T := mkT σ b (Bo b g hg)
    have hz : ⟪b 0, x + b 0⟫_ℂ = 1 := by
      rw [inner_add_right, hx, b.inner_eq_one, zero_add]
    obtain ⟨c, hc⟩ := h2 (x + b 0) (by rw [hz]; exact one_ne_zero)
    have hTb : T (b 0) = Bo b g hg 0 := by
      show mkT σ b (Bo b g hg) (b 0) = _
      rw [mkT_apply]
      have : ∀ l, σ ⟪b l, b 0⟫_ℂ = if l = 0 then 1 else 0 := by
        intro l; rw [b.inner_eq_ite]; split_ifs <;> simp
      simp only [this, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
    have hz0 : x + b 0 ≠ 0 := by
      intro h; rw [h, inner_zero_right] at hz; exact zero_ne_one hz
    have hcn : ‖c‖ = 1 := by
      have e := g_norm g hg (x + b 0)
      rw [hc, norm_smul, LinearIsometry.norm_map] at e
      have : 0 < ‖x + b 0‖ := norm_pos_iff.2 hz0
      nlinarith
    have hin := hg x (x + b 0)
    rw [hc, inner_smul_right, map_add, hTb, inner_add_right, norm_mul, hcn, one_mul,
      inner_add_right] at hin
    have hgB : ⟪g x, Bo b g hg 0⟫_ℂ = 0 := by
      rw [← norm_eq_zero, norm_inner_symm, norm_Bo_inner b g hg, hx, norm_zero]
    have hxb : ⟪x, b 0⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hx, map_zero]
    rw [hgB, add_zero, hxb, add_zero, inner_self_eq_norm_sq_to_K] at hin
    have hin' : ‖⟪g x, T x⟫_ℂ‖ = ‖g x‖ * ‖T x‖ := by
      rw [hin, g_norm g hg, LinearIsometry.norm_map]
      simp [sq]
    by_cases hx0 : x = 0
    · refine ⟨0, ?_⟩
      rw [zero_smul, ← norm_eq_zero, g_norm g hg, hx0, norm_zero]
    · have hgx : g x ≠ 0 := by
        rw [← norm_ne_zero_iff, g_norm g hg]; exact norm_ne_zero_iff.2 hx0
      have hTx : T x ≠ 0 := by
        rw [← norm_ne_zero_iff, LinearIsometry.norm_map]; exact norm_ne_zero_iff.2 hx0
      obtain ⟨r, hr0, hr⟩ := (norm_inner_eq_norm_iff hgx hTx).1 hin'
      refine ⟨r⁻¹, ?_⟩
      rw [hr, smul_smul, inv_mul_cancel₀ hr0, one_smul]
  · exact h2 x hx

end Core

theorem core {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℂ V) (g : V → V)
    (hg : ∀ x y, ‖⟪g x, g y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) :
    (∃ T : V →ₗᵢ[ℂ] V, ∀ x, ∃ c : ℂ, g x = c • T x) ∨
      (∃ T : V →ₗᵢ⋆[ℂ] V, ∀ x, ∃ c : ℂ, g x = c • T x) := by
  by_cases hc : ∃ k, k ≠ 0 ∧ (mu b g hg k).im = -1
  · right
    obtain ⟨k0, hk0, hk0m⟩ := hc
    have hm : ∀ k, k ≠ 0 → (mu b g hg k).im = -1 := by
      intro k hk
      by_cases hkk : k = k0
      · rw [hkk, hk0m]
      · rw [lemD b g hg k k0 hk hk0 hkk, hk0m]
    refine ⟨mkT (starRingEnd ℂ) b (Bo b g hg), final b g hg (starRingEnd ℂ) (-1) ?_ hm⟩
    intro z
    apply Complex.ext <;> simp
  · left
    push Not at hc
    have hm : ∀ k, k ≠ 0 → (mu b g hg k).im = 1 := by
      intro k hk
      have h1 := mu_im_sq b g hg k hk
      have h2 := hc k hk
      have : ((mu b g hg k).im - 1) * ((mu b g hg k).im + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd (by linarith) h2
    refine ⟨mkT (RingHom.id ℂ) b (Bo b g hg), final b g hg (RingHom.id ℂ) 1 ?_ hm⟩
    intro z
    apply Complex.ext <;> simp


section Proj

/-- normalized overlap `|⟪u,v⟫| / (‖u‖ ‖v‖)` -/
noncomputable def ov (u v : V) : ℝ := ‖⟪u, v⟫_ℂ‖ / (‖u‖ * ‖v‖)

lemma ov_smul (a a' : ℂ) (ha : a ≠ 0) (ha' : a' ≠ 0) (u v : V) :
    ov (a • u) (a' • v) = ov u v := by
  unfold ov
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, norm_smul, norm_smul,
    Complex.norm_conj]
  have h1 : ‖a‖ * ‖a'‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 ha')
  rw [show ‖a‖ * (‖a'‖ * ‖⟪u, v⟫_ℂ‖) / (‖a‖ * ‖u‖ * (‖a'‖ * ‖v‖)) =
    (‖a‖ * ‖a'‖) * ‖⟪u, v⟫_ℂ‖ / ((‖a‖ * ‖a'‖) * (‖u‖ * ‖v‖)) by ring]
  rw [mul_div_mul_left _ _ h1]

lemma ov_nonneg (u v : V) : 0 ≤ ov u v :=
  div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma ov_le_one (u v : V) : ov u v ≤ 1 :=
  div_le_one_of_le₀ (norm_inner_le_norm u v) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

lemma ov_rep (v : V) (hv : v ≠ 0) (w : V) (hw : w ≠ 0) :
    ov (Projectivization.mk ℂ v hv).rep (Projectivization.mk ℂ w hw).rep = ov v w := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  obtain ⟨a', ha'⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
  rw [← ha, ← ha', Units.smul_def, Units.smul_def]
  exact ov_smul _ _ a.ne_zero a'.ne_zero v w

lemma ov_eq_div (v w : V) (hv : v ≠ 0) (hw : w ≠ 0) : ‖⟪v, w⟫_ℂ‖ = ‖v‖ * ‖w‖ * ov v w := by
  unfold ov
  have : ‖v‖ * ‖w‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.2 hv) (norm_ne_zero_iff.2 hw)
  field_simp

lemma inner_conj_isom (U : V →ₗᵢ⋆[ℂ] V) (x y : V) : ⟪U x, U y⟫_ℂ = conj ⟪x, y⟫_ℂ := by
  have hI : ∀ z : V, U (Complex.I • z) = -(Complex.I • U z) := by
    intro z; rw [map_smulₛₗ U Complex.I z, Complex.conj_I, neg_smul]
  have h3 : U x - Complex.I • U y = U (x + Complex.I • y) := by
    rw [map_add, hI, sub_eq_add_neg]
  have h4 : U x + Complex.I • U y = U (x - Complex.I • y) := by
    rw [map_sub, hI, sub_neg_eq_add]
  apply Complex.ext
  · have h1 := re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℂ) (U x) (U y)
    have h2 := re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four (𝕜 := ℂ) x y
    simp only [RCLike.re_to_complex] at h1 h2
    rw [Complex.conj_re, h1, h2, ← map_add U x y, ← map_sub U x y, U.norm_map, U.norm_map]
  · have h1 := im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four
      (𝕜 := ℂ) (U x) (U y)
    have h2 := im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four
      (𝕜 := ℂ) x y
    simp only [RCLike.im_to_complex, RCLike.I_to_complex] at h1 h2
    rw [Complex.conj_im, h1, h2, h3, h4, U.norm_map, U.norm_map]
    ring

end Proj

lemma fsDist_eq {n : ℕ} (p q : CP n) : fsDist p q = Real.arccos (ov p.rep q.rep) := rfl

lemma ov_pres {n : ℕ} (f : CP n → CP n) (hf : ∀ p q, fsDist (f p) (f q) = fsDist p q)
    (p q : CP n) : ov (f p).rep (f q).rep = ov p.rep q.rep := by
  have h := hf p q
  rw [fsDist_eq, fsDist_eq] at h
  exact (Real.arccos_inj (by linarith [ov_nonneg (f p).rep (f q).rep]) (ov_le_one _ _)
    (by linarith [ov_nonneg p.rep q.rep]) (ov_le_one _ _)).1 h

/-- the homogeneous lift of `f` to `ℂ^(n+1)` -/
noncomputable def gF {n : ℕ} (f : CP n → CP n) (x : EuclideanSpace ℂ (Fin (n + 1))) :
    EuclideanSpace ℂ (Fin (n + 1)) :=
  if hx : x = 0 then 0 else
    ((‖x‖ / ‖(f (Projectivization.mk ℂ x hx)).rep‖ : ℝ) : ℂ) • (f (Projectivization.mk ℂ x hx)).rep

lemma gF_inner {n : ℕ} (f : CP n → CP n) (hf : ∀ p q, fsDist (f p) (f q) = fsDist p q)
    (x y : EuclideanSpace ℂ (Fin (n + 1))) : ‖⟪gF f x, gF f y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖ := by
  by_cases hx : x = 0
  · simp [gF, hx]
  by_cases hy : y = 0
  · simp [gF, hy]
  have hov := ov_pres f hf (Projectivization.mk ℂ x hx) (Projectivization.mk ℂ y hy)
  rw [ov_rep] at hov
  have hP0 := Projectivization.rep_nonzero (f (Projectivization.mk ℂ x hx))
  have hQ0 := Projectivization.rep_nonzero (f (Projectivization.mk ℂ y hy))
  unfold gF
  rw [dif_neg hx, dif_neg hy]
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
    abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), ov_eq_div _ _ hP0 hQ0, hov,
    ov_eq_div x y hx hy]
  have h1 := norm_ne_zero_iff.2 hP0
  have h2 := norm_ne_zero_iff.2 hQ0
  field_simp

lemma mk_gF {n : ℕ} (f : CP n → CP n) (x : EuclideanSpace ℂ (Fin (n + 1))) (hx : x ≠ 0)
    (h : gF f x ≠ 0) : Projectivization.mk ℂ (gF f x) h = f (Projectivization.mk ℂ x hx) := by
  conv_rhs => rw [← Projectivization.mk_rep (f (Projectivization.mk ℂ x hx))]
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨((‖x‖ / ‖(f (Projectivization.mk ℂ x hx)).rep‖ : ℝ) : ℂ), ?_⟩
  unfold gF
  rw [dif_neg hx]

lemma forward {n : ℕ} (f : CP n → CP n) (hf : ∀ p q, fsDist (f p) (f q) = fsDist p q) :
    (∃ U : EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)),
        f = Projectivization.map U.toLinearMap U.injective) ∨
      (∃ U : EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ⋆[ℂ] EuclideanSpace ℂ (Fin (n + 1)),
        f = Projectivization.map U.toLinearMap U.injective) := by
  have hg := gF_inner f hf
  have key : ∀ {σ : ℂ →+* ℂ} [RingHomIsometric σ]
      (T : EuclideanSpace ℂ (Fin (n + 1)) →ₛₗᵢ[σ] EuclideanSpace ℂ (Fin (n + 1))),
      (∀ x, ∃ c : ℂ, gF f x = c • T x) → f = Projectivization.map T.toLinearMap T.injective := by
    intro σ _ T hT
    funext p
    induction p using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.map_mk]
      obtain ⟨c, hc⟩ := hT v
      have hgv : gF f v ≠ 0 := by
        rw [← norm_ne_zero_iff, g_norm _ hg]; exact norm_ne_zero_iff.2 hv
      rw [← mk_gF f v hv hgv, Projectivization.mk_eq_mk_iff']
      exact ⟨c, hc.symm⟩
  rcases core (EuclideanSpace.basisFun (Fin (n + 1)) ℂ) (gF f) hg with ⟨T, hT⟩ | ⟨T, hT⟩
  · exact Or.inl ⟨T, key T hT⟩
  · exact Or.inr ⟨T, key T hT⟩

lemma backward {n : ℕ} {σ : ℂ →+* ℂ} [RingHomIsometric σ]
    (U : EuclideanSpace ℂ (Fin (n + 1)) →ₛₗᵢ[σ] EuclideanSpace ℂ (Fin (n + 1)))
    (hU : ∀ x y, ‖⟪U x, U y⟫_ℂ‖ = ‖⟪x, y⟫_ℂ‖) (f : CP n → CP n)
    (hf : f = Projectivization.map U.toLinearMap U.injective) :
    ∀ p q, fsDist (f p) (f q) = fsDist p q := by
  subst hf
  intro p q
  induction p using Projectivization.ind with
  | h v hv =>
    induction q using Projectivization.ind with
    | h w hw =>
      rw [Projectivization.map_mk, Projectivization.map_mk, fsDist_eq, fsDist_eq, ov_rep, ov_rep]
      unfold ov
      simp only [LinearIsometry.coe_toLinearMap]
      rw [hU, U.norm_map, U.norm_map]

lemma not_unitary {n : ℕ} (hn : 1 ≤ n) (b : OrthonormalBasis (Fin (n + 1)) ℂ V)
    (W : V →ₗᵢ[ℂ] V) :
    Projectivization.map (mkT (starRingEnd ℂ) b b).toLinearMap (mkT (starRingEnd ℂ) b b).injective ≠
      Projectivization.map W.toLinearMap W.injective := by
  intro heq
  set U := mkT (starRingEnd ℂ) b b with hU
  have key : ∀ v (hv : v ≠ 0), ∃ a : ℂ, W v = a • U v := by
    intro v hv
    have h := (congrFun heq (Projectivization.mk ℂ v hv)).symm
    rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, ha.symm⟩
  have cU : ∀ l v, ⟪b l, U v⟫_ℂ = conj ⟪b l, v⟫_ℂ := by
    intro l v; rw [hU, mkT_apply, inner_onb_sum]
  set i1 : Fin (n + 1) := ⟨1, by omega⟩ with hi1def
  have hi1 : i1 ≠ 0 := by
    intro h; have := congrArg Fin.val h; simp [hi1def] at this
  have nz : ∀ v : V, ⟪b 0, v⟫_ℂ ≠ 0 → v ≠ 0 := by
    intro v h hv; rw [hv, inner_zero_right] at h; exact h rfl
  have nz1 : ∀ v : V, ⟪b i1, v⟫_ℂ ≠ 0 → v ≠ 0 := by
    intro v h hv; rw [hv, inner_zero_right] at h; exact h rfl
  obtain ⟨α, hα⟩ := key (b 0) (nz _ (by rw [b.inner_eq_one]; exact one_ne_zero))
  obtain ⟨β, hβ⟩ := key (b i1) (nz1 _ (by rw [b.inner_eq_one]; exact one_ne_zero))
  obtain ⟨γ, hγ⟩ := key (b 0 + b i1) (nz _ (by
    rw [inner_add_right, b.inner_eq_one, b.inner_eq_zero (Ne.symm hi1)]; simp))
  obtain ⟨δ, hδ⟩ := key (b 0 + Complex.I • b i1) (nz _ (by
    rw [inner_add_right, inner_smul_right, b.inner_eq_one, b.inner_eq_zero (Ne.symm hi1)]; simp))
  have e1 : γ • U (b 0 + b i1) = α • U (b 0) + β • U (b i1) := by
    rw [← hγ, ← hα, ← hβ, map_add]
  have e2 : δ • U (b 0 + Complex.I • b i1) = α • U (b 0) + Complex.I • (β • U (b i1)) := by
    rw [← hδ, ← hα, ← hβ, map_add, map_smul]
  have f1 := congrArg (fun z => ⟪b 0, z⟫_ℂ) e1
  have f2 := congrArg (fun z => ⟪b i1, z⟫_ℂ) e1
  have f3 := congrArg (fun z => ⟪b 0, z⟫_ℂ) e2
  have f4 := congrArg (fun z => ⟪b i1, z⟫_ℂ) e2
  simp only [inner_add_right, inner_smul_right, cU, b.inner_eq_one, b.inner_eq_zero hi1,
    b.inner_eq_zero (Ne.symm hi1), map_add, map_mul, map_one, map_zero, Complex.conj_I] at f1 f2 f3 f4
  have hα0 : α = 0 := by
    linear_combination (-1 / 2 : ℂ) * f1 + (1 / 2 : ℂ) * f2 - (1 / 2 : ℂ) * f3 +
      (Complex.I / 2) * f4 + ((β + δ) / 2) * Complex.I_sq
  have hW := W.norm_map (b 0)
  rw [hα, hα0, zero_smul, norm_zero, b.norm_eq_one] at hW
  exact zero_ne_one hW

end Wig

theorem OMA.solution : type_of% @OMA.S_mo_473801.main := by
  intro n
  refine ⟨fun f => ⟨fun hf => Wig.forward f hf, ?_⟩, fun hn => ?_⟩
  · rintro (⟨U, hU⟩ | ⟨U, hU⟩)
    · exact Wig.backward U (fun x y => by rw [U.inner_map_map]) f hU
    · exact Wig.backward U (fun x y => by rw [Wig.inner_conj_isom, Complex.norm_conj]) f hU
  · exact ⟨Wig.mkT (starRingEnd ℂ) (EuclideanSpace.basisFun _ ℂ) (EuclideanSpace.basisFun _ ℂ),
      fun W => Wig.not_unitary hn _ W⟩
