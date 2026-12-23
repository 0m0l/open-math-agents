import OMAStatements.S_mo_226810
import Mathlib

namespace Sol226810

open LaurentPolynomial

noncomputable def tu (k : Type) [CommRing k] : (LaurentPolynomial k)ˣ :=
  ⟨T 1, T (-1), by rw [← T_add]; simp, by rw [← T_add]; simp⟩

theorem tu_val (k : Type) [CommRing k] :
    ((tu k : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = T 1 := rfl

theorem tu_inv_val (k : Type) [CommRing k] :
    (((tu k)⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = T (-1) := rfl

theorem tu_zpow (k : Type) [CommRing k] (n : ℤ) :
    ((tu k ^ n : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, tu_val, T_add]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, tu_inv_val, sub_eq_add_neg, T_add]

theorem uniq (k : Type) [CommRing k] [Nontrivial k] (n m : ℤ)
    (h : (tu k) ^ n = (tu k) ^ m) : n = m := by
  have h1 : (T n : LaurentPolynomial k) = T m := by
    rw [← tu_zpow, ← tu_zpow, h]
  by_contra hne
  have h2 : (T n : LaurentPolynomial k).coeff m = (T m : LaurentPolynomial k).coeff m := by
    rw [h1]
  simp [T_apply, hne] at h2

noncomputable def ev (k : Type) [CommRing k] (R : Type) [CommRing R] [Algebra k R] (x : Rˣ) :
    LaurentPolynomial k →ₐ[k] R :=
  ⟨LaurentPolynomial.eval₂ (algebraMap k R) x, fun r => by
    show LaurentPolynomial.eval₂ (algebraMap k R) x (algebraMap k (LaurentPolynomial k) r)
      = algebraMap k R r
    rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.eval₂_C]⟩

theorem unit_form (k : Type) [CommRing k] [IsDomain k] (u : (LaurentPolynomial k)ˣ) :
    ∃ (s : k) (n : ℤ), (u : LaurentPolynomial k) = C s * T n := by
  obtain ⟨N, p, hp⟩ := exists_T_pow (u : LaurentPolynomial k)
  obtain ⟨M, q, hq⟩ := exists_T_pow ((u⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k)
  have huv : (u : LaurentPolynomial k) *
      ((u⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = 1 := Units.mul_inv u
  generalize ((u⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) = v at huv hq
  have hpq : p * q = Polynomial.X ^ (N + M) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow, Nat.cast_add, T_add]
    calc (u : LaurentPolynomial k) * T ↑N * (v * T ↑M)
        = ((u : LaurentPolynomial k) * v) * (T ↑N * T ↑M) := by ring
      _ = T ↑N * T ↑M := by rw [huv, one_mul]
  have hdvd : p ∣ Polynomial.X ^ (N + M) := Dvd.intro q hpq
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow Polynomial.prime_X (N + M)).mp hdvd
  obtain ⟨w, hw⟩ := hi
  obtain ⟨r, hr, hrw⟩ := Polynomial.isUnit_iff.mp w.isUnit
  obtain ⟨s, hs⟩ := hr.exists_right_inv
  refine ⟨s, i - N, ?_⟩
  have h1 : (u : LaurentPolynomial k) * T ↑N * C r = T ↑i := by
    rw [← hp, ← Polynomial.toLaurent_C, ← map_mul, hrw, hw, Polynomial.toLaurent_X_pow]
  calc (u : LaurentPolynomial k)
      = (u : LaurentPolynomial k) * T ↑N * C r * (C s * T (-↑N)) := by
        have e : (u : LaurentPolynomial k) * T ↑N * C r * (C s * T (-↑N))
            = (u : LaurentPolynomial k) * (T ↑N * T (-↑N)) * (C r * C s) := by ring
        rw [e, ← T_add, ← map_mul, hs, add_neg_cancel, T_zero, map_one, mul_one, mul_one]
    _ = T ↑i * (C s * T (-↑N)) := by rw [h1]
    _ = C s * T (↑i - ↑N) := by rw [T_sub]; ring

theorem key (k : Type) [CommRing k] [IsDomain k]
    (ξ : ∀ (R : Type) [CommRing R] [Algebra k R], Rˣ →* Rˣ)
    (h : OMA.S_mo_226810.IsAlgChar k ξ) :
    ∃ n : ℤ, ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ), ξ R x = x ^ n := by
  have hnat : ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ),
      ((ξ R x : Rˣ) : R) = LaurentPolynomial.eval₂ (algebraMap k R) x
        ((ξ (LaurentPolynomial k) (tu k) : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) := by
    intro R _ _ x
    have h2 : Units.map (ev k R x).toMonoidHom (tu k) = x := by
      apply Units.ext
      show LaurentPolynomial.eval₂ (algebraMap k R) x (T 1) = (x : R)
      rw [LaurentPolynomial.eval₂_T, zpow_one]
    have h0 := h (LaurentPolynomial k) R (ev k R x) (tu k)
    rw [h2] at h0
    rw [h0]
    rfl
  obtain ⟨s, n, hsn⟩ := unit_form k (ξ (LaurentPolynomial k) (tu k))
  have hval : ∀ (R : Type) [CommRing R] [Algebra k R] (x : Rˣ),
      ((ξ R x : Rˣ) : R) = algebraMap k R s * ((x ^ n : Rˣ) : R) := by
    intro R _ _ x
    rw [hnat R x, hsn, LaurentPolynomial.eval₂_C_mul_T]
  have hs1 : s = 1 := by
    have e := hval k 1
    rw [map_one, one_zpow, Units.val_one, mul_one] at e
    exact e.symm
  refine ⟨n, fun R _ _ x => Units.ext ?_⟩
  rw [hval R x, hs1, map_one, one_mul]

end Sol226810

theorem OMA.solution : type_of% @OMA.S_mo_226810.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k A _ _ _ ξ
    constructor
    · intro hnat
      refine ExistsUnique.intro (ξ A (AlgHom.id k A)) ?_ ?_
      · intro R _ _ φ
        have e := hnat A R φ (AlgHom.id k A)
        rw [AlgHom.comp_id] at e
        exact e
      · intro u' hu'
        have e := hu' A (AlgHom.id k A)
        rw [e]
        apply Units.ext
        rfl
    · rintro ⟨u, hu, -⟩
      intro R S _ _ _ _ f φ
      rw [hu S (f.comp φ), hu R φ]
      apply Units.ext
      rfl
  · intro k _ n R S _ _ _ _ f x
    exact (map_zpow (Units.map f.toMonoidHom) x n).symm
  · intro k _ _ ξ hξ
    obtain ⟨n, hn⟩ := Sol226810.key k ξ hξ
    refine ExistsUnique.intro n hn ?_
    intro m hm
    refine Sol226810.uniq k m n ?_
    rw [← hm (LaurentPolynomial k) (Sol226810.tu k), ← hn (LaurentPolynomial k) (Sol226810.tu k)]
  · rintro ⟨ξ, hξ, hconj⟩
    obtain ⟨n, hn⟩ := Sol226810.key ℂ ξ hξ
    have key2 : ∀ z : ℂ, z ≠ 0 → (starRingEnd ℂ) z = z ^ n := by
      intro z hz
      have h3 := hn ℂ (Units.mk0 z hz)
      rw [hconj] at h3
      have h4 := congrArg Units.val h3
      rw [Units.val_zpow_eq_zpow_val] at h4
      exact h4
    have e2 : (2:ℂ) ^ n = 2 := by
      rw [← key2 2 two_ne_zero]
      exact map_ofNat _ 2
    have e3 : (2:ℝ) ^ n = 2 := by
      apply Complex.ofReal_injective
      push_cast
      exact e2
    have hn1 : n = 1 :=
      zpow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
        (show (2:ℝ) ^ n = (2:ℝ) ^ (1:ℤ) by rw [e3, zpow_one])
    have e4 := key2 Complex.I Complex.I_ne_zero
    rw [hn1, zpow_one, Complex.conj_I] at e4
    have e5 := congrArg Complex.im e4
    norm_num at e5
  · rintro ⟨ξ, hξ, habs⟩
    obtain ⟨n, hn⟩ := Sol226810.key ℂ ξ hξ
    have key3 : ∀ r : ℝ, ∀ hr : r ≠ 0, ((r : ℂ)) ^ n = ((|r| : ℝ) : ℂ) := by
      intro r hr
      have h3 := habs (Units.mk0 r hr)
      rw [hn ℂ] at h3
      have h4 := congrArg Units.val h3
      rw [Units.val_zpow_eq_zpow_val] at h4
      exact h4
    have key4 : ∀ r : ℝ, r ≠ 0 → r ^ n = |r| := by
      intro r hr
      apply Complex.ofReal_injective
      rw [Complex.ofReal_zpow]
      exact key3 r hr
    have e3 : (2:ℝ) ^ n = 2 := by
      rw [key4 2 two_ne_zero, abs_two]
    have hn1 : n = 1 :=
      zpow_right_injective₀ (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≠ 1)
        (show (2:ℝ) ^ n = (2:ℝ) ^ (1:ℤ) by rw [e3, zpow_one])
    have e4 := key4 (-1) (by norm_num)
    rw [hn1, zpow_one, abs_neg, abs_one] at e4
    norm_num at e4
