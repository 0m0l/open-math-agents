import OMAStatements.S_mo_140228

open OMA.S_mo_140228
open Polynomial

namespace OMA.P_mo_140228

noncomputable def poly {r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℝ) : Polynomial ℝ :=
  ∑ i, monomial (e i) (a i)

lemma poly_degree {r d : ℕ} (e : Fin r → ℕ) (a : Fin r → ℝ)
    (h : ∀ i, e i ≤ d) : (poly e a).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (h i)

lemma poly_coeff {r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℝ)
    (he : Function.Injective e) (i : Fin r) : (poly e a).coeff (e i) = a i := by
  classical
  simp [poly, coeff_sum, coeff_monomial, he.eq_iff]

lemma poly_eval {r : ℕ} (e : Fin r → ℕ) (a : Fin r → ℝ) (t : ℝ) :
    (poly e a).eval t = ∑ i, a i * t ^ e i := by
  simp [poly, eval_finsetSum, eval_monomial]

abbrev Space (m n : ℕ) := (Fin (m + 1) → ℝ) × (Fin n → ℝ)

noncomputable def L {m n : ℕ} (x : Fin (m+n+1) → ℝ)
    (g : Fin (m+n+1) → ℝ) : Space m n →ₗ[ℝ] (Fin (m+n+1) → ℝ) where
  toFun s k := (∑ i : Fin (m+1), s.1 i * x k ^ i.val) -
      g k * ∑ j : Fin n, s.2 j * x k ^ (j.val+1)
  map_add' a b := by
    ext k
    simp [add_mul, Finset.sum_add_distrib, mul_add]
    ring
  map_smul' c a := by
    ext k
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    ring

lemma ltsL_apply {m n : ℕ} (x g : Fin (m+n+1) → ℝ) (s : Space m n) (k : Fin (m+n+1)) :
    L x g s k = (∑ i : Fin (m+1), s.1 i * x k ^ i.val) -
      g k * ∑ j : Fin n, s.2 j * x k ^ (j.val+1) := rfl

lemma L_inj {m n : ℕ} (P Q : Polynomial ℝ) (hp : P.natDegree ≤ m)
    (hq : Q.natDegree = n) (h0 : Q.coeff 0 = 1) (hc : IsCoprime P Q)
    (x : Fin (m+n+1) → ℝ) (hx : Function.Injective x) (hn : ∀ k, Q.eval (x k) ≠ 0) :
    Function.Injective (L x (fun k => P.eval (x k) / Q.eval (x k))) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  let A := poly (fun i : Fin (m+1) => i.val) s.1
  let B := poly (fun j : Fin n => j.val+1) s.2
  have ha : A.natDegree ≤ m := poly_degree _ _ (by intro i; exact Nat.le_of_lt_succ i.isLt)
  have hb : B.natDegree ≤ n := poly_degree _ _ (by intro i; exact i.isLt)
  have hb0 : B.coeff 0 = 0 := by simp [B, poly, coeff_sum, coeff_monomial]
  have hqne : Q ≠ 0 := by
    intro he
    simp [he] at h0
  have heq : A * Q - P * B = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
    · intro k
      have hk := congrFun hs k
      rw [ltsL_apply] at hk
      change _ - _ = (0 : ℝ) at hk
      rw [eval_sub, eval_mul, eval_mul]
      have hAB : A.eval (x k) = P.eval (x k) / Q.eval (x k) * B.eval (x k) := by
        simpa [A, B, poly_eval] using sub_eq_zero.mp hk
      rw [hAB]
      field_simp [hn k]
      ring
    · have h1 := natDegree_mul_le_of_le (q := Q) ha (le_of_eq hq)
      have h2 := natDegree_mul_le_of_le (q := B) hp hb
      have h3 := natDegree_sub_le (A * Q) (P * B)
      simp only [Fintype.card_fin]
      omega
  have he := sub_eq_zero.mp heq
  have hd : Q ∣ B := hc.symm.dvd_of_dvd_mul_left (by rw [← he]; exact dvd_mul_left Q A)
  obtain ⟨D, hD⟩ := hd
  have hB : B = 0 := by
    by_cases hDz : D = 0
    · simp [hD, hDz]
    have hh := hb
    rw [hD, natDegree_mul hqne hDz, hq] at hh
    have hDc : D = C (D.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hh0 := hb0
    rw [hD, mul_coeff_zero, h0, one_mul] at hh0
    rw [hh0, map_zero] at hDc
    simp [hD, hDc]
  have hA : A = 0 := by
    rw [hB, mul_zero, mul_eq_zero] at he
    exact he.resolve_right hqne
  apply Prod.ext
  · funext i
    have hi := poly_coeff (fun i : Fin (m+1) => i.val) s.1 Fin.val_injective i
    change A.coeff i.val = s.1 i at hi
    simpa [hA] using hi.symm
  · funext i
    have hi := poly_coeff (fun i : Fin n => i.val+1) s.2
      (by intro i j h; apply Fin.ext; exact Nat.add_right_cancel h) i
    change B.coeff (i.val+1) = s.2 i at hi
    simpa [hB] using hi.symm

lemma sum_bound {m n : ℕ} (s : Space m n) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖∑ j : Fin n, s.2 j * t ^ (j.val+1)‖ ≤ (n+1 : ℝ) * ‖s‖ := by
  calc
    _ ≤ ∑ j : Fin n, ‖s.2 j * t ^ (j.val+1)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, ‖s‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_pow, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1 ht.2) (norm_nonneg _)).trans
        (by simpa using (norm_le_pi_norm s.2 j).trans (norm_snd_le s))
    _ ≤ _ := by simp; nlinarith [norm_nonneg s]

lemma balance {m n : ℕ} (x : Fin (m+n+1) → ℝ) (hx : ∀ k, x k ∈ Set.Icc (0:ℝ) 1)
    (f g : Fin (m+n+1) → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hfg : ∀ k, |f k - g k| ≤ δ)
    (s : Space m n) :
    ‖L x f s - L x g s‖ ≤ δ * (n+1 : ℝ) * ‖s‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro k
  simp only [Pi.sub_apply, ltsL_apply]
  rw [show (∑ i : Fin (m+1), s.1 i * x k ^ i.val) -
      f k * (∑ j : Fin n, s.2 j * x k ^ (j.val+1)) -
      ((∑ i : Fin (m+1), s.1 i * x k ^ i.val) -
      g k * (∑ j : Fin n, s.2 j * x k ^ (j.val+1))) =
      (g k - f k) * (∑ j : Fin n, s.2 j * x k ^ (j.val+1)) by ring, norm_mul,
      Real.norm_eq_abs, abs_sub_comm]
  rw [mul_assoc]
  exact mul_le_mul (hfg k) (sum_bound s _ (hx k)) (norm_nonneg _) hδ

end OMA.P_mo_140228

open OMA.P_mo_140228

theorem OMA.solution : type_of% @OMA.S_mo_140228.main := by
  classical
  intro m n P Q hp hq h0 hc hn x hx hmem
  let f : Fin (m+n+1) → ℝ := fun k => P.eval (x k) / Q.eval (x k)
  let s0 : Space m n := (fun i => P.coeff i.val, fun j => Q.coeff (j.val+1))
  have hrank : Module.finrank ℝ (Space m n) = Module.finrank ℝ (Fin (m+n+1) → ℝ) := by
    simp [Space, Module.finrank_prod, Module.finrank_pi]
    omega
  have hinj : Function.Injective (L x f) := L_inj P Q hp hq h0 hc x hx (fun k => hn _ (hmem k))
  let E := LinearEquiv.ofInjectiveOfFinrankEq (L x f) hinj hrank
  let R := LinearMap.toContinuousLinearMap E.symm.toLinearMap
  let K : ℝ := ‖R‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hInv (s : Space m n) : ‖s‖ ≤ K * ‖L x f s‖ := by
    have hh : R (L x f s) = s := E.symm_apply_apply s
    calc
      ‖s‖ = ‖R (L x f s)‖ := by rw [hh]
      _ ≤ ‖R‖ * ‖L x f s‖ := R.le_opNorm _
      _ ≤ _ := by gcongr; dsimp [K]; linarith
  have href : L x f s0 = f := by
    funext k
    have hP := P.eval_eq_sum_range' (n := m+1) (by omega) (x k)
    have hQ := Q.eval_eq_sum_range' (n := n+1) (by omega) (x k)
    rw [← Fin.sum_univ_eq_sum_range] at hP hQ
    rw [Fin.sum_univ_succ] at hQ
    simp only [Fin.val_zero, pow_zero, mul_one, h0, Fin.val_succ] at hQ
    rw [ltsL_apply]
    change (∑ i : Fin (m+1), P.coeff i.val * x k ^ i.val) -
      f k * (∑ j : Fin n, Q.coeff (j.val+1) * x k ^ (j.val+1)) = f k
    rw [← hP]
    have hh : f k * Q.eval (x k) = P.eval (x k) := div_mul_cancel₀ _ (hn _ (hmem k))
    rw [hQ, mul_add, mul_one] at hh
    linarith
  refine ⟨2*K*(1+(n+1 : ℝ)*‖s0‖), by positivity, 1/(2*K*(n+1 : ℝ)), by positivity, ?_⟩
  intro g δ hδ hsmall happrox
  let v : Fin (m+n+1) → ℝ := fun k => g (x k)
  have hfv : ∀ k, |f k - v k| ≤ δ := fun k => happrox _ (hmem k)
  have hsmall' : K * (δ * (n+1 : ℝ)) ≤ 1/2 := by
    have h := (le_div_iff₀ (show 0 < 2*K*(n+1 : ℝ) by positivity)).mp hsmall
    nlinarith
  have lower (s : Space m n) : ‖s‖ ≤ 2*K*‖L x v s‖ := by
    have h1 : ‖L x f s‖ ≤ ‖L x v s‖ + δ*(n+1 : ℝ)*‖s‖ := by
      have h := norm_add_le (L x v s) (L x f s - L x v s)
      rw [add_sub_cancel] at h
      exact h.trans (add_le_add_right (balance x hmem f v δ hδ hfv s) _)
    have h2 := (hInv s).trans (mul_le_mul_of_nonneg_left h1 hK.le)
    have h3 := mul_le_mul_of_nonneg_right hsmall' (norm_nonneg s)
    nlinarith
  have hv : Function.Injective (L x v) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro s hs
    have h := lower s
    rw [hs, norm_zero, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have hs_eq (s : Space m n) : (∀ k, g (x k) * (1 + ∑ j : Fin n, s.2 j * x k ^ (j.val+1)) =
      ∑ i : Fin (m+1), s.1 i * x k ^ i.val) ↔ L x v s = v := by
    rw [funext_iff]
    apply forall_congr'
    intro k
    rw [ltsL_apply, mul_add, mul_one]
    change (v k + _ = _) ↔ (_ - _ = v k)
    constructor <;> intro h <;> linarith
  constructor
  · obtain ⟨s, hs⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hv v
    exact ⟨s, (hs_eq s).2 hs, fun y hy => hv ((hs_eq y).1 hy |>.trans hs.symm)⟩
  · intro s hs
    have hvs := (hs_eq s).1 hs
    have hfvd : ‖f - v‖ ≤ δ :=
      (pi_norm_le_iff_of_nonneg hδ).2 (fun k => by simpa [Real.norm_eq_abs] using hfv k)
    have hres : ‖L x v (s0 - s)‖ ≤ (1+(n+1 : ℝ)*‖s0‖)*δ := by
      rw [map_sub, hvs]
      have h := norm_add_le (L x v s0 - L x f s0) (f - v)
      rw [href] at h
      have hb := balance x hmem f v δ hδ hfv s0
      rw [norm_sub_rev] at hb
      rw [href] at hb
      have hh := h.trans (add_le_add hb hfvd)
      rw [sub_add_sub_cancel] at hh
      calc
        _ ≤ _ := hh
        _ = _ := by ring
    have herr := (lower (s0 - s)).trans (mul_le_mul_of_nonneg_left hres (by positivity))
    rw [← mul_assoc] at herr
    constructor
    · intro i
      exact (show |P.coeff i.val - s.1 i| ≤ ‖s0-s‖ from
        (norm_le_pi_norm (s0-s).1 i).trans (norm_fst_le _)).trans herr
    · intro j
      exact (show |Q.coeff (j.val+1) - s.2 j| ≤ ‖s0-s‖ from
        (norm_le_pi_norm (s0-s).2 j).trans (norm_snd_le _)).trans herr
