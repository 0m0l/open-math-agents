import OMAStatements.S_mo_94003
import Mathlib

open OMA.S_mo_94003

private lemma pDeriv_coord_diff {n : ℕ} (j : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => f (Function.update x j s)) (x j) := by
  have hupd : DifferentiableAt ℝ (fun s : ℝ => Function.update x j s) (x j) := by
    rw [differentiableAt_pi]; intro k; by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  exact ((hf.differentiable (by norm_num)).differentiableAt (x := Function.update x j (x j))).comp (x j) hupd

private lemma pDeriv_contDiff1 {n : ℕ} (j : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (pDeriv n j f) := by
  have heq : pDeriv n j f = fun x => fderiv ℝ f x (Pi.single j 1) := by
    ext x
    have hupd : HasDerivAt (fun s : ℝ => Function.update x j s) (Pi.single j (1 : ℝ)) (x j) := by
      rw [hasDerivAt_pi]; intro k; by_cases hk : k = j
      · subst hk; simpa [Pi.single_eq_same] using hasDerivAt_id' (x k)
      · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const (x j) (x k)
    have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
      rw [Function.update_eq_self]
      exact ((hf.differentiable (by norm_num)).differentiableAt (x := x)).hasFDerivAt
    exact (hfd.comp_hasDerivAt (x j) hupd).deriv
  rw [heq]
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp hdf

private lemma hasDerivAt_bubble_coord (n : ℕ) (ε : ℝ) (hε : 0 < ε) (j : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun s : ℝ => bubble n ε (Function.update x j s))
      (-((n : ℝ) - 2) * ε ^ (((n : ℝ) - 2) / 2) * x j * (ε ^ 2 + normSq n x) ^ (-((n : ℝ) / 2))) (x j) := by
  set D := ε ^ 2 + normSq n x
  have hD_pos : 0 < D := by
    have : 0 ≤ normSq n x := Finset.sum_nonneg fun _ _ => sq_nonneg _; positivity
  have hD_d : HasDerivAt (fun s : ℝ => ε ^ 2 + normSq n (Function.update x j s)) (2 * x j) (x j) := by
    have hfn : (fun s : ℝ => ε ^ 2 + normSq n (Function.update x j s)) =
        fun s => (ε ^ 2 + ∑ k ∈ Finset.univ.erase j, x k ^ 2) + s ^ 2 := by
      ext s; simp only [normSq]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      have hs : ∑ k ∈ Finset.univ.erase j, (Function.update x j s k) ^ 2 =
          ∑ k ∈ Finset.univ.erase j, x k ^ 2 :=
        Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hs]; ring
    rw [hfn]
    exact (((hasDerivAt_id' (x j)).pow 2).const_add _).congr_deriv (by ring)
  have hpow : HasDerivAt (fun s : ℝ => (ε ^ 2 + normSq n (Function.update x j s)) ^ (-(((n : ℝ) - 2) / 2)))
      ((-(((n : ℝ) - 2) / 2)) * D ^ (-(((n : ℝ) - 2) / 2) - 1) * (2 * x j)) (x j) := by
    have h := hD_d.rpow_const (p := -(((n : ℝ) - 2) / 2)) (Or.inl (by rw [Function.update_eq_self]; exact hD_pos.ne'))
    exact h.congr_deriv (by rw [Function.update_eq_self]; ring)
  have hfn : (fun s : ℝ => bubble n ε (Function.update x j s)) =
      fun s => ε ^ (((n : ℝ) - 2) / 2) * (ε ^ 2 + normSq n (Function.update x j s)) ^ (-(((n : ℝ) - 2) / 2)) := by
    ext s
    have hpos : 0 < ε ^ 2 + normSq n (Function.update x j s) := by
      have : 0 ≤ normSq n (Function.update x j s) := Finset.sum_nonneg fun _ _ => sq_nonneg _; positivity
    rw [bubble, Real.div_rpow hε.le hpos.le, div_eq_mul_inv, ← Real.rpow_neg hpos.le]
  rw [hfn]
  exact (hpow.const_mul (ε ^ (((n : ℝ) - 2) / 2))).congr_deriv (by
    rw [show -(((n : ℝ) - 2) / 2) - 1 = -((n : ℝ) / 2) by ring]; ring)

theorem OMA.solution : type_of% @OMA.S_mo_94003.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Critical Sobolev exponent & Yamabe quotient scale invariance
    intro n lam E S V hn hlam
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    refine ⟨by field_simp [hn2]; ring, by field_simp [hn2, hn0], ?_, ?_, ?_⟩
    · rw [← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
      have : ((n : ℝ) - 2) / 2 * (2 * (n : ℝ) / ((n : ℝ) - 2)) + -(n : ℝ) = 0 := by field_simp [hn2]; ring
      rw [this, Real.rpow_zero]
    · rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
      have : (((n : ℝ) - 2) / 2 + 1) * (2 : ℕ) + -(n : ℝ) = 0 := by push_cast; ring
      rw [this, Real.rpow_zero]
    · intro hV
      rw [Real.mul_rpow (Real.rpow_nonneg hlam.le _) hV.le, ← Real.rpow_mul hlam.le]
      have hexp : 2 * (n : ℝ) / ((n : ℝ) - 2) * (((n : ℝ) - 2) / (n : ℝ)) = 2 := by
        field_simp [hn2, hn0]
      rw [hexp, Real.rpow_two]
      have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
      rw [show yamabeC n * (lam ^ 2 * E) + lam ^ 2 * S = lam ^ 2 * (yamabeC n * E + S) by ring,
        mul_div_mul_left _ _ hlam2]
  · -- (2) Euclidean Laplacian product rule
    intro n φ u x hφ hu
    have hpd1 : ∀ j : Fin n, pDeriv n j (fun y => φ y * u y) =
        fun y => pDeriv n j φ y * u y + φ y * pDeriv n j u y := by
      intro j; ext y
      have h := (pDeriv_coord_diff j (hφ.of_le (by norm_num)) y).hasDerivAt.mul
        (pDeriv_coord_diff j (hu.of_le (by norm_num)) y).hasDerivAt
      exact h.deriv.trans (by simp [pDeriv, Function.update_eq_self])
    simp_rw [lap, hpd1]
    have hterm : ∀ j : Fin n,
        pDeriv n j (fun y => pDeriv n j φ y * u y + φ y * pDeriv n j u y) x =
        u x * pDeriv n j (pDeriv n j φ) x + 2 * (pDeriv n j φ x * pDeriv n j u x) +
        φ x * pDeriv n j (pDeriv n j u) x := by
      intro j
      have h1 := (pDeriv_coord_diff j (pDeriv_contDiff1 j hφ) x).hasDerivAt.mul
        (pDeriv_coord_diff j (hu.of_le (by norm_num)) x).hasDerivAt
      have h2 := (pDeriv_coord_diff j (hφ.of_le (by norm_num)) x).hasDerivAt.mul
        (pDeriv_coord_diff j (pDeriv_contDiff1 j hu) x).hasDerivAt
      exact (h1.add h2).deriv.trans (by simp only [pDeriv, Function.update_eq_self]; ring)
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  · -- (3) Exact Aubin-Talenti bubble equation
    intro n ε x hn hε
    set D := ε ^ 2 + normSq n x
    have hD_pos : 0 < D := by
      have : 0 ≤ normSq n x := Finset.sum_nonneg fun _ _ => sq_nonneg _; positivity
    have hpd2 : ∀ j : Fin n, pDeriv n j (pDeriv n j (bubble n ε)) x =
        -((n : ℝ) - 2) * ε ^ (((n : ℝ) - 2) / 2) *
          (D ^ (-((n : ℝ) / 2)) - (n : ℝ) * x j ^ 2 * D ^ (-((n : ℝ) / 2) - 1)) := by
      intro j
      have hfn : pDeriv n j (bubble n ε) = fun y =>
          -((n : ℝ) - 2) * ε ^ (((n : ℝ) - 2) / 2) *
            (y j * (ε ^ 2 + normSq n y) ^ (-((n : ℝ) / 2))) :=
        funext fun y => (hasDerivAt_bubble_coord n ε hε j y).deriv.trans (by ring)
      rw [hfn, pDeriv]
      have hD_d : HasDerivAt (fun s : ℝ => ε ^ 2 + normSq n (Function.update x j s)) (2 * x j) (x j) := by
        have hfn' : (fun s : ℝ => ε ^ 2 + normSq n (Function.update x j s)) =
            fun s => (ε ^ 2 + ∑ k ∈ Finset.univ.erase j, x k ^ 2) + s ^ 2 := by
          ext s; simp only [normSq]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
          have hs : ∑ k ∈ Finset.univ.erase j, (Function.update x j s k) ^ 2 =
              ∑ k ∈ Finset.univ.erase j, x k ^ 2 :=
            Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
          rw [hs]; ring
        rw [hfn']
        exact (((hasDerivAt_id' (x j)).pow 2).const_add _).congr_deriv (by ring)
      have hp : HasDerivAt (fun s : ℝ => (ε ^ 2 + normSq n (Function.update x j s)) ^ (-((n : ℝ) / 2)))
          ((-((n : ℝ) / 2)) * D ^ (-((n : ℝ) / 2) - 1) * (2 * x j)) (x j) := by
        have h := hD_d.rpow_const (p := -((n : ℝ) / 2)) (Or.inl (by rw [Function.update_eq_self]; exact hD_pos.ne'))
        exact h.congr_deriv (by rw [Function.update_eq_self]; ring)
      have hxj : HasDerivAt (fun s : ℝ => Function.update x j s j) 1 (x j) := by
        simpa [Function.update_self] using hasDerivAt_id' (x j)
      have hm := (hxj.mul hp).const_mul (-((n : ℝ) - 2) * ε ^ (((n : ℝ) - 2) / 2))
      exact hm.deriv.trans (by rw [Function.update_self, Function.update_eq_self]; ring)
    have hcore : -lap n (bubble n ε) x = (n : ℝ) * ((n : ℝ) - 2) * (bubble n ε x) ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) := by
      rw [lap, Finset.sum_congr rfl fun j _ => hpd2 j, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.mul_sum]
      change -(-((n : ℝ) - 2) * ε ^ (((n : ℝ) - 2) / 2) *
          ((n : ℝ) * D ^ (-((n : ℝ) / 2)) - (n : ℝ) * normSq n x * D ^ (-((n : ℝ) / 2) - 1))) = _
      have hpow_rel : D ^ (-((n : ℝ) / 2)) = D * D ^ (-((n : ℝ) / 2) - 1) := by
        calc D ^ (-((n : ℝ) / 2))
            = D ^ ((1 : ℝ) + (-((n : ℝ) / 2) - 1)) := by congr 1; ring
          _ = D ^ (1 : ℝ) * D ^ (-((n : ℝ) / 2) - 1) := Real.rpow_add hD_pos _ _
          _ = D * D ^ (-((n : ℝ) / 2) - 1) := by rw [Real.rpow_one]
      have hsimp : (n : ℝ) * D ^ (-((n : ℝ) / 2)) - (n : ℝ) * normSq n x * D ^ (-((n : ℝ) / 2) - 1) =
          (n : ℝ) * ε ^ 2 * D ^ (-((n : ℝ) / 2) - 1) := by
        rw [hpow_rel]; dsimp only [D]; ring
      rw [hsimp]
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
      have hrhs : (bubble n ε x) ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) =
          ε ^ (((n : ℝ) + 2) / 2) * D ^ (-((n : ℝ) / 2) - 1) := by
        rw [bubble, Real.div_rpow hε.le hD_pos.le,
          Real.div_rpow (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hD_pos.le _),
          ← Real.rpow_mul hε.le, ← Real.rpow_mul hD_pos.le, div_eq_mul_inv, ← Real.rpow_neg hD_pos.le]
        have he1 : ((n : ℝ) - 2) / 2 * (((n : ℝ) + 2) / ((n : ℝ) - 2)) = ((n : ℝ) + 2) / 2 := by
          field_simp [hn2]
        have he2 : -(((n : ℝ) - 2) / 2 * (((n : ℝ) + 2) / ((n : ℝ) - 2))) = -((n : ℝ) / 2) - 1 := by
          field_simp [hn2]; ring
        rw [he1, show -(((n : ℝ) + 2) / 2) = -((n : ℝ) / 2) - 1 by ring]
      have heps : ε ^ (((n : ℝ) - 2) / 2) * ε ^ 2 = ε ^ (((n : ℝ) + 2) / 2) := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε]; congr 1; push_cast; ring
      rw [hrhs, ← heps]; ring
    refine ⟨hcore, ?_⟩
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
    calc -yamabeC n * lap n (bubble n ε) x
        = yamabeC n * (-lap n (bubble n ε) x) := by ring
      _ = yamabeC n * ((n : ℝ) * ((n : ℝ) - 2) * (bubble n ε x) ^ (((n : ℝ) + 2) / ((n : ℝ) - 2))) := by rw [hcore]
      _ = 4 * (n : ℝ) * ((n : ℝ) - 1) * (bubble n ε x) ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) := by
          simp only [yamabeC]; field_simp [hn2]
  · -- (4) Maximum-principle a priori bounds and constant uniqueness for Q < 0
    intro n Q S S0 S1 d2φ φ hn hQ hφ hS0 hS1
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn2 : 0 < (n : ℝ) - 2 := by linarith
    have hc_pos : 0 < yamabeC n := div_pos (by linarith) hn2
    have hpow_split : φ ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) = φ ^ (4 / ((n : ℝ) - 2)) * φ := by
      rw [show ((n : ℝ) + 2) / ((n : ℝ) - 2) = 4 / ((n : ℝ) - 2) + 1 by field_simp [hn2.ne']; ring,
        Real.rpow_add hφ, Real.rpow_one]
    have hexp_pos : 0 < ((n : ℝ) - 2) / 4 := by positivity
    have hcancel : (4 / ((n : ℝ) - 2)) * (((n : ℝ) - 2) / 4) = 1 := by field_simp [hn2.ne']
    refine ⟨?_, ?_⟩
    · intro heq
      constructor
      · intro hd2 hS
        have h1 : S * φ ≤ Q * φ ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) := by
          have hnn : 0 ≤ -yamabeC n * d2φ := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc_pos.le) hd2
          linarith
        rw [hpow_split] at h1
        have h2 : S ≤ Q * φ ^ (4 / ((n : ℝ) - 2)) := by
          nlinarith [hφ]
        have h3 : φ ^ (4 / ((n : ℝ) - 2)) ≤ S1 / (-Q) := by
          rw [le_div_iff₀ (neg_pos.mpr hQ)]; linarith
        have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hφ.le _) h3 hexp_pos.le
        rwa [← Real.rpow_mul hφ.le, hcancel, Real.rpow_one] at h4
      · intro hd2 hS
        have h1 : Q * φ ^ (((n : ℝ) + 2) / ((n : ℝ) - 2)) ≤ S * φ := by
          have hnp : -yamabeC n * d2φ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_pos.le) hd2
          linarith
        rw [hpow_split] at h1
        have h2 : Q * φ ^ (4 / ((n : ℝ) - 2)) ≤ S := by nlinarith [hφ]
        have h3 : S0 / (-Q) ≤ φ ^ (4 / ((n : ℝ) - 2)) := by
          rw [div_le_iff₀ (neg_pos.mpr hQ)]; linarith
        have h4 := Real.rpow_le_rpow (div_nonneg hS0.le (neg_pos.mpr hQ).le) h3 hexp_pos.le
        rwa [← Real.rpow_mul hφ.le, hcancel, Real.rpow_one] at h4
    · intro hS
      have hSQ : 0 < S / Q := div_pos_of_neg_of_neg hS hQ
      constructor
      · intro heq
        rw [hpow_split] at heq
        have h1 : φ ^ (4 / ((n : ℝ) - 2)) = S / Q := by
          rw [eq_div_iff hQ.ne]
          exact mul_right_cancel₀ hφ.ne' (by linarith)
        have h2 := congrArg (fun u : ℝ => u ^ (((n : ℝ) - 2) / 4)) h1
        simpa [← Real.rpow_mul hφ.le, hcancel] using h2
      · intro hval
        rw [hpow_split, hval, ← Real.rpow_mul hSQ.le,
          show ((n : ℝ) - 2) / 4 * (4 / ((n : ℝ) - 2)) = 1 by field_simp [hn2.ne'],
          Real.rpow_one]
        field_simp [hQ.ne]
