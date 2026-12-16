import OMAStatements.S_mo_287511

namespace OMA.ZPoly
open MvPolynomial Matrix OMA.S_mo_287511
abbrev P := MvPolynomial (Fin 3) ℤ
noncomputable abbrev AInt := OMA.S_mo_287511.O

noncomputable def x : P := X 0
noncomputable def y : P := X 1
noncomputable def z : P := X 2

noncomputable def f : Fin 3 → P := ![
  x - C 12 * x ^ 2 * y - C 8 * x ^ 3 * z,
  y + C 6 * x * (1 + C 8 * x * y) ^ 2 * z + C 48 * x * y ^ 2 * (C 2 + C 12 * x * y),
  (1 + C 8 * x * y) ^ 3 * z + C 8 * y ^ 2 * (1 + C 8 * x * y) * (C 2 + C 12 * x * y)]

noncomputable def evalF (u : Fin 3 → AInt) (i : Fin 3) : AInt := aeval u (f i)

theorem evalF_eq (u : Fin 3 → AInt) (i : Fin 3) :
    evalF u i = eval₂Hom (algebraMap ℤ AInt) u (f i) := rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem f_det : (Matrix.of fun i j => pderiv j (f i)).det = 1 := by
  simp only [det_fin_three, of_apply, f, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons, x, y, z, map_add, map_sub, Derivation.map_one_eq_zero,
    pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self, pderiv_X_of_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true]
  simp only [map_ofNat]
  ring

theorem span_proper (n : ℕ) (hn : 1 < n) : Ideal.span ({(n : AInt)} : Set AInt) ≠ ⊤ := by
  intro h
  have hu : IsUnit (algebraMap ℤ AInt (n : ℤ)) := by
    rw [map_natCast, isUnit_iff_dvd_one, ← Ideal.mem_span_singleton, h]
    trivial
  have hd : (n : ℤ) ∣ 1 := isUnit_iff_dvd_one.mp ((isUnit_map_iff (algebraMap ℤ AInt) _).mp hu)
  have hd' : n ∣ 1 := by exact_mod_cast hd
  exact (Nat.ne_of_gt hn) (Nat.dvd_one.mp hd')

noncomputable def g : Fin 3 → P := ![
  -6 * x ^ 2 * y - 4 * x ^ 3 * z,
  3 * x * (1 + 8 * x * y) ^ 2 * z + 24 * x * y ^ 2 * (2 + 12 * x * y),
  4 * x * y * ((1 + 8 * x * y) ^ 2 + (1 + 8 * x * y) + 1) * z +
    4 * y ^ 2 * (1 + 8 * x * y) * (2 + 12 * x * y)]

theorem f_eq (i : Fin 3) : f i = X i + 2 * g i := by
  have c2 : (C 2 : P) = 2 := by norm_num
  have c6 : (C 6 : P) = 6 := by norm_num
  have c8 : (C 8 : P) = 8 := by norm_num
  have c12 : (C 12 : P) = 12 := by norm_num
  have c48 : (C 48 : P) = 48 := by norm_num
  fin_cases i <;> simp [f, g, x, y, z, c2, c6, c8, c12, c48] <;> ring

theorem eval_diff (u v : Fin 3 → AInt) (p : P) : ∃ a : Fin 3 → AInt,
    eval₂ (algebraMap ℤ AInt) u p - eval₂ (algebraMap ℤ AInt) v p =
      ∑ j, a j * (u j - v j) := by
  let d := fun j => u j - v j
  let I : Ideal AInt := Ideal.span (Set.range d)
  let q := Ideal.Quotient.mk I
  have h : q.comp (eval₂Hom (algebraMap ℤ AInt) u) = q.comp (eval₂Hom (algebraMap ℤ AInt) v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp only [RingHom.comp_apply, coe_eval₂Hom, eval₂_X]
      have hm : d i ∈ I := Ideal.subset_span ⟨i, rfl⟩
      exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have hm : eval₂ (algebraMap ℤ AInt) u p - eval₂ (algebraMap ℤ AInt) v p ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub]
    exact sub_eq_zero.mpr (DFunLike.congr_fun h p)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun AInt).mp hm
  exact ⟨a, ha.symm⟩

theorem f_inj : Function.Injective evalF := by
  classical
  intro u v huv
  choose a ha using fun i : Fin 3 => eval_diff u v (g i)
  let B : Matrix (Fin 3) (Fin 3) AInt := of a
  let A : Matrix (Fin 3) (Fin 3) AInt := 1 + (2 : AInt) • B
  let d : Fin 3 → AInt := fun j => u j - v j
  have hA : A *ᵥ d = 0 := by
    rw [show A = 1 + (2 : AInt) • B by rfl, add_mulVec, one_mulVec, smul_mulVec]
    funext i
    have h := congrFun huv i
    simp only [evalF_eq, f_eq, map_add, map_mul, map_ofNat, coe_eval₂Hom, eval₂_X] at h
    change (u i - v i) + 2 * (∑ j, a i j * (u j - v j)) = 0
    rw [← ha i]
    linear_combination h
  let I : Ideal AInt := Ideal.span ({(2 : AInt)} : Set AInt)
  have hI : I ≠ ⊤ := span_proper 2 (by decide)
  let q := Ideal.Quotient.mk I
  have hq : q (2 : AInt) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hqA : q.mapMatrix A = 1 := by
    ext i j
    change q (A i j) = (1 : Matrix (Fin 3) (Fin 3) (AInt ⧸ I)) i j
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hq, zero_mul, add_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hdet : A.det ≠ 0 := by
    intro hz
    have h : (0 : AInt ⧸ I) = 1 := calc
      0 = q A.det := by rw [hz, map_zero]
      _ = (q.mapMatrix A).det := RingHom.map_det q A
      _ = 1 := by rw [hqA, det_one]
    apply hI
    apply (Ideal.eq_top_iff_one I).mpr
    exact Ideal.Quotient.eq_zero_iff_mem.mp (show q 1 = 0 by rw [map_one, ← h])
  have hh := congrArg (fun t => A.adjugate *ᵥ t) hA
  change A.adjugate *ᵥ (A *ᵥ d) = A.adjugate *ᵥ 0 at hh
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at hh
  funext i
  have hi : A.det * (u i - v i) = 0 := congrFun hh i
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hdet)

theorem char_five_obstruction {R : Type*} [CommRing R] [IsDomain R]
    (h5 : (5 : R) = 0) (s t r : R)
    (h0 : s - 12 * s ^ 2 * t - 8 * s ^ 3 * r = 1)
    (h1 : t + 6 * s * (1 + 8 * s * t) ^ 2 * r + 48 * s * t ^ 2 * (2 + 12 * s * t) = 3)
    (h2 : (1 + 8 * s * t) ^ 3 * r + 8 * t ^ 2 * (1 + 8 * s * t) * (2 + 12 * s * t) = 3) : False := by
  let γ := 2 - 24 * s * t - 16 * s ^ 2 * r
  let w := γ * (1 + 8 * s * t)
  have hC : γ * (2 * s) = 4 := by
    dsimp [γ]
    linear_combination 4 * h0
  have hP : 4 * w - 3 * w ^ 2 + 2 * γ = 3 := by
    have hh : 4 * w - 3 * w ^ 2 + 2 * γ =
        (γ * (2 * s)) * (4 * (t + 6 * s * (1 + 8 * s * t) ^ 2 * r + 48 * s * t ^ 2 * (2 + 12 * s * t))) := by
      dsimp [w, γ]
      ring
    rw [hh, hC, h1]
    linear_combination 9 * h5
  have hQ : w ^ 2 - w ^ 3 + γ * w = 2 := by
    have hh : w ^ 2 - w ^ 3 + γ * w =
        (γ * (2 * s)) ^ 2 * (4 * ((1 + 8 * s * t) ^ 3 * r + 8 * t ^ 2 * (1 + 8 * s * t) * (2 + 12 * s * t))) := by
      dsimp [w, γ]
      ring
    rw [hh, hC, h2]
    linear_combination 38 * h5
  have hw3 : (w - 4) ^ 3 = 0 := by
    linear_combination -w * hP + 2 * hQ + (-2 * w ^ 2 + 9 * w - 12) * h5
  have hw0 : w - 4 = 0 := by exact eq_zero_of_pow_eq_zero hw3
  have hw : w = 4 := sub_eq_zero.mp hw0
  rw [hw] at hP
  have hγ : γ = 0 := by
    linear_combination 3 * hP + (21 - γ) * h5
  rw [hγ, zero_mul] at hC
  exact one_ne_zero (by linear_combination h5 + hC)

theorem f_not_surj : ¬ Function.Surjective evalF := by
  intro h
  obtain ⟨u, hu⟩ := h (![1, 3, 3] : Fin 3 → AInt)
  let I : Ideal AInt := Ideal.span ({(5 : AInt)} : Set AInt)
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I (span_proper 5 (by decide))
  let q := Ideal.Quotient.mk M
  have h5 : (5 : AInt ⧸ M) = 0 := by
    have hq : q (5 : AInt) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hIM (Ideal.subset_span (by simp)))
    rwa [map_ofNat] at hq
  have pol (i : Fin 3) : (eval₂Hom (Int.castRingHom (AInt ⧸ M)) (q ∘ u)) (f i) = q (![1, 3, 3] i) := by
    have he : q.comp (algebraMap ℤ AInt) = Int.castRingHom (AInt ⧸ M) := Subsingleton.elim _ _
    rw [← he]
    change (eval₂Hom (q.comp (algebraMap ℤ AInt)) (fun j => q (u j))) (f i) = _
    rw [← comp_eval₂Hom]
    exact congrArg q (congrFun hu i)
  apply char_five_obstruction h5 (q (u 0)) (q (u 1)) (q (u 2))
  · simpa [f, x, y, z, map_ofNat] using pol 0
  · simpa [f, x, y, z, map_ofNat] using pol 1
  · simpa [f, x, y, z, map_ofNat] using pol 2

end OMA.ZPoly

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287511.main) := by
  intro h
  exact OMA.ZPoly.f_not_surj (h 3 OMA.ZPoly.f OMA.ZPoly.f_det OMA.ZPoly.f_inj).2
