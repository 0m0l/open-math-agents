import OMAStatements.S_mo_514650
import Mathlib

namespace Mo514650Proof

open MvPolynomial OMA.S_mo_514650

private lemma divDiff_spec {n : ℕ} (i j : Fin n) (f : Poly n) :
    (X i - X j) * divDiff i j f = f - swapPoly i j f := by
  exact @Classical.choose_spec (Poly n) (fun g => (X i - X j) * g = f - swapPoly i j f) _

private lemma X_sub_X_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (X i - X j : Poly n) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun k : Fin n => if k = i then (1 : Coeff) else 0)) h
  simp [hij.symm] at this

private lemma swapPoly_invol {n : ℕ} (i j : Fin n) (f : Poly n) :
    swapPoly i j (swapPoly i j f) = f := by
  rw [swapPoly, rename_rename]
  have hcomp : (⇑(Equiv.swap i j) ∘ ⇑(Equiv.swap i j) : Fin n → Fin n) = id :=
    funext fun x => Equiv.swap_apply_self i j x
  rw [hcomp, rename_id]
  rfl

private lemma swapPoly_X_left {n : ℕ} (i j : Fin n) :
    swapPoly i j (X i) = X j := by
  simp [swapPoly]

private lemma swapPoly_X_right {n : ℕ} (i j : Fin n) :
    swapPoly i j (X j) = X i := by
  simp [swapPoly]

private lemma swapPoly_X_of_ne {n : ℕ} {i j k : Fin n} (hki : k ≠ i) (hkj : k ≠ j) :
    swapPoly i j (X k) = X k := by
  simp [swapPoly, Equiv.swap_apply_of_ne_of_ne hki hkj]

private lemma swapPoly_C {n : ℕ} (i j : Fin n) (c : Coeff) :
    swapPoly i j (C c) = C c := by
  simp [swapPoly]

private lemma mul_isobOp {n : ℕ} (i j : Fin n) (f : Poly n) :
    (X i - X j) * isobOp i j f =
      (1 + C Polynomial.X * X j) * f - (1 + C Polynomial.X * X i) * swapPoly i j f := by
  rw [isobOp, divDiff_spec, map_mul, map_add, map_one, map_mul, swapPoly_C, swapPoly_X_right]

private lemma isobOp_symm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Poly n) :
    swapPoly i j (isobOp i j f) = isobOp i j f := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hij)
  have h1 := congrArg (swapPoly i j) (mul_isobOp i j f)
  simp only [map_mul, map_sub, map_add, map_one, swapPoly_X_left, swapPoly_X_right,
    swapPoly_C, swapPoly_invol] at h1
  have h2 := mul_isobOp i j f
  linear_combination -h1 - h2

private lemma isobOp_quad {n : ℕ} {i j : Fin n} (hij : i ≠ j) (f : Poly n) :
    isobOp i j (isobOp i j f) = -(C Polynomial.X) * isobOp i j f := by
  apply mul_left_cancel₀ (X_sub_X_ne_zero hij)
  rw [mul_isobOp, isobOp_symm hij f]
  ring

private lemma swapPoly_comm {n : ℕ} {i j k l : Fin n}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (f : Poly n) :
    swapPoly i j (swapPoly k l f) = swapPoly k l (swapPoly i j f) := by
  dsimp only [swapPoly]
  rw [rename_rename, rename_rename]
  have hcomp : (⇑(Equiv.swap i j) ∘ ⇑(Equiv.swap k l) : Fin n → Fin n) =
      ⇑(Equiv.swap k l) ∘ ⇑(Equiv.swap i j) := by
    funext x
    simp only [Function.comp_apply]
    by_cases hxi : x = i
    · subst hxi
      simp [Equiv.swap_apply_of_ne_of_ne hik hil, Equiv.swap_apply_of_ne_of_ne hjk hjl]
    · by_cases hxj : x = j
      · subst hxj
        simp [Equiv.swap_apply_of_ne_of_ne hjk hjl, Equiv.swap_apply_of_ne_of_ne hik hil]
      · by_cases hxk : x = k
        · subst hxk
          simp [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
            Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
        · by_cases hxl : x = l
          · subst hxl
            simp [Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm,
              Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
          · simp [Equiv.swap_apply_of_ne_of_ne hxi hxj, Equiv.swap_apply_of_ne_of_ne hxk hxl]
  rw [hcomp]

private lemma isobOp_comm {n : ℕ} {i j k l : Fin n}
    (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (f : Poly n) :
    isobOp i j (isobOp k l f) = isobOp k l (isobOp i j f) := by
  have hd_ne : (X i - X j : Poly n) * (X k - X l) ≠ 0 :=
    mul_ne_zero (X_sub_X_ne_zero hij) (X_sub_X_ne_zero hkl)
  apply mul_left_cancel₀ hd_ne
  have h1 : (X i - X j) * (X k - X l) * isobOp i j (isobOp k l f) =
      (1 + C Polynomial.X * X j) * ((X k - X l) * isobOp k l f) -
      (1 + C Polynomial.X * X i) * swapPoly i j ((X k - X l) * isobOp k l f) := by
    have hs : swapPoly i j (X k - X l) = X k - X l := by
      rw [map_sub, swapPoly_X_of_ne hik.symm hjk.symm, swapPoly_X_of_ne hil.symm hjl.symm]
    calc (X i - X j) * (X k - X l) * isobOp i j (isobOp k l f)
        = (X k - X l) * ((X i - X j) * isobOp i j (isobOp k l f)) := by ring
      _ = (X k - X l) * ((1 + C Polynomial.X * X j) * isobOp k l f -
          (1 + C Polynomial.X * X i) * swapPoly i j (isobOp k l f)) := by rw [mul_isobOp]
      _ = (1 + C Polynomial.X * X j) * ((X k - X l) * isobOp k l f) -
          (1 + C Polynomial.X * X i) * (swapPoly i j (X k - X l) * swapPoly i j (isobOp k l f)) := by
            rw [hs]; ring
      _ = _ := by rw [map_mul]
  have h2 : (X i - X j) * (X k - X l) * isobOp k l (isobOp i j f) =
      (1 + C Polynomial.X * X l) * ((X i - X j) * isobOp i j f) -
      (1 + C Polynomial.X * X k) * swapPoly k l ((X i - X j) * isobOp i j f) := by
    have hs : swapPoly k l (X i - X j) = X i - X j := by
      rw [map_sub, swapPoly_X_of_ne hik hil, swapPoly_X_of_ne hjk hjl]
    calc (X i - X j) * (X k - X l) * isobOp k l (isobOp i j f)
        = (X i - X j) * ((X k - X l) * isobOp k l (isobOp i j f)) := by ring
      _ = (X i - X j) * ((1 + C Polynomial.X * X l) * isobOp i j f -
          (1 + C Polynomial.X * X k) * swapPoly k l (isobOp i j f)) := by rw [mul_isobOp]
      _ = (1 + C Polynomial.X * X l) * ((X i - X j) * isobOp i j f) -
          (1 + C Polynomial.X * X k) * (swapPoly k l (X i - X j) * swapPoly k l (isobOp i j f)) := by
            rw [hs]; ring
      _ = _ := by rw [map_mul]
  rw [h1, h2, mul_isobOp, mul_isobOp]
  simp only [map_sub, map_mul, map_add, map_one, swapPoly_C,
    swapPoly_X_of_ne hik hil, swapPoly_X_of_ne hjk hjl,
    swapPoly_X_of_ne hik.symm hjk.symm, swapPoly_X_of_ne hil.symm hjl.symm]
  rw [swapPoly_comm hik hil hjk hjl f]
  ring

private lemma swap_braid {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : Poly n) :
    swapPoly i j (swapPoly j k (swapPoly i j f)) =
      swapPoly j k (swapPoly i j (swapPoly j k f)) := by
  dsimp only [swapPoly]
  rw [rename_rename, rename_rename, rename_rename, rename_rename]
  have hcomp : (⇑(Equiv.swap i j) ∘ ⇑(Equiv.swap j k) ∘ ⇑(Equiv.swap i j) : Fin n → Fin n) =
      ⇑(Equiv.swap j k) ∘ ⇑(Equiv.swap i j) ∘ ⇑(Equiv.swap j k) := by
    funext x
    simp only [Function.comp_apply]
    by_cases hxi : x = i
    · subst hxi
      simp [Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
    · by_cases hxj : x = j
      · subst hxj
        simp [Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
      · by_cases hxk : x = k
        · subst hxk
          simp [Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne hxi hxj, Equiv.swap_apply_of_ne_of_ne hxj hxk]
  rw [Function.comp_assoc, Function.comp_assoc, hcomp]

private lemma isobOp_braid {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (f : Poly n) :
    isobOp i j (isobOp j k (isobOp i j f)) = isobOp j k (isobOp i j (isobOp j k f)) := by
  let a : Poly n := X i
  let b : Poly n := X j
  let c : Poly n := X k
  let Δ : Poly n := (a - b) * (a - c) * (b - c)
  let M : Poly n := (a - b) * (b - c) * Δ
  have hM_ne : M ≠ 0 :=
    mul_ne_zero (mul_ne_zero (X_sub_X_ne_zero hij) (X_sub_X_ne_zero hjk))
      (mul_ne_zero (mul_ne_zero (X_sub_X_ne_zero hij) (X_sub_X_ne_zero hik)) (X_sub_X_ne_zero hjk))
  apply mul_left_cancel₀ hM_ne
  let ui : Poly n := 1 + C Polynomial.X * a
  let uj : Poly n := 1 + C Polynomial.X * b
  let uk : Poly n := 1 + C Polynomial.X * c
  have hsi_a : swapPoly i j a = b := swapPoly_X_left i j
  have hsi_b : swapPoly i j b = a := swapPoly_X_right i j
  have hsi_c : swapPoly i j c = c := swapPoly_X_of_ne hik.symm hjk.symm
  have hsj_a : swapPoly j k a = a := swapPoly_X_of_ne hij hik
  have hsj_b : swapPoly j k b = c := swapPoly_X_left j k
  have hsj_c : swapPoly j k c = b := swapPoly_X_right j k
  have hsi_Xi : swapPoly i j (X i) = b := hsi_a
  have hsi_Xj : swapPoly i j (X j) = a := hsi_b
  have hsi_Xk : swapPoly i j (X k) = c := hsi_c
  have hsj_Xi : swapPoly j k (X i) = a := hsj_a
  have hsj_Xj : swapPoly j k (X j) = c := hsj_b
  have hsj_Xk : swapPoly j k (X k) = b := hsj_c
  have hT1 : Δ * isobOp j k (isobOp i j f) =
      uk * (a - c) * (uj * f - ui * swapPoly i j f) -
      uj * (a - b) * (uk * swapPoly j k f - ui * swapPoly j k (swapPoly i j f)) := by
    have hstep1 := mul_isobOp j k (isobOp i j f)
    have hsjk_ab : swapPoly j k (a - b) = a - c := by rw [map_sub, hsj_a, hsj_b]
    have hterm2 : (a - c) * swapPoly j k (isobOp i j f) =
        swapPoly j k ((a - b) * isobOp i j f) := by rw [map_mul, hsjk_ab]
    calc Δ * isobOp j k (isobOp i j f)
        = (a - b) * (a - c) * ((b - c) * isobOp j k (isobOp i j f)) := by dsimp only [Δ]; ring
      _ = (a - b) * (a - c) * (uk * isobOp i j f - uj * swapPoly j k (isobOp i j f)) := by
            rw [hstep1]
      _ = uk * (a - c) * ((a - b) * isobOp i j f) -
          uj * (a - b) * ((a - c) * swapPoly j k (isobOp i j f)) := by ring
      _ = uk * (a - c) * ((a - b) * isobOp i j f) -
          uj * (a - b) * swapPoly j k ((a - b) * isobOp i j f) := by rw [hterm2]
      _ = _ := by
            rw [mul_isobOp i j f]
            simp only [map_sub, map_mul, map_add, map_one, swapPoly_C,
              hsj_Xi, hsj_Xj]
            rfl
  have hLHS : M * isobOp i j (isobOp j k (isobOp i j f)) =
      (b - c) * (uj * (uk * (a - c) * (uj * f - ui * swapPoly i j f) -
          uj * (a - b) * (uk * swapPoly j k f - ui * swapPoly j k (swapPoly i j f))) +
        ui * (uk * (b - c) * (ui * swapPoly i j f - uj * f) -
          ui * (b - a) * (uk * swapPoly i j (swapPoly j k f) -
            uj * swapPoly i j (swapPoly j k (swapPoly i j f))))) := by
    have hsij_eq := congrArg (swapPoly i j) hT1
    simp only [Δ, ui, uj, uk, map_sub, map_mul, map_add, map_one, swapPoly_C,
      hsi_a, hsi_b, hsi_c, swapPoly_invol] at hsij_eq
    have hsij_T1' : Δ * swapPoly i j (isobOp j k (isobOp i j f)) =
        -(uk * (b - c) * (ui * swapPoly i j f - uj * f) -
          ui * (b - a) * (uk * swapPoly i j (swapPoly j k f) -
            uj * swapPoly i j (swapPoly j k (swapPoly i j f)))) := by
      dsimp only [Δ, ui, uj, uk] at hsij_eq ⊢
      linear_combination -hsij_eq
    have hstep := mul_isobOp i j (isobOp j k (isobOp i j f))
    calc M * isobOp i j (isobOp j k (isobOp i j f))
        = (b - c) * Δ * ((a - b) * isobOp i j (isobOp j k (isobOp i j f))) := by
            dsimp only [M]; ring
      _ = (b - c) * (uj * (Δ * isobOp j k (isobOp i j f)) -
          ui * (Δ * swapPoly i j (isobOp j k (isobOp i j f)))) := by rw [hstep]; ring
      _ = _ := by rw [hT1, hsij_T1']; ring
  have hT2 : Δ * isobOp i j (isobOp j k f) =
      uj * (a - c) * (uk * f - uj * swapPoly j k f) -
      ui * (b - c) * (uk * swapPoly i j f - ui * swapPoly i j (swapPoly j k f)) := by
    have hstep1 := mul_isobOp i j (isobOp j k f)
    have hsij_bc : swapPoly i j (b - c) = a - c := by rw [map_sub, hsi_b, hsi_c]
    have hterm2 : (a - c) * swapPoly i j (isobOp j k f) =
        swapPoly i j ((b - c) * isobOp j k f) := by rw [map_mul, hsij_bc]
    calc Δ * isobOp i j (isobOp j k f)
        = (b - c) * (a - c) * ((a - b) * isobOp i j (isobOp j k f)) := by dsimp only [Δ]; ring
      _ = (b - c) * (a - c) * (uj * isobOp j k f - ui * swapPoly i j (isobOp j k f)) := by
            rw [hstep1]
      _ = uj * (a - c) * ((b - c) * isobOp j k f) -
          ui * (b - c) * ((a - c) * swapPoly i j (isobOp j k f)) := by ring
      _ = uj * (a - c) * ((b - c) * isobOp j k f) -
          ui * (b - c) * swapPoly i j ((b - c) * isobOp j k f) := by rw [hterm2]
      _ = _ := by
            rw [mul_isobOp j k f]
            simp only [map_sub, map_mul, map_add, map_one, swapPoly_C,
              hsi_Xj, hsi_Xk]
            rfl
  have hRHS : M * isobOp j k (isobOp i j (isobOp j k f)) =
      (a - b) * (uk * (uj * (a - c) * (uk * f - uj * swapPoly j k f) -
          ui * (b - c) * (uk * swapPoly i j f - ui * swapPoly i j (swapPoly j k f))) +
        uj * (uk * (a - b) * (uj * swapPoly j k f - uk * f) -
          ui * (c - b) * (uj * swapPoly j k (swapPoly i j f) -
            ui * swapPoly j k (swapPoly i j (swapPoly j k f))))) := by
    have hsjk_eq := congrArg (swapPoly j k) hT2
    simp only [Δ, ui, uj, uk, map_sub, map_mul, map_add, map_one, swapPoly_C,
      hsj_a, hsj_b, hsj_c, swapPoly_invol] at hsjk_eq
    have hsjk_T2' : Δ * swapPoly j k (isobOp i j (isobOp j k f)) =
        -(uk * (a - b) * (uj * swapPoly j k f - uk * f) -
          ui * (c - b) * (uj * swapPoly j k (swapPoly i j f) -
            ui * swapPoly j k (swapPoly i j (swapPoly j k f)))) := by
      dsimp only [Δ, ui, uj, uk] at hsjk_eq ⊢
      linear_combination -hsjk_eq
    have hstep := mul_isobOp j k (isobOp i j (isobOp j k f))
    calc M * isobOp j k (isobOp i j (isobOp j k f))
        = (a - b) * Δ * ((b - c) * isobOp j k (isobOp i j (isobOp j k f))) := by
            dsimp only [M]; ring
      _ = (a - b) * (uk * (Δ * isobOp i j (isobOp j k f)) -
          uj * (Δ * swapPoly j k (isobOp i j (isobOp j k f)))) := by rw [hstep]; ring
      _ = _ := by rw [hT2, hsjk_T2']; ring
  rw [hLHS, hRHS, swap_braid hij hjk hik f]
  dsimp only [a, b, c, ui, uj, uk]
  ring

end Mo514650Proof

theorem OMA.solution : type_of% @OMA.S_mo_514650.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro i hi f
    exact Mo514650Proof.isobOp_quad (by simp [Fin.ext_iff]) f
  · intro i j hi hj hij f
    exact Mo514650Proof.isobOp_comm
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) f
  · intro i hi f
    exact Mo514650Proof.isobOp_braid
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) f
