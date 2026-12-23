import OMAStatements.S_mo_172804

open OMA.S_mo_172804
open Matrix BigOperators

namespace OMA.P_mo_172804

lemma weight_sum (m : ℕ) :
    (∑ j : Fin m, (2 : ZMod 3) ^ (m - 1 - j.val)) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, Fin.val_succ]
    have he (j : Fin m) : m - (j.val + 1) = m - 1 - j.val := by omega
    simp_rw [he]
    rw [ih, pow_succ]
    ring

lemma binary_large {m : ℕ} (d : Fin m → ℤ)
    (hd : ∀ j, d j = 1 ∨ d j = -1) (hz : ∑ j, d j = 0) (hm : 6 < m) :
    3 < binVal d := by
  have h (j : Fin m) :
      d j + 1 ≤ 2 * (if d j = 1 then (2 : ℤ) ^ (m - 1 - j.val) else 0) := by
    rcases hd j with hj | hj
    · have hp : (1 : ℤ) ≤ 2 ^ (m - 1 - j.val) := one_le_pow₀ (by norm_num)
      simp [hj]
      omega
    · simp [hj]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun j _ => h j)
  rw [Finset.sum_add_distrib, hz, zero_add, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hs
  have hc : (binVal d : ℤ) =
      ∑ j : Fin m, if d j = 1 then (2 : ℤ) ^ (m - 1 - j.val) else 0 := by
    simp [binVal, Nat.cast_sum, apply_ite]
  rw [← hc] at hs
  omega

lemma zmod_sq (x : ZMod 3) (h : x ≠ 0) : x * x = 1 := by
  revert h
  fin_cases x
  · intro hh
    exact False.elim (hh rfl)
  · intro hh
    decide
  · intro hh
    decide

end OMA.P_mo_172804

open OMA.P_mo_172804

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172804.main) := by
  rintro ⟨N, hn⟩
  let n := 3 * (N + 1) + 1
  have hnN : N ≤ n := by dsimp [n]; omega
  have hbig : 6 < 4 * n := by dsimp [n]; omega
  obtain ⟨H, ⟨hpm, horth⟩, hlast, hprime⟩ := hn n hnN
  let l : Fin (4 * n) := ⟨4 * n - 1, by omega⟩
  have hl : ∀ j, H l j = 1 := fun j => (hlast l rfl j).1
  have hncast : (↑(4 * n) : ZMod 3) = 1 := by
    push_cast
    simp only [n, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [show ((3 : ℕ) : ZMod 3) = 0 by decide]
    simp <;> decide
  have hncast' : (4 : ZMod 3) * (n : ZMod 3) = 1 := by simpa using hncast
  let A := H.map (Int.castRingHom (ZMod 3))
  have hA : A * Aᵀ = 1 := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ =>
      (M i j : ZMod 3)) horth
    simpa [A, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, apply_ite,
      Int.cast_sum, hncast'] using hh
  have hAT : Aᵀ * A = 1 := mul_eq_one_comm.mp hA
  let w : Fin (4 * n) → ZMod 3 := fun j => 2 ^ (4 * n - 1 - j.val)
  have hw : ∑ j, w j = 0 := by
    change (∑ j : Fin (4 * n), (2 : ZMod 3) ^ (4 * n - 1 - j.val)) = 0
    rw [weight_sum, show 4 * n = 2 * (2 * n) by omega, pow_mul]
    rw [show (2 : ZMod 3) ^ 2 = 1 by decide]
    simp
  have hwsq (j : Fin (4 * n)) : w j * w j = 1 := by
    dsimp [w]
    rw [← mul_pow]
    rw [show (2 : ZMod 3) * 2 = 1 by decide]
    simp
  let v := A *ᵥ w
  have hv (i : Fin (4 * n)) : v i =
      2 * (binVal (H i) : ZMod 3) := by
    change (∑ j, (A i j) * w j) = _
    have hterm (j : Fin (4 * n)) :
        A i j * w j + w j = 2 * (if H i j = 1 then w j else 0) := by
      rcases hpm i j with hj | hj <;> simp [A, hj] <;> ring
    have hs := congrArg (fun f : Fin (4 * n) → ZMod 3 => ∑ j, f j) (funext hterm)
    simp only [Finset.sum_add_distrib, hw, add_zero, ← Finset.mul_sum] at hs
    simpa [binVal, Nat.cast_sum, apply_ite, w] using hs
  have hvl : v l = 0 := by
    change (∑ j, A l j * w j) = _
    simpa [A, hl] using hw
  have hvsq (i : Fin (4 * n)) (hi : i ≠ l) : v i * v i = 1 := by
    have hiv : i.val ≠ 4 * n - 1 := fun h => hi (Fin.ext h)
    have hp := (hprime i hiv).1
    have hz : ∑ j, H i j = 0 := by
      have ht := congrArg (fun M : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ => M i l) horth
      simpa [Matrix.mul_apply, Matrix.one_apply, hi, hl] using ht
    have hb := binary_large (H i) (hpm i) hz hbig
    have hbne : (binVal (H i) : ZMod 3) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
      have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
      change 3 = binVal (H i) at he
      omega
    apply zmod_sq
    rw [hv]
    exact mul_ne_zero (by decide) hbne
  have hnorm : v ⬝ᵥ v = w ⬝ᵥ w := by
    change v ⬝ᵥ (A *ᵥ w) = _
    rw [← Matrix.dotProduct_transpose_mulVec A w v, show Aᵀ *ᵥ v = w by
      dsimp [v]; rw [Matrix.mulVec_mulVec, hAT, Matrix.one_mulVec]]
  have hr : w ⬝ᵥ w = 1 := by
    simp [dotProduct, hwsq, hncast]
  have hs : v ⬝ᵥ v + 1 = 1 := by
    have ht (i : Fin (4 * n)) : v i * v i + (if i = l then 1 else 0) = 1 := by
      by_cases hi : i = l
      · simp [hi, hvl]
      · simp [hi, hvsq i hi]
    have he := congrArg (fun f : Fin (4 * n) → ZMod 3 => ∑ i, f i) (funext ht)
    simpa [dotProduct, Finset.sum_add_distrib, hncast] using he
  rw [hnorm, hr] at hs
  exact (by decide : (1 : ZMod 3) + 1 ≠ 1) hs
