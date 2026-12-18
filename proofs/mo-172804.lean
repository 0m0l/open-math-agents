import OMAStatements.S_mo_172804
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

namespace OMA.PrimeHadamard

open Matrix
open scoped BigOperators

theorem weightSum {m : ℕ} (hm : Even m) :
    ∑ j : Fin m, (2 : ZMod 3) ^ (m - 1 - j.val) = 0 := by
  let w (j : Fin m) : ZMod 3 := 2 ^ (m - 1 - j.val)
  change ∑ j, w j = 0
  rw [← Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin m)) w]
  have hw (j : Fin m) : w (Fin.revPerm j) = (2 : ZMod 3) ^ j.val := by
    change (2 : ZMod 3) ^ (m - 1 - j.rev.val) = _
    rw [Fin.val_rev]
    congr 1
    have := j.isLt
    omega
  simp_rw [hw]
  rw [Fin.sum_univ_eq_sum_range]
  have hpow : (2 : ZMod 3) ^ m = 1 := by
    obtain ⟨k, hk⟩ := hm
    rw [hk, ← two_mul, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow]
  have hgeom := geom_sum_mul (2 : ZMod 3) m
  rwa [show (2 - 1 : ZMod 3) = 1 by decide, mul_one, hpow, sub_self] at hgeom

theorem rowPrimeResidue {m : ℕ} (hm : 6 < m)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : OMA.S_mo_172804.IsHadamard H)
    {last i : Fin m} (hlast : ∀ j, H last j = 1) (hi : i ≠ last)
    (hp : (OMA.S_mo_172804.binVal (H i)).Prime) :
    (OMA.S_mo_172804.binVal (H i) : ZMod 3) ≠ 0 := by
  have hsum : ∑ j, H i j = 0 := by
    have h := congr_fun (congr_fun hH.2 i) last
    simpa [Matrix.mul_apply, Matrix.one_apply, hi, hlast] using h
  -- Each one contributes at least one to the binary value.
  have hbound : (m : ℤ) ≤ 2 * (OMA.S_mo_172804.binVal (H i) : ℤ) := by
    rw [OMA.S_mo_172804.binVal, Nat.cast_sum, Finset.mul_sum]
    calc
      (m : ℤ) = ∑ j, (H i j + 1) := by simp [Finset.sum_add_distrib, hsum]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        rcases hH.1 i j with h | h
        · simp only [h, ite_true, Nat.cast_pow, Nat.cast_ofNat]
          have hpos : 0 < (2 : ℤ) ^ (m - 1 - j.val) := by positivity
          omega
        · norm_num [h]
  intro hz
  have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  rcases (Nat.dvd_prime hp).mp hdvd with he | he <;> omega

theorem zeroTransposeMul {m : ℕ} (hm : 0 < m) (hm3 : (m : ZMod 3) = 0)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : OMA.S_mo_172804.IsHadamard H) :
    (H.map (Int.castRingHom (ZMod 3)))ᵀ * H.map (Int.castRingHom (ZMod 3)) = 0 := by
  have hH' : H.IsHadamard := Matrix.IsHadamard.of_mul_conjTranspose
    (fun i j => Unitary.mem_iff_eq_one_or_eq_neg_one.mpr (hH.1 i j))
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.2)
    (by simp [isRegular_iff_ne_zero, Nat.ne_of_gt hm])
  have hT : Hᵀ * H = (m : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH'.conjTranspose_mul
  have hc := congrArg
    (fun M : Matrix (Fin m) (Fin m) ℤ => M.map (Int.castRingHom (ZMod 3))) hT
  rw [Matrix.map_mul] at hc
  change (H.map (Int.castRingHom (ZMod 3)))ᵀ * H.map (Int.castRingHom (ZMod 3)) = _ at hc
  rw [hc]
  ext i j
  change (Int.castRingHom (ZMod 3)) (((m : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) i j) = 0
  have hz : (Int.castRingHom (ZMod 3)) (m : ℤ) = 0 :=
    (map_natCast (Int.castRingHom (ZMod 3)) m).trans hm3
  simp only [Matrix.smul_apply, Int.zsmul_eq_mul, map_mul, hz, zero_mul]

theorem squareOfNonzero : ∀ x : ZMod 3, x ≠ 0 → x * x = 1 := by decide

theorem obstruction {m : ℕ} (hm : 6 < m) (hmEven : Even m) (hm3 : (m : ZMod 3) = 0)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : OMA.S_mo_172804.IsHadamard H)
    (last : Fin m) (hlast : ∀ j, H last j = 1)
    (hprime : ∀ i ≠ last, (OMA.S_mo_172804.binVal (H i)).Prime) : False := by
  let A : Matrix (Fin m) (Fin m) (ZMod 3) := H.map (Int.castRingHom (ZMod 3))
  let w (j : Fin m) : ZMod 3 := 2 ^ (m - 1 - j.val)
  let v := A *ᵥ w
  have hA : Aᵀ * A = 0 := zeroTransposeMul (by omega) hm3 hH
  have hw : ∑ j, w j = 0 := weightSum hmEven
  -- Adding one to each sign gives twice its binary digit.
  have hv (i : Fin m) : v i = 2 * (OMA.S_mo_172804.binVal (H i) : ZMod 3) := by
    have hsum : ∑ j, (A i j * w j + w j) =
        2 * (OMA.S_mo_172804.binVal (H i) : ZMod 3) := by
      rw [OMA.S_mo_172804.binVal, Nat.cast_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rcases hH.1 i j with h | h
      · simp [A, w, h, two_mul]
      · simp [A, h]
    simpa [Finset.sum_add_distrib, v, Matrix.mulVec, dotProduct, hw] using hsum
  have hzero : v last = 0 := by
    simpa [v, Matrix.mulVec, dotProduct, A, hlast] using hw
  have hnorm : ∑ i, v i * v i = 0 := by
    calc
      ∑ i, v i * v i = v ⬝ᵥ (A *ᵥ w) := rfl
      _ = (v ᵥ* A) ⬝ᵥ w := Matrix.dotProduct_mulVec _ _ _
      _ = (w ᵥ* (Aᵀ * A)) ⬝ᵥ w := by
        rw [show v = w ᵥ* Aᵀ from (Matrix.vecMul_transpose _ _).symm, Matrix.vecMul_vecMul]
      _ = 0 := by simp [hA]
  have hterm (i : Fin m) : v i * v i = 1 - if i = last then 1 else 0 := by
    by_cases hi : i = last
    · simp [hi, hzero]
    · have hne := rowPrimeResidue hm hH hlast hi (hprime i hi)
      simpa [hi] using squareOfNonzero (v i) (by
        rw [hv]
        exact mul_ne_zero (by decide) hne)
  simp only [hterm, Finset.sum_sub_distrib] at hnorm
  simp [Finset.sum_ite_eq', hm3] at hnorm

end OMA.PrimeHadamard

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172804.main) := by
  rintro ⟨N, hex⟩
  let n := 3 * (N + 1)
  obtain ⟨H, hH, hlast, hp⟩ := hex n (by dsimp [n]; omega)
  have hm : 6 < 4 * n := by dsimp [n]; omega
  let last : Fin (4 * n) := ⟨4 * n - 1, by omega⟩
  refine OMA.PrimeHadamard.obstruction hm ⟨2 * n, by omega⟩ ?_ hH last
    (fun j => (hlast last rfl j).1) ?_
  · exact (ZMod.natCast_eq_zero_iff _ _).2 ⟨4 * (N + 1), by dsimp [n]; omega⟩
  · intro i hi
    exact (hp i (fun hv => hi (Fin.ext hv))).1
