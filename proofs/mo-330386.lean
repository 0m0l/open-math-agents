import OMAStatements.S_mo_330386
import Mathlib

open Matrix OMA.S_mo_330386

theorem mo330386_inv (n : ℕ) (A : Matrix (Fin 3) (Fin n) ℤ)
    (hA : Function.Surjective (fun v : Fin n → ℚ => (A.map fun x => (x : ℚ)) *ᵥ v)) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ B : Matrix (Fin n) (Fin 3) ℤ,
      ∀ k i, ∑ j, A k j * B j i = if k = i then d else 0 := by
  choose v hv using fun i : Fin 3 => hA (Pi.single i 1)
  let Bq : Matrix (Fin n) (Fin 3) ℚ := fun j i => v i j
  have hBq : ∀ k i, ∑ j, (A k j : ℚ) * Bq j i = if k = i then 1 else 0 := by
    intro k i
    have := congrFun (hv i) k
    simp only [mulVec, dotProduct, Matrix.map_apply] at this
    simp only [Bq]
    rw [this]
    simp [Pi.single_apply]
  let d : ℤ := ∏ p : Fin n × Fin 3, ((Bq p.1 p.2).den : ℤ)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by
    exact_mod_cast (Bq p.1 p.2).den_nz
  have hdvd : ∀ j i, ((Bq j i).den : ℤ) ∣ d := fun j i =>
    Finset.dvd_prod_of_mem (fun p : Fin n × Fin 3 => ((Bq p.1 p.2).den : ℤ)) (Finset.mem_univ (j, i))
  let B : Matrix (Fin n) (Fin 3) ℤ := fun j i => (Bq j i).num * (d / (Bq j i).den)
  have hB : ∀ j i, ((B j i : ℤ) : ℚ) = (d : ℚ) * Bq j i := by
    intro j i
    show (((Bq j i).num * (d / (Bq j i).den) : ℤ) : ℚ) = (d : ℚ) * Bq j i
    obtain ⟨e, he⟩ := hdvd j i
    have hden : ((Bq j i).den : ℤ) ≠ 0 := by exact_mod_cast (Bq j i).den_nz
    rw [he, Int.mul_ediv_cancel_left _ hden]
    push_cast
    rw [← Rat.mul_den_eq_num (Bq j i)]
    ring
  refine ⟨d, hd, B, fun k i => ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  simp_rw [hB]
  have : ∑ j, (A k j : ℚ) * ((d : ℚ) * Bq j i) = (d : ℚ) * ∑ j, (A k j : ℚ) * Bq j i := by
    rw [Finset.mul_sum]; congr 1; funext j; ring
  rw [this, hBq]
  split_ifs <;> simp

theorem mo330386_inner (n q : ℕ) [NeZero q] (c : Fin n → ZMod q) (hc : c ≠ 0) :
    ∑ h : Fin n → ZMod q, ZMod.stdAddChar (c ⬝ᵥ h) = 0 := by
  let χ : AddChar (Fin n → ZMod q) ℂ :=
    { toFun := fun h => ZMod.stdAddChar (c ⬝ᵥ h)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by rw [dotProduct_add, AddChar.map_add_eq_mul] }
  have hχ : χ ≠ 1 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
    have hp := ZMod.isPrimitive_stdAddChar q hj
    obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp hp
    intro h
    apply ht
    have := congrArg (fun φ : AddChar (Fin n → ZMod q) ℂ => φ (Pi.single j t)) h
    simp only [χ, AddChar.coe_mk, AddChar.one_apply] at this
    rw [AddChar.mulShift_apply]
    rw [dotProduct_single, mul_comm] at this
    simpa [mul_comm] using this
  exact AddChar.sum_eq_zero_of_ne_one hχ

theorem OMA.solution : type_of% @OMA.S_mo_330386.main := by
  intro n A hA
  obtain ⟨d, hd, B, hAB⟩ := mo330386_inv n A hA
  refine ⟨d.natAbs, fun q _ hq => ?_⟩
  classical
  unfold completeSum
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.mem_filter] at ha
  obtain ⟨b, hb⟩ := ha.2
  set M := A.map fun x => (x : ZMod q)
  simp_rw [dotProduct_mulVec]
  convert mo330386_inner n q (a ᵥ* M) ?_
  intro hc
  have hc' : ∀ j, ∑ k, a k * (A k j : ZMod q) = 0 := by
    intro j
    have := congrFun hc j
    simpa [vecMul, dotProduct, M] using this
  have hda : ∀ i, (d : ZMod q) * a i = 0 := by
    intro i
    have e1 : (d : ZMod q) * a i = ∑ k, a k * ((if k = i then d else 0 : ℤ) : ZMod q) := by
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro k _ hk; simp [hk]
      · simp
    rw [e1]
    simp_rw [← hAB]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have := hc' j
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, this, zero_mul]
  have h2 : (d : ZMod q) = 0 := by
    calc (d : ZMod q) = (d : ZMod q) * (a ⬝ᵥ b) := by rw [hb, mul_one]
      _ = ∑ i, ((d : ZMod q) * a i) * b i := by
        rw [dotProduct, Finset.mul_sum]; congr 1; funext i; ring
      _ = 0 := by simp [hda]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  have := Int.natAbs_dvd_natAbs.mpr h2
  simp only [Int.natAbs_natCast] at this
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) this
  omega
