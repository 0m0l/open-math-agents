import OMAReductions.R_oeis_a267824_R1
import Mathlib

/-! The prime-square case of the Kazandzidis congruence.

The map `j ↦ p ^ 2 - j` expresses the square of each product as a product of pairs.
The shifted pair differs from the original pair by `2 * p ^ 4`, so modulo `p ^ 6`
only the sum of the inverse pair factors contributes to the difference.
-/

namespace OMA.R_oeis_a267824_R1

private def indices (p : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (p ^ 2)).filter (fun j => ¬ p ∣ j)

private lemma mem_indices {p j : ℕ} :
    j ∈ indices p ↔ (1 ≤ j ∧ j < p ^ 2) ∧ ¬ p ∣ j := by
  simp [indices]

private lemma reflect_mem {p j : ℕ} (hj : j ∈ indices p) :
    p ^ 2 - j ∈ indices p := by
  obtain ⟨⟨hj₁, hj₂⟩, hjp⟩ := mem_indices.mp hj
  refine mem_indices.mpr ⟨⟨by omega, by omega⟩, ?_⟩
  intro hd
  apply hjp
  simpa only [Nat.sub_sub_self hj₂.le] using
    Nat.dvd_sub (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) hd

private lemma prod_reflect {M : Type*} [CommMonoid M] (p : ℕ) (f : ℕ → M) :
    (∏ j ∈ indices p, f (p ^ 2 - j)) = ∏ j ∈ indices p, f j := by
  have h (j : ℕ) (hj : j ∈ indices p) : p ^ 2 - (p ^ 2 - j) = j :=
    Nat.sub_sub_self (mem_indices.mp hj).1.2.le
  exact Finset.prod_nbij' (fun j => p ^ 2 - j) (fun j => p ^ 2 - j)
    (fun _ => reflect_mem) (fun _ => reflect_mem) h h (fun _ _ => rfl)

private lemma not_dvd_of_small {p k : ℕ} (hk : 0 < k) (hkp : k < p) : ¬ p ∣ k :=
  fun hd => (not_le_of_gt hkp) (Nat.le_of_dvd hk hd)

/-- Inversion and multiplication by two permute the units modulo the prime square. -/
private lemma sum_inv_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∑ j ∈ indices p, ((j : ZMod (p ^ 2))⁻¹) ^ 2) = 0 := by
  let : NeZero (p ^ 2) := NeZero.of_pos (pow_pos hp.pos _)
  let U := (ZMod (p ^ 2))ˣ
  let u (j : ℕ) (hj : j ∈ indices p) : U :=
    ZMod.unitOfCoprime j ((hp.coprime_iff_not_dvd.mpr (mem_indices.mp hj).2).symm.pow_right 2)
  have hval (j : ℕ) (hj : j ∈ indices p) : (u j hj : ZMod (p ^ 2)).val = j :=
    ZMod.val_natCast_of_lt (mem_indices.mp hj).1.2
  let f (z : U) : ZMod (p ^ 2) := (z : ZMod (p ^ 2)) ^ 2
  have hreindex :
      (∑ j ∈ indices p, ((j : ZMod (p ^ 2))⁻¹) ^ 2) = ∑ z : U, f z⁻¹ := by
    refine Finset.sum_bij u (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a ha b hb hab
      rw [← hval a ha, ← hval b hb, hab]
    · intro z _
      let j := (z : ZMod (p ^ 2)).val
      have hjlt : j < p ^ 2 := ZMod.val_lt _
      have hjcop : j.Coprime (p ^ 2) := ZMod.val_coe_unit_coprime z
      have hjp : ¬ p ∣ j := by
        apply hp.coprime_iff_not_dvd.mp
        exact (hjcop.symm.of_dvd_left (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)))
      have hj : j ∈ indices p :=
        mem_indices.mpr ⟨⟨Nat.pos_of_ne_zero (fun he => hjp (he ▸ dvd_zero p)), hjlt⟩, hjp⟩
      exact ⟨j, hj, Units.ext (ZMod.natCast_zmod_val (z : ZMod (p ^ 2)))⟩
    · intro j hj
      change ((j : ZMod (p ^ 2))⁻¹) ^ 2 = ((↑((u j hj)⁻¹) : ZMod (p ^ 2))) ^ 2
      rw [← ZMod.inv_coe_unit]
      rfl
  rw [hreindex]
  change (∑ z : U, f ((Equiv.inv U) z)) = 0
  rw [Equiv.sum_comp]
  let two : U :=
    ZMod.unitOfCoprime 2 ((hp.coprime_iff_not_dvd.mpr
      (not_dvd_of_small (by decide) (by omega : 2 < p))).symm.pow_right 2)
  have hscale : 4 * (∑ z : U, f z) = ∑ z : U, f z := by
    rw [Finset.mul_sum]
    calc
      (∑ z : U, 4 * f z) = ∑ z : U, f ((Equiv.mulLeft two) z) := by
        apply Finset.sum_congr rfl
        intro z _
        change 4 * (z : ZMod (p ^ 2)) ^ 2 = (2 * (z : ZMod (p ^ 2))) ^ 2
        ring
      _ = ∑ z : U, f z := Equiv.sum_comp (Equiv.mulLeft two) f
  have hthree : IsUnit (3 : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < (2 : ℕ))).mpr
      (not_dvd_of_small (by decide) (by omega : 3 < p))
  apply hthree.mul_left_cancel
  rw [mul_zero]
  linear_combination hscale

private lemma prod_one_add_mul {ι R : Type*} [CommRing R] (s : Finset ι)
    (d : R) (hd : d ^ 2 = 0) (b : ι → R) :
    (∏ j ∈ s, (1 + d * b j)) = 1 + d * ∑ j ∈ s, b j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih]
    linear_combination (b j * ∑ i ∈ s, b i) * hd

private def pairFactor (p j : ℕ) : ZMod (p ^ 6) :=
  (j : ZMod (p ^ 6)) * ((p : ZMod (p ^ 6)) ^ 2 - j)

private lemma pairFactor_isUnit {p j : ℕ} (hp : p.Prime) (hj : j ∈ indices p) :
    IsUnit (pairFactor p j) := by
  have hsub : ((p : ZMod (p ^ 6)) ^ 2 - (j : ZMod (p ^ 6))) =
      ((p ^ 2 - j : ℕ) : ZMod (p ^ 6)) := by
    rw [Nat.cast_sub (mem_indices.mp hj).1.2.le, Nat.cast_pow]
  rw [pairFactor, hsub]
  exact ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr (mem_indices.mp hj).2).mul
    ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr (mem_indices.mp (reflect_mem hj)).2)

private lemma prime_pow_four_mul_sum {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p : ZMod (p ^ 6)) ^ 4 * (∑ j ∈ indices p, (pairFactor p j)⁻¹) = 0 := by
  let R := ZMod (p ^ 6)
  let T := ZMod (p ^ 2)
  let F : R →+* T := ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 6)) T
  have hFnat (n : ℕ) : F (n : R) = (n : T) := map_natCast F n
  let : NeZero (p ^ 6) := NeZero.of_pos (pow_pos hp.pos _)
  have hsmall : (p : T) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  have hmap (j : ℕ) (hj : j ∈ indices p) :
      F ((pairFactor p j)⁻¹) = -((j : T)⁻¹) ^ 2 := by
    have hmul := congrArg F (ZMod.mul_inv_of_unit _ (pairFactor_isUnit hp hj))
    rw [map_mul, map_one] at hmul
    have hFa : F (pairFactor p j) = -(j : T) ^ 2 := by
      simp only [pairFactor, map_mul, map_sub, map_pow, hFnat, hsmall]
      ring
    have hjinv : (j : T) * (j : T)⁻¹ = 1 :=
      ZMod.mul_inv_of_unit _ ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).mpr
        (mem_indices.mp hj).2)
    have hprod : F (pairFactor p j) * (-((j : T)⁻¹) ^ 2) = 1 := by
      rw [hFa, neg_mul_neg, ← mul_pow, hjinv, one_pow]
    exact (ZMod.inv_eq_of_mul_eq_one _ _ _ hmul).symm.trans (ZMod.inv_eq_of_mul_eq_one _ _ _ hprod)
  let x : R := ∑ j ∈ indices p, (pairFactor p j)⁻¹
  have hxzero : F x = 0 := by
    dsimp only [x]
    rw [map_sum, Finset.sum_congr rfl hmap, Finset.sum_neg_distrib, sum_inv_sq hp hp5, neg_zero]
  have hxcast : (x.val : T) = 0 := by
    rw [← hFnat, ZMod.natCast_zmod_val]
    exact hxzero
  have hxmod : x.val ≡ 0 [MOD p ^ 2] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_zero] using hxcast)
  obtain ⟨k, hk⟩ := Nat.modEq_zero_iff_dvd.mp hxmod
  change (p : R) ^ 4 * x = 0
  calc
    (p : R) ^ 4 * x = (p : R) ^ 6 * (k : R) := by
      rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul, Nat.cast_pow]
      ring
    _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- Reflection makes the squared products differ by a square-zero shift in each factor. -/
private lemma shifted_products_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∏ j ∈ indices p, (p ^ 2 + j)) ^ 2 ≡
      (∏ j ∈ indices p, j) ^ 2 [MOD p ^ 6] := by
  let R := ZMod (p ^ 6)
  let d : R := 2 * (p : R) ^ 4
  have hd : d ^ 2 = 0 := by
    have h : (p : R) ^ 6 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    dsimp [d]
    linear_combination (4 * (p : R) ^ 2) * h
  have hsum : d * (∑ j ∈ indices p, (pairFactor p j)⁻¹) = 0 := by
    dsimp only [d]
    rw [mul_assoc, prime_pow_four_mul_sum hp hp5, mul_zero]
  have hfactor (j : ℕ) (hj : j ∈ indices p) :
      pairFactor p j + d = pairFactor p j * (1 + d * (pairFactor p j)⁻¹) := by
    linear_combination -d * (ZMod.mul_inv_of_unit _ (pairFactor_isUnit hp hj))
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  change (∏ j ∈ indices p, ((p : R) ^ 2 + j)) ^ 2 = (∏ j ∈ indices p, (j : R)) ^ 2
  calc
    (∏ j ∈ indices p, ((p : R) ^ 2 + j)) ^ 2 =
        ∏ j ∈ indices p, (pairFactor p j + d) := by
      rw [pow_two]
      conv_lhs => arg 2; rw [← prod_reflect p (fun j => (p : R) ^ 2 + (j : R))]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      rw [Nat.cast_sub (mem_indices.mp hj).1.2.le, Nat.cast_pow]
      dsimp [pairFactor, d]
      ring
    _ = (∏ j ∈ indices p, pairFactor p j) *
        ∏ j ∈ indices p, (1 + d * (pairFactor p j)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl hfactor
    _ = ∏ j ∈ indices p, pairFactor p j := by
      rw [prod_one_add_mul _ _ hd, hsum, add_zero, mul_one]
    _ = (∏ j ∈ indices p, (j : R)) ^ 2 := by
      rw [pow_two]
      conv_rhs => arg 2; rw [← prod_reflect p (fun j => (j : R))]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      rw [pairFactor, Nat.cast_sub (mem_indices.mp hj).1.2.le, Nat.cast_pow]

private lemma product_coprime {p : ℕ} (hp : p.Prime) :
    p.Coprime (∏ j ∈ indices p, j) :=
  Nat.Coprime.prod_right fun _ hj => hp.coprime_iff_not_dvd.mpr (mem_indices.mp hj).2

private lemma shifted_products_modEq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (∏ j ∈ indices p, (p ^ 2 + j)) ≡ (∏ j ∈ indices p, j) [MOD p ^ 6] := by
  let P := ∏ j ∈ indices p, j
  let Q := ∏ j ∈ indices p, (p ^ 2 + j)
  have hsmall : Q ≡ P [MOD p] :=
    (prod_Ico_add_modEq p 2 hp le_rfl).of_dvd
      (dvd_trans (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) (dvd_pow_self _ (by decide)))
  have hsum : Q + P ≡ 2 * P [MOD p] := by
    simpa only [two_mul] using hsmall.add_right P
  have hcop : p.Coprime (Q + P) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp ((hsum.dvd_iff (dvd_refl p)).mp hd) with htwo | hP
    · exact not_dvd_of_small (by decide) (by omega : 2 < p) htwo
    · exact hp.coprime_iff_not_dvd.mp (product_coprime hp) hP
  change Q ≡ P [MOD p ^ 6]
  apply Nat.ModEq.cancel_left_of_coprime (hcop.pow_left 6)
  have hsq : Q ^ 2 ≡ P ^ 2 [MOD p ^ 6] := shifted_products_sq hp hp5
  convert hsq.add_right (Q * P) using 1 <;> ring

end OMA.R_oeis_a267824_R1

open OMA.R_oeis_a267824_R1 in
theorem OMA.solution : OMA.R_oeis_a267824_R1.H1 := by
  intro p hp hp5
  let P := ∏ j ∈ indices p, j
  let Q := ∏ j ∈ indices p, (p ^ 2 + j)
  have hid := choose_mul_step_identity p p hp.pos hp.pos
  rw [← pow_two] at hid
  change P * (2 * p ^ 2 - 1).choose (p ^ 2 - 1) = (2 * p - 1).choose (p - 1) * Q at hid
  have hQP : Q ≡ P [MOD p ^ 6] := shifted_products_modEq hp hp5
  apply Nat.ModEq.cancel_left_of_coprime ((product_coprime hp).pow_left 6)
  rw [hid, mul_comm P]
  exact hQP.mul_left _
