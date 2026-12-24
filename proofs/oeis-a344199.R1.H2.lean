import OMAReductions.R_oeis_a344199_R1
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

section

open Polynomial OMA.S_oeis_a344199 IntermediateField

lemma aux {f : (ZMod 2)[X]} {m : ℕ} (h : f.natDegree < m) :
    (X ^ m + f).natDegree = m ∧ (X ^ m + f).Monic := by
  rw [← natDegree_X_pow (R := ZMod 2) m] at h
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt h).trans (natDegree_X_pow m),
    (monic_X_pow m).add_of_left (degree_lt_degree h)⟩

lemma degA {m : ℕ} (hm : 15 < m) : (PolyA 0 3 5 m).natDegree = m ∧ (PolyA 0 3 5 m).Monic :=
  aux ((by compute_degree! : _ ≤ 15).trans_lt hm)

lemma degB {m : ℕ} (hm : 15 < m) : (PolyB 0 3 5 m).natDegree = m ∧ (PolyB 0 3 5 m).Monic := by
  rw [PolyB, add_assoc]
  exact aux ((by compute_degree! : _ ≤ 15).trans_lt hm)

lemma part_ii_a {m : ℕ} (hm : 15 < m) (hB : Irreducible (PolyB 0 3 5 m)) (hc : Nat.gcd m 3 = 1) :
    Irreducible (PolyA 0 3 5 m) := by
  obtain ⟨hdegA, hmonA⟩ := degA hm
  obtain ⟨hdegB, hmonB⟩ := degB hm
  have : Fact (Irreducible (PolyB 0 3 5 m)) := ⟨hB⟩
  let L := AdjoinRoot (PolyB 0 3 5 m)
  have : Module.Finite (ZMod 2) L := (AdjoinRoot.powerBasis hB.ne_zero).finite
  let y : L := AdjoinRoot.root (PolyB 0 3 5 m)
  have hyB : aeval y (PolyB 0 3 5 m) = 0 := AdjoinRoot.aeval_eq (PolyB 0 3 5 m) ▸ AdjoinRoot.mk_self
  have hy : (y ^ 3) ^ 5 + 1 = -y ^ m := by
    rw [← pow_mul, eq_neg_iff_add_eq_zero, add_comm]
    simpa [PolyB, add_assoc] using hyB
  have hz : aeval (y ^ 3) (PolyA 0 3 5 m) = 0 := by
    simp only [PolyA, map_add, map_pow, aeval_X, map_one, hy, pow_zero, one_mul]
    ring
  have hzi : IsIntegral (ZMod 2) (y ^ 3) := .of_finite _ _
  have hy0 : y ≠ 0 := fun h => by simp [h, zero_pow (show m ≠ 0 by omega)] at hy
  have hmem := mem_adjoin_simple_self (ZMod 2) (y ^ 3)
  have hym : y ^ m ∈ (ZMod 2)⟮y ^ 3⟯ := neg_mem_iff.1 (hy ▸ add_mem (pow_mem hmem 5) (one_mem _))
  have e : (y ^ m) ^ Nat.gcdA m 3 * (y ^ 3) ^ Nat.gcdB m 3 = y := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hy0, ← Nat.gcd_eq_gcd_ab,
      hc, Nat.cast_one, zpow_one]
  have hyK := mul_mem (zpow_mem hym (Nat.gcdA m 3)) (zpow_mem hmem (Nat.gcdB m 3))
  rw [e] at hyK
  have h1 := finrank_le_of_le_right (adjoin_simple_le_iff.2 hyK)
  rw [adjoin.finrank hzi, adjoin.finrank (.of_finite (ZMod 2) y),
    ← minpoly.eq_of_irreducible_of_monic hB hyB hmonB, hdegB] at h1
  rw [eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hzi) hmonA (minpoly.dvd _ _ hz) (by omega)]
  exact minpoly.irreducible hzi

lemma part_ii_b {m p : ℕ} (hm : 15 < m) (hB : Irreducible (PolyB 0 3 5 m)) (hp : p.Prime)
    (hpm : p ∣ m) (h15 : p ∣ 15) : p * orderOf (2 : ZMod p) ∣ m := by
  obtain ⟨hdeg, hmon⟩ := degB hm
  obtain ⟨d, rfl⟩ := hpm
  obtain ⟨s, hs⟩ := h15
  set C : (ZMod 2)[X] := X ^ d + X ^ s + 1
  have hBe : PolyB 0 3 5 (p * d) = expand (ZMod 2) p C := by simp [C, PolyB, hs, ← pow_mul]
  rw [hBe] at hB hdeg hmon
  have hC := of_irreducible_expand hp.ne_zero hB
  have hd : C.natDegree = d := Nat.eq_of_mul_eq_mul_right hp.pos (by rw [← natDegree_expand, hdeg, mul_comm])
  refine mul_dvd_mul_left p (orderOf_dvd_iff_pow_eq_one.2 (by_contra fun hne => ?_))
  have : Fact (Irreducible C) := ⟨hC⟩
  have : Module.Finite (ZMod 2) (AdjoinRoot C) := (AdjoinRoot.powerBasis hC.ne_zero).finite
  have hfr : Module.finrank (ZMod 2) (AdjoinRoot C) = d := by
    rw [(AdjoinRoot.powerBasis hC.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hd]
  have : Finite (AdjoinRoot C) := Module.finite_of_finite (ZMod 2)
  let : Fintype (AdjoinRoot C) := Fintype.ofFinite _
  have hα : AdjoinRoot.root C ≠ 0 := fun h => by
    have := AdjoinRoot.aeval_eq (f := C) C
    rw [AdjoinRoot.mk_self, h] at this
    simp [C, zero_pow (show d ≠ 0 by rintro rfl; omega), zero_pow (show s ≠ 0 by rintro rfl; omega)] at this
  have hcop : Nat.Coprime p (Fintype.card (AdjoinRoot C) - 1) :=
    hp.coprime_iff_not_dvd.2 fun h => hne <| by
      rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hfr] at h
      exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).2 h).symm
  obtain ⟨w, hw⟩ := exists_pow_eq_self_of_coprime
    (hcop.coprime_dvd_right (orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one _ hα)))
  have hγ : aeval (AdjoinRoot.root C ^ w) (expand (ZMod 2) p C) = 0 := by
    rw [expand_aeval, ← pow_mul, mul_comm, pow_mul, hw, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have := minpoly.natDegree_le (A := ZMod 2) (AdjoinRoot.root C ^ w)
  rw [← minpoly.eq_of_irreducible_of_monic hB hγ hmon, hdeg, hfr] at this
  nlinarith [hp.two_le]

lemma part_ii_converse {m : ℕ} (hm : 15 < m) (h3 : 3 ∣ m) : ¬ Irreducible (PolyA 0 3 5 m) := fun hA => by
  obtain ⟨hdegA, -⟩ := degA hm
  obtain ⟨d, rfl⟩ := h3
  have hu : (X ^ d + (X ^ 5 + 1) : (ZMod 2)[X]).natDegree = d :=
    (aux ((by compute_degree! : _ ≤ 5).trans_lt (by omega))).1
  have hf : PolyA 0 3 5 (3 * d) =
      (X ^ d + (X ^ 5 + 1)) * ((X ^ d) ^ 2 - X ^ d * (X ^ 5 + 1) + (X ^ 5 + 1) ^ 2) := by
    simp only [PolyA]; ring
  obtain h | h := hA.isUnit_or_isUnit hf
  · have := natDegree_eq_zero_of_isUnit h; omega
  · have := natDegree_mul (p := X ^ d + (X ^ 5 + 1)) (fun h0 => by simp [h0] at hu; omega) h.ne_zero
    rw [← hf, hdegA, hu, natDegree_eq_zero_of_isUnit h] at this
    omega

theorem OMA.solution : OMA.R_oeis_a344199_R1.H2 := by
  intro m hm
  have h3 : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have h5 : orderOf (2 : ZMod 5) = 2 ^ (1 + 1) := orderOf_eq_prime_pow (by decide) (by decide)
  refine ⟨fun ⟨hB, hA⟩ => ?_, fun ⟨hB, h6, _⟩ => ⟨hB, part_ii_converse hm (by omega)⟩⟩
  have h3m : 3 ∣ m := by_contra fun h =>
    hA (part_ii_a hm hB (Nat.prime_three.coprime_iff_not_dvd.2 h).symm)
  exact ⟨hB, by simpa [h3] using part_ii_b hm hB Nat.prime_three h3m (by decide),
    fun h => by simpa [h5] using part_ii_b hm hB Nat.prime_five h (by decide)⟩

end
