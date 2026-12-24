import FormalConjectures.OEIS.«38552»
import Mathlib.FieldTheory.KummerPolynomial

/-! A reduction to the congruence observation in A038552 and the conditional
comparison conjecture in A357573. Both are only needed at even class numbers. -/

namespace OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2

open NumberField OeisA38552 Polynomial

private theorem classNum_of_poly (d : ℤ) (f : ℚ[X]) (he : X ^ 2 - C (d : ℚ) = f)
    (hi : Irreducible f) :
    classNumberOfDiscriminant d = (letI := Fact.mk hi; classNumber (AdjoinRoot f)) := by
  subst f
  unfold classNumberOfDiscriminant
  split
  · rfl
  · contradiction

private theorem hasClassNumber_of_odd_fund {k n : ℕ} (ho : Odd k)
    (hd : IsFundamentalDiscr (-k : ℤ)) (hc : classNumberOfDiscriminant (-k : ℤ) = n) :
    Squarefree k ∧ HasClassNumber k n := by
  have hodd := Nat.odd_iff.mp ho
  have hs : Squarefree k := by
    rcases isFundamentalDiscr_iff.mp hd with ⟨z, hz, _⟩ | ⟨_, _, hz⟩
    · omega
    · simpa using Int.squarefree_natAbs.mpr hz
  have hpos : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hh : Irreducible (X ^ 2 + C (k : ℚ)) := by
    simpa using (X_pow_sub_C_irreducible_of_prime Nat.prime_two
      (a := -(k : ℚ)) (fun a => by nlinarith [sq_nonneg a]))
  refine ⟨hs, hh, ?_⟩
  have pol : X ^ 2 - C (((-(k : ℤ)) : ℤ) : ℚ) = X ^ 2 + C (k : ℚ) := by
    push_cast
    rw [map_neg, sub_neg_eq_add]
  exact (classNum_of_poly _ _ pol hh).symm.trans hc

private theorem rootEq (q : ℚ) :
    (AdjoinRoot.root (X ^ 2 + C q)) ^ 2 = -algebraMap ℚ _ q := by
  apply eq_neg_of_add_eq_zero_left
  have h := AdjoinRoot.eval₂_root (X ^ 2 + C q)
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at h
  exact h

private theorem scaleRootEquiv (q : ℚ) :
    Nonempty (AdjoinRoot (X ^ 2 + C (4*q)) ≃ₐ[ℚ] AdjoinRoot (X ^ 2 + C q)) := by
  refine ⟨?_⟩
  let f := X ^ 2 + C q
  let g := X ^ 2 + C (4 * q)
  let fwd : AdjoinRoot g →ₐ[ℚ] AdjoinRoot f :=
    AdjoinRoot.liftAlgHom g (Algebra.ofId ℚ _) ((2:ℚ) • AdjoinRoot.root f) (by
      simp only [g, eval₂_add, eval₂_pow, eval₂_X, eval₂_C,
        Algebra.smul_def, mul_pow]
      rw [rootEq]
      let φ := algebraMap ℚ (AdjoinRoot f)
      change φ 2 ^ 2 * -φ q + φ (4*q) = 0
      rw [← map_pow, ← map_neg, ← map_mul, ← map_add, ← map_zero φ]
      congr 1
      ring)
  let rev : AdjoinRoot f →ₐ[ℚ] AdjoinRoot g :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ _) ((1/2:ℚ) • AdjoinRoot.root g) (by
      simp only [f, eval₂_add, eval₂_pow, eval₂_X, eval₂_C,
        Algebra.smul_def, mul_pow]
      rw [rootEq]
      let φ := algebraMap ℚ (AdjoinRoot g)
      change φ (1/2) ^ 2 * -φ (4*q) + φ q = 0
      rw [← map_pow, ← map_neg, ← map_mul, ← map_add, ← map_zero φ]
      congr 1
      ring)
  apply AlgEquiv.ofAlgHom fwd rev <;> apply AdjoinRoot.algHom_ext <;>
    simp [fwd, rev, smul_smul]

private theorem classNumber_mul_four {k n : ℕ} (hpos : 0 < k) (hclass : HasClassNumber k n) :
    classNumberOfDiscriminant (-(4 * (k : ℤ))) = n := by
  obtain ⟨hf, hclass⟩ := hclass
  have hg : Irreducible (X ^ 2 + C (4 * (k : ℚ))) := by
    have : (0 : ℚ) < k := by exact_mod_cast hpos
    simpa using (X_pow_sub_C_irreducible_of_prime Nat.prime_two
      (a := -(4*(k : ℚ))) (fun a => by nlinarith [sq_nonneg a]))
  have pol : X ^ 2 - C (((-(4 * (k : ℤ))) : ℤ) : ℚ) = X ^ 2 + C (4*(k : ℚ)) := by
    push_cast
    rw [map_neg, sub_neg_eq_add]
  let _ := Fact.mk hf
  let _ := Fact.mk hg
  obtain ⟨e⟩ := scaleRootEquiv k
  have same := Fintype.card_congr (ClassGroup.mulEquiv
    (RingOfIntegers.mapRingEquiv e.toRingEquiv)).toEquiv
  exact (classNum_of_poly _ _ pol hg).trans (same.trans hclass)

private theorem radicand_to_discriminant {k n : ℕ} (hs : Squarefree k) (hc : HasClassNumber k n) :
    ∃ D : ℕ, k ≤ D ∧ IsFundamentalDiscr (-(D : ℤ)) ∧
      classNumberOfDiscriminant (-(D : ℤ)) = n := by
  have hi : Squarefree (-(k : ℤ)) := Int.squarefree_natAbs.mp (by simpa using hs)
  have hf := isFundamentalDiscr_quadFundDisc hi (by omega : -(k : ℤ) ≠ 1)
  by_cases h : (-(k : ℤ)) % 4 = 1
  · refine ⟨k, le_rfl, by simpa [quadFundDisc, h] using hf, ?_⟩
    obtain ⟨hq, hc⟩ := hc
    have pol : X ^ 2 - C (((-(k : ℤ)) : ℤ) : ℚ) = X ^ 2 + C (k : ℚ) := by
      push_cast
      rw [map_neg, sub_neg_eq_add]
    exact (classNum_of_poly _ _ pol hq).trans hc
  · refine ⟨4*k, by omega, ?_, ?_⟩
    · simpa [quadFundDisc, h] using hf
    · simpa using classNumber_mul_four (Nat.pos_of_ne_zero hs.ne_zero) hc

private theorem greatestRadicand_exists {n k e : ℕ}
    (hk : IsGreatest {m : ℕ | Odd m ∧ IsFundamentalDiscr (-m : ℤ) ∧
      classNumberOfDiscriminant (-m : ℤ) = n} k)
    (he : IsGreatest {m : ℕ | Even m ∧ IsFundamentalDiscr (-m : ℤ) ∧
      classNumberOfDiscriminant (-m : ℤ) = n} e) : ∃ r, IsA038552 n r := by
  classical
  let P := fun t : ℕ => Squarefree t ∧ HasClassNumber t n
  have hbound : ∀ t, P t → t ≤ max k e := by
    intro t ht
    obtain ⟨D, htD, hfund, hclass⟩ := radicand_to_discriminant ht.1 ht.2
    rcases Nat.even_or_odd D with hEven | hOdd
    · exact htD.trans ((he.2 ⟨hEven, hfund, hclass⟩).trans (le_max_right _ _))
    · exact htD.trans ((hk.2 ⟨hOdd, hfund, hclass⟩).trans (le_max_left _ _))
  have hpk : P k := hasClassNumber_of_odd_fund hk.1.1 hk.1.2.1 hk.1.2.2
  let r := Nat.findGreatest P (max k e)
  refine ⟨r, Nat.findGreatest_spec (le_max_left k e) hpk, ?_⟩
  intro m hm _
  exact Nat.le_findGreatest (hbound m hm) hm

private theorem radicand_to_odd_discriminant {r n : ℕ} (hr : IsA038552 n r) (hmod : r % 4 = 3) :
    Odd r ∧ IsFundamentalDiscr (-(r : ℤ)) ∧ classNumberOfDiscriminant (-(r : ℤ)) = n := by
  obtain ⟨⟨hs, hh⟩, _⟩ := hr
  refine ⟨⟨r / 2, by omega⟩, isFundamentalDiscr_iff.mpr (.inr ⟨by omega, by omega, ?_⟩), ?_⟩
  · simpa only [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast] using hs
  · obtain ⟨hi, he⟩ := hh
    exact (classNum_of_poly _ _ (by simp) hi).trans he

/-- The residue modulo four implied by A038552's observed residue 19 modulo 24. -/
def H1 : Prop := ∀ n r : ℕ, Even n → IsA038552 n r → r % 4 = 3

/-- The comparison in A357573, conditional on the A038552 radicand's residue. -/
def H2 : Prop := ∀ n r e : ℕ, Even n → IsA038552 n r → r % 4 = 3 →
    IsGreatest {m : ℕ | Even m ∧ IsFundamentalDiscr (-m : ℤ) ∧
      classNumberOfDiscriminant (-m : ℤ) = n} e → e < r

theorem main : H1 → H2 → type_of% @OeisA38552.largestEven_lt_largestOdd_negFundDisc := by
  intro hres hcompare n k e hn hk he
  obtain ⟨r, hr⟩ := greatestRadicand_exists hk he
  have hmod := hres n r hn hr
  exact (hcompare n r e hn hr hmod he).trans_le (hk.2 (radicand_to_odd_discriminant hr hmod))

end OMA.R_OeisA38552_largestEven_lt_largestOdd_negFundDisc_R2
