import OMAStatements.S_mo_23299

open OMA.S_mo_23299
open scoped BigOperators

namespace OMA.P_mo_23299

lemma swap_factor (j : Fin 2) (a b : ℝ) :
    b + (-1 : ℝ) ^ j.val * a =
      (-1 : ℝ) ^ j.val * (a + (-1 : ℝ) ^ j.val * b) := by
  fin_cases j <;> norm_num <;> ring

end OMA.P_mo_23299

open OMA.P_mo_23299

theorem OMA.solution : type_of% @OMA.S_mo_23299.main := by
  constructor
  · intro n k u q hq hq'
    let s := Finset.univ.filter (fun i => |u i| ≤ q)
    change |∑ i ∈ s, u i ^ k| ≤ _
    calc
      _ ≤ ∑ i ∈ s, |u i ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, q ^ k := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (Finset.mem_filter.mp hi).2 _
      _ = (s.card : ℝ) * q ^ k := by simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq _)
        exact_mod_cast (Finset.card_filter_le (Finset.univ : Finset (Fin n))
          (fun i => |u i| ≤ q)).trans_eq (by simp)
  · intro ι Ω _ _ A B flip L hA hB hL
    classical
    have hzero (p : ι → Fin 2) (hp : ¬ Even (∑ i, (p i).val)) :
        L (edgeProduct A B p) = 0 := by
      have hflip : (fun x => edgeProduct A B p (flip x)) = -edgeProduct A B p := by
        funext x
        change (∏ i, (A i (flip x) + (-1 : ℝ) ^ (p i).val * B i (flip x))) =
          -(∏ i, (A i x + (-1 : ℝ) ^ (p i).val * B i x))
        simp only [hA, hB]
        calc
          _ = ∏ i, ((-1 : ℝ) ^ (p i).val *
            (A i x + (-1 : ℝ) ^ (p i).val * B i x)) :=
              Finset.prod_congr rfl (fun i _ => swap_factor (p i) (A i x) (B i x))
          _ = _ := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
              (Nat.not_even_iff_odd.mp hp).neg_one_pow, neg_one_mul]
      have h := hL (edgeProduct A B p)
      rw [hflip, map_neg] at h
      linarith
    have hs : (∑ p : ι → Fin 2, edgeProduct A B p) =
        (2 : ℝ) ^ Fintype.card ι • (fun x => ∏ i, A i x) := by
      funext x
      simp only [Finset.sum_apply, edgeProduct, Pi.smul_apply, smul_eq_mul]
      rw [← Fintype.prod_sum (fun (i : ι) (j : Fin 2) =>
        A i x + (-1 : ℝ) ^ j.val * B i x)]
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul,
        neg_one_mul]
      have ht (i : ι) : A i x + B i x + (A i x + -B i x) = 2 * A i x := by ring
      simp only [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    calc
      _ = ∑ p : ι → Fin 2, L (edgeProduct A B p) := by
        apply Finset.sum_congr rfl
        intro p _
        split_ifs with hp
        · rfl
        · exact (hzero p hp).symm
      _ = L (∑ p : ι → Fin 2, edgeProduct A B p) := by rw [map_sum]
      _ = _ := by rw [hs, map_smul]; rfl
