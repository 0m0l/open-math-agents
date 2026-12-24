import OMAStatements.S_mo_82459
import Mathlib

namespace OMA.S_mo_82459.Aux

open OMA.S_mo_82459 Polynomial BigOperators

private lemma gram_isSymm (n : ℕ) : (gram n).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram]

private lemma quadZ_expand (n : ℕ) (v : Fin 7 → ℤ) :
    quadZ n v = 2 * (v 0 * v 1 + v 2 * v 3 + v 4 * v 5 - ((n : ℤ) + 1) * v 6 ^ 2) := by
  simp only [quadZ, Fin.sum_univ_seven, gram]
  norm_num
  ring

private lemma quadZ_even (n : ℕ) (v : Fin 7 → ℤ) : 2 ∣ quadZ n v := by
  rw [quadZ_expand]
  exact dvd_mul_right 2 _

private def swap012345 : Equiv.Perm (Fin 7) :=
  Equiv.swap (0 : Fin 7) 1 * (Equiv.swap (2 : Fin 7) 3 * Equiv.swap (4 : Fin 7) 5)

private lemma swap012345_sign : Equiv.Perm.sign swap012345 = -1 := by
  simp [swap012345, map_mul, Equiv.Perm.sign_swap (show (0 : Fin 7) ≠ 1 by decide),
    Equiv.Perm.sign_swap (show (2 : Fin 7) ≠ 3 by decide),
    Equiv.Perm.sign_swap (show (4 : Fin 7) ≠ 5 by decide)]

private lemma gram_det (n : ℕ) : (gram n).det = 2 * ((n : ℤ) + 1) := by
  let D : Matrix (Fin 7) (Fin 7) ℤ := Matrix.diagonal ![1, 1, 1, 1, 1, 1, -2 * ((n : ℤ) + 1)]
  have hsub : (gram n).submatrix swap012345 id = D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.submatrix_apply, gram, D, swap012345, Equiv.Perm.mul_apply,
        Equiv.swap_apply_def]
  have hdet_sub : ((gram n).submatrix swap012345 id).det =
      (Equiv.Perm.sign swap012345 : ℤ) * (gram n).det :=
    Matrix.det_permute swap012345 (gram n)
  rw [hsub, swap012345_sign] at hdet_sub
  have hD : D.det = -2 * ((n : ℤ) + 1) := by
    simp [D, Matrix.det_diagonal, Fin.prod_univ_seven]
  simp only [Units.val_neg, Units.val_one] at hdet_sub
  rw [hD] at hdet_sub
  linarith

private lemma quadR_expand (n : ℕ) (v : Fin 7 → ℝ) :
    quadR n v = 2 * (v 0 * v 1 + v 2 * v 3 + v 4 * v 5 - ((n : ℝ) + 1) * v 6 ^ 2) := by
  simp only [quadR, Fin.sum_univ_seven, gram]
  norm_num
  ring

private def sigBasis : Fin 7 → Fin 7 → ℝ
  | 0 => ![1, 1, 0, 0, 0, 0, 0]
  | 1 => ![0, 0, 1, 1, 0, 0, 0]
  | 2 => ![0, 0, 0, 0, 1, 1, 0]
  | 3 => ![1, -1, 0, 0, 0, 0, 0]
  | 4 => ![0, 0, 1, -1, 0, 0, 0]
  | 5 => ![0, 0, 0, 0, 1, -1, 0]
  | 6 => ![0, 0, 0, 0, 0, 0, 1]

private lemma sigBasis_li : LinearIndependent ℝ sigBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g 0 + g 3 = 0 := by
    simpa [Fin.sum_univ_seven, sigBasis] using congrFun hg 0
  have h1 : g 0 + -g 3 = 0 := by
    simpa [Fin.sum_univ_seven, sigBasis] using congrFun hg 1
  have h2 : g 1 + g 4 = 0 := by
    simpa [Fin.sum_univ_seven, sigBasis] using congrFun hg 2
  have h3 : g 1 + -g 4 = 0 := by
    simpa [Fin.sum_univ_seven, sigBasis] using congrFun hg 3
  have h4 : g 2 + g 5 = 0 := by
    simpa [Fin.sum_univ_seven, sigBasis] using congrFun hg 4
  have h5 : g 2 + -g 5 = 0 := by
    simpa [Fin.sum_univ_seven, sigBasis] using congrFun hg 5
  have h6 : g 6 = 0 := by
    simpa [Fin.sum_univ_seven, sigBasis] using congrFun hg 6
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] <;> linarith

private lemma sigBasis_pos (n : ℕ) (c : Fin 3 → ℝ) (hc : ∃ i : Fin 3, c i ≠ 0) :
    0 < quadR n (∑ i : Fin 3, c i • sigBasis ⟨i.val, by omega⟩) := by
  rw [quadR_expand]
  have hval : 2 * ((∑ i : Fin 3, c i • sigBasis ⟨i.val, by omega⟩) 0 *
      (∑ i : Fin 3, c i • sigBasis ⟨i.val, by omega⟩) 1 +
      (∑ i : Fin 3, c i • sigBasis ⟨i.val, by omega⟩) 2 *
      (∑ i : Fin 3, c i • sigBasis ⟨i.val, by omega⟩) 3 +
      (∑ i : Fin 3, c i • sigBasis ⟨i.val, by omega⟩) 4 *
      (∑ i : Fin 3, c i • sigBasis ⟨i.val, by omega⟩) 5 -
      ((n : ℝ) + 1) * (∑ i : Fin 3, c i • sigBasis ⟨i.val, by omega⟩) 6 ^ 2) =
      2 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) := by
    simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sigBasis,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.cons_val]
    norm_num; ring
  rw [hval]
  rcases hc with ⟨i, hi⟩
  fin_cases i
  · change c 0 ≠ 0 at hi; nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
  · change c 1 ≠ 0 at hi; nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
  · change c 2 ≠ 0 at hi; nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]

private lemma sigBasis_neg (n : ℕ) (c : Fin 4 → ℝ) (hc : ∃ j : Fin 4, c j ≠ 0) :
    quadR n (∑ j : Fin 4, c j • sigBasis ⟨j.val + 3, by omega⟩) < 0 := by
  rw [quadR_expand]
  have hval : 2 * ((∑ j : Fin 4, c j • sigBasis ⟨j.val + 3, by omega⟩) 0 *
      (∑ j : Fin 4, c j • sigBasis ⟨j.val + 3, by omega⟩) 1 +
      (∑ j : Fin 4, c j • sigBasis ⟨j.val + 3, by omega⟩) 2 *
      (∑ j : Fin 4, c j • sigBasis ⟨j.val + 3, by omega⟩) 3 +
      (∑ j : Fin 4, c j • sigBasis ⟨j.val + 3, by omega⟩) 4 *
      (∑ j : Fin 4, c j • sigBasis ⟨j.val + 3, by omega⟩) 5 -
      ((n : ℝ) + 1) * (∑ j : Fin 4, c j • sigBasis ⟨j.val + 3, by omega⟩) 6 ^ 2) =
      -2 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + ((n : ℝ) + 1) * c 3 ^ 2) := by
    simp only [Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sigBasis,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.head_cons, Matrix.cons_val]
    norm_num; ring
  rw [hval]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases hc with ⟨j, hj⟩
  fin_cases j
  · change c 0 ≠ 0 at hj; nlinarith [sq_pos_of_ne_zero hj, sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]
  · change c 1 ≠ 0 at hj; nlinarith [sq_pos_of_ne_zero hj, sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]
  · change c 2 ≠ 0 at hj; nlinarith [sq_pos_of_ne_zero hj, sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]
  · change c 3 ≠ 0 at hj; nlinarith [sq_pos_of_ne_zero hj, sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), sq_nonneg (c 3)]

private lemma dualLat_int_coord (n : ℕ) (w : dualLat n) (i : Fin 7) (hi : i ≠ 6) :
    ∃ z : ℤ, w.1 i = (z : ℚ) := by
  fin_cases i
  · rcases w.2 (Pi.single 1 1) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simpa [Fin.sum_univ_seven, gram, Pi.single_apply] using hz
  · rcases w.2 (Pi.single 0 1) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simpa [Fin.sum_univ_seven, gram, Pi.single_apply] using hz
  · rcases w.2 (Pi.single 3 1) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simpa [Fin.sum_univ_seven, gram, Pi.single_apply] using hz
  · rcases w.2 (Pi.single 2 1) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simpa [Fin.sum_univ_seven, gram, Pi.single_apply] using hz
  · rcases w.2 (Pi.single 5 1) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simpa [Fin.sum_univ_seven, gram, Pi.single_apply] using hz
  · rcases w.2 (Pi.single 4 1) with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simpa [Fin.sum_univ_seven, gram, Pi.single_apply] using hz
  · exact absurd rfl hi

private lemma dualLat_last_coord (n : ℕ) (w : dualLat n) :
    ∃ z : ℤ, (2 * ((n : ℚ) + 1)) * w.1 6 = (z : ℚ) := by
  rcases w.2 (Pi.single 6 1) with ⟨z, hz⟩
  refine ⟨-z, ?_⟩
  simp only [Fin.sum_univ_seven, gram, Pi.single_apply] at hz
  norm_num at hz
  push_cast at hz ⊢
  linarith

private noncomputable def discHom (n : ℕ) : dualLat n →+ ZMod (2 * (n + 1)) where
  toFun w := (⌊(2 * ((n : ℚ) + 1)) * w.1 6⌋ : ZMod (2 * (n + 1)))
  map_zero' := by simp
  map_add' a b := by
    rcases dualLat_last_coord n a with ⟨za, hza⟩
    rcases dualLat_last_coord n b with ⟨zb, hzb⟩
    have hsum : (2 * ((n : ℚ) + 1)) * (a + b).1 6 = ((za + zb : ℤ) : ℚ) := by
      change (2 * ((n : ℚ) + 1)) * (a.1 6 + b.1 6) = _
      push_cast; linarith
    rw [hsum, hza, hzb, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast]
    push_cast; rfl

private lemma discHom_surj (n : ℕ) : Function.Surjective (discHom n) := by
  intro k
  let m : ℚ := 2 * ((n : ℚ) + 1)
  have hm : m ≠ 0 := by positivity
  let wv : Fin 7 → ℚ := Pi.single 6 ((k.val : ℚ) / m)
  have hw : wv ∈ dualLat n := by
    intro v
    refine ⟨-(k.val : ℤ) * v 6, ?_⟩
    simp only [Fin.sum_univ_seven, gram, wv, Pi.single_apply]
    norm_num
    field_simp [hm]
    simp only [m]
    push_cast
    ring
  refine ⟨⟨wv, hw⟩, ?_⟩
  change (⌊m * wv 6⌋ : ZMod (2 * (n + 1))) = k
  have hval : m * wv 6 = ((k.val : ℤ) : ℚ) := by
    simp only [wv, Pi.single_eq_same]
    field_simp [hm]
    norm_cast
  rw [hval, Int.floor_intCast]
  exact_mod_cast ZMod.natCast_zmod_val k

private lemma discHom_ker (n : ℕ) : (discHom n).ker = stdLatInDual n := by
  ext w
  constructor
  · intro hw i
    by_cases hi : i = 6
    · subst hi
      rcases dualLat_last_coord n w with ⟨z, hz⟩
      change (⌊(2 * ((n : ℚ) + 1)) * w.1 6⌋ : ZMod (2 * (n + 1))) = 0 at hw
      rw [hz, Int.floor_intCast] at hw
      have hdvd : ((2 * (n + 1) : ℕ) : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z _).mp hw
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hm : (2 * ((n : ℚ) + 1)) ≠ 0 := by positivity
      have hzq : (z : ℚ) = (2 * ((n : ℚ) + 1)) * (q : ℚ) := by
        rw [hq]; push_cast; ring
      have : (2 * ((n : ℚ) + 1)) * w.1 6 = (2 * ((n : ℚ) + 1)) * (q : ℚ) := hz.trans hzq
      exact mul_left_cancel₀ hm this
    · exact dualLat_int_coord n w i hi
  · intro hw
    rcases hw 6 with ⟨z, hz⟩
    change (⌊(2 * ((n : ℚ) + 1)) * w.1 6⌋ : ZMod (2 * (n + 1))) = 0
    have hval : (2 * ((n : ℚ) + 1)) * w.1 6 = (((2 * (n + 1) : ℕ) : ℤ) * z : ℚ) := by
      rw [hz]; push_cast; ring
    rw [hval, show (((2 * (n + 1) : ℕ) : ℤ) * z : ℚ) = ((((2 * (n + 1) : ℕ) : ℤ) * z : ℤ) : ℚ) by
      push_cast; rfl, Int.floor_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_right _ _)

private lemma discGroup_iso (n : ℕ) :
    Nonempty ((dualLat n) ⧸ (stdLatInDual n) ≃+ ZMod (2 * (n + 1))) :=
  ⟨(QuotientAddGroup.quotientAddEquivOfEq (discHom_ker n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (discHom n) (discHom_surj n))⟩

private lemma non_isometric {n₁ n₂ : ℕ}
    (h : ∃ M : Matrix (Fin 7) (Fin 7) ℤ, IsUnit M.det ∧ M.transpose * gram n₁ * M = gram n₂) :
    n₁ = n₂ := by
  rcases h with ⟨M, hM, heq⟩
  have hdet := congrArg Matrix.det heq
  simp only [Matrix.det_mul, Matrix.det_transpose, gram_det] at hdet
  have hsq : M.det * M.det = 1 := by
    rcases Int.isUnit_iff.mp hM with h1 | h1 <;> rw [h1] <;> norm_num
  have h1 : (M.det * M.det) * (2 * ((n₁ : ℤ) + 1)) = 2 * ((n₂ : ℤ) + 1) := by linarith
  rw [hsq, one_mul] at h1; linarith

-- Part 2: Euler recurrence m * p(m) = sum_{k=1}^m sigma_1(k) * p(m - k)

private def removeCopies (m j t : ℕ) (lam : Nat.Partition m) (ht : t ≤ lam.parts.count j) :
    Nat.Partition (m - j * t) where
  parts := lam.parts - Multiset.replicate t j
  parts_pos := fun hx => lam.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)
  parts_sum := by
    have hle : Multiset.replicate t j ≤ lam.parts := by
      rw [Multiset.le_iff_count]
      intro a
      rw [Multiset.count_replicate]
      split_ifs with ha
      · subst ha; exact ht
      · exact Nat.zero_le _
    have h := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, lam.parts_sum] at h
    rw [mul_comm] at h; omega

private def addCopies (m j t : ℕ) (hj : 1 ≤ j) (hjt : j * t ≤ m)
    (μ : Nat.Partition (m - j * t)) :
    {lam : Nat.Partition m // t ≤ lam.parts.count j} :=
  ⟨{ parts := μ.parts + Multiset.replicate t j
     parts_pos := fun hx => by
       rcases Multiset.mem_add.mp hx with h1 | h2
       · exact μ.parts_pos h1
       · rw [(Multiset.eq_of_mem_replicate h2)]; omega
     parts_sum := by
       rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, μ.parts_sum, mul_comm]
       exact Nat.sub_add_cancel (by rw [mul_comm]; exact hjt) },
   by
     rw [Multiset.count_add, Multiset.count_replicate_self]
     omega⟩

private lemma card_count_ge (m j t : ℕ) (hj : 1 ≤ j) (hjt : j * t ≤ m) :
    Fintype.card {lam : Nat.Partition m // t ≤ lam.parts.count j} = partCard (m - j * t) := by
  unfold partCard
  apply Fintype.card_congr
  refine
    { toFun := fun x => removeCopies m j t x.1 x.2
      invFun := addCopies m j t hj hjt
      left_inv := fun x => by
        apply Subtype.ext
        apply Nat.Partition.ext
        change (x.1.parts - Multiset.replicate t j) + Multiset.replicate t j = x.1.parts
        have hle : Multiset.replicate t j ≤ x.1.parts := by
          rw [Multiset.le_iff_count]
          intro a; rw [Multiset.count_replicate]
          split_ifs with ha
          · subst ha; exact x.2
          · exact Nat.zero_le _
        exact Multiset.sub_add_cancel hle
      right_inv := fun μ => by
        apply Nat.Partition.ext
        change (μ.parts + Multiset.replicate t j) - Multiset.replicate t j = μ.parts
        exact Multiset.add_sub_cancel_right }

private lemma part_count_le_div {m j : ℕ} (hj : 1 ≤ j) (lam : Nat.Partition m) :
    lam.parts.count j ≤ m / j := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hle : Multiset.replicate (lam.parts.count j) j ≤ lam.parts := by
    rw [Multiset.le_iff_count]
    intro a; rw [Multiset.count_replicate]
    split_ifs with ha
    · subst ha; exact le_rfl
    · exact Nat.zero_le _
  have hs : (Multiset.replicate (lam.parts.count j) j).sum ≤ lam.parts.sum := by
    have hsum := congrArg Multiset.sum (Multiset.sub_add_cancel hle)
    rw [Multiset.sum_add] at hsum
    omega
  rw [Multiset.sum_replicate, smul_eq_mul, lam.parts_sum] at hs
  exact hs

private lemma euler_recurrence (m : ℕ) :
    m * partCard m = ∑ k ∈ Finset.Icc 1 m, sigma1 k * partCard (m - k) := by
  by_cases hm : m = 0
  · subst hm; simp
  have h1 : m * partCard m =
      ∑ lam : Nat.Partition m, ∑ j ∈ Finset.Icc 1 m, j * lam.parts.count j := by
    rw [partCard, mul_comm, show Fintype.card (Nat.Partition m) * m = ∑ _ : Nat.Partition m, m by
      simp [Finset.sum_const, smul_eq_mul]]
    apply Finset.sum_congr rfl
    intro lam _
    have hs : lam.parts.sum = ∑ j ∈ lam.parts.toFinset, lam.parts.count j * j := by
      induction lam.parts using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.sum_cons, ih, Multiset.toFinset_cons]
        by_cases ha : a ∈ t.toFinset
        · rw [Finset.insert_eq_of_mem ha,
            ← Finset.add_sum_erase t.toFinset (fun j => (a ::ₘ t).count j * j) ha,
            ← Finset.add_sum_erase t.toFinset (fun j => t.count j * j) ha,
            Multiset.count_cons_self, add_mul, one_mul]
          have hsum_eq : ∑ k ∈ t.toFinset.erase a, (a ::ₘ t).count k * k =
              ∑ k ∈ t.toFinset.erase a, t.count k * k := by
            apply Finset.sum_congr rfl; intro k hk
            rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hk).1]
          rw [hsum_eq]; ring
        · rw [Finset.sum_insert ha, Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using ha),
            zero_add, one_mul]
          congr 1; apply Finset.sum_congr rfl; intro k hk
          rw [Multiset.count_cons_of_ne (show k ≠ a from fun h => ha (h ▸ hk))]
    conv_lhs => rw [← lam.parts_sum]
    rw [hs]
    have hsub : lam.parts.toFinset ⊆ Finset.Icc 1 m := by
      intro j hj
      rw [Multiset.mem_toFinset] at hj
      refine Finset.mem_Icc.mpr ⟨lam.parts_pos hj, ?_⟩
      have := Multiset.le_sum_of_mem hj
      rw [lam.parts_sum] at this
      exact this
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro j _; ring
    · intro j _ hj
      rw [Multiset.mem_toFinset] at hj
      simp [Multiset.count_eq_zero.mpr hj]
  rw [h1, Finset.sum_comm]
  have h2 : ∑ j ∈ Finset.Icc 1 m, ∑ lam : Nat.Partition m, j * lam.parts.count j =
      ∑ j ∈ Finset.Icc 1 m, ∑ t ∈ Finset.Icc 1 (m / j), j * partCard (m - j * t) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hcnt : ∀ lam : Nat.Partition m,
        lam.parts.count j = ∑ t ∈ Finset.Icc 1 (m / j), if t ≤ lam.parts.count j then 1 else 0 := by
      intro lam
      rw [Finset.sum_boole, Nat.cast_id]
      have hset : (Finset.Icc 1 (m / j)).filter (fun t => t ≤ lam.parts.count j) =
          Finset.Icc 1 (lam.parts.count j) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_Icc]
        have := part_count_le_div hj1 lam
        omega
      rw [hset, Nat.card_Icc]; omega
    conv_lhs => arg 2; ext lam; rw [hcnt lam, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    have ht_le : t ≤ m / j := (Finset.mem_Icc.mp ht).2
    have hjt : j * t ≤ m := by
      rw [Nat.le_div_iff_mul_le (by omega)] at ht_le
      linarith
    rw [← Finset.mul_sum, Finset.sum_boole, Nat.cast_id, ← card_count_ge m j t hj1 hjt, ← Fintype.card_subtype]
  rw [h2]
  have h3 : ∑ j ∈ Finset.Icc 1 m, ∑ t ∈ Finset.Icc 1 (m / j), j * partCard (m - j * t) =
      ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ k.divisors, j * partCard (m - k) := by
    let S₁ : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 m).sigma (fun j => Finset.Icc 1 (m / j)) |>.map
        ⟨fun p => (p.1, p.2), fun a b h => by cases a; cases b; cases h; rfl⟩
    let S₂ : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 m).sigma (fun k => k.divisors) |>.map
        ⟨fun p => (p.1, p.2), fun a b h => by cases a; cases b; cases h; rfl⟩
    have hs1 : ∑ j ∈ Finset.Icc 1 m, ∑ t ∈ Finset.Icc 1 (m / j), j * partCard (m - j * t) =
        ∑ p ∈ S₁, p.1 * partCard (m - p.1 * p.2) := by
      rw [Finset.sum_map, Finset.sum_sigma]; rfl
    have hs2 : ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ k.divisors, j * partCard (m - k) =
        ∑ p ∈ S₂, p.2 * partCard (m - p.1) := by
      rw [Finset.sum_map, Finset.sum_sigma]; rfl
    rw [hs1, hs2]
    apply Finset.sum_bij (fun p _ => (p.1 * p.2, p.1))
    · intro p hp
      simp only [S₁, S₂, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc,
        Nat.mem_divisors, Function.Embedding.coeFn_mk] at hp ⊢
      rcases hp with ⟨⟨j, t⟩, ⟨⟨hj1, hjm⟩, ⟨ht1, htm⟩⟩, rfl⟩
      have hjt : j * t ≤ m := by
        rw [Nat.le_div_iff_mul_le (by omega)] at htm; linarith
      refine ⟨⟨j * t, j⟩, ⟨⟨by nlinarith, hjt⟩, ⟨dvd_mul_right j t, by nlinarith⟩⟩, rfl⟩
    · intro a ha b hb hab
      simp only [S₁, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc,
        Function.Embedding.coeFn_mk] at ha hb
      rcases ha with ⟨⟨j1, t1⟩, ⟨⟨hj1, _⟩, _⟩, rfl⟩
      rcases hb with ⟨⟨j2, t2⟩, ⟨⟨hj2, _⟩, _⟩, rfl⟩
      simp only [Prod.mk.injEq] at hab
      rcases hab with ⟨hmul, hjeq⟩
      have hj_eq : j1 = j2 := hjeq; subst hj_eq
      change j1 * t1 = j1 * t2 at hmul
      have ht : t1 = t2 := Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le zero_lt_one hj2) hmul
      subst ht; rfl
    · intro q hq
      simp only [S₁, S₂, Finset.mem_map, Finset.mem_sigma, Finset.mem_Icc,
        Nat.mem_divisors, Function.Embedding.coeFn_mk] at hq ⊢
      rcases hq with ⟨⟨k, j⟩, ⟨⟨hk1, hkm⟩, ⟨hjk, hk0⟩⟩, rfl⟩
      have hj1 : 1 ≤ j := Nat.pos_of_dvd_of_pos hjk (Nat.pos_of_ne_zero (by omega))
      have hjm : j ≤ m := (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hjk).trans hkm
      have ht_mul : j * (k / j) = k := Nat.mul_div_cancel' hjk
      have ht1 : 1 ≤ k / j := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hjk) hj1
      have htm : k / j ≤ m / j := Nat.div_le_div_right hkm
      exact ⟨(j, k / j), ⟨⟨j, k / j⟩, ⟨⟨hj1, hjm⟩, ⟨ht1, htm⟩⟩, rfl⟩, by dsimp only; exact Prod.ext ht_mul rfl⟩
    · intro p _; rfl
  rw [h3]
  apply Finset.sum_congr rfl
  intro k _
  rw [sigma1, Finset.sum_mul]

-- Part 3: Polynomial log identity m * coeff m L = sigma_1(m)

private lemma coeff_pow_eq_zero_of_lt {P : Polynomial ℚ} {r k : ℕ}
    (h0 : P.coeff 0 = 0) (hk : k < r) : (P ^ r).coeff k = 0 := by
  have hdvd : Polynomial.X ∣ P := by
    rw [Polynomial.X_dvd_iff]; exact h0
  have hdvd_r : Polynomial.X ^ r ∣ P ^ r := pow_dvd_pow_of_dvd hdvd r
  rcases hdvd_r with ⟨R, hR⟩
  rw [hR, Polynomial.coeff_X_pow_mul']
  simp [not_le.mpr hk]

private lemma log_coeff_eq_sigma1 (m : ℕ) (hm : 1 ≤ m) :
    let Q : Polynomial ℚ := ∑ k ∈ Finset.Icc 1 m, Polynomial.C (partCard k : ℚ) * Polynomial.X ^ k
    let L : Polynomial ℚ := ∑ r ∈ Finset.Icc 1 m,
      Polynomial.C ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) * Q ^ r
    (m : ℚ) * L.coeff m = (sigma1 m : ℚ) := by
  intro Q L
  let P : Polynomial ℚ := 1 + Q
  let S : Polynomial ℚ := ∑ k ∈ Finset.Icc 1 m, Polynomial.C (sigma1 k : ℚ) * Polynomial.X ^ (k - 1)
  have hQ0 : Q.coeff 0 = 0 := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    apply Finset.sum_eq_zero
    intro k hk
    have : 0 ≠ k := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [this]
  have hP0 : P.coeff 0 = 1 := by simp [P, hQ0]
  have hP_coeff : ∀ k : ℕ, k ≤ m → P.coeff k = (partCard k : ℚ) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [hP0]
      have : partCard 0 = 1 := by
        unfold partCard
        exact Fintype.card_unique
      simp [this]
    · simp only [P, Q, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hk0,
        ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hnot
        exfalso; exact hnot (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
  have hdL : Polynomial.derivative L =
      (∑ j ∈ Finset.range m, (-Q) ^ j) * Polynomial.derivative P := by
    have hdP : Polynomial.derivative P = Polynomial.derivative Q := by
      simp [P]
    rw [hdP]
    simp only [L, map_sum, Polynomial.derivative_C_mul]
    rw [Finset.sum_mul]
    have hbij : ∑ r ∈ Finset.Icc 1 m,
        Polynomial.C ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) * Polynomial.derivative (Q ^ r) =
        ∑ r ∈ Finset.Icc 1 m, (-Q) ^ (r - 1) * Polynomial.derivative Q := by
      apply Finset.sum_congr rfl
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr0 : (r : ℚ) ≠ 0 := by positivity
      have hdp : Polynomial.derivative (Q ^ r) = (r : Polynomial ℚ) * Q ^ (r - 1) * Polynomial.derivative Q := by
        have hrm : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hrm, Polynomial.derivative_pow_succ]
        rw [show ((r - 1 : ℕ) : ℚ) + 1 = (r : ℚ) by norm_cast; omega, Polynomial.C_eq_natCast]
      rw [hdp]
      have hc : Polynomial.C ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) * (r : Polynomial ℚ) =
          Polynomial.C ((-1 : ℚ) ^ (r - 1)) := by
        rw [show (r : Polynomial ℚ) = Polynomial.C (r : ℚ) by simp, ← map_mul]
        congr 1; field_simp [hr0]
      rw [show Polynomial.C ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) *
            ((r : Polynomial ℚ) * Q ^ (r - 1) * Polynomial.derivative Q) =
            (Polynomial.C ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) * (r : Polynomial ℚ)) *
              Q ^ (r - 1) * Polynomial.derivative Q by ring, hc]
      rw [show (-Q) ^ (r - 1) = Polynomial.C ((-1 : ℚ) ^ (r - 1)) * Q ^ (r - 1) by
        rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg, ← map_pow]]
    rw [hbij]
    apply Finset.sum_bij (fun r _ => r - 1)
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_range]; omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r _; rfl
  have hgeom : P * (∑ j ∈ Finset.range m, (-Q) ^ j) = 1 - (-Q) ^ m := by
    have hPQ : P = 1 - (-Q) := by simp [P]
    rw [hPQ]
    have h := geom_sum_mul (-Q) m
    linear_combination -h
  have hPL : ∀ k : ℕ, k < m → (P * Polynomial.derivative L).coeff k = (Polynomial.derivative P).coeff k := by
    intro k hk
    rw [hdL, ← mul_assoc, hgeom, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_mul]
    have hzero : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, ((-Q) ^ m).coeff x.1 * (Polynomial.derivative P).coeff x.2 = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hx1 : x.1 < m := by
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx; omega
      have hneg0 : (-Q).coeff 0 = 0 := by simp [hQ0]
      rw [coeff_pow_eq_zero_of_lt hneg0 hx1, zero_mul]
    rw [hzero, sub_zero]
  have hPS : ∀ k : ℕ, k < m → (P * S).coeff k = (Polynomial.derivative P).coeff k := by
    intro k hk
    rw [Polynomial.coeff_derivative, hP_coeff (k + 1) (by omega)]
    have heul : ((k + 1 : ℕ) : ℚ) * (partCard (k + 1) : ℚ) =
        ∑ i ∈ Finset.Icc 1 (k + 1), (sigma1 i : ℚ) * (partCard (k + 1 - i) : ℚ) := by
      exact_mod_cast euler_recurrence (k + 1)
    rw [show (partCard (k + 1) : ℚ) * ((k : ℚ) + 1) = ((k + 1 : ℕ) : ℚ) * (partCard (k + 1) : ℚ) by
      push_cast; ring, heul]
    rw [mul_comm P S, Polynomial.coeff_mul]
    have hS_coeff : ∀ j : ℕ, j < m → S.coeff j = (sigma1 (j + 1) : ℚ) := by
      intro j hj
      simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single (j + 1)]
      · simp
      · intro i hi hne
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have : j ≠ i - 1 := by omega
        simp [this]
      · intro hnot
        exfalso; exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    symm
    apply Finset.sum_bij (fun i _ => (i - 1, k + 1 - i))
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; dsimp only; omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      simp only [Prod.mk.injEq] at hab; omega
    · intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      exact ⟨x.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext <;> dsimp <;> omega⟩
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [hS_coeff (i - 1) (by omega), hP_coeff (k + 1 - i) (by omega),
        show i - 1 + 1 = i by omega]
  have hdiff : ∀ k : ℕ, k < m → (P * (Polynomial.derivative L - S)).coeff k = 0 := by
    intro k hk
    rw [mul_sub, Polynomial.coeff_sub, hPL k hk, hPS k hk, sub_self]
  have heq : ∀ k : ℕ, k < m → (Polynomial.derivative L - S).coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have h0 := hdiff k hk
      rw [Polynomial.coeff_mul] at h0
      have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, P.coeff x.1 * (Polynomial.derivative L - S).coeff x.2 =
          P.coeff 0 * (Polynomial.derivative L - S).coeff k := by
        rw [Finset.sum_eq_single (0, k)]
        · intro x hx hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          have hx2 : x.2 < k := by
            by_contra hge
            have : x.1 = 0 ∧ x.2 = k := by omega
            exact hne (Prod.ext this.1 this.2)
          rw [ih x.2 hx2 (by omega), mul_zero]
        · intro hnot
          exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))
      rw [hsplit, hP0, one_mul] at h0
      exact h0
  have hlast := heq (m - 1) (by omega)
  rw [Polynomial.coeff_sub, Polynomial.coeff_derivative] at hlast
  have hSm : S.coeff (m - 1) = (sigma1 m : ℚ) := by
    simp only [S, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro i hi hne
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have : m - 1 ≠ i - 1 := by omega
      simp [this]
    · intro hnot
      exfalso; exact hnot (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)
  rw [hSm, show m - 1 + 1 = m by omega, sub_eq_zero] at hlast
  have hmcast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
    rw [Nat.cast_sub hm]; simp
  rw [hmcast] at hlast
  linarith

-- Part 4: Multinomial expansion connecting L.coeff m to gsSum m

private lemma card_fiber_multiset {r : ℕ} (s : Multiset ℕ) (hs : s.card = r) :
    ((Fintype.piFinset (fun _ : Fin r => s.toFinset)).filter
      (fun f => Multiset.map f Finset.univ.val = s)).card *
      (∏ k ∈ s.toFinset, Nat.factorial (s.count k)) = Nat.factorial r := by
  let L : List ℕ := s.toList
  have hLlen : L.length = r := by simp [L, hs]
  let f₀ : Fin r → ℕ := fun i => L.get (i.cast hLlen.symm)
  have hf₀_map : Multiset.map f₀ Finset.univ.val = s := by
    have hfin : (Finset.univ : Finset (Fin r)).val = (List.finRange r : Multiset (Fin r)) := by
      simp [Fin.univ_def]
    have hof : (List.finRange r).map f₀ = L := by
      apply List.ext_getElem
      · simp [hLlen]
      · intro i h1 h2; simp [f₀]
    rw [hfin, Multiset.map_coe, hof]
    exact Multiset.coe_toList s
  let T := {f : Fin r → ℕ // Multiset.map f Finset.univ.val = s}
  let Stab := {τ : Equiv.Perm (Fin r) // ∀ i : Fin r, f₀ (τ i) = f₀ i}
  have hstab_card : Fintype.card Stab = ∏ k ∈ s.toFinset, Nat.factorial (s.count k) := by
    let equiv : Stab ≃ ∀ k : s.toFinset, Equiv.Perm {i : Fin r // f₀ i = k.1} :=
      { toFun := fun τ k =>
          { toFun := fun i => ⟨τ.1 i.1, by rw [τ.2, i.2]⟩
            invFun := fun i => ⟨τ.1.symm i.1, by
              have h := τ.2 (τ.1.symm i.1); simp at h; rw [← h, i.2]⟩
            left_inv := fun i => Subtype.ext (τ.1.symm_apply_apply i.1)
            right_inv := fun i => Subtype.ext (τ.1.apply_symm_apply i.1) }
        invFun := fun g =>
          ⟨{ toFun := fun i => (g ⟨f₀ i, by
                 rw [Multiset.mem_toFinset, ← hf₀_map]
                 exact Multiset.mem_map_of_mem f₀ (Finset.mem_univ i)⟩ ⟨i, rfl⟩).1
             invFun := fun i => ((g ⟨f₀ i, by
                 rw [Multiset.mem_toFinset, ← hf₀_map]
                 exact Multiset.mem_map_of_mem f₀ (Finset.mem_univ i)⟩).symm ⟨i, rfl⟩).1
             left_inv := fun i => by
               set k : s.toFinset := ⟨f₀ i, by
                 rw [Multiset.mem_toFinset, ← hf₀_map]
                 exact Multiset.mem_map_of_mem f₀ (Finset.mem_univ i)⟩
               have hfk : f₀ (g k ⟨i, rfl⟩).1 = k.1 := (g k ⟨i, rfl⟩).2
               have hmem_j : f₀ (g k ⟨i, rfl⟩).1 ∈ s.toFinset := by
                 exact hfk.symm ▸ k.property
               change ((g ⟨f₀ (g k ⟨i, rfl⟩).1, hmem_j⟩).symm ⟨(g k ⟨i, rfl⟩).1, rfl⟩).1 = i
               have hgen : ∀ (k' : s.toFinset) (hk' : f₀ (g k ⟨i, rfl⟩).1 = k'.1),
                   ((g k').symm ⟨(g k ⟨i, rfl⟩).1, hk'⟩).1 =
                   ((g ⟨f₀ (g k ⟨i, rfl⟩).1, hmem_j⟩).symm ⟨(g k ⟨i, rfl⟩).1, rfl⟩).1 := by
                 intro k' hk'; have : k' = ⟨f₀ (g k ⟨i, rfl⟩).1, hmem_j⟩ := Subtype.ext hk'.symm; subst this; rfl
               rw [← hgen k hfk]
               exact congrArg Subtype.val ((g k).symm_apply_apply ⟨i, rfl⟩)
             right_inv := fun i => by
               set k : s.toFinset := ⟨f₀ i, by
                 rw [Multiset.mem_toFinset, ← hf₀_map]
                 exact Multiset.mem_map_of_mem f₀ (Finset.mem_univ i)⟩
               have hfk : f₀ ((g k).symm ⟨i, rfl⟩).1 = k.1 := ((g k).symm ⟨i, rfl⟩).2
               have hmem_j : f₀ ((g k).symm ⟨i, rfl⟩).1 ∈ s.toFinset := by
                 exact hfk.symm ▸ k.property
               change (g ⟨f₀ ((g k).symm ⟨i, rfl⟩).1, hmem_j⟩ ⟨((g k).symm ⟨i, rfl⟩).1, rfl⟩).1 = i
               have hgen : ∀ (k' : s.toFinset) (hk' : f₀ ((g k).symm ⟨i, rfl⟩).1 = k'.1),
                   (g k' ⟨((g k).symm ⟨i, rfl⟩).1, hk'⟩).1 =
                   (g ⟨f₀ ((g k).symm ⟨i, rfl⟩).1, hmem_j⟩ ⟨((g k).symm ⟨i, rfl⟩).1, rfl⟩).1 := by
                 intro k' hk'; have : k' = ⟨f₀ ((g k).symm ⟨i, rfl⟩).1, hmem_j⟩ := Subtype.ext hk'.symm; subst this; rfl
               rw [← hgen k hfk]
               exact congrArg Subtype.val ((g k).apply_symm_apply ⟨i, rfl⟩) },
           fun i => (g ⟨f₀ i, _⟩ ⟨i, rfl⟩).2⟩
        left_inv := fun τ => by
          apply Subtype.ext; ext i; rfl
        right_inv := fun g => by
          funext k; ext i
          have hmem_i : f₀ i.1 ∈ s.toFinset := by rw [i.2]; exact k.2
          have hgen : ∀ (k' : s.toFinset) (hk' : f₀ i.1 = k'.1),
              ((g k') ⟨i.1, hk'⟩).1 = ((g ⟨f₀ i.1, hmem_i⟩) ⟨i.1, rfl⟩).1 := by
            intro k' hk'
            have : k' = ⟨f₀ i.1, hmem_i⟩ := Subtype.ext hk'.symm
            subst this; rfl
          dsimp only [Equiv.coe_fn_mk]; exact congrArg Fin.val (hgen k i.2).symm }
    rw [Fintype.card_congr equiv, Fintype.card_pi]
    simp only [Fintype.card_perm]
    rw [← Finset.prod_coe_sort s.toFinset (fun k => Nat.factorial (s.count k))]
    apply Finset.prod_congr rfl
    intro k _
    congr 1
    have hc : s.count k.1 = (Finset.univ.filter (fun i : Fin r => f₀ i = k.1)).card := by
      have hcm := Multiset.count_map (f := f₀) (s := Finset.univ.val) (b := k.1)
      rw [hf₀_map] at hcm; rw [hcm]
      change (Multiset.filter (fun a => k.1 = f₀ a) Finset.univ.val).card = (Finset.univ.filter (fun i : Fin r => f₀ i = k.1)).card
      change (Finset.univ.filter (fun a => k.1 = f₀ a)).card = (Finset.univ.filter (fun i : Fin r => f₀ i = k.1)).card
      congr 1; ext i; simp [eq_comm]
    rw [Fintype.card_subtype, hc]
  have hsurj : ∀ f : T, ∃ σ : Equiv.Perm (Fin r), f₀ ∘ σ = f.1 := by
    intro f
    have hcnt : ∀ k : ℕ, (Finset.univ.filter (fun i : Fin r => f.1 i = k)).card =
        (Finset.univ.filter (fun i : Fin r => f₀ i = k)).card := by
      intro k
      have h1 : Multiset.count k (Multiset.map f.1 Finset.univ.val) =
          Multiset.count k (Multiset.map f₀ Finset.univ.val) := by
        rw [f.2, hf₀_map]
      have hcard : ∀ g : Fin r → ℕ, (Multiset.map g Finset.univ.val).count k =
          (Finset.univ.filter (fun i : Fin r => g i = k)).card := fun g => by
        rw [Multiset.count_map]; change (Finset.univ.filter (fun i : Fin r => k = g i)).card = _; congr 1; ext i; simp [eq_comm]
      rw [← hcard f.1, ← hcard f₀]; exact h1
    have heq_fiber : ∀ k : ℕ, Nonempty ({i : Fin r // f.1 i = k} ≃ {i : Fin r // f₀ i = k}) := by
      intro k
      exact ⟨Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using hcnt k)⟩
    let ef : ∀ k : ℕ, {i : Fin r // f.1 i = k} ≃ {i : Fin r // f₀ i = k} :=
      fun k => Classical.choice (heq_fiber k)
    let σ : Equiv.Perm (Fin r) :=
      { toFun := fun i => (ef (f.1 i) ⟨i, rfl⟩).1
        invFun := fun i => ((ef (f₀ i)).symm ⟨i, rfl⟩).1
        left_inv := fun i => by
          have h1 : f₀ (ef (f.1 i) ⟨i, rfl⟩).1 = f.1 i := (ef (f.1 i) ⟨i, rfl⟩).2
          change ((ef (f₀ (ef (f.1 i) ⟨i, rfl⟩).1)).symm ⟨(ef (f.1 i) ⟨i, rfl⟩).1, rfl⟩).1 = i
          have hstep : ∀ (k : ℕ) (hk : f₀ (ef (f.1 i) ⟨i, rfl⟩).1 = k)
              (hjk : f₀ (ef (f.1 i) ⟨i, rfl⟩).1 = k),
              ((ef k).symm ⟨(ef (f.1 i) ⟨i, rfl⟩).1, hjk⟩).1 =
              ((ef (f₀ (ef (f.1 i) ⟨i, rfl⟩).1)).symm ⟨(ef (f.1 i) ⟨i, rfl⟩).1, rfl⟩).1 := by
            intro k hk _; subst hk; rfl
          rw [← hstep (f.1 i) h1 h1]
          exact congrArg Subtype.val ((ef (f.1 i)).symm_apply_apply ⟨i, rfl⟩)
        right_inv := fun i => by
          have h1 : f.1 ((ef (f₀ i)).symm ⟨i, rfl⟩).1 = f₀ i := ((ef (f₀ i)).symm ⟨i, rfl⟩).2
          change (ef (f.1 ((ef (f₀ i)).symm ⟨i, rfl⟩).1) ⟨((ef (f₀ i)).symm ⟨i, rfl⟩).1, rfl⟩).1 = i
          have hstep : ∀ (k : ℕ) (hk : f.1 ((ef (f₀ i)).symm ⟨i, rfl⟩).1 = k),
              (ef k ⟨((ef (f₀ i)).symm ⟨i, rfl⟩).1, hk⟩).1 =
              (ef (f.1 ((ef (f₀ i)).symm ⟨i, rfl⟩).1) ⟨((ef (f₀ i)).symm ⟨i, rfl⟩).1, rfl⟩).1 := by
            intro k hk; subst hk; rfl
          rw [← hstep (f₀ i) h1]
          exact congrArg Subtype.val ((ef (f₀ i)).apply_symm_apply ⟨i, rfl⟩) }
    refine ⟨σ, ?_⟩
    funext i
    exact (ef (f.1 i) ⟨i, rfl⟩).2
  have hbij_perm : Equiv.Perm (Fin r) ≃ T × Stab := by
    let rep : T → Equiv.Perm (Fin r) := fun f => Classical.choose (hsurj f)
    have hrep : ∀ f : T, f₀ ∘ rep f = f.1 := fun f => Classical.choose_spec (hsurj f)
    refine
      { toFun := fun σ =>
          let f : T := ⟨f₀ ∘ σ, by
            have : Multiset.map (f₀ ∘ σ) Finset.univ.val =
                Multiset.map f₀ (Multiset.map σ Finset.univ.val) := (Multiset.map_map _ _ _).symm
            rw [this]
            have hperm : Multiset.map σ Finset.univ.val = Finset.univ.val := by
              change (Finset.univ.map σ.toEmbedding).val = Finset.univ.val
              simp
            rw [hperm, hf₀_map]⟩
          (f, ⟨σ * (rep f).symm, fun i => by
            change f₀ (σ ((rep f).symm i)) = f₀ i
            change f₀ ((σ * (rep f).symm) i) = f₀ i
            exact (congrFun (hrep f) ((rep f).symm i)).symm.trans (congrArg f₀ ((rep f).apply_symm_apply i))⟩)
        invFun := fun p => p.2.1 * rep p.1
        left_inv := fun σ => by
          dsimp only; rw [mul_assoc, ← Equiv.Perm.inv_def, inv_mul_cancel, mul_one]
        right_inv := fun ⟨f, τ⟩ => by
          have hperm_proof : Multiset.map (f₀ ∘ ⇑(τ.1 * rep f)) Finset.univ.val = s := by
            rw [← Multiset.map_map]
            have hperm : Multiset.map ⇑(τ.1 * rep f) Finset.univ.val = Finset.univ.val := by
              change (Finset.univ.map (τ.1 * rep f).toEmbedding).val = Finset.univ.val
              simp
            rw [hperm, hf₀_map]
          have hf_eq : (⟨f₀ ∘ ⇑(τ.1 * rep f), hperm_proof⟩ : T) = f := by
            apply Subtype.ext; funext i
            change f₀ (τ.1 (rep f i)) = f.1 i
            rw [τ.2 (rep f i)]
            exact congrFun (hrep f) i
          refine Prod.ext hf_eq ?_
          apply Subtype.ext
          change (τ.1 * rep f) * (rep ⟨f₀ ∘ ⇑(τ.1 * rep f), hperm_proof⟩).symm = τ.1
          rw [congrArg rep hf_eq, mul_assoc, ← Equiv.Perm.inv_def, mul_inv_cancel, mul_one] }
  haveI : Fintype T := Fintype.ofEquiv
    {f : Fin r → ℕ // f ∈ (Fintype.piFinset (fun _ : Fin r => s.toFinset)).filter
      (fun f => Multiset.map f Finset.univ.val = s)}
    { toFun := fun f => ⟨f.1, (Finset.mem_filter.mp f.2).2⟩
      invFun := fun f => ⟨f.1, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => by
        rw [Multiset.mem_toFinset]; have hpack : ∃ g : Fin r → ℕ, g = f.1 ∧ Multiset.map g Finset.univ.val = s := ⟨f.1, rfl, f.2⟩; rcases hpack with ⟨g, hg, hgm⟩; rw [← hg]; exact hgm ▸ Multiset.mem_map_of_mem g (Finset.mem_val.mpr (Finset.mem_univ i)), f.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hT_card : Fintype.card T =
      ((Fintype.piFinset (fun _ : Fin r => s.toFinset)).filter
        (fun f => Multiset.map f Finset.univ.val = s)).card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    refine
      { toFun := fun f => ⟨f.1, Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i => by
            rw [Multiset.mem_toFinset]
            have hpack : ∃ g : Fin r → ℕ, g = f.1 ∧ Multiset.map g Finset.univ.val = s := ⟨f.1, rfl, f.2⟩
            rcases hpack with ⟨g, hg, hgm⟩
            rw [← hg]; exact hgm ▸ Multiset.mem_map_of_mem g (Finset.mem_val.mpr (Finset.mem_univ i)), f.2⟩⟩
        invFun := fun f => ⟨f.1, (Finset.mem_filter.mp f.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have htot := Fintype.card_congr hbij_perm
  rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_prod, hT_card, hstab_card] at htot
  exact htot.symm

private lemma coeff_Q_pow_gen (M d r : ℕ) (hd : d ≤ M) :
    let Q : Polynomial ℚ := ∑ k ∈ Finset.Icc 1 M, Polynomial.C (partCard k : ℚ) * Polynomial.X ^ k
    (Q ^ r).coeff d =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 M),
        if (∑ i : Fin r, f i) = d then ∏ i : Fin r, (partCard (f i) : ℚ) else 0 := by
  intro Q
  induction r generalizing d with
  | zero =>
    simp only [pow_zero, Polynomial.coeff_one, Finset.univ_eq_empty, Finset.sum_empty,
      Finset.prod_empty]
    have huniq : Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 M) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_singleton, Fintype.mem_piFinset, IsEmpty.forall_iff, true_iff]; exact Subsingleton.elim f Fin.elim0
    rw [huniq, Finset.sum_singleton]
    by_cases h0 : d = 0 <;> simp [h0, eq_comm]
  | succ r ih =>
    rw [pow_succ', Polynomial.coeff_mul]
    have hQcoeff : ∀ k : ℕ, Q.coeff k =
        if k ∈ Finset.Icc 1 M then (partCard k : ℚ) else 0 := by
      intro k
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : k ∈ Finset.Icc 1 M
      · rw [if_pos hk, Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hnot; exact absurd hk hnot
      · rw [if_neg hk]
        apply Finset.sum_eq_zero
        intro j hj
        have hne : k ≠ j := fun h => hk (h ▸ hj)
        simp [hne]
    have hleft : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d, Q.coeff x.1 * (Q ^ r).coeff x.2 =
        ∑ k ∈ Finset.Icc 1 M, if k ≤ d then
          (partCard k : ℚ) * ∑ g ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 M),
            (if (∑ i : Fin r, g i) = d - k then ∏ i : Fin r, (partCard (g i) : ℚ) else 0)
        else 0 := by
      have hs1 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d, Q.coeff x.1 * (Q ^ r).coeff x.2 =
          ∑ k ∈ Finset.range (d + 1), Q.coeff k * (Q ^ r).coeff (d - k) := by
        apply Finset.sum_bij (fun x _ => x.1)
        · intro x hx; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx; rw [Finset.mem_range]; omega
        · intro a ha b hb hab
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
          exact Prod.ext hab (by omega)
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨(k, d - k), Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le (Nat.le_of_lt_succ hk)), rfl⟩
        · intro x hx; rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx; congr 2; omega
      rw [hs1]
      calc ∑ k ∈ Finset.range (d + 1), Q.coeff k * (Q ^ r).coeff (d - k)
          = ∑ k ∈ (Finset.range (d + 1)).filter (fun k => k ∈ Finset.Icc 1 M),
              (partCard k : ℚ) * (Q ^ r).coeff (d - k) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro k _
            by_cases hm : k ∈ Finset.Icc 1 M
            · simp [hm, hQcoeff k]
            · simp [hm, hQcoeff k]
        _ = ∑ k ∈ (Finset.Icc 1 M).filter (· ≤ d),
              (partCard k : ℚ) * (Q ^ r).coeff (d - k) := by
            congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
        _ = ∑ k ∈ Finset.Icc 1 M, if k ≤ d then
              (partCard k : ℚ) * ∑ g ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 M),
                (if (∑ i : Fin r, g i) = d - k then ∏ i : Fin r, (partCard (g i) : ℚ) else 0)
            else 0 := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro k _
            by_cases hkd : k ≤ d
            · rw [if_pos hkd, if_pos hkd, ih (d - k) (by omega)]
            · rw [if_neg hkd, if_neg hkd]
    rw [hleft]
    have hpull0 : ∀ k : ℕ, (if k ≤ d then (partCard k : ℚ) * ∑ g ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 M), (if (∑ i : Fin r, g i) = d - k then ∏ i : Fin r, (partCard (g i) : ℚ) else 0) else 0) = if k ≤ d then ∑ g ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 M), (partCard k : ℚ) * (if (∑ i : Fin r, g i) = d - k then ∏ i : Fin r, (partCard (g i) : ℚ) else 0) else 0 := fun k => by split_ifs <;> simp [Finset.mul_sum]
    simp_rw [hpull0]
    have hpull : ∀ k ∈ Finset.Icc 1 M,
        (if k ≤ d then
          ∑ g ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 M),
            (partCard k : ℚ) * (if (∑ i : Fin r, g i) = d - k then ∏ i : Fin r, (partCard (g i) : ℚ) else 0)
         else 0) =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 M),
          if k + ∑ i : Fin r, g i = d then
            (partCard k : ℚ) * ∏ i : Fin r, (partCard (g i) : ℚ)
          else 0 := by
      intro k _
      by_cases hkd : k ≤ d
      · rw [if_pos hkd]
        apply Finset.sum_congr rfl; intro g _
        by_cases he : (∑ i : Fin r, g i) = d - k
        · rw [if_pos he, if_pos (by omega)]
        · rw [if_neg he, if_neg (by omega), mul_zero]
      · rw [if_neg hkd]
        symm; apply Finset.sum_eq_zero; intro g _
        rw [if_neg (by omega)]
    calc ∑ k ∈ Finset.Icc 1 M,
          (if k ≤ d then
            ∑ g ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 M),
              (partCard k : ℚ) * (if (∑ i : Fin r, g i) = d - k then ∏ i : Fin r, (partCard (g i) : ℚ) else 0)
           else 0)
        = ∑ k ∈ Finset.Icc 1 M, ∑ g ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 M),
            if k + ∑ i : Fin r, g i = d then
              (partCard k : ℚ) * ∏ i : Fin r, (partCard (g i) : ℚ)
            else 0 := by
          apply Finset.sum_congr rfl; intro k hk
          have := hpull k hk
          by_cases hkd : k ≤ d
          · simp only [if_pos hkd, Finset.mul_sum] at this ⊢; exact this
          · simp only [if_neg hkd] at this ⊢; exact this
      _ = ∑ f ∈ Fintype.piFinset (fun _ : Fin (r + 1) => Finset.Icc 1 M),
            if (∑ i : Fin (r + 1), f i) = d then ∏ i : Fin (r + 1), (partCard (f i) : ℚ) else 0 := by
          rw [← Finset.sum_product']
          apply Finset.sum_bij (fun p _ => Fin.cons p.1 p.2)
          · intro p hp
            simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
            intro i; refine Fin.cases ?_ ?_ i
            · exact hp.1
            · exact hp.2
          · intro a _ b _ hab
            refine Prod.ext ?_ ?_
            · simpa using congrFun hab 0
            · funext i; simpa using congrFun hab i.succ
          · intro f hf
            simp only [Fintype.mem_piFinset] at hf
            refine ⟨(f 0, fun i => f i.succ),
              Finset.mem_product.mpr ⟨hf 0, Fintype.mem_piFinset.mpr fun i => hf i.succ⟩, ?_⟩
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          · intro p _
            simp [Fin.sum_univ_succ, Fin.prod_univ_succ]

private lemma gsSum_eq_formula (m : ℕ) (hm : 2 ≤ m) :
    gsSum m = (m : ℚ) ^ 3 * (sigma1 m : ℚ) := by
  let Q : Polynomial ℚ := ∑ k ∈ Finset.Icc 1 m, Polynomial.C (partCard k : ℚ) * Polynomial.X ^ k
  let L : Polynomial ℚ := ∑ r ∈ Finset.Icc 1 m,
    Polynomial.C ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) * Q ^ r
  have hlog : (m : ℚ) * L.coeff m = (sigma1 m : ℚ) := log_coeff_eq_sigma1 m (by omega)
  suffices hgs : L.coeff m =
      ∑ lam : Nat.Partition m,
        (-1 : ℚ) ^ (lam.parts.card - 1) * (Nat.factorial (lam.parts.card - 1) : ℚ) *
          ∏ k ∈ lam.parts.toFinset,
            (partCard k : ℚ) ^ (lam.parts.count k) / (Nat.factorial (lam.parts.count k) : ℚ) by
    have hmul : gsSum m = (m : ℚ) ^ 4 * L.coeff m := by
      rw [hgs, gsSum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro lam _; ring
    rw [hmul, show (m : ℚ) ^ 4 * L.coeff m = (m : ℚ) ^ 3 * ((m : ℚ) * L.coeff m) by ring, hlog]
  simp only [L, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  have hcard_mem : ∀ lam : Nat.Partition m, lam.parts.card ∈ Finset.Icc 1 m := by
    intro lam
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · by_contra h0
      have he : lam.parts = 0 := Multiset.card_eq_zero.mp (by omega)
      have hs := lam.parts_sum
      rw [he, Multiset.sum_zero] at hs
      omega
    · have hle : lam.parts.card ≤ lam.parts.sum := by
        calc lam.parts.card = (lam.parts.map (fun _ => 1)).sum := by simp
          _ ≤ (lam.parts.map id).sum := Multiset.sum_map_le_sum_map _ _ (fun x hx => lam.parts_pos hx)
          _ = lam.parts.sum := by simp
      rw [lam.parts_sum] at hle; exact hle
  have hr_eq : ∀ r ∈ Finset.Icc 1 m,
      ((-1 : ℚ) ^ (r - 1) / (r : ℚ)) * (Q ^ r).coeff m =
      ∑ lam ∈ Finset.univ.filter (fun lam : Nat.Partition m => lam.parts.card = r),
        (-1 : ℚ) ^ (lam.parts.card - 1) * (Nat.factorial (lam.parts.card - 1) : ℚ) *
          ∏ k ∈ lam.parts.toFinset,
            (partCard k : ℚ) ^ (lam.parts.count k) / (Nat.factorial (lam.parts.count k) : ℚ) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [coeff_Q_pow_gen m m r le_rfl]
    let S := (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 m)).filter
      (fun f => (∑ i : Fin r, f i) = m)
    have hrewrite :
        ∑ f ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 m),
          (if (∑ i : Fin r, f i) = m then ∏ i : Fin r, (partCard (f i) : ℚ) else 0) =
        ∑ f ∈ S, ∏ i : Fin r, (partCard (f i) : ℚ) := by
      rw [← Finset.sum_filter]
    rw [hrewrite]
    let toPart : ∀ f ∈ S, Nat.Partition m := fun f hf =>
      { parts := Multiset.map f Finset.univ.val
        parts_pos := fun hx => by
          rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩
          exact (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf).1) i)).1
        parts_sum := by
          change ∑ i : Fin r, f i = m
          exact (Finset.mem_filter.mp hf).2 }
    have hfiber :
        ∑ f ∈ S, ∏ i : Fin r, (partCard (f i) : ℚ) =
        ∑ lam ∈ Finset.univ.filter (fun lam : Nat.Partition m => lam.parts.card = r),
          ∑ f ∈ S.filter (fun f => Multiset.map f Finset.univ.val = lam.parts),
            ∏ i : Fin r, (partCard (f i) : ℚ) := by
      symm
      rw [← Finset.sum_biUnion]
      · apply Finset.sum_congr
        · ext f
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, _, hf, _⟩; exact hf
          · intro hf
            refine ⟨toPart f hf, ?_, hf, rfl⟩
            change (Multiset.map f Finset.univ.val).card = r
            simp
        · intro _ _; rfl
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hfa hfb
        have h1 := (Finset.mem_filter.mp hfa).2
        have h2 := (Finset.mem_filter.mp hfb).2
        exact hab (Nat.Partition.ext (h1.symm.trans h2))
    rw [hfiber, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro lam hlam
    have hlam_card : lam.parts.card = r := (Finset.mem_filter.mp hlam).2
    have hprod_const : ∀ f ∈ S.filter (fun f => Multiset.map f Finset.univ.val = lam.parts),
        ∏ i : Fin r, (partCard (f i) : ℚ) =
        ∏ k ∈ lam.parts.toFinset, (partCard k : ℚ) ^ (lam.parts.count k) := by
      intro f hf
      have hm_eq := (Finset.mem_filter.mp hf).2
      have h1 : ∏ i : Fin r, (partCard (f i) : ℚ) =
          ((Multiset.map f Finset.univ.val).map (fun k => (partCard k : ℚ))).prod := by
        rw [Multiset.map_map]; rfl
      rw [h1, hm_eq]
      have hpc : ∀ (u : Multiset ℕ), (u.map (fun k => (partCard k : ℚ))).prod =
          ∏ k ∈ u.toFinset, (partCard k : ℚ) ^ (u.count k) := by
        intro u
        induction u using Multiset.induction_on with
        | empty => simp
        | cons a t ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
          by_cases ha : a ∈ t.toFinset
          · rw [Finset.insert_eq_of_mem ha]
            conv_rhs => rw [← Finset.mul_prod_erase t.toFinset _ ha]
            rw [← Finset.mul_prod_erase t.toFinset (fun k => (partCard k : ℚ) ^ (t.count k)) ha,
              Multiset.count_cons_self, pow_succ', mul_assoc]
            congr 1; congr 1; apply Finset.prod_congr rfl; intro k hk
            have hne : k ≠ a := (Finset.mem_erase.mp hk).1
            rw [Multiset.count_cons_of_ne hne]
          · rw [Finset.prod_insert ha, Multiset.count_cons_self,
              Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using ha), pow_one]
            congr 1; apply Finset.prod_congr rfl; intro k hk
            have hne : k ≠ a := fun h => ha (h ▸ hk)
            rw [Multiset.count_cons_of_ne hne]
      exact hpc lam.parts
    rw [Finset.sum_congr rfl hprod_const, Finset.sum_const, nsmul_eq_mul]
    have hfilt_eq : S.filter (fun f => Multiset.map f Finset.univ.val = lam.parts) =
        (Fintype.piFinset (fun _ : Fin r => lam.parts.toFinset)).filter
          (fun f => Multiset.map f Finset.univ.val = lam.parts) := by
      ext f
      simp only [S, Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨_, _⟩, hm_eq⟩
        refine ⟨fun i => ?_, hm_eq⟩
        rw [Multiset.mem_toFinset, ← hm_eq]
        exact Multiset.mem_map_of_mem f (Finset.mem_univ i)
      · rintro ⟨hmem, hm_eq⟩
        refine ⟨⟨fun i => ?_, ?_⟩, hm_eq⟩
        · have h1 := Multiset.mem_toFinset.mp (hmem i)
          exact Finset.mem_Icc.mpr ⟨lam.parts_pos h1, by
            have := Multiset.le_sum_of_mem h1; rw [lam.parts_sum] at this; exact this⟩
        · change (Multiset.map f Finset.univ.val).sum = m
          rw [hm_eq, lam.parts_sum]
    rw [hfilt_eq]
    have hcnt_nat := card_fiber_multiset lam.parts hlam_card
    have hcnt_q :
        (((Fintype.piFinset (fun _ : Fin r => lam.parts.toFinset)).filter
          (fun f => Multiset.map f Finset.univ.val = lam.parts)).card : ℚ) *
          (∏ k ∈ lam.parts.toFinset, (Nat.factorial (lam.parts.count k) : ℚ)) =
        (Nat.factorial r : ℚ) := by
      exact_mod_cast hcnt_nat
    have hden_ne : (∏ k ∈ lam.parts.toFinset, (Nat.factorial (lam.parts.count k) : ℚ)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro k _; exact_mod_cast Nat.factorial_ne_zero _
    have hcard_eq :
        (((Fintype.piFinset (fun _ : Fin r => lam.parts.toFinset)).filter
          (fun f => Multiset.map f Finset.univ.val = lam.parts)).card : ℚ) =
        (Nat.factorial r : ℚ) / ∏ k ∈ lam.parts.toFinset, (Nat.factorial (lam.parts.count k) : ℚ) :=
      eq_div_of_mul_eq hden_ne hcnt_q
    have hfac : (Nat.factorial r : ℚ) = (r : ℚ) * (Nat.factorial (r - 1) : ℚ) := by
      have hrr : r = (r - 1) + 1 := by omega
      have hfn : Nat.factorial r = r * Nat.factorial (r - 1) := by
        conv_lhs => rw [hrr, Nat.factorial_succ]; rw [← hrr]
      exact_mod_cast hfn
    have hr0 : (r : ℚ) ≠ 0 := by positivity
    rw [hcard_eq, hfac, hlam_card, Finset.prod_div_distrib]
    field_simp [hr0, hden_ne]
  rw [Finset.sum_congr rfl hr_eq]
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr
    · ext lam
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, _, h⟩ => by simp, fun _ => ⟨lam.parts.card, hcard_mem lam, rfl⟩⟩
    · intro _ _; rfl
  · intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro lam ha hb
    exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)

end OMA.S_mo_82459.Aux

theorem OMA.solution : type_of% @OMA.S_mo_82459.main := by
  refine ⟨fun n _ => ⟨OMA.S_mo_82459.Aux.gram_isSymm n,
    OMA.S_mo_82459.Aux.quadZ_even n,
    OMA.S_mo_82459.Aux.gram_det n,
    by rw [OMA.S_mo_82459.Aux.gram_det n]; omega,
    ⟨OMA.S_mo_82459.Aux.sigBasis, OMA.S_mo_82459.Aux.sigBasis_li,
     OMA.S_mo_82459.Aux.sigBasis_pos n, OMA.S_mo_82459.Aux.sigBasis_neg n⟩,
    OMA.S_mo_82459.Aux.discGroup_iso n⟩,
    fun _ _ _ _ h => OMA.S_mo_82459.Aux.non_isometric h,
    fun _ _ _ _ _ h1 h2 h3 h4 h5 => ⟨by omega, by omega⟩,
    OMA.S_mo_82459.Aux.gsSum_eq_formula, ?_, ?_, ?_⟩
  · rw [OMA.S_mo_82459.Aux.gsSum_eq_formula 2 (by omega)]
    norm_num [OMA.S_mo_82459.sigma1, show (2 : ℕ).divisors = {1, 2} by decide]
  · rw [OMA.S_mo_82459.Aux.gsSum_eq_formula 3 (by omega)]
    norm_num [OMA.S_mo_82459.sigma1, show (3 : ℕ).divisors = {1, 3} by decide]
  · rw [OMA.S_mo_82459.Aux.gsSum_eq_formula 4 (by omega)]
    norm_num [OMA.S_mo_82459.sigma1, show (4 : ℕ).divisors = {1, 2, 4} by decide]
