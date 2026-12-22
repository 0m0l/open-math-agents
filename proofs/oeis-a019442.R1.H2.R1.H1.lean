import OMAReductions.R_oeis_a019442_R1_H2_R1
import Mathlib

/-!
# Paley Constructions I and II for Hadamard Matrices (`oeis-a019442.R1.H2.R1.H1`)

We prove `OMA.R_oeis_a019442_R1_H2_R1.H1`: for every odd `q > 1`, if either `4 * q - 1` or
`2 * q - 1` is a prime power `p ^ e` (`e > 0`), then there exists a Hadamard matrix of order
`4 * q`.

* **Core finite-field character sum:** For any finite field `F` of odd characteristic and
  distinct `x ≠ y` in `F`, the quadratic character `χ = quadraticChar F : F → ℤ` satisfies
  `∑ z : F, χ (x - z) * χ (y - z) = -1` via the bijection `z ↦ 1 + (y - x) * (x - z)⁻¹`
  between `{z : F // z ≠ x}` and `{t : F // t ≠ 1}`.
* **Paley I (`|F| = 4 * q - 1 ≡ 3 [MOD 4]`):** Since `χ (-1) = -1`, bordering `χ (x - y) + δ_{x,y}`
  on `Option F` yields a `(4 * q) × (4 * q)` Hadamard matrix directly.
* **Paley II (`|F| = 2 * q - 1 ≡ 1 [MOD 4]`):** Since `χ (-1) = 1`, bordering `χ (x - y)` on
  `Option F` gives a symmetric conference matrix `Q` with `Q * Qᵀ = (2 * q - 1) • I`. Replacing
  off-diagonal entries `Q i j` by `Q i j • [[1, 1], [1, -1]]` and diagonal `0`s by
  `[[1, -1], [-1, -1]]` on `Option F × Bool` yields a `(4 * q) × (4 * q)` Hadamard matrix.
-/

namespace OMA.Proof_oeis_a019442_R1_H2_R1_H1

open OMA.S_oeis_a019442

private lemma hasHadamard_of_equiv {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (hcard : Fintype.card ι = m) (M : Matrix ι ι ℤ)
    (hpm : ∀ i j, M i j = 1 ∨ M i j = -1)
    (horth : ∀ i j, ∑ k : ι, M i k * M j k = if i = j then (m : ℤ) else 0) :
    HasHadamard m := by
  let e : Fin m ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨Matrix.of (fun i j => M (e i) (e j)), fun i j => hpm (e i) (e j), ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_equiv e (fun k => M (e i) (e k) * M (e j) (e k))
    (fun u => M (e i) u * M (e j) u) (fun _ => rfl)]
  rw [horth (e i) (e j)]
  simp [e.injective.eq_iff]

section QuadChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma quadChar_pm {a : F} (ha : a ≠ 0) :
    quadraticChar F a = 1 ∨ quadraticChar F a = -1 :=
  sq_eq_one_iff.mp (quadraticChar_sq_one ha)

private lemma quadChar_mul_self {a : F} (ha : a ≠ 0) :
    quadraticChar F a * quadraticChar F a = 1 := by
  rw [← sq]
  exact quadraticChar_sq_one ha

private lemma quadChar_sum_sub_left (hF : ringChar F ≠ 2) (x : F) :
    ∑ z : F, quadraticChar F (x - z) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subLeft x) (fun z => quadraticChar F (x - z))
    (fun z => quadraticChar F z) (fun _ => rfl)]
  exact quadraticChar_sum_zero hF

private lemma quadChar_sum_sq_sub (x : F) :
    ∑ z : F, quadraticChar F (x - z) * quadraticChar F (x - z) = (Fintype.card F : ℤ) - 1 := by
  have hterm : ∀ z : F, quadraticChar F (x - z) * quadraticChar F (x - z) =
      if z = x then 0 else 1 := by
    intro z
    by_cases hzx : z = x
    · subst hzx
      simp
    · rw [if_neg hzx]
      exact quadChar_mul_self (sub_ne_zero.mpr (Ne.symm hzx))
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  have hfilt : (Finset.univ.filter fun z : F => ¬ z = x) = Finset.univ.erase x := by
    ext z
    simp [Finset.mem_erase]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

private lemma quadChar_corr_sum (hF : ringChar F ≠ 2) {x y : F} (hxy : x ≠ y) :
    ∑ z : F, quadraticChar F (x - z) * quadraticChar F (y - z) = -1 := by
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  let e : {z : F // z ≠ x} ≃ {t : F // t ≠ 1} :=
    { toFun := fun ⟨z, hz⟩ =>
        ⟨1 + (y - x) * (x - z)⁻¹, by
          intro h
          have h0 : (y - x) * (x - z)⁻¹ = 0 := by linear_combination h
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact hyx h1
          · exact sub_ne_zero.mpr hz.symm (inv_eq_zero.mp h2)⟩
      invFun := fun ⟨t, ht⟩ =>
        ⟨x - (y - x) * (t - 1)⁻¹, by
          intro h
          have h0 : (y - x) * (t - 1)⁻¹ = 0 := by linear_combination -h
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact hyx h1
          · exact sub_ne_zero.mpr ht (inv_eq_zero.mp h2)⟩
      left_inv := fun ⟨z, hz⟩ => by
        apply Subtype.ext
        have hxz : x - z ≠ 0 := sub_ne_zero.mpr hz.symm
        field_simp [hxz, hyx]
        ring
      right_inv := fun ⟨t, ht⟩ => by
        apply Subtype.ext
        have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht
        field_simp [ht1, hyx]
        ring }
  have hterm : ∀ z : {z : F // z ≠ x},
      quadraticChar F (x - z.1) * quadraticChar F (y - z.1) = quadraticChar F (e z).1 := by
    intro ⟨z, hz⟩
    have hxz : x - z ≠ 0 := sub_ne_zero.mpr hz.symm
    have heq : y - z = (x - z) * (1 + (y - x) * (x - z)⁻¹) := by
      field_simp [hxz]
      ring
    change quadraticChar F (x - z) * quadraticChar F (y - z) =
      quadraticChar F (1 + (y - x) * (x - z)⁻¹)
    rw [heq, map_mul, ← mul_assoc, quadChar_mul_self hxz, one_mul]
  have hsum1 :
      ∑ z : F, quadraticChar F (x - z) * quadraticChar F (y - z) =
        ∑ z : {z : F // z ≠ x}, quadraticChar F (x - z.1) * quadraticChar F (y - z.1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have hx0 : quadraticChar F (x - x) * quadraticChar F (y - x) = 0 := by
      simp
    rw [hx0, zero_add]
    exact Finset.sum_subtype (Finset.univ.erase x) (p := (· ≠ x))
      (fun z => by simp [Finset.mem_erase])
      (fun z => quadraticChar F (x - z) * quadraticChar F (y - z))
  have hsum2 :
      ∑ t : {t : F // t ≠ 1}, quadraticChar F t.1 =
        (∑ t : F, quadraticChar F t) - quadraticChar F 1 := by
    have hsub : ∑ t : {t : F // t ≠ 1}, quadraticChar F t.1 =
        ∑ t ∈ Finset.univ.erase (1 : F), quadraticChar F t :=
      (Finset.sum_subtype (Finset.univ.erase (1 : F)) (p := (· ≠ 1))
        (fun t => by simp [Finset.mem_erase]) (fun t => quadraticChar F t)).symm
    rw [hsub]
    have hsplit := Finset.add_sum_erase Finset.univ (fun t : F => quadraticChar F t)
      (Finset.mem_univ (1 : F))
    omega
  rw [hsum1, Fintype.sum_equiv e _ (fun t => quadraticChar F t.1) hterm, hsum2,
    quadraticChar_sum_zero hF, map_one]
  omega

private lemma quadChar_neg_one_of_mod_four_eq_three (hmod : Fintype.card F % 4 = 3) :
    quadraticChar F (-1) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff]
  simpa using hmod

private lemma quadChar_neg_one_of_mod_four_eq_one (hmod : Fintype.card F % 4 = 1) :
    quadraticChar F (-1) = 1 := by
  have hne : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [quadraticChar_one_iff_isSquare hne, FiniteField.isSquare_neg_one_iff]
  omega

private lemma paleyI {q : ℕ} (hF : ringChar F ≠ 2) (hcard : Fintype.card F = 4 * q - 1)
    (hq : 1 < q) : HasHadamard (4 * q) := by
  have hmod : Fintype.card F % 4 = 3 := by omega
  have hneg1 : quadraticChar F (-1) = -1 := quadChar_neg_one_of_mod_four_eq_three hmod
  have hskew : ∀ x y : F, quadraticChar F (y - x) = -quadraticChar F (x - y) := by
    intro x y
    rw [show y - x = (-1 : F) * (x - y) by ring, map_mul, hneg1]
    ring
  let M : Matrix (Option F) (Option F) ℤ := fun i j =>
    match i, j with
    | none, none => 1
    | none, some _ => 1
    | some _, none => -1
    | some x, some y => quadraticChar F (x - y) + if x = y then 1 else 0
  have hpm : ∀ i j, M i j = 1 ∨ M i j = -1 := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact Or.inl rfl
      | some _ => exact Or.inl rfl
    | some x =>
      cases j with
      | none => exact Or.inr rfl
      | some y =>
        by_cases hxy : x = y
        · subst hxy
          left
          simp [M]
        · have h := quadChar_pm (sub_ne_zero.mpr hxy)
          simpa [M, hxy] using h
  refine hasHadamard_of_equiv (ι := Option F) (by rw [Fintype.card_option, hcard]; omega) M hpm ?_
  intro i j
  cases i with
  | none =>
    cases j with
    | none =>
      rw [if_pos rfl, Fintype.sum_option]
      simp only [M, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      omega
    | some y =>
      rw [if_neg (by simp), Fintype.sum_option]
      simp only [M, one_mul, mul_neg, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rw [quadChar_sum_sub_left hF y]
      omega
  | some x =>
    cases j with
    | none =>
      rw [if_neg (by simp), Fintype.sum_option]
      simp only [M, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rw [quadChar_sum_sub_left hF x]
      omega
    | some y =>
      by_cases hxy : x = y
      · subst hxy
        rw [if_pos rfl]
        have hsq : ∀ k : Option F, M (some x) k * M (some x) k = 1 := by
          intro k
          rcases hpm (some x) k with h | h <;> simp [h]
        simp_rw [hsq]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, hcard, nsmul_eq_mul, mul_one]
        omega
      · rw [if_neg (by simpa using hxy), Fintype.sum_option]
        simp only [M, neg_mul, mul_neg, neg_neg, one_mul]
        have hexp : ∀ z : F,
            (quadraticChar F (x - z) + if x = z then 1 else 0) *
              (quadraticChar F (y - z) + if y = z then 1 else 0) =
            quadraticChar F (x - z) * quadraticChar F (y - z) +
              (if y = z then quadraticChar F (x - z) else 0) +
              (if x = z then quadraticChar F (y - z) else 0) := by
          intro z
          by_cases hxz : x = z
          · subst hxz
            have hyx : y ≠ x := Ne.symm hxy
            simp [hyx]
          · by_cases hyz : y = z
            · subst hyz
              simp [hxy]
            · simp [hxz, hyz]
        simp_rw [hexp, Finset.sum_add_distrib]
        have hs1 : ∑ z : F, (if y = z then quadraticChar F (x - z) else 0) =
            quadraticChar F (x - y) := by
          simp
        have hs2 : ∑ z : F, (if x = z then quadraticChar F (y - z) else 0) =
            quadraticChar F (y - x) := by
          simp
        rw [hs1, hs2, quadChar_corr_sum hF hxy, hskew x y]
        omega

private def blkA (a b : Bool) : ℤ :=
  if a && b then -1 else 1

private def blkB (a b : Bool) : ℤ :=
  if !a && !b then 1 else -1

private lemma blkA_pm (a b : Bool) : blkA a b = 1 ∨ blkA a b = -1 := by
  cases a <;> cases b <;> decide

private lemma blkB_pm (a b : Bool) : blkB a b = 1 ∨ blkB a b = -1 := by
  cases a <;> cases b <;> decide

private lemma blkA_orth (a b : Bool) :
    ∑ c : Bool, blkA a c * blkA b c = if a = b then 2 else 0 := by
  cases a <;> cases b <;> decide

private lemma blkB_orth (a b : Bool) :
    ∑ c : Bool, blkB a c * blkB b c = if a = b then 2 else 0 := by
  cases a <;> cases b <;> decide

private lemma blkAB_cancel (a b : Bool) :
    ∑ c : Bool, blkA a c * blkB b c + ∑ c : Bool, blkB a c * blkA b c = 0 := by
  cases a <;> cases b <;> decide

private lemma paleyII {q : ℕ} (hF : ringChar F ≠ 2) (hcard : Fintype.card F = 2 * q - 1)
    (hq : 1 < q) (hodd : Odd q) : HasHadamard (4 * q) := by
  have hmod : Fintype.card F % 4 = 1 := by
    rcases hodd with ⟨m, rfl⟩
    omega
  have hneg1 : quadraticChar F (-1) = 1 := quadChar_neg_one_of_mod_four_eq_one hmod
  have hsymm_chi : ∀ x y : F, quadraticChar F (y - x) = quadraticChar F (x - y) := by
    intro x y
    rw [show y - x = (-1 : F) * (x - y) by ring, map_mul, hneg1, one_mul]
  let Q : Matrix (Option F) (Option F) ℤ := fun i j =>
    match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some x, some y => quadraticChar F (x - y)
  have hQdiag : ∀ i, Q i i = 0 := by
    intro i
    cases i with
    | none => rfl
    | some x => simp [Q]
  have hQsymm : ∀ i j, Q i j = Q j i := by
    intro i j
    cases i <;> cases j
    · rfl
    · rfl
    · rfl
    · exact (hsymm_chi _ _).symm
  have hQpm : ∀ i j, i ≠ j → Q i j = 1 ∨ Q i j = -1 := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some _ => exact Or.inl rfl
    | some x =>
      cases j with
      | none => exact Or.inl rfl
      | some y =>
        exact quadChar_pm (sub_ne_zero.mpr (fun h => hij (congrArg some h)))
  have hQorth : ∀ i j, ∑ k : Option F, Q i k * Q j k =
      if i = j then (Fintype.card F : ℤ) else 0 := by
    intro i j
    cases i with
    | none =>
      cases j with
      | none =>
        rw [if_pos rfl, Fintype.sum_option]
        simp [Q]
      | some y =>
        rw [if_neg (by simp), Fintype.sum_option]
        simp only [Q, zero_mul, zero_add, one_mul]
        exact quadChar_sum_sub_left hF y
    | some x =>
      cases j with
      | none =>
        rw [if_neg (by simp), Fintype.sum_option]
        simp only [Q, mul_zero, zero_add, mul_one]
        exact quadChar_sum_sub_left hF x
      | some y =>
        by_cases hxy : x = y
        · subst hxy
          rw [if_pos rfl, Fintype.sum_option]
          simp only [Q, one_mul]
          rw [quadChar_sum_sq_sub x]
          omega
        · rw [if_neg (by simpa using hxy), Fintype.sum_option]
          simp only [Q, one_mul]
          rw [quadChar_corr_sum hF hxy]
          omega
  let H : Matrix (Option F × Bool) (Option F × Bool) ℤ := fun p r =>
    Q p.1 r.1 * blkA p.2 r.2 + if p.1 = r.1 then blkB p.2 r.2 else 0
  have hHpm : ∀ p r, H p r = 1 ∨ H p r = -1 := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      simpa [H, hQdiag] using blkB_pm a b
    · simp only [H, if_neg hij, add_zero]
      rcases hQpm i j hij with hq1 | hq1 <;> rcases blkA_pm a b with ha1 | ha1 <;>
        simp [hq1, ha1]
  have hcardH : Fintype.card (Option F × Bool) = 4 * q := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_bool, hcard]
    omega
  refine hasHadamard_of_equiv (ι := Option F × Bool) hcardH H hHpm ?_
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [Fintype.sum_prod_type]
  have hrow : ∀ k : Option F,
      ∑ c : Bool, H (i, a) (k, c) * H (j, b) (k, c) =
        (Q i k * Q j k) * (∑ c : Bool, blkA a c * blkA b c) +
          (if j = k then Q i k * (∑ c : Bool, blkA a c * blkB b c) else 0) +
          (if i = k then Q j k * (∑ c : Bool, blkB a c * blkA b c) else 0) +
          (if i = k ∧ j = k then ∑ c : Bool, blkB a c * blkB b c else 0) := by
    intro k
    have hpt : ∀ c : Bool,
        H (i, a) (k, c) * H (j, b) (k, c) =
          (Q i k * Q j k) * (blkA a c * blkA b c) +
            (if j = k then Q i k * (blkA a c * blkB b c) else 0) +
            (if i = k then Q j k * (blkB a c * blkA b c) else 0) +
            (if i = k ∧ j = k then blkB a c * blkB b c else 0) := by
      intro c
      dsimp only [H]
      by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk] <;> ring
    simp_rw [hpt, Finset.sum_add_distrib]
    by_cases hik : i = k <;> by_cases hjk : j = k <;>
      simp [hik, hjk] <;> ring
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hQorth i j, blkA_orth a b, blkB_orth a b]
  have hs1 : ∑ k : Option F, (if j = k then Q i k * ∑ c : Bool, blkA a c * blkB b c else 0) =
      Q i j * ∑ c : Bool, blkA a c * blkB b c := by
    simp
  have hs2 : ∑ k : Option F, (if i = k then Q j k * ∑ c : Bool, blkB a c * blkA b c else 0) =
      Q j i * ∑ c : Bool, blkB a c * blkA b c := by
    simp
  have hs3 : ∑ k : Option F, (if i = k ∧ j = k then (if a = b then (2 : ℤ) else 0) else 0) =
      if i = j then (if a = b then (2 : ℤ) else 0) else 0 := by
    by_cases hij : i = j
    · subst hij
      simp
    · rw [if_neg hij]
      apply Finset.sum_eq_zero
      intro k _
      have : ¬ (i = k ∧ j = k) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [this]
  rw [hs1, hs2, hs3, hQsymm j i]
  have hcancel :
      Q i j * (∑ c : Bool, blkA a c * blkB b c) + Q i j * (∑ c : Bool, blkB a c * blkA b c) = 0 := by
    rw [← mul_add, blkAB_cancel a b, mul_zero]
  by_cases hij : i = j <;> by_cases hab : a = b
  · subst hij; subst hab
    simp only [ite_true]
    omega
  · subst hij
    simp only [Prod.mk.injEq, true_and, hab, ite_true, ite_false]
    omega
  · subst hab
    simp only [Prod.mk.injEq, hij, false_and, ite_false, ite_true]
    omega
  · simp only [Prod.mk.injEq, hij, hab, and_self, ite_false]
    omega

end QuadChar

private lemma prime_ne_two_of_pow_odd {p e m : ℕ} (he : 0 < e) (hodd : m % 2 = 1)
    (hpe : p ^ e = m) : p ≠ 2 := by
  intro hp2
  subst hp2
  have hdvd : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have hmod : (2 ^ e) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  omega

end OMA.Proof_oeis_a019442_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a019442_R1_H2_R1.H1 := by
  open OMA.Proof_oeis_a019442_R1_H2_R1_H1 in
  intro q hq hodd hcases
  rcases hcases with ⟨p, e, hp, he, hpe⟩ | ⟨p, e, hp, he, hpe⟩
  · have : Fact p.Prime := ⟨hp⟩
    classical
    let _ : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
    have hcard : Fintype.card (GaloisField p e) = 4 * q - 1 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega), hpe]
    have hp2 : p ≠ 2 := prime_ne_two_of_pow_odd he (by omega) hpe
    have hchar : ringChar (GaloisField p e) ≠ 2 := by
      rwa [ringChar.eq (GaloisField p e) p]
    exact paleyI (F := GaloisField p e) hchar hcard hq
  · have : Fact p.Prime := ⟨hp⟩
    classical
    let _ : Fintype (GaloisField p e) := Fintype.ofFinite (GaloisField p e)
    have hcard : Fintype.card (GaloisField p e) = 2 * q - 1 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega), hpe]
    have hp2 : p ≠ 2 := prime_ne_two_of_pow_odd he (by omega) hpe
    have hchar : ringChar (GaloisField p e) ≠ 2 := by
      rwa [ringChar.eq (GaloisField p e) p]
    exact paleyII (F := GaloisField p e) hchar hcard hq hodd
