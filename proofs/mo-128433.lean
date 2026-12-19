import OMAStatements.S_mo_128433

open OMA.S_mo_128433

namespace OMA.P_mo_128433

open Polynomial

private lemma prod_Ico_eq_factorial (p : ℕ) (hp : 1 ≤ p) :
    ∏ k ∈ Finset.Ico 1 p, k = (p - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : m + 1 + 1 = (m + 1) + 1 := rfl
    rw [Finset.prod_Ico_succ_top (by omega), ih (by omega)]
    simp [Nat.factorial_succ, mul_comm]

private lemma factorial_mul_prod_Ico_add (p n : ℕ) :
    p.factorial * ∏ k ∈ Finset.Ico 1 (n + 1), (p + k) = (p + n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Ico_succ_top (by omega), ← mul_assoc, ih]
    have : p + (n + 1) = (p + n) + 1 := by omega
    rw [this, Nat.factorial_succ, mul_comm]

private lemma two_mul_prod_Ico_add (p : ℕ) (hp : 1 ≤ p) :
    2 * ∏ k ∈ Finset.Ico 1 p, (p + k) = (2 * p).choose p * (p - 1).factorial := by
  have h1 : p.factorial * ∏ k ∈ Finset.Ico 1 (p + 1), (p + k) = (2 * p).factorial := by
    simpa [two_mul] using factorial_mul_prod_Ico_add p p
  rw [Finset.prod_Ico_succ_top (by omega), ← two_mul] at h1
  have h2 : (2 * p).choose p * p.factorial * p.factorial = (2 * p).factorial := by
    simpa [two_mul] using Nat.choose_mul_factorial_mul_factorial (by omega : p ≤ 2 * p)
  have h3 : p.factorial = p * (p - 1).factorial := by
    simpa [mul_comm] using (Nat.mul_factorial_pred (by omega : p ≠ 0)).symm
  have hpos : 0 < p.factorial * p := Nat.mul_pos (Nat.factorial_pos p) (by omega)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    p.factorial * p * (2 * ∏ k ∈ Finset.Ico 1 p, (p + k))
        = p.factorial * ((∏ k ∈ Finset.Ico 1 p, (p + k)) * (2 * p)) := by ring
    _ = (2 * p).factorial := h1
    _ = (2 * p).choose p * p.factorial * p.factorial := h2.symm
    _ = (2 * p).choose p * p.factorial * (p * (p - 1).factorial) := by rw [h3]
    _ = p.factorial * p * ((2 * p).choose p * (p - 1).factorial) := by ring

private lemma prod_X_sub_C_zmod (p : ℕ) [Fact p.Prime] :
    ∏ k ∈ Finset.Ico 1 p, (X - C (k : ZMod p)) = X ^ (p - 1) - 1 := by
  have hp : p.Prime := Fact.out
  let g : (ZMod p)[X] := X ^ p - X
  have hg_monic : g.Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hp.one_lt
  have hg_roots : g.roots = Finset.univ.val := by
    simpa [g, ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hg_deg : g.natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.one_lt
  have hg_prod : (g.roots.map fun a => X - C a).prod = g :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hg_monic
      (by rw [hg_roots, hg_deg]; simp [ZMod.card])
  have huniv : ∏ a : ZMod p, (X - C a) = X ^ p - X := by
    rw [Finset.prod_eq_multiset_prod, ← hg_roots]
    exact hg_prod
  have herase : ∏ a ∈ Finset.univ.erase (0 : ZMod p), (X - C a) = X ^ (p - 1) - 1 := by
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (ZMod p))
      (fun a => X - C a) (Finset.mem_univ 0)
    rw [huniv, map_zero, sub_zero] at hsplit
    have hfactor : (X : (ZMod p)[X]) ^ p - X = X * (X ^ (p - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
    rw [hfactor] at hsplit
    exact mul_left_cancel₀ X_ne_zero hsplit
  rw [← herase]
  refine Finset.prod_nbij' (fun k => (k : ZMod p)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
  · intro a ha
    rw [Finset.mem_erase] at ha
    rw [Finset.mem_Ico]
    have hne : a.val ≠ 0 := by
      intro h0
      exact ha.1 ((ZMod.val_eq_zero a).mp h0)
    exact ⟨by omega, ZMod.val_lt a⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    exact ZMod.val_natCast_of_lt hk.2
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro _ _
    rfl

private lemma wolstenholme_central (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (2 * p).choose p ≡ 2 [MOD p ^ 3] := by
  have : Fact p.Prime := ⟨hp⟩
  let f : ℤ[X] := ∏ k ∈ Finset.Ico 1 p, (X - C (k : ℤ))
  have hf_map : f.map (Int.castRingHom (ZMod p)) = X ^ (p - 1) - 1 := by
    simp only [f, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    simpa only [eq_intCast, Int.cast_natCast] using prod_X_sub_C_zmod p
  have hc2 : (p : ℤ) ∣ f.coeff 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h := congr_arg (fun q => q.coeff 2) hf_map
    simp only [coeff_map, eq_intCast, coeff_sub, coeff_X_pow, coeff_one] at h
    rw [if_neg (by omega), if_neg (by omega), sub_self] at h
    exact h
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have heven : Even (p - 1) := by
    obtain ⟨m, hm⟩ := hp_odd
    exact ⟨m, by omega⟩
  have hneg1 : (-1 : ℤ) ^ (p - 1) = 1 := heven.neg_one_pow
  have hcard : (Finset.Ico 1 p).card = p - 1 := by simp
  have hf0 : f.eval 0 = ((p - 1).factorial : ℤ) := by
    simp only [f, eval_prod, eval_sub, eval_X, eval_C, zero_sub]
    rw [Finset.prod_neg, hcard, hneg1, one_mul, ← Nat.cast_prod,
      prod_Ico_eq_factorial p (by omega)]
  have hfp : f.eval (p : ℤ) = ((p - 1).factorial : ℤ) := by
    simp only [f, eval_prod, eval_sub, eval_X, eval_C]
    have hbij : ∏ k ∈ Finset.Ico 1 p, ((p : ℤ) - (k : ℤ)) =
        ∏ k ∈ Finset.Ico 1 p, (k : ℤ) := by
      refine Finset.prod_nbij' (fun k => p - k) (fun k => p - k) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; omega
    rw [hbij, ← Nat.cast_prod, prod_Ico_eq_factorial p (by omega)]
  have hfnp : f.eval (-(p : ℤ)) = ∏ k ∈ Finset.Ico 1 p, ((p : ℤ) + (k : ℤ)) := by
    simp only [f, eval_prod, eval_sub, eval_X, eval_C]
    have hneg : ∀ k ∈ Finset.Ico 1 p, (-(p : ℤ) - (k : ℤ)) = -((p : ℤ) + (k : ℤ)) := by
      intro k _; ring
    rw [Finset.prod_congr rfl hneg, Finset.prod_neg, hcard, hneg1, one_mul]
  let N := max (f.natDegree + 1) 3
  have hN : f.natDegree < N := by omega
  have hsum : f.eval (p : ℤ) + f.eval (-(p : ℤ)) - 2 * f.coeff 0 =
      ∑ i ∈ (Finset.range N).erase 0, f.coeff i * ((p : ℤ) ^ i + (-(p : ℤ)) ^ i) := by
    rw [eval_eq_sum_range' hN, eval_eq_sum_range' hN, ← Finset.sum_add_distrib]
    have hcomb : ∑ i ∈ Finset.range N, (f.coeff i * (p : ℤ) ^ i + f.coeff i * (-(p : ℤ)) ^ i) =
        ∑ i ∈ Finset.range N, f.coeff i * ((p : ℤ) ^ i + (-(p : ℤ)) ^ i) := by
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hcomb]
    have h0 : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [pow_zero]
    ring
  have hdvd_sum : (p : ℤ) ^ 3 ∣ f.eval (p : ℤ) + f.eval (-(p : ℤ)) - 2 * f.coeff 0 := by
    rw [hsum]
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_erase] at hi
    rcases hi with ⟨hi0, _⟩
    by_cases hi1 : i = 1
    · subst hi1; simp
    · by_cases hi2 : i = 2
      · subst hi2
        obtain ⟨c, hc⟩ := hc2
        refine ⟨2 * c, ?_⟩
        rw [hc]; ring
      · have hi3 : 3 ≤ i := by omega
        have hd1 : (p : ℤ) ^ 3 ∣ (p : ℤ) ^ i := pow_dvd_pow (p : ℤ) hi3
        have hd2 : (p : ℤ) ^ 3 ∣ (-(p : ℤ)) ^ i := by
          rw [neg_eq_neg_one_mul, mul_pow]
          exact dvd_mul_of_dvd_right hd1 _
        exact dvd_mul_of_dvd_right (dvd_add hd1 hd2) _
  have hcoeff0 : f.coeff 0 = ((p - 1).factorial : ℤ) := by
    rw [← coeff_zero_eq_eval_zero] at hf0
    exact hf0
  have hdvd_prod : (p : ℤ) ^ 3 ∣
      (∏ k ∈ Finset.Ico 1 p, ((p : ℤ) + (k : ℤ))) - ((p - 1).factorial : ℤ) := by
    have heq : f.eval (p : ℤ) + f.eval (-(p : ℤ)) - 2 * f.coeff 0 =
        (∏ k ∈ Finset.Ico 1 p, ((p : ℤ) + (k : ℤ))) - ((p - 1).factorial : ℤ) := by
      rw [hfp, hfnp, hcoeff0]; ring
    rwa [← heq]
  have hchoose_eq : (((2 * p).choose p : ℤ) - 2) * ((p - 1).factorial : ℤ) =
      2 * ((∏ k ∈ Finset.Ico 1 p, ((p : ℤ) + (k : ℤ))) - ((p - 1).factorial : ℤ)) := by
    have hnat : (2 * ∏ k ∈ Finset.Ico 1 p, (p + k) : ℤ) =
        ((2 * p).choose p * (p - 1).factorial : ℤ) := by
      exact_mod_cast two_mul_prod_Ico_add p (by omega)
    push_cast at hnat
    linarith
  have hdvd_mul : (p : ℤ) ^ 3 ∣ (((2 * p).choose p : ℤ) - 2) * ((p - 1).factorial : ℤ) := by
    rw [hchoose_eq]
    exact dvd_mul_of_dvd_right hdvd_prod 2
  have hcop : IsCoprime ((p : ℤ) ^ 3) ((p - 1).factorial : ℤ) := by
    have hnat_cop : Nat.Coprime (p ^ 3) (p - 1).factorial := by
      refine Nat.Coprime.pow_left 3 ?_
      rw [hp.coprime_iff_not_dvd]
      intro hd
      have := hp.dvd_factorial.mp hd
      omega
    exact_mod_cast hnat_cop.isCoprime
  have hdvd_final : (p : ℤ) ^ 3 ∣ ((2 * p).choose p : ℤ) - 2 :=
    hcop.dvd_of_dvd_mul_right hdvd_mul
  rw [← Int.natCast_modEq_iff]
  exact (Int.modEq_iff_dvd.mpr (by simpa [dvd_neg, neg_sub] using hdvd_final)).symm

private lemma coeff_mul_eq_zero_of_support_dvd {R : Type*} [CommRing R] {p : ℕ}
    {A B : R[X]} (hA : ∀ k, ¬ p ∣ k → A.coeff k = 0)
    (hB : ∀ m, B.coeff (m * p) = 0) (b : ℕ) :
    (A * B).coeff (b * p) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hd : p ∣ x.1
  · obtain ⟨m, hm⟩ := hd
    have hx2 : x.2 = (b - m) * p := by
      have h1 : m * p + x.2 = b * p := by linarith
      rw [Nat.sub_mul]
      omega
    rw [hx2, hB, mul_zero]
  · rw [hA x.1 hd, zero_mul]

private lemma support_dvd_one_add_X_pow_pow {R : Type*} [CommRing R] (p a : ℕ) :
    ∀ k, ¬ p ∣ k → ((1 + X ^ p : R[X]) ^ a).coeff k = 0 := by
  induction a with
  | zero =>
    intro k hk
    rw [pow_zero, coeff_one]
    have hk0 : k ≠ 0 := fun h => hk (h ▸ dvd_zero p)
    exact if_neg hk0
  | succ a ih =>
    intro k hk
    rw [pow_succ, mul_add, mul_one, coeff_add, ih k hk, zero_add, coeff_mul_X_pow']
    split_ifs with hpk
    · refine ih (k - p) fun hd => hk ?_
      have : k = (k - p) + p := (Nat.sub_add_cancel hpk).symm
      rw [this]
      exact dvd_add hd (dvd_refl p)
    · rfl

private lemma coeff_one_add_X_pow_pow_mul {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)
    (a b : ℕ) :
    ((1 + X ^ p : R[X]) ^ a).coeff (b * p) = (a.choose b : R) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, ← pow_mul, finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (a + 1),
      ((X : R[X]) ^ (p * k) * (a.choose k : R[X])).coeff (b * p) =
        if k = b then (a.choose b : R) else 0 := by
    intro k _
    rw [← C_eq_natCast, mul_comm, coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · subst h2; rfl
    · exfalso; exact h2 (Nat.eq_of_mul_eq_mul_right hp (by linarith))
    · subst h2; exfalso; exact h1 (by ring)
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  split_ifs with hba
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma glaisher (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (a b : ℕ) :
    (a * p).choose (b * p) ≡ a.choose b [MOD p ^ 3] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  let R := ZMod (p ^ 3)
  let P : R[X] := 1 + X ^ p
  let Q : R[X] := ∑ k ∈ Finset.Ioo 0 p, C ((p.choose k : ℕ) : R) * X ^ k
  have h1X_pow : (1 + X : R[X]) ^ p = P + Q := by
    rw [add_comm, add_pow]
    have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ioo 0 p)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
      omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one,
      Nat.choose_self, P, Q]
    have hcongr : ∑ k ∈ Finset.Ioo 0 p, (X : R[X]) ^ k * (p.choose k : R[X]) =
        ∑ k ∈ Finset.Ioo 0 p, C ((p.choose k : ℕ) : R) * X ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← C_eq_natCast, mul_comm]
    rw [hcongr]
    ring
  have hQ_coeff : ∀ n, Q.coeff n = if n ∈ Finset.Ioo 0 p then ((p.choose n : ℕ) : R) else 0 := by
    intro n
    simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  have hQ_mul_p : ∀ m, Q.coeff (m * p) = 0 := by
    intro m
    rw [hQ_coeff, if_neg]
    simp only [Finset.mem_Ioo, not_and, not_lt]
    intro hpos
    have hm : 1 ≤ m := by
      rcases m with _ | m
      · simp at hpos
      · omega
    nlinarith
  have hQ_cube : Q ^ 3 = 0 := by
    let Q₀ : R[X] := ∑ k ∈ Finset.Ioo 0 p, C (((p.choose k / p : ℕ) : R)) * X ^ k
    have hQ_eq : Q = C (p : R) * Q₀ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ioo] at hk
      have hd : p ∣ p.choose k := hp.dvd_choose_self hk.1.ne' hk.2
      rw [← mul_assoc, ← map_mul]
      congr 2
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
    rw [hQ_eq, mul_pow, ← map_pow]
    have hp3 : ((p : R) ^ 3) = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self (p ^ 3)
    rw [hp3, map_zero, zero_mul]
  have hQ2_p : (Q ^ 2).coeff p = 0 := by
    have h2p : (1 + X : R[X]) ^ (2 * p) = P ^ 2 + 2 * (P * Q) + Q ^ 2 := by
      rw [mul_comm, pow_mul, h1X_pow]
      ring
    have hcoeff := congr_arg (fun q => q.coeff p) h2p
    rw [coeff_one_add_X_pow, coeff_add, coeff_add] at hcoeff
    have hwol : ((2 * p).choose p : R) = 2 := by
      exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (wolstenholme_central p hp hp5)
    have hP2 : (P ^ 2).coeff p = 2 := by
      simpa [P, one_mul] using coeff_one_add_X_pow_pow_mul (R := R) hp.pos 2 1
    have hPQ : (2 * (P * Q)).coeff p = 0 := by
      rw [two_mul, coeff_add]
      have h0 : (P * Q).coeff (1 * p) = 0 :=
        coeff_mul_eq_zero_of_support_dvd
          (by simpa [P, pow_one] using support_dvd_one_add_X_pow_pow (R := R) p 1)
          hQ_mul_p 1
      rw [one_mul] at h0
      rw [h0, add_zero]
    rw [hwol, hP2, hPQ, add_zero] at hcoeff
    have : (2 : R) + (Q ^ 2).coeff p = 2 + 0 := by simpa using hcoeff.symm
    exact add_left_cancel this
  have hQ2_mul_p : ∀ m, (Q ^ 2).coeff (m * p) = 0 := by
    intro m
    rcases m with _ | _ | m
    · rw [zero_mul, sq, mul_coeff_zero]
      have h0 : Q.coeff 0 = 0 := by simpa using hQ_mul_p 0
      rw [h0, mul_zero]
    · simpa using hQ2_p
    · rw [sq, coeff_mul]
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hx1 : x.1 < p
      · have hx2 : p ≤ x.2 := by nlinarith
        rw [hQ_coeff x.2, if_neg (by simp; omega), mul_zero]
      · rw [hQ_coeff x.1, if_neg (by simp; omega), zero_mul]
  have hQj_mul_p : ∀ j, 1 ≤ j → ∀ m, (Q ^ j).coeff (m * p) = 0 := by
    intro j hj m
    match j with
    | 1 => simpa using hQ_mul_p m
    | 2 => exact hQ2_mul_p m
    | j + 3 =>
      rw [pow_add, mul_comm, hQ_cube, zero_mul, coeff_zero]
  have hmain : ((1 + X : R[X]) ^ (a * p)).coeff (b * p) = (a.choose b : R) := by
    rw [mul_comm, pow_mul, h1X_pow, add_comm P Q, add_pow, finsetSum_coeff]
    have h0 : 0 ∈ Finset.range (a + 1) := Finset.mem_range.mpr (Nat.succ_pos a)
    rw [← Finset.add_sum_erase _ _ h0]
    have hrest : ∑ j ∈ (Finset.range (a + 1)).erase 0,
        (Q ^ j * P ^ (a - j) * (a.choose j : R[X])).coeff (b * p) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_erase] at hj
      rw [← C_eq_natCast, mul_comm, coeff_C_mul, mul_comm (Q ^ j)]
      rw [coeff_mul_eq_zero_of_support_dvd (support_dvd_one_add_X_pow_pow p (a - j))
        (hQj_mul_p j (by omega)) b, mul_zero]
    rw [hrest, add_zero]
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact coeff_one_add_X_pow_pow_mul hp.pos a b
  rw [coeff_one_add_X_pow] at hmain
  exact hmain

end OMA.P_mo_128433

theorem OMA.solution : type_of% @OMA.S_mo_128433.main := by
  intro p hp hp5 a b
  exact OMA.P_mo_128433.glaisher p hp hp5 a b
