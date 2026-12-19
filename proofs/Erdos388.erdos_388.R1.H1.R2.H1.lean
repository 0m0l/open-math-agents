import OMAReductions.R_Erdos388_erdos_388_R1_H1_R2

/-! Finiteness in the divisible-degree case by polynomial approximation at infinity. -/

namespace E388

open Polynomial Filter
open scoped Polynomial Topology

private theorem lower_comp_coeff (T P Q : ℚ[X]) (k d n : ℕ)
    (hT : T.natDegree ≤ k) (hP : P.IsMonicOfDegree d) (hQ : Q.IsMonicOfDegree d)
    (hd : 0 < d) (hn : d*k ≤ n) :
    (T.comp P).coeff n = (T.comp Q).coeff n := by
  have hle : T.natDegree * d ≤ n := (Nat.mul_le_mul_right d hT).trans (by simpa [mul_comm] using hn)
  rcases eq_or_lt_of_le hle with he | hlt
  · subst n
    have h (S : ℚ[X]) (hS : S.IsMonicOfDegree d) :
        (T.comp S).coeff (T.natDegree*d) = T.leadingCoeff := by
      have he := coeff_comp_degree_mul_degree (p := T) (q := S) (by rw [hS.natDegree_eq]; omega : S.natDegree ≠ 0)
      simpa [hS.natDegree_eq, hS.leadingCoeff_eq] using he
    rw [h P hP, h Q hQ]
  · have h (S : ℚ[X]) (hS : S.IsMonicOfDegree d) : (T.comp S).coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt (natDegree_comp_le.trans_lt (by simpa [hS.natDegree_eq] using hlt))
    rw [h P hP, h Q hQ]

/-- A correction in degree `r` first affects coefficient `d*k+r` of the composition. -/
theorem comp_shift_coeff (G P : ℚ[X]) (d k r : ℕ) (a : ℚ)
    (hP : P.IsMonicOfDegree d) (hG : G.IsMonicOfDegree (k+1)) (hr : r < d)
    (n : ℕ) (hn : d*k+r ≤ n) :
    (G.comp (P + monomial r a) - G.comp P).coeff n =
      if n = d*k+r then a*((k+1 : ℕ) : ℚ) else 0 := by
  let Q := P + monomial r a
  have hQ : Q.IsMonicOfDegree d := hP.add_right ((natDegree_monomial_le a).trans_lt hr)
  obtain ⟨T, hGT, hT⟩ := hG.exists_natDegree_lt (by omega)
  have hc := lower_comp_coeff T Q P k d n (by omega) hQ hP (by omega) (by omega)
  change (G.comp Q - G.comp P).coeff n = _
  rw [hGT, add_comp, add_comp, X_pow_comp, X_pow_comp, coeff_sub, coeff_add, coeff_add, hc]
  rw [show (Q^(k+1)).coeff n + (T.comp P).coeff n -
        ((P^(k+1)).coeff n + (T.comp P).coeff n) =
        (Q^(k+1)-P^(k+1)).coeff n by rw [coeff_sub]; ring]
  rw [← geom_sum₂_mul, show Q - P = monomial r a by dsimp [Q]; ring]
  let m := n-r
  have hnm : n = m+r := by dsimp [m]; omega
  have hmk : d*k ≤ m := by omega
  rw [hnm, coeff_mul_monomial, finsetSum_coeff]
  have hmono (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
      (Q^i * P^(k+1-1-i)).IsMonicOfDegree (d*k) := by
    have hi' : i ≤ k := by simpa using hi
    convert (hQ.pow i).mul (hP.pow (k+1-1-i)) using 1
    rw [← Nat.mul_add]; congr 1; omega
  rcases eq_or_lt_of_le hmk with h | h
  · rw [← h]
    have hc₁ (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
        (Q^i * P^(k+1-1-i)).coeff (d*k) = 1 :=
      ((isMonicOfDegree_iff ..).mp (hmono i hi)).2
    rw [Finset.sum_congr rfl hc₁]
    simp [mul_comm]
  · have hc₀ (i : ℕ) (hi : i ∈ Finset.range (k+1)) :
        (Q^i * P^(k+1-1-i)).coeff m = 0 :=
      coeff_eq_zero_of_natDegree_lt ((hmono i hi).natDegree_eq.trans_lt h)
    rw [Finset.sum_eq_zero hc₀, zero_mul, if_neg (by omega)]

/-- Match the coefficients in descending order until the error has degree below `d*(k-1)`. -/
theorem approximation (F G : ℚ[X]) (d k : ℕ) (hd : 0 < d) (hk : 0 < k)
    (hF : F.Monic) (hf : F.natDegree = d*k) (hG : G.Monic) (hg : G.natDegree = k) :
    ∃ P : ℚ[X], P.Monic ∧ P.natDegree = d ∧ (F - G.comp P).degree < ↑(d*(k-1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hG' : G.IsMonicOfDegree (k+1) := ⟨hg, hG⟩
  have aux (s : ℕ) (hs : s ≤ d) : ∃ P : ℚ[X], P.IsMonicOfDegree d ∧
      ∀ n, d*k+(d-s) ≤ n → (F - G.comp P).coeff n = 0 := by
    induction s with
    | zero =>
      refine ⟨X^d, isMonicOfDegree_X_pow ℚ d, ?_⟩
      intro n hn
      have h1 : F.IsMonicOfDegree (d*(k+1)) := ⟨hf,hF⟩
      have h2 := hG'.comp hd.ne' (isMonicOfDegree_X_pow ℚ d)
      rw [mul_comm (k+1) d] at h2
      rw [coeff_sub]
      exact sub_eq_zero.mpr (h1.coeff_eq h2 (by simpa [Nat.mul_succ] using hn))
    | succ s ih =>
      obtain ⟨P, hP, hPrev⟩ := ih (by omega)
      let r := d-(s+1)
      let b := (F-G.comp P).coeff (d*k+r)
      let a := b/(k+1 : ℕ)
      have hr : r < d := by dsimp [r]; omega
      refine ⟨P + monomial r a, hP.add_right ((natDegree_monomial_le a).trans_lt hr), ?_⟩
      intro n hn
      have hx := comp_shift_coeff G P d k r a hP hG' hr n hn
      have hsub : (F - G.comp (P + monomial r a)).coeff n =
          (F-G.comp P).coeff n - (G.comp (P+monomial r a)-G.comp P).coeff n := by
        simp only [coeff_sub]; ring
      rw [hsub, hx]
      split_ifs with he
      · subst n
        change b - (b/((k+1 : ℕ):ℚ)) * ((k+1 : ℕ):ℚ) = 0
        field_simp
        ring
      · have he' : d-s = r+1 := by dsimp [r]; omega
        rw [hPrev n (by rw [he']; change d*k+r ≤ n at hn; omega), sub_zero]
  obtain ⟨P, hP, h⟩ := aux d le_rfl
  refine ⟨P, hP.monic, hP.natDegree_eq, (degree_lt_iff_coeff_zero ..).mpr ?_⟩
  simpa using h

theorem eval_grid (P : ℚ[X]) :
    ∃ M : ℕ, 0 < M ∧ ∀ x : ℕ, ∃ z : ℤ, (M : ℚ) * P.eval (x : ℚ) = z := by
  -- The product of two denominators clears the sum. Each monomial needs only its coefficient denominator.
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m, hm, hp⟩ := hp
    obtain ⟨n, hn, hq⟩ := hq
    refine ⟨m*n, Nat.mul_pos hm hn, fun x => ?_⟩
    obtain ⟨a, ha⟩ := hp x
    obtain ⟨b, hb⟩ := hq x
    refine ⟨n*a + m*b, ?_⟩
    push_cast
    rw [eval_add, ← ha, ← hb]
    ring
  | monomial i a =>
    have h : (a.den : ℚ) * a = a.num :=
      (mul_comm _ _).trans ((eq_div_iff_mul_eq (by exact_mod_cast a.den_ne_zero)).mp a.num_div_den.symm)
    refine ⟨a.den, a.den_pos, fun x => ⟨a.num * (x : ℤ)^i, ?_⟩⟩
    simp only [eval_monomial, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [← mul_assoc, h]

private theorem product_gap (k : ℕ) (hk : 0 < k) (G : ℚ[X])
    (hG : ∀ t : ℚ, G.eval t = ∏ i ∈ Finset.Icc 1 k, (t + i))
    (y z : ℚ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |y - z| * z ^ (k - 1) ≤ |G.eval y - G.eval z| := by
  -- Remove the first factor. The remaining product is increasing and bounded below by the indicated power.
  let s := (Finset.Icc 1 k).erase 1
  let B := fun t : ℚ => ∏ i ∈ s, (t + i)
  have h1 : 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨le_rfl, hk⟩
  have hfact (t : ℚ) : G.eval t = (t + 1) * B t := by
    simpa [hG, B, s] using (Finset.mul_prod_erase (Finset.Icc 1 k) (fun i : ℕ => t + i) h1).symm
  have hmono {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) : B a ≤ B b := by
    exact Finset.prod_le_prod (fun i _ => add_nonneg ha (Nat.cast_nonneg i))
      (fun i _ => add_le_add_left hab (i : ℚ))
  have hcard : s.card = k - 1 := by
    simp [s]
  have hpow : z ^ (k - 1) ≤ B z := by
    calc
      _ = ∏ _i ∈ s, z := by simp [hcard]
      _ ≤ B z := Finset.prod_le_prod (fun _ _ => hz) (fun i _ => le_add_of_nonneg_right (Nat.cast_nonneg i))
  rcases le_total z y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_trans _ (le_abs_self _)
    rw [hfact, hfact]
    calc
      _ ≤ (y - z) * B z := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr h)
      _ = (y + 1) * B z - (z + 1) * B z := by ring
      _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left (hmono hz h) (by linarith)) _
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    apply le_trans _ (neg_le_abs _)
    rw [hfact, hfact]
    calc
      _ ≤ -(y - z) * B z := mul_le_mul_of_nonneg_left hpow (by linarith)
      _ = -((y + 1) * B z - (z + 1) * B z) := by ring
      _ ≤ _ := neg_le_neg (sub_le_sub_right (mul_le_mul_of_nonneg_left (hmono hy h) (by linarith)) _)

theorem runge_exclusion (F G P : ℚ[X]) (k d : ℕ)
    (hd : 0 < d) (hP : P.Monic) (hPD : P.natDegree = d)
    (hG : ∀ t : ℚ, G.eval t = ∏ i ∈ Finset.Icc 1 k, (t + i)) (hk : 0 < k)
    (hdeg : (F - G.comp P).degree < ↑(d * (k - 1))) (hne : F ≠ G.comp P)
    (hgrid : ∃ M : ℕ, 0 < M ∧ ∀ x : ℕ, ∃ z : ℤ, (M : ℚ) * P.eval (x : ℚ) = z) :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, F.eval (x : ℚ) ≠ G.eval (y : ℚ) := by
  obtain ⟨M, hM, hgrid⟩ := hgrid
  have hMq : 0 < (M : ℚ) := by exact_mod_cast hM
  let R := F - G.comp P
  have hR : R ≠ 0 := sub_ne_zero.mpr hne
  have hdeg' : R.degree < (P ^ (k-1)).degree := by
    rw [degree_eq_natDegree (pow_ne_zero _ hP.ne_zero), natDegree_pow, hPD, Nat.mul_comm]
    exact hdeg
  -- The polynomial error grows more slowly than the factor separating distinct values of G.
  have hlim := R.div_tendsto_atTop_zero_of_degree_lt (P ^ (k-1)) hdeg'
  have hsmall : ∀ᶠ x : ℚ in atTop, |R.eval x / (P ^ (k-1)).eval x| < (M : ℚ)⁻¹ := by
    simpa using hlim.abs.eventually_lt_const (inv_pos.mpr hMq)
  have hlarge : ∀ᶠ x : ℚ in atTop, 0 < P.eval x :=
    (P.tendsto_atTop_of_leadingCoeff_nonneg
      (natDegree_pos_iff_degree_pos.mp (hPD ▸ hd)) (by rw [hP]; exact zero_le_one)).eventually_gt_atTop 0
  have hcast : Tendsto (fun x : ℕ => (x : ℚ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually hsmall, hcast.eventually hlarge,
    hcast.eventually (R.eventually_atTop_not_isRoot hR)] with x hs hp hr
  intro y heq
  change |R.eval (x : ℚ) / (P ^ (k-1)).eval (x : ℚ)| < (M : ℚ)⁻¹ at hs
  change 0 < P.eval (x : ℚ) at hp
  rw [eval_pow, abs_div, abs_of_pos (pow_pos hp _), div_lt_iff₀ (pow_pos hp _)] at hs
  have hgap := product_gap k hk G hG (y : ℚ) (P.eval (x : ℚ)) (by positivity) hp.le
  have hReval : R.eval (x : ℚ) = G.eval (y : ℚ) - G.eval (P.eval (x : ℚ)) := by
    simp [R, eval_comp, heq]
  rw [hReval] at hs
  have hnear := (mul_lt_mul_iff_left₀ (pow_pos hp (k-1))).mp (lt_of_le_of_lt hgap hs)
  obtain ⟨z, hz⟩ := hgrid x
  have hint : |(((M : ℤ) * y - z : ℤ) : ℚ)| < 1 := by
    calc
      _ = |(M : ℚ) * ((y : ℚ) - P.eval (x : ℚ))| := by push_cast; rw [mul_sub, hz]
      _ = (M : ℚ) * |(y : ℚ) - P.eval (x : ℚ)| := by rw [abs_mul, abs_of_pos hMq]
      _ < (M : ℚ) * (M : ℚ)⁻¹ := mul_lt_mul_of_pos_left hnear hMq
      _ = 1 := mul_inv_cancel₀ hMq.ne'
  have hint' : |(M : ℤ) * y - z| < 1 := by exact_mod_cast hint
  have hint0 : (M : ℤ) * y = z := by rw [abs_lt] at hint'; omega
  have hpy : (y : ℚ) = P.eval (x : ℚ) := by
    apply mul_left_cancel₀ hMq.ne'
    rw [hz]
    exact_mod_cast hint0
  apply hr
  change R.eval (x : ℚ) = 0
  rw [hReval, hpy, sub_self]

theorem nonidentity (d k : ℕ) (hd : 2 ≤ d) (hk : 3 < k) (P : ℚ[X])
    (hP : P.Monic) (hdeg : P.natDegree = d) :
    (∏ i ∈ Finset.Icc 1 (d * k), (X + C (i : ℚ))) ≠
      (∏ i ∈ Finset.Icc 1 k, (X + C (i : ℚ))).comp P := by
  classical
  intro h
  have hid : (∏ i ∈ Finset.Icc 1 (d * k), (X + C (i : ℚ))) =
      ∏ j ∈ Finset.Icc 1 k, (P + C (j : ℚ)) := by
    simpa only [prod_comp, add_comp, X_comp, C_comp] using h
  let F : ℤ[X] := ∏ i ∈ Finset.Icc 1 (d * k), (X + C (i : ℤ))
  have hF : F.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_add_C _
  have hdiv : P + 1 ∣ F.map (algebraMap ℤ ℚ) := by
    have hmap : F.map (algebraMap ℤ ℚ) = ∏ i ∈ Finset.Icc 1 (d * k), (X + C (i : ℚ)) := by
      simp [F, Polynomial.map_prod]
    rw [hmap, hid]
    have h1 : 1 ∈ Finset.Icc 1 k := by simp; omega
    simpa using (Finset.dvd_prod_of_mem (fun j : ℕ => P + C (j : ℚ)) h1)
  have hP1 : (P + 1).Monic := hP.add_of_left (by
    rw [degree_one, degree_eq_natDegree hP.ne_zero, hdeg]
    exact_mod_cast (show 0 < d by omega))
  -- The monic divisor P + 1 therefore lifts to an integer polynomial.
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hF hdiv
  rw [hP1.leadingCoeff, C_1, mul_one] at hA
  have hval (z : ℤ) : ((A.eval z : ℤ) : ℚ) = P.eval (z : ℚ) + 1 := by
    have he := congrArg (fun T : ℚ[X] => T.eval (algebraMap ℤ ℚ z)) hA
    change (A.map (algebraMap ℤ ℚ)).eval (algebraMap ℤ ℚ z) = (P + 1).eval _ at he
    rw [eval_map_apply] at he
    simpa only [eval_add, eval_one, eq_intCast] using he
  have hrange (i : ℕ) (hi : i ∈ Finset.Icc 1 (d * k)) :
      1 - (k : ℤ) ≤ A.eval (-(i : ℤ)) ∧ A.eval (-(i : ℤ)) ≤ 0 := by
    have he := congrArg (fun T : ℚ[X] => T.eval (-(i : ℚ))) hid
    simp only [eval_prod, eval_add, eval_X, eval_C] at he
    have hzero : ∏ j ∈ Finset.Icc 1 (d * k), (-(i : ℚ) + (j : ℚ)) = 0 :=
      Finset.prod_eq_zero hi (by simp)
    rw [hzero, eq_comm, Finset.prod_eq_zero_iff] at he
    obtain ⟨j, hj, hj'⟩ := he
    have hij : A.eval (-(i : ℤ)) = 1 - (j : ℤ) := by
      have hz := hval (-(i : ℤ))
      push_cast at hz
      exact_mod_cast (show ((A.eval (-(i : ℤ)) : ℤ) : ℚ) = 1 - (j : ℚ) by linarith)
    obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    rw [hij]
    omega
  have room : k + 1 + d ≤ d * k := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hk
    rw [ha, hb]
    nlinarith
  have hone := hrange 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  simp only [Nat.cast_one] at hone
  have agree (i : ℕ) (hi : k + 1 ≤ i) (hin : i ≤ d*k) :
      P.eval (-(i : ℚ)) = P.eval (-1) := by
    have hbounds := hrange i (Finset.mem_Icc.mpr ⟨by omega, hin⟩)
    have hdvd := sub_dvd_eval_sub (-1 : ℤ) (-(i : ℤ)) A
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
    have h1 := hval (-1)
    have h2 := hval (-(i : ℤ))
    push_cast at h1 h2
    rw [sub_eq_zero.mp hz] at h1
    linarith
  -- On these d + 1 separated inputs, divisibility forces the same value as at -1.
  let f (i : Fin (d + 1)) : ℚ := -((k + 1 + i.val : ℕ) : ℚ)
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    dsimp [f] at hij
    apply Nat.add_left_cancel (n := k + 1)
    exact_mod_cast neg_inj.mp hij
  have hconst : P = C (P.eval (-1)) := eq_of_natDegree_lt_card_of_eval_eq _ _ hf
    (fun i => by rw [eval_C]; exact agree _ (by omega) (by have := i.isLt; omega))
    (by simp [hdeg])
  have hzero := congrArg natDegree hconst
  simp [hdeg] at hzero
  omega

noncomputable def block (k : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.Icc 1 k, (X + C (i : ℚ))

theorem block_monic (k : ℕ) : (block k).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_add_C (i : ℚ)

theorem block_degree (k : ℕ) : (block k).natDegree = k := by
  unfold block
  rw [natDegree_prod_of_monic _ _ (fun (i : ℕ) _ => monic_X_add_C (i : ℚ))]
  simp only [natDegree_X_add_C]
  simp

theorem block_eval (k : ℕ) (t : ℚ) :
    (block k).eval t = ∏ i ∈ Finset.Icc 1 k, (t + i) := by
  simp [block, eval_prod]

theorem block_eval_nat (k x : ℕ) :
    (block k).eval (x : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (x + i) : ℕ) : ℚ) := by
  rw [block_eval]
  push_cast
  rfl

theorem block_nat_strict (k : ℕ) (hk : 0 < k) :
    StrictMono (fun x : ℕ => ∏ i ∈ Finset.Icc 1 k, (x + i)) := by
  intro x y hxy
  apply Finset.prod_lt_prod_of_nonempty
  · intro i hi
    have := (Finset.mem_Icc.mp hi).1
    omega
  · intro i _
    omega
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩

theorem finite_blocks
    (hex : ∀ d k : ℕ, 2 ≤ d → 3 < k → ∀ᶠ x : ℕ in atTop, ∀ y : ℕ,
      (block (d*k)).eval (x : ℚ) ≠ (block k).eval (y : ℚ)) :
    ∀ k₁ k₂ : ℕ, 3 < k₁ → 3 < k₂ → k₂ ∣ k₁ →
      {p : ℕ × ℕ | p.1 + k₁ ≤ p.2 ∧
        ∏ i ∈ Finset.Icc 1 k₁, (p.1 + i) = ∏ j ∈ Finset.Icc 1 k₂, (p.2 + j)}.Finite := by
  intro n k hn hk hdiv
  obtain ⟨d, rfl⟩ := hdiv
  rw [Nat.mul_comm k d] at *
  have hmono := block_nat_strict k (by omega)
  by_cases hd : d = 1
  · subst d
    simp only [Nat.one_mul] at *
    apply Set.finite_empty.subset
    intro p hp
    exact (hmono (show p.1 < p.2 by have := hp.1; omega)).ne hp.2
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hn
  obtain ⟨N, hN⟩ := (hex d k (by omega) hk).exists_forall_of_atTop
  apply Set.Finite.of_injOn (f := Prod.fst) (t := Set.Iio N) _ _ (Set.finite_Iio N)
  · intro p hp
    change p.1 < N
    by_contra! h
    apply hN p.1 h p.2
    rw [block_eval_nat, block_eval_nat]
    exact_mod_cast hp.2
  · intro p hp q hq h
    apply Prod.ext h
    apply hmono.injective
    exact hp.2.symm.trans (h ▸ hq.2)

end E388

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H1_R2.H1 := by
  apply E388.finite_blocks
  intro d k hd hk
  have hd' : 0 < d := by omega
  have hk' : 0 < k := by omega
  obtain ⟨P, hP, hdeg, hrem⟩ :=
    E388.approximation (E388.block (d*k)) (E388.block k) d k hd' hk'
      (E388.block_monic _) (E388.block_degree _) (E388.block_monic _) (E388.block_degree _)
  exact E388.runge_exclusion _ _ P k d hd' hP hdeg (E388.block_eval k) hk' hrem
    (E388.nonidentity d k hd hk P hP hdeg) (E388.eval_grid P)
