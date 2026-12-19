import OMAReductions.R_Erdos388_erdos_388_R1_H1_R2_H2_R1

/-!
Pairing the short block turns a half-integral degree ratio into an integral one.
The coefficient approximation, denominator lemma, and the block lemmas come from
the proof of Erdos388.erdos_388.R1.H1.R2.H1 by @1-13rm0d (#222612, blob 4a2325edf36).
The separation and Runge arguments below allow arbitrary nonnegative shifts.
In particular, the composition conclusion does not need the parity assumption.
-/

namespace E388Pair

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
    (c : ℕ → ℕ) (hG : ∀ t : ℚ, G.eval t = ∏ i ∈ Finset.range k, (t + c i))
    (y z : ℚ) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |y - z| * z ^ (k - 1) ≤ |G.eval y - G.eval z| := by
  -- Remove the first factor. The remaining product is increasing and bounded below by the indicated power.
  let s := (Finset.range k).erase 0
  let B := fun t : ℚ => ∏ i ∈ s, (t + c i)
  have h1 : 0 ∈ Finset.range k := Finset.mem_range.mpr hk
  have hfact (t : ℚ) : G.eval t = (t + c 0) * B t := by
    rw [hG]
    exact (Finset.mul_prod_erase (Finset.range k) (fun i : ℕ => t + c i) h1).symm
  have hmono {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) : B a ≤ B b := by
    exact Finset.prod_le_prod (fun i _ => add_nonneg ha (Nat.cast_nonneg (c i)))
      (fun i _ => add_le_add_left hab (c i : ℚ))
  have hcard : s.card = k - 1 := by
    rw [Finset.card_erase_of_mem h1, Finset.card_range]
  have hpow : z ^ (k - 1) ≤ B z := by
    calc
      _ = ∏ _i ∈ s, z := by simp [hcard]
      _ ≤ B z := Finset.prod_le_prod (fun _ _ => hz) (fun i _ => le_add_of_nonneg_right (Nat.cast_nonneg (c i)))
  rcases le_total z y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    apply le_trans _ (le_abs_self _)
    rw [hfact, hfact]
    calc
      _ ≤ (y - z) * B z := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr h)
      _ = (y + c 0) * B z - (z + c 0) * B z := by ring
      _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left (hmono hz h) (by positivity)) _
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    apply le_trans _ (neg_le_abs _)
    rw [hfact, hfact]
    calc
      _ ≤ -(y - z) * B z := mul_le_mul_of_nonneg_left hpow (by linarith)
      _ = -((y + c 0) * B z - (z + c 0) * B z) := by ring
      _ ≤ _ := neg_le_neg (sub_le_sub_right (mul_le_mul_of_nonneg_left (hmono hy h) (by positivity)) _)

theorem runge_exclusion (F G P : ℚ[X]) (k d : ℕ)
    (hd : 0 < d) (hP : P.Monic) (hPD : P.natDegree = d)
    (c : ℕ → ℕ) (hG : ∀ t : ℚ, G.eval t = ∏ i ∈ Finset.range k, (t + c i)) (hk : 0 < k)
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
  have hgap := product_gap k hk G c hG (y : ℚ) (P.eval (x : ℚ)) (by positivity) hp.le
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


open Polynomial Filter Finset
open scoped Polynomial Topology

private theorem indices {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∏ i ∈ Icc 1 n, f i) = ∏ i ∈ range n, f (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ n+1), prod_range_succ, ih]

private def shift (s i : ℕ) := (i+1)*(2*s-i)

noncomputable def paired (s : ℕ) : ℚ[X] :=
  ∏ i ∈ range s, (X + C (shift s i : ℚ))

private lemma paired_eval (s : ℕ) (t : ℚ) :
    (paired s).eval t = ∏ i ∈ range s, (t + shift s i) := by
  simp [paired, eval_prod]

/-- Pair the factors indexed by i+1 and 2s-i. Their linear coefficients
sum to the same constant for every i. -/
theorem pairing (s y : ℕ) :
    (block (2*s)).eval (y : ℚ) = (paired s).eval ((y*(y+2*s+1) : ℕ) : ℚ) := by
  rw [block_eval, indices, paired_eval]
  rw [two_mul s, prod_range_add, ← prod_range_reflect (fun j => (y : ℚ) + ↑(s+j+1)) s,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have he : s + (s - 1 - i) + 1 = 2*s-i := by omega
  rw [he]
  unfold shift
  push_cast [Nat.cast_sub (by omega : i ≤ 2*s)]
  ring

private theorem reverse_block (n : ℕ) :
    (∏ i ∈ range n, (X - C (((-(n : ℕ) : ℤ) : ℚ) + (i : ℚ)))) = block n := by
  rw [block, indices, ← prod_range_reflect (fun j => X + C (↑(j+1) : ℚ)) n]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have he : n - 1 - i + 1 = n-i := by omega
  rw [he, Nat.cast_sub hi'.le]
  push_cast
  rw [sub_eq_add_neg, ← map_neg]
  congr 2
  ring

end E388Pair

open E388Pair Polynomial Finset Filter
open scoped Polynomial

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H1_R2_H2_R1.H2 := by
  intro s d hs hd _ hsol
  have hg : (paired s).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_add_C (shift s i : ℚ)
  have hg' : (paired s).natDegree = s := by
    unfold paired
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C (shift s i : ℚ))]
    simp only [natDegree_X_add_C]
    simp
  obtain ⟨P,hP,hdeg,hrem⟩ :=
    approximation (block (s*d)) (paired s) d s (by omega) (by omega)
      (block_monic _) ((block_degree _).trans (Nat.mul_comm s d)) hg hg'
  have identity : block (s*d) = (paired s).comp P := by
    by_contra hne
    obtain ⟨N,hN⟩ := (runge_exclusion _ _ P s d (by omega) hP hdeg (shift s)
      (paired_eval s) (by omega) hrem hne (eval_grid P)).exists_forall_of_atTop
    apply hsol
    apply Set.Finite.of_injOn (f := Prod.fst) (t := Set.Iio N) _ _ (Set.finite_Iio N)
    · intro p hp
      change p.1 < N
      by_contra! h
      apply hN p.1 h (p.2 * (p.2 + 2*s + 1))
      rw [← pairing, block_eval_nat, block_eval_nat, hp.2]
    · intro p hp q hq h
      apply Prod.ext h
      apply (block_nat_strict (2*s) (by omega)).injective
      exact hp.2.symm.trans (h ▸ hq.2)
  refine ⟨P, fun i => -(shift s i : ℚ), hP, hdeg, ?_⟩
  rw [reverse_block, identity]
  rw [paired, Polynomial.prod_comp]
  simp only [add_comp, X_comp, C_comp, map_neg, sub_neg_eq_add]
