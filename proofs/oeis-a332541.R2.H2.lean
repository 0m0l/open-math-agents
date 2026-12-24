import OMAReductions.R_oeis_a332541_R2
/-!
For positive indices, b is the signed Gregory coefficient scaled by a power of two.
Integrating the binomial identity for a doubled argument gives a finite expansion
whose j-th correction has degree at most 2j+1 and is divisible by 2^(j+1) over
the rationals with odd denominator. Its low-degree part controls the convolution.
-/

open OMA.S_oeis_a332541 Finset

private def good (p : ℕ) (x : ℚ) := ¬p ∣ x.den

private theorem goodInt {p : ℕ} (hp : p.Prime) (x : ℤ) : good p x := by
  simp [good, hp.not_dvd_one]

private theorem goodMul {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : good p x) (hy : good p y) : good p (x*y) := by
  intro h
  exact (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd x y))).elim hx hy

private theorem goodSum {α : Type*} {p : ℕ} (hp : p.Prime) (s : Finset α) (f : α → ℚ)
    (h : ∀ i ∈ s, good p (f i)) : good p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [good, hp.not_dvd_one]
  | insert i s hi ih =>
    rw [sum_insert hi]
    intro hd
    rcases hp.dvd_mul.mp (hd.trans (Rat.add_den_dvd _ _)) with hd | hd
    · exact h i (mem_insert_self ..) hd
    · exact ih (fun j hj ↦ h j (mem_insert_of_mem hj)) hd

private theorem goodDiv {p : ℕ} (hp : p.Prime) {x : ℚ} {m : ℕ}
    (hx : good p x) (hm : ¬p ∣ m) : good p (x / m) := by
  rw [div_eq_mul_inv]
  apply goodMul hp hx
  have hm0 : m ≠ 0 := fun e ↦ hm (e ▸ dvd_zero _)
  simpa [good, Rat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr hm0 : (m : ℚ) ≠ 0)] using hm

private theorem goodG {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k+1 < p) : good p (g k) := by
  unfold g
  apply goodDiv hp
  · apply goodMul hp
    · exact_mod_cast goodInt hp (-(-1)^k)
    · apply goodSum hp
      intro j hj
      rw [← Nat.cast_one (R:=ℚ), ← Nat.cast_add]
      apply goodDiv hp (goodInt hp _)
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := (mem_Icc.mp hj).2; omega)
  · exact fun hd ↦ (Nat.not_lt_of_ge ((Nat.Prime.dvd_factorial hp).mp hd)) (by omega)

private theorem primeBound {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ a n) :
    p ≤ n + 2 := by
  by_contra! h
  unfold a at hd
  rw [if_neg hn] at hd
  apply (show good p _ from ?_) hd
  rw [← Nat.cast_one (R:=ℚ), ← Nat.cast_add]
  apply goodDiv hp _ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  apply goodMul hp
  · exact_mod_cast goodInt hp 2
  · apply goodSum hp
    intro k hk
    have := mem_Icc.mp hk
    exact goodMul hp (goodG hp (by omega)) (goodG hp (by omega))
open Polynomial

/-- The rational polynomial integral from zero to one, defined on monomials. -/
private noncomputable def integ : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun n ↦ (1 / ((n:ℚ) + 1)) • LinearMap.id

private lemma integMono (n : ℕ) (a : ℚ) : integ (monomial n a) = a / (n+1) := by
  simp [integ, lsum_apply, sum_monomial_index, div_eq_inv_mul]

private lemma integDer (P : ℚ[X]) : integ (derivative P) = P.eval 1 - P.eval 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]; ring
  | monomial n a =>
    cases n with
    | zero => simp
    | succ n =>
      rw [derivative_monomial, integMono]
      simp [Nat.cast_add, eval_monomial]
      field_simp

private lemma prim (P : ℚ[X]) : ∃ F, derivative F = P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f,rfl⟩ := hp
    obtain ⟨g,rfl⟩ := hq
    exact ⟨f+g, map_add ..⟩
  | monomial n a =>
    use monomial (n+1) (a / (n+1))
    rw [derivative_monomial]
    simp [show (n:ℚ)+1 ≠ 0 by positivity]

private lemma integDouble (P : ℚ[X]) :
    2 * integ (P.comp (2*X)) = integ P + integ (P.comp (X+1)) := by
  obtain ⟨F, rfl⟩ := prim P
  have h := integDer (F.comp (2*X))
  have i := integDer (F.comp (X+1))
  simp [derivative_comp, eval_comp, two_mul] at h i
  simp only [add_mul, one_mul, map_add] at h
  norm_num at h i
  rw [integDer]
  simpa [two_mul] using (show integ ((derivative F).comp (X+X)) + integ ((derivative F).comp (X+X)) = eval 1 F - eval 0 F + integ ((derivative F).comp (X+1)) by linarith)

private noncomputable def binP (n : ℕ) : ℚ[X] := ((n.factorial:ℚ)⁻¹) • descPochhammer ℚ n

private lemma binEval (m n : ℕ) : (binP n).eval (m : ℚ) = m.choose n := by
  simp [binP, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_ne_zero]

private lemma extNat {P Q : ℚ[X]} (h : ∀ m : ℕ, P.eval (m:ℚ) = Q.eval (m:ℚ)) : P = Q :=
  P.eq_of_infinite_eval_eq Q ((Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
    (by rintro x ⟨m,rfl⟩; exact h m))

private lemma binShift (n : ℕ) : (binP (n+1)).comp (X+1) = binP (n+1) + binP n := by
  apply extNat
  intro m
  simp only [eval_comp, eval_add, eval_X, eval_one, ← Nat.cast_succ, binEval, Nat.choose_succ_succ, Nat.cast_add]
  ring

private lemma stirCoeff (n j : ℕ) : (descPochhammer ℚ n).coeff j = (s n j : ℚ) := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp [s, coeff_one]
  | succ n ih =>
    rw [descPochhammer_succ_right, mul_sub, coeff_sub, ← C_eq_natCast, coeff_mul_C]
    cases j with
    | zero => cases n <;> simp [ih, s]
    | succ j => simp [ih, s, mul_comm]

private noncomputable def b (n : ℕ) : ℚ := (-2)^n * integ (binP n)

private lemma bzero : b 0 = 1 := by
  simpa [b, binP] using integMono 0 1

private lemma bGreg (n : ℕ) (hn : 0 < n) : b n = -(2^n * g n) := by
  unfold b binP g
  rw [map_smul, integ, lsum_apply, sum_over_range _ (by simp), descPochhammer_natDegree]
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, stirCoeff]
  have hr : range (n+1) = insert 0 (Icc 1 n) := by ext; simp; omega
  rw [hr, sum_insert (by simp)]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [s, Int.cast_zero, mul_zero, zero_add]
  have he (x : ℕ) : 1 / ((x:ℚ)+1) * (s (k+1) x : ℚ) = (s (k+1) x : ℚ) / (x+1) := by ring
  simp_rw [he]
  rw [show (-2:ℚ) = 2*(-1) by norm_num, mul_pow]
  ring

private noncomputable def shp (j : ℕ) : ℚ[X] := X^(j+1) * (1-X)^j

private lemma shpLow (j n : ℕ) (h : n ≤ j) : (shp j).coeff n = 0 := by
  simp [shp, coeff_X_pow_mul', show ¬ j+1 ≤ n by omega]

private lemma shpTop (j : ℕ) : (shp j).coeff (j+1) = 1 := by
  simp only [shp, coeff_X_pow_mul', le_refl, reduceIte, Nat.sub_self]
  change constantCoeff ((1-X : ℚ[X])^j) = 1
  rw [map_pow, map_sub, map_one, show constantCoeff (X : ℚ[X]) = 0 by change (X : ℚ[X]).coeff 0 = 0; simp, sub_zero, one_pow]

private lemma shpHigh (j n : ℕ) (h : 2*j+1 < n) : (shp j).coeff n = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  unfold shp
  compute_degree
  omega

private lemma expandNat (m : ℕ) :
    (1 - 2 * X : ℚ[X]) ^ (2*m) =
      1 + (1-X) * ∑ j ∈ range m, C ((-4:ℚ)^(j+1) * m.choose (j+1)) * shp j := by
  rw [pow_mul, show (1-2*X : ℚ[X])^2 = (-4*X*(1-X))+1 by ring, add_pow, sum_range_succ']
  simp only [one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_sum]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp only [shp, map_mul, map_pow, map_neg, map_ofNat, map_natCast, mul_pow]
  rw [pow_succ (1-X)]
  ring

private lemma evalCoeff (m n : ℕ) :
    ((1-2*X : ℚ[X])^m).coeff n = (-2)^n * m.choose n := by
  have h : (1-2*X : ℚ[X]) = (1+X).comp (C (-2) * X) := by simp only [add_comp, one_comp, X_comp, map_neg, map_ofNat]; ring
  rw [h, ← pow_comp, comp_C_mul_X_coeff, coeff_one_add_X_pow]
  ring

private lemma partialEval (m n : ℕ) :
    (∑ j ∈ range (n+1), (-2:ℚ)^j * (2*m).choose j) =
      1 + ∑ j ∈ range n, (-4:ℚ)^(j+1) * m.choose (j+1) * (shp j).coeff n := by
  let P := ∑ j ∈ range m, C ((-4:ℚ)^(j+1) * m.choose (j+1)) * shp j
  have h k := congrArg (fun f : ℚ[X] ↦ f.coeff k) (expandNat m)
  change ∀ k, _ at h
  have hsum (t : ℕ) : (∑ j ∈ range (t+1), (-2:ℚ)^j * (2*m).choose j) = 1 + P.coeff t := by
    induction t with
    | zero =>
      have h0 := h 0
      change _ = (1+(1-X)*P).coeff 0 at h0
      simpa [evalCoeff, sub_mul] using h0
    | succ t ih =>
      have ht := h (t+1)
      change _ = (1+(1-X)*P).coeff (t+1) at ht
      simp [evalCoeff, sub_mul, coeff_one] at ht
      rw [sum_range_succ, ih, ht]
      ring
  rw [hsum]
  congr 1
  simp only [P, finsetSum_coeff, coeff_C_mul]
  rcases le_total m n with hmn | hnm
  · apply sum_subset_zero_on_sdiff (range_mono hmn) _ (by simp)
    intro j hj
    have := (mem_sdiff.mp hj).2
    simp only [mem_range, not_lt] at this
    simp [Nat.choose_eq_zero_of_lt (by omega : m < j+1)]
  · symm
    apply sum_subset_zero_on_sdiff (range_mono hnm) _ (by simp)
    intro j hj
    have := (mem_sdiff.mp hj).2
    simp only [mem_range, not_lt] at this
    simp [shpLow _ _ this]

/-- Integrate the coefficients of the binomial expansion with doubled argument. -/
private lemma expansion (n : ℕ) :
    b n = 1 + ∑ j ∈ range n, 2^(j+1) * b (j+1) * (shp j).coeff n := by
  have hpoly :
      ∑ j ∈ range (n+1), ((-2:ℚ)^j) • (binP j).comp (2*X) =
      1 + ∑ j ∈ range n, ((-4:ℚ)^(j+1) * (shp j).coeff n) • binP (j+1) := by
    apply extNat
    intro m
    simp only [eval_finsetSum, eval_smul, eval_comp, eval_mul, eval_ofNat, eval_X,
      ← Nat.cast_ofNat (R:=ℚ) (n:=2), ← Nat.cast_mul, binEval, smul_eq_mul, eval_add, eval_one]
    simpa only [mul_right_comm, Nat.cast_ofNat] using partialEval m n
  have hsum (m : ℕ) :
      integ (∑ j ∈ range (m+1), ((-2:ℚ)^j) • (binP j).comp (2*X)) = b m := by
    induction m with
    | zero => simp [binP, b]
    | succ m ih =>
      rw [sum_range_succ, map_add, ih, map_smul, smul_eq_mul]
      have hz := integDouble (binP (m+1))
      rw [binShift, map_add] at hz
      simp only [b, pow_succ]
      linarith only [congrArg (fun x : ℚ ↦ (-2)^m * x) hz]
  rw [← hsum, hpoly, map_add, map_sum]
  have hone : integ 1 = 1 := by simpa using integMono 0 1
  rw [hone]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [map_smul, smul_eq_mul, b, show (-4:ℚ) = 2*(-2) by norm_num, mul_pow]
  ring

private def loc : Subring ℚ where
  carrier := {x | good 2 x}
  zero_mem' := by simp [good]
  one_mem' := by simp [good]
  add_mem' := by
    intro x y hx hy hd
    exact (Nat.prime_two.dvd_mul.mp (hd.trans (Rat.add_den_dvd x y))).elim hx hy
  mul_mem' := goodMul Nat.prime_two
  neg_mem' := by simp [good]

private lemma shpInt (j i : ℕ) : (shp j).coeff i ∈ loc := by
  let f : ℤ[X] := X^(j+1) * (1-X)^j
  have he : shp j = f.map (Int.castRingHom ℚ) := by simp [shp, f]
  rw [he, coeff_map]
  exact goodInt Nat.prime_two _

private lemma invOdd (n : ℕ) : (1 - 2^(n+1) : ℚ)⁻¹ ∈ loc := by
  change good 2 _
  have hu : (1 - 2^(n+1) : ℚ) ≠ 0 := by
    have hh : (1:ℚ) < 2^(n+1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  unfold good
  rw [Rat.den_inv_of_ne_zero hu]
  have hf : (1-2^(n+1):ℚ) = ((1-2^(n+1):ℤ) : ℚ) := by norm_cast
  rw [hf, Rat.num_intCast]
  rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs]
  rw [abs_of_nonpos (by have := one_le_pow₀ (n:=n+1) (by decide : (1:ℤ) ≤ 2); omega), dvd_neg]
  rw [pow_succ]
  omega 

private theorem bInt (n : ℕ) : b n ∈ loc := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [bzero]; exact loc.one_mem
    | succ n =>
      have ha := expansion (n+1)
      rw [sum_range_succ, shpTop, mul_one] at ha
      let z := 1 + ∑ j ∈ range n, 2^(j+1) * b (j+1) * (shp j).coeff (n+1)
      have hz : z ∈ loc := by
        apply loc.add_mem loc.one_mem
        apply loc.sum_mem
        intro j hj
        exact loc.mul_mem (loc.mul_mem (loc.pow_mem (show (2:ℚ) ∈ loc from goodInt Nat.prime_two 2) _)
          (ih _ (by have := mem_range.mp hj; omega))) (shpInt j (n+1))
      have he : (1-2^(n+1))* b (n+1) = z := by dsimp [z]; linarith
      have hunit : (1-2^(n+1):ℚ) ≠ 0 := sub_ne_zero.mpr (ne_of_lt (one_lt_pow₀ (by norm_num) (by omega)))
      have hre : b (n+1) = (1-2^(n+1))⁻¹ * z := by rw [← he, ← mul_assoc, inv_mul_cancel₀ hunit, one_mul]
      rw [hre]
      exact loc.mul_mem (invOdd n) hz

private noncomputable def cut (K : ℕ) : ℚ[X] :=
  ∑ j ∈ range K, C (2^(j+1)*b (j+1)) * shp j

private lemma cutCoeff (K i : ℕ) :
    (cut K).coeff i = ∑ j ∈ range K, 2^(j+1)*b (j+1)*(shp j).coeff i := by
  simp only [cut, finsetSum_coeff, coeff_C_mul]

private lemma cutInt (K i : ℕ) : (cut K).coeff i ∈ loc := by
  rw [cutCoeff]
  apply loc.sum_mem
  intro j hj
  exact loc.mul_mem (loc.mul_mem (loc.pow_mem (show (2:ℚ) ∈ loc from goodInt Nat.prime_two 2) _)
    (bInt _)) (shpInt j i)

private lemma cutZero (K i : ℕ) (hi : 2*K ≤ i) : (cut K).coeff i = 0 := by
  rw [cutCoeff]
  apply sum_eq_zero
  intro j hj
  simp [shpHigh j i (by have := mem_range.mp hj; omega)]

private lemma cutAtZero (K : ℕ) : (cut K).coeff 0 = 0 := by
  simp [cutCoeff, shpLow]

private lemma bone : b 1 = -1 := by
  rw [bGreg 1 (by decide)]
  norm_num [g, s]

private lemma cutAtOne {K : ℕ} (hK : 0 < K) : (cut K).coeff 1 = -2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  rw [cutCoeff, sum_range_succ']
  simp [shpLow, shpTop, bone]

private lemma cutEval {K : ℕ} (hK : 0 < K) : (cut K).eval 1 = -2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  simp [cut, sum_range_succ', eval_finsetSum, shp, bone]

private lemma cutPartial {K t : ℕ} (hk : 0 < K) (ht : 2*K ≤ t) :
    ∑ j ∈ range t, (cut K).coeff j = -2 := by
  have h : (cut K).natDegree < t := by
    apply lt_of_not_ge
    intro he
    have hz := cutZero K _ (ht.trans he)
    rw [coeff_natDegree] at hz
    have hpoly := leadingCoeff_eq_zero.mp hz
    have := cutEval hk
    rw [hpoly] at this
    norm_num at this
  simpa [eval_eq_sum_range' h] using cutEval hk

private def congr2 (K : ℕ) (x y : ℚ) : Prop := (x-y) / 2^K ∈ loc

private lemma congSum {α : Type*} {K : ℕ} (s : Finset α) (f g : α → ℚ)
    (h : ∀ j ∈ s, congr2 K (f j) (g j)) :
    congr2 K (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  unfold congr2
  rw [← sum_sub_distrib, sum_div]
  exact loc.sum_mem h

private lemma congMul {K : ℕ} {x y u v : ℚ} (h : congr2 K x y) (l : congr2 K u v)
    (hu : u ∈ loc) (hy : y ∈ loc) : congr2 K (x*u) (y*v) := by
  unfold congr2
  rw [show (x*u-y*v)/2^K = ((x-y)/2^K)*u + y*((u-v)/2^K) by ring]
  exact loc.add_mem (loc.mul_mem h hu) (loc.mul_mem hy l)

private lemma approximate (K i : ℕ) : congr2 (K+1) (b i) (1+(cut K).coeff i) := by
  unfold congr2
  rw [expansion i, cutCoeff, add_sub_add_left_eq_sub]
  rcases le_total i K with hi | hi
  · have he : (∑ j ∈ range i, 2^(j+1) * b (j+1) * (shp j).coeff i) =
        ∑ j ∈ range K, 2^(j+1) * b (j+1) * (shp j).coeff i := by
      apply sum_subset_zero_on_sdiff (range_mono hi) _ (by simp)
      intro j hj
      have := (mem_sdiff.mp hj).2
      simp only [mem_range, not_lt] at this
      simp [shpLow j i this]
    rw [he, sub_self, zero_div]
    exact loc.zero_mem
  · rw [← sum_Ico_eq_sub _ hi, sum_div]
    apply loc.sum_mem
    intro j hj
    have hkj : K+1 ≤ j+1 := by have := (mem_Ico.mp hj).1; omega
    rw [← pow_sub_mul_pow (2:ℚ) hkj]
    have he (u v : ℚ) : 2^(j+1-(K+1))*2^(K+1)*u*v/2^(K+1) = 2^(j+1-(K+1))*u*v := by field_simp
    rw [he]
    exact loc.mul_mem (loc.mul_mem (loc.pow_mem (show (2:ℚ) ∈ loc from goodInt Nat.prime_two 2) _)
      (bInt _)) (shpInt j i)

private theorem sumOne (n : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ Icc 1 n, f j = ∑ i ∈ range n, f (1+i) := by
  have h : Icc 1 n = Ico 1 (n+1) := by ext; simp
  rw [h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]

private noncomputable def convB (n : ℕ) : ℚ :=
  ∑ i ∈ Icc 1 n, b i * b (n+2-i)

/-- For separated indices the two correction polynomials cannot both contribute. -/
private lemma convCong {K n : ℕ} (hK : 0 < K) (hn : 4*K ≤ n+3) (hn3 : 3 ≤ n) :
    congr2 (K+1) (convB n) ((n:ℚ)-2) := by
  let c := (cut K).coeff
  have h₁ : ∑ j ∈ range n, c (1+j) = -2 := by
    have h := cutPartial (t:=n+1) hK (by omega)
    rw [sum_range_succ', cutAtZero, add_zero] at h
    simpa only [c, add_comm] using h
  have h₂ : ∑ j ∈ range n, c (2+j) = 0 := by
    have h := cutPartial (t:=n+2) hK (by omega)
    rw [sum_range_succ', sum_range_succ', cutAtZero, cutAtOne hK] at h
    change (∑ j ∈ range n, c (j+1+1)) + -2 + 0 = -2 at h
    simp only [show ∀ j : ℕ, 2+j = j+1+1 by omega]
    linarith
  have h₃ : ∑ j ∈ range n, c (n+2-(1+j)) = 0 := by
    rw [← h₂, ← sum_range_reflect (fun j ↦ c (2+j)) n]
    apply sum_congr rfl
    intro j hj
    congr 1
    have := mem_range.mp hj
    omega
  have he : (∑ i ∈ Icc 1 n, (1+c i)*(1+c (n+2-i))) = (n:ℚ)-2 := by
    rw [sumOne]
    have ht (j : ℕ) (hj : j ∈ range n) :
        (1+c (1+j))*(1+c (n+2-(1+j))) = 1 + c (1+j) + c (n+2-(1+j)) := by
      have hj' := mem_range.mp hj
      by_cases hh : 2*K ≤ 1+j
      · simp [c, cutZero K _ hh]
      · simp [c, cutZero K (n+2-(1+j)) (by omega)]
    rw [sum_congr rfl ht, sum_add_distrib, sum_add_distrib, h₁, h₃]
    simp
    ring
  rw [← he]
  apply congSum
  intro i hi
  exact congMul (approximate K i) (approximate K _) (bInt _) (loc.add_mem loc.one_mem (cutInt K i))

private noncomputable def orig (n : ℕ) : ℚ :=
  2 * (∑ k ∈ Icc 1 n, g k * g (n+2-k)) / (n+1)

private lemma convOrig (n : ℕ) : convB n = 2^(n+1) * (n+1:ℚ) * orig n := by
  unfold convB orig
  have he (k : ℕ) (hk : k ∈ Icc 1 n) :
      b k * b (n+2-k) = 2^(n+2) * (g k * g (n+2-k)) := by
    have h := mem_Icc.mp hk
    rw [bGreg k (by omega), bGreg _ (by omega)]
    rw [show n+2 = k+(n+2-k) by omega] at ⊢
    simp only [pow_add]
    ring_nf
    all_goals congr 2
    all_goals omega
  rw [sum_congr rfl he, ← mul_sum, pow_succ (2:ℚ) (n+1)]
  field_simp

private lemma clearTwo (x : ℚ) : 2^(padicValNat 2 x.den)*x ∈ loc := by
  let m := x.den.divMaxPow 2
  have hnm : ¬ 2 ∣ m := Nat.not_dvd_divMaxPow (by decide) x.den_nz
  have he : (2:ℚ)^(padicValNat 2 x.den) * (m:ℚ) = x.den := by
    exact_mod_cast Nat.pow_padicValNat_mul_divMaxPow 2 x.den
  have hm : (m:ℚ) ≠ 0 := by exact_mod_cast (fun h ↦ hnm (h ▸ dvd_zero _) : m ≠ 0)
  have hh : 2^(padicValNat 2 x.den)*x = x.num / (m:ℚ) := by
    apply (eq_div_iff hm).mpr
    rw [mul_right_comm, he, mul_comm, Rat.mul_den_eq_num]
  rw [hh]
  exact goodDiv Nat.prime_two (goodInt Nat.prime_two _) hnm

private lemma natCong {d k : ℕ} (h : (d:ℚ)/2^k ∈ loc) : 2^k ∣ d := by
  let x : ℚ := d/2^k
  have hc : (2^k).Coprime x.den := (Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left k
  have he : (d:ℤ)*x.den = (2:ℤ)^k*x.num := by
    have hh := x.mul_den_eq_num
    change ((d:ℚ)/2^k) * x.den = x.num at hh
    field_simp at hh
    exact_mod_cast (show (d:ℚ)*x.den = 2^k*x.num by linarith)
  apply hc.dvd_of_dvd_mul_right
  rw [← Int.natCast_dvd_natCast]
  push_cast
  exact ⟨x.num, he⟩

private lemma fourBound (K : ℕ) (h : 1 ≤ K) : 4*K ≤ 2^(K+1) := by
  induction K, h using Nat.le_induction with
  | base => decide
  | succ K h ih => rw [pow_succ]; omega

/-- The scaled convolution is congruent to n-2, a positive integer smaller than the modulus. -/
private lemma tail {n q : ℕ} (hn : 3 ≤ n) (hql : q ≤ n+2) :
    q ≤ 2^(padicValNat 2 (a n)+1)-1 := by
  let K := (n+3)/4
  let v := padicValNat 2 (a n)
  change q ≤ 2^(v+1)-1
  have hk : 1 ≤ K := by dsimp [K]; omega
  have hkn : 4*K ≤ n+3 := by dsimp [K]; omega
  have hnk : n ≤ 4*K := by dsimp [K]; omega
  have hb := fourBound K hk
  have hbig : n+2 < 2^(K+2) := by rw [pow_succ]; omega
  by_contra! hh
  have hpow : 2^(v+1) ≤ 2^(K+2) := by omega
  have hv := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hle : v+(K+1) ≤ n+1 := by omega
  have had : a n = (orig n).den := if_neg (by omega : n ≠ 0)
  have hclear : 2^v * orig n ∈ loc := by simpa [v, had] using clearTwo (orig n)
  have hx : convB n / 2^(K+1) ∈ loc := by
    rw [convOrig, ← pow_sub_mul_pow (2:ℚ) hle, pow_add]
    have he (u x : ℚ) : u * (2^v*2^(K+1)) * (n+1:ℚ) * x / 2^(K+1) =
        u * ((n:ℚ)+1) * (2^v*x) := by field_simp
    rw [he]
    exact loc.mul_mem (loc.mul_mem (loc.pow_mem (show (2:ℚ) ∈ loc from goodInt Nat.prime_two 2) _)
      (loc.add_mem (show (n:ℚ) ∈ loc from goodInt Nat.prime_two (n:ℤ)) loc.one_mem)) hclear
  have hc := convCong (K:=K) (n:=n) (by omega) hkn hn
  have hz : ((n-2:ℕ):ℚ) / 2^(K+1) ∈ loc := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    convert loc.sub_mem hx hc using 1
    ring
  have hd := Nat.le_of_dvd (by omega : 0 < n-2) (natCong hz)
  omega

private theorem greg1 : g 1 = 1 / 2 := by
  norm_num [g, sumOne, sum_range_succ, s, Nat.factorial_succ]

private theorem greg2 : g 2 = 1 / 12 := by
  norm_num [g, sumOne, sum_range_succ, s, Nat.factorial_succ]

private theorem greg3 : g 3 = 1 / 24 := by
  norm_num [g, sumOne, sum_range_succ, s, Nat.factorial_succ]

private theorem den1 : a 1 = 24 := by
  norm_num [a, sumOne, sum_range_succ, greg1, greg2]

private theorem den2 : a 2 = 54 := by
  norm_num [a, sumOne, sum_range_succ, greg1, greg2, greg3]


theorem OMA.solution : OMA.R_oeis_a332541_R2.H2 := by
  intro n q hn hq ho hd
  have hql := primeBound (by omega : n ≠ 0) hq hd
  by_cases hn3 : 3 ≤ n
  · exact tail hn3 hql
  have ha : a n ≠ 0 := by
    change (if n = 0 then 1 else (orig n).den) ≠ 0
    rw [if_neg (by omega : n ≠ 0)]
    exact Rat.den_nz _
  have he : 2^1 ∣ a n := by
    interval_cases n
    · rw [den1]; decide
    · rw [den2]; decide
  have hv := (Nat.pow_dvd_iff_le_padicValNat (by decide) ha).mp he
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hv)
  obtain ⟨j,hj⟩ := ho
  omega
