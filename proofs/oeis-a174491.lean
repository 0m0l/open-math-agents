import OMAStatements.S_oeis_a174491
import Mathlib

namespace OMA_oeis_a174491_Proof

open OMA.S_oeis_a174491 Finset PowerSeries

-- Part 1: p-adic integrality and Dieudonné-Dwork lemma for odd primes.

def q41 (p : ℕ) [Fact p.Prime] (x : ℚ) : Prop :=
  Rat.padicValuation p x ≤ 1

def q40 (p e : ℕ) [Fact p.Prime] (x : ℚ) : Prop :=
  q41 p (x / (p : ℚ) ^ e)

lemma q25 (p : ℕ) [Fact p.Prime] : q41 p 0 := by
  simp [q41]

lemma q34 (p : ℕ) [Fact p.Prime] : q41 p 1 := by
  simp [q41]

lemma q31 (p : ℕ) [Fact p.Prime] (z : ℤ) : q41 p z :=
  Int.padicValuation_le_one p z

lemma q33 (p : ℕ) [Fact p.Prime] (n : ℕ) : q41 p n :=
  mod_cast q31 p n

lemma q30 {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : q41 p x) (hy : q41 p y) :
    q41 p (x + y) :=
  (Rat.padicValuation p).map_add_le hx hy

lemma q36 {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : q41 p x) (hy : q41 p y) :
    q41 p (x - y) :=
  (Rat.padicValuation p).map_sub_le hx hy

lemma q32 {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : q41 p x) (hy : q41 p y) :
    q41 p (x * y) :=
  ((Rat.padicValuation p).map_mul x y).trans_le (mul_le_one' hx hy)

lemma q35 {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : q41 p x) (k : ℕ) :
    q41 p (x ^ k) := by
  induction k with
  | zero => simp [q34]
  | succ k ih => rw [pow_succ]; exact q32 ih hx

lemma q37 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, q41 p (f i)) : q41 p (∑ i ∈ s, f i) :=
  (Rat.padicValuation p).map_sum_le hf

lemma q10 {p : ℕ} [Fact p.Prime] (a : ℤ) {b : ℕ} (hb : b.Coprime p) :
    q41 p ((a : ℚ) / (b : ℚ)) := by
  rw [q41, Rat.padicValuation_le_one_iff]
  by_cases hb0 : b = 0
  · subst hb0
    exfalso
    exact (Fact.out : p.Prime).ne_one ((Nat.coprime_zero_left p).mp hb)
  · have q154 : ((a : ℚ) / (b : ℚ)).den ∣ b := by
      have hq : (a : ℚ) / (b : ℚ) = Rat.divInt a b := by simp [Rat.divInt_eq_div]
      rw [hq]
      exact Int.natCast_dvd_natCast.mp (Rat.den_dvd a b)
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mp (hb.coprime_dvd_left q154).symm

lemma q8 {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : q41 p x)
    {b : ℕ} (hb : b.Coprime p) : q41 p (x / b) := by
  rw [div_eq_mul_one_div]
  exact q32 hx (by simpa using q10 1 hb)

lemma q20 {p : ℕ} [Fact p.Prime] (x : ℚ) : q40 p 0 x ↔ q41 p x := by
  simp [q40]

lemma q26 {p e : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : q40 p e x) (hy : q40 p e y) : q40 p e (x + y) := by
  unfold q40 at hx hy ⊢
  rw [add_div]
  exact q30 hx hy

lemma q28 {p e : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : q40 p e x) (hy : q40 p e y) : q40 p e (x - y) := by
  unfold q40 at hx hy ⊢
  rw [sub_div]
  exact q36 hx hy

lemma q29 {p e : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, q40 p e (f i)) : q40 p e (∑ i ∈ s, f i) := by
  unfold q40 at hf ⊢
  rw [sum_div]
  exact q37 s _ hf

lemma q27 {p e₁ e₂ : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : q40 p e₁ x) (hy : q40 p e₂ y) : q40 p (e₁ + e₂) (x * y) := by
  unfold q40 at hx hy ⊢
  rw [pow_add, ← div_mul_div_comm]
  exact q32 hx hy

lemma q15 {p e : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : q40 p e x) (hy : q41 p y) : q40 p e (x * y) := by
  simpa using q27 hx ((q20 y).mpr hy)

lemma q21 {p e : ℕ} [Fact p.Prime] (k : ℕ) (hk : e ≤ k) :
    q40 p e ((p : ℚ) ^ k) := by
  have q136 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold q40
  have heq : (p : ℚ) ^ k / (p : ℚ) ^ e = (p : ℚ) ^ (k - e) := by
    rw [div_eq_iff (pow_ne_zero e q136), ← pow_add, Nat.sub_add_cancel hk]
  rw [heq]
  exact q35 (q33 p p) _

lemma q13 {p e : ℕ} [Fact p.Prime] {z : ℤ} (hz : ((p ^ e : ℕ) : ℤ) ∣ z) :
    q40 p e (z : ℚ) := by
  obtain ⟨q, rfl⟩ := hz
  have q136 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold q40
  push_cast
  rw [mul_div_cancel_left₀ _ (pow_ne_zero e q136)]
  exact q31 p q

lemma q6 {p e N : ℕ} [Fact p.Prime] {x : ℚ} (hN : N ≠ 0)
    (hx : q40 p (e + N.factorization p) x) : q40 p e (x / N) := by
  set a := N.factorization p
  set N' := N / p ^ a
  have q69 : N'.Coprime p := (Nat.coprime_ordCompl Fact.out hN).symm
  have q71 : p ^ a * N' = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have heq : (x / (N : ℚ)) / (p : ℚ) ^ e = (x / (p : ℚ) ^ (e + a)) / (N' : ℚ) := by
    rw [← q71]
    push_cast
    rw [pow_add]
    ring
  unfold q40 at hx ⊢
  rw [heq]
  exact q8 hx q69

lemma q5 {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : q40 p 1 ((p : ℚ) * x)) : q41 p x := by
  have q136 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold q40 at hx
  simpa [pow_one, mul_div_cancel_left₀ x q136] using hx

lemma q23 {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : q41 p x) :
    q40 p 1 (x ^ p - x) := by
  rw [q41, Rat.padicValuation_le_one_iff] at hx
  have q72 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have q152 : Nat.Coprime x.den p := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hx |>.symm
  have q143 : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have q124 : x ^ p - x =
      ((x.num ^ p - x.num * (x.den : ℤ) ^ (p - 1) : ℤ) : ℚ) / ((x.den ^ p : ℕ) : ℚ) := by
    conv_lhs => rw [q143, div_pow]
    have h1 : (x.den : ℚ) ^ p = (x.den : ℚ) * (x.den : ℚ) ^ (p - 1) := by
      have q108 : 0 < p := (Fact.out : p.Prime).pos
      conv_lhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one]
    push_cast
    rw [div_sub_div _ _ (pow_ne_zero p q72) q72, div_eq_div_iff
      (mul_ne_zero (pow_ne_zero p q72) q72) (pow_ne_zero p q72), h1]
    ring
  rw [q124]
  have q154 : ((p : ℕ) : ℤ) ∣ x.num ^ p - x.num * (x.den : ℤ) ^ (p - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have q49 : IsUnit ((x.den : ℕ) : ZMod p) := by
      rw [ZMod.isUnit_iff_coprime]
      exact q152
    obtain ⟨u, hu⟩ := q49
    have q110 : ((x.den : ZMod p) ^ (p - 1)) = 1 := by
      rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.units_pow_card_sub_one_eq_one, Units.val_one]
    have q66 : (x.num : ZMod p) ^ p = (x.num : ZMod p) := ZMod.pow_card _
    rw [q66, q110, mul_one, sub_self]
  have h1 : q40 p 1 ((x.num ^ p - x.num * (x.den : ℤ) ^ (p - 1) : ℤ) : ℚ) :=
    q13 (p := p) (e := 1) (by simpa using q154)
  have q55 : (x.den ^ p).Coprime p := q152.pow_left p
  unfold q40 at h1 ⊢
  rw [div_right_comm]
  exact q8 h1 q55

lemma q1 (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative]
      push_cast
      ring

lemma q24 {Y₁ Y₂ H : PowerSeries ℚ} (hc : constantCoeff Y₁ = constantCoeff Y₂)
    (hH0 : constantCoeff H = 0)
    (h1 : X * derivative ℚ Y₁ = Y₁ * H) (h2 : X * derivative ℚ Y₂ = Y₂ * H) :
    Y₁ = Y₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simpa [coeff_zero_eq_constantCoeff] using hc
      | succ n =>
          have q134 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have he1 : ((n + 1 : ℕ) : ℚ) * coeff (n + 1) Y₁ = coeff (n + 1) (Y₁ * H) := by
            rw [← q1, h1]
          have he2 : ((n + 1 : ℕ) : ℚ) * coeff (n + 1) Y₂ = coeff (n + 1) (Y₂ * H) := by
            rw [← q1, h2]
          have q79 : coeff (n + 1) (Y₁ * H) = coeff (n + 1) (Y₂ * H) := by
            rw [coeff_mul, coeff_mul]
            refine sum_congr rfl fun ij hij => ?_
            rw [HasAntidiagonal.mem_antidiagonal] at hij
            cases hij_snd : ij.2 with
            | zero =>
                have q148 : coeff 0 H = 0 := by simpa [coeff_zero_eq_constantCoeff] using hH0
                simp [q148]
            | succ k =>
                have q127 : ij.1 < n + 1 := by omega
                rw [ih ij.1 q127]
          rw [q79, ← he2] at he1
          exact mul_left_cancel₀ q134 he1

lemma q16 {p : ℕ} [Fact p.Prime] {A B : PowerSeries ℚ}
    (hA : ∀ n, q41 p (coeff n A)) (hB : ∀ n, q41 p (coeff n B)) (n : ℕ) :
    q41 p (coeff n (A * B)) := by
  rw [coeff_mul]
  exact q37 _ _ fun ij _ => q32 (hA ij.1) (hB ij.2)

lemma q17 {p : ℕ} [Fact p.Prime] {A : PowerSeries ℚ}
    (hA : ∀ n, q41 p (coeff n A)) (k n : ℕ) :
    q41 p (coeff n (A ^ k)) := by
  induction k generalizing n with
  | zero =>
      rw [pow_zero, coeff_one]
      split_ifs <;> [exact q34 p; exact q25 p]
  | succ k ih =>
      rw [pow_succ]
      exact q16 ih hA n

lemma q2 {p : ℕ} [Fact p.Prime] {A B : PowerSeries ℚ}
    (hA : ∀ n, q41 p (coeff n A)) (hB : ∀ n, q41 p (coeff n B)) (n : ℕ) :
    q40 p 1 (coeff n ((A + B) ^ p - A ^ p - B ^ p)) := by
  have q108 : 0 < p := (Fact.out : p.Prime).pos
  have q155 : (A + B) ^ p - A ^ p - B ^ p =
      ∑ k ∈ Ioo 0 p, (p.choose k) • (A ^ k * B ^ (p - k)) := by
    rw [add_pow]
    rw [Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1), sum_Ico_succ_top q108]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self, mul_one,
      show Ico 1 p = Ioo 0 p from by ext x; simp only [mem_Ico, mem_Ioo]; omega]
    have q141 : ∑ k ∈ Ioo 0 p, A ^ k * B ^ (p - k) * ((p.choose k : ℕ) : PowerSeries ℚ) =
        ∑ k ∈ Ioo 0 p, (p.choose k) • (A ^ k * B ^ (p - k)) :=
      sum_congr rfl fun k _ => by rw [mul_comm, nsmul_eq_mul]
    rw [← q141]
    ring
  rw [q155, map_sum]
  refine q29 _ _ fun k hk => ?_
  rw [mem_Ioo] at hk
  have q73 : p ∣ p.choose k := (Fact.out : p.Prime).dvd_choose_self hk.1.ne' hk.2
  rw [map_nsmul, nsmul_eq_mul]
  exact q27 (q13 (by simpa using Int.natCast_dvd_natCast.mpr q73))
    ((q20 _).mpr (q16 (q17 hA k) (q17 hB (p - k)) n))

private noncomputable def q38 (n : ℕ) (E : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ j ∈ range n, C (coeff j E) * X ^ j

lemma q4 {n : ℕ} (hn : 0 < n) (E : PowerSeries ℚ) :
    constantCoeff (q38 n E) = constantCoeff E := by
  unfold q38
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr hn), map_add, map_sum]
  have h0 : constantCoeff (C (coeff 0 E) * X ^ 0) = constantCoeff E := by
    simp [coeff_zero_eq_constantCoeff]
  have q140 : ∑ j ∈ (range n).erase 0, constantCoeff (C (coeff j E) * X ^ j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [mem_erase] at hj
    simp [hj.1]
  rw [h0, q140, add_zero]

lemma q18 {n k : ℕ} (E : PowerSeries ℚ) :
    coeff k (q38 n E) = if k < n then coeff k E else 0 := by
  unfold q38
  rw [map_sum]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k < n
  · rw [if_pos hk, sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro h; exact False.elim (h (mem_range.mpr hk))
  · rw [if_neg hk]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    rw [if_neg (by omega)]

lemma q3 {p : ℕ} [Fact p.Prime] (E : PowerSeries ℚ) (n : ℕ)
    (hE : ∀ j < n, q41 p (coeff j E)) :
    ∀ m, q40 p 1 (coeff m ((q38 n E) ^ p -
      ∑ j ∈ range n, C (coeff j E ^ p) * X ^ (p * j))) := by
  induction n with
  | zero =>
      intro m
      simp only [q38, range_zero, sum_empty, zero_pow (Fact.out : p.Prime).ne_zero,
        sub_zero, map_zero]
      unfold q40
      simp [q25]
  | succ n ih =>
      intro m
      have ih' := ih (fun j hj => hE j (by omega))
      have q113 : q38 (n + 1) E = q38 n E + C (coeff n E) * X ^ n := by
        unfold q38
        rw [sum_range_succ]
      have q53 : ∑ j ∈ range (n + 1), C (coeff j E ^ p) * X ^ (p * j) =
          (∑ j ∈ range n, C (coeff j E ^ p) * X ^ (p * j)) +
            (C (coeff n E) * X ^ n) ^ p := by
        rw [sum_range_succ, mul_pow, ← map_pow (C : ℚ →+* PowerSeries ℚ), ← pow_mul, mul_comm n p]
      rw [q113, q53]
      have q112 : (q38 n E + C (coeff n E) * X ^ n) ^ p -
          ((∑ j ∈ range n, C (coeff j E ^ p) * X ^ (p * j)) + (C (coeff n E) * X ^ n) ^ p) =
          ((q38 n E + C (coeff n E) * X ^ n) ^ p - (q38 n E) ^ p -
            (C (coeff n E) * X ^ n) ^ p) +
          ((q38 n E) ^ p - ∑ j ∈ range n, C (coeff j E ^ p) * X ^ (p * j)) := by
        ring
      rw [q112, map_add]
      refine q26 ?_ (ih' m)
      refine q2 ?_ ?_ m
      · intro k
        rw [q18]
        split_ifs with hk
        · exact hE k (by omega)
        · exact q25 p
      · intro k
        rw [coeff_C_mul_X_pow]
        split_ifs with hk
        · exact hE n (Nat.lt_succ_self n)
        · exact q25 p

lemma q0 {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (E : PowerSeries ℚ) (hE0 : constantCoeff E = 1) :
    coeff n (E ^ p) = coeff n ((q38 n E) ^ p) + (p : ℚ) * coeff n E := by
  let Q := q38 n E
  let A := Q + C (coeff n E) * X ^ n
  have q45 : ∀ k ≤ n, coeff k (E - A) = 0 := by
    intro k hk
    rw [map_sub, map_add, q18, coeff_C_mul_X_pow]
    rcases lt_or_eq_of_le hk with hlt | q128
    · rw [if_pos hlt, if_neg (by omega)]; ring
    · subst q128; rw [if_neg (lt_irrefl k), if_pos rfl]; ring
  have q51 : coeff n (E ^ p) = coeff n (A ^ p) := by
    rw [← sub_eq_zero, ← map_sub]
    obtain ⟨W, hW⟩ := sub_dvd_pow_sub_pow E A p
    rw [hW, coeff_mul]
    refine sum_eq_zero fun ij hij => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    rw [q45 ij.1 (by omega), zero_mul]
  rw [q51]
  dsimp [A]
  rw [add_comm Q _, add_pow, map_sum]
  have q108 : 0 < p := (Fact.out : p.Prime).pos
  rw [Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1),
    sum_eq_sum_Ico_succ_bot (by omega : 1 < p + 1)]
  have hk0 : coeff n ((C (coeff n E) * X ^ n) ^ 0 * Q ^ (p - 0) * ((p.choose 0 : ℕ) : PowerSeries ℚ)) =
      coeff n (Q ^ p) := by simp
  have hk1 : coeff n ((C (coeff n E) * X ^ n) ^ 1 * Q ^ (p - 1) * ((p.choose 1 : ℕ) : PowerSeries ℚ)) =
      (p : ℚ) * coeff n E := by
    simp only [Nat.choose_one_right, pow_one]
    rw [mul_comm _ (p : PowerSeries ℚ), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul,
      mul_assoc (C (coeff n E))]
    have q151 : constantCoeff (Q ^ (p - 1)) = 1 := by
      rw [map_pow, q4 hn, hE0, one_pow]
    have q160 : coeff n (C (coeff n E) * (X ^ n * Q ^ (p - 1))) = coeff n E := by
      have q144 : coeff (0 + n) (X ^ n * Q ^ (p - 1)) = coeff 0 (Q ^ (p - 1)) :=
        coeff_X_pow_mul ..
      rw [zero_add] at q144
      rw [coeff_C_mul, q144, coeff_zero_eq_constantCoeff, q151, mul_one]
    rw [q160]
  have q140 : ∑ k ∈ Ico 2 (p + 1),
      coeff n ((C (coeff n E) * X ^ n) ^ k * Q ^ (p - k) * ((p.choose k : ℕ) : PowerSeries ℚ)) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [mem_Ico] at hk
    rw [mul_pow, ← map_pow (C : ℚ →+* PowerSeries ℚ), ← pow_mul,
      mul_comm _ ((p.choose k : ℕ) : PowerSeries ℚ), ← nsmul_eq_mul,
      map_nsmul, nsmul_eq_mul, coeff_mul]
    have q46 : ∀ ij ∈ antidiagonal n,
        coeff ij.1 (C (coeff n E ^ k) * X ^ (n * k)) * coeff ij.2 (Q ^ (p - k)) = 0 := by
      intro ij hij
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      rw [coeff_C_mul_X_pow]
      have hne : ij.1 ≠ n * k := by nlinarith
      rw [if_neg hne, zero_mul]
    rw [sum_eq_zero q46, mul_zero]
  rw [hk0, hk1, q140, add_zero]

lemma q22 {p : ℕ} [Fact p.Prime] {c : ℕ → ℚ} (hc0 : c 0 = 0)
    (q97 : ∀ n, q41 p (c n))
    (q54 : ∀ k, 1 ≤ k → q40 p (k.factorization p + 1) (c (p * k) - c k))
    {E : PowerSeries ℚ} (hE0 : constantCoeff E = 1)
    (hODE : X * derivative ℚ E = E * PowerSeries.mk c) :
    ∀ n, q41 p (coeff n E) := by
  set q114 : PowerSeries ℚ := PowerSeries.mk c
  let g : ℕ → ℚ := fun n =>
    if n = 0 then 0 else if p ∣ n then (c n - c (n / p)) / n else c n / n
  let q115 : PowerSeries ℚ := PowerSeries.mk g
  have q92 : ∀ n, q41 p (coeff n q115) := by
    intro n
    rw [coeff_mk]
    dsimp [g]
    split_ifs with hn0 hpdvd
    · exact q25 p
    · obtain ⟨k, rfl⟩ := hpdvd
      have q102 : 1 ≤ k := by
        by_contra hk0
        have q128 : k = 0 := by omega
        subst q128
        exact hn0 (mul_zero p)
      have q108 : 0 < p := (Fact.out : p.Prime).pos
      rw [Nat.mul_div_cancel_left k q108]
      have q154 := q54 k q102
      have q156 : (p * k).factorization p = k.factorization p + 1 := by
        rw [Nat.factorization_mul (Fact.out : p.Prime).ne_zero (by omega),
          Finsupp.add_apply, (Fact.out : p.Prime).factorization_self, add_comm]
      rw [← q156] at q154
      have q109 : p * k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos q108 q102)
      have q125 : q40 p (0 + (p * k).factorization p) (c (p * k) - c k) := by
        rw [zero_add]
        exact q154
      have h0 := q6 q109 q125
      rwa [q20] at h0
    · have q106 : n.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpdvd).symm
      exact q8 (q97 n) q106
  have hG0 : constantCoeff q115 = 0 := by simp [q115, g]
  have q157 : HasSubst ((p : ℚ) • q115) :=
    HasSubst.of_constantCoeff_zero (by
      change MvPowerSeries.constantCoeff ((p : ℚ) • q115) = 0
      rw [MvPowerSeries.constantCoeff_smul]
      have : MvPowerSeries.constantCoeff q115 = 0 := hG0
      rw [this, smul_zero])
  let F : PowerSeries ℚ := (exp ℚ).subst ((p : ℚ) • q115)
  have hF0 : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_subst' q157]
    rw [finsum_eq_single _ 0]
    · simp
    · intro k hk
      have q138 : constantCoeff (((p : ℚ) • q115) ^ k) = 0 := by
        rw [map_pow, constantCoeff_smul, hG0, smul_zero, zero_pow hk]
      rw [coeff_zero_eq_constantCoeff, q138, smul_zero]
  have q90 : ∀ n, 1 ≤ n → q40 p 1 (coeff n F) := by
    intro n hn
    rw [coeff_subst' q157]
    have q165 : finsum (fun k => coeff k (exp ℚ) • coeff n (((p : ℚ) • q115) ^ k)) =
        ∑ k ∈ Icc 1 n, coeff k (exp ℚ) * ((p : ℚ) ^ k * coeff n (q115 ^ k)) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Icc 1 n)]
      · refine sum_congr rfl fun k _ => ?_
        rw [smul_eq_mul, smul_pow, coeff_smul, smul_eq_mul]
      · intro k hk
        rw [Function.mem_support] at hk
        rw [Finset.mem_coe, mem_Icc]
        by_contra hnot
        apply hk
        cases k with
        | zero => simp [Nat.ne_of_gt hn]
        | succ k =>
            have hlt : n < k + 1 := by omega
            have q162 : coeff n (((p : ℚ) • q115) ^ (k + 1)) = 0 := by
              rw [smul_pow, coeff_smul, smul_eq_mul]
              have q94 : coeff n (q115 ^ (k + 1)) = 0 := by
                have hX : q115 = X * PowerSeries.mk (fun j => g (j + 1)) := by
                  ext j
                  cases j with
                  | zero => simp [q115, g]
                  | succ j => simp [q115]
                rw [hX, mul_pow, coeff_mul]
                refine sum_eq_zero fun ij hij => ?_
                rw [HasAntidiagonal.mem_antidiagonal] at hij
                rw [coeff_X_pow, if_neg (by omega), zero_mul]
              rw [q94, mul_zero]
            simp [q162]
    rw [q165]
    refine q29 _ _ fun k hk => ?_
    rw [mem_Icc] at hk
    rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div]
    have q68 : (Nat.factorial k : ℚ)⁻¹ * ((p : ℚ) ^ k * coeff n (q115 ^ k)) =
        ((p : ℚ) * ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ))) * coeff n (q115 ^ k) := by
      have q103 : (p : ℚ) ^ k = p * (p : ℚ) ^ (k - 1) := by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
      rw [q103]
      ring
    rw [q68]
    have q76 : (Nat.factorial k).factorization p ≤ k - 1 := by
      have h1 : p ^ (Nat.factorial k).factorization p ∣ Nat.factorial k := Nat.ordProj_dvd _ p
      have h2 := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mp h1
      have h3 := padicValNat_factorial_lt_of_ne_zero p (by omega : k ≠ 0)
      omega
    have q84 : q41 p ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ)) := by
      have := q6 (p := p) (e := 0) (Nat.factorial_ne_zero k)
        (q21 (k - 1) (by omega))
      rwa [q20] at this
    have q43 : q41 p (coeff n (q115 ^ k)) := q17 q92 k n
    have h1 : q40 p 1 ((p : ℚ) * ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ))) := by
      simpa using q27 (q21 1 le_rfl) ((q20 _).mpr q84)
    exact q15 h1 q43
  have q93 : X * derivative ℚ q115 = q114 - q114.subst (X ^ p) := by
    ext n
    rw [q1, map_sub, coeff_subst_X_pow (Fact.out : p.Prime).ne_zero,
      Algebra.algebraMap_self, RingHom.id_apply]
    cases n with
    | zero => simp [q114, hc0]
    | succ n =>
        have q134 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        dsimp [q115, q114]
        rw [coeff_mk, coeff_mk]
        dsimp [g]
        split_ifs with hpdvd
        · rw [coeff_mk, mul_div_cancel₀ _ q134]
        · rw [sub_zero, mul_div_cancel₀ _ q134]
  have q91 : X * derivative ℚ F = F * ((p : ℚ) • (q114 - q114.subst (X ^ p))) := by
    have q153 : derivative ℚ F = (derivative ℚ (exp ℚ)).subst ((p : ℚ) • q115) *
        derivative ℚ ((p : ℚ) • q115) := derivative_subst q157
    rw [derivative_exp] at q153
    have hX : X * derivative ℚ F = F * (X * derivative ℚ ((p : ℚ) • q115)) := by
      rw [q153]; ring
    rw [hX, Derivation.map_smul, mul_smul_comm, q93]
  have q42 : X * derivative ℚ (E.subst (X ^ p)) =
      E.subst (X ^ p) * ((p : ℚ) • q114.subst (X ^ p)) := by
    have q136 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have q100 : HasSubst (X ^ p : PowerSeries ℚ) := .X_pow q136
    have q153 : derivative ℚ (E.subst (X ^ p)) = (derivative ℚ E).subst (X ^ p) *
        derivative ℚ (X ^ p) := derivative_subst q100
    rw [derivative_pow, derivative_X, mul_one] at q153
    have hX : X * derivative ℚ (E.subst (X ^ p)) =
        (p : ℚ) • ((X * derivative ℚ E).subst (X ^ p)) := by
      rw [q153]
      have hXp : X * ((p : PowerSeries ℚ) * X ^ (p - 1)) = (p : ℚ) • (X ^ p : PowerSeries ℚ) := by
        rw [← mul_assoc, mul_comm X (p : PowerSeries ℚ), mul_assoc, ← pow_succ',
          show (p - 1) + 1 = p by omega]
        simp [Algebra.smul_def]
      rw [mul_left_comm, hXp, mul_smul_comm]
      congr 1
      rw [subst_mul q100, subst_X q100, mul_comm]
    rw [hX, hODE, subst_mul q100, mul_smul_comm]
  have q89 : E ^ p = F * E.subst (X ^ p) := by
    have q108 : 0 < p := (Fact.out : p.Prime).pos
    refine q24 (H := (p : ℚ) • q114) ?_ ?_ ?_ ?_
    · rw [map_pow, hE0, one_pow, map_mul, hF0,
        constantCoeff_subst_X_pow (Fact.out : p.Prime).ne_zero,
        Algebra.algebraMap_self, RingHom.id_apply, hE0, mul_one]
    · simp [q114, hc0]
    · rw [derivative_pow]
      have q118 : E ^ (p - 1) * E = E ^ p := by
        rw [← pow_succ, show p - 1 + 1 = p by omega]
      calc X * ((p : PowerSeries ℚ) * E ^ (p - 1) * derivative ℚ E)
          = (p : PowerSeries ℚ) * E ^ (p - 1) * (X * derivative ℚ E) := by ring
        _ = (p : PowerSeries ℚ) * E ^ (p - 1) * (E * q114) := by rw [hODE]
        _ = (p : PowerSeries ℚ) * (E ^ (p - 1) * E) * q114 := by ring
        _ = E ^ p * ((p : ℚ) • q114) := by rw [q118]; simp [Algebra.smul_def]; ring
    · simp only [Derivation.leibniz, smul_eq_mul, mul_add]
      rw [mul_left_comm X F, q42, mul_left_comm X (E.subst (X ^ p)), q91]
      simp only [Algebra.smul_def]
      ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero =>
          rw [coeff_zero_eq_constantCoeff, hE0]
          exact q34 p
      | succ n =>
          set m := n + 1
          have q105 : 0 < m := Nat.succ_pos n
          have q149 := q0 (p := p) q105 E hE0
          have q126 := q3 E m ih m
          have q47 : q40 p 1 (coeff m (E ^ p) -
              (if p ∣ m then coeff (m / p) E ^ p else 0) - (p : ℚ) * coeff m E) := by
            have q53 : coeff m (∑ j ∈ range m, C (coeff j E ^ p) * X ^ (p * j)) =
                if p ∣ m then coeff (m / p) E ^ p else 0 := by
              rw [map_sum]
              simp_rw [coeff_C_mul_X_pow]
              split_ifs with hpm
              · obtain ⟨k, q128⟩ := hpm
                have q129 : k < m := by
                  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
                  nlinarith
                have q101 : m / p = k := by
                  rw [q128, Nat.mul_div_cancel_left k (Fact.out : p.Prime).pos]
                rw [q101, sum_eq_single k]
                · simp [q128]
                · intro j _ hjk
                  rw [if_neg]
                  intro heq
                  apply hjk
                  have := congr_arg (· / p) heq
                  simpa [q128, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos] using this.symm
                · intro h; exact False.elim (h (mem_range.mpr q129))
              · refine sum_eq_zero fun j _ => ?_
                rw [if_neg]
                intro heq
                exact hpm ⟨j, heq⟩
            rw [← q53]
            have heq : coeff m (E ^ p) -
                coeff m (∑ j ∈ range m, C (coeff j E ^ p) * X ^ (p * j)) - (p : ℚ) * coeff m E =
                coeff m ((q38 m E) ^ p -
                  ∑ j ∈ range m, C (coeff j E ^ p) * X ^ (p * j)) := by
              rw [q149, map_sub]
              ring
            rw [heq]
            exact q126
          have q48 : q40 p 1 (coeff m (F * E.subst (X ^ p)) -
              (if p ∣ m then coeff (m / p) E else 0)) := by
            rw [coeff_mul]
            have q132 : ((0, m) : ℕ × ℕ) ∈ antidiagonal m :=
              HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)
            rw [← Finset.add_sum_erase _ _ q132]
            have h0 : coeff 0 F * coeff m (E.subst (X ^ p)) =
                if p ∣ m then coeff (m / p) E else 0 := by
              rw [coeff_zero_eq_constantCoeff, hF0, one_mul,
                coeff_subst_X_pow (Fact.out : p.Prime).ne_zero,
                Algebra.algebraMap_self, RingHom.id_apply]
            rw [h0, add_sub_cancel_left]
            refine q29 _ _ fun ij hij => ?_
            rw [mem_erase, HasAntidiagonal.mem_antidiagonal] at hij
            have q63 : 1 ≤ ij.1 := by
              by_contra h01
              have q77 : ij.1 = 0 := by omega
              have q78 : ij.2 = m := by omega
              exact hij.1 (Prod.ext q77 q78)
            have hFj : q40 p 1 (coeff ij.1 F) := q90 ij.1 q63
            have hEj : q41 p (coeff ij.2 (E.subst (X ^ p))) := by
              rw [coeff_subst_X_pow (Fact.out : p.Prime).ne_zero,
                Algebra.algebraMap_self, RingHom.id_apply]
              split_ifs with hpm
              · refine ih _ ?_
                have : ij.2 < m := by omega
                exact lt_of_le_of_lt (Nat.div_le_self _ _) this
              · exact q25 p
            exact q15 hFj hEj
          have q119 : q40 p 1 ((if p ∣ m then coeff (m / p) E ^ p else 0) -
              (if p ∣ m then coeff (m / p) E else 0)) := by
            split_ifs with hpm
            · refine q23 (ih _ ?_)
              have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
              exact Nat.div_lt_self q105 hp2
            · simp only [sub_self]
              unfold q40
              simp [q25]
          have hpe : q40 p 1 ((p : ℚ) * coeff m E) := by
            have heq : (p : ℚ) * coeff m E =
                (coeff m (F * E.subst (X ^ p)) - (if p ∣ m then coeff (m / p) E else 0)) -
                ((if p ∣ m then coeff (m / p) E ^ p else 0) -
                  (if p ∣ m then coeff (m / p) E else 0)) -
                (coeff m (E ^ p) - (if p ∣ m then coeff (m / p) E ^ p else 0) -
                  (p : ℚ) * coeff m E) := by
              rw [q89]
              ring
            rw [heq]
            exact q28 (q28 q48 q119) q47
          exact q5 hpe

-- Part 2: Application to `expSeries` and exact 2-adic valuation.

private noncomputable def q39 (m : ℕ) : ℚ :=
  if m = 0 then 0 else 1 / ((2 : ℚ) ^ (m ^ 2))

lemma q12 : constantCoeff logSeries = 0 := by
  simp [logSeries]

lemma q11 : constantCoeff expSeries = 1 := by
  have q157 : HasSubst logSeries := HasSubst.of_constantCoeff_zero q12
  rw [expSeries, ← coeff_zero_eq_constantCoeff, coeff_subst' q157, finsum_eq_single _ 0]
  · simp
  · intro k hk
    have q138 : constantCoeff (logSeries ^ k) = 0 := by
      rw [map_pow, q12, zero_pow hk]
    rw [coeff_zero_eq_constantCoeff, q138, smul_zero]

lemma q19 :
    X * derivative ℚ expSeries = expSeries * PowerSeries.mk q39 := by
  have q157 : HasSubst logSeries := HasSubst.of_constantCoeff_zero q12
  have q153 : derivative ℚ expSeries =
      (derivative ℚ (exp ℚ)).subst logSeries * derivative ℚ logSeries := by
    rw [expSeries]
    exact derivative_subst q157
  rw [derivative_exp] at q153
  have q158 : X * derivative ℚ logSeries = PowerSeries.mk q39 := by
    ext m
    rw [q1, coeff_mk]
    cases m with
    | zero => simp [q39]
    | succ m =>
        have q131 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        dsimp [logSeries, q39]
        rw [coeff_mk]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        field_simp
  rw [← q158]
  calc X * derivative ℚ expSeries
      = X * ((exp ℚ).subst logSeries * derivative ℚ logSeries) := by rw [q153]
    _ = expSeries * (X * derivative ℚ logSeries) := by rw [expSeries]; ring

lemma q14 (n : ℕ) : ∃ d : ℕ, (coeff n expSeries).den = 2 ^ d := by
  suffices h : ∀ p : ℕ, p.Prime → p ∣ (coeff n expSeries).den → p = 2 by
    set den := (coeff n expSeries).den
    have q58 : 0 < den := (coeff n expSeries).den_pos
    refine ⟨den.factorization 2, ?_⟩
    apply Nat.eq_of_factorization_eq q58.ne' (by positivity)
    intro p
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst hp2
        simp [Nat.factorization_pow, Nat.prime_two.factorization_self]
      · have q135 : ¬ p ∣ den := fun hd => hp2 (h p hp hd)
        rw [Nat.factorization_eq_zero_of_not_dvd q135, Nat.factorization_pow, Finsupp.smul_apply]
        exact (mul_eq_zero.mpr (Or.inr (Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))))).symm
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]
  intro p hp q154
  by_contra hp2
  have : Fact p.Prime := ⟨hp⟩
  have q122 : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr (fun h2 =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2))).symm
  have q97 : ∀ m, q41 p (q39 m) := by
    intro m
    dsimp [q39]
    split_ifs
    · exact q25 p
    · simpa using q10 1 (q122.pow_left (m ^ 2))
  have q54 : ∀ k, 1 ≤ k → q40 p (k.factorization p + 1) (q39 (p * k) - q39 k) := by
    intro k hk
    have q109 : p * k ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
    have q130 : k ≠ 0 := by omega
    dsimp [q39]
    simp only [q109, ↓reduceIte, q130]
    set a := k.factorization p
    have q85 : k ^ 2 ≤ (p * k) ^ 2 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left k hp.pos) 2
    have q59 : 1 / ((2 : ℚ) ^ ((p * k) ^ 2)) - 1 / ((2 : ℚ) ^ (k ^ 2)) =
        -((2 ^ ((p ^ 2 - 1) * k ^ 2) - 1 : ℕ) : ℚ) / ((2 ^ ((p * k) ^ 2) : ℕ) : ℚ) := by
      have h1 : 1 ≤ 2 ^ ((p ^ 2 - 1) * k ^ 2) := Nat.one_le_pow _ _ (by decide)
      have q64 : (p ^ 2 - 1) * k ^ 2 + k ^ 2 = (p * k) ^ 2 := by
        have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
        zify [hp1]
        ring
      push_cast [Nat.cast_sub h1]
      rw [div_sub_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
      have q147 : (2 : ℚ) ^ ((p ^ 2 - 1) * k ^ 2) * (2 : ℚ) ^ (k ^ 2) = (2 : ℚ) ^ ((p * k) ^ 2) := by
        rw [← pow_add, q64]
      push_cast [Nat.cast_sub h1]
      rw [← q147]
      field_simp
      ring
    rw [q59]
    have q62 : Nat.totient (p ^ (a + 1)) ∣ (p ^ 2 - 1) * k ^ 2 := by
      rw [Nat.totient_prime_pow hp (Nat.succ_pos a), Nat.succ_sub_one]
      have hd1 : p - 1 ∣ p ^ 2 - 1 := by
        refine ⟨p + 1, ?_⟩
        have hp1 : 1 ≤ p := hp.one_lt.le
        zify [hp1, show 1 ≤ p ^ 2 by nlinarith]
        ring
      have hd2 : p ^ a ∣ k ^ 2 := by
        have q162 : p ^ a ∣ k := Nat.ordProj_dvd k p
        exact dvd_trans q162 (dvd_pow_self k (by decide))
      rw [mul_comm (p ^ a)]
      exact mul_dvd_mul hd1 hd2
    have q159 : 2 ^ ((p ^ 2 - 1) * k ^ 2) ≡ 1 [MOD p ^ (a + 1)] := by
      have q56 : Nat.Coprime 2 (p ^ (a + 1)) := q122.pow_right (a + 1)
      have q163 := Nat.ModEq.pow_totient q56
      obtain ⟨q, hq⟩ := q62
      rw [hq, pow_mul]
      simpa using q163.pow q
    have q61 : p ^ (a + 1) ∣ 2 ^ ((p ^ 2 - 1) * k ^ 2) - 1 := by
      have h1 : 1 ≤ 2 ^ ((p ^ 2 - 1) * k ^ 2) := Nat.one_le_pow _ _ (by decide)
      have q146 : 1 < p ^ (a + 1) := Nat.one_lt_pow (Nat.succ_ne_zero a) hp.one_lt
      rw [Nat.ModEq, Nat.mod_eq_of_lt q146] at q159
      have q150 : (2 ^ ((p ^ 2 - 1) * k ^ 2) - 1) + 1 = 2 ^ ((p ^ 2 - 1) * k ^ 2) :=
        Nat.sub_add_cancel h1
      rw [← q150, Nat.add_mod, Nat.mod_eq_of_lt q146] at q159
      have q139 : (2 ^ ((p ^ 2 - 1) * k ^ 2) - 1) % p ^ (a + 1) < p ^ (a + 1) :=
        Nat.mod_lt _ (by positivity)
      set r := (2 ^ ((p ^ 2 - 1) * k ^ 2) - 1) % p ^ (a + 1)
      have hr0 : r = 0 := by
        by_cases hr_top : r + 1 = p ^ (a + 1)
        · rw [hr_top, Nat.mod_self] at q159
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at q159
          omega
      exact Nat.dvd_of_mod_eq_zero hr0
    have q50 : q40 p (a + 1) (-((2 ^ ((p ^ 2 - 1) * k ^ 2) - 1 : ℕ) : ℚ)) := by
      have h1 := q13 (p := p) (e := a + 1) (Int.natCast_dvd_natCast.mpr q61)
      unfold q40 at h1 ⊢
      rw [neg_div]
      simpa [q41] using h1
    unfold q40 at q50 ⊢
    rw [div_right_comm]
    exact q8 q50 (q122.pow_left ((p * k) ^ 2))
  have q137 := q22 (c := q39) rfl q97 q54 q11 q19 n
  rw [q41, Rat.padicValuation_le_one_iff] at q137
  exact q137 q154

lemma q9 (k : ℕ) (hk : 1 ≤ k) : padicValNat 2 k < k := by
  have q164 : 2 ^ padicValNat 2 k ≤ k := by
    have : 2 ^ padicValNat 2 k ∣ k := pow_padicValNat_dvd
    exact Nat.le_of_dvd hk this
  have hlt : padicValNat 2 k < 2 ^ padicValNat 2 k := Nat.lt_pow_self (by decide)
  omega

lemma q7 : ∀ n : ℕ, 1 ≤ n →
    ∃ a : ℤ, ∃ b : ℕ, a % 2 ≠ 0 ∧ b % 2 = 1 ∧
      coeff n expSeries = (a : ℚ) / ((b : ℚ) * (2 : ℚ) ^ (n ^ 2 + padicValNat 2 n)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      have q161 := congrArg (coeff n) q19
      rw [q1, coeff_mul] at q161
      have q120 : ∑ ij ∈ antidiagonal n, coeff ij.1 expSeries * coeff ij.2 (PowerSeries.mk q39) =
          1 / ((2 : ℚ) ^ (n ^ 2)) +
          ∑ m ∈ Ico 1 n, (1 / ((2 : ℚ) ^ (m ^ 2))) * coeff (n - m) expSeries := by
        have q111 : ∑ ij ∈ antidiagonal n, coeff ij.1 expSeries * coeff ij.2 (PowerSeries.mk q39) =
            ∑ m ∈ range (n + 1), coeff (n - m) expSeries * q39 m := by
          refine Finset.sum_nbij (fun ij => ij.2) ?_ ?_ ?_ ?_
          · intro ij hij
            rw [HasAntidiagonal.mem_antidiagonal] at hij
            rw [mem_range]
            omega
          · intro ij1 hij1 ij2 hij2 heq
            rw [Finset.mem_coe, HasAntidiagonal.mem_antidiagonal] at hij1 hij2
            dsimp only at heq
            exact Prod.ext (by omega) heq
          · intro m hm
            rw [Finset.mem_coe, mem_range] at hm
            exact ⟨(n - m, m), Finset.mem_coe.mpr (HasAntidiagonal.mem_antidiagonal.mpr (by omega)), rfl⟩
          · intro ij hij
            rw [HasAntidiagonal.mem_antidiagonal] at hij
            rw [coeff_mk, show n - ij.2 = ij.1 by omega]
        rw [q111, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
        have hm0 : coeff (n - 0) expSeries * q39 0 = 0 := by simp [q39]
        rw [hm0, zero_add, sum_Ico_succ_top hn]
        have hmn : coeff (n - n) expSeries * q39 n = 1 / ((2 : ℚ) ^ (n ^ 2)) := by
          rw [Nat.sub_self, coeff_zero_eq_constantCoeff, q11, one_mul]
          simp [q39, show n ≠ 0 by omega]
        rw [hmn, add_comm]
        congr 1
        refine sum_congr rfl fun m hm => ?_
        rw [mem_Ico] at hm
        have q131 : m ≠ 0 := by omega
        simp [q39, q131, mul_comm]
      have q67 : (n : ℚ) * coeff n expSeries =
          1 / ((2 : ℚ) ^ (n ^ 2)) +
          ∑ m ∈ Ico 1 n, (1 / ((2 : ℚ) ^ (m ^ 2))) * coeff (n - m) expSeries := by
        rw [q161, q120]
      have q133 : (n : ℚ) * coeff n expSeries * (2 : ℚ) ^ (n ^ 2) =
          1 + ∑ m ∈ Ico 1 n, (2 : ℚ) ^ (n ^ 2 - m ^ 2) * coeff (n - m) expSeries := by
        rw [q67, add_mul]
        congr 1
        · field_simp
        · rw [sum_mul]
          refine sum_congr rfl fun m hm => ?_
          rw [mem_Ico] at hm
          have hm2 : m ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hm.2.le 2
          have q164 : (2 : ℚ) ^ (n ^ 2) = (2 : ℚ) ^ (m ^ 2) * (2 : ℚ) ^ (n ^ 2 - m ^ 2) := by
            rw [← pow_add, Nat.add_sub_cancel' hm2]
          rw [q164]
          field_simp
      have q52 : ∀ S : Finset ℕ, (∀ m ∈ S, m ∈ Ico 1 n) →
          ∃ E : ℤ, ∃ B : ℕ, E % 2 = 0 ∧ B % 2 = 1 ∧
            ∑ m ∈ S, (2 : ℚ) ^ (n ^ 2 - m ^ 2) * coeff (n - m) expSeries = (E : ℚ) / (B : ℚ) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => exact ⟨0, 1, rfl, rfl, by simp⟩
        | @insert m S hmS ihS =>
            have q104 : m ∈ Ico 1 n := hS m (mem_insert_self m S)
            rw [mem_Ico] at q104
            obtain ⟨E_S, B_S, hES, hBS, hsumS⟩ := ihS (fun k hk => hS k (mem_insert_of_mem hk))
            obtain ⟨a_m, b_m, ham, hbm, hcoeff_m⟩ := ih (n - m) (by omega) (by omega)
            have q142 : padicValNat 2 (n - m) < n - m := q9 (n - m) (by omega)
            have q60 : (n - m) ^ 2 + padicValNat 2 (n - m) + 1 ≤ n ^ 2 - m ^ 2 := by
              have h1 : (n - m) ^ 2 + m ^ 2 ≤ n ^ 2 := by
                have h2 : n = (n - m) + m := by omega
                nlinarith
              have h2 : 2 * m * (n - m) = n ^ 2 - m ^ 2 - (n - m) ^ 2 := by
                zify [show m ≤ n by omega, show m ^ 2 ≤ n ^ 2 by nlinarith,
                  show (n - m) ^ 2 ≤ n ^ 2 - m ^ 2 by omega]
                ring
              have h3 : 2 * (n - m) ≤ 2 * m * (n - m) := by nlinarith [q104.1]
              omega
            set d := n ^ 2 - m ^ 2 - ((n - m) ^ 2 + padicValNat 2 (n - m))
            have hd1 : 1 ≤ d := by omega
            have q86 : (2 : ℚ) ^ (n ^ 2 - m ^ 2) * coeff (n - m) expSeries =
                ((a_m * ((2 ^ d : ℕ) : ℤ) : ℤ) : ℚ) / (b_m : ℚ) := by
              rw [hcoeff_m]
              have q164 : (2 : ℚ) ^ (n ^ 2 - m ^ 2) =
                  (2 : ℚ) ^ ((n - m) ^ 2 + padicValNat 2 (n - m)) * (2 : ℚ) ^ d := by
                rw [← pow_add, Nat.add_sub_cancel' (by omega)]
              rw [q164]
              push_cast
              have q96 : (b_m : ℚ) ≠ 0 := by exact_mod_cast (by omega : b_m ≠ 0)
              field_simp
            have q74 : (a_m * ((2 ^ d : ℕ) : ℤ)) % 2 = 0 := by
              have h2d : ((2 ^ d : ℕ) : ℤ) = 2 * ((2 ^ (d - 1) : ℕ) : ℤ) := by
                have : 2 ^ d = 2 * 2 ^ (d - 1) := by
                  rw [← pow_succ', show d - 1 + 1 = d by omega]
                exact_mod_cast this
              exact Int.dvd_iff_emod_eq_zero.mp ⟨a_m * ((2 ^ (d - 1) : ℕ) : ℤ), by rw [h2d]; ring⟩
            refine ⟨a_m * ((2 ^ d : ℕ) : ℤ) * (B_S : ℤ) + E_S * (b_m : ℤ), b_m * B_S, ?_, ?_, ?_⟩
            · rw [Int.add_emod, Int.mul_emod (a_m * ((2 ^ d : ℕ) : ℤ)) (B_S : ℤ), q74,
                Int.mul_emod E_S (b_m : ℤ), hES]; simp
            · rw [Nat.mul_mod, hbm, hBS]
            · rw [Finset.sum_insert hmS, q86, hsumS]
              have q96 : (b_m : ℚ) ≠ 0 := by exact_mod_cast (by omega : b_m ≠ 0)
              have q88 : (B_S : ℚ) ≠ 0 := by exact_mod_cast (by omega : B_S ≠ 0)
              push_cast
              rw [div_add_div _ _ q96 q88]
              ring
      obtain ⟨E, B, hE_even, hB_odd, hsum_eq⟩ := q52 (Ico 1 n) (fun _ h => h)
      rw [hsum_eq] at q133
      set v := padicValNat 2 n
      set n' := n / 2 ^ v
      have q75 : n.factorization 2 = v := Nat.factorization_def n Nat.prime_two
      have q83 : 2 ^ v * n' = n := by
        rw [← q75]
        exact Nat.ordProj_mul_ordCompl_eq_self n 2
      have q80 : n'.Coprime 2 := by
        dsimp only [n']
        rw [← q75]
        exact (Nat.coprime_ordCompl Nat.prime_two (by omega : n ≠ 0)).symm
      have q81 : n' % 2 = 1 := by
        have q135 : ¬ 2 ∣ n' := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp q80.symm
        omega
      have q117 : (B : ℚ) ≠ 0 := by exact_mod_cast (by omega : B ≠ 0)
      have q134 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have q87 : (2 : ℚ) ^ (n ^ 2) ≠ 0 := by positivity
      refine ⟨(B : ℤ) + E, n' * B, by omega, by rw [Nat.mul_mod, q81, hB_odd], ?_⟩
      have q145 : 1 + (E : ℚ) / (B : ℚ) = (((B : ℤ) + E : ℤ) : ℚ) / (B : ℚ) := by
        push_cast
        rw [one_add_div q117]
      rw [q145] at q133
      have q82 : (n : ℚ) = (n' : ℚ) * (2 : ℚ) ^ v := by
        exact_mod_cast (by rw [mul_comm]; exact q83.symm)
      push_cast
      rw [pow_add]
      calc coeff n expSeries
          = ((n : ℚ) * coeff n expSeries * (2 : ℚ) ^ (n ^ 2)) / ((n : ℚ) * (2 : ℚ) ^ (n ^ 2)) := by
            field_simp
        _ = ((((B : ℤ) + E : ℤ) : ℚ) / (B : ℚ)) / ((n : ℚ) * (2 : ℚ) ^ (n ^ 2)) := by rw [q133]
        _ = (((B : ℤ) + E : ℤ) : ℚ) / ((B : ℚ) * (n' : ℚ) * (2 : ℚ) ^ v * (2 : ℚ) ^ (n ^ 2)) := by
            rw [q82]; ring
        _ = ((B : ℚ) + (E : ℚ)) / ((n' : ℚ) * (B : ℚ) * ((2 : ℚ) ^ (n ^ 2) * (2 : ℚ) ^ v)) := by
            push_cast; ring

end OMA_oeis_a174491_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a174491.main := by
  intro n hn
  obtain ⟨d, hd⟩ := OMA_oeis_a174491_Proof.q14 n
  obtain ⟨a, b, ha, hb, hform⟩ := OMA_oeis_a174491_Proof.q7 n hn
  set x := PowerSeries.coeff n OMA.S_oeis_a174491.expSeries
  set E := n ^ 2 + padicValNat 2 n
  have q143 : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  rw [q143, hd] at hform
  have q121 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have q98 : (x.num : ℚ) * ((b : ℚ) * (2 : ℚ) ^ E) = (a : ℚ) * (2 : ℚ) ^ d := by
    push_cast at hform
    exact (div_eq_div_iff (by positivity) (by positivity)).mp hform
  have q57 : x.num * ((b : ℤ) * (2 ^ E : ℕ)) = a * (2 ^ d : ℕ) := by
    exact_mod_cast q98
  have q44 : x.num.natAbs * (b * 2 ^ E) = a.natAbs * 2 ^ d := by
    have h := congrArg Int.natAbs q57
    simpa [Int.natAbs_mul] using h
  have q95 : a.natAbs % 2 = 1 := by omega
  have q99 : 1 ≤ d := by
    by_contra hd0
    have q123 : d = 0 := by omega
    rw [q123, pow_zero, mul_one] at q44
    have hE1 : 1 ≤ E := by
      dsimp [E]
      have hsq : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
      omega
    have h2E : 2 ^ E = 2 * 2 ^ (E - 1) := by
      rw [← pow_succ', show E - 1 + 1 = E by omega]
    have q116 : 2 ∣ a.natAbs :=
      ⟨x.num.natAbs * b * 2 ^ (E - 1), by rw [← q44, h2E]; ring⟩
    omega
  have q65 : x.num.natAbs % 2 = 1 := by
    have q152 : Nat.Coprime x.num.natAbs (2 ^ d) := by
      rw [← hd]
      exact x.reduced
    have q135 : ¬ 2 ∣ x.num.natAbs := by
      intro h2
      have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
      have := Nat.dvd_gcd h2 h2d
      rw [q152.gcd_eq_one] at this
      omega
    omega
  have hde : d = E := by
    have h1 : (x.num.natAbs * b) * 2 ^ E = a.natAbs * 2 ^ d := by
      simpa [mul_assoc] using q44
    have q107 : (x.num.natAbs * b) % 2 = 1 := by rw [Nat.mul_mod, q65, hb]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have q164 : 2 ^ E = 2 ^ d * 2 ^ (E - d) := by
        rw [← pow_add, show d + (E - d) = E by dsimp [E] at hlt ⊢; omega]
      have h1' : (x.num.natAbs * b * 2 ^ (E - d)) * 2 ^ d = a.natAbs * 2 ^ d := by
        rw [← h1, q164]; ring
      have q70 := Nat.mul_right_cancel (by positivity : 0 < 2 ^ d) h1'
      have h2d : 2 ^ (E - d) = 2 * 2 ^ (E - d - 1) := by
        rw [← pow_succ', show E - d - 1 + 1 = E - d by dsimp [E] at hlt ⊢; omega]
      have q116 : 2 ∣ a.natAbs :=
        ⟨x.num.natAbs * b * 2 ^ (E - d - 1), by rw [← q70, h2d]; ring⟩
      omega
    · have q164 : 2 ^ d = 2 ^ E * 2 ^ (d - E) := by
        rw [← pow_add, show E + (d - E) = d by dsimp [E] at hlt ⊢; omega]
      have h1' : (x.num.natAbs * b) * 2 ^ E = (a.natAbs * 2 ^ (d - E)) * 2 ^ E := by
        rw [h1, q164]; ring
      have q70 := Nat.mul_right_cancel (by positivity : 0 < 2 ^ E) h1'
      have h2d : 2 ^ (d - E) = 2 * 2 ^ (d - E - 1) := by
        rw [← pow_succ', show d - E - 1 + 1 = d - E by dsimp [E] at hlt ⊢; omega]
      have q116 : 2 ∣ x.num.natAbs * b :=
        ⟨a.natAbs * 2 ^ (d - E - 1), by rw [q70, h2d]; ring⟩
      omega
  rw [hd, hde]

