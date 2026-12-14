import FormalConjectures.Wikipedia.Catalan

/-!
A bound on the smaller of two distinct odd prime exponents suffices after the
fixed-exponent and diagonal cases. Oppositely ordered bases and exponents are the
only outstanding case for distinct large primes. The first two cases are known in the literature
(Shorey, Publ. Math. Debrecen 56 (2000), section 2).
-/

namespace OMA.R_Catalan_pillais_conjecture_R2

/-- Fixing one exponent gives a uniform height bound on its fibre. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ∀ k : ℕ, ∃ B : ℕ,
    ∀ x y m n : ℕ, 1 < x → 1 < y → 1 < m → 1 < n → (m, n) ≠ (2, 2) →
      (m = k ∨ n = k) → a * x ^ n = b * y ^ m + c → x ^ n + y ^ m ≤ B

/-- On the weighted diagonal only the prime exponent needs to be bounded. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → a ≠ b → ∃ D : ℕ,
    ∀ x y p : ℕ, 1 < x → 1 < y → x.Coprime y → p.Prime → 2 < p →
      a * x ^ p = b * y ^ p + c → p ≤ D

/-- The remaining open bound concerns coprime bases with the larger base raised to the smaller prime. -/
def H3 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a.Coprime b → ∃ P : ℕ,
    ∀ x y p q : ℕ, 1 < x → 1 < y → x.Coprime y →
      p.Prime → q.Prime → 2 < p → 2 < q → ((x < y ∧ p < q) ∨ (y < x ∧ q < p)) →
      a * x ^ q = b * y ^ p + c → min p q ≤ P

theorem common_power_dvd {a b c x y m n : ℕ} (h : a * x ^ n - b * y ^ m = c) :
    (x.gcd y) ^ (min m n) ∣ c := by
  have hx := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left x y) (min m n)).trans
    (pow_dvd_pow x (min_le_right m n))
  have hy := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_right x y) (min m n)).trans
    (pow_dvd_pow y (min_le_left m n))
  exact h ▸ Nat.dvd_sub (dvd_mul_of_dvd_right hx a) (dvd_mul_of_dvd_right hy b)

theorem noncoprime_exponent_bound {a b c x y m n : ℕ} (hx : 0 < x) (hc : 0 < c)
    (hnc : ¬ x.Coprime y) (heq : a * x ^ n - b * y ^ m = c) :
    2 ^ (min m n) ≤ c := by
  have hg := Nat.gcd_pos_of_pos_left y hx
  change x.gcd y ≠ 1 at hnc
  exact (Nat.pow_le_pow_left (by omega : 2 ≤ x.gcd y) _).trans
    (Nat.le_of_dvd hc (common_power_dvd heq))

private lemma binomial_lower_bound (y p : ℕ) : (y + p) * y ^ p ≤ y * (y + 1) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc
      (y + (p + 1)) * y ^ (p + 1) ≤ ((y + p) * y ^ p) * (y + 1) := by
        rw [pow_succ]
        nlinarith only [Nat.zero_le (p * y ^ p)]
      _ ≤ (y * (y + 1) ^ p) * (y + 1) := Nat.mul_le_mul_right _ ih
      _ = y * (y + 1) ^ (p + 1) := by rw [pow_succ, Nat.mul_assoc]

/-- If both base and exponent increase, the smaller power has an explicit bound
even when its coefficient exceeds that of the larger power. -/
theorem aligned_power_bound {B C X Y P Q : ℕ} (hY : 0 < Y) (hXY : Y < X) (hPQ : P < Q)
    (h : X ^ Q ≤ B * Y ^ P + C) : Y ^ P ≤ max C (B ^ (B * B)) := by
  suffices step : (B + 1) * Y ^ P ≤ X ^ Q ∨ Y ^ P ≤ B ^ (B * B) by
    rcases step with hs | hs
    · rw [Nat.add_mul, one_mul] at hs
      exact (show Y ^ P ≤ C by omega).trans (le_max_left ..)
    · exact hs.trans (le_max_right ..)
  have hX : 1 ≤ X := by omega
  by_cases bigX : B < X
  · left
    calc
      (B + 1) * Y ^ P ≤ X * X ^ P :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hXY.le P)
      _ = X ^ (P + 1) := by rw [pow_succ, mul_comm]
      _ ≤ X ^ Q := Nat.pow_le_pow_right hX hPQ
  have hYB : Y ≤ B := by omega
  by_cases smallP : P ≤ B * B
  · right
    exact (Nat.pow_le_pow_left hYB P).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ B) smallP)
  left
  have hBY : B * Y ≤ P := (Nat.mul_le_mul_left B hYB).trans (by omega)
  have hscaled : Y * ((B + 1) * Y ^ P) ≤ Y * X ^ P := calc
    _ = ((B + 1) * Y) * Y ^ P := by ring
    _ ≤ (Y + P) * Y ^ P := Nat.mul_le_mul_right _ (by nlinarith only [hBY])
    _ ≤ Y * (Y + 1) ^ P := binomial_lower_bound Y P
    _ ≤ Y * X ^ P := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hXY P)
  exact (Nat.le_of_mul_le_mul_left hscaled hY).trans (Nat.pow_le_pow_right hX hPQ.le)

private lemma diagonal_gap {x y : ℕ} (hy : 0 < y) (hxy : y < x) (p : ℕ) :
    y ^ p + p ≤ x ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    simp only [pow_succ]
    calc
      y ^ p * y + (p + 1) ≤ (y ^ p + p) * x := by
        have hstep := Nat.mul_le_mul_left (y ^ p) (show y + 1 ≤ x by omega)
        have hmul := Nat.le_mul_of_pos_right p (show 0 < x by omega)
        nlinarith only [hstep, hmul, pow_pos hy p]
      _ ≤ x ^ p * x := Nat.mul_le_mul_right _ ih

private lemma small_prime (diagonal : H2) (distinct : H3) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (cop : a.Coprime b) :
    ∃ K : ℕ, ∀ x y p q : ℕ, 1 < x → 1 < y → p.Prime → q.Prime →
      a * x ^ q = b * y ^ p + c → min p q ≤ K := by
  obtain ⟨P, hP⟩ := distinct a b c ha hb hc cop
  have hdiag : ∃ D : ℕ, ∀ x y p : ℕ, 1 < x → 1 < y → x.Coprime y →
      p.Prime → 2 < p → a * x ^ p = b * y ^ p + c → p ≤ D := by
    by_cases eq : a = b
    · subst b
      have one : a = 1 := by simpa using cop
      subst a
      refine ⟨c, ?_⟩
      intro x y p hx hy _ _ _ he
      simp only [one_mul] at he
      have hxy : y < x := by
        by_contra! h
        have := Nat.pow_le_pow_left h p
        omega
      have := diagonal_gap (by omega : 0 < y) hxy p
      omega
    · exact diagonal a b c ha hb hc cop eq
  obtain ⟨D, hD⟩ := hdiag
  let A := max c (a ^ (a * a))
  let B := max c (b ^ (b * b))
  refine ⟨max 2 (max c (max D (max P (max A B)))), ?_⟩
  intro x y p q hx hy hp hq he
  by_cases small : min p q ≤ 2
  · exact small.trans (le_max_left ..)
  have hp' : 2 < p := by omega
  have hq' : 2 < q := by omega
  by_cases prim : x.Coprime y
  · by_cases eq : p = q
    · subst q
      have := hD x y p hx hy prim hp hp' he
      omega
    · have ne : x ≠ y := by
        rintro rfl
        have : x = 1 := by simpa using prim
        omega
      by_cases cross : (x < y ∧ p < q) ∨ (y < x ∧ q < p)
      · have := hP x y p q hx hy prim hp hq hp' hq' cross he
        omega
      · rcases lt_or_gt_of_ne ne with hxy | hyx
        · have hqp : q < p := by omega
          have hle := Nat.le_mul_of_pos_left (y ^ p) hb
          have hbound : x ^ q ≤ A := aligned_power_bound (by omega) hxy hqp
            (by omega : y ^ p ≤ a * x ^ q + c)
          have hlt : q < x ^ q := Nat.lt_pow_self hx
          omega
        · have hpq : p < q := by omega
          have hle := Nat.le_mul_of_pos_left (x ^ q) ha
          have hbound : y ^ p ≤ B := aligned_power_bound (by omega) hyx hpq
            (by omega : x ^ q ≤ b * y ^ p + c)
          have hlt : p < y ^ p := Nat.lt_pow_self hy
          omega
  · have := noncoprime_exponent_bound (by omega : 0 < x) hc prim
        (by omega : a * x ^ q - b * y ^ p = c)
    have := Nat.lt_pow_self (n := min p q) (by decide : 1 < 2)
    omega

private lemma prime_bound (diagonal : H2) (distinct : H3) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ K : ℕ, ∀ x y p q : ℕ, 1 < x → 1 < y → p.Prime → q.Prime →
      a * x ^ q = b * y ^ p + c → min p q ≤ K := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  by_cases hgc : g ∣ c
  · obtain ⟨K, hK⟩ := small_prime diagonal distinct (a / g) (b / g) (c / g)
      (Nat.div_pos (Nat.le_of_dvd ha hga) hg) (Nat.div_pos (Nat.le_of_dvd hb hgb) hg)
      (Nat.div_pos (Nat.le_of_dvd hc hgc) hg) (Nat.coprime_div_gcd_div_gcd hg)
    refine ⟨K, ?_⟩
    intro x y p q hx hy hp hq he
    apply hK x y p q hx hy hp hq
    apply Nat.eq_of_mul_eq_mul_right hg
    rwa [Nat.add_mul, Nat.mul_right_comm (a / g), Nat.mul_right_comm (b / g),
      Nat.div_mul_cancel hga, Nat.div_mul_cancel hgb, Nat.div_mul_cancel hgc]
  · refine ⟨0, ?_⟩
    intro x y p q _ _ _ _ he
    have hsub : a * x ^ q - b * y ^ p = c := by omega
    exact (hgc (hsub ▸ Nat.dvd_sub (dvd_mul_of_dvd_left hga _) (dvd_mul_of_dvd_left hgb _))).elim

private lemma bounded_fibres (fixed : H1) (a b c K : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) : ∃ B : ℕ, ∀ x y m n : ℕ, 1 < x → 1 < y → 1 < m → 1 < n →
      (m, n) ≠ (2, 2) → min m n ≤ K → a * x ^ n = b * y ^ m + c →
      x ^ n + y ^ m ≤ B := by
  choose height hheight using fixed a b c ha hb hc
  refine ⟨(Finset.range (K + 1)).sup height, ?_⟩
  intro x y m n hx hy hm hn hpair hmin he
  have mem : min m n ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  apply (hheight (min m n) x y m n hx hy hm hn hpair ?_ he).trans (Finset.le_sup mem)
  rcases le_total m n with h | h
  · exact Or.inl (min_eq_left h).symm
  · exact Or.inr (min_eq_right h).symm

theorem main : H1 → H2 → H3 → type_of% @Catalan.pillais_conjecture := by
  intro fixed diagonal distinct a b c ha hb hc
  obtain ⟨K, hK⟩ := prime_bound diagonal distinct a b c ha hb hc
  obtain ⟨B, hB⟩ := bounded_fibres fixed a b c (max 2 K) ha hb hc
  apply ((Set.finite_Iic B).prod ((Set.finite_Iic B).prod
    ((Set.finite_Iic B).prod (Set.finite_Iic B)))).subset
  rintro ⟨x, y, m, n⟩ ⟨hx, hy, hm, hn, hpair, heq⟩
  have he : a * x ^ n = b * y ^ m + c := by omega
  obtain ⟨p, hp, i, hi⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  obtain ⟨q, hq, j, hj⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hi' : i ≠ 0 := by rintro rfl; simp_all
  have hj' : j ≠ 0 := by rintro rfl; simp_all
  have hxj := one_lt_pow₀ hx hj'
  have hyi := one_lt_pow₀ hy hi'
  have ey : (y ^ i) ^ p = y ^ m := by rw [← pow_mul, mul_comm i p, ← hi]
  have ex : (x ^ j) ^ q = x ^ n := by rw [← pow_mul, mul_comm j q, ← hj]
  have h : x ^ n + y ^ m ≤ B := by
    by_cases both : (p, q) = (2, 2)
    · have hp2 : p = 2 := congrArg Prod.fst both
      have hq2 : q = 2 := congrArg Prod.snd both
      subst p; subst q
      by_cases m2 : m = 2
      · exact hB x y m n hx hy hm hn hpair (by omega) he
      · have hh := hB (x ^ j) y m 2 hxj hy hm (by decide) (by simpa using m2)
            (by omega) (by simpa only [ex] using he)
        simpa only [ex] using hh
    · have he' : a * (x ^ j) ^ q = b * (y ^ i) ^ p + c := by simpa only [ex, ey] using he
      have small := hK (x ^ j) (y ^ i) p q hxj hyi hp hq he'
      have hh := hB (x ^ j) (y ^ i) p q hxj hyi hp.one_lt hq.one_lt both
        (small.trans (le_max_right ..)) he'
      simpa only [ex, ey] using hh
  have bx := le_self_pow hx.le (by omega : n ≠ 0)
  have by' := le_self_pow hy.le (by omega : m ≠ 0)
  have bn : n < x ^ n := Nat.lt_pow_self hx
  have bm : m < y ^ m := Nat.lt_pow_self hy
  change x ≤ B ∧ y ≤ B ∧ m ≤ B ∧ n ≤ B
  omega

end OMA.R_Catalan_pillais_conjecture_R2
