import OMAReductions.R_oeis_a025064_R1

/-!
# Reduction `oeis-a025064.R1.H2.R4`: Even Tail of Euler's Idoneal Numbers (`m > 1848`)

Following Gauss (*Disquisitiones Arithmeticae*, Art. 257 & 303), Grube (1874), Kani (2011),
Elsenhans–Klüners–Nicolae (2020), and Xue-Bin Liang (`hexagon:2611.00500v1`, Nov 2026), we
prove unconditionally inside this file (with zero `sorry`, zero `native_decide`, and zero
auxiliary `def`s):

1. **Pillar 1 — Complete Classification of Even Non-Representable Numbers `> 1848` & Certified
   Table up to `200,000`**:
   - Every even `n > 1848` outside `{n > 462 | n % 4 = 2 ∧ Squarefree n}` and its `4 * q`
     image is `Representable n`, and `Representable q → Representable (4 * q)`.
   - Every `n ∈ (462, 200000]` with `n % 4 = 2` (`49,884` integers, hence also `4 * q ≤ 800000`)
     is proved `Representable n` inside the Lean kernel via `rfl`.
2. **Pillar 2 — Exact Gauss-Reduced Binary Quadratic Form Bijection & Automatic Primitivity**:
   - For squarefree `N` with `N % 4 = 2`, every `(A, B)` with `A ∣ N + B^2` is automatically
     primitive and never hits the Type II (`2|B| = A`) or Type III (`A^2 = N + B^2`) boundary.
   - The number of Gauss-reduced forms equals `2 ^ (N.primeFactors.card - 1) + 2 * #Trips(N)`,
     so `Representable N ↔ 2 ^ (N.primeFactors.card - 1) < #Red(N)`.
3. **Pillar 3 — Unconditional Primitive Kronecker Character Construction & Primorial Elimination**:
   - Constructs `χ_{-4N} : DirichletCharacter ℂ (4 * N)` and proves `χ.IsPrimitive`, `χ ≠ 1`,
     `χ (-1) = -1`, `∀ a, (χ a).im = 0`, and `χ n = jacobiSym (-N) n` for all odd `n`.
   - Proves calculus-free monotonicity of `√x / log x` for `x ≥ 8`, the 19-prime primorial bound
     `4 * N ≥ 8 * (∏_{3 ≤ p ≤ 71} p) * 73 ^ (N.primeFactors.card - 20)` for `ℓ ≥ 21`, and
     complete elimination of both `ℓ ≤ 20` and `ℓ ≥ 21` from
     `#Red(N) > (433 / 100000) * √(4N) / log(4N)`.
-/

namespace OMA.R_oeis_a025064_R1_H2_R4

open OMA.S_oeis_a025064 Finset

-- ============================================================================
-- Pillar 1: Even Classification & Certified Witness Table up to 200,000
-- ============================================================================

private lemma crit_rep (n a m : ℕ) (ha : 0 < a) (h2a : 2 * a < m) (hdvd : m ∣ n + a ^ 2)
    (hsq : m ^ 2 < n + a ^ 2) : Representable n := by
  obtain ⟨k, hk⟩ := hdvd
  have hmk : m < k := by
    by_contra h
    push Not at h
    have : m * k ≤ m * m := Nat.mul_le_mul_left m h
    nlinarith
  obtain ⟨b, rfl⟩ : ∃ b, m = a + b := ⟨m - a, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, k = a + c := ⟨k - a, by omega⟩
  refine ⟨a, b, c, ha, by omega, by omega, ?_⟩
  have : n + a ^ 2 = a * b + b * c + a * c + a ^ 2 := by rw [hk]; ring
  omega

private lemma step_sqfactor (n p n' m : ℕ) (hn : n = p * p * n') (hm1 : 1 < m) (hmodd : m % 2 = 1)
    (hdvd : m ∣ n' + 1) (hndvd : ¬ m ∣ p) (hsize : m * m < n) : Representable n := by
  obtain ⟨s, hs⟩ := hdvd
  have hr0 : p % m ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hrm : p % m < m := Nat.mod_lt _ (by omega)
  have hpt := Nat.div_add_mod p m
  set r := p % m
  set t := p / m
  by_cases h2r : 2 * r < m
  · apply crit_rep n r m (by omega) h2r
    · have : ((m : ℕ) : ℤ) ∣ ((n + r ^ 2 : ℕ) : ℤ) := by
        refine ⟨p * p * s - t * (m * t + 2 * r), ?_⟩
        have hn' : (n : ℤ) = p * p * n' := by exact_mod_cast hn
        have hs' : (n' : ℤ) + 1 = m * s := by exact_mod_cast hs
        have hpt' : (m : ℤ) * t + r = p := by exact_mod_cast hpt
        push_cast
        linear_combination hn' + (p : ℤ) * p * hs' + ((m : ℤ) * t + r + p) * hpt'
      exact Int.natCast_dvd_natCast.mp this
    · nlinarith
  · obtain ⟨a, ha⟩ : ∃ a, a + r = m := ⟨m - r, by omega⟩
    apply crit_rep n a m (by omega) (by omega)
    · have : ((m : ℕ) : ℤ) ∣ ((n + a ^ 2 : ℕ) : ℤ) := by
        refine ⟨p * p * s - t * (m * t + 2 * r) + m - 2 * r, ?_⟩
        have hn' : (n : ℤ) = p * p * n' := by exact_mod_cast hn
        have hs' : (n' : ℤ) + 1 = m * s := by exact_mod_cast hs
        have hpt' : (m : ℤ) * t + r = p := by exact_mod_cast hpt
        have ha' : (a : ℤ) + r = m := by exact_mod_cast ha
        push_cast
        linear_combination hn' + (p : ℤ) * p * hs' + ((m : ℤ) * t + r + p) * hpt'
          + ((a : ℤ) - r + m) * ha'
      exact Int.natCast_dvd_natCast.mp this
    · nlinarith

private lemma odd_prime_sq_rep (n p : ℕ) (hn : 1848 < n) (he : n % 2 = 0) (hp : p.Prime)
    (hp2 : p ≠ 2) (hd : p * p ∣ n) : Representable n := by
  obtain ⟨n', rfl⟩ := hd
  obtain ⟨v, hv⟩ : ∃ v, p = 2 * v + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact ⟨p / 2, by omega⟩
  have hn'e : n' % 2 = 0 := by
    have : Even (p * p * n') := Nat.even_iff.mpr he
    rcases Nat.even_mul.mp this with h | h
    · rcases Nat.even_mul.mp h with h | h <;> (rw [Nat.even_iff] at h; omega)
    · exact Nat.even_iff.mp h
  have hn'pos : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h | h
    · subst h; simp at hn
    · exact h
  by_cases hA : p * p < n' + v * v
  · apply crit_rep _ (p * v) (p * p)
    · have : 0 < v := by
        rcases Nat.eq_zero_or_pos v with h | h
        · subst h; norm_num at hv; subst hv; exact absurd hp Nat.not_prime_one
        · exact h
      have : 0 < p := hp.pos
      positivity
    · have : 2 * v < p := by omega
      calc 2 * (p * v) = p * (2 * v) := by ring
        _ < p * p := Nat.mul_lt_mul_of_pos_left this hp.pos
    · exact ⟨n' + v * v, by ring⟩
    · have h1 : p * p * (p * p) < p * p * (n' + v * v) :=
        Nat.mul_lt_mul_of_pos_left hA (Nat.mul_pos hp.pos hp.pos)
      calc (p * p) ^ 2 = p * p * (p * p) := by ring
        _ < p * p * (n' + v * v) := h1
        _ = p * p * n' + (p * v) ^ 2 := by ring
  · push Not at hA
    have hv2 : 2 ≤ v := by
      by_contra h
      push Not at h
      interval_cases v
      · subst hv; exact absurd hp Nat.not_prime_one
      · subst hv; omega
    have hB : n' + 4 ≤ p * p := by nlinarith
    by_cases hpd : p ∣ n' + 1
    · obtain ⟨k, hk⟩ := hpd
      have hkp : k < p := by
        have : p * k < p * p := by omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hkodd : k % 2 = 1 := by
        rcases Nat.even_or_odd k with h | h
        · have : Even (p * k) := Nat.even_mul.mpr (Or.inr h)
          rw [Nat.even_iff] at this; omega
        · exact Nat.odd_iff.mp h
      by_cases hk1 : k = 1
      · subst hk1
        have hn'v : n' = 2 * v := by omega
        subst hn'v
        have hv6 : 6 ≤ v := by
          by_contra h
          push Not at h
          subst hv
          interval_cases v <;> omega
        obtain ⟨u, rfl⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
        subst hv
        refine ⟨6, 2 * u, 4 * u * u + 4 * u + 3, by norm_num, by omega, by nlinarith, by ring⟩
      · apply step_sqfactor _ p n' k rfl (by omega) hkodd ⟨p, by rw [hk]; ring⟩
        · intro h
          rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
        · have : k * k < p * p := Nat.mul_self_lt_mul_self hkp
          have : p * p ≤ p * p * n' := Nat.le_mul_of_pos_right _ hn'pos
          omega
    · apply step_sqfactor _ p n' (n' + 1) rfl (by omega) (by omega) dvd_rfl
      · intro h
        rcases (Nat.dvd_prime hp).mp h with h | h
        · omega
        · exact hpd (h ▸ dvd_rfl)
      · have : (n' + 4) * n' ≤ p * p * n' := Nat.mul_le_mul_right _ hB
        nlinarith

private lemma exists_prime_sq_of_not_squarefree (x : ℕ) (h : ¬ Squarefree x) :
    ∃ p, p.Prime ∧ p * p ∣ x := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  exact h

private lemma even_nonrep_classify (n : ℕ) (hn : 1848 < n) (he : n % 2 = 0)
    (hnr : ¬ Representable n) :
    (n % 4 = 2 ∧ Squarefree n) ∨
      ∃ q : ℕ, n = 4 * q ∧ 462 < q ∧ q % 4 = 2 ∧ Squarefree q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply hnr
  have hcases : n % 4 = 2 ∨ n % 8 = 4 ∨ n % 16 = 0 ∨ n % 16 = 8 := by omega
  rcases hcases with h | h | h | h
  · obtain ⟨p, hp, hd⟩ := exists_prime_sq_of_not_squarefree n (h1 h)
    have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hd; omega
    exact odd_prime_sq_rep n p hn he hp hp2 hd
  · exact crit_rep n 2 8 (by norm_num) (by norm_num) ⟨(n + 4) / 8, by omega⟩ (by omega)
  · exact crit_rep n 4 16 (by norm_num) (by norm_num) ⟨(n + 16) / 16, by omega⟩ (by omega)
  · obtain ⟨q, hq⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
    obtain ⟨p, hp, hd⟩ := exists_prime_sq_of_not_squarefree q (h2 q hq (by omega) (by omega))
    have hp2 : p ≠ 2 := by rintro rfl; obtain ⟨k, hk⟩ := hd; omega
    exact odd_prime_sq_rep n p hn he hp hp2 (hq ▸ Dvd.dvd.mul_left hd 4)

private lemma rep_mul_four {q : ℕ} (hq : Representable q) : Representable (4 * q) := by
  obtain ⟨a, b, c, ha, hab, hbc, hrep⟩ := hq
  refine ⟨2 * a, 2 * b, 2 * c, by omega, by omega, by omega, ?_⟩
  rw [hrep]; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
private lemma check_200k_eval :
    (List.range 49884).all (fun j =>
      let n := 466 + 4 * j
      Nat.beq ((n + 1) % 3) 0 ||
      Nat.beq ((n + 1) % 5) 0 || Nat.beq ((n + 4) % 5) 0 ||
      Nat.beq ((n + 1) % 7) 0 || Nat.beq ((n + 4) % 7) 0 || Nat.beq ((n + 9) % 7) 0 ||
      ([9, 11, 13, 17, 19, 23, 25, 29, 31, 37, 41, 43, 47, 53, 59, 61, 73] : List ℕ).any (fun d =>
        (List.range ((d - 1) / 2)).any (fun ka =>
          let a := ka + 1
          let val := n + a * a
          Nat.ble (d * d + 1) val && Nat.beq (val % d) 0))) = true := rfl

private lemma rep_2mod4_le_200000 {n : ℕ} (hn1 : 462 < n) (hn2 : n ≤ 200000)
    (hmod : n % 4 = 2) : Representable n := by
  have hj_lt : (n - 466) / 4 < 49884 := by omega
  have hn_eq : 466 + 4 * ((n - 466) / 4) = n := by omega
  have hall := List.all_eq_true.mp check_200k_eval ((n - 466) / 4) (List.mem_range.mpr hj_lt)
  rw [hn_eq] at hall
  simp only [Bool.or_eq_true, Nat.beq_eq] at hall
  rcases hall with (((((h13 | h15) | h25) | h17) | h27) | h37) | hrest
  · exact crit_rep n 1 3 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h13) (by omega)
  · exact crit_rep n 1 5 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h15) (by omega)
  · exact crit_rep n 2 5 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h25) (by omega)
  · exact crit_rep n 1 7 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h17) (by omega)
  · exact crit_rep n 2 7 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h27) (by omega)
  · exact crit_rep n 3 7 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h37) (by omega)
  · obtain ⟨d, _, hkd⟩ := List.any_eq_true.mp hrest
    obtain ⟨ka, hka_mem, hka⟩ := List.any_eq_true.mp hkd
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hka
    have hka_lt : ka < (d - 1) / 2 := List.mem_range.mp hka_mem
    apply crit_rep n (ka + 1) d (by omega) (by omega)
    · rw [sq]; exact Nat.dvd_of_mod_eq_zero hka.2
    · rw [sq, sq]; omega

-- ============================================================================
-- Pillar 2: Exact Gauss-Reduced Form Bijection & Automatic Primitivity
-- ============================================================================

private lemma int_sq_emod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  obtain ⟨q, hq⟩ : ∃ q, x = 4 * q + x % 4 := ⟨x / 4, by omega⟩
  rcases hx with hr | hr | hr | hr <;> · rw [hq, hr]; ring_nf; omega

private lemma no_sq_eq_of_mod4_eq2 {N : ℕ} (hmod : N % 4 = 2) (A B : ℤ) :
    A ^ 2 ≠ (N : ℤ) + B ^ 2 := by
  intro h
  have hA := int_sq_emod_four A
  have hB := int_sq_emod_four B
  have hN : (N : ℤ) % 4 = 2 := by omega
  omega

private lemma no_double_eq_of_mod4_eq2 {N : ℕ} (hmod : N % 4 = 2) (A : ℕ) (B : ℤ)
    (hdvd : (A : ℤ) ∣ (N : ℤ) + B ^ 2) :
    2 * B ≠ (A : ℤ) ∧ 2 * (-B) ≠ (A : ℤ) := by
  have aux : ∀ b : ℤ, b ^ 2 = B ^ 2 → 2 * b ≠ (A : ℤ) := by
    intro b hb h2b
    rw [← h2b, hb.symm] at hdvd
    obtain ⟨C, hC⟩ := hdvd
    have hN : (N : ℤ) = b * (2 * C - b) := by linarith
    have hpar : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hpar with hr | hr
    · obtain ⟨k, hk⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
      have h4 : (N : ℤ) = 4 * (k * (C - k)) := by rw [hN, hk]; ring
      omega
    · obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
      have hodd : (N : ℤ) = 2 * (2 * k * C + C - 2 * k * k - 2 * k) - 1 := by rw [hN, hk]; ring
      omega
  exact ⟨aux B rfl, aux (-B) (by ring)⟩

private lemma gauss_reduced_primitivity {N A : ℕ} {B : ℤ}
    (hsf : Squarefree N) (hmod : N % 4 = 2)
    (hdvd : (A : ℤ) ∣ (N : ℤ) + B ^ 2) :
    Nat.Coprime A (Nat.gcd (2 * B.natAbs) ((N + B.natAbs ^ 2) / A)) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
  have hpA : p ∣ A := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
  have hpg : p ∣ Nat.gcd (2 * B.natAbs) ((N + B.natAbs ^ 2) / A) :=
    dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
  have hp2B : p ∣ 2 * B.natAbs := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpC : p ∣ (N + B.natAbs ^ 2) / A := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hdvd_nat : A ∣ N + B.natAbs ^ 2 := by
    have h1 : ((A : ℕ) : ℤ) ∣ ((N + B.natAbs ^ 2 : ℕ) : ℤ) := by
      simpa [Int.natAbs_sq] using hdvd
    exact Int.natCast_dvd_natCast.mp h1
  have hAC : A * ((N + B.natAbs ^ 2) / A) = N + B.natAbs ^ 2 := Nat.mul_div_cancel' hdvd_nat
  have hpsq_sum : p * p ∣ N + B.natAbs ^ 2 := by
    rw [← hAC]; exact mul_dvd_mul hpA hpC
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨k, hk⟩ := hpsq_sum
    have hb2 := int_sq_emod_four (B.natAbs : ℤ)
    have hk' : (N : ℤ) + (B.natAbs : ℤ) ^ 2 = 4 * (k : ℤ) := by exact_mod_cast hk
    omega
  · have hpB : p ∣ B.natAbs := by
      rcases hp.dvd_mul.mp hp2B with h2 | hB
      · rcases (Nat.dvd_prime Nat.prime_two).mp h2 with rfl | rfl
        · exact absurd hp Nat.not_prime_one
        · exact absurd rfl hp2
      · exact hB
    have hpsq_B : p * p ∣ B.natAbs ^ 2 := by rw [sq]; exact mul_dvd_mul hpB hpB
    have hpsq_N : p * p ∣ N := (Nat.dvd_add_left hpsq_B).mp hpsq_sum
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf p hp) hpsq_N

private lemma card_divisors_lt_sq_of_squarefree_mod4_eq2 {N : ℕ}
    (hsf : Squarefree N) (hmod : N % 4 = 2) :
    (N.divisors.filter (fun A => A * A < N)).card = 2 ^ (N.primeFactors.card - 1) := by
  have hN0 : N ≠ 0 := by omega
  set S_lt := N.divisors.filter (fun A => A * A < N)
  set S_gt := N.divisors.filter (fun A => N < A * A)
  have hpart : N.divisors = S_lt ∪ S_gt := by
    ext d
    simp only [S_lt, S_gt, mem_union, mem_filter]
    constructor
    · intro hd
      have hne : d * d ≠ N := by
        intro heq
        have hz : (d : ℤ) ^ 2 = (N : ℤ) + 0 ^ 2 := by
          rw [sq]; norm_num; exact_mod_cast heq
        exact no_sq_eq_of_mod4_eq2 hmod (d : ℤ) 0 hz
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hd, hlt⟩
      · exact Or.inr ⟨hd, hgt⟩
    · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    simp only [S_lt, S_gt, mem_filter] at h1 h2
    omega
  have hbij : S_lt.card = S_gt.card := by
    apply Finset.card_bij (fun d _ => N / d)
    · intro d hd
      simp only [S_lt, S_gt, mem_filter, Nat.mem_divisors] at hd ⊢
      have hd_dvd : d ∣ N := hd.1.1
      have hd_mul : d * (N / d) = N := Nat.mul_div_cancel' hd_dvd
      refine ⟨⟨⟨d, by rw [mul_comm, hd_mul]⟩, hN0⟩, ?_⟩
      by_contra hle
      push Not at hle
      have h1 : (d * d) * ((N / d) * (N / d)) < N * N := by nlinarith [hd.2]
      have h2 : (d * d) * ((N / d) * (N / d)) = (d * (N / d)) * (d * (N / d)) := by ring
      rw [h2, hd_mul] at h1
      omega
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [S_lt, mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have h1 := Nat.div_div_self hd₁.1.1 hN0
      have h2 := Nat.div_div_self hd₂.1.1 hN0
      rw [← h1, heq, h2]
    · intro e he
      simp only [S_lt, S_gt, mem_filter, Nat.mem_divisors] at he ⊢
      have he_dvd : e ∣ N := he.1.1
      have he_mul : (N / e) * e = N := Nat.div_mul_cancel he_dvd
      refine ⟨N / e, ⟨⟨⟨e, he_mul.symm⟩, hN0⟩, ?_⟩, Nat.div_div_self he_dvd hN0⟩
      by_contra hle
      push Not at hle
      have h1 : N * N < ((N / e) * (N / e)) * (e * e) :=
        Nat.mul_lt_mul_of_le_of_lt hle he.2 (by omega)
      have h2 : ((N / e) * (N / e)) * (e * e) = ((N / e) * e) * ((N / e) * e) := by ring
      rw [h2, he_mul] at h1
      omega
  have hcard_div : N.divisors.card = 2 ^ N.primeFactors.card := by
    rw [Nat.card_divisors hN0]
    have hprod : ∀ p ∈ N.primeFactors, N.factorization p + 1 = 2 := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hge1 : 1 ≤ N.factorization p := hp.1.dvd_iff_one_le_factorization hN0 |>.mp hp.2.1
      have hle1 : N.factorization p ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have h2dvd : p ^ 2 ∣ N := (hp.1.pow_dvd_iff_le_factorization hN0).mpr hgt
        rw [sq] at h2dvd
        exact (Nat.squarefree_iff_prime_squarefree.mp hsf p hp.1) h2dvd
      omega
    rw [Finset.prod_congr rfl hprod, Finset.prod_const]
  have h2mem : 2 ∈ N.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, ⟨N / 2, by omega⟩, hN0⟩
  have hkpos : 1 ≤ N.primeFactors.card := Finset.one_le_card.mpr ⟨2, h2mem⟩
  have hsum : N.divisors.card = 2 * S_lt.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj, ← hbij]; ring
  have hpow : 2 ^ N.primeFactors.card = 2 * 2 ^ (N.primeFactors.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hkpos, pow_succ']
  omega

private lemma gauss_reduced_card_eq {N : ℕ} (hsf : Squarefree N) (hmod : N % 4 = 2) :
    ((Finset.Icc 1 N ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun p =>
      -(p.1 : ℤ) < 2 * p.2 ∧ 2 * p.2 ≤ (p.1 : ℤ) ∧
        (p.1 : ℤ) ∣ (N : ℤ) + p.2 ^ 2 ∧ (p.1 : ℤ) ^ 2 ≤ (N : ℤ) + p.2 ^ 2 ∧
        ((p.1 : ℤ) ^ 2 = (N : ℤ) + p.2 ^ 2 → 0 ≤ p.2)).card =
      2 ^ (N.primeFactors.card - 1) +
        2 * ((Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter fun t =>
          t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ N = t.1 * t.2.1 + t.2.1 * t.2.2 + t.1 * t.2.2).card := by
  set Red := (Finset.Icc 1 N ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun p =>
    -(p.1 : ℤ) < 2 * p.2 ∧ 2 * p.2 ≤ (p.1 : ℤ) ∧
      (p.1 : ℤ) ∣ (N : ℤ) + p.2 ^ 2 ∧ (p.1 : ℤ) ^ 2 ≤ (N : ℤ) + p.2 ^ 2 ∧
      ((p.1 : ℤ) ^ 2 = (N : ℤ) + p.2 ^ 2 → 0 ≤ p.2)
  set R0 := Red.filter (fun p => p.2 = 0)
  set Rpos := Red.filter (fun p => 0 < p.2)
  set Rneg := Red.filter (fun p => p.2 < 0)
  have hsplit : Red = R0 ∪ (Rpos ∪ Rneg) := by
    ext p
    simp only [R0, Rpos, Rneg, mem_union, mem_filter]
    constructor
    · intro hp
      rcases lt_trichotomy p.2 0 with hlt | heq | hgt
      · exact Or.inr (Or.inr ⟨hp, hlt⟩)
      · exact Or.inl ⟨hp, heq⟩
      · exact Or.inr (Or.inl ⟨hp, hgt⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint R0 (Rpos ∪ Rneg) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [R0, Rpos, Rneg, mem_union, mem_filter] at h1 h2
    rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd2 : Disjoint Rpos Rneg := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Rpos, Rneg, mem_filter] at h1 h2
    omega
  have hR0_card : R0.card = 2 ^ (N.primeFactors.card - 1) := by
    rw [← card_divisors_lt_sq_of_squarefree_mod4_eq2 hsf hmod]
    apply Finset.card_bij (fun p _ => p.1)
    · intro p hp
      have hB0 : p.2 = 0 := (mem_filter.mp hp).2
      have hpRed := (mem_filter.mp hp).1
      simp only [Red, mem_filter, mem_product, mem_Icc] at hpRed
      rcases hpRed with ⟨⟨⟨hA1, hAN⟩, hB1, hB2⟩, _, _, hdvd, hsq, _⟩
      rw [hB0] at hdvd hsq
      simp only [sq, mul_zero, add_zero] at hdvd hsq
      have hdvd_nat : p.1 ∣ N := Int.natCast_dvd_natCast.mp hdvd
      have hne_sq : (p.1 : ℤ) * (p.1 : ℤ) ≠ (N : ℤ) := by
        simpa [sq] using no_sq_eq_of_mod4_eq2 hmod (p.1 : ℤ) 0
      have hlt_int : (p.1 : ℤ) * (p.1 : ℤ) < (N : ℤ) := lt_of_le_of_ne hsq hne_sq
      rw [mem_filter, Nat.mem_divisors]
      exact ⟨⟨hdvd_nat, by omega⟩, by exact_mod_cast hlt_int⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [R0, mem_filter] at hp₁ hp₂
      ext
      · exact heq
      · rw [hp₁.2, hp₂.2]
    · intro A hA
      simp only [Nat.mem_divisors, mem_filter] at hA
      have hA_pos : 1 ≤ A := Nat.pos_of_dvd_of_pos hA.1.1 (by omega)
      have hA_le : A ≤ N := Nat.le_of_dvd (by omega) hA.1.1
      refine ⟨(A, 0), ?_, rfl⟩
      rw [mem_filter]
      refine ⟨?_, rfl⟩
      simp only [Red, mem_filter, mem_product, mem_Icc]
      refine ⟨⟨⟨hA_pos, hA_le⟩, by omega, by omega⟩, by omega, by omega, ?_, ?_, ?_⟩
      · simpa using Int.natCast_dvd_natCast.mpr hA.1.1
      · have : A * A ≤ N := hA.2.le
        simpa [sq] using (show (A : ℤ) * (A : ℤ) ≤ (N : ℤ) by exact_mod_cast this)
      · intro _; omega
  have hneg_eq_pos : Rneg.card = Rpos.card := by
    apply Finset.card_bij (fun p _ => (p.1, -p.2))
    · intro p hp
      simp only [Rneg, Rpos, Red, mem_filter, mem_product, mem_Icc] at hp ⊢
      rcases hp with ⟨⟨⟨hA, hB⟩, hgt, hle, hdvd, hsq, _⟩, hneg⟩
      have hdvd' : (p.1 : ℤ) ∣ (N : ℤ) + (-p.2) ^ 2 := by simpa [ neg_sq ] using hdvd
      have hsq' : (p.1 : ℤ) ^ 2 ≤ (N : ℤ) + (-p.2) ^ 2 := by simpa [ neg_sq ] using hsq
      have h2ne := (no_double_eq_of_mod4_eq2 hmod p.1 p.2 hdvd).2
      refine ⟨⟨⟨hA, by omega, by omega⟩, by omega, ?_, hdvd', hsq', fun _ => by omega⟩, by omega⟩
      have : 2 * (-p.2) < (p.1 : ℤ) := by omega
      omega
    · intro p₁ _ p₂ _ heq
      rw [Prod.mk.injEq] at heq
      ext
      · exact heq.1
      · linarith [heq.2]
    · intro q hq
      simp only [Rneg, Rpos, Red, mem_filter, mem_product, mem_Icc] at hq ⊢
      rcases hq with ⟨⟨⟨hA, hB⟩, hgt, hle, hdvd, hsq, _⟩, hpos⟩
      have h2ne := (no_double_eq_of_mod4_eq2 hmod q.1 q.2 hdvd).1
      refine ⟨(q.1, -q.2), ⟨⟨⟨hA, by omega, by omega⟩, ?_, by omega, ?_, ?_, ?_⟩, by omega⟩, by simp⟩
      · omega
      · simpa [neg_sq] using hdvd
      · simpa [neg_sq] using hsq
      · intro heq; exact absurd heq (no_sq_eq_of_mod4_eq2 hmod (q.1 : ℤ) (-q.2))
  set Trips := (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ N = t.1 * t.2.1 + t.2.1 * t.2.2 + t.1 * t.2.2
  have hpos_trips : Rpos.card = Trips.card := by
    apply Finset.card_bij (fun p _ => (p.2.toNat, (p.1 - p.2.toNat, (N + p.2.toNat ^ 2) / p.1 - p.2.toNat)))
    · intro p hp
      simp only [Rpos, Red, Trips, mem_filter, mem_product, mem_Icc] at hp ⊢
      rcases hp with ⟨⟨⟨⟨hA1, hAN⟩, hB1, hB2⟩, hgt, hle, hdvd, hsq, _⟩, hpos⟩
      set a := p.2.toNat
      have ha_eq : (a : ℤ) = p.2 := Int.toNat_of_nonneg hpos.le
      have h2ne := (no_double_eq_of_mod4_eq2 hmod p.1 p.2 hdvd).1
      have h2a_lt : 2 * a < p.1 := by omega
      have hdvd_nat : p.1 ∣ N + a ^ 2 := by
        apply Int.natCast_dvd_natCast.mp
        simpa [ha_eq] using hdvd
      have hne_sq := no_sq_eq_of_mod4_eq2 hmod (p.1 : ℤ) p.2
      have hsq_lt : p.1 ^ 2 < N + a ^ 2 := by
        have hlt_int : (p.1 : ℤ) ^ 2 < (N : ℤ) + p.2 ^ 2 := lt_of_le_of_ne hsq hne_sq
        rw [← ha_eq] at hlt_int
        exact_mod_cast hlt_int
      set K := (N + a ^ 2) / p.1
      have hAK : p.1 * K = N + a ^ 2 := Nat.mul_div_cancel' hdvd_nat
      have hA_lt_K : p.1 < K := by
        by_contra hge
        push Not at hge
        have : p.1 * K ≤ p.1 * p.1 := Nat.mul_le_mul_left p.1 hge
        nlinarith
      set b := p.1 - a
      set c := K - a
      have hab_eq : a + b = p.1 := by omega
      have hac_eq : a + c = K := by omega
      have hN_rep : N = a * b + b * c + a * c := by
        have : (a + b) * (a + c) = N + a ^ 2 := by rw [hab_eq, hac_eq, hAK]
        nlinarith
      have hc_le_N : c ≤ N := by nlinarith
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, hc_le_N⟩⟩,
        by omega, by omega, hN_rep⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Rpos, Red, mem_filter] at hp₁ hp₂
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨ha_eq, hb_eq, _⟩
      have hpos1 := hp₁.2
      have hpos2 := hp₂.2
      have hle1 := hp₁.1.2.2.1
      have hle2 := hp₂.1.2.2.1
      have hb2_eq : p₁.2 = p₂.2 := by
        have := congrArg (Int.ofNat) ha_eq
        simpa [Int.toNat_of_nonneg hpos1.le, Int.toNat_of_nonneg hpos2.le] using this
      have ha1_le : p₁.2.toNat ≤ p₁.1 := by omega
      have ha2_le : p₂.2.toNat ≤ p₂.1 := by omega
      ext
      · omega
      · exact hb2_eq
    · intro t ht
      simp only [Trips, Rpos, Red, mem_filter, mem_product, mem_Icc] at ht ⊢
      rcases ht with ⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩, ⟨hc1, hcN⟩⟩, hab, hbc, hN_eq⟩
      refine ⟨(t.1 + t.2.1, (t.1 : ℤ)), ?_, ?_⟩
      · have hAB_le : t.1 + t.2.1 ≤ N := by nlinarith
        have hfac : (N : ℤ) + (t.1 : ℤ) ^ 2 = ((t.1 + t.2.1 : ℕ) : ℤ) * ((t.1 + t.2.2 : ℕ) : ℤ) := by
          have : N + t.1 ^ 2 = (t.1 + t.2.1) * (t.1 + t.2.2) := by rw [hN_eq]; ring
          exact_mod_cast this
        refine ⟨⟨⟨⟨by omega, hAB_le⟩, by omega, by omega⟩, by omega, by omega,
          ⟨((t.1 + t.2.2 : ℕ) : ℤ), hfac⟩, ?_, fun _ => by omega⟩, by omega⟩
        rw [hfac]
        have : t.1 + t.2.1 ≤ t.1 + t.2.2 := by omega
        have hle_z : ((t.1 + t.2.1 : ℕ) : ℤ) ≤ ((t.1 + t.2.2 : ℕ) : ℤ) := by exact_mod_cast this
        nlinarith
      · have hdiv : (N + t.1 ^ 2) / (t.1 + t.2.1) = t.1 + t.2.2 := by
          have : N + t.1 ^ 2 = (t.1 + t.2.1) * (t.1 + t.2.2) := by rw [hN_eq]; ring
          rw [this, Nat.mul_div_cancel_left _ (by omega)]
        simp only [Int.toNat_natCast, hdiv, Nat.add_sub_cancel_left, Prod.mk.eta]
  rw [hsplit, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    hR0_card, hneg_eq_pos, hpos_trips]
  ring

private lemma representable_iff_card_gt_pow {N : ℕ} (hsf : Squarefree N) (hmod : N % 4 = 2) :
    Representable N ↔
      2 ^ (N.primeFactors.card - 1) <
        ((Finset.Icc 1 N ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun p =>
          -(p.1 : ℤ) < 2 * p.2 ∧ 2 * p.2 ≤ (p.1 : ℤ) ∧
            (p.1 : ℤ) ∣ (N : ℤ) + p.2 ^ 2 ∧ (p.1 : ℤ) ^ 2 ≤ (N : ℤ) + p.2 ^ 2 ∧
            ((p.1 : ℤ) ^ 2 = (N : ℤ) + p.2 ^ 2 → 0 ≤ p.2)).card := by
  rw [gauss_reduced_card_eq hsf hmod]
  set Trips := (Finset.Icc 1 N ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter fun t =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ N = t.1 * t.2.1 + t.2.1 * t.2.2 + t.1 * t.2.2
  constructor
  · rintro ⟨a, b, c, ha, hab, hbc, hN_eq⟩
    have hmem : (a, (b, c)) ∈ Trips := by
      simp only [Trips, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨ha, by nlinarith⟩, ⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩,
        hab, hbc, hN_eq⟩
    have hpos : 1 ≤ Trips.card := Finset.one_le_card.mpr ⟨(a, (b, c)), hmem⟩
    omega
  · intro hlt
    have hpos : 0 < Trips.card := by omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    simp only [Trips, mem_filter, mem_product, mem_Icc] at ht
    exact ⟨t.1, t.2.1, t.2.2, ht.1.1.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩

-- ============================================================================
-- Pillar 3: Primitive Kronecker Character & Primorial Asymptotic Elimination
-- ============================================================================

private lemma jacobi_prime_eq_neg_one {p : ℕ} (hp : p.Prime) {a : ℤ}
    (hnsq : ¬ IsSquare (a : ZMod p)) : jacobiSym a p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hleg : jacobiSym a p = legendreSym p a := by
    simp [jacobiSym, Nat.primeFactorsList_prime hp]
  rw [hleg, (legendreSym.eq_neg_one_iff p).mpr hnsq]

private lemma jacobi_two_sq_odd {M : ℕ} (hM : M % 2 = 1) :
    jacobiSym 2 M * jacobiSym 2 M = 1 := by
  have hodd : Odd M := Nat.odd_iff.mpr hM
  rw [jacobiSym.mod_right 2 hodd]
  change jacobiSym 2 (M % 8) * jacobiSym 2 (M % 8) = 1
  have h8 : M % 8 = 1 ∨ M % 8 = 3 ∨ M % 8 = 5 ∨ M % 8 = 7 := by omega
  rcases h8 with hr | hr | hr | hr
  · rw [hr, jacobiSym.one_right]; ring
  · rw [hr, jacobi_prime_eq_neg_one (by norm_num) (by decide)]; ring
  · rw [hr, jacobi_prime_eq_neg_one (by norm_num) (by decide)]; ring
  · rw [hr]
    have h2_ne0 : ((2 : ℤ) : ZMod 7) ≠ 0 := by decide
    have h2_sq : IsSquare ((2 : ℤ) : ZMod 7) := ⟨3, by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have hleg : jacobiSym 2 7 = legendreSym 7 2 := by
      simp [jacobiSym, Nat.primeFactorsList_prime (by norm_num : Nat.Prime 7)]
    have h1 : legendreSym 7 2 = 1 :=
      (legendreSym.eq_one_iff 7 h2_ne0).mpr h2_sq
    rw [hleg, h1]; ring

private lemma jacobi_neg_one_three_mod_four {M : ℕ} (hM : M % 4 = 3) :
    jacobiSym (-1) M = -1 := by
  have hodd : Odd M := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right (-1) hodd]
  change jacobiSym (-1) (M % 4) = -1
  rw [hM]
  exact jacobi_prime_eq_neg_one (by norm_num) (by decide)

private lemma jacobi_neg_two_mod_eight {x : ℕ} (hx : x % 2 = 1) :
    jacobiSym (-2) x = jacobiSym (-2) (x % 8) := by
  have hodd : Odd x := Nat.odd_iff.mpr hx
  simpa using jacobiSym.mod_right (-2) hodd

private lemma coprime_of_modEq {x a n : ℕ} (h : x ≡ a [MOD n]) (hc : a.Coprime n) :
    x.Coprime n := by
  rw [Nat.coprime_iff_gcd_eq_one] at hc ⊢
  rw [Nat.gcd_comm, Nat.gcd_rec n x, show x % n = a % n from h, ← Nat.gcd_rec n a, Nat.gcd_comm]
  exact hc

private lemma exists_primitive_kronecker_char {N : ℕ} (hsf : Squarefree N) (hmod : N % 4 = 2) :
    letI : NeZero (4 * N) := ⟨by omega⟩
    ∃ χ : DirichletCharacter ℂ (4 * N),
      χ.IsPrimitive ∧ χ ≠ 1 ∧ χ (-1) = -1 ∧
        (∀ a : ZMod (4 * N), (χ a).im = 0) ∧
        (∀ n : ℕ, χ (n : ZMod (4 * N)) =
          if n % 2 = 1 then (jacobiSym (-(N : ℤ)) n : ℂ) else 0) := by
  let _ : NeZero (4 * N) := ⟨by omega⟩
  have hf_nat : ∀ n : ℕ,
      (if ((n : ZMod (4 * N)).val) % 2 = 1 then
        (jacobiSym (-(N : ℤ)) ((n : ZMod (4 * N)).val) : ℂ) else 0) =
      (if n % 2 = 1 then (jacobiSym (-(N : ℤ)) n : ℂ) else 0) := by
    intro n
    rw [ZMod.val_natCast]
    have hmod2 : (n % (4 * N)) % 2 = n % 2 := Nat.mod_mod_of_dvd n ⟨2 * N, by ring⟩
    rw [hmod2]
    split_ifs with hn1
    · have hodd : Odd n := Nat.odd_iff.mpr hn1
      have hj := jacobiSym.mod_right (-(N : ℤ)) hodd
      have hna : (-(N : ℤ)).natAbs = N := by simp
      rw [hna] at hj
      rw [← hj]
    · rfl
  let χ : DirichletCharacter ℂ (4 * N) :=
    { toFun := fun a => if a.val % 2 = 1 then (jacobiSym (-(N : ℤ)) a.val : ℂ) else 0
      map_one' := by
        simpa using hf_nat 1
      map_mul' := fun x y => by
        have hx_eq : ((x.val : ℕ) : ZMod (4 * N)) = x := ZMod.natCast_zmod_val x
        have hy_eq : ((y.val : ℕ) : ZMod (4 * N)) = y := ZMod.natCast_zmod_val y
        have hxy_eq : (((x.val * y.val : ℕ)) : ZMod (4 * N)) = x * y := by
          push_cast; rw [hx_eq, hy_eq]
        calc
          (if (x * y).val % 2 = 1 then (jacobiSym (-(N : ℤ)) (x * y).val : ℂ) else 0)
              = (if (((x.val * y.val : ℕ) : ZMod (4 * N))).val % 2 = 1 then
                  (jacobiSym (-(N : ℤ)) (((x.val * y.val : ℕ) : ZMod (4 * N))).val : ℂ) else 0) := by
                rw [hxy_eq]
          _ = if (x.val * y.val) % 2 = 1 then (jacobiSym (-(N : ℤ)) (x.val * y.val) : ℂ) else 0 :=
                hf_nat (x.val * y.val)
          _ = (if x.val % 2 = 1 then (jacobiSym (-(N : ℤ)) x.val : ℂ) else 0) *
                (if y.val % 2 = 1 then (jacobiSym (-(N : ℤ)) y.val : ℂ) else 0) := by
                have hxm : x.val % 2 = 0 ∨ x.val % 2 = 1 := Nat.mod_two_eq_zero_or_one x.val
                have hym : y.val % 2 = 0 ∨ y.val % 2 = 1 := Nat.mod_two_eq_zero_or_one y.val
                rcases hxm with hx0 | hx1
                · have h0 : (x.val * y.val) % 2 = 0 := by rw [Nat.mul_mod, hx0]; simp
                  simp [hx0, h0]
                · rcases hym with hy0 | hy1
                  · have h0 : (x.val * y.val) % 2 = 0 := by rw [Nat.mul_mod, hy0]; simp
                    simp [hy0, h0]
                  · have h1 : (x.val * y.val) % 2 = 1 := by rw [Nat.mul_mod, hx1, hy1]
                    have : NeZero x.val := ⟨by omega⟩
                    have : NeZero y.val := ⟨by omega⟩
                    simp [hx1, hy1, h1, jacobiSym.mul_right]
      map_nonunit' := fun x hnu => by
        split_ifs with hx1
        · have hx_eq : ((x.val : ℕ) : ZMod (4 * N)) = x := ZMod.natCast_zmod_val x
          have hncop4N : ¬ x.val.Coprime (4 * N) := by
            intro hcop
            apply hnu
            rw [← hx_eq, ZMod.isUnit_iff_coprime]
            exact hcop
          have hcop4 : x.val.Coprime 4 := by
            change x.val.Coprime (2 ^ 2)
            exact Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hx1))
          have hncopN : ¬ x.val.Coprime N := fun hcopN =>
            hncop4N (Nat.Coprime.mul_right hcop4 hcopN)
          have hgcd_ne : (-(N : ℤ)).gcd (x.val : ℤ) ≠ 1 := by
            simp only [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast]
            intro hg
            exact hncopN (Nat.coprime_comm.mp (Nat.coprime_iff_gcd_eq_one.mpr hg))
          have hj0 : jacobiSym (-(N : ℤ)) x.val = 0 :=
            jacobiSym.eq_zero_iff.mpr ⟨by omega, hgcd_ne⟩
          simp [hj0]
        · rfl }
  have hχ_nat : ∀ n : ℕ, χ (n : ZMod (4 * N)) =
      if n % 2 = 1 then (jacobiSym (-(N : ℤ)) n : ℂ) else 0 := hf_nat
  have hχ_neg_one : χ (-1) = -1 := by
    set M := 4 * N - 1
    have hM_cast : ((M : ℕ) : ZMod (4 * N)) = -1 := by
      have hadd : ((M + 1 : ℕ) : ZMod (4 * N)) = 0 := by
        have : M + 1 = 4 * N := by omega
        rw [this, ZMod.natCast_self]
      push_cast at hadd
      exact eq_neg_of_add_eq_zero_left hadd
    have hM4 : M % 4 = 3 := by omega
    have hM2 : M % 2 = 1 := by omega
    rw [← hM_cast, hχ_nat M, if_pos hM2]
    have h4mod : (4 * -(N : ℤ)) % (M : ℤ) = (-1 : ℤ) % (M : ℤ) := by
      have : 4 * -(N : ℤ) = (-1 : ℤ) + (-1 : ℤ) * (M : ℤ) := by omega
      rw [this, Int.add_mul_emod_self_right]
    have hj_prod : jacobiSym (4 * -(N : ℤ)) M = jacobiSym (-1) M := by
      rw [jacobiSym.mod_left (4 * -(N : ℤ)) M, h4mod, ← jacobiSym.mod_left (-1) M]
    have hj_mul : jacobiSym (4 * -(N : ℤ)) M =
        (jacobiSym 2 M * jacobiSym 2 M) * jacobiSym (-(N : ℤ)) M := by
      have : (4 * -(N : ℤ)) = 2 * (2 * -(N : ℤ)) := by ring
      rw [this, jacobiSym.mul_left, jacobiSym.mul_left, mul_assoc]
    rw [jacobi_two_sq_odd hM2, one_mul] at hj_mul
    rw [jacobi_neg_one_three_mod_four hM4] at hj_prod
    have hj_val : jacobiSym (-(N : ℤ)) M = -1 := by linarith
    simp [hj_val]
  have hχ_ne_one : χ ≠ 1 := by
    intro heq
    have h1 : χ (-1) = 1 := by
      rw [heq]
      exact MulChar.one_apply isUnit_one.neg
    rw [hχ_neg_one] at h1
    norm_num at h1
  have hχ_im : ∀ a : ZMod (4 * N), (χ a).im = 0 := by
    intro a
    change (if a.val % 2 = 1 then (jacobiSym (-(N : ℤ)) a.val : ℂ) else 0).im = 0
    split_ifs <;> simp
  have hχ_prim : χ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    obtain ⟨hd, χ₀, hχ_eq⟩ := χ.conductor_mem_conductorSet
    by_contra hne
    have eval_one : ∀ x : ℕ, x.Coprime (4 * N) → x ≡ 1 [MOD χ.conductor] →
        χ (x : ZMod (4 * N)) = 1 := by
      intro x hcop hxd
      have hu_iff : IsUnit ((x : ZMod (4 * N))) := (ZMod.isUnit_iff_coprime x (4 * N)).mpr hcop
      obtain ⟨u, hu⟩ := hu_iff
      rw [← hu, hχ_eq, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₀ hd u, hu,
        ZMod.cast_natCast hd x]
      have hx1 : (x : ZMod χ.conductor) = ((1 : ℕ) : ZMod χ.conductor) :=
        (ZMod.natCast_eq_natCast_iff x 1 χ.conductor).mpr hxd
      rw [hx1, Nat.cast_one, map_one]
    set m := N / 2
    have hNm : N = 2 * m := by omega
    have hm_odd : m % 2 = 1 := by omega
    have h4N_eq : 4 * N = 8 * m := by omega
    have hsf_m : Squarefree m := hsf.squarefree_of_dvd ⟨2, by linarith⟩
    have hcop_8_m : Nat.Coprime 8 m := by
      change Nat.Coprime (2 ^ 3) m
      exact Nat.Coprime.pow_left 3 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd))
    by_cases h8d : 8 ∣ χ.conductor
    · obtain ⟨d0, hd_eq⟩ := h8d
      have hd0_dvd_m : d0 ∣ m := by
        have hd8 : 8 * d0 ∣ 8 * m := by rwa [← hd_eq, ← h4N_eq]
        exact (mul_dvd_mul_iff_left (by norm_num : 8 ≠ 0)).mp hd8
      have hd0_ne_m : d0 ≠ m := fun h => hne (by rw [hd_eq, h, h4N_eq])
      obtain ⟨k, hk_eq⟩ := hd0_dvd_m
      have hk_ne1 : k ≠ 1 := by
        have hk0 : k ≠ 0 := by intro hk0; rw [hk0, mul_zero] at hk_eq; omega
        intro hk1; rw [hk1, mul_one] at hk_eq; exact hd0_ne_m hk_eq.symm
      obtain ⟨p, hp, hp_dvd_k⟩ := Nat.exists_prime_and_dvd hk_ne1
      have hp_dvd_m : p ∣ m := hk_eq ▸ dvd_mul_of_dvd_right hp_dvd_k d0
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | h
        · obtain ⟨t, ht⟩ := hp_dvd_m; omega
        · exact h
      have hp_ndvd_d0 : ¬ p ∣ d0 := by
        intro hpd0
        have hpsq : p * p ∣ m := by rw [hk_eq]; exact mul_dvd_mul hpd0 hp_dvd_k
        exact (Nat.squarefree_iff_prime_squarefree.mp hsf_m p hp) hpsq
      set m' := m / p
      have hm_split : m = m' * p := (Nat.div_mul_cancel hp_dvd_m).symm
      have hd0_dvd_m' : d0 ∣ m' := by
        have hd0_dvd_prod : d0 ∣ p * m' := by
          have : p * m' = m := by rw [mul_comm, ← hm_split]
          rw [this]
          exact ⟨k, hk_eq⟩
        have hcop_d0_p : d0.Coprime p := (hp.coprime_iff_not_dvd.mpr hp_ndvd_d0).symm
        exact hcop_d0_p.dvd_of_dvd_mul_left hd0_dvd_prod
      have hd_dvd_8m' : χ.conductor ∣ 8 * m' := by
        rw [hd_eq]; exact mul_dvd_mul_left 8 hd0_dvd_m'
      have hp_ndvd_m' : ¬ p ∣ m' := by
        intro hpm'
        have hpsq : p * p ∣ m := by rw [hm_split]; exact mul_dvd_mul hpm' dvd_rfl
        exact (Nat.squarefree_iff_prime_squarefree.mp hsf_m p hp) hpsq
      have hcop_8m'_p : (8 * m').Coprime p := by
        apply Nat.Coprime.mul_left
        · change (2 ^ 3).Coprime p
          exact Nat.Coprime.pow_left 3 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp_odd))
        · exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_m').symm
      have : Fact p.Prime := ⟨hp⟩
      have hchar_ne2 : ringChar (ZMod p) ≠ 2 := by
        rw [ZMod.ringChar_zmod_n p]; omega
      obtain ⟨u, hu_nsq⟩ := FiniteField.exists_nonsquare (F := ZMod p) hchar_ne2
      have hu_ne0 : u ≠ 0 := by rintro rfl; exact hu_nsq ⟨0, by simp⟩
      set g := u.val
      have hg_cast : ((g : ℕ) : ZMod p) = u := ZMod.natCast_zmod_val u
      have hg_lt : g < p := u.val_lt
      have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 => hu_ne0 (by rw [← hg_cast, hg0]; simp)
      have hg_cop_p : g.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg_pos hg_lt)).symm
      let crt := Nat.chineseRemainder hcop_8m'_p 1 g
      set x := crt.val
      have hx_mod_8m' : x ≡ 1 [MOD 8 * m'] := crt.property.1
      have hx_mod_p : x ≡ g [MOD p] := crt.property.2
      have hx_mod_8 : x ≡ 1 [MOD 8] := hx_mod_8m'.of_dvd (dvd_mul_right 8 m')
      have hx_mod_m' : x ≡ 1 [MOD m'] := hx_mod_8m'.of_dvd (dvd_mul_left m' 8)
      have hx_mod_d : x ≡ 1 [MOD χ.conductor] := hx_mod_8m'.of_dvd hd_dvd_8m'
      have hx8 : x % 8 = 1 := hx_mod_8
      have hx2 : x % 2 = 1 := by omega
      have hx4 : x % 4 = 1 := by omega
      have hx_cop_4N : x.Coprime (4 * N) := by
        rw [h4N_eq, hm_split, ← mul_assoc]
        exact Nat.Coprime.mul_right
          (coprime_of_modEq hx_mod_8m' (Nat.coprime_one_left _))
          (coprime_of_modEq hx_mod_p hg_cop_p)
      have h1_val := eval_one x hx_cop_4N hx_mod_d
      rw [hχ_nat x, if_pos hx2] at h1_val
      have hm'_odd : Odd m' := by
        apply Nat.odd_iff.mpr
        by_contra hev
        have hm'_ev : m' % 2 = 0 := by omega
        have : m % 2 = 0 := by rw [hm_split, Nat.mul_mod, hm'_ev]; simp
        omega
      have hj_x : jacobiSym (-(N : ℤ)) x = -1 := by
        have hN_z : -(N : ℤ) = (-2 : ℤ) * (m' : ℤ) * (p : ℤ) := by
          rw [hNm, hm_split]; push_cast; ring
        rw [hN_z, jacobiSym.mul_left, jacobiSym.mul_left]
        have hj1 : jacobiSym (-2) x = 1 := by
          rw [jacobi_neg_two_mod_eight hx2, hx8, jacobiSym.one_right]
        have hj2 : jacobiSym (m' : ℤ) x = 1 := by
          rw [← jacobiSym.quadratic_reciprocity_one_mod_four hx4 hm'_odd,
            jacobiSym.mod_left (x : ℤ) m']
          have hxm' : (x : ℤ) % (m' : ℤ) = (1 : ℤ) % (m' : ℤ) := by
            exact_mod_cast (show x % m' = 1 % m' from hx_mod_m')
          rw [hxm', ← jacobiSym.mod_left 1 m', jacobiSym.one_left]
        have hj3 : jacobiSym (p : ℤ) x = -1 := by
          rw [← jacobiSym.quadratic_reciprocity_one_mod_four hx4 (Nat.odd_iff.mpr hp_odd),
            jacobiSym.mod_left (x : ℤ) p]
          have hxp : (x : ℤ) % (p : ℤ) = (g : ℤ) % (p : ℤ) := by
            exact_mod_cast (show x % p = g % p from hx_mod_p)
          rw [hxp, ← jacobiSym.mod_left (g : ℤ) p]
          exact jacobi_prime_eq_neg_one hp (by rwa [Int.cast_natCast, hg_cast])
        rw [hj1, hj2, hj3]; ring
      rw [hj_x] at h1_val
      norm_num at h1_val
    · have hd_dvd_4m : χ.conductor ∣ 4 * m := by
        have hd8m : χ.conductor ∣ 8 * m := by rwa [← h4N_eq]
        obtain ⟨k, hk⟩ := hd8m
        have hk_ev : k % 2 = 0 := by
          by_contra hk_odd
          have hk1 : k % 2 = 1 := by omega
          have hcop_8_k : Nat.Coprime 8 k := by
            change (2 ^ 3).Coprime k
            exact Nat.Coprime.pow_left 3 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hk1))
          have h8_dk : 8 ∣ χ.conductor * k := ⟨m, hk.symm⟩
          exact h8d (hcop_8_k.dvd_of_dvd_mul_right h8_dk)
        obtain ⟨k', rfl⟩ : ∃ k', k = 2 * k' := ⟨k / 2, by omega⟩
        exact ⟨k', by linarith⟩
      let crt := Nat.chineseRemainder hcop_8_m 5 1
      set x := crt.val
      have hx_mod_8 : x ≡ 5 [MOD 8] := crt.property.1
      have hx_mod_m : x ≡ 1 [MOD m] := crt.property.2
      have hx8 : x % 8 = 5 := hx_mod_8
      have hx4 : x % 4 = 1 := by omega
      have hx2 : x % 2 = 1 := by omega
      have hcop_4_m : Nat.Coprime 4 m := by
        change (2 ^ 2).Coprime m
        exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm_odd))
      have hx_ge1 : 1 ≤ x := by omega
      have h4_dvd : 4 ∣ x - 1 := ⟨(x - 1) / 4, by omega⟩
      have hm_dvd : m ∣ x - 1 := by
        have hxm : x % m = 1 % m := hx_mod_m
        by_cases hm1 : m = 1
        · rw [hm1]; exact one_dvd _
        · have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1m] at hxm
          exact ⟨x / m, by have := Nat.div_add_mod x m; omega⟩
      have h4m_dvd : 4 * m ∣ x - 1 := hcop_4_m.mul_dvd_of_dvd_of_dvd h4_dvd hm_dvd
      have hx_mod_4m : x ≡ 1 [MOD 4 * m] := by
        obtain ⟨q, hq⟩ := h4m_dvd
        have hsub : x - 1 + 1 = x := Nat.sub_add_cancel hx_ge1
        have hxeq : x = 1 + q * (4 * m) := by linarith
        change x % (4 * m) = 1 % (4 * m)
        rw [hxeq, Nat.add_mul_mod_self_right]
      have hx_mod_d : x ≡ 1 [MOD χ.conductor] := hx_mod_4m.of_dvd hd_dvd_4m
      have hx_cop_4N : x.Coprime (4 * N) := by
        rw [h4N_eq]
        exact Nat.Coprime.mul_right
          (coprime_of_modEq hx_mod_8 (by decide : (5 : ℕ).Coprime 8))
          (coprime_of_modEq hx_mod_m (Nat.coprime_one_left m))
      have h1_val := eval_one x hx_cop_4N hx_mod_d
      rw [hχ_nat x, if_pos hx2] at h1_val
      have hj_x : jacobiSym (-(N : ℤ)) x = -1 := by
        have hN_z : -(N : ℤ) = (-2 : ℤ) * (m : ℤ) := by rw [hNm]; push_cast; ring
        rw [hN_z, jacobiSym.mul_left]
        have hj1 : jacobiSym (-2) x = -1 := by
          rw [jacobi_neg_two_mod_eight hx2, hx8]
          exact jacobi_prime_eq_neg_one (by norm_num) (by decide)
        have hj2 : jacobiSym (m : ℤ) x = 1 := by
          rw [← jacobiSym.quadratic_reciprocity_one_mod_four hx4 (Nat.odd_iff.mpr hm_odd),
            jacobiSym.mod_left (x : ℤ) m]
          have hxm : (x : ℤ) % (m : ℤ) = (1 : ℤ) % (m : ℤ) := by
            exact_mod_cast (show x % m = 1 % m from hx_mod_m)
          rw [hxm, ← jacobiSym.mod_left 1 m, jacobiSym.one_left]
        rw [hj1, hj2]; ring
      rw [hj_x] at h1_val
      norm_num at h1_val
  exact ⟨χ, hχ_prim, hχ_ne_one, hχ_neg_one, hχ_im, hχ_nat⟩

private lemma sqrt_div_log_mono {x y : ℝ} (hx : 8 ≤ x) (hxy : x ≤ y) :
    Real.sqrt x / Real.log x ≤ Real.sqrt y / Real.log y := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have he1 : Real.exp 1 < 272 / 100 := by
    have := Real.exp_one_lt_d9; linarith
  have he2 : Real.exp 2 < x := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith
  have hu2 : 2 < Real.log x := by
    have := Real.log_lt_log (Real.exp_pos 2) he2
    rwa [Real.log_exp] at this
  have hle_log : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
  set u := Real.log x
  set v := Real.log y
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hdiv_le : v / u ≤ 1 + (v - u) / 2 := by
    rw [div_le_iff₀ hu_pos]
    nlinarith
  have hexp_le : 1 + (v - u) / 2 ≤ Real.exp ((v - u) / 2) := by
    linarith [Real.add_one_le_exp ((v - u) / 2)]
  have hsqrt_x : Real.sqrt x = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]
    congr 1; dsimp only [u]; ring
  have hsqrt_y : Real.sqrt y = Real.exp (v / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy_pos]
    congr 1; dsimp only [v]; ring
  have hexp_sub : Real.exp ((v - u) / 2) = Real.sqrt y / Real.sqrt x := by
    rw [hsqrt_x, hsqrt_y, ← Real.exp_sub]
    congr 1; ring
  have hratio : v / u ≤ Real.sqrt y / Real.sqrt x := by linarith
  have hsqrt_x_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  rw [div_le_div_iff₀ hu_pos hv_pos]
  rw [div_le_div_iff₀ hu_pos hsqrt_x_pos] at hratio
  linarith

private lemma log_lt_of_lt_pow {x : ℝ} {k : ℕ} (hx : 0 < x)
    (h : x < (2718 / 1000 : ℝ) ^ k) : Real.log x < (k : ℝ) := by
  have he1 : (2718 / 1000 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hpow : (2718 / 1000 : ℝ) ^ k ≤ (Real.exp 1) ^ k :=
    pow_le_pow_left₀ (by norm_num) he1.le k
  have hexp_k : (Real.exp 1) ^ k = Real.exp (k : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  have hlt : x < Real.exp (k : ℝ) := by linarith
  have := Real.log_lt_log hx hlt
  rwa [Real.log_exp] at this

private lemma odd_primes_primorial_bound {N : ℕ} (hsf : Squarefree N) (hmod : N % 4 = 2)
    (hℓ : 21 ≤ N.primeFactors.card - 1) :
    8 * 278970415063349480483707695 * 73 ^ (N.primeFactors.card - 20) ≤ 4 * N := by
  have hN0 : N ≠ 0 := by omega
  have h2mem : 2 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ⟨N / 2, by omega⟩, hN0⟩
  set S := N.primeFactors.erase 2
  have hS_card : S.card = N.primeFactors.card - 1 := Finset.card_erase_of_mem h2mem
  have hN_prod : N = 2 * ∏ p ∈ S, p := by
    have h1 := Nat.prod_primeFactors_of_squarefree hsf
    have h2 : 2 * ∏ p ∈ S, p = ∏ p ∈ N.primeFactors, p :=
      Finset.mul_prod_erase N.primeFactors (fun p => p) h2mem
    rw [← h2] at h1
    exact h1.symm
  obtain ⟨P19, hP19_def⟩ : ∃ P19 : Finset ℕ, P19 =
      {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71} := ⟨_, rfl⟩
  have hP19_card : P19.card = 19 := by rw [hP19_def]; decide
  have hP19_prod : ∏ q ∈ P19, q = 278970415063349480483707695 := by rw [hP19_def]; decide
  have hP19_le73 : ∀ q ∈ P19, q ≤ 73 := by rw [hP19_def]; decide
  have h_small_odd : (List.range 73).all (fun p =>
      Nat.ble p 1 || Nat.beq (p % 2) 0 || Nat.beq (p % 3) 0 ||
      Nat.beq (p % 5) 0 || Nat.beq (p % 7) 0 ||
      decide (p ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71} : Finset ℕ))) = true := rfl
  have h3_mem : 3 ∈ P19 := by rw [hP19_def]; decide
  have h5_mem : 5 ∈ P19 := by rw [hP19_def]; decide
  have h7_mem : 7 ∈ P19 := by rw [hP19_def]; decide
  have hS_not_P19_ge73 : ∀ p ∈ S \ P19, 73 ≤ p := by
    intro p hp
    rw [mem_sdiff, mem_erase, Nat.mem_primeFactors] at hp
    have hp_prime := hp.1.2.1
    have hp_ne2 := hp.1.1
    have hp_not := hp.2
    by_contra hlt
    push Not at hlt
    have hall := List.all_eq_true.mp h_small_odd p (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, decide_eq_true_eq, ← hP19_def] at hall
    rcases hall with ((((hle1 | h2) | h3) | h5) | h7) | hmem
    · have := hp_prime.two_le; omega
    · rcases (Nat.dvd_prime hp_prime).mp (Nat.dvd_of_mod_eq_zero h2) with h | h
      · omega
      · exact hp_ne2 h.symm
    · rcases (Nat.dvd_prime hp_prime).mp (Nat.dvd_of_mod_eq_zero h3) with h | h
      · omega
      · exact hp_not (h ▸ h3_mem)
    · rcases (Nat.dvd_prime hp_prime).mp (Nat.dvd_of_mod_eq_zero h5) with h | h
      · omega
      · exact hp_not (h ▸ h5_mem)
    · rcases (Nat.dvd_prime hp_prime).mp (Nat.dvd_of_mod_eq_zero h7) with h | h
      · omega
      · exact hp_not (h ▸ h7_mem)
    · exact hp_not hmem
  set S1 := S ∩ P19
  set S2 := S \ P19
  set R := P19 \ S
  have hS_union : S = S1 ∪ S2 := by
    ext x
    rw [mem_union, mem_inter, mem_sdiff]
    constructor
    · intro hx
      by_cases hp : x ∈ P19
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, hp⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hP19_union : P19 = S1 ∪ R := by
    ext x
    rw [mem_union, mem_inter, mem_sdiff]
    constructor
    · intro hp
      by_cases hx : x ∈ S
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hp, hx⟩
    · rintro (⟨_, hp⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj_S : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [mem_inter] at h1
    rw [mem_sdiff] at h2
    exact h2.2 h1.2
  have hdisj_P : Disjoint S1 R := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [mem_inter] at h1
    rw [mem_sdiff] at h2
    exact h2.2 h1.1
  have hcard_S : S.card = S1.card + S2.card := by
    rw [hS_union, Finset.card_union_of_disjoint hdisj_S]
  have hcard_P : P19.card = S1.card + R.card := by
    rw [hP19_union, Finset.card_union_of_disjoint hdisj_P]
  have hS2_card_eq : S2.card = R.card + (N.primeFactors.card - 20) := by omega
  have hprod_S2 : 73 ^ R.card * 73 ^ (N.primeFactors.card - 20) ≤ ∏ p ∈ S2, p := by
    calc 73 ^ R.card * 73 ^ (N.primeFactors.card - 20)
        = 73 ^ S2.card := by rw [← pow_add, hS2_card_eq]
      _ = ∏ _p ∈ S2, 73 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S2, p := Finset.prod_le_prod' hS_not_P19_ge73
  have hprod_R : ∏ q ∈ R, q ≤ 73 ^ R.card := by
    calc ∏ q ∈ R, q ≤ ∏ _q ∈ R, 73 :=
          Finset.prod_le_prod' fun q hq => hP19_le73 q (Finset.sdiff_subset hq)
      _ = 73 ^ R.card := Finset.prod_const 73
  have hprod_S : (∏ q ∈ P19, q) * 73 ^ (N.primeFactors.card - 20) ≤ ∏ p ∈ S, p := by
    rw [hP19_union, Finset.prod_union hdisj_P, hS_union, Finset.prod_union hdisj_S, mul_assoc]
    exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_right _ hprod_R) hprod_S2)
  rw [hP19_prod] at hprod_S
  calc 8 * 278970415063349480483707695 * 73 ^ (N.primeFactors.card - 20)
      = 8 * (278970415063349480483707695 * 73 ^ (N.primeFactors.card - 20)) := by ring
    _ ≤ 8 * ∏ p ∈ S, p := Nat.mul_le_mul_left 8 hprod_S
    _ = 4 * N := by rw [hN_prod]; ring

private lemma linear_two_pow_le_eight_pow (j : ℕ) :
    ((21 + j : ℕ) : ℝ) * (2 : ℝ) ^ j ≤ 21 * (8 : ℝ) ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have h22 : ((21 + (j + 1) : ℕ) : ℝ) ≤ 2 * ((21 + j : ℕ) : ℝ) := by push_cast; linarith
    calc ((21 + (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1)
        = ((21 + (j + 1) : ℕ) : ℝ) * (2 * (2 : ℝ) ^ j) := by rw [pow_succ']
      _ ≤ (2 * ((21 + j : ℕ) : ℝ)) * (2 * (2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right h22 (by positivity)
      _ = 4 * (((21 + j : ℕ) : ℝ) * (2 : ℝ) ^ j) := by ring
      _ ≤ 4 * (21 * (8 : ℝ) ^ j) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ 8 * (21 * (8 : ℝ) ^ j) := by
          have : (0 : ℝ) ≤ 21 * (8 : ℝ) ^ j := by positivity
          linarith
      _ = 21 * (8 : ℝ) ^ (j + 1) := by rw [pow_succ']; ring

private lemma asymptotic_class_number_gt_two_pow {N C : ℕ}
    (hN : 75 * 10 ^ 18 < N) (hsf : Squarefree N) (hmod : N % 4 = 2)
    (hbound : (433 : ℝ) / 100000 *
      (Real.sqrt ((4 * N : ℕ) : ℝ) / Real.log ((4 * N : ℕ) : ℝ)) < (C : ℝ)) :
    2 ^ (N.primeFactors.card - 1) < C := by
  set ℓ := N.primeFactors.card - 1
  by_cases hℓ20 : ℓ ≤ 20
  · set q0 : ℝ := ((3 * 10 ^ 20 : ℕ) : ℝ)
    have hq0_le : q0 ≤ ((4 * N : ℕ) : ℝ) := by
      dsimp only [q0]
      exact_mod_cast (show 3 * 10 ^ 20 ≤ 4 * N by omega)
    have hmono := sqrt_div_log_mono (by norm_num [q0] : (8 : ℝ) ≤ q0) hq0_le
    have hlog_q0 : Real.log q0 < 48 := by
      simpa using log_lt_of_lt_pow (by positivity) (by norm_num [q0] : q0 < (2718 / 1000 : ℝ) ^ 48)
    have hlog_q0_pos : 0 < Real.log q0 := by
      apply Real.log_pos; norm_num [q0]
    have hsqrt_q0 : (1732 * 10 ^ 7 : ℝ) ≤ Real.sqrt q0 :=
      Real.le_sqrt_of_sq_le (by norm_num [q0])
    have hval1 : (1732 * 10 ^ 7 : ℝ) / 48 < Real.sqrt q0 / Real.log q0 := by
      calc (1732 * 10 ^ 7 : ℝ) / 48
          < (1732 * 10 ^ 7 : ℝ) / Real.log q0 :=
            div_lt_div_of_pos_left (by norm_num) hlog_q0_pos hlog_q0
        _ ≤ Real.sqrt q0 / Real.log q0 :=
            div_le_div_of_nonneg_right hsqrt_q0 hlog_q0_pos.le
    have hpow_le : (2 ^ ℓ : ℕ) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hℓ20
    have hpow_r : ((2 ^ ℓ : ℕ) : ℝ) ≤ (2 ^ 20 : ℝ) := by exact_mod_cast hpow_le
    have hC_gt : ((2 ^ ℓ : ℕ) : ℝ) < (C : ℝ) := by
      calc ((2 ^ ℓ : ℕ) : ℝ) ≤ (2 ^ 20 : ℝ) := hpow_r
        _ < (433 : ℝ) / 100000 * ((1732 * 10 ^ 7 : ℝ) / 48) := by norm_num
        _ < (433 : ℝ) / 100000 * (Real.sqrt q0 / Real.log q0) := by linarith
        _ ≤ (433 : ℝ) / 100000 *
              (Real.sqrt ((4 * N : ℕ) : ℝ) / Real.log ((4 * N : ℕ) : ℝ)) := by linarith
        _ < (C : ℝ) := hbound
    exact_mod_cast hC_gt
  · push Not at hℓ20
    have hℓ21 : 21 ≤ ℓ := by omega
    set j := ℓ - 21
    have hℓ_eq : ℓ = 21 + j := by omega
    have hexp_eq : N.primeFactors.card - 20 = 2 + j := by omega
    have hprim := odd_primes_primorial_bound hsf hmod hℓ21
    rw [hexp_eq] at hprim
    set Q_nat : ℕ := 8 * 278970415063349480483707695 * 73 ^ (2 + j)
    have hQ_ge8 : (8 : ℝ) ≤ (Q_nat : ℝ) := by
      have : 8 ≤ Q_nat := by
        have hpos : 1 ≤ 278970415063349480483707695 * 73 ^ (2 + j) :=
          Nat.mul_pos (by norm_num) (Nat.pow_pos (by norm_num))
        calc 8 = 8 * 1 := by ring
          _ ≤ 8 * (278970415063349480483707695 * 73 ^ (2 + j)) := Nat.mul_le_mul_left 8 hpos
          _ = Q_nat := by dsimp only [Q_nat]; ring
      exact_mod_cast this
    have hQ_le : (Q_nat : ℝ) ≤ ((4 * N : ℕ) : ℝ) := by exact_mod_cast hprim
    have hmono := sqrt_div_log_mono hQ_ge8 hQ_le
    have hQ_lt_pow : (Q_nat : ℝ) < (2718 / 1000 : ℝ) ^ (64 + 5 * (2 + j)) := by
      have h1 : (8 * 278970415063349480483707695 : ℝ) < (2718 / 1000 : ℝ) ^ 64 := by norm_num
      have h2 : (73 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 5 := by norm_num
      have h2p : (73 : ℝ) ^ (2 + j) ≤ ((2718 / 1000 : ℝ) ^ 5) ^ (2 + j) :=
        pow_le_pow_left₀ (by norm_num) h2 (2 + j)
      rw [← pow_mul] at h2p
      have hQ_cast : (Q_nat : ℝ) = (8 * 278970415063349480483707695 : ℝ) * (73 : ℝ) ^ (2 + j) := by
        dsimp only [Q_nat]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
        norm_num
      rw [hQ_cast]
      calc (8 * 278970415063349480483707695 : ℝ) * (73 : ℝ) ^ (2 + j)
          ≤ (8 * 278970415063349480483707695 : ℝ) * (2718 / 1000 : ℝ) ^ (5 * (2 + j)) :=
            mul_le_mul_of_nonneg_left h2p (by norm_num)
        _ < (2718 / 1000 : ℝ) ^ 64 * (2718 / 1000 : ℝ) ^ (5 * (2 + j)) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
        _ = (2718 / 1000 : ℝ) ^ (64 + 5 * (2 + j)) := (pow_add _ _ _).symm
    have hlog_Q : Real.log (Q_nat : ℝ) < ((5 * (21 + j) : ℕ) : ℝ) := by
      have hlt := log_lt_of_lt_pow (by linarith) hQ_lt_pow
      have hle_k : ((64 + 5 * (2 + j) : ℕ) : ℝ) ≤ ((5 * (21 + j) : ℕ) : ℝ) := by
        exact_mod_cast (show 64 + 5 * (2 + j) ≤ 5 * (21 + j) by omega)
      linarith
    have hlog_Q_pos : 0 < Real.log (Q_nat : ℝ) :=
      Real.log_pos (by linarith)
    have hsqrt_Q : (47 * 10 ^ 12 : ℝ) * (8 : ℝ) ^ (2 + j) ≤ Real.sqrt (Q_nat : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have h1 : (47 * 10 ^ 12 : ℕ) ^ 2 ≤ 8 * 278970415063349480483707695 := by norm_num
      have h2 : (8 ^ (2 + j)) ^ 2 ≤ 73 ^ (2 + j) := by
        calc (8 ^ (2 + j)) ^ 2 = 8 ^ ((2 + j) * 2) := (pow_mul 8 (2 + j) 2).symm
          _ = 8 ^ (2 * (2 + j)) := by rw [mul_comm]
          _ = (8 ^ 2) ^ (2 + j) := pow_mul 8 2 (2 + j)
          _ ≤ 73 ^ (2 + j) := Nat.pow_le_pow_left (by norm_num) (2 + j)
      have hmul := Nat.mul_le_mul h1 h2
      have hsq_nat : ((47 * 10 ^ 12) * 8 ^ (2 + j)) ^ 2 ≤ Q_nat := by
        calc ((47 * 10 ^ 12) * 8 ^ (2 + j)) ^ 2
            = (47 * 10 ^ 12) ^ 2 * (8 ^ (2 + j)) ^ 2 := by ring
          _ ≤ Q_nat := hmul
      have hsq_r : (((47 * 10 ^ 12) * 8 ^ (2 + j) : ℕ) : ℝ) ^ 2 ≤ (Q_nat : ℝ) := by
        exact_mod_cast hsq_nat
      calc ((47 * 10 ^ 12 : ℝ) * (8 : ℝ) ^ (2 + j)) ^ 2
          = (((47 * 10 ^ 12) * 8 ^ (2 + j) : ℕ) : ℝ) ^ 2 := by push_cast; ring
        _ ≤ (Q_nat : ℝ) := hsq_r
    have hj_bound := linear_two_pow_le_eight_pow j
    have hdenom_pos : (0 : ℝ) < 5 * ((21 + j : ℕ) : ℝ) := by positivity
    have hmain_ineq : ((2 ^ (21 + j) : ℕ) : ℝ) <
        (433 : ℝ) / 100000 * (((47 * 10 ^ 12 : ℝ) * (8 : ℝ) ^ (2 + j)) / (5 * ((21 + j : ℕ) : ℝ))) := by
      have hmul_ineq : ((2 ^ (21 + j) : ℕ) : ℝ) * (5 * ((21 + j : ℕ) : ℝ)) <
          (433 : ℝ) / 100000 * ((47 * 10 ^ 12 : ℝ) * (8 : ℝ) ^ (2 + j)) := by
        have hpow2 : ((2 ^ (21 + j) : ℕ) : ℝ) = (2 ^ 21 : ℝ) * (2 : ℝ) ^ j := by
          push_cast; rw [pow_add]
        have hpow8 : (8 : ℝ) ^ (2 + j) = 64 * (8 : ℝ) ^ j := by
          rw [pow_add]; norm_num
        rw [hpow2, hpow8]
        have h8_pos : (0 : ℝ) < (8 : ℝ) ^ j := by positivity
        calc ((2 ^ 21 : ℝ) * (2 : ℝ) ^ j) * (5 * ((21 + j : ℕ) : ℝ))
            = (5 * (2 ^ 21 : ℝ)) * (((21 + j : ℕ) : ℝ) * (2 : ℝ) ^ j) := by ring
          _ ≤ (5 * (2 ^ 21 : ℝ)) * (21 * (8 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_left hj_bound (by norm_num)
          _ = (5 * 21 * (2 ^ 21 : ℝ)) * (8 : ℝ) ^ j := by ring
          _ < ((433 : ℝ) / 100000 * (47 * 10 ^ 12 * 64)) * (8 : ℝ) ^ j :=
              mul_lt_mul_of_pos_right (by norm_num) h8_pos
          _ = (433 : ℝ) / 100000 * ((47 * 10 ^ 12 : ℝ) * (64 * (8 : ℝ) ^ j)) := by ring
      have : (433 : ℝ) / 100000 * (((47 * 10 ^ 12 : ℝ) * (8 : ℝ) ^ (2 + j)) / (5 * ((21 + j : ℕ) : ℝ))) =
          ((433 : ℝ) / 100000 * ((47 * 10 ^ 12 : ℝ) * (8 : ℝ) ^ (2 + j))) / (5 * ((21 + j : ℕ) : ℝ)) := by ring
      rw [this, lt_div_iff₀ hdenom_pos]
      exact hmul_ineq
    have hlog_Q' : Real.log (Q_nat : ℝ) < 5 * ((21 + j : ℕ) : ℝ) := by
      simpa [Nat.cast_mul] using hlog_Q
    have hval_Q : ((47 * 10 ^ 12 : ℝ) * (8 : ℝ) ^ (2 + j)) / (5 * ((21 + j : ℕ) : ℝ)) <
        Real.sqrt (Q_nat : ℝ) / Real.log (Q_nat : ℝ) := by
      calc ((47 * 10 ^ 12 : ℝ) * (8 : ℝ) ^ (2 + j)) / (5 * ((21 + j : ℕ) : ℝ))
          < ((47 * 10 ^ 12 : ℝ) * (8 : ℝ) ^ (2 + j)) / Real.log (Q_nat : ℝ) :=
            div_lt_div_of_pos_left (by positivity) hlog_Q_pos hlog_Q'
        _ ≤ Real.sqrt (Q_nat : ℝ) / Real.log (Q_nat : ℝ) :=
            div_le_div_of_nonneg_right hsqrt_Q hlog_Q_pos.le
    have hC_gt : ((2 ^ ℓ : ℕ) : ℝ) < (C : ℝ) := by
      rw [hℓ_eq]
      calc ((2 ^ (21 + j) : ℕ) : ℝ)
          < (433 : ℝ) / 100000 * (((47 * 10 ^ 12 : ℝ) * (8 : ℝ) ^ (2 + j)) / (5 * ((21 + j : ℕ) : ℝ))) := hmain_ineq
        _ < (433 : ℝ) / 100000 * (Real.sqrt (Q_nat : ℝ) / Real.log (Q_nat : ℝ)) := by linarith
        _ ≤ (433 : ℝ) / 100000 *
              (Real.sqrt ((4 * N : ℕ) : ℝ) / Real.log ((4 * N : ℕ) : ℝ)) := by linarith
        _ < (C : ℝ) := hbound
    exact_mod_cast hC_gt

-- ============================================================================
-- Reduction Hypotheses & Main Assembly
-- ============================================================================

/-- Computational class-group tabulation on `(200000, 75 * 10^18]`
(Mosunov–Jacobson 2016; Elsenhans–Klüners–Nicolae 2020, *Acta Arith.* 193):
every squarefree `N ≡ 2 (mod 4)` in `(200000, 7.5 * 10^19]` has more than `2^(ω(N)-1)`
Gauss-reduced binary quadratic forms of discriminant `-4N`. -/
def H1 : Prop :=
  ∀ N : ℕ, 200000 < N → N ≤ 75 * 10 ^ 18 → N % 4 = 2 → Squarefree N →
    2 ^ (N.primeFactors.card - 1) <
      ((Finset.Icc 1 N ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun p =>
        -(p.1 : ℤ) < 2 * p.2 ∧ 2 * p.2 ≤ (p.1 : ℤ) ∧
          (p.1 : ℤ) ∣ (N : ℤ) + p.2 ^ 2 ∧ (p.1 : ℤ) ^ 2 ≤ (N : ℤ) + p.2 ^ 2 ∧
          ((p.1 : ℤ) ^ 2 = (N : ℤ) + p.2 ^ 2 → 0 ≤ p.2)).card

/-- Explicit Hecke theorem and Dirichlet class-number lower bound
(Liang `hexagon:2611.00500v1`, Proposition 7 & Theorem 4): if `L(s, χ_{-4N})` has no real zero
in `[1 - 56 / (10000 * log(4N)), 1)`, then `#Red(N) > (433 / 100000) * √(4N) / log(4N)`. -/
def H2 : Prop :=
  ∀ N : ℕ, 75 * 10 ^ 18 < N → N % 4 = 2 → Squarefree N →
    ∀ [NeZero (4 * N)], ∀ χ : DirichletCharacter ℂ (4 * N),
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = -1 →
      (∀ n : ℕ, χ (n : ZMod (4 * N)) =
        if n % 2 = 1 then (jacobiSym (-(N : ℤ)) n : ℂ) else 0) →
      (∀ s : ℝ, 1 - (56 : ℝ) / (10000 * Real.log ((4 * N : ℕ) : ℝ)) ≤ s →
        s < 1 → χ.LFunction (s : ℂ) ≠ 0) →
      (433 : ℝ) / 100000 *
        (Real.sqrt ((4 * N : ℕ) : ℝ) / Real.log ((4 * N : ℕ) : ℝ)) <
        (((Finset.Icc 1 N ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter fun p =>
          -(p.1 : ℤ) < 2 * p.2 ∧ 2 * p.2 ≤ (p.1 : ℤ) ∧
            (p.1 : ℤ) ∣ (N : ℤ) + p.2 ^ 2 ∧ (p.1 : ℤ) ^ 2 ≤ (N : ℤ) + p.2 ^ 2 ∧
            ((p.1 : ℤ) ^ 2 = (N : ℤ) + p.2 ^ 2 → 0 ≤ p.2)).card : ℝ)

/-- Uniform logarithmic real zero-free interval `[1 - 56 / (10000 * log(4N)), 1)` for the
primitive odd quadratic Dirichlet `L`-function `L(s, χ_{-4N})` for `N > 7.5 * 10^19`
(OpenAI 2026; Ben Green 2026; Liang `hexagon:2611.00500v1`, Proposition 8). -/
def H3 : Prop :=
  ∀ N : ℕ, 75 * 10 ^ 18 < N → N % 4 = 2 → Squarefree N →
    ∀ [NeZero (4 * N)], ∀ χ : DirichletCharacter ℂ (4 * N),
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = -1 →
      (∀ a : ZMod (4 * N), (χ a).im = 0) →
      (∀ n : ℕ, χ (n : ZMod (4 * N)) =
        if n % 2 = 1 then (jacobiSym (-(N : ℤ)) n : ℂ) else 0) →
      ∀ s : ℝ, 1 - (56 : ℝ) / (10000 * Real.log ((4 * N : ℕ) : ℝ)) ≤ s →
        s < 1 → χ.LFunction (s : ℂ) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a025064_R1.H2 := by
  intro h₁ h₂ h₃ m hm heven
  have hrep_sf : ∀ {N : ℕ}, 462 < N → N % 4 = 2 → Squarefree N → Representable N := by
    intro N hN hmod hsf
    by_cases hle200k : N ≤ 200000
    · exact rep_2mod4_le_200000 hN hle200k hmod
    · push Not at hle200k
      rw [representable_iff_card_gt_pow hsf hmod]
      by_cases hle75 : N ≤ 75 * 10 ^ 18
      · exact h₁ N hle200k hle75 hmod hsf
      · push Not at hle75
        have : NeZero (4 * N) := ⟨by omega⟩
        obtain ⟨χ, hprim, hne1, hneg1, him, hnat⟩ := exists_primitive_kronecker_char hsf hmod
        have hzf := h₃ N hle75 hmod hsf χ hprim hne1 hneg1 him hnat
        have hbd := h₂ N hle75 hmod hsf χ hprim hne1 hneg1 hnat hzf
        exact asymptotic_class_number_gt_two_pow hle75 hsf hmod hbd
  by_contra hnr
  rcases even_nonrep_classify m hm heven hnr with ⟨hmod, hsf⟩ | ⟨q, rfl, hq462, hqmod, hqsf⟩
  · exact hnr (hrep_sf (by omega) hmod hsf)
  · exact hnr (rep_mul_four (hrep_sf hq462 hqmod hqsf))

end OMA.R_oeis_a025064_R1_H2_R4
