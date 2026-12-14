import OMAStatements.S_oeis_a265099
import Mathlib

namespace A265099

open OMA.S_oeis_a265099

theorem steps_one : steps 1 = 0 := by
  unfold steps
  exact Nat.sInf_eq_zero.mpr (Or.inl rfl)

theorem steps_succ (k : ℕ) (hk : k ≠ 1) (hr : ∃ s, collatzStep^[s] (collatzStep k) = 1) :
    steps k = steps (collatzStep k) + 1 := by
  unfold steps
  have hne : {t : ℕ | collatzStep^[t] (collatzStep k) = 1}.Nonempty := hr
  have hm : collatzStep^[sInf {t : ℕ | collatzStep^[t] (collatzStep k) = 1}] (collatzStep k) = 1 :=
    Nat.sInf_mem hne
  have hmin : ∀ j, collatzStep^[j] (collatzStep k) = 1 →
      sInf {t : ℕ | collatzStep^[t] (collatzStep k) = 1} ≤ j := fun j hj => Nat.sInf_le hj
  generalize sInf {t : ℕ | collatzStep^[t] (collatzStep k) = 1} = m at hm hmin ⊢
  have hmem : m + 1 ∈ {t : ℕ | collatzStep^[t] k = 1} := by
    show collatzStep^[m + 1] k = 1
    rw [Function.iterate_succ_apply]
    exact hm
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨m + 1, hmem⟩
    intro j hj
    cases j with
    | zero => exact absurd hj hk
    | succ j =>
      have hj' : collatzStep^[j] (collatzStep k) = 1 := by
        rw [← Function.iterate_succ_apply]
        exact hj
      have hle := hmin j hj'
      omega

theorem count_succ (p : ℕ → Bool) (n : ℕ) :
    ((List.range (n + 1)).filter p).length =
      (if p 0 then 1 else 0) + ((List.range n).filter (fun i => p (i + 1))).length := by
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  split_ifs <;> simp [Function.comp_def, add_comm]

theorem halvings_succ (k : ℕ) (hk : k ≠ 1) (hr : ∃ s, collatzStep^[s] (collatzStep k) = 1) :
    halvings k = (if k % 2 = 0 then 1 else 0) + halvings (collatzStep k) := by
  unfold halvings
  rw [steps_succ k hk hr, count_succ]
  by_cases h : k % 2 = 0 <;> simp [h, Function.iterate_succ_apply] <;> congr!

/-- k is positive, reaches 1, with h halvings and t triplings. -/
def P (k h t : ℕ) : Prop :=
  1 ≤ k ∧ (∃ s, collatzStep^[s] k = 1) ∧ steps k = h + t ∧ halvings k = h

theorem P_one : P 1 0 0 := by
  refine ⟨le_refl 1, ⟨0, rfl⟩, by simp [steps_one], ?_⟩
  simp [halvings, steps_one]

theorem P_double {k h t : ℕ} (hP : P k h t) : P (2 * k) (h + 1) t := by
  obtain ⟨hk, ⟨s, hs⟩, hst, hh⟩ := hP
  have hc : collatzStep (2 * k) = k := by
    simp [collatzStep]
  have hr : ∃ s, collatzStep^[s] (collatzStep (2 * k)) = 1 := ⟨s, by rw [hc]; exact hs⟩
  have hne : 2 * k ≠ 1 := by omega
  refine ⟨by omega, ⟨s + 1, by rw [Function.iterate_succ_apply, hc]; exact hs⟩, ?_, ?_⟩
  · rw [steps_succ _ hne hr, hc, hst]; omega
  · rw [halvings_succ _ hne hr, hc, hh]; simp; omega

theorem P_odd {x h t : ℕ} (hP : P (3 * x + 1) h t) (hodd : x % 2 = 1) (hx : x ≠ 1) :
    P x h (t + 1) := by
  obtain ⟨hk, ⟨s, hs⟩, hst, hh⟩ := hP
  have hc : collatzStep x = 3 * x + 1 := by
    simp [collatzStep, hodd]
  have hr : ∃ s, collatzStep^[s] (collatzStep x) = 1 := ⟨s, by rw [hc]; exact hs⟩
  refine ⟨by omega, ⟨s + 1, by rw [Function.iterate_succ_apply, hc]; exact hs⟩, ?_, ?_⟩
  · rw [steps_succ _ hx hr, hc, hst]; omega
  · rw [halvings_succ _ hx hr, hc, hh]; simp [hodd]

theorem P_pow {y h t : ℕ} (hP : P y h t) (a : ℕ) : P (2 ^ a * y) (h + a) t := by
  induction a with
  | zero => simpa using hP
  | succ a ih =>
    have h2 := P_double ih
    have e : 2 ^ (a + 1) * y = 2 * (2 ^ a * y) := by ring
    rw [e]
    exact h2

theorem P_val {k h t : ℕ} (hP : P k h t) : halvings k = h ∧ triplings k = t := by
  obtain ⟨_, _, hst, hh⟩ := hP
  refine ⟨hh, ?_⟩
  unfold triplings
  omega

end A265099

namespace A265099

theorem two_pow_mod3 (h : ℕ) : 2 ^ h % 3 = 1 ∨ 2 ^ h % 3 = 2 := by
  induction h with
  | zero => left; norm_num
  | succ h ih => rw [pow_succ]; omega

/-- 4^(3^m) = 1 + 3^(m+1) q with q = 1 mod 3. -/
theorem four_pow (m : ℕ) : ∃ q : ℕ, 4 ^ (3 ^ m) = 1 + 3 ^ (m + 1) * q ∧ q % 3 = 1 := by
  induction m with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ m ih =>
    obtain ⟨q, hq, hq3⟩ := ih
    refine ⟨q + 3 ^ (m + 1) * q ^ 2 + 3 ^ (2 * m + 1) * q ^ 3, ?_, ?_⟩
    · have h4 : 4 ^ 3 ^ (m + 1) = (4 ^ 3 ^ m) ^ 3 := by rw [pow_succ 3 m, pow_mul]
      rw [h4, hq]
      ring
    · have e : q + 3 ^ (m + 1) * q ^ 2 + 3 ^ (2 * m + 1) * q ^ 3
          = q + 3 * (3 ^ m * q ^ 2 + 3 ^ (2 * m) * q ^ 3) := by ring
      rw [e]
      omega

theorem lift_aux (A e c u q : ℤ) (hu : c - e = A * u) (hA : (3 : ℤ) ∣ A)
    (he : e % 3 = 1 ∨ e % 3 = 2) (hq : q % 3 = 1) :
    (3 * A ∣ c - e) ∨ (3 * A ∣ c - e * (1 + A * q)) ∨ (3 * A ∣ c - e * (1 + A * q) ^ 2) := by
  obtain ⟨A', rfl⟩ := hA
  obtain ⟨q', rfl⟩ : ∃ q', q = 3 * q' + 1 := ⟨q / 3, by omega⟩
  have key : (3 : ℤ) ∣ u ∨ (3 : ℤ) ∣ u - e - 3 * (e * q') ∨
      (3 : ℤ) ∣ u - 2 * e - 3 * (2 * (e * q') + A' * e * (3 * q' + 1) ^ 2) := by
    generalize e * q' = X
    generalize A' * e * (3 * q' + 1) ^ 2 = Y
    omega
  rcases key with ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩
  · left
    exact ⟨w, by linear_combination hu + 3 * A' * hw⟩
  · right; left
    exact ⟨w, by linear_combination hu + 3 * A' * hw⟩
  · right; right
    exact ⟨w, by linear_combination hu + 3 * A' * hw⟩

/-- 2 generates the units modulo every power of 3. -/
theorem two_pow_surj (t : ℕ) : ∀ c : ℕ, c % 3 ≠ 0 → ∃ h, 2 ^ h ≡ c [MOD 3 ^ (t + 1)] := by
  induction t with
  | zero =>
    intro c hc
    have h12 : c % 3 = 1 ∨ c % 3 = 2 := by omega
    rcases h12 with h1 | h2
    · exact ⟨0, by simp [Nat.ModEq, h1]⟩
    · exact ⟨1, by simp [Nat.ModEq, h2]⟩
  | succ t ih =>
    intro c hc
    obtain ⟨h, hh⟩ := ih c hc
    obtain ⟨q, hq, hq3⟩ := four_pow t
    have he := two_pow_mod3 h
    obtain ⟨u, hu⟩ := Nat.modEq_iff_dvd.mp hh
    push_cast at hu
    have hqz : (4 : ℤ) ^ (3 ^ t) = 1 + 3 ^ (t + 1) * (q : ℤ) := by exact_mod_cast hq
    have hA : (3 : ℤ) ∣ 3 ^ (t + 1) := dvd_pow_self 3 (by omega)
    have he' : ((2 : ℤ) ^ h) % 3 = 1 ∨ ((2 : ℤ) ^ h) % 3 = 2 := by
      rcases he with h1 | h1
      · left; exact_mod_cast h1
      · right; exact_mod_cast h1
    have hq' : (q : ℤ) % 3 = 1 := by exact_mod_cast hq3
    have e3 : (3 : ℤ) ^ (t + 1 + 1) = 3 * 3 ^ (t + 1) := by ring
    rcases lift_aux ((3 : ℤ) ^ (t + 1)) ((2 : ℤ) ^ h) (c : ℤ) u (q : ℤ) hu hA he' hq' with h0 | h1 | h2
    · refine ⟨h, ?_⟩
      rw [Nat.modEq_iff_dvd]
      push_cast
      rw [e3]
      exact h0
    · refine ⟨h + 2 * 3 ^ t, ?_⟩
      rw [Nat.modEq_iff_dvd]
      push_cast
      have e1 : (2 : ℤ) ^ (h + 2 * 3 ^ t) = 2 ^ h * (1 + 3 ^ (t + 1) * (q : ℤ)) := by
        rw [pow_add, pow_mul, ← hqz]; norm_num
      rw [e3, e1]
      exact h1
    · refine ⟨h + 2 * 3 ^ t * 2, ?_⟩
      rw [Nat.modEq_iff_dvd]
      push_cast
      have e1 : (2 : ℤ) ^ (h + 2 * 3 ^ t * 2) = 2 ^ h * (1 + 3 ^ (t + 1) * (q : ℤ)) ^ 2 := by
        rw [pow_add, pow_mul, pow_mul, ← hqz]; norm_num
      rw [e3, e1]
      exact h2

/-- Same, with the exponent as large as wanted. -/
theorem two_pow_surj_large (t c L : ℕ) (hc : c % 3 ≠ 0) :
    ∃ h, L ≤ h ∧ 2 ^ h ≡ c [MOD 3 ^ (t + 1)] := by
  obtain ⟨h, hh⟩ := two_pow_surj t c hc
  obtain ⟨q, hq, _⟩ := four_pow t
  refine ⟨h + 2 * 3 ^ t * L, ?_, ?_⟩
  · have hpos : 0 < 2 * 3 ^ t := by positivity
    have h1 : L ≤ 2 * 3 ^ t * L := Nat.le_mul_of_pos_left L hpos
    omega
  · have h1 : 4 ^ (3 ^ t) ≡ 1 [MOD 3 ^ (t + 1)] := by
      rw [hq]
      simp [Nat.ModEq]
    have h2 : 2 ^ (2 * 3 ^ t * L) ≡ 1 [MOD 3 ^ (t + 1)] := by
      have e : 2 ^ (2 * 3 ^ t * L) = (4 ^ (3 ^ t)) ^ L := by
        rw [pow_mul, pow_mul]; norm_num
      rw [e]
      simpa using h1.pow L
    have h3 := hh.mul h2
    rw [mul_one] at h3
    rw [pow_add 2 h]
    exact h3

end A265099

namespace A265099

open OMA.S_oeis_a265099

/-- Exponent pattern: b i = floor(log_2 (3^i)). -/
def b (i : ℕ) : ℕ := Nat.log 2 (3 ^ i)

/-- E i = sum over j = 1..i of 2^(b j) * 3^(i-j). -/
def E : ℕ → ℕ
  | 0 => 0
  | (i + 1) => 3 * E i + 2 ^ b (i + 1)

theorem b_le (i : ℕ) : 2 ^ b i ≤ 3 ^ i := Nat.pow_log_le_self 2 (by positivity)

theorem b_lt (i : ℕ) : 3 ^ i < 2 ^ (b i + 1) := Nat.lt_pow_succ_log_self (by norm_num) _

theorem b_zero : b 0 = 0 := by simp [b]

theorem b_strict (i : ℕ) : b i < b (i + 1) := by
  have h1 := b_le i
  have h2 : 2 ^ (b i + 1) ≤ 3 ^ (i + 1) := by
    rw [pow_succ, pow_succ]; omega
  exact (Nat.le_log_iff_pow_le (by norm_num) (by positivity)).mpr h2

theorem E_zero : E 0 = 0 := rfl

theorem E_succ (i : ℕ) : E (i + 1) = 3 * E i + 2 ^ b (i + 1) := rfl

theorem E_lower (i : ℕ) : i * 3 ^ i ≤ 2 * E i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := b_lt (i + 1)
    have e1 : 3 ^ (i + 1) = 3 * 3 ^ i := by ring
    have e2 : 2 ^ (b (i + 1) + 1) = 2 * 2 ^ b (i + 1) := by ring
    rw [e2, e1] at h1
    rw [E_succ, e1]
    nlinarith [ih, h1]

theorem E_mod3 (i : ℕ) : E (i + 1) % 3 ≠ 0 := by
  rw [E_succ]
  have := two_pow_mod3 (b (i + 1))
  omega

theorem greedy (n : ℕ) (hn : 1 ≤ n) :
    ∃ t, 3 ^ (t + 1) * n ≤ E (t + 1) ∧ E (t + 1) < 3 ^ (t + 1) * (n + 1) := by
  have hex : ∃ t, 3 ^ t * n ≤ E t := ⟨2 * n, by
    have := E_lower (2 * n)
    nlinarith⟩
  have ht : 3 ^ (Nat.find hex) * n ≤ E (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ¬ (3 ^ m * n ≤ E m) := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = t at ht hmin
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, E_zero] at ht
    have : n ≤ 0 := by simpa using ht
    omega
  obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := Nat.exists_eq_succ_of_ne_zero ht0
  subst hs
  refine ⟨s, ht, ?_⟩
  have h1 := hmin s (by omega)
  have h2 := b_le (s + 1)
  have e1 : 3 ^ (s + 1) = 3 * 3 ^ s := by ring
  rw [E_succ]
  rw [e1] at h2 ⊢
  have h1' : E s < 3 ^ s * n := not_le.mp h1
  nlinarith [h1', h2]

/-- Forward simulation: the first i triplings of k follow the pattern b. -/
theorem sim (i : ℕ) : ∀ k y h' t' : ℕ, P y h' t' → y % 2 = 0 → 4 < y →
    3 ^ i * k + E i = 2 ^ b i * y → P k (h' + b i) (t' + i) := by
  induction i with
  | zero =>
    intro k y h' t' hP _ _ heq
    have hk : k = y := by simpa [E_zero, b_zero] using heq
    rw [hk, b_zero]
    exact hP
  | succ i ih =>
    intro k y h' t' hP hy2 hy4 heq
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    have hbs := b_strict i
    obtain ⟨d, hd⟩ : ∃ d, b (i + 1) = b i + (d + 1) := ⟨b (i + 1) - b i - 1, by omega⟩
    have e3 : 3 ^ (i + 1) = 3 * 3 ^ i := by ring
    rw [E_succ, e3] at heq
    have h3 : 2 ^ b (i + 1) * y' = 3 * (3 ^ i * k + E i) := by nlinarith [heq]
    have hdvd : 3 ∣ y' := by
      have hc : Nat.Coprime 3 (2 ^ b (i + 1)) := Nat.Coprime.pow_right _ (by norm_num)
      exact hc.dvd_of_dvd_mul_left ⟨_, h3⟩
    obtain ⟨x, rfl⟩ := hdvd
    have hx2 : x % 2 = 1 := by omega
    have hx1 : x ≠ 1 := by omega
    have hx3 : 3 ≤ x := by omega
    have hPx : P x h' (t' + 1) := P_odd hP hx2 hx1
    have hPy := P_pow hPx (d + 1)
    have e4 : 2 ^ b (i + 1) = 2 ^ b i * 2 ^ (d + 1) := by rw [hd, pow_add]
    have heq' : 3 ^ i * k + E i = 2 ^ b i * (2 ^ (d + 1) * x) := by
      apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3)
      rw [← h3, e4]
      ring
    have e5 : 2 ^ (d + 1) * x = 2 * (2 ^ d * x) := by ring
    have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hmul : 1 * 3 ≤ 2 ^ d * x := Nat.mul_le_mul h2d hx3
    have hy2' : (2 ^ (d + 1) * x) % 2 = 0 := by rw [e5]; omega
    have hy4' : 4 < 2 ^ (d + 1) * x := by rw [e5]; omega
    have hfin := ih k (2 ^ (d + 1) * x) (h' + (d + 1)) (t' + 1) hPy hy2' hy4' heq'
    have e6 : h' + (d + 1) + b i = h' + b (i + 1) := by omega
    have e7 : t' + 1 + i = t' + (i + 1) := by omega
    rw [e6, e7] at hfin
    exact hfin

theorem key (t k h : ℕ) (hh : b t + 3 ≤ h) (heq : 3 ^ t * k + E t = 2 ^ h) : P k h t := by
  obtain ⟨m, hm⟩ : ∃ m, h = b t + (m + 3) := ⟨h - b t - 3, by omega⟩
  have hP : P (2 ^ (m + 3) * 1) (0 + (m + 3)) 0 := P_pow P_one (m + 3)
  have e1 : 2 ^ (m + 3) * 1 = 2 * (4 * 2 ^ m) := by ring
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h1 : (2 ^ (m + 3) * 1) % 2 = 0 := by rw [e1]; omega
  have h2 : 4 < 2 ^ (m + 3) * 1 := by rw [e1]; omega
  have h3 : 3 ^ t * k + E t = 2 ^ b t * (2 ^ (m + 3) * 1) := by
    rw [heq, hm, pow_add]; ring
  have hfin := sim t k (2 ^ (m + 3) * 1) (0 + (m + 3)) 0 hP h1 h2 h3
  have e2 : 0 + (m + 3) + b t = h := by omega
  have e3 : 0 + t = t := by omega
  rw [e2, e3] at hfin
  exact hfin

end A265099

open OMA.S_oeis_a265099 A265099 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265099.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, le_refl 1, ?_⟩
    obtain ⟨h1, h2⟩ := P_val P_one
    rw [h1, h2]
    norm_num
  · obtain ⟨s, hs1, hs2⟩ := greedy n hn
    have hc := E_mod3 s
    obtain ⟨h, hL, hmod⟩ := two_pow_surj_large s (E (s + 1)) (b (s + 1) + 3 + E (s + 1)) hc
    have hge : E (s + 1) ≤ 2 ^ h := by
      have hlt : h < 2 ^ h := Nat.lt_two_pow_self
      omega
    have hdvd : 3 ^ (s + 1) ∣ 2 ^ h - E (s + 1) := (Nat.modEq_iff_dvd' hge).mp hmod.symm
    obtain ⟨k, hk⟩ := hdvd
    have heq : 3 ^ (s + 1) * k + E (s + 1) = 2 ^ h := by omega
    have hP := key (s + 1) k h (by omega) heq
    obtain ⟨hP1, hP2⟩ := P_val hP
    refine ⟨k, hP.1, ?_⟩
    rw [hP1, hP2]
    have hdiv : 2 ^ h / 3 ^ (s + 1) = k + n := by
      apply Nat.div_eq_of_lt_le
      · nlinarith [hs1, heq]
      · nlinarith [hs2, heq]
    rw [hdiv]
    push_cast
    ring
