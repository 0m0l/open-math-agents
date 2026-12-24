import OMAReductions.R_is_there_a_number_that_is_a_palindrome_in_four_consecutive_n_p_0119_R1

-- Credit: @GusEllerm

namespace PalindromeFourBasesR1H1

open OMA.S_is_there_a_number_that_is_a_palindrome_in_four_consecutive_n_p_0119
open OMA.R_is_there_a_number_that_is_a_palindrome_in_four_consecutive_n_p_0119_R1

private lemma dig4 (M n : ℕ) (hM : 2 ≤ M) (h1 : M ^ 3 ≤ n) (h2 : n < M ^ 4) :
    Nat.digits M n = [n % M, n / M % M, n / M / M % M, n / M / M / M] := by
  have hpos : 0 < n := lt_of_lt_of_le (by positivity) h1
  rw [Nat.digits_def' (by omega) hpos]
  have hq1 : M * M ≤ n / M := (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
  have hq2 : n / M < M * M * M := (Nat.div_lt_iff_lt_mul (by omega)).2 (by nlinarith)
  rw [dig3 M (n / M) hM hq1 hq2]

private lemma pal4_dvd (M n : ℕ) (hM : 2 ≤ M) (h : IsNontrivialPalindrome M n)
    (h1 : M ^ 3 ≤ n) (h2 : n < M ^ 4) : M + 1 ∣ n := by
  have hr := h.2
  rw [dig4 M n hM h1 h2] at hr
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq, and_true] at hr
  obtain ⟨h03, h12, -, -⟩ := hr
  have e1 := Nat.div_add_mod n M
  have e2 := Nat.div_add_mod (n / M) M
  have e3 := Nat.div_add_mod (n / M / M) M
  set d3 := n / M / M / M
  set d2 := n / M / M % M
  have hn : n = d3 * (M ^ 3 + 1) + d2 * (M ^ 2 + M) := by
    have hq1 : n / M = d3 * M ^ 2 + d2 * M + d2 := by
      have : n / M / M = d3 * M + d2 := by linarith
      rw [← h12] at e2
      nlinarith
    rw [← h03] at e1
    nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  refine ⟨d3 * (m ^ 2 + m + 1) + d2 * (m + 1), ?_⟩
  rw [hn]
  ring

private lemma rep3_bounds (M n : ℕ) (hM : 2 ≤ M) (h : IsNontrivialPalindrome M n)
    (h1 : M ^ 2 ≤ n) (h2 : n < M ^ 3) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < M ∧ y < M ∧ n = x * M ^ 2 + y * M + x := by
  obtain ⟨x, y, hy, hn⟩ := rep3 M n hM h (by nlinarith) (by nlinarith)
  have hx1 : 1 ≤ x := by
    by_contra h0
    have : x = 0 := by omega
    subst this
    nlinarith
  have hxM : x < M := by
    by_contra hge
    have : M ≤ x := by omega
    have := Nat.mul_le_mul_right (M * M) this
    nlinarith
  exact ⟨x, y, hx1, hxM, hy, by linarith⟩

private lemma not_pal3_of_dvd (M n : ℕ) (hM : 2 ≤ M) (h : IsNontrivialPalindrome M n)
    (h1 : M ^ 2 ≤ n) (h2 : n < M ^ 3) (hdvd : M ∣ n) : False := by
  obtain ⟨x, y, hx1, hxM, -, hn⟩ := rep3_bounds M n hM h h1 h2
  have hmod : n % M = x := by
    rw [hn, show x * M ^ 2 + y * M + x = x + M * (x * M + y) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxM]
  have h0 : n % M = 0 := Nat.mod_eq_zero_of_dvd hdvd
  omega

private lemma rigidity (M x y u v : ℕ) (hM : 3 ≤ M)
    (hx1 : 1 ≤ x) (hxM : x ≤ M) (hyM : y ≤ M)
    (hu1 : 1 ≤ u) (huM : u < M) (hvM : v < M)
    (heq : x * (M + 1) ^ 2 + y * (M + 1) + x = u * M ^ 2 + v * M + u) :
    (u = x + 1 ∧ v = x + 2 ∧ y + x = M + 1) ∨
    (x + 3 = M ∧ y = 5 ∧ u + 1 = M ∧ v = 0) := by
  have hexp : x * M ^ 2 + (2 * x + y) * M + (2 * x + y) = u * M ^ 2 + v * M + u := by
    linarith
  have hmod : (2 * x + y) % M = u := by
    have h1 : (x * M ^ 2 + (2 * x + y) * M + (2 * x + y)) % M = (2 * x + y) % M := by
      rw [show x * M ^ 2 + (2 * x + y) * M + (2 * x + y) =
        (2 * x + y) + M * (x * M + (2 * x + y)) by ring, Nat.add_mul_mod_self_left]
    have h2 : (u * M ^ 2 + v * M + u) % M = u := by
      rw [show u * M ^ 2 + v * M + u = u + M * (u * M + v) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt huM]
    rw [← h1, hexp, h2]
  set k := (2 * x + y) / M
  have h2xy : 2 * x + y = k * M + u := by
    have hdm := Nat.div_add_mod (2 * x + y) M
    rw [hmod] at hdm
    change M * k + u = 2 * x + y at hdm
    linarith [Nat.mul_comm M k]
  have hk2 : k ≤ 2 := by
    by_contra hk3
    have : 3 ≤ k := by omega
    have := Nat.mul_le_mul_right M this
    nlinarith
  have hlin : (x + k) * M + (u + k) = u * M + v := by
    have hmul : ((x + k) * M + (u + k)) * M = (u * M + v) * M := by
      nlinarith
    exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
  have hcase : u = x + k ∨ u = x + k + 1 := by
    by_cases hlt : u < x + k
    · have := Nat.mul_le_mul_right M (show u + 1 ≤ x + k by omega)
      nlinarith
    · by_cases hgt : x + k + 2 ≤ u
      · have := Nat.mul_le_mul_right M hgt
        nlinarith
      · omega
  interval_cases k
  · rcases hcase with h | h <;> nlinarith
  · rcases hcase with h | h
    · left
      have hv : v = x + 2 := by nlinarith
      omega
    · right
      have hv : v + M = x + 3 := by nlinarith
      omega
  · rcases hcase with h | h <;> nlinarith

private def digitsAux (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % B) :: digitsAux B fuel (n / B)

private lemma digitsAux_eq_digits (B : ℕ) (hB : 2 ≤ B) :
    ∀ fuel n : ℕ, n < B ^ fuel → digitsAux B fuel n = Nat.digits B n
  | 0, n, hn => by
    have h0 : n = 0 := by simp at hn; omega
    subst h0
    simp [digitsAux]
  | fuel + 1, n, hn => by
    unfold digitsAux
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [if_neg h0, Nat.digits_def' (by omega) (Nat.pos_of_ne_zero h0)]
      congr 1
      apply digitsAux_eq_digits B hB fuel (n / B)
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using hn

private def isPalB (B n : ℕ) : Bool :=
  let d := digitsAux B 9 n
  decide (2 ≤ d.length) && decide (d.reverse = d)

private lemma small_b_check :
    ∀ b : Fin 5, ∀ x : Fin 7, ∀ y : Fin 7,
      2 ≤ b.val → 3 ≤ x.val → x.val < b.val + 3 → y.val < b.val + 3 →
      let n := x.val * (b.val + 3) ^ 2 + y.val * (b.val + 3) + x.val
      (isPalB b.val n && isPalB (b.val + 1) n && isPalB (b.val + 2) n) = false := by
  decide +kernel

end PalindromeFourBasesR1H1

theorem OMA.solution :
    OMA.R_is_there_a_number_that_is_a_palindrome_in_four_consecutive_n_p_0119_R1.H1 := by
  open PalindromeFourBasesR1H1 in
  intro n b hb hlo hhi hp
  have hp0 := hp 0 (by decide)
  have hp1 := hp 1 (by decide)
  have hp2 := hp 2 (by decide)
  have hp3 := hp 3 (by decide)
  simp only [Nat.add_zero] at hp0
  by_cases hb5 : b < 5
  · obtain ⟨x, y, hx1, hxB, hyB, hn3⟩ := rep3_bounds (b + 3) n (by omega) hp3 (by nlinarith) hhi
    have hx3 : 3 ≤ x := by
      by_contra hlt
      have : x ≤ 2 := by omega
      have := Nat.mul_le_mul_right ((b + 3) ^ 2) this
      nlinarith
    have hn512 : n < 512 := by
      have h1 : b + 3 ≤ 7 := by omega
      have h2 : (b + 3) ^ 3 ≤ 7 ^ 3 := Nat.pow_le_pow_left h1 3
      omega
    have toBool : ∀ B : ℕ, 2 ≤ B →
        OMA.S_is_there_a_number_that_is_a_palindrome_in_four_consecutive_n_p_0119.IsNontrivialPalindrome B n →
        isPalB B n = true := by
      intro B hB hpal
      have hltB9 : n < B ^ 9 := lt_of_lt_of_le hn512 (by
        have h29 : (2 : ℕ) ^ 9 = 512 := by decide
        rw [← h29]
        exact Nat.pow_le_pow_left hB 9)
      unfold isPalB
      rw [digitsAux_eq_digits B hB 9 n hltB9]
      simp [hpal.1, hpal.2]
    have hchk := small_b_check ⟨b, hb5⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ hb hx3 hxB hyB
    dsimp only at hchk
    rw [← hn3, toBool b hb hp0, toBool (b + 1) (by omega) hp1, toBool (b + 2) (by omega) hp2] at hchk
    simp at hchk
  · have hb5' : 5 ≤ b := by omega
    have hpow4 : (b + 3) ^ 3 < b ^ 4 := by
      have hb2 : 25 ≤ b ^ 2 := by nlinarith
      have hb3 : 5 * b ^ 2 ≤ b ^ 3 := by nlinarith
      have hb4 : 5 * b ^ 3 ≤ b ^ 4 := by nlinarith
      nlinarith
    have hlt2 : n < (b + 2) ^ 3 := by
      by_contra hge
      push Not at hge
      have h4 : n < (b + 2) ^ 4 := lt_trans hhi (lt_of_lt_of_le hpow4 (Nat.pow_le_pow_left (by omega) 4))
      have hdvd := pal4_dvd (b + 2) n (by omega) hp2 hge h4
      exact not_pal3_of_dvd (b + 3) n (by omega) hp3 (by nlinarith) hhi hdvd
    have hlt1 : n < (b + 1) ^ 3 := by
      by_contra hge
      push Not at hge
      have h4 : n < (b + 1) ^ 4 := lt_trans hhi (lt_of_lt_of_le hpow4 (Nat.pow_le_pow_left (by omega) 4))
      have hdvd := pal4_dvd (b + 1) n (by omega) hp1 hge h4
      exact not_pal3_of_dvd (b + 2) n (by omega) hp2 (by nlinarith) hlt2 hdvd
    have hlt0 : n < b ^ 3 := by
      by_contra hge
      push Not at hge
      have h4 : n < b ^ 4 := lt_trans hhi hpow4
      have hdvd := pal4_dvd b n (by omega) hp0 hge h4
      exact not_pal3_of_dvd (b + 1) n (by omega) hp1 (by nlinarith) hlt1 hdvd
    obtain ⟨x, y, hx1, hxB, hyB, hn3⟩ := rep3_bounds (b + 3) n (by omega) hp3 (by nlinarith) hhi
    obtain ⟨u, v, hu1, huC, hvC, hn2⟩ := rep3_bounds (b + 2) n (by omega) hp2 (by nlinarith) hlt2
    obtain ⟨p, q, hp1', hpD, hqD, hn1⟩ := rep3_bounds (b + 1) n (by omega) hp1 (by nlinarith) hlt1
    obtain ⟨r, s, hr1, hrE, hsE, hn0⟩ := rep3_bounds b n (by omega) hp0 (by nlinarith) hlt0
    have hBC := rigidity (b + 2) x y u v (by omega) hx1 (by omega) (by omega) hu1 huC hvC (by linarith)
    have hCD := rigidity (b + 1) u v p q (by omega) hu1 (by omega) (by omega) hp1' hpD hqD (by linarith)
    have hDE := rigidity b p q r s (by omega) hp1' (by omega) (by omega) hr1 hrE hsE (by linarith)
    rcases hBC with ⟨hux, hvx, -⟩ | ⟨-, -, huM, hv0⟩
    · rcases hCD with ⟨hpu, hqu, hvu⟩ | ⟨huM, hv5, -, -⟩
      · rcases hDE with ⟨-, -, hqp⟩ | ⟨hpM, hq5, -, -⟩ <;> omega
      · -- u = b - 2, v = 5, v = u + 1 => b = 6, so n = 5 * 64 + 5 * 8 + 5? Wait:
        -- Actually p = b, q = 0 => n = b * (b + 1)^2 + b > b^3! Contradiction with hlt0!
        have hb6 : b = 6 := by omega
        subst hb6
        have : u = 4 := by omega
        subst this
        subst hv5
        nlinarith
    · -- u = b + 1, v = 0 => n = (b + 1) * (b + 2)^2 + (b + 1) > (b + 1)^3! Contradiction with hlt1!
      have hu_eq : u = b + 1 := by omega
      subst hu_eq
      subst hv0
      nlinarith
