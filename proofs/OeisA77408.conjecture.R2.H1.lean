import OMAReductions.R_OeisA77408_conjecture_R2
import Mathlib

open OeisA77408

theorem OMAH1.dsh (s X j : ℕ) (hs : s < 3) : (s + 3 * X) / 3 ^ (j + 1) % 3 = X / 3 ^ j % 3 := by
  have : (s + 3 * X) / 3 = X := by omega
  rw [pow_succ', ← Nat.div_div_eq_div_mul, this]

theorem OMAH1.dX (SM s n j : ℕ) (hj : j < n) : (SM + 3 ^ n * s) / 3 ^ j % 3 = SM / 3 ^ j % 3 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = j + 1 + t := ⟨n - j - 1, by omega⟩
  have h : 3 ^ (j + 1 + t) * s = 3 ^ j * (3 * (3 ^ t * s)) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by positivity)]
  omega

theorem dig_eq (S i : ℕ) : (Nat.digits 3 S).getD i 0 = S / 3 ^ i % 3 := by
  induction i generalizing S with
  | zero =>
    rcases Nat.eq_zero_or_pos S with rfl | h
    · simp
    · rw [Nat.digits_def' (by norm_num) h]; simp
  | succ i ih =>
    rcases Nat.eq_zero_or_pos S with rfl | h
    · simp
    · rw [Nat.digits_def' (by norm_num) h]
      simp only [List.getD_cons_succ]
      rw [ih, Nat.div_div_eq_div_mul, ← pow_succ']

theorem key : ∀ k : ℕ, ∀ L : List ℕ, L.length = k → (∀ x ∈ L, x < 3) →
    Nat.ofDigits 3 L + Nat.ofDigits 3 L.reverse < 3 ^ k →
    (∀ i < k, (Nat.ofDigits 3 L + Nat.ofDigits 3 L.reverse) / 3 ^ i % 3
        = (Nat.ofDigits 3 L + Nat.ofDigits 3 L.reverse) / 3 ^ (k - 1 - i) % 3) →
    ∀ i < k, L.getD i 0 + L.reverse.getD i 0 < 3 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro L hL hlt hS hpal
  match k, L, hL with
  | 0, L, hL => intro i hi; omega
  | 1, [a], hL =>
    intro i hi
    have : i = 0 := by omega
    subst this
    simp [Nat.ofDigits] at hS ⊢
    omega
  | 1, [], hL => simp at hL
  | 1, a :: b :: l, hL => simp at hL
  | n + 2, [], hL => simp at hL
  | n + 2, a :: L', hL =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
    rcases List.eq_nil_or_concat L' with h | ⟨M, b, hM⟩
    · subst h; simp at hL
    subst hM
    simp only [List.concat_eq_append] at *
    have hMl : M.length = n := by simpa using hL
    have ha : a < 3 := hlt a (by simp)
    have hb : b < 3 := hlt b (by simp)
    have hMlt : ∀ x ∈ M, x < 3 := fun x hx => hlt x (by simp [hx])
    have e1 : Nat.ofDigits 3 (a :: (M ++ [b])) = a + 3 * (Nat.ofDigits 3 M + 3 ^ n * b) := by
      rw [Nat.ofDigits_cons, Nat.ofDigits_append, hMl]; simp [Nat.ofDigits]
    have e2 : Nat.ofDigits 3 (a :: (M ++ [b])).reverse
        = b + 3 * (Nat.ofDigits 3 M.reverse + 3 ^ n * a) := by
      have : (a :: (M ++ [b])).reverse = b :: (M.reverse ++ [a]) := by simp
      rw [this, Nat.ofDigits_cons, Nat.ofDigits_append]; simp [Nat.ofDigits, hMl]
    set SM := Nat.ofDigits 3 M + Nat.ofDigits 3 M.reverse with hSM
    set Q := 3 ^ n with hQ
    have hQpos : 0 < Q := by positivity
    have hP : 3 ^ (n + 2) = 3 * (3 * Q) := by rw [hQ]; ring
    have hP1 : 3 ^ (n + 1) = 3 * Q := by rw [hQ]; ring
    have eS : Nat.ofDigits 3 (a :: (M ++ [b])) + Nat.ofDigits 3 (a :: (M ++ [b])).reverse
        = (a + b) + 3 * (SM + Q * (a + b)) := by rw [e1, e2, hSM]; ring
    rw [eS, hP] at hS
    rw [eS] at hpal
    set s := a + b with hs
    have hs2 : s ≤ 2 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    set X := SM + Q * s with hX
    have hXlt : X < 3 * Q := by omega
    have hdiv : X / Q = SM / Q + s := by rw [hX, Nat.add_mul_div_left _ _ hQpos]
    have hXQ : X / Q < 3 := by rw [Nat.div_lt_iff_lt_mul hQpos]; linarith
    have hp0 := hpal 0 (by omega)
    have hn1 : n + 2 - 1 - 0 = n + 1 := by omega
    rw [hn1] at hp0
    have hl : (s + 3 * X) / 3 ^ 0 % 3 = s := by simp; omega
    have hr : (s + 3 * X) / 3 ^ (n + 1) % 3 = X / Q % 3 := by
      have := OMAH1.dsh s X n (by omega); rwa [hQ]
    rw [hl, hr, hdiv, Nat.mod_eq_of_lt (by omega)] at hp0
    have hSMlt : SM < Q := by
      have : SM / Q = 0 := by omega
      exact (Nat.div_eq_zero_iff_lt hQpos).mp this
    have hsub := ih n (by omega) M hMl hMlt (by omega) (by
      intro j hj
      have h1 := hpal (j + 1) (by omega)
      have h2 : n + 2 - 1 - (j + 1) = (n - 1 - j) + 1 := by omega
      rw [h2] at h1
      rw [OMAH1.dsh s X j (by omega), OMAH1.dsh s X (n - 1 - j) (by omega)] at h1
      rw [hX, OMAH1.dX SM s n j hj, OMAH1.dX SM s n (n - 1 - j) (by omega)] at h1
      exact h1)
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp; omega
    by_cases hin : i = n + 1
    · subst hin; simp [hMl]; omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j < n := by omega
      have := hsub j hj
      have r1 : (a :: (M ++ [b])).getD (j + 1) 0 = M.getD j 0 := by
        simp [List.getElem?_append_left (by omega : j < M.length)]
      have r2 : (a :: (M ++ [b])).reverse.getD (j + 1) 0 = M.reverse.getD j 0 := by
        have : (a :: (M ++ [b])).reverse = b :: (M.reverse ++ [a]) := by simp
        rw [this]
        simp [List.getElem?_append_left (by simpa [hMl] using hj : j < M.reverse.length)]
      rw [r1, r2]; exact this

theorem H1_aux : ∀ m : ℕ, 0 < m → IsBasePalindrome 3 (m + revBase 3 m) →
    (Nat.digits 3 (m + revBase 3 m)).length = (Nat.digits 3 m).length →
    ∀ i < (Nat.digits 3 m).length,
      (Nat.digits 3 m).getD i 0 + (Nat.digits 3 m).reverse.getD i 0 < 3 := by
  intro m hm hpal hlen
  set S := m + revBase 3 m with hS
  set L := Nat.digits 3 m with hL
  have hSe : S = Nat.ofDigits 3 L + Nat.ofDigits 3 L.reverse := by
    rw [hS, hL, Nat.ofDigits_digits]; rfl
  have hSpos : 0 < S := by omega
  have hSlt : S < 3 ^ L.length := by
    have := Nat.lt_base_pow_length_digits (b := 3) (m := S) (by norm_num)
    rwa [hlen] at this
  have hD : Nat.digits 3 S = (Nat.digits 3 S).reverse := by
    have hpal' : S = Nat.ofDigits 3 (Nat.digits 3 S).reverse := hpal
    have hne : Nat.digits 3 S ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    have hall : ∀ x ∈ (Nat.digits 3 S).reverse, x < 3 := by
      intro x hx; rw [List.mem_reverse] at hx; exact Nat.digits_lt_base (by norm_num) hx
    rcases List.eq_nil_or_concat (Nat.digits 3 S).reverse with h | ⟨R', z, hR⟩
    · exact absurd (List.reverse_eq_nil_iff.mp h) hne
    simp only [List.concat_eq_append] at hR
    by_cases hz : z = 0
    · exfalso
      have h1 : S < 3 ^ R'.length := by
        rw [hpal', hR, Nat.ofDigits_append]
        simp [hz]
        apply Nat.ofDigits_lt_base_pow_length (by norm_num)
        intro x hx; apply hall; rw [hR]; simp [hx]
      have h2 := Nat.base_pow_length_digits_le 3 S (by norm_num) (by omega)
      have hlenR : R'.length + 1 = (Nat.digits 3 S).length := by
        have := congrArg List.length hR; simpa using this.symm
      rw [← hlenR, pow_succ] at h2
      omega
    · have := Nat.digits_ofDigits 3 (by norm_num) (Nat.digits 3 S).reverse hall (by
        intro h; have : (Nat.digits 3 S).reverse.getLast h = z := by simp [hR]
        rw [this]; exact hz)
      rw [← hpal'] at this
      exact this
  have hpd : ∀ i < L.length, S / 3 ^ i % 3 = S / 3 ^ (L.length - 1 - i) % 3 := by
    intro i hi
    rw [← dig_eq, ← dig_eq]
    have hlen' : (Nat.digits 3 S).length = L.length := hlen
    have e : (Nat.digits 3 S).getD i 0 = (Nat.digits 3 S).reverse.getD i 0 := congrArg (fun l => l.getD i 0) hD
    rw [e]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_reverse (by omega), hlen']
  intro i hi
  exact key L.length L rfl (fun x hx => Nat.digits_lt_base (by norm_num) hx)
    (by rw [← hSe]; exact hSlt) (by rw [← hSe]; exact hpd) i hi

theorem OMA.solution : OMA.R_OeisA77408_conjecture_R2.H1 := H1_aux
