import OMAReductions.R_oeis_a282192_R1_H2_R1_H2_R1
import Mathlib

private def isPrimeAux (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) fuel

private def isPrimeBool (n : ℕ) : Bool :=
  2 ≤ n && isPrimeAux n 2 (n + 1)

private theorem isPrimeAux_sound (n d fuel : ℕ) (hd : 2 ≤ d) (hfuel : n ≤ d + fuel)
    (h : isPrimeAux n d fuel = true) :
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero => simp [isPrimeAux] at h
  | succ f ih =>
    unfold isPrimeAux at h
    split_ifs at h with hgt hmod
    · intro m hm hsq _; nlinarith
    · intro m hm hsq hdiv
      by_cases heq : m = d
      · subst heq
        have : n % m = 0 := Nat.mod_eq_zero_of_dvd hdiv
        exact hmod (beq_iff_eq.mpr this)
      · exact ih (d + 1) (by omega) (by omega) h m (by omega) hsq hdiv

private theorem isPrimeBool_sound (n : ℕ) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, haux⟩ := h
  have hgo := isPrimeAux_sound n 2 (n + 1) (le_refl 2) (by omega) haux
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun m hmlt hdiv => ?_⟩
  by_contra hne1
  have hm2 : 2 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hdiv; omega
    · omega
  by_cases hsq : m * m ≤ n
  · exact hgo m hm2 hsq hdiv
  · obtain ⟨q, hq⟩ := hdiv
    have hq2 : 2 ≤ q := by nlinarith
    have hqsq : q * q ≤ n := by nlinarith
    exact hgo q hq2 hqsq ⟨m, by linarith⟩

private theorem isSqfreeSemi_of_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    OMA.S_oeis_a282192.IsSquarefreeSemiprime (p * q) := by
  refine ⟨?_, ?_⟩
  · have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr (by omega)
    exact Nat.squarefree_mul hcop |>.mpr ⟨hp.squarefree, hq.squarefree⟩
  · have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
    rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
    rfl

private def ws1 : List (ℕ × ℕ) := [(2, 31), (3, 7), (2, 5), (3, 5), (2, 3), (2, 227), (2, 7), (3, 5), (2, 5), (2, 229), (2, 11), (5, 13), (2, 3), (3, 5), (2, 11), (3, 11), (2, 3), (2, 233), (2, 3), (3, 7), (2, 5), (3, 5), (2, 3), (3, 157), (2, 7), (3, 5), (2, 5), (3, 5), (2, 11), (2, 239), (2, 7), (3, 5), (2, 11), (2, 241), (2, 3), (5, 11), (2, 13), (3, 7), (2, 5), (3, 11), (2, 17), (3, 163), (2, 3), (3, 5), (2, 17), (3, 11), (2, 3), (5, 7), (2, 19), (3, 7), (2, 5), (3, 5), (2, 23), (2, 251), (2, 3), (3, 5), (2, 23), (3, 7), (2, 3), (5, 101), (2, 31), (3, 7), (2, 5), (3, 5), (2, 3), (2, 257), (2, 7), (3, 5), (2, 5), (3, 7), (2, 11), (3, 173), (2, 7), (3, 5), (2, 11), (3, 13), (2, 3), (2, 263), (2, 3), (3, 7), (2, 5), (3, 11), (2, 5), (5, 7), (2, 7), (3, 5), (2, 7), (3, 5), (2, 41), (2, 269), (2, 19), (3, 7), (2, 11), (2, 271), (2, 11), (3, 181), (2, 3), (3, 13), (2, 13), (3, 17), (2, 5), (5, 13), (2, 3), (3, 11), (2, 7), (2, 277), (2, 5), (5, 7), (2, 19), (3, 13), (2, 7), (3, 5), (2, 3), (2, 281), (2, 31), (3, 19), (2, 5), (2, 283), (2, 3), (5, 113), (2, 7), (3, 5), (2, 5), (3, 11), (2, 3), (3, 191), (2, 3), (3, 5), (2, 5), (3, 11), (2, 5), (3, 193), (2, 3), (3, 5), (2, 7), (3, 5), (2, 5), (2, 293), (2, 13), (3, 7), (2, 7), (3, 5), (2, 3), (3, 197), (2, 13), (3, 11), (2, 5), (3, 7), (2, 3), (3, 199)]
private def ws2 : List (ℕ × ℕ) := [(2, 7), (3, 5), (2, 5), (3, 11), (2, 3), (5, 7), (2, 3), (3, 5), (2, 5), (3, 11), (2, 5), (5, 7), (2, 3), (3, 5), (2, 7), (2, 307), (2, 5), (5, 11), (2, 3), (3, 7), (2, 7), (3, 5), (2, 3), (2, 311), (2, 3), (3, 11), (2, 5), (2, 313), (2, 5), (7, 89), (2, 7), (3, 5), (2, 7), (3, 5), (2, 11), (2, 317), (2, 3), (3, 7), (2, 11), (3, 7), (2, 5), (5, 7), (2, 13), (3, 17), (2, 7), (3, 5), (2, 3), (5, 7), (2, 3), (3, 11), (2, 5), (3, 7), (2, 3), (5, 7), (2, 7), (3, 5), (2, 5), (3, 5), (2, 3), (5, 131), (2, 7), (3, 5), (2, 5), (2, 331), (2, 3), (5, 7), (2, 3), (3, 5), (2, 5), (3, 13), (2, 5), (3, 223), (2, 7), (3, 5), (2, 7), (2, 337), (2, 17), (5, 7), (2, 3), (3, 7), (2, 11), (3, 7), (2, 3), (3, 227), (2, 13), (3, 11), (2, 5), (3, 5), (2, 3), (3, 229), (2, 7), (3, 5), (2, 5), (3, 7), (2, 11), (2, 347), (2, 3), (3, 5), (2, 11), (2, 349), (2, 5), (3, 233), (2, 13), (3, 7), (2, 7), (3, 5), (2, 3), (2, 353), (2, 13), (3, 11), (2, 5), (3, 7), (2, 11), (5, 11), (2, 3), (3, 5), (2, 13), (3, 19), (2, 5), (2, 359), (2, 19), (3, 7), (2, 7), (3, 5), (2, 3), (3, 241), (2, 13), (3, 17), (2, 5), (3, 7), (2, 11), (5, 11), (2, 3), (3, 5), (2, 13), (2, 367), (2, 5), (5, 11), (2, 3), (3, 7), (2, 7), (3, 5), (2, 5), (5, 7), (2, 3), (3, 23), (2, 7), (2, 373), (2, 3), (5, 149)]

private def checkRow (n : ℕ) (pq : ℕ × ℕ) : Bool :=
  isPrimeBool pq.1 && isPrimeBool pq.2 && (pq.1 < pq.2) && (pq.1 * pq.2 < n) && isPrimeBool (n - pq.1 * pq.2)

private def checkAll (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 451 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 601 ws2 = true := by decide +kernel

private theorem checkAll_exists (l : List (ℕ × ℕ)) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : ∃ w, checkRow (s + i) w = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons x rest ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih (s + 1) j (by simpa using hi) h.2
      have hidx : s + 1 + j = s + (j + 1) := by omega
      exact ⟨w, by rwa [hidx] at hw⟩

theorem OMA.solution : OMA.R_oeis_a282192_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _
  by_cases hmid : n ≤ 600
  · let i := n - 451
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 451 i hi ws1_ok
    have hneq : 451 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨n - w.1 * w.2, w.1 * w.2, isPrimeBool_sound _ hck.2,
      isSqfreeSemi_of_primes _ _ (isPrimeBool_sound _ hck.1.1.1.1) (isPrimeBool_sound _ hck.1.1.1.2) hck.1.1.2,
      by omega⟩
  · let i := n - 601
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 601 i hi ws2_ok
    have hneq : 601 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨n - w.1 * w.2, w.1 * w.2, isPrimeBool_sound _ hck.2,
      isSqfreeSemi_of_primes _ _ (isPrimeBool_sound _ hck.1.1.1.1) (isPrimeBool_sound _ hck.1.1.1.2) hck.1.1.2,
      by omega⟩
