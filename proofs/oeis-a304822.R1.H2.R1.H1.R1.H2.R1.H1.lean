import OMAReductions.R_oeis_a304822_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a304822_w125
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

private theorem isPrimeAux_complete (n d fuel : ℕ) (hd : 2 ≤ d) (hnd : d ≤ n) (hfuel : n < d + fuel)
    (hp : n.Prime) : isPrimeAux n d fuel = true := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    unfold isPrimeAux
    split_ifs with hgt hmod
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have hsq : d * d ≤ n := Nat.le_of_not_lt hgt
      have hlt : d < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · have hlt : d < n := by
        have hsq : d * d ≤ n := Nat.le_of_not_lt hgt
        nlinarith
      exact ih (d + 1) (by omega) (by omega) (by omega)

private theorem isPrimeBool_complete (n : ℕ) (hp : n.Prime) : isPrimeBool n = true := by
  unfold isPrimeBool
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have := isPrimeAux_complete n 2 (n + 1) (le_refl 2) hp.two_le (by omega) hp
  exact ⟨hp.two_le, this⟩

private def W : List ℕ := [4603, 0, 6917, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4651, 0, 0, 0, 0, 0, 0, 0, 2341, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4723, 0, 0, 0, 0, 0, 7121, 0, 0, 0, 0, 0, 19087, 0, 0, 0, 0, 0, 0, 0, 14411, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16981, 0, 0, 0, 19471, 0, 0, 0, 0, 0, 22013, 0, 0, 0, 0, 0, 12289, 0, 14771, 0, 0, 0, 0, 0, 2473, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22481, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12589, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5107, 0, 2557, 0, 0, 0, 12829, 0, 0, 0, 0, 0, 12889, 0, 25819, 0, 0, 0, 0, 0, 2593, 0, 0, 0, 13009, 0, 7817, 0, 0, 0, 5227, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23741, 0, 10567, 0, 0, 0, 0, 0, 15923, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5443, 0, 0, 0, 0, 0, 13669, 0, 0, 0, 0, 0, 8237, 0, 0, 0, 0, 0, 0, 0, 11047, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2797, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22543, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8537, 0, 0, 0, 17123, 0, 2857, 0, 0, 0, 8597, 0, 0, 0, 0, 0, 14389, 0, 0, 0, 0, 0, 0, 0, 8681, 0, 0, 0]
private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | q :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let p := lo + 1
      (!isPrimeBool p || (5 ≤ q && q < p ^ 2 && (q + 1) % p == 0 && isPrimeBool q)) && checkAll (lo + 1) l rest
private theorem checkAll_ok : checkAll 1150 300 W = true := by decide +kernel
private theorem checkAll_sound (lo len : ℕ) (w : List ℕ) (h : checkAll lo len w = true)
    (p : ℕ) (h1 : lo < p) (h2 : p ≤ lo + len) (hp : p.Prime) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p ^ 2 ∧ p ∣ q + 1 := by
  induction w generalizing lo len with
  | nil => simp [checkAll] at h; omega
  | cons q tl ih =>
    cases len with
    | zero => simp [checkAll] at h
    | succ l =>
      unfold checkAll at h; simp only [Bool.and_eq_true] at h
      obtain ⟨hhead, hrest⟩ := h
      by_cases he : p = lo + 1
      · subst he
        have hnp : isPrimeBool (lo + 1) = true := isPrimeBool_complete _ hp
        simp only [hnp, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhead
        obtain ⟨⟨⟨h5, hlt⟩, hmod⟩, hq⟩ := hhead
        exact ⟨q, isPrimeBool_sound _ hq, h5, hlt, Nat.dvd_of_mod_eq_zero hmod⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a304822_w125

theorem OMA.solution : OMA.R_oeis_a304822_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p h1 h2 hp
  exact OMA.P_oeis_a304822_w125.checkAll_sound 1150 300 _ OMA.P_oeis_a304822_w125.checkAll_ok p h1 h2 hp
