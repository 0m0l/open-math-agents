import OMAReductions.R_oeis_a282192_R1_H2_R1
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

private theorem isSqSemi_of_primes {q1 q2 : ℕ} (hq1 : q1.Prime) (hq2 : q2.Prime) (hlt : q1 < q2) :
    OMA.S_oeis_a282192.IsSquarefreeSemiprime (q1 * q2) := by
  have hcop : Nat.Coprime q1 q2 := hq1.coprime_iff_not_dvd.mpr (by
    intro hdvd
    have := Nat.le_of_dvd hq2.pos hdvd
    rcases hq2.eq_one_or_self_of_dvd q1 hdvd with h1 | hs
    · exact absurd h1 hq1.ne_one
    · omega)
  refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hq1.squarefree, hq2.squarefree⟩, ?_⟩
  have hperm : [q1, q2].Perm (q1 * q2).primeFactorsList :=
    Nat.primeFactorsList_unique (by simp) (by
      intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl <;> assumption)
  rw [← hperm.length_eq]; rfl

private def W : Array (ℕ × ℕ) := #[(2, 19), (3, 7), (2, 5), (3, 7), (2, 11), (5, 7), (2, 7), (3, 5), (2, 13), (3, 11), (2, 17), (5, 7), (2, 3), (3, 7), (2, 11), (3, 11), (2, 3), (5, 7), (2, 3), (3, 13), (2, 5), (3, 5), (2, 3), (5, 11), (2, 7), (3, 5), (2, 5), (3, 5), (2, 11), (7, 13), (2, 7), (3, 5), (2, 11), (3, 7), (2, 11), (5, 11), (2, 3), (3, 7), (2, 11), (3, 11), (2, 5), (5, 7), (2, 3), (3, 11), (2, 7), (3, 5), (2, 5), (5, 7), (2, 19), (3, 11), (2, 7), (3, 5), (2, 3), (7, 11), (2, 3), (3, 13), (2, 5), (3, 7), (2, 3), (7, 11), (2, 7), (3, 5), (2, 5), (3, 5), (2, 3), (5, 7), (2, 7), (3, 5), (2, 5), (3, 7), (2, 11), (5, 7), (2, 3), (3, 5), (2, 11), (3, 13), (2, 5), (5, 13), (2, 3), (3, 7), (2, 7), (3, 5), (2, 5), (5, 7), (2, 3), (3, 11), (2, 7), (3, 5), (2, 3), (7, 11), (2, 19), (3, 11), (2, 5), (3, 5), (2, 3), (5, 13), (2, 7), (3, 5), (2, 5), (3, 7), (2, 11), (5, 7), (2, 3), (3, 5), (2, 11), (3, 11), (2, 3), (5, 7), (2, 13), (3, 7), (2, 5), (3, 5), (2, 17), (5, 7), (2, 3), (3, 5), (2, 17), (3, 7), (2, 5), (11, 13), (2, 19), (3, 7), (2, 7), (3, 5), (2, 3), (7, 11), (2, 3), (3, 13), (2, 5), (3, 7), (2, 5), (5, 7), (2, 7), (3, 5), (2, 7), (3, 5), (2, 3), (5, 11), (2, 3), (3, 7), (2, 5), (3, 7), (2, 5), (5, 7), (2, 3), (3, 5), (2, 7), (3, 5), (2, 3), (7, 11)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 301
  let t := W.getD idx (0, 0)
  let q1 := t.1
  let q2 := t.2
  q1 < q2 && q1 * q2 ≤ n && isPrimeBool q1 && isPrimeBool q2 && isPrimeBool (n - q1 * q2)

private def checkAll : Bool := (List.range 150).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a282192_R1_H2_R1.H1 := by
  intro n hlo hhi _
  let idx := n - 301
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 301 = n by omega] at he
  set t := W.getD idx (0, 0)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hlt, hle⟩, hq1⟩, hq2⟩, hp⟩ := he
  exact ⟨n - t.1 * t.2, t.1 * t.2, isPrimeBool_sound _ hp,
    isSqSemi_of_primes (isPrimeBool_sound _ hq1) (isPrimeBool_sound _ hq2) hlt,
    (Nat.sub_add_cancel hle).symm⟩
