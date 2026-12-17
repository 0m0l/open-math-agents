import OMAReductions.R_oeis_a005479_R1_H2_R2

/-!
# `L (2 ^ a)` is composite for `5 ≤ a ≤ 9`

For each `a` a proper factor `p` of `L (2 ^ a)` is exhibited: 1087, 127, 119809, 34303, 21503.
The Lucas numbers are computed by the linear pair iteration `lucasPair`, proved equal to
`lucas`; the divisibility `p ∣ L (2 ^ a)` and `p < L (2 ^ a)` are then checked by the kernel.
-/

namespace OMA.Proof_oeis_a005479_R1_H2_R2_H1

open OMA.S_oeis_a005479

/-- `(L n, L (n + 1))` by iteration. -/
def lucasPair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n + 1 => ((lucasPair n).2, (lucasPair n).1 + (lucasPair n).2)

theorem lucasPair_eq (n : ℕ) : lucasPair n = (lucas n, lucas (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lucasPair, ih]
    rw [show lucas (n + 1 + 1) = lucas (n + 1) + lucas n from rfl]
    simp [Nat.add_comm]

theorem lucas_eq (n : ℕ) : lucas n = (lucasPair n).1 := by
  rw [lucasPair_eq]

/-- The factors, indexed by `a - 5`. -/
def fac : ℕ → ℕ
  | 0 => 1087
  | 1 => 127
  | 2 => 119809
  | 3 => 34303
  | _ => 21503

theorem check : ∀ i : Fin 5,
    (lucasPair (2 ^ (i.val + 5))).1 % fac i.val = 0 ∧ 1 < fac i.val ∧
      fac i.val < (lucasPair (2 ^ (i.val + 5))).1 := by
  decide +kernel

theorem result : OMA.R_oeis_a005479_R1_H2_R2.H1 := by
  intro a h5 h9 hp
  obtain ⟨hd, h1, hlt⟩ := check ⟨a - 5, by omega⟩
  have ha : a - 5 + 5 = a := by omega
  simp only [ha] at hd h1 hlt
  rw [← lucas_eq] at hd hlt
  have hdvd : fac (a - 5) ∣ lucas (2 ^ a) := Nat.dvd_of_mod_eq_zero hd
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega

end OMA.Proof_oeis_a005479_R1_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a005479_R1_H2_R2.H1 :=
  OMA.Proof_oeis_a005479_R1_H2_R2_H1.result
