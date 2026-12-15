import OMAReductions.R_mo_194216_R1_H2_R1

-- Target from the merged reduction mo-194216.R1.H2.R1, Apache-2.0.
-- Each certificate either excludes p or supplies the required factorization.
namespace ResidualPrefix

private def Witness (p : ℕ) : Prop :=
  ∃ b u e : ℕ, b % 4 = 3 ∧ 0 < u ∧ 0 < e ∧ e < 2 * b * u ∧ e * (2 * b * u - e) ∣ p + b

private inductive Cert where
  | factor (d : ℕ)
  | square
  | triple (b u e : ℕ)

private def Cert.test (p : ℕ) : Cert → Bool
  | .factor d => 1 < d && d < p && p % d == 0
  | .square => p.sqrt * p.sqrt == p
  | .triple b u e => b % 4 == 3 && 0 < u && 0 < e && e < 2 * b * u &&
      (p + b) % (e * (2 * b * u - e)) == 0

private theorem Cert.sound (p : ℕ) (c : Cert) (hc : c.test p) : p.Prime → Witness p := by
  intro hp
  cases c with
  | factor d =>
    simp [Cert.test, Bool.and_assoc] at hc
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.2.2) with h | h <;> omega
  | square =>
    exact (hp.not_isSquare ⟨p.sqrt, (beq_iff_eq.mp hc).symm⟩).elim
  | triple b u e =>
    simp [Cert.test, Bool.and_assoc] at hc
    exact ⟨b, u, e, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, Nat.dvd_of_mod_eq_zero hc.2.2.2.2⟩

-- A square, a proper divisor, or an explicit triple covers each of the 4167 inputs.
private def certificates : List Cert := [
  .factor 5, .triple 7 1 4, .triple 3 1 1, .factor 7,
  .triple 11 1 1, .triple 15 1 2, .triple 23 1 4, .factor 11,
  .triple 3 2 1, .triple 23 1 2, .square, .triple 15 1 4,
  .triple 7 1 1, .factor 13, .triple 3 3 1, .factor 17,
  .triple 7 3 8, .triple 23 1 12, .triple 71 1 10, .triple 11 1 3,
  .factor 19, .triple 31 5 2, .triple 39 1 2, .triple 7 3 4,
  .triple 11 2 5, .triple 31 1 10, .triple 47 1 2, .triple 71 1 12,
  .factor 29, .triple 11 4 1, .triple 35 1 1, .triple 3 5 1,
  .triple 39 1 10, .factor 23, .triple 15 1 1, .triple 23 1 8,
  .triple 47 1 3, .triple 59 1 3, .triple 31 1 4, .triple 39 2 1,
  .triple 47 1 1, .triple 71 1 4, .triple 3 9 1, .triple 3 10 1,
  .triple 7 5 8, .triple 31 3 1, .triple 39 1 4, .triple 71 3 2,
  .factor 37, .triple 11 2 3, .triple 15 2 1, .triple 23 3 16,
  .triple 27 1 1, .triple 31 3 4, .triple 35 7 1, .triple 39 3 20,
  .triple 51 1 1, .triple 71 2 3, .triple 71 19 2, .triple 95 1 3,
  .triple 95 1 12, .triple 191 1 1, .factor 41, .factor 43,
  .factor 71, .factor 149, .factor 163, .triple 3 4 1,
  .triple 3 12 1, .triple 7 3 1, .triple 11 3 5, .triple 11 25 3,
  .triple 15 9 1, .triple 15 11 4, .triple 23 4 3]

private def hit (n : ℕ) := certificates.any (Cert.test (48 * n + 25))

-- Subdivide before checking so that the kernel reduces only short runs.
private def run (start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => hit (start + len) && run start len

private theorem fromRun {s l i : ℕ} (h : run s l) (hs : s ≤ i) (hl : i < s + l) :
    (48 * i + 25).Prime → Witness (48 * i + 25) := by
  induction l with
  | zero => omega
  | succ l ih =>
    obtain ⟨last, rest⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : i = s + l
    · subst i
      obtain ⟨c, _, hc⟩ := List.any_eq_true.mp last
      exact c.sound _ hc
    · exact ih rest (by omega)

private theorem allCovered (i : ℕ) (hi : i < 4167) : (48 * i + 25).Prime → Witness (48 * i + 25) := by
  by_cases h : i < 4160
  · have checked : (List.range 65).all (fun j ↦ run (64 * j) 64) = true := by decide +kernel
    have block := List.all_eq_true.mp checked (i / 64) (List.mem_range.mpr (by omega))
    exact fromRun block (by omega) (by omega)
  · exact @fromRun 4160 7 i (by decide) (by omega) hi

end ResidualPrefix

theorem OMA.solution : OMA.R_mo_194216_R1_H2_R1.H1 := by
  intro p hp hp4 hp48 hbound hq hd _
  have h2 : ¬ 2 ∣ (p + 3) / 4 := fun h ↦ hq 2 h rfl
  have h3 : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hsucc : ¬ 3 ∣ p + 1 := fun h ↦ hd 3 h rfl
  have h8 : p % 8 = 1 := by omega
  have hmod3 : p % 3 = 1 := by omega
  have r8 : p % 48 % 8 = 1 := (Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 48)).trans h8
  have r3 : p % 48 % 3 = 1 := (Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 48)).trans hmod3
  have hr : p % 48 = 25 := by
    have hrange := Nat.mod_lt p (by decide : 0 < 48)
    interval_cases p % 48 <;> omega
  have he : 48 * (p / 48) + 25 = p := by omega
  have h := ResidualPrefix.allCovered (p / 48) (by omega)
  rw [he] at h
  exact h hp
