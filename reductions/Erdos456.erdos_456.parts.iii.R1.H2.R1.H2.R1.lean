import OMAReductions.R_Erdos456_erdos_456_parts_iii_R1_H2_R1

namespace OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1_H2_R1

theorem admissible : (∀ p : ℕ, p.Prime → ∃ a : ℕ, ¬ p ∣ (a * (2 * a + 1) * (8 * a + 1))) := by
  intro p hp
  by_cases h : p = 3
  · subst p
    exact ⟨2, by decide⟩
  refine ⟨1, ?_⟩
  rw [show (1 * (2 * 1 + 1) * (8 * 1 + 1)) = 3^3 by decide]
  intro hd
  exact h (((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)

private lemma nonempty_sieve (h : (∀ p : ℕ, p.Prime → ∃ a : ℕ, ¬ p ∣ (a * (2 * a + 1) * (8 * a + 1))))
    (B : ℕ) : ∃ n : ℕ, (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ (n * (2 * n + 1) * (8 * n + 1))) := by
  classical
  choose a ha using fun p : ℕ => show ∃ x : ℕ, p.Prime → ¬ p ∣ (x * (2 * x + 1) * (8 * x + 1)) from by
    by_cases hp : p.Prime
    · obtain ⟨x,hx⟩ := h p hp
      exact ⟨x, fun _ => hx⟩
    exact ⟨0, fun hh => (hp hh).elim⟩
  let s := (Finset.range (B+1)).filter Nat.Prime
  have prime : ∀ p ∈ s, Nat.Prime p := fun _ hp => (Finset.mem_filter.mp hp).2
  obtain ⟨n, hn⟩ := Nat.chineseRemainderOfFinset a (fun p => p) s
    (fun p hp => (prime p hp).ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (prime p hp) (prime q hq)).mpr hne)
  refine ⟨n, ?_⟩
  intro p hp hB hd
  have e := hn p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
  apply ha p hp
  have eq := (e.mul ((e.mul_left 2).add_right 1)).mul ((e.mul_left 8).add_right 1)
  exact Nat.modEq_zero_iff_dvd.mp (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))

private lemma certify {B n t : ℕ} (hs : (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ (n * (2 * n + 1) * (8 * n + 1))))
    (hd : t ∣ (n * (2 * n + 1) * (8 * n + 1)))
    (ht : 1 < t) (hu : t ≤ B^2) : t.Prime := by
  by_contra h
  have sq := (Nat.minFac_sq_le_self (by omega : 0 < t) h).trans hu
  exact hs _ (Nat.minFac_prime (by omega : t ≠ 1)) (by nlinarith)
    ((Nat.minFac_dvd t).trans hd)

/-- Local admissibility of the three forms. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∃ a : ℕ, ¬ p ∣ (a * (2 * a + 1) * (8 * a + 1))

/-- Open sieve estimate. For unbounded cutoffs the first surviving residue
lies in the range where trial division certifies all three forms. -/
def H2 : Prop :=
  ∀ X : ℕ, ∃ B : ℕ, X ≤ B ∧
    ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ (n * (2 * n + 1) * (8 * n + 1))) →
      (∀ k : ℕ, (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ (k * (2 * k + 1) * (8 * k + 1))) → n ≤ k) →
      8 * n + 1 ≤ B ^ 2

theorem main : H1 → H2 → OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1.H2 := by
  classical
  intro h1 h2 N
  obtain ⟨B,hB,hmin⟩ := h2 (N+3)
  have ex := nonempty_sieve h1 B
  let n := Nat.find ex
  have hs : (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ (n * (2 * n + 1) * (8 * n + 1))) := Nat.find_spec ex
  have hu := hmin n hs (fun _ hk => Nat.find_min' ex hk)
  have hn : 1 < n := by
    by_contra h
    have d : 3 ∣ (n * (2 * n + 1) * (8 * n + 1)) := by
      push Not at h
      interval_cases n <;> decide
    exact hs 3 Nat.prime_three (by omega) d
  have pn := certify hs (by exact dvd_mul_of_dvd_left (dvd_mul_right n _) _) hn (by omega)
  have large : B < n := by
    by_contra! h
    exact hs n pn h (dvd_mul_of_dvd_left (dvd_mul_right n _) _)
  have p2 : (2*n+1).Prime := certify hs
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by omega) (by omega)
  have p8 : (8*n+1).Prime := certify hs (dvd_mul_left _ _) (by omega) hu
  refine ⟨2*n, by omega, ?_, Or.inr (Or.inr ⟨n,pn,by omega,rfl,p2⟩)⟩
  rwa [show 4*(2*n)+1 = 8*n+1 by ring]

end OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1_H2_R1
