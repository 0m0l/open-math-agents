import OMAReductions.R_mo_113959_R1

/-! An odd composite counterexample of least size cannot have a smaller
odd composite predecessor. Such predecessors can be found by factoring
the target plus one. In particular, every target greater than three
congruent to three modulo eight has a predecessor with least factor three. -/

namespace OMA.R_mo_113959_R1_H2_R3

open OMA.S_mo_113959

/-- At a remaining root divisible by three, start after its explicit first step. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → Odd n → ¬ n.Prime → 3 ∣ n → n % 8 ≠ 3 →
    (¬ ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 < a ∧ Odd a ∧ p ≤ a.minFac ∧
      n + 1 = (p + 1) * a) →
    ∃ k : ℕ, (f^[k] (4 * (n / 3) - 1)).Prime

/-- The other remaining roots have least prime factor at least five. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → Odd n → ¬ n.Prime → ¬ 3 ∣ n → n % 8 ≠ 3 →
    (¬ ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 < a ∧ Odd a ∧ p ≤ a.minFac ∧
      n + 1 = (p + 1) * a) →
    ∃ k : ℕ, (f^[k] n).Prime

lemma predecessor {n p a : ℕ} (hp : p.Prime) (hpo : Odd p)
    (ha : 1 < a) (hao : Odd a) (hle : p ≤ a.minFac) (hn : n + 1 = (p + 1) * a) :
    2 < p*a ∧ Odd (p*a) ∧ ¬ (p*a).Prime ∧ p*a < n ∧ f (p*a) = n := by
  have hp2 := hp.two_le
  have hlarge : p < p*a := by
    simpa using Nat.mul_lt_mul_of_pos_left ha hp.pos
  have hfac := Nat.minFac_prime (by omega : p*a ≠ 1)
  have hleast : (p*a).minFac = p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp2 (dvd_mul_right p a))
    rcases hfac.dvd_or_dvd (Nat.minFac_dvd (p*a)) with h | h
    · exact ((Nat.prime_dvd_prime_iff_eq hfac hp).mp h).ge
    · exact hle.trans (Nat.minFac_le_of_dvd hfac.two_le h)
  rw [add_mul, one_mul] at hn
  refine ⟨by omega, hpo.mul hao, Nat.not_prime_mul hp.ne_one (by omega), by omega, ?_⟩
  rw [f, hleast, Nat.mul_div_cancel_left _ hp.pos]
  omega

lemma predecessor_iff {n : ℕ} :
    (∃ m < n, 2 < m ∧ Odd m ∧ ¬ m.Prime ∧ f m = n) ↔
    (∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 < a ∧ Odd a ∧ p ≤ a.minFac ∧
      n + 1 = (p + 1) * a) := by
  constructor
  · rintro ⟨m, _, hm, ho, hc, hf⟩
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
    obtain ⟨a, hma⟩ := Nat.minFac_dvd m
    change m = p*a at hma
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hma
      omega
    have ha1 : a ≠ 1 := by
      rintro rfl
      have heq : m = p := by simpa using hma
      exact hc (heq ▸ hp)
    have hod : Odd (p*a) := hma ▸ ho
    obtain ⟨hpo, hao⟩ := Nat.odd_mul.mp hod
    have had : a ∣ m := ⟨p, by simpa [Nat.mul_comm] using hma⟩
    have hle : p ≤ a.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime ha1).two_le ((Nat.minFac_dvd a).trans had)
    have hquot : m / p = a :=
      (congrArg (fun v : ℕ => v / p) hma).trans (Nat.mul_div_cancel_left a hp.pos)
    change m + m / p - 1 = n at hf
    rw [hquot] at hf
    refine ⟨p, a, hp, hpo, by omega, hao, hle, ?_⟩
    rw [add_mul, one_mul, ← hma]
    omega
  · rintro ⟨p, a, hp, hpo, ha, hao, hle, heq⟩
    obtain ⟨hm, hom, hcm, hlt, hstep⟩ := predecessor hp hpo ha hao hle heq
    exact ⟨p*a, hlt, hm, hom, hcm, hstep⟩

lemma factorization_of_three_mod_eight {n : ℕ} (hn : 3 < n) (hmod : n % 8 = 3) :
    ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 < a ∧ Odd a ∧ p ≤ a.minFac ∧
      n + 1 = (p + 1) * a := by
  let a := 2 * (n / 8) + 1
  have ha : 1 < a := by dsimp [a]; omega
  have hao : Odd a := ⟨n / 8, rfl⟩
  have hlow := (Nat.minFac_prime (by omega : a ≠ 1)).two_le
  have hnot : a.minFac ≠ 2 := by
    intro ht
    have hd := (Nat.minFac_eq_two_iff a).mp ht
    dsimp [a] at hd
    omega
  refine ⟨3, a, Nat.prime_three, by decide, ha, hao, by omega, ?_⟩
  dsimp [a]
  omega

theorem main : H1 → H2 → OMA.R_mo_113959_R1.H2 := by
  intro divisibleCase otherCase n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn ho hc
    by_cases hasFactor : ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 < a ∧ Odd a ∧ p ≤ a.minFac ∧
      n + 1 = (p + 1) * a
    · obtain ⟨m, hlt, hm, hom, hcm, hstep⟩ := predecessor_iff.mpr hasFactor
      obtain ⟨k, hk⟩ := ih m hlt hm hom hcm
      cases k with
      | zero => exact (hcm (by simpa using hk)).elim
      | succ j =>
        exact ⟨j, by simpa only [Function.iterate_succ_apply, hstep] using hk⟩
    · have hn3 : 3 < n := by
        have hne : n ≠ 3 := fun h => hc (h ▸ Nat.prime_three)
        omega
      have hres : n % 8 ≠ 3 := fun h => hasFactor (factorization_of_three_mod_eight hn3 h)
      by_cases hd : 3 ∣ n
      · have hup := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) hd
        have hlo := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
        have hnot : n.minFac ≠ 2 := by
          intro ht
          have he := (Nat.minFac_eq_two_iff n).mp ht
          obtain ⟨b, hb⟩ := ho
          omega
        have hthree : n.minFac = 3 := by omega
        have hstep : f n = 4 * (n / 3) - 1 := by
          rw [f, hthree]
          omega
        obtain ⟨k, hk⟩ := divisibleCase n hn ho hc hd hres hasFactor
        exact ⟨k+1, by simpa only [Function.iterate_succ_apply, hstep] using hk⟩
      · exact otherCase n hn ho hc hd hres hasFactor

end OMA.R_mo_113959_R1_H2_R3
