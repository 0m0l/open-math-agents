import OMAReductions.R_oeis_a099143_R1

/-! Composite prime powers cannot be common first factorial indices. -/
namespace OMA.R_oeis_a099143_R1_H1_R1
open OMA.S_oeis_a099143 (kempner)

open Nat

theorem factorialJumpPrimeSquare {k m p e : ℕ} (hp : p.Prime)
    (hm : m = p^e) (hlt : p < m) (hd : k ∣ Nat.factorial m) (hn : ¬ k ∣ Nat.factorial (m-1)) :
    p^2 ∣ k := by
  have hpos : 0 < m := by omega
  have step : Nat.factorial m = m * Nat.factorial (m-1) := by
    conv_lhs => rw [show m = (m-1)+1 by omega, Nat.factorial_succ]
    congr 1
    omega
  rw [step] at hd
  have pp : p ∣ k := by
    by_contra h
    have cp : k.Coprime m := by rw [hm]; exact (hp.coprime_iff_not_dvd.mpr h).symm.pow_right e
    exact hn (cp.dvd_of_dvd_mul_left hd)
  obtain ⟨q,rfl⟩ := pp
  by_contra h
  have hq : ¬ p ∣ q := fun hq => h (by simpa [pow_two] using mul_dvd_mul_left p hq)
  have cq : q.Coprime m := by rw [hm]; exact (hp.coprime_iff_not_dvd.mpr hq).symm.pow_right e
  have dq : q ∣ Nat.factorial (m-1) := cq.dvd_of_dvd_mul_left ((dvd_mul_left q p).trans hd)
  exact hn ((hp.coprime_iff_not_dvd.mpr hq).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_factorial hp.pos (by omega)) dq)

theorem noPrimePowerJumpCollision {k m p e : ℕ} (hp : p.Prime)
    (hm : m = p^e) (hlt : p < m) (h₁ : k ∣ Nat.factorial m) (h₂ : k+6 ∣ Nat.factorial m)
    (n₁ : ¬ k ∣ Nat.factorial (m-1)) (n₂ : ¬ k+6 ∣ Nat.factorial (m-1)) : False := by
  have a := factorialJumpPrimeSquare hp hm hlt h₁ n₁
  have b := factorialJumpPrimeSquare hp hm hlt h₂ n₂
  have d : p^2 ∣ 6 := by simpa using Nat.dvd_sub b a
  have small := Nat.le_of_dvd (by decide : 0 < 6) d
  have p2 := hp.two_le
  have : p=2 := by
    by_contra h
    have big : 3^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  subst p
  norm_num at d


def H1 : Prop := ∀ k m : ℕ, 1 ≤ k → Even k → m.Prime →
  k ∣ Nat.factorial m → k+6 ∣ Nat.factorial m →
  (¬ k ∣ Nat.factorial (m-1)) → (¬ k+6 ∣ Nat.factorial (m-1)) → False

def H2 : Prop := ∀ k m : ℕ, 1 ≤ k → Even k → 1 < m →
  (∀ p e : ℕ, p.Prime → m ≠ p^e) →
  k ∣ Nat.factorial m → k+6 ∣ Nat.factorial m →
  (¬ k ∣ Nat.factorial (m-1)) → (¬ k+6 ∣ Nat.factorial (m-1)) → False

theorem firstIndex (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ kempner k ∧ k ∣ Nat.factorial (kempner k) ∧
      (1 < kempner k → ¬ k ∣ Nat.factorial (kempner k-1)) := by
  let S : Set ℕ := {m | 1 ≤ m ∧ k ∣ Nat.factorial m}
  have mem : sInf S ∈ S := csInf_mem ⟨k,hk,Nat.dvd_factorial (by omega) le_rfl⟩
  refine ⟨mem.1,mem.2,?_⟩
  intro hm hd
  have b : kempner k ≤ kempner k-1 :=
    csInf_le (OrderBot.bddBelow S) (show kempner k-1 ∈ S from ⟨by omega,hd⟩)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a099143_R1.H1 := by
  intro prime mixed k hk even _ _ eq
  obtain ⟨_, d, low⟩ := firstIndex k hk
  obtain ⟨pos, d6, low6⟩ := firstIndex (k+6) (by omega)
  rw [← eq] at pos d6 low6
  let m := kempner k
  have hm : 1 < m := by
    by_contra! h
    have e : m=1 := by dsimp [m] at *; omega
    change k+6 ∣ Nat.factorial m at d6
    rw [e, Nat.factorial_one] at d6
    have := Nat.le_of_dvd (by decide : 0 < 1) d6
    omega
  by_cases hprime : m.Prime
  · exact prime k m hk even hprime d d6 (low hm) (low6 hm)
  by_cases power : ∃ p e : ℕ, p.Prime ∧ m = p^e
  · obtain ⟨p,e,hp,he⟩ := power
    have ple : p ≤ m := by
      have en : e ≠ 0 := by rintro rfl; simp at he; omega
      apply Nat.le_of_dvd (by omega : 0 < m)
      rw [he]
      exact dvd_pow_self p en
    have plt : p < m := lt_of_le_of_ne ple (fun e => hprime (e ▸ hp))
    exact noPrimePowerJumpCollision hp he plt d d6 (low hm) (low6 hm)
  · exact mixed k m hk even hm (fun p e hp he => power ⟨p,e,hp,he⟩) d d6 (low hm) (low6 hm)

end OMA.R_oeis_a099143_R1_H1_R1
