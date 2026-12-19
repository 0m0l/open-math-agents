import OMAReductions.R_oeis_a398769_R1_H1_R1

/-! Sieve the full congruence using prime divisors of 7n−4.
Modulo 37 the right side is fixed and no left-side residue
works. Modulo 17 a finite table leaves four pairs of
index and position residues. -/
namespace OMA.R_oeis_a398769_R1_H1_R1_H2_R1

private def Compatible17 (a b : ℕ) : Prop :=
  (a=1 ∧ b=7) ∨ (a=3 ∧ b=6) ∨ (a=7 ∧ b=5) ∨ (a=9 ∧ b=1)

private theorem pow_reduce {m T : ℕ} (period : 10^T ≡ 1 [MOD m]) (e : ℕ) :
    10^e ≡ 10^(e%T) [MOD m] := by
  have expand : 10^e = (10^T)^(e/T)*10^(e%T) := by
    rw [← pow_mul,← pow_add]
    exact congrArg (fun j : ℕ => 10^j) (by simpa [Nat.add_comm] using (Nat.mod_add_div e T).symm)
  rw [expand]
  simpa only [one_pow,one_mul] using (period.pow (e/T)).mul (Nat.ModEq.refl (10^(e%T)))

private theorem reduced {m T n b : ℕ} (period : 10^T ≡ 1 [MOD m])
    (h : 7*10^n ≡ 25+18*10^(6*b+3) [MOD m]) :
    7*10^(n%T) ≡ 25+18*10^((6*b+3)%T) [MOD m] := by
  have left := (Nat.ModEq.refl (n:=m) 7).mul (pow_reduce period n)
  have right := (Nat.ModEq.refl (n:=m) 25).add
    ((Nat.ModEq.refl (n:=m) 18).mul (pow_reduce period (6*b+3)))
  exact left.symm.trans (h.trans right)

private theorem impossible37 {n b : ℕ} (h : 7*10^n ≡ 25+18*10^(6*b+3) [MOD 37]) :
    False := by
  have h' := reduced (T:=3) (by decide) h
  rw [show (6*b+3)%3=0 by omega] at h'
  have table : ∀ i : Fin 3, ¬(7*10^i.val ≡ 25+18*10^0 [MOD 37]) := by decide +kernel
  exact table ⟨n%3,Nat.mod_lt _ (by decide)⟩ h'

private theorem filter17 {n b : ℕ} (odd : n%2=1)
    (h : 7*10^n ≡ 25+18*10^(6*b+3) [MOD 17]) : Compatible17 (n%16) (b%8) := by
  have h' := reduced (T:=16) (by decide) h
  have adjust : (6*b+3)%16=(6*(b%8)+3)%16 := by omega
  rw [adjust] at h'
  have table : ∀ (i : Fin 16) (j : Fin 8), i.val%2=1 →
      (7*10^i.val ≡ 25+18*10^((6*j.val+3)%16) [MOD 17]) →
      Compatible17 i.val j.val := by
    unfold Compatible17
    decide +kernel
  have oddResidue : (n%16)%2=1 := by omega
  exact table ⟨n%16,Nat.mod_lt _ (by decide)⟩ ⟨b%8,Nat.mod_lt _ (by decide)⟩ oddResidue h'

private def Candidate (n b : ℕ) : Prop :=
  10001≤n ∧ n%2=1 ∧ (¬5∣7*n-4) ∧ (¬11∣7*n-4) ∧ (¬13∣7*n-4) ∧ ¬37∣7*n-4 ∧
    (List.range ((n+2)/6)).find? (fun c => decide
      (7*10^n ≡ 25+18*10^(6*c+3) [MOD 7^min (n-2) (Nat.log 7 n+2)]))=some b

private def Full (n b : ℕ) : Prop :=
  7*10^n ≡ 25+18*10^(6*b+3) [MOD 225*7^(n-2)*(7*n-4)]

def H1 : Prop := ∀ n b : ℕ, Candidate n b → 17∣7*n-4 →
  Compatible17 (n%16) (b%8) → ¬Full n b

def H2 : Prop := ∀ n b : ℕ, Candidate n b → ¬17∣7*n-4 → ¬Full n b

theorem main : H1 → H2 → OMA.R_oeis_a398769_R1_H1_R1.H2 := by
  intro divisible other n large odd five eleven thirteen b pos full
  change Full n b at full
  have no37 : ¬37∣7*n-4 := by
    intro h
    exact impossible37 (full.of_dvd (h.trans (dvd_mul_left _ _)))
  have candidate : Candidate n b := ⟨large,odd,five,eleven,thirteen,no37,pos⟩
  by_cases split : 17∣7*n-4
  · exact divisible n b candidate split
      (filter17 odd (full.of_dvd (split.trans (dvd_mul_left _ _)))) full
  · exact other n b candidate split full

end OMA.R_oeis_a398769_R1_H1_R1_H2_R1
