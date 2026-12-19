import OMAReductions.R_oeis_a020735_R2

/-! Remove the first nine pronic candidates and the exceptional primes
2, 3, and 5. For the residues 0, 1, and 2 modulo five, sieve out
pronic summands whose residue would force a multiple of five. -/
namespace OMA.R_oeis_a020735_R2_H2_R1

private def pronic (m : ℕ) : ℕ := m^2+m

private def Hard (n : ℕ) : Prop :=
  (∀ m ≤ 8, ¬ (n-pronic m).Prime) ∧
  (∀ m, n ≠ pronic m+3) ∧ (∀ m, n ≠ pronic m+5)

private def Candidate (n m : ℕ) : Prop :=
  9 ≤ m ∧ pronic m+7 ≤ n ∧ (n-pronic m).Prime

def H1 : Prop := ∀ n : ℕ, 10004 < n → n%2=1 → Hard n → n%5≤2 →
  ∃ m : ℕ, Candidate n m ∧ pronic m % 5 ≠ n % 5

def H2 : Prop := ∀ n : ℕ, 10004 < n → n%2=1 → Hard n → 2<n%5 →
  ∃ m : ℕ, Candidate n m

/-- In the residual cases the sieve does not remove any representation. -/
private theorem survives {n m p : ℕ} (odd : n%2=1) (hard : Hard n)
    (hp : p.Prime) (eq : n = pronic m+p) :
    Candidate n m ∧ pronic m % 5 ≠ n % 5 := by
  have delta : n-pronic m=p := by omega
  have largeIndex : 9 ≤ m := by
    by_contra! small
    apply hard.1 m (by omega)
    rw [delta]
    exact hp
  have p7 : 7 ≤ p := by
    by_contra! small
    have p2 := hp.two_le
    have cases : p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · have he : Even (pronic m) := by
        unfold pronic
        simpa [pow_two, Nat.mul_add] using Nat.even_mul_succ_self m
      obtain ⟨k, hk⟩ := he
      omega
    · exact hard.2.1 m eq
    · norm_num at hp
    · exact hard.2.2 m eq
    · norm_num at hp
  refine ⟨⟨largeIndex,by omega,delta.symm ▸ hp⟩,?_⟩
  intro same
  have div : 5 ∣ p := by omega
  rcases (Nat.dvd_prime hp).mp div with one|equal <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a020735_R2.H2 := by
  intro h₁ h₂ n odd _ large _
  by_cases small : ∃ m ≤ 8, (n-pronic m).Prime
  · obtain ⟨m,hm,hp⟩ := small
    have square : m^2 ≤ 8^2 := Nat.pow_le_pow_left hm _
    refine ⟨m,n-pronic m,hp,?_⟩
    unfold pronic
    omega
  by_cases three : ∃ m, n=pronic m+3
  · obtain ⟨m,eq⟩ := three
    exact ⟨m,3,by decide,eq⟩
  by_cases five : ∃ m, n=pronic m+5
  · obtain ⟨m,eq⟩ := five
    exact ⟨m,5,by decide,eq⟩
  have hard : Hard n :=
    ⟨fun m hm hp => small ⟨m,hm,hp⟩,fun m eq => three ⟨m,eq⟩,
      fun m eq => five ⟨m,eq⟩⟩
  have hit : ∃ m, Candidate n m := by
    by_cases sieve : n%5≤2
    · obtain ⟨m, hm, _⟩ := h₁ n large odd hard sieve
      exact ⟨m,hm⟩
    · exact h₂ n large odd hard (by omega)
  obtain ⟨m,_,bound,prime⟩ := hit
  exact ⟨m,n-pronic m,prime,by unfold pronic at *; omega⟩

end OMA.R_oeis_a020735_R2_H2_R1
