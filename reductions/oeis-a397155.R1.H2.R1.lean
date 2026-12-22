import OMAReductions.R_oeis_a397155_R1

/-! Certify the next twelve even cube indices. For odd indices, a
semiprime equal to n³−2 gives a representation. For even indices,
a prime equal to n³/2−1 also gives one with prime summand two.
The remaining even search can be confined to odd primes. -/
namespace OMA.R_oeis_a397155_R1_H2_R1

private def Witness (n : ℕ) : Prop := ∃ p q r : ℕ,
  p.Prime ∧ q.Prime ∧ r.Prime ∧ n^3=p*q+r

private theorem finiteBlock {k : ℕ} (lo : 126≤k) (hi : k≤137) : Witness (2*k) := by
  interval_cases k
  · exact ⟨1973,8111,5,by norm_num,by norm_num,by norm_num,by decide⟩
  · exact ⟨2083,7867,103,by norm_num,by norm_num,by norm_num,by decide⟩
  · exact ⟨2731,6143,683,by norm_num,by norm_num,by norm_num,by decide⟩
  · exact ⟨3583,4793,193,by norm_num,by norm_num,by norm_num,by decide⟩
  · exact ⟨3209,5477,307,by norm_num,by norm_num,by norm_num,by decide⟩
  · exact ⟨3361,5351,17,by norm_num,by norm_num,by norm_num,by decide⟩
  · exact ⟨3061,6011,73,by norm_num,by norm_num,by norm_num,by decide⟩
  · exact ⟨4057,4639,673,by norm_num,by norm_num,by norm_num,by decide⟩
  · exact ⟨2239,8597,149,by norm_num,by norm_num,by norm_num,by decide⟩
  · exact ⟨2281,8629,251,by norm_num,by norm_num,by norm_num,by decide⟩
  · exact ⟨4091,4919,19,by norm_num,by norm_num,by norm_num,by decide⟩
  · exact ⟨3583,5741,821,by norm_num,by norm_num,by norm_num,by decide⟩

private def SemiprimeTail (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n^3-2=p*q

private theorem even_cube {n : ℕ} (even : n%2=0) : n^3%2=0 := by
  rw [Nat.pow_mod, even]

def H1 : Prop := ∀ n : ℕ, 250<n → n%2=1 → ¬SemiprimeTail n →
  ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n^3=2*q+r

def H2 : Prop := ∀ n : ℕ, 275≤n → n%2=0 → ¬(n^3/2-1).Prime →
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    3≤p ∧ 3≤q ∧ 3≤r ∧ n^3=p*q+r

theorem main : H1 → H2 → OMA.R_oeis_a397155_R1.H2 := by
  intro oddCase evenCase n _ lo
  change Witness n
  have cube : 2≤n^3 := (by decide : 2≤251^3).trans (Nat.pow_le_pow_left lo _)
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · by_cases small : n≤274
    · exact (show 2*(n/2)=n by omega) ▸ finiteBlock (k:=n/2) (by omega) (by omega)
    have large : 275≤n := by omega
    by_cases p : (n^3/2-1).Prime
    · exact ⟨2,n^3/2-1,2,Nat.prime_two,p,Nat.prime_two,by
        have parity := even_cube even
        omega⟩
    · obtain ⟨p,q,r,hp,hq,hr,_,_,_,eq⟩ := evenCase n large even p
      exact ⟨p,q,r,hp,hq,hr,eq⟩
  · by_cases p : SemiprimeTail n
    · obtain ⟨p,q,hp,hq,eq⟩ := p
      exact ⟨p,q,2,hp,hq,Nat.prime_two,by omega⟩
    · obtain ⟨q,r,hq,hr,eq⟩ := oddCase n lo odd p
      exact ⟨2,q,r,Nat.prime_two,hq,hr,eq⟩

end OMA.R_oeis_a397155_R1_H2_R1
