import OMAReductions.R_oeis_a323748_R1

/-! Peel a repeated prime from the column into the base of a Zsigmondy number. The two remaining obligations are the squarefree columns with a prime at least five and the columns having only two and three as possible prime factors. -/
namespace OMA.R_oeis_a323748_R1_H4_R1
open OMA.S_oeis_a323748

def H1 : Prop := ∀ n k p e : ℕ, 2≤n → p.Prime → 2≤e →
    Squarefree k → (∃ q : ℕ, q.Prime ∧ 5≤q ∧ q∣k) → T n k=p^e → n=3 ∧ k=5

def H2 : Prop := ∀ n k p e : ℕ, 2≤n → 3≤k → p.Prime → 2≤e → T n k=p^e →
    k≠3 → k≠4 → k≠6 → (¬∃ a b : ℕ, 2≤a ∧ 1≤b ∧ k=2^a*3^b) →
    (∀ q : ℕ, q.Prime → q∣k → q≤3) → n=3 ∧ k=5

theorem peel (n p u : ℕ) (hp : p.Prime) (hu : 0<u) :
    T n (p*(p*u)) = T (n^p) (p*u) := by
  unfold T
  simp only [←pow_mul]
  have ppos := hp.pos
  have pbig := hp.one_lt
  have upos : 1 ≤ u := hu
  apply le_antisymm
  · apply Nat.findGreatest_mono_left
    intro d h
    refine ⟨h.1,?_⟩
    intro j hj
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hj
    exact h.2 (p*j) (Finset.mem_Ico.mpr ⟨Nat.mul_pos ppos lo,Nat.mul_lt_mul_of_pos_left hi ppos⟩)
  · apply Nat.findGreatest_mono_left
    intro d h
    refine ⟨h.1,?_⟩
    intro m hm
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hm
    by_cases pm : p ∣ m
    · obtain ⟨j,rfl⟩ := pm
      exact h.2 j (Finset.mem_Ico.mpr ⟨by by_contra! z; simp [show j=0 by omega] at lo,
        (Nat.mul_lt_mul_left ppos).mp hi⟩)
    · let g := Nat.gcd (p*(p*u)) m
      have gc : g.Coprime p := (hp.coprime_iff_not_dvd.mpr
        (fun e => pm (e.trans (Nat.gcd_dvd_right _ _)))).symm
      have gl : g ∣ p*u := gc.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
      have uc : Nat.Coprime d (n^(p*u)-1) :=
        h.2 u (Finset.mem_Ico.mpr ⟨upos,by nlinarith⟩)
      have gs := Nat.Coprime.coprime_dvd_right (Nat.pow_sub_one_dvd_pow_sub_one n gl) uc
      have gg : Nat.gcd d (n^m-1) ∣ n^g-1 := by
        dsimp only [g]
        rw [← Nat.pow_sub_one_gcd_pow_sub_one]
        exact Nat.gcd_dvd_gcd_of_dvd_left _ h.1
      change Nat.gcd d (n^m-1)=1
      apply Nat.eq_one_of_dvd_one
      have hh := Nat.dvd_gcd (Nat.gcd_dvd_left d (n^m-1)) gg
      rwa [gs] at hh
private theorem carry_large {k : ℕ} (sq : H1) (pos : 0<k)
    (large : ∃ q : ℕ, q.Prime ∧ 5≤q ∧ q∣k) :
    ∀ n p e : ℕ, 2≤n → p.Prime → 2≤e → T n k=p^e → n=3 ∧ k=5 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n p e nn pp ee ht
    by_cases sk : Squarefree k
    · exact sq n k p e nn pp ee sk large ht
    rw [Nat.squarefree_iff_prime_squarefree] at sk
    push Not at sk
    obtain ⟨r,rr,u,ku⟩ := sk
    have hu : 0<u := Nat.pos_of_ne_zero (fun hz => pos.ne' (by simpa only [hz,Nat.mul_zero] using ku))
    have eqk : k=r*(r*u) := by simpa only [Nat.mul_assoc] using ku
    have rpos := rr.pos
    have rbig := rr.one_lt
    have ru : 0<r*u := Nat.mul_pos rpos hu
    have lt : r*u<k := by rw [eqk]; exact lt_mul_of_one_lt_left ru rbig
    obtain ⟨q,qp,q5,qd⟩ := large
    rw [eqk] at qd ht
    have ql : q∣r*u := (qp.dvd_mul.mp qd).elim (fun x => x.trans (dvd_mul_right _ _)) id
    rw [peel n r u rr hu] at ht
    have nn' : 2≤n^r := nn.trans (Nat.le_pow rpos)
    have hh := ih (r*u) lt ru ⟨q,qp,q5,ql⟩ (n^r) p e nn' pp ee ht
    have low := Nat.pow_le_pow_right (by omega : 0<n) (by omega : 2≤r)
    have : 4≤n^2 := by nlinarith
    omega

theorem main : H1 → H2 → OMA.R_oeis_a323748_R1.H4 := by
  intro h₁ h₂ n k p e nn kk pp ee ht k3 k4 k6 exc
  by_cases large : ∃ q : ℕ, q.Prime ∧ 5≤q ∧ q∣k
  · exact carry_large h₁ (by omega) large n p e nn pp ee ht
  · apply h₂ n k p e nn kk pp ee ht k3 k4 k6 exc
    intro q qp qd
    by_contra! l
    by_cases t : q=4
    · subst q; norm_num at qp
    · exact large ⟨q,qp,by omega,qd⟩

end OMA.R_oeis_a323748_R1_H4_R1
