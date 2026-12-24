import OMAReductions.R_oeis_a260406_R2_H1_R1

-- Reduction oeis-a260406.R2.H1.R1.H1.R1
-- Credit: @kimihiro64
-- Source: https://oeis.org/A260406

namespace OMA.R_oeis_a260406_R2_H1_R1_H1_R1

open OMA.R_oeis_a260406_R2

-- Odd cofactor c = 9 + 2*i. Entries give a factor of 2^(c+1)-1,
-- with multiplicity, and a power-of-two exponent where needed.
private def rows : Fin 8 → List (ℕ × ℕ) := ![
  [(3,0),(11,0),(31,0)],
  [(3,0),(3,0),(5,0),(7,0),(13,0)],
  [(3,0),(43,0),(127,0)],
  [(3,0),(5,0),(17,8),(257,0)],
  [(3,0),(3,0),(3,0),(7,0),(19,0),(73,0)],
  [(3,0),(5,0),(5,0),(11,0),(31,0),(41,0)],
  [(3,6),(23,0),(89,0),(683,0)],
  [(3,0),(3,0),(5,0),(7,0),(13,0),(17,0),(241,0)]
]

private lemma row_product (i : Fin 8) :
    ((rows i).map Prod.fst).prod = 2^(9+2*i.val+1)-1 := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4096 in
private lemma row_valid (i : Fin 8) :
    ∀ t ∈ rows i, t.1.Prime ∧
      let m := t.1*(9+2*i.val)+1
      (¬ 4 ∣ m) ∨ m = 2^t.2 ∨ ¬ (m^4-1 ∣ 2^m-1) := by
  fin_cases i <;> decide +kernel

private lemma row_hit {p : ℕ} (hp : p.Prime) (xs : List (ℕ × ℕ)) :
    (∀ t ∈ xs, t.1.Prime) → p ∣ (xs.map Prod.fst).prod → ∃ t ∈ xs, t.1 = p := by
  induction xs with
  | nil =>
    intro _ h
    simp at h
    exact False.elim (hp.ne_one h)
  | cons t ts ih =>
    intro ht h
    rw [List.map_cons,List.prod_cons] at h
    rcases hp.dvd_mul.mp h with h | h
    · have tp := ht t (by simp)
      have e := (Nat.dvd_prime tp).mp h
      exact ⟨t,by simp,(e.resolve_left hp.ne_one).symm⟩
    · obtain ⟨u,um,ue⟩ := ih (fun a ha => ht a (by simp [ha])) h
      exact ⟨u,by simp [um],ue⟩

private lemma exponent_one {m p k c : ℕ} (hs : Squarefree (m^4-1))
    (hp : p.Prime) (hk : 0 < k) (hf : m-1=p^k*c) : k = 1 := by
  by_contra h
  have hd2 : p^2 ∣ p^k := pow_dvd_pow p (by omega)
  have hpp : p*p ∣ m^4-1 := by
    simpa only [pow_two] using
      (hd2.trans ((show p^k ∣ m-1 from ⟨c,hf⟩).trans
        (Nat.sub_one_dvd_pow_sub_one m 4)))
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) hpp

private lemma cofactor_large {m p k c : ℕ} (hm : 0 < m) (h4 : 4 ∣ m)
    (hpow : ¬ ∃ e : ℕ, m = 2^e) (hs : Squarefree (m^4-1))
    (hp : p.Prime) (hk : 0 < k) (hf : m-1=p^k*c) (hc : 7 < c)
    (hloc : ∀ q ∈ (m^4-1).primeFactors,
       q^((m^4-1).factorization q) ∣ 2^(Nat.gcd m (q-1))-1) : 23 < c := by
  by_contra! hc23
  have hm1 : 1 < m := by
    have := Nat.le_of_dvd hm h4
    omega
  have he : Even m := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
  have hd := (prime_power_criterion m hm1 he).mpr hloc
  have k1 := exponent_one hs hp hk hf
  have hodd : c%2 = 1 := by
    by_contra hn
    have hc2 : 2 ∣ c := by omega
    have hv : 2 ∣ m-1 := hf.symm ▸ dvd_mul_of_dvd_right hc2 (p^k)
    have hme := even_iff_two_dvd.mp he
    omega
  let i : Fin 8 := ⟨(c-9)/2,by omega⟩
  have ce : 9+2*i.val = c := by
    change 9+2*((c-9)/2)=c
    omega
  have hd' := predecessor_cofactor_test m p k c hm he hp hk hf hd
  have hpp : p ∣ 2^(c+1)-1 := (dvd_pow_self p hk.ne').trans
    (hd'.trans (Nat.pow_sub_one_dvd_pow_sub_one (x := 2)
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))))
  have hpRow : p ∣ ((rows i).map Prod.fst).prod := by rw [row_product,ce]; exact hpp
  obtain ⟨t,ht,hpt⟩ := row_hit hp (rows i) (fun t ht => (row_valid i t ht).1) hpRow
  have h := (row_valid i t ht).2
  change (¬ 4 ∣ t.1*(9+2*i.val)+1) ∨ t.1*(9+2*i.val)+1 = 2^t.2 ∨ _ at h
  have me : t.1*(9+2*i.val)+1=m := by rw [ce,hpt]; rw [k1,pow_one] at hf; omega
  simp only [me] at h
  rcases h with h | h | h
  · exact h h4
  · exact hpow ⟨t.2,h⟩
  · exact h hd

/-- Larger predecessor cofactors, with three dividing m. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → 4 ∣ m → (¬ ∃ e : ℕ, m = 2^e) →
    m % 9 ≠ 1 → m % 9 ≠ 8 →
    (∀ p c : ℕ, p.Prime → m - 1 = p * c → 23 < c) →
    Squarefree (m ^ 4 - 1) → (m ^ 2 + 1).Prime → 3 ∣ m →
    ¬ (∀ p ∈ (m ^ 4 - 1).primeFactors,
      p ^ ((m ^ 4 - 1).factorization p) ∣ 2 ^ Nat.gcd m (p - 1) - 1)

/-- Larger predecessor cofactors, with three not dividing m. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → 4 ∣ m → (¬ ∃ e : ℕ, m = 2^e) →
    m % 9 ≠ 1 → m % 9 ≠ 8 →
    (∀ p c : ℕ, p.Prime → m - 1 = p * c → 23 < c) →
    Squarefree (m ^ 4 - 1) → (m ^ 2 + 1).Prime → ¬ 3 ∣ m →
    ¬ (∀ p ∈ (m ^ 4 - 1).primeFactors,
      p ^ ((m ^ 4 - 1).factorization p) ∣ 2 ^ Nat.gcd m (p - 1) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a260406_R2_H1_R1.H1 := by
  intro h1 h2 m hm h4 hpow hnine hnine' hpred hs hup hloc
  have hh : ∀ p c : ℕ, p.Prime → m-1=p*c → 23<c := by
    intro p c hp eq
    have hf : m-1=p^1*c := by simpa only [pow_one]
    exact cofactor_large hm h4 hpow hs hp (by decide) hf
      (hpred p 1 c hp (by decide) hf) hloc
  by_cases h : 3 ∣ m
  · exact h1 m hm h4 hpow hnine hnine' hh hs hup h hloc
  · exact h2 m hm h4 hpow hnine hnine' hh hs hup h hloc

end OMA.R_oeis_a260406_R2_H1_R1_H1_R1

