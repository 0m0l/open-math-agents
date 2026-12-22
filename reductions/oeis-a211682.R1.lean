import OMAStatements.S_oeis_a211682

-- Reduction oeis-a211682.R1 of A211682: Prime numbers such that all the substrings of length <= 2 are primes.
-- Credit: @minimumnz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a211682_R1

open OMA.S_oeis_a211682
-- The family f(2,k) and the modular sieve approach were discussed by @wzwzwz9394 in note 2501545.

lemma grow (k : ℕ) :
    let n := (235*100^k-37)/99
    99*n+37=235*100^k ∧ k+2 ≤ n ∧ n%10 = (if k=0 then 2 else 7) ∧
    (∀ d ∈ Nat.digits 10 n, d.Prime) ∧
    ∀ (i : ℕ) (h : i+1 < (Nat.digits 10 n).length),
      (10*(Nat.digits 10 n)[i+1]+(Nat.digits 10 n)[i]).Prime := by
  induction k with
  | zero =>
    change 99*2+37=235*100^0 ∧ 0+2 ≤ 2 ∧ 2%10=2 ∧
      (∀ d ∈ Nat.digits 10 2, d.Prime) ∧
      ∀ (i : ℕ) (h : i+1 < (Nat.digits 10 2).length),
        (10*(Nat.digits 10 2)[i+1]+(Nat.digits 10 2)[i]).Prime
    simp [Nat.prime_two]
  | succ k ih =>
    let n := (235*100^k-37)/99
    obtain ⟨he,hb,hl,hd,hp⟩ := ih
    change 99*n+37=235*100^k at he
    change k+2 ≤ n at hb
    change n%10 = _ at hl
    have eq : (235*100^(k+1)-37)/99 = 7+10*(3+10*n) := by
      rw [pow_succ,← mul_assoc,← he]
      omega
    dsimp only
    simp only [eq]
    simp only [Nat.digits_add 10 (by decide) 7 _ (by decide) (Or.inl (by decide)),
      Nat.digits_add 10 (by decide) 3 _ (by decide) (Or.inl (by decide))]
    refine ⟨by rw [pow_succ,← mul_assoc,← he]; omega,by omega,by simp,?_,?_⟩
    · simpa [Nat.prime_three,show Nat.Prime 7 by decide] using hd
    intro i h
    match i with
    | 0 => exact (by decide : Nat.Prime 37)
    | 1 =>
      have ht := Nat.digits_def' (b := 10) (by decide) (n := n) (by omega)
      simp only [List.getElem_cons_succ,List.getElem_cons_zero]
      simp only [ht,List.getElem_cons_zero]
      rw [hl]
      split <;> decide
    | i+2 => exact hp i (by simp at h; exact h)

lemma valid (k : ℕ) : ShortSubstringsPrime ((235*100^k-37)/99) := by
  obtain ⟨_,_,_,hd,hp⟩ := grow k
  unfold ShortSubstringsPrime
  refine ⟨by simpa using hd,?_⟩
  intro i hi
  simp only [List.length_reverse] at hi
  rw [List.getElem_reverse,List.getElem_reverse]
  let L := Nat.digits 10 ((235*100^k-37)/99)
  change i+1 < L.length at hi
  have hh := hp (L.length-1-(i+1)) (show _ < L.length by omega)
  simp only [show L.length-1-(i+1)+1=L.length-1-i by omega] at hh
  exact hh


/-- Full periods and the exceptional primes of the base. -/
def H1 : Prop := ∀ k p : ℕ, 0 < k → p.Prime →
    (p=2 ∨ p=5 ∨ (99*p).totient ∣ k) → ¬235*100^k ≡ 37 [MOD 99*p]

/-- Sieve the nonzero exponent residues up to a square-root cutoff. -/
def H2 : Prop := ∀ B : ℕ, ∃ k : ℕ, B < k ∧
    ∀ p : ℕ, p.Prime → 99*p^2+37 ≤ 235*100^k →
      p ≠ 2 → p ≠ 5 → ¬(99*p).totient ∣ k →
      ¬235*100^(k % (99*p).totient) ≡ 37 [MOD 99*p]

lemma period {p : ℕ} (hp : p.Prime) (ha : p ≠ 2) (hb : p ≠ 5) :
    100^(99*p).totient ≡ 1 [MOD 99*p] := by
  apply Nat.ModEq.pow_totient
  rw [Nat.coprime_mul_iff_right]
  refine ⟨by decide,?_⟩
  rw [Nat.coprime_comm,hp.coprime_iff_not_dvd]
  intro he
  rw [show 100 = (2*5)^2 by decide] at he
  rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow he) with h|h
  · exact ha (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
  · exact hb (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h).resolve_left hp.ne_one)

lemma fold_exp {p : ℕ} (hp : p.Prime) (ha : p ≠ 2) (hb : p ≠ 5) (k : ℕ) :
    235*100^(k % (99*p).totient) ≡ 235*100^k [MOD 99*p] := by
  let m := (99*p).totient
  have h := ((period hp ha hb).pow (k/m)).mul_right (100^(k%m))
  rw [← pow_mul,← pow_add,one_pow,one_mul] at h
  change 100^(m*(k/m)+k%m) ≡ _ [MOD 99*p] at h
  rw [Nat.div_add_mod] at h
  exact h.symm.mul_left 235

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a211682.main := by
  intro small large
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B,hB⟩
  obtain ⟨k,hk,h⟩ := large B
  let n := (235*100^k-37)/99
  obtain ⟨he,hl,_⟩ := grow k
  change 99*n+37=235*100^k at he
  change k+2 ≤ n at hl
  suffices hn : n.Prime by
    have hu : n ≤ B := hB (show n ∈ terms from ⟨hn,valid k⟩)
    omega
  by_contra hnp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hs : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hb : 99*p^2+37 ≤ 235*100^k := by omega
  have hc : 235*100^k ≡ 37 [MOD 99*p] := by
    rw [← he]
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega),Nat.add_sub_cancel]
    exact Nat.mul_dvd_mul_left 99 (Nat.minFac_dvd n)
  by_cases e : p=2 ∨ p=5 ∨ (99*p).totient ∣ k
  · exact small k p (by omega) hp e hc
  push Not at e
  exact h p hp hb e.1 e.2.1 e.2.2 ((fold_exp hp e.1 e.2.1 k).trans hc)

end OMA.R_oeis_a211682_R1
