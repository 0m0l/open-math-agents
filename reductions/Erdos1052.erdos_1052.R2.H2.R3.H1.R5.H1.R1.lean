import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5

/-! Removing the prime seed preserves the set of Mersenne factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1

/-- Cancelling a seed from the denominator and its odd shift from the
numerator preserves a squarefree Mersenne numerator. -/
def H1 : Prop :=
  ∀ (a d f y : ℕ), 0 < a → 0 < d → 0 < f →
    let x := 2 ^ (a+1) + 1
    let h := 2 ^ a + 1
    let D := d*x
    let F := f*h
    D / D.gcd F = x → F / D.gcd F = y →
    (∀ q ∈ y.primeFactors, 3 < q ∧ ordCompl[2] (1+q) = 1) →
    d / d.gcd f = h ∧ f / d.gcd f = y

/-- Count Mersenne factors after the Fermat prime has been removed.
The reduced denominator is now one more than a power of two, and
doubling it and subtracting one recovers the missing prime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (U : Finset ℕ) (a : ℕ),
      let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
      let d := c * ∏ p ∈ U, p
      let f := ordCompl[2] σ * ∏ p ∈ U, ordCompl[2] (1+p)
      let y := f / d.gcd f
      let Q := y.primeFactors
      let V := U ∪ Q
      let x := 2^(a+1)+1
      4 ≤ a → d / d.gcd f = 2^a+1 → x.Prime → ¬x ∣ c →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r*r ∣ 1+x → r ∣ c) →
      σ.factorization 2 + (∑ p ∈ V, (1+p).factorization 2) = a+1 →
      (∀ p ∈ U, p = 3 ∨ ordCompl[2] (1+p) ≠ 1) →
      (∀ q ∈ Q, 3 < q ∧ ordCompl[2] (1+q) = 1) →
      y = (∏ q ∈ Q, q) → Disjoint U Q → x ∉ V →
      V ⊆ Finset.Icc 3 (x*σ) →
      (∀ p ∈ V, p.Prime ∧ ¬p ∣ (x-1)*c) → Q.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5.H1 := by
  classical
  intro cancel count c hc powerful
  obtain ⟨K, hK⟩ := count c hc powerful
  let σ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨max K (c*σ+1), ?_⟩
  intro T
  let D := c * ∏ p ∈ T, p
  let F := ordCompl[2] σ * ∏ p ∈ T, ordCompl[2] (1+p)
  let x := D / D.gcd F
  let y := F / D.gcd F
  let Q := y.primeFactors
  let V := T ∪ Q
  let w := σ.factorization 2 + ∑ p ∈ V, (1+p).factorization 2
  dsimp only
  intro xp sieve hw form ht hq hy dis size box primes
  change Q.card ≤ _
  change 6 ≤ w at hw
  change x = 2^(w-1)+1 at form
  change V ⊆ Finset.Icc 3 (x*σ) at box
  by_cases xc : x ∣ c
  · have le := Nat.le_of_dvd hc.pos xc
    have sub : Q ⊆ Finset.range (c*σ+1) := by
      intro q h
      have upper := (Finset.mem_Icc.mp (box (Finset.mem_union_right T h))).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (upper.trans (Nat.mul_le_mul_right σ le)))
    exact (Finset.card_le_card sub).trans (by simp)
  have xd : x ∣ D := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left D F)
  obtain ⟨p, hp, hxp⟩ := (xp.prime.dvd_finsetProd_iff _).mp ((xp.dvd_mul.mp xd).resolve_left xc)
  have pe : p = x := ((primes p (Finset.mem_union_left _ hp)).1.dvd_iff_eq xp.ne_one).mp hxp
  have xT : x ∈ T := pe ▸ hp
  let U := T.erase x
  let d := c * ∏ p ∈ U, p
  let f := ordCompl[2] σ * ∏ p ∈ U, ordCompl[2] (1+p)
  let a := w-2
  have ha : 4 ≤ a := by dsimp [a]; omega
  have aw : a+1 = w-1 := by dsimp [a]; omega
  have xf : x = 2^(a+1)+1 := by rw [aw]; exact form
  have sh : 1+x = 2^(1:ℕ)*(2^a+1) := by rw [xf, pow_succ (2:ℕ) a]; ring
  have oddh : ¬2 ∣ 2^a+1 := by
    have e : Even ((2 : ℕ)^a) := even_two.pow_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨j,hj⟩ := e
    omega
  have oddShift : ordCompl[2] (1+x) = 2^a+1 := by
    rw [sh, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
    exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr oddh)
  have valShift : (1+x).factorization 2 = 1 := by
    rw [sh, Nat.factorization_mul (by decide) (by positivity),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd oddh, add_zero]
  have de : d*x = D := by
    dsimp [d,D,U]
    rw [mul_assoc, mul_comm _ x, Finset.mul_prod_erase T (fun p : ℕ => p) xT]
  have fe : f*(2^a+1) = F := by
    dsimp [f,F,U]
    rw [mul_assoc, ← oddShift, mul_comm _ (ordCompl[2] (1+x)), Finset.mul_prod_erase T (fun p : ℕ => ordCompl[2] (1+p)) xT]
  have dp : 0 < d := Nat.mul_pos hc.pos (Finset.prod_pos fun p hp =>
    (primes p (Finset.mem_union_left _ (Finset.mem_of_mem_erase hp))).1.pos)
  have fp : 0 < f := Nat.mul_pos (Nat.ordCompl_pos 2
    ((Finset.prod_pos fun p (_ : p ∈ c.primeFactors) => by positivity :
      0 < ∏ p ∈ c.primeFactors, (1+p^c.factorization p))).ne')
    (Finset.prod_pos fun p _ => Nat.ordCompl_pos 2 (by omega))
  obtain ⟨hd, hf⟩ := cancel a d f y (by omega) dp fp
    (by rw [← xf, de, fe]) (by rw [← xf, de, fe]) hq
  have sub : U ∪ Q ⊆ V := Finset.union_subset_union_left (Finset.erase_subset _ _)
  have xQ : x ∉ Q := fun h => Finset.disjoint_left.mp dis xT h
  have xV : x ∉ U ∪ Q := by simp [U,xQ]
  have ins : insert x (U ∪ Q) = V := by rw [← Finset.insert_union, Finset.insert_erase xT]
  have led : σ.factorization 2 + (∑ p ∈ U ∪ Q, (1+p).factorization 2) = a+1 := by
    have eqn : w = σ.factorization 2 + (1 + ∑ p ∈ U ∪ Q, (1+p).factorization 2) := by
      dsimp only [w]
      rw [← ins, Finset.sum_insert xV, valShift]
    omega
  apply le_trans _ (le_max_left K _)
  have useK := hK U a
  dsimp only at useK
  change f / d.gcd f = y at hf
  rw [hf, ← xf] at useK
  exact useK ha hd xp xc ((sieve x (Nat.mem_primeFactors.mpr ⟨xp,dvd_rfl,xp.ne_zero⟩)).resolve_left xc)
    led (fun p hp => ht p (Finset.mem_of_mem_erase hp)) hq hy
    (dis.mono_left (Finset.erase_subset _ _)) xV (sub.trans box) (fun p h => primes p (sub h))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R5_H1_R1
