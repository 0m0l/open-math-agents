import OMAReductions.R_oeis_a304822_R1

/-!
Two sparse tests for the spaced products of A304822. The largest prime
factor can cover an arbitrary input except for the explicit close-prime
pairs treated in the second test. A smaller prime power either reaches
the right residue class itself, or its double does so.
Argument and formalization by @follperson with OpenAI Codex.
Parent reduction: PR #132007.
-/

namespace PrimeCover

/-- Testing a prime power is necessary even when its spare factor is allowed to vary. -/
theorem power_of_cover {A p a : ℕ} (hA : 0 < A) (hp : p.Prime)
    (cover : ∃ s : ℕ, (s = 1 ∨ s.Prime) ∧ p^(a+1) ∣ s*A) : p^a ∣ A := by
  obtain ⟨s,hs,hd⟩ := cover
  rcases hs with rfl | hs
  · exact (pow_dvd_pow p (Nat.le_succ a)).trans (by simpa using hd)
  · have bound := (hp.pow_dvd_iff_le_factorization (mul_pos hs.pos hA).ne').1 hd
    rw [Nat.factorization_mul hs.ne_zero hA.ne', Finsupp.add_apply] at bound
    have one : s.factorization p ≤ 1 := by
      by_cases he : s = p
      · subst s; simp [hp.factorization_self]
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun h => he ((Nat.prime_dvd_prime_iff_eq hp hs).mp h).symm)]
        omega
    exact (hp.pow_dvd_iff_le_factorization hA.ne').2 (by omega)

end PrimeCover

namespace SpacedLanes

/-- A divisor reaches its own residue lane by at most one doubling. -/
theorem reachable {offset k D : ℕ}
    (hoff : offset = 0 ∨ offset = 2) (hD : 4 ≤ D)
    (hthree : ¬ 3 ∣ D) (hbound : D ≤ offset+3*k+2)
    (hregion : D%3=(offset+3*k+2)%3 ∨ 2*D≤offset+3*k+2) :
    ∃ j ≤ k, ((offset + 3*j + 2 = D) ∨ (offset + 3*j + 2 = 2*D)) ∧
      D ∣ offset + 3*j + 2 := by
  have hmod : D%3 ≠ 0 := fun h => hthree (Nat.dvd_of_mod_eq_zero h)
  have represent (v : ℕ) (hv : offset+2 ≤ v) (hvle : v ≤ offset+3*k+2)
      (hvm : v%3 = (offset+2)%3) : ∃ j ≤ k, offset+3*j+2=v := by
    refine ⟨(v-offset-2)/3, ?_, ?_⟩ <;> omega
  by_cases hm : D%3 = (offset+2)%3
  · obtain ⟨j,hj,he⟩ := represent D (by rcases hoff with rfl | rfl <;> omega) hbound hm
    exact ⟨j,hj,Or.inl he,he ▸ dvd_refl D⟩
  · have htwice : 2*D ≤ offset+3*k+2 := by
      rcases hregion with hr | hr
      · exact (hm (by omega)).elim
      · exact hr
    have hvm : (2*D)%3 = (offset+2)%3 := by
      rcases hoff with rfl | rfl <;> omega
    obtain ⟨j,hj,he⟩ := represent (2*D) (by rcases hoff with rfl | rfl <;> omega) htwice hvm
    exact ⟨j,hj,Or.inr he,he ▸ ⟨2,by omega⟩⟩


end SpacedLanes

namespace SpacedLanes

theorem test_from_powers (offset : ℕ) (hoff : offset=0 ∨ offset=2)
    (A : ℕ → ℕ) (pos : ∀ k, 0 < A k) (mono : ∀ {i j}, i ≤ j → A i ∣ A j)
    (powers : ∀ j p t : ℕ, p.Prime → 0 < t →
      (offset+3*j+2 = p^t ∨ offset+3*j+2 = 2*p^t) →
      ∃ s : ℕ, (s=1 ∨ s.Prime) ∧ offset+3*j+2 ∣ s*A j)
    (k p a : ℕ) (hp : p.Prime) (ha : 0 < a) (hthree : p ≠ 3)
    (hb : p^(a+1) ≤ offset+3*k+2)
    (hr : p^(a+1)%3 = (offset+3*k+2)%3 ∨ 2*(p^(a+1)) ≤ offset+3*k+2) :
    p^a ∣ A k := by
  have h4 : 4 ≤ p^(a+1) := calc
    4 = 2^2 := by decide
    _ ≤ p^2 := Nat.pow_le_pow_left hp.two_le 2
    _ ≤ p^(a+1) := Nat.pow_le_pow_right hp.pos (by omega)
  have h3 : ¬ 3 ∣ p^(a+1) := fun h => hthree
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow h)).symm
  obtain ⟨j,hj,shape,dvd⟩ := reachable hoff h4 h3 hb hr
  obtain ⟨s,hs,covered⟩ := powers j p (a+1) hp (by omega) shape
  exact (PrimeCover.power_of_cover (pos j) hp ⟨s,hs,dvd.trans covered⟩).trans (mono hj)

end SpacedLanes

namespace PrimeCover

private lemma double_le_of_proper_dvd {d n : ℕ} (hn : 0<n) (hd : d∣n)
    (hne : d≠n) : 2*d ≤ n := by
  obtain ⟨c, hc⟩ := hd
  have hc0 : c≠0 := by intro h; rw [h, mul_zero] at hc; omega
  have hc1 : c≠1 := by intro h; rw [h, mul_one] at hc; exact hne hc.symm
  have : 2≤c := by omega
  rw [hc]
  nlinarith

theorem lane_cover (offset : ℕ) (hoff : offset=0 ∨ offset=2)
    (A : ℕ → ℕ) (pos : ∀ k, 0<A k)
    (test : ∀ (k p a : ℕ), p.Prime → 0<a → p≠3 →
      p^(a+1) ≤ offset+3*k+2 →
      (p^(a+1)%3 = (offset+3*k+2)%3 ∨ 2*p^(a+1) ≤ offset+3*k+2) → p^a ∣ A k)
    (close : ∀ (k q p a : ℕ), q.Prime → p.Prime → q<p → p<2*q →
      p%3≠q%3 → 0<a → offset+3*k+2=q^a*p →
      ∃ s : ℕ, (s=1 ∨ s.Prime) ∧ offset+3*k+2 ∣ s*A k)
    (k : ℕ) : ∃ s : ℕ, (s=1 ∨ s.Prime) ∧ offset+3*k+2 ∣ s*A k := by
  classical
  let n := offset+3*k+2
  have hn : 0<n := by dsimp [n]; omega
  have hn1 : 1<n := by dsimp [n]; omega
  have hn3 : ¬3∣n := by
    rintro ⟨z, hz⟩
    rcases hoff with h | h <;> dsimp [n] at hz <;> omega
  have hs : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn1
  let p := n.primeFactors.max' hs
  have hpm : p ∈ n.primeFactors := Finset.max'_mem _ _
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hpn := Nat.dvd_of_mem_primeFactors hpm
  have hp3 : p≠3 := by intro h; exact hn3 (h ▸ hpn)
  by_contra hbad
  apply hbad
  refine ⟨p, Or.inr hp, ?_⟩
  change n ∣ p*A k
  apply (Nat.factorization_prime_le_iff_dvd hn.ne' (mul_ne_zero hp.ne_zero (pos k).ne')).mp
  intro q hq
  rw [Nat.factorization_mul hp.ne_zero (pos k).ne', Finsupp.add_apply]
  by_cases hqn : q∣n
  · have hval := hq.factorization_pos_of_dvd hn.ne' hqn
    have hpow : q^(n.factorization q) ∣ n :=
      (hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
    have hq3 : q≠3 := by intro h; subst q; exact hn3 hqn
    by_cases hqp : q=p
    · subst q
      have hrest : n.factorization p-1 ≤ (A k).factorization p := by
        by_cases he : 0<n.factorization p-1
        · have heq : n.factorization p-1+1 = n.factorization p := Nat.sub_add_cancel hval
          have hbound : p^(n.factorization p) ≤ n := Nat.le_of_dvd hn hpow
          have hreach : p^(n.factorization p)%3 = n%3 ∨ 2*p^(n.factorization p) ≤ n := by
            by_cases hequal : p^(n.factorization p)=n
            · exact Or.inl (congrArg (· % 3) hequal)
            · exact Or.inr (double_le_of_proper_dvd hn hpow hequal)
          have ht := test k p (n.factorization p-1) hp he hp3
            (by simpa [heq] using hbound) (by simpa [heq] using hreach)
          exact (hp.pow_dvd_iff_le_factorization (pos k).ne').mp ht
        · omega
      rw [hp.factorization_self]
      omega
    · have hqm : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
      have hql : q≤p := Finset.le_max' _ q hqm
      have hcop := ((Nat.coprime_primes hq hp).mpr hqp).pow_left (n.factorization q)
      have hprod := hcop.mul_dvd_of_dvd_of_dvd hpow hpn
      have hreach : q^(n.factorization q+1)%3 = n%3 ∨ 2*q^(n.factorization q+1) ≤ n := by
        by_cases heq : q^(n.factorization q)*p=n
        · by_cases hbig : 2*q≤p
          · right
            calc
              2*q^(n.factorization q+1) ≤ q^(n.factorization q)*p := by
                rw [pow_succ]
                nlinarith [Nat.mul_le_mul_left (q^(n.factorization q)) hbig]
              _ = n := heq
          · by_cases hmod : p%3=q%3
            · left
              calc
                q^(n.factorization q+1)%3 = (q^(n.factorization q)*q)%3 := by rw [pow_succ]
                _ = (q^(n.factorization q)*p)%3 := by
                  conv_lhs => rw [Nat.mul_mod]
                  conv_rhs => rw [Nat.mul_mod]
                  rw [hmod]
                _ = n%3 := congrArg (· % 3) heq
            · exact (hbad (close k q p (n.factorization q) hq hp (by omega)
                (by omega) hmod hval (by simpa [n] using heq.symm))).elim
        · right
          have hdbl := double_le_of_proper_dvd hn hprod heq
          rw [pow_succ]
          nlinarith [Nat.mul_le_mul_left (q^(n.factorization q)) hql]
      have hbound : q^(n.factorization q+1) ≤ n := by
        rw [pow_succ]
        exact (Nat.mul_le_mul_left _ hql).trans (Nat.le_of_dvd hn hprod)
      have ht := test k q (n.factorization q) hq hval hq3 hbound hreach
      have hv := (hq.pow_dvd_iff_le_factorization (pos k).ne').mp ht
      omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hqn]
    omega
end PrimeCover

namespace OMA.R_oeis_a304822_R1_H1_R1

/-- In each residue class, test the prime powers and their doubles. -/
def H1 : Prop := ∀ offset : ℕ, offset = 0 ∨ offset = 2 → ∀ k p t : ℕ,
    p.Prime → 0 < t → (offset + 3*k + 2 = p^t ∨ offset + 3*k + 2 = 2*p^t) →
    ∃ s : ℕ, (s = 1 ∨ s.Prime) ∧ offset + 3*k + 2 ∣ s *
      (6 * ∏ j ∈ Finset.range k,
        if (offset + 3*j + 2).Prime ∧ 5 ≤ offset + 3*j + 2 then offset + 3*j + 2 + 1 else 1)

/-- The only additional inputs needed are q^a*p for close primes in opposite classes. -/
def H2 : Prop := ∀ offset : ℕ, offset = 0 ∨ offset = 2 → ∀ k q p a : ℕ,
    q.Prime → p.Prime → q < p → p < 2*q → p%3 ≠ q%3 → 0 < a →
    offset + 3*k + 2 = q^a*p →
    ∃ s : ℕ, (s = 1 ∨ s.Prime) ∧ offset + 3*k + 2 ∣ s *
      (6 * ∏ j ∈ Finset.range k,
        if (offset + 3*j + 2).Prime ∧ 5 ≤ offset + 3*j + 2 then offset + 3*j + 2 + 1 else 1)

theorem original_iff_sparse : OMA.R_oeis_a304822_R1.H1 ↔ H1 ∧ H2 := by
  constructor
  · intro all
    exact ⟨fun o ho k _ _ _ _ _ => all o ho k,
      fun o ho k _ _ _ _ _ _ _ _ _ _ => all o ho k⟩
  · rintro ⟨powers, close⟩ offset hoff k
    let f := fun j : ℕ => if (offset+3*j+2).Prime ∧ 5 ≤ offset+3*j+2
      then offset+3*j+2+1 else 1
    let A := fun j : ℕ => 6 * ∏ i ∈ Finset.range j, f i
    have pos (j : ℕ) : 0 < A j := by
      apply Nat.mul_pos (by decide) (Finset.prod_pos _)
      intro i _
      dsimp [f]
      split <;> omega
    have mono {i j : ℕ} (h : i ≤ j) : A i ∣ A j :=
      Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono h))
    exact PrimeCover.lane_cover offset hoff A pos
      (SpacedLanes.test_from_powers offset hoff A pos mono (powers offset hoff))
      (close offset hoff) k

theorem main : H1 → H2 → OMA.R_oeis_a304822_R1.H1 :=
  fun powers close => original_iff_sparse.mpr ⟨powers, close⟩

end OMA.R_oeis_a304822_R1_H1_R1
