import OMAReductions.R_oeis_a352976_R1_H1_R1

/-!
# Unbounded prime terms in A352976

Credit: @PythonProgrammer77. The multiple-occurrence argument generalizes
@7fff-zip's proof in the merged first reduction. The target is due to @ordinarybob.
-/

namespace OMA.A352976PrimeTerms
open OMA.S_oeis_a352976 OMA.R_oeis_a352976_R1

/-- Generalization of @7fff-zip’s inf_multiples proof in the merged A352976 reduction. Its argument uses only positivity of the modulus. -/
private theorem multiple_any (p : ℕ) (hp : 0 < p) : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ p ∣ a n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N, hN⟩ := hcon
  -- every multiple of `p` that is a term is at most `T`
  set T := (Finset.range N).sup a with hT
  have hTle : ∀ i, i < N → a i ≤ T := fun i hi => Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
  set C := p * (T + 1) with hC
  have hCpos : 0 < C := Nat.mul_pos hp (by omega)
  -- the next term is at most `C * q` for every prime `q` dividing the reference value
  have key : ∀ n, 1 ≤ n → ∀ q : ℕ, q.Prime → q ∣ max (a n) (a (n + 1)) → a (n + 2) ≤ C * q := by
    intro n hn q hq hdvd
    apply le_of_cand n (C * q) hn (Nat.mul_pos hCpos hq.pos)
    · intro i hi heq
      rcases Nat.lt_or_ge i N with h | h
      · have h1 := hTle i h
        have h2 : T + 1 ≤ C * q := by
          have : 1 ≤ p * q := Nat.mul_pos hp hq.pos
          calc T + 1 = (T + 1) * 1 := by ring
            _ ≤ (T + 1) * (p * q) := Nat.mul_le_mul_left _ this
            _ = C * q := by rw [hC]; ring
        omega
      · apply hN i h
        rw [heq, hC]
        exact Dvd.intro _ (by ring : p * ((T + 1) * q) = p * (T + 1) * q)
    · have hd : q ∣ Nat.gcd (C * q) (max (a n) (a (n + 1))) := Nat.dvd_gcd (dvd_mul_left q C) hdvd
      have hpos : 0 < Nat.gcd (C * q) (max (a n) (a (n + 1))) :=
        Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hCpos hq.pos)
      exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd hpos hd)
  obtain ⟨K, hK⟩ := a_large (C * C)
  -- from index `K + 1` on, the reference value never increases
  have step : ∀ n, K + 1 ≤ n → a (n + 2) ≤ max (a n) (a (n + 1)) := by
    intro n hn
    set M := max (a n) (a (n + 1)) with hM
    rcases Nat.lt_or_ge (a (n + 1)) (a (n + 2)) with hlt | hge
    swap
    · exact le_trans hge (le_max_right _ _)
    have hbig : C * C < a (n + 2) := hK _ (by omega)
    have hbig3 : C * C < a (n + 3) := hK _ (by omega)
    have h2 : a (n + 2) ≠ 1 := by nlinarith
    -- the least prime factor of `a (n + 2)` exceeds `C`
    have hq' : C < Nat.minFac (a (n + 2)) := by
      have hk : a (n + 3) ≤ C * Nat.minFac (a (n + 2)) := key (n + 1) (by omega) _ (Nat.minFac_prime h2)
        (by rw [max_eq_right (le_of_lt hlt)]; exact Nat.minFac_dvd _)
      by_contra hle
      have : C * Nat.minFac (a (n + 2)) ≤ C * C := Nat.mul_le_mul_left _ (Nat.le_of_not_lt hle)
      omega
    have hg := gcd_gt n (by omega)
    set g := Nat.gcd (a (n + 2)) M with hgdef
    have hg1 : g ≠ 1 := by omega
    set r := Nat.minFac g with hr
    have hrp : r.Prime := Nat.minFac_prime hg1
    have hra : r ∣ a (n + 2) := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
    have hrM : r ∣ M := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
    have hMpos : 0 < M := lt_of_lt_of_le (a_pos n (by omega)) (le_max_left _ _)
    have hM1 : M ≠ 1 := by
      have : C * C < a n := hK _ (by omega)
      have : a n ≤ M := le_max_left _ _
      nlinarith
    have hkq := key n (by omega) _ (Nat.minFac_prime hM1) (Nat.minFac_dvd M)
    have hqr : Nat.minFac M ≤ r := Nat.minFac_le_of_dvd hrp.two_le hrM
    obtain ⟨m, hm⟩ := hra
    have hmC : m ≤ C := by
      have h1 : r * m ≤ C * r := by
        calc r * m = a (n + 2) := hm.symm
          _ ≤ C * Nat.minFac M := hkq
          _ ≤ C * r := Nat.mul_le_mul_left _ hqr
      have h3 : r * m ≤ r * C := by rw [Nat.mul_comm r C]; exact h1
      exact Nat.le_of_mul_le_mul_left h3 hrp.pos
    have hm1 : m = 1 := by
      by_contra hne
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, Nat.mul_zero] at hm; omega
        · exact h0
      have : Nat.minFac (a (n + 2)) ≤ m :=
        Nat.minFac_le_of_dvd (by omega) (Dvd.intro_left r hm.symm)
      omega
    rw [hm1, Nat.mul_one] at hm
    rw [hm]
    exact Nat.le_of_dvd hMpos hrM
  have mono : ∀ n, K + 1 ≤ n → max (a n) (a (n + 1)) ≤ max (a (K + 1)) (a (K + 2)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_refl _
    | succ n hn ih =>
      exact le_trans (max_le (le_max_right _ _) (step n hn)) ih
  obtain ⟨L, hL⟩ := a_large (max (a (K + 1)) (a (K + 2)))
  have h1 := hL (max L (K + 1)) (le_max_left _ _)
  have h2 := mono (max L (K + 1)) (le_max_right _ _)
  have h3 : a (max L (K + 1)) ≤ max (a (max L (K + 1))) (a (max L (K + 1) + 1)) := le_max_left _ _
  omega



private noncomputable abbrev refAt (n : ℕ) := max (a n) (a (n+1))

private theorem ref_two {n : ℕ} (hn : 1 ≤ n) : 2 ≤ refAt n := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  simpa [refAt,max_comm,Nat.add_assoc] using two_le_max k

/-- A larger value preceding x could only have been chosen using a reference coprime to x. -/
private theorem skipped {n j : ℕ} (hn : 1 ≤ n) (hj : n+2 < j) (small : a j < a (n+2)) :
    (a j).Coprime (refAt n) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  have unused : a j ∉ terms k := by
    rw [mem_terms]
    rintro ⟨i,_,hi,eq⟩
    have := a_injective eq
    omega
  by_contra bad
  have gcdpos := Nat.gcd_pos_of_pos_left (refAt (k+1)) (a_pos j (by omega))
  have gt : 1 < Nat.gcd (a j) (refAt (k+1)) := by
    change Nat.gcd _ _ ≠ 1 at bad
    omega
  have better := (spec_aux k (two_le_max k)).2.2.2 (a j) (a_pos j (by omega)) unused
  simp only [refAt,max_comm (a (k+1))] at gt
  exact (Nat.not_le_of_gt small) (better gt)

/-- The smallest prime divisor of a reference occurs as a term. -/
private theorem min_prime_occurs {n : ℕ} (hn : 1 ≤ n) :
    ∃ i, 1 ≤ i ∧ a i = (refAt n).minFac := by
  let m := refAt n
  let q := m.minFac
  have hm : 2 ≤ m := ref_two hn
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hq : q ∣ m := Nat.minFac_dvd m
  by_contra! omitted
  have pos : 0 < a (n+2) := a_pos _ (by omega)
  have g := gcd_gt n hn
  have sub : q ≤ Nat.gcd (a (n+2)) m := Nat.minFac_le_of_dvd g (Nat.gcd_dvd_right _ _)
  have lo := sub.trans (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _))
  have hi := le_of_cand n q hn hp.pos omitted (by rw [Nat.gcd_eq_left hq]; exact hp.one_lt)
  exact omitted (n+2) (by omega) (le_antisymm hi lo)

/-- If p eventually divides no reference, arbitrarily late references are coprime to any fixed D. -/
private theorem coprime_late {p : ℕ} (hp : 0 < p)
    (miss : ∃ B : ℕ, ∀ n, B ≤ n → ¬ p ∣ refAt n) (D : ℕ) (hD : 0 < D) (T : ℕ) :
    ∃ t, T < t ∧ 1 ≤ t ∧ D.Coprime (refAt t) := by
  obtain ⟨B,hB⟩ := miss
  obtain ⟨j,hj,div⟩ := multiple_any (p*D) (Nat.mul_pos hp hD) (max B T+5)
  have bmax : B ≤ max B T := le_max_left ..
  have tmax : T ≤ max B T := le_max_right ..
  have prev : a j < a (j-1) := by
    by_contra! le
    apply hB (j-1) (by omega)
    rw [refAt,show j-1+1=j by omega,max_eq_right le]
    exact (dvd_mul_right p D).trans div
  have sq : (a j).Coprime (refAt (j-3)) := skipped (by omega) (by omega)
    (by rwa [show j-3+2=j-1 by omega])
  exact ⟨j-3,by omega,by omega,sq.coprime_dvd_left ((dvd_mul_left D p).trans div)⟩

/-- Prime terms in A352976 are unbounded. -/
theorem prime_terms (B : ℕ) : ∃ i, 1 ≤ i ∧ (a i).Prime ∧ B < a i := by
  obtain ⟨p,hpB,hp⟩ := Nat.exists_infinite_primes (B+1)
  by_cases active : ∀ T : ℕ, ∃ n, T ≤ n ∧ p ∣ refAt n
  · obtain ⟨i,hi,eq⟩ := all_multiples p hp active 1 (by decide)
    rw [Nat.mul_one] at eq
    exact ⟨i,hi,eq ▸ hp,by omega⟩
  · push Not at active
    obtain ⟨t,_,ht,hcop⟩ := coprime_late hp.pos active B.factorial (Nat.factorial_pos _) 0
    let q := (refAt t).minFac
    have rt := ref_two ht
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have large : B < q := by
      by_contra! le
      have d := Nat.dvd_gcd (Nat.dvd_factorial hq.pos le) (Nat.minFac_dvd (refAt t))
      exact hq.not_dvd_one (hcop ▸ d)
    obtain ⟨i,hi,eq⟩ := min_prime_occurs ht
    exact ⟨i,hi,eq ▸ hq,eq ▸ large⟩

end OMA.A352976PrimeTerms

theorem OMA.solution : OMA.R_oeis_a352976_R1_H1_R1.H1 :=
  OMA.A352976PrimeTerms.prime_terms
