import OMAReductions.R_oeis_a399797_R1
import Mathlib

/-!
The multiplier-two orbit reduces to inputs at least 31 that begin with five
prime values. An odd composite has an even factor-pair sum, and the next sum
is at most half that value plus two. This guarantees descent if the first
composite occurs at 8p+7 or 16p+15, using the preceding primes to exclude
small divisors. We also prove descent from composite starting values and
check all starting values up to 30.
-/

namespace OMA.R_oeis_a399797_R1_H1_R1

open OMA.S_oeis_a399797

private def update (n best d : ℕ) : ℕ :=
  if n % d = 0 then min best (d + n / d) else best

private theorem update_le (n best d : ℕ) : update n best d ≤ best := by
  unfold update
  split <;> omega

private theorem fold_le (n best : ℕ) (ds : List ℕ) : ds.foldl (update n) best ≤ best := by
  induction ds generalizing best with
  | nil => rfl
  | cons d tail ih => exact (ih _).trans (update_le n best d)

private theorem fold_witness {n d : ℕ} (ds : List ℕ) (best : ℕ)
    (hd : d ∈ ds) (div : d ∣ n) : ds.foldl (update n) best ≤ d + n / d := by
  induction ds generalizing best with
  | nil => simp at hd
  | cons a tail ih =>
    rcases List.mem_cons.mp hd with rfl | h
    · change tail.foldl (update n) (update n best d) ≤ d + n/d
      exact (fold_le _ _ _).trans (by simp [update, Nat.mod_eq_zero_of_dvd div])
    · exact ih _ h

private theorem factorSum_le {n d : ℕ} (dpos : 1 ≤ d) (dle : d ≤ n) (div : d ∣ n) :
    minFactorSum n ≤ d + n / d := by
  have member : d ∈ List.range' 1 n := List.mem_range'_1.mpr ⟨dpos, by omega⟩
  exact fold_witness (List.range' 1 n) (n+1) member div

private theorem factorSum_ge_two {n : ℕ} (n2 : 2 ≤ n) : 2 ≤ minFactorSum n := by
  have fold_ge (ds : List ℕ) (dsRange : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ n) (best : ℕ) (best2 : 2 ≤ best) :
      2 ≤ ds.foldl (update n) best := by
    induction ds generalizing best with
    | nil => exact best2
    | cons d tail ih =>
      apply ih (fun e he => dsRange e (by simp [he]))
      obtain ⟨d1, dn⟩ := dsRange d (by simp)
      have q1 : 1 ≤ n / d := Nat.div_pos dn (by omega)
      simp only [update]
      split <;> omega
  apply fold_ge
  · intro d hd
    have h := List.mem_range'.mp hd
    omega
  · omega

private theorem factorSum_even {n : ℕ} (odd : Odd n) : Even (minFactorSum n) := by
  have fold_even (ds : List ℕ) (initial : ℕ) (even : Even initial) :
      Even (ds.foldl (update n) initial) := by
    induction ds generalizing initial with
    | nil => exact even
    | cons d tail ih =>
      apply ih
      unfold update
      split
      next div =>
        have product : d * (n/d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero div)
        have factors : Odd d ∧ Odd (n/d) := Nat.odd_mul.mp (product.symm ▸ odd)
        rcases le_total initial (d+n/d) with a | b
        · rwa [min_eq_left a]
        · rw [min_eq_right b]
          exact factors.1.add_odd factors.2
      next => exact even
  exact fold_even _ _ (odd.add_odd odd_one)

private theorem composite_pair {n : ℕ} (n2 : 2 ≤ n) (notPrime : ¬ n.Prime) :
    ∃ d q : ℕ, d.Prime ∧ d ≤ q ∧ n = d*q ∧ minFactorSum n ≤ d+q := by
  let d := n.minFac
  let q := n/d
  have hp : d.Prime := Nat.minFac_prime (by omega)
  have hd := hp.two_le
  have div : d ∣ n := Nat.minFac_dvd n
  have eq : d*q = n := Nat.mul_div_cancel' div
  have square : d^2 ≤ n := Nat.minFac_sq_le_self (by omega) notPrime
  have dq : d ≤ q := by
    by_contra! h
    have lt := Nat.mul_lt_mul_of_pos_left h (show 0 < d by omega)
    rw [eq, ← pow_two] at lt
    omega
  exact ⟨d,q,hp,dq,eq.symm,factorSum_le (by omega) (Nat.le_of_dvd (by omega) div) div⟩

private theorem factorSum_scaled {n d q k : ℕ} (kd : k ≤ d) (dq : d ≤ q)
    (product : n = d*q) (sums : minFactorSum n ≤ d+q) : k * minFactorSum n ≤ n + k^2 := by
  have nonneg : 0 ≤ ((d : ℤ)-k) * ((q : ℤ)-k) := mul_nonneg (by omega) (by omega)
  have productZ : (n : ℤ) = (d : ℤ)*q := by exact_mod_cast product
  have bound : (k : ℤ)*((d : ℤ)+q) ≤ (n : ℤ)+(k : ℤ)^2 := by nlinarith
  exact (Nat.mul_le_mul_left k sums).trans (by exact_mod_cast bound)

private def reaches (n : ℕ) : Prop :=
  ∃ t : ℕ, (step 2)^[t] n = 4 ∨ (step 2)^[t] n = 5

private theorem reaches_previous {n : ℕ} (h : reaches (step 2 n)) : reaches n := by
  obtain ⟨t, hit⟩ := h
  exact ⟨t+1, by simpa only [Function.iterate_succ_apply] using hit⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem small_orbits : ∀ n : Fin 31, 2 ≤ n.val →
    ∃ t : Fin 20, (step 2)^[t.val] n.val = 4 ∨ (step 2)^[t.val] n.val = 5 := by
  decide +kernel

/-- The first composite is `32p+31` and the next even value does not guarantee descent. -/
def H1 : Prop := ∀ p : ℕ, 31 ≤ p → p.Prime → p % 3 = 2 →
  (2*p+1).Prime → (4*p+3).Prime → (8*p+7).Prime → (16*p+15).Prime → p % 5 = 4 →
  ¬ (32*p+31).Prime → p ≤ 2 + minFactorSum (32*p+31) / 2 →
  ∃ t : ℕ, (step 2)^[t] (minFactorSum (32*p+31)) = 4 ∨ (step 2)^[t] (minFactorSum (32*p+31)) = 5

/-- The first six affine values are prime. -/
def H2 : Prop := ∀ p : ℕ, 31 ≤ p → p.Prime → p % 3 = 2 →
  (2*p+1).Prime → (4*p+3).Prime → (8*p+7).Prime → (16*p+15).Prime → p % 5 = 4 →
  (32*p+31).Prime →
  ∃ t : ℕ, (step 2)^[t] p = 4 ∨ (step 2)^[t] p = 5

theorem main : H1 → H2 → OMA.R_oeis_a399797_R1.H1 := by
  intro firstComposite longerChain n
  change 2 ≤ n → reaches n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro n2
    by_cases small : n < 31
    · obtain ⟨t, hit⟩ := small_orbits ⟨n,small⟩ n2
      exact ⟨t.val, hit⟩
    have lower : 31 ≤ n := by omega
    have descend (m : ℕ) (m2 : 2 ≤ m) (composite : ¬ m.Prime) (drop : minFactorSum m < n) :
        reaches m := by
      apply reaches_previous
      rw [step, if_neg composite]
      exact ih _ drop (factorSum_ge_two m2)
    have bounce (m : ℕ) (m2 : 2 ≤ m) (odd : Odd m) (composite : ¬ m.Prime)
        (drop : 2 + minFactorSum m / 2 < n) : reaches m := by
      apply reaches_previous
      rw [step, if_neg composite]
      let s := minFactorSum m
      have s2 : 2 ≤ s := factorSum_ge_two m2
      change reaches s
      by_cases small : s = 2
      · exact ih s (by omega) s2
      · have even : Even s := factorSum_even odd
        have notPrime : ¬ s.Prime := fun p => by
          rcases p.eq_two_or_odd with h | h
          · exact small h
          · have zero := Nat.mod_eq_zero_of_dvd even.two_dvd
            omega
        have sumBound := factorSum_le (n := s) (d := 2) (by decide) s2 even.two_dvd
        exact descend s s2 notPrime (sumBound.trans_lt drop)
    by_cases prime : n.Prime
    · by_cases next : (2*n+1).Prime
      · by_cases third : (4*n+3).Prime
        · have nmod : n % 3 = 2 := by
            have nNot : ¬ 3 ∣ n := fun div => by
              rcases prime.eq_one_or_self_of_dvd 3 div with h | h <;> omega
            have nextNot : ¬ 3 ∣ 2*n+1 := fun div => by
              rcases next.eq_one_or_self_of_dvd 3 div with h | h <;> omega
            omega
          have afterThree (rest : reaches (8*n+7)) : reaches n := by
            apply reaches_previous
            rw [step, if_pos prime]
            apply reaches_previous
            rw [step, if_pos next, show 2*(2*n+1)+1 = 4*n+3 by omega]
            apply reaches_previous
            rw [step, if_pos third, show 2*(4*n+3)+1 = 8*n+7 by omega]
            exact rest
          by_cases fourth : (8*n+7).Prime
          · have indivisible {p : ℕ} (pPrime : p.Prime) (bound : 7 < p) (d : ℕ)
                (dRange : 2 ≤ d ∧ d ≤ 7) : ¬ d ∣ p := fun div => by
              rcases pPrime.eq_one_or_self_of_dvd d div with h | h <;> omega
            have notZero : n % 5 ≠ 0 := fun h =>
              indivisible prime (by omega) 5 (by decide) (Nat.dvd_of_mod_eq_zero h)
            have notOne : n % 5 ≠ 1 := fun h => indivisible fourth (by omega) 5 (by decide) (by omega)
            have notTwo : n % 5 ≠ 2 := fun h => indivisible next (by omega) 5 (by decide) (by omega)
            have notThree : n % 5 ≠ 3 := fun h => indivisible third (by omega) 5 (by decide) (by omega)
            have modFive : n % 5 = 4 := by omega
            have afterFour (rest : reaches (16*n+15)) : reaches n := by
              apply afterThree
              apply reaches_previous
              rw [step, if_pos fourth, show 2*(8*n+7)+1 = 16*n+15 by omega]
              exact rest
            by_cases fifth : (16*n+15).Prime
            · by_cases sixth : (32*n+31).Prime
              · exact longerChain n lower prime nmod next third fourth fifth modFive sixth
              · have reached : reaches (32*n+31) := by
                  by_cases bound : 2 + minFactorSum (32*n+31) / 2 < n
                  · exact bounce _ (by omega) (by rw [Nat.odd_iff]; omega) sixth bound
                  · apply reaches_previous
                    rw [step, if_neg sixth]
                    exact firstComposite n lower prime nmod next third fourth fifth modFive sixth (by omega)
                apply afterFour
                apply reaches_previous
                rw [step, if_pos fifth, show 2*(16*n+15)+1 = 32*n+31 by omega]
                exact reached
            · obtain ⟨d,q,dp,dq,prod,estimate⟩ := composite_pair (n := 16*n+15) (by omega) fifth
              have d11 : 11 ≤ d := by
                by_contra! small
                have smallPrime : ∀ r : Fin 11, r.val.Prime → r.val = 2 ∨ r.val = 3 ∨ r.val = 5 ∨ r.val = 7 := by
                  decide +kernel
                have options : d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7 := smallPrime ⟨d,small⟩ dp
                rcases options with h | h | h | h
                · subst d; omega
                · subst d; omega
                · subst d; omega
                · subst d
                  exact indivisible next (by omega) 7 (by decide) (by omega)
              have scaled := factorSum_scaled d11 dq prod estimate
              exact afterFour (bounce _ (by omega) (by rw [Nat.odd_iff]; omega) fifth (by omega))
          · obtain ⟨d,q,dp,dq,prod,estimate⟩ := composite_pair (n := 8*n+7) (by omega) fourth
            have d5 : 5 ≤ d := by
              by_contra! small
              have smallPrime : ∀ r : Fin 5, r.val.Prime → r.val = 2 ∨ r.val = 3 := by decide +kernel
              have options : d = 2 ∨ d = 3 := smallPrime ⟨d,small⟩ dp
              rcases options with h | h <;> subst d <;> omega
            have scaled := factorSum_scaled d5 dq prod estimate
            exact afterThree (bounce _ (by omega) (by rw [Nat.odd_iff]; omega) fourth (by omega))
        · obtain ⟨d,q,dp,dq,prod,estimate⟩ := composite_pair (n := 4*n+3) (by omega) third
          have d2 := dp.two_le
          have dNot2 : d ≠ 2 := by intro eq; subst d; omega
          have dNot3 : d ≠ 3 := by
            intro eq
            subst d
            have dvd : 3 ∣ n := by omega
            rcases prime.eq_one_or_self_of_dvd 3 dvd with h | h <;> omega
          have dNot4 : d ≠ 4 := by rintro rfl; norm_num at dp
          have d5 : 5 ≤ d := by omega
          have large : 0 ≤ ((d : ℤ)-5) * ((q : ℤ)-5) :=
            mul_nonneg (by omega) (by omega)
          have prodZ : (4*(n : ℤ)+3) = (d : ℤ)*q := by exact_mod_cast prod
          have drop : minFactorSum (4*n+3) < n := by nlinarith
          apply reaches_previous
          rw [step, if_pos prime]
          apply reaches_previous
          rw [step, if_pos next, show 2*(2*n+1)+1 = 4*n+3 by omega]
          exact descend _ (by omega) third drop
      · obtain ⟨d,q,dp,dq,prod,estimate⟩ := composite_pair (n := 2*n+1) (by omega) next
        have d2 := dp.two_le
        have d3 : 3 ≤ d := by
          by_contra! h
          have eq : d = 2 := by omega
          subst d
          omega
        have large : 0 ≤ ((d : ℤ)-3) * ((q : ℤ)-3) :=
          mul_nonneg (by omega) (by omega)
        have prodZ : (2*(n : ℤ)+1) = (d : ℤ)*q := by exact_mod_cast prod
        have drop : minFactorSum (2*n+1) < n := by nlinarith
        apply reaches_previous
        rw [step, if_pos prime]
        exact descend _ (by omega) next drop
    · obtain ⟨d,q,dp,dq,prod,estimate⟩ := composite_pair n2 prime
      have d2 := dp.two_le
      have growth : 0 ≤ ((d : ℤ)-2) * ((q : ℤ)-2) :=
        mul_nonneg (by omega) (by omega)
      have prodZ : (n : ℤ) = (d : ℤ)*q := by exact_mod_cast prod
      have drop : minFactorSum n < n := by nlinarith
      exact descend _ n2 prime drop

end OMA.R_oeis_a399797_R1_H1_R1
