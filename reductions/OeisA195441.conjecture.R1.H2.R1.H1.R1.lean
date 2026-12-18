import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1

-- Reduction OeisA195441.conjecture.R1.H2.R1.H1.R1 of step OeisA195441.conjecture.R1.H2.R1.H1
-- Credit: @EN1AK

/-!
The generic smooth-neighbour case follows by writing `q-2` in the base
given by the largest prime factor of `q+1` or `q+2`.  In the first case the
only remaining quotient has the form `1+p^j`; in the second it has the form
`1+r^i+r^j`.  Purely binary and ternary neighbours are separate sparse cases.
-/

namespace OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1

private lemma ofDigits_zero_sum {b : ℕ} (L : List ℕ) (h : L.sum = 0) :
    Nat.ofDigits b L = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.sum_cons, Nat.add_eq_zero_iff] at h
    simp [Nat.ofDigits_cons, h.1, ih h.2]

private lemma digit_sum_pos {b n : ℕ} (hn : 0 < n) :
    0 < (b.digits n).sum := by
  by_contra! hz
  have hh := ofDigits_zero_sum (b := b) _ (Nat.eq_zero_of_le_zero hz)
  rw [Nat.ofDigits_digits] at hh
  omega

private lemma power_of_one_digit_sum {b n : ℕ}
    (h : (b.digits n).sum = 1) : ∃ e : ℕ, n = b ^ e := by
  suffices aux : ∀ L : List ℕ, L.sum = 1 → ∃ e : ℕ, Nat.ofDigits b L = b ^ e by
    simpa only [Nat.ofDigits_digits] using aux (b.digits n) h
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.sum_cons, Nat.ofDigits_cons]
    intro hx
    by_cases h0 : x = 0
    · obtain ⟨e, he⟩ := ih (by omega)
      exact ⟨e + 1, by simp [h0, he, pow_succ']⟩
    · exact ⟨0, by rw [ofDigits_zero_sum L (by omega)]; simp; omega⟩

private lemma two_powers_of_digit_sum_two {b n : ℕ}
    (hs : (b.digits n).sum = 2) : ∃ i j : ℕ, n = b^i + b^j := by
  have expand (L : List ℕ) : ∃ E : List ℕ, E.length = L.sum ∧
      (E.map (fun i => b^i)).sum = Nat.ofDigits b L := by
    induction L with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons d L ih =>
      obtain ⟨E, hlen, hval⟩ := ih
      refine ⟨List.replicate d 0 ++ E.map (· + 1), by simp [hlen], ?_⟩
      simp only [List.map_append, List.map_replicate, pow_zero, List.sum_append,
        List.sum_replicate, smul_eq_mul, Nat.mul_one, Nat.ofDigits_cons,
        List.map_map]
      congr 1
      rw [← hval]
      clear hlen hval
      induction E with
      | nil => simp
      | cons i E ih => simp_all [pow_succ', Nat.mul_add, Function.comp_def]
  obtain ⟨E, hlen, hval⟩ := expand (b.digits n)
  rw [hs] at hlen
  rw [Nat.ofDigits_digits] at hval
  obtain ⟨i, j, rfl⟩ : ∃ i j : ℕ, E = [i,j] := by
    rcases E with _ | ⟨i,E⟩ <;> simp_all
    rcases E with _ | ⟨j,E⟩ <;> simp_all
  exact ⟨i, j, by simpa using hval.symm⟩

/-- The purely binary neighbour case. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 61 < q → q % 30 = 1 →
    Nat.maxPrimeFac (q+1) = 2 →
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ q-1 ∧ p ≤ (p.digits (q-2)).sum

/-- The one-power odd neighbour case, where `q+1 = p*(1+p^j)`. -/
def H2 : Prop :=
  ∀ q p j : ℕ, q.Prime → 61 < q → q % 30 = 1 →
    p.Prime → p = Nat.maxPrimeFac (q+1) → q+1 = p*(p^j+1) →
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ q-1 ∧ p ≤ (p.digits (q-2)).sum

/-- The purely ternary neighbour case. -/
def H3 : Prop :=
  ∀ q : ℕ, q.Prime → 61 < q → q % 30 = 1 →
    Nat.maxPrimeFac (q+2) = 3 →
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ q-1 ∧ p ≤ (p.digits (q-2)).sum

/-- The two-power neighbour case, where `q+2 = r*(1+r^i+r^j)`. -/
def H4 : Prop :=
  ∀ q r i j : ℕ, q.Prime → 61 < q → q % 30 = 1 →
    r.Prime → 5 ≤ r → r = Nat.maxPrimeFac (q+2) →
    q+2 = r*(r^i+r^j+1) →
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ q-1 ∧ p ≤ (p.digits (q-2)).sum

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA195441_conjecture_R1_H2_R1.H1 := by
  intro hbin hone htern htwo q hq hq61 hqmod hs
  have hqodd : q % 2 = 1 := by omega
  rcases hs with hs | hs
  · let p := Nat.maxPrimeFac (q+1)
    let m := (q+1)/p
    have hp : p.Prime := by
      dsimp [p]
      exact Nat.prime_maxPrimeFac_of_one_lt _ (by omega)
    have hpd : p ∣ q+1 := by
      dsimp [p]
      exact Nat.maxPrimeFac_dvd
    have hprod : m*p = q+1 := Nat.div_mul_cancel hpd
    by_cases hp2 : p = 2
    · exact hbin q hq hq61 hqmod (by simpa [p] using hp2)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
    have hpm : p < m := by
      have hlt : p*p < m*p := by
        calc
          p*p = p^2 := by ring
          _ < q+1 := hs
          _ = m*p := hprod.symm
      exact (Nat.mul_lt_mul_right hp.pos).mp hlt
    have hn' : q-2 = (p-3)+p*(m-1) := by
      have hm' : m = (m-1)+1 := by omega
      calc
        q-2 = m*p-3 := by omega
        _ = p*m-3 := by rw [Nat.mul_comm]
        _ = p*((m-1)+1)-3 := by rw [← hm']
        _ = (p-3)+p*(m-1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hsum : (p.digits (q-2)).sum = p-3+(p.digits (m-1)).sum := by
      rw [hn', Nat.digits_add p hp.one_lt _ _ (by omega) (Or.inr (by omega)),
        List.sum_cons]
    have hpnot : ¬p ∣ q-1 := by
      intro hd
      have hsub := Nat.dvd_sub hpd hd
      have he : q+1-(q-1) = 2 := by omega
      rw [he] at hsub
      have := Nat.le_of_dvd (by omega : 0 < 2) hsub
      omega
    by_cases hm3 : 3 ≤ (p.digits (m-1)).sum
    · exact ⟨p, hp, hpnot, by omega⟩
    have hpodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
    have hmeven : m % 2 = 0 := by
      have hh := congrArg (fun n : ℕ => n % 2) hprod
      rw [Nat.mul_mod, hpodd] at hh
      omega
    have hmodd : (m-1) % 2 = 1 := by omega
    have hc := Nat.modEq_digits_sum 2 p hpodd (m-1)
    change (m-1) % 2 = (p.digits (m-1)).sum % 2 at hc
    have hspos : 0 < (p.digits (m-1)).sum := digit_sum_pos (by omega)
    have hsum1 : (p.digits (m-1)).sum = 1 := by omega
    obtain ⟨j, hj⟩ := power_of_one_digit_sum hsum1
    refine hone q p j hq hq61 hqmod hp (by rfl) ?_
    have hmeq : m = p^j+1 := by omega
    calc
      q+1 = m*p := hprod.symm
      _ = (p^j+1)*p := by rw [← hmeq]
      _ = p*(p^j+1) := Nat.mul_comm _ _
  · let r := Nat.maxPrimeFac (q+2)
    let m := (q+2)/r
    have hr : r.Prime := by
      dsimp [r]
      exact Nat.prime_maxPrimeFac_of_one_lt _ (by omega)
    have hrd : r ∣ q+2 := by
      dsimp [r]
      exact Nat.maxPrimeFac_dvd
    have hprod : m*r = q+2 := Nat.div_mul_cancel hrd
    by_cases hr3 : r = 3
    · exact htern q hq hq61 hqmod (by simpa [r] using hr3)
    have hr2 : r ≠ 2 := by
      intro he
      rw [he] at hrd
      have : (q+2) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hrd
      omega
    have hrodd : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left hr2
    have hr5 : 5 ≤ r := by have := hr.two_le; omega
    have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hrd) hr.pos
    have hrm : r < m := by
      have hlt : r*r < m*r := by
        calc
          r*r = r^2 := by ring
          _ < q+2 := hs
          _ = m*r := hprod.symm
      exact (Nat.mul_lt_mul_right hr.pos).mp hlt
    have hn' : q-2 = (r-4)+r*(m-1) := by
      have hm' : m = (m-1)+1 := by omega
      calc
        q-2 = m*r-4 := by omega
        _ = r*m-4 := by rw [Nat.mul_comm]
        _ = r*((m-1)+1)-4 := by rw [← hm']
        _ = (r-4)+r*(m-1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hsum : (r.digits (q-2)).sum = r-4+(r.digits (m-1)).sum := by
      rw [hn', Nat.digits_add r hr.one_lt _ _ (by omega) (Or.inr (by omega)),
        List.sum_cons]
    have hrnot : ¬r ∣ q-1 := by
      intro hd
      have hsub := Nat.dvd_sub hrd hd
      have he : q+2-(q-1) = 3 := by omega
      rw [he] at hsub
      have := Nat.le_of_dvd (by omega : 0 < 3) hsub
      omega
    by_cases hm4 : 4 ≤ (r.digits (m-1)).sum
    · exact ⟨r, hr, hrnot, by omega⟩
    have hmodd : m % 2 = 1 := by
      have hh := congrArg (fun n : ℕ => n % 2) hprod
      rw [Nat.mul_mod, hrodd] at hh
      omega
    have hmeven : (m-1) % 2 = 0 := by omega
    have hc := Nat.modEq_digits_sum 2 r hrodd (m-1)
    change (m-1) % 2 = (r.digits (m-1)).sum % 2 at hc
    have hspos : 0 < (r.digits (m-1)).sum := digit_sum_pos (by omega)
    have hsum2 : (r.digits (m-1)).sum = 2 := by omega
    obtain ⟨i, j, hij⟩ := two_powers_of_digit_sum_two hsum2
    refine htwo q r i j hq hq61 hqmod hr hr5 (by rfl) ?_
    have hmeq : m = r^i+r^j+1 := by omega
    calc
      q+2 = m*r := hprod.symm
      _ = (r^i+r^j+1)*r := by rw [← hmeq]
      _ = r*(r^i+r^j+1) := Nat.mul_comm _ _

end OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1
