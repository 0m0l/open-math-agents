import OMAReductions.R_oeis_a269304_R4
import Mathlib.Tactic

-- Reduction oeis-a269304.R4.H2.R1 of step oeis-a269304.R4.H2
-- Credit: @6711335312
-- Source: https://oeis.org/A269304
-- Minimize the cofactor, not the starting value. A minimal obstruction
-- must be a strict local minimum even when all odd parents are considered.

namespace OMA.R_oeis_a269304_R4_H2_R1

open OMA.S_oeis_a269304

private theorem pull {n : ℕ} (h : ∃ i j : ℕ, (step^[i]) (step n) = (step^[j]) 1) :
    ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1 := by
  obtain ⟨i,j,h⟩ := h
  exact ⟨i+1,j,by rwa [Function.iterate_succ_apply]⟩

private theorem prime_step {p : ℕ} (hp : p.Prime) : step p = p+2 := by
  simp [step, hp.primeFactors, max_eq_right hp.one_le, Nat.div_self hp.pos]

private theorem primes (h : ∀ p : ℕ, 3 < p → p.Prime → ¬ (p+2).Prime →
    ∃ i j : ℕ, (step^[i]) p = (step^[j]) 1) {p : ℕ} (hp : p.Prime) (hl : 3 < p) :
    ∃ i j : ℕ, (step^[i]) p = (step^[j]) 1 := by
  have away (r : ℕ) (hr : r.Prime) (hlt : 3 < r) : r % 3 ≠ 0 := by
    intro hz
    have := hr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz)
    omega
  by_cases hq : (p+2).Prime
  · apply pull
    rw [prime_step hp]
    apply h _ (by omega) hq
    intro hr
    have := away p hp hl
    have hq' := away _ hq (by omega)
    have hr' := away _ hr (by omega)
    omega
  · exact h p hl hp hq

private theorem factor (n : ℕ) (hn : 1 ≤ n) :
    let p := max 1 (n.primeFactors.sup id)
    p * (n / p) = n ∧ (n / p = 1 → n = 1 ∨ n.Prime) := by
  by_cases he : n = 1
  · subst n
    simp
  obtain ⟨p,hp,hs⟩ := Finset.exists_mem_eq_sup n.primeFactors
    (Nat.nonempty_primeFactors.mpr (by omega)) id
  have hprime := Nat.prime_of_mem_primeFactors hp
  change n.primeFactors.sup id = p at hs
  have hm := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  simp only [hs, max_eq_right hprime.one_le]
  refine ⟨hm, fun h => Or.inr ?_⟩
  rw [h, mul_one] at hm
  exact hm ▸ hprime

private theorem odd_next {n : ℕ} (hn : n % 2 = 1) : step n % 2 = 1 := by
  let p := max 1 (n.primeFactors.sup id)
  have hm : p * (n / p) = n := (factor n (by omega)).1
  have hk : n / p % 2 = 1 := by
    by_contra hh
    have hz : n / p % 2 = 0 := by omega
    have : (p * (n / p)) % 2 = 0 := by rw [Nat.mul_mod, hz]; simp
    rw [hm] at this
    omega
  change (n + n / p + 1) % 2 = 1
  omega

/-- Equal consecutive cofactors must divide the unit increment. -/
private theorem equal_cofactor {m p q k : ℕ} (hm : p * k = m)
    (hn : q * k = m + k + 1) : k = 1 := by
  have hd : k ∣ m+k+1 := ⟨q, by rw [mul_comm, hn]⟩
  have he : k ∣ m := ⟨p, by rw [mul_comm, hm]⟩
  have hf := Nat.dvd_sub hd (dvd_add he (dvd_refl k))
  rw [Nat.add_sub_cancel_left] at hf
  exact Nat.eq_one_of_dvd_one hf

/-- The last prime in a run of odd primes spaced two apart. -/
def H1 : Prop :=
  ∀ p : ℕ, 3 < p → p.Prime → ¬ (p+2).Prime →
    ∃ i j : ℕ, (step^[i]) p = (step^[j]) 1

/-- At a composite cofactor minimum, meet a smaller-cofactor odd orbit.
The new starting value need not be smaller than n. -/
def H2 : Prop :=
  let g := fun n : ℕ => max 1 (n.primeFactors.sup id)
  let c := fun n : ℕ => n / g n
  ∀ n : ℕ, 1 < n → n % 2 = 1 → ¬ n.Prime →
    g (step n) ≤ g n → c n < c (step n) →
    (∀ m : ℕ, m % 2 = 1 → step m = n → c n < c m) →
    ∃ m : ℕ, m % 2 = 1 ∧ c m < c n ∧ ∃ i j : ℕ, (step^[i]) n = (step^[j]) m

theorem main : H1 → H2 → OMA.R_oeis_a269304_R4.H2 := by
  classical
  intro hprime hvalley a _ _ ha
  let g := fun n : ℕ => max 1 (n.primeFactors.sup id)
  let c := fun n : ℕ => n / g n
  let meets := fun n : ℕ => ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1
  change meets a
  by_contra hbad
  have hex : ∃ k : ℕ, ∃ n, n % 2 = 1 ∧ ¬ meets n ∧ c n = k :=
    ⟨c a,a,ha,hbad,rfl⟩
  obtain ⟨n,ho,hno,he⟩ := Nat.find_spec hex
  have low (m : ℕ) (odd : m % 2 = 1) (bad : ¬ meets m) : c n ≤ c m :=
    he.le.trans (Nat.find_min' hex ⟨m,odd,bad,rfl⟩)
  have hn : 1 < n := by
    by_contra h
    have : n = 1 := by omega
    exact hno ⟨0,0,this⟩
  have hnp : ¬ n.Prime := by
    intro hp
    by_cases h : 3 < n
    · exact hno (primes hprime hp h)
    have hn3 : n = 3 := by omega
    apply hno
    apply pull
    rw [prime_step hp, hn3]
    exact primes hprime (by decide : Nat.Prime 5) (by decide)
  have hnfac : g n * c n = n := (factor n (by omega)).1
  have hne : c n ≠ 1 := by
    intro heq
    exact hnp (((factor n (by omega)).2 heq).resolve_left (by omega))
  have hnxt := odd_next ho
  have hf : g (step n) * c (step n) = n + c n + 1 :=
    (factor (step n) (by omega)).1
  have rise : c n < c (step n) := by
    apply lt_of_le_of_ne (low _ hnxt (fun h => hno (pull h)))
    intro eq
    rw [← eq] at hf
    exact hne (equal_cofactor hnfac hf)
  have drop : g (step n) ≤ g n := by
    by_contra! h
    have hmul := Nat.mul_le_mul h rise
    have hg : 1 ≤ g n := le_max_left _ _
    nlinarith
  have parents (m : ℕ) (hm : m % 2 = 1) (hs : step m = n) : c n < c m := by
    have bad : ¬ meets m := by
      rintro ⟨i,j,hh⟩
      apply hno
      refine ⟨i,j+1,?_⟩
      rw [← hs, ← Function.iterate_succ_apply, Function.iterate_succ_apply',
        Function.iterate_succ_apply' step j, hh]
    apply lt_of_le_of_ne (low m hm bad)
    intro eq
    have fm : g m * c m = m := (factor m (by omega)).1
    have fn : g n * c m = m + c m + 1 := by
      conv_lhs => rw [← eq, hnfac]
      exact hs.symm
    exact hne (eq.trans (equal_cofactor fm fn))
  obtain ⟨m,hm,lt,i,j,hij⟩ := hvalley n hn ho hnp drop rise parents
  have good : meets m := by
    by_contra bad
    exact (not_lt_of_ge (low m hm bad)) lt
  obtain ⟨u,v,huv⟩ := good
  apply hno
  refine ⟨u+i,j+v,?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hij, ← huv]
  exact Function.Commute.iterate_iterate_self step _ _ _

end OMA.R_oeis_a269304_R4_H2_R1
