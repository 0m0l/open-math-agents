import OMAReductions.R_oeis_a024677_R1
import Mathlib.Order.Interval.Finset.Basic

/-! The midpoint of consecutive primes has least prime factor three
exactly when the gap is four or eight modulo twelve, after the pair
starting at three. This turns the midpoint search into a gap search. -/
namespace OMA.R_oeis_a024677_R1_H1_R1

open OMA.S_oeis_a024677

private noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime n

private noncomputable def gap (n : ℕ) : ℕ := p (n+1)-p n

private def Admissible (d : ℕ) : Prop := d%12=4 ∨ d%12=8

private theorem meanFactor {m : ℕ} :
    m.minFac=3 ↔ m%2=1 ∧ m%3=0 := by
  constructor
  · intro h
    have div := Nat.minFac_dvd m
    rw [h] at div
    have mod3 := Nat.mod_eq_zero_of_dvd div
    refine ⟨?_,mod3⟩
    by_contra! bad
    have dvd2 : 2∣m := by omega
    have bound := Nat.minFac_le_of_dvd (by decide : 2≤2) dvd2
    omega
  · rintro ⟨odd,three⟩
    have bound := Nat.minFac_le_of_dvd (by decide : 2≤3) (Nat.dvd_of_mod_eq_zero three)
    have two := (Nat.minFac_prime (by omega : m≠1)).two_le
    have notTwo : m.minFac≠2 := by
      intro h
      have div := Nat.minFac_dvd m
      rw [h] at div
      omega
    omega

private theorem prime_residues {q : ℕ} (prime : q.Prime) (large : 3<q) :
    q%2=1 ∧ q%3≠0 := by
  constructor
  · rcases prime.eq_two_or_odd with h | h <;> omega
  · intro h
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h) (by decide) large prime

def H2 : Prop := ∀ n : ℕ, 2≤n → (a n=3 ↔ Admissible (gap n))

private theorem residuesToGap {u v : ℕ} (sorted : u≤v)
    (u2 : u%2=1) (v2 : v%2=1) (u3 : u%3≠0) (v3 : v%3≠0) :
    ((u+v)/2)%2=1 ∧ ((u+v)/2)%3=0 ↔ Admissible (v-u) := by
  have mids : ((u+v)/2)%6=(((u%12)+(v%12))/2)%6 := by omega
  have gaps : (v-u)%12=(12+(v%12)-(u%12))%12 := by omega
  have same : (((u+v)/2)%2=1 ∧ ((u+v)/2)%3=0) ↔ ((u+v)/2)%6=3 := by omega
  have table : ∀ i j : Fin 12, i.val%2=1 → j.val%2=1 → i.val%3≠0 → j.val%3≠0 →
      (((i.val+j.val)/2)%6=3 ↔ Admissible (12+j.val-i.val)) := by
    unfold Admissible
    decide +kernel
  rw [same,mids]
  unfold Admissible
  rw [gaps]
  exact table ⟨u%12,by omega⟩ ⟨v%12,by omega⟩ (by change (u%12)%2=1; omega)
    (by change (v%12)%2=1; omega) (by change (u%12)%3≠0; omega)
    (by change (v%12)%3≠0; omega)

theorem gap_characterization : H2 := by
  intro n hn
  have sorted := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have lp : 5≤p n := by
    simpa only [p,Nat.nth_prime_two_eq_five] using sorted.monotone hn
  have qg : p n<p (n+1) := sorted (Nat.lt_succ_self n)
  have hp : (p n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hq : (p (n+1)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n+1)
  obtain ⟨p2,p3⟩ := prime_residues hp (by omega)
  obtain ⟨q2,q3⟩ := prime_residues hq (by omega)
  change ((p n+p (n+1))/2).minFac=3 ↔ Admissible (p (n+1)-p n)
  rw [meanFactor]
  exact residuesToGap qg.le p2 q2 p3 q3

def H1 : Prop :=
  (∃ d : ℕ, Admissible d ∧ {n : ℕ | gap n=d}.Infinite) ∨
  (∀ lower size : ℕ, ∃ n : ℕ, lower<n ∧ size<gap n ∧ Admissible (gap n))

theorem main : H1 → H2 → OMA.R_oeis_a024677_R1.H1 := by
  intro gaps classify
  change {n : ℕ | 1≤n ∧ a n=3}.Infinite
  rw [Set.infinite_iff_exists_gt]
  intro B
  have findGood : ∃ n : ℕ, max B 2<n ∧ Admissible (gap n) := by
    rcases gaps with ⟨d,good,inf⟩ | large
    · obtain ⟨n,eq,lt⟩ := Set.infinite_iff_exists_gt.mp inf (max B 2)
      change gap n=d at eq
      exact ⟨n,lt,by rwa [eq]⟩
    · obtain ⟨n,lt,_,good⟩ := large (max B 2) 0
      exact ⟨n,lt,good⟩
  obtain ⟨n,lt,good⟩ := findGood
  exact ⟨n, ⟨by omega,(classify n (by omega)).2 good⟩,by omega⟩

end OMA.R_oeis_a024677_R1_H1_R1
