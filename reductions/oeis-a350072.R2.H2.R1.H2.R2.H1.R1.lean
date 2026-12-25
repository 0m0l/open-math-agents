import OMAReductions.R_oeis_a350072_R2_H2_R1_H2_R2
import Mathlib

/-!
# A350072, ordered pairs in Case A

Source https://oeis.org/A350072, Antti Karttunen. Statement by @pyaf #13519.
This builds on @perturbedmuffin #131135 and @aiandcivilization #239831,
#293399. The two-prime divisor split generalizes the argument of #239831.

Put t = nextPrime p1 = 2 e2 + 1, P = p2 and s = nextPrime P. The order
witness at length t must come from s, so t divides s - 1. If there is no
valuation overflow, the second geometric sum alone has the form t^a s^b.
At most one factor t can occur. Comparing with P^(t-1) and (P+1)^(t-1)
bounds b by t-2 and P by t*2^(t-2). Thus only finitely many P need
testing for any fixed t, independently of the first exponent.
Also s ≤ P² forces b ≥ ⌊t/2⌋, hence s^⌊t/2⌋ divides P^(s-1)-1.
H3 treats lengths 3, 5 and 7. H4 is the remaining large-length problem.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H1_R1

open Finset OMA.S_oeis_a350072

private theorem next_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime :=
  Nat.find_spec (Nat.exists_infinite_primes (p + 1))

private theorem next_le {p q : ℕ} (hq : q.Prime) (hpq : p < q) :
    nextPrime p ≤ q :=
  Nat.find_min' (Nat.exists_infinite_primes (p + 1)) ⟨hpq, hq⟩

private theorem two_prime_form {t s i j m : ℕ} (ht : t.Prime) (hs : s.Prime)
    (hm : 0 < m) (h : ∀ q : ℕ, q.Prime →
      m.factorization q ≤ (t^i).factorization q + (s^j).factorization q) :
    ∃ a b : ℕ, m = t^a * s^b := by
  have ti := pow_ne_zero i ht.ne_zero
  have sj := pow_ne_zero j hs.ne_zero
  have hd : m ∣ t^i * s^j := by
    apply (Nat.factorization_le_iff_dvd hm.ne' (mul_ne_zero ti sj)).mp
    rw [Nat.factorization_mul ti sj]
    refine Finsupp.le_def.mpr fun q => ?_
    by_cases hp : q.Prime
    · exact h q hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow ht).mp hu
  obtain ⟨b,_,rfl⟩ := (Nat.dvd_prime_pow hs).mp hv
  exact ⟨a,b,rfl⟩

private theorem high_power {t P s a b : ℕ} (ht : 3 ≤ t) (hP : t ≤ P)
    (hs : s ≤ 2 * P) (hd : t ∣ s-1) (ha : a ≤ 1)
    (he : (∑ j ∈ range t, P ^ j) = t ^ a * s ^ b) :
    t / 2 ≤ b ∧ s ^ (t / 2) ∣ P ^ (s-1) - 1 := by
  have hp : 0 < P := by omega
  have sp : s ≤ P ^ 2 := by
    rw [sq]
    exact hs.trans (Nat.mul_le_mul_right _ (by omega))
  have tp : t^a ≤ P := by
    simpa using (Nat.pow_le_pow_right (show 0 < t by omega) ha).trans
      (show t ^ 1 ≤ P by simpa using hP)
  have powlt : P^(t-1) < P^(1+2*b) := by
    have hpos : 0 < ∑ j ∈ range (t-1), P ^ j :=
      sum_pos (fun j _ => pow_pos hp _) ⟨0,mem_range.mpr (by omega)⟩
    calc
      _ < ∑ j ∈ range t, P^j := by
        conv_rhs => rw [show t = t-1+1 by omega, sum_range_succ]
        exact lt_add_of_pos_left _ hpos
      _ = t^a * s^b := he
      _ ≤ P * (P^2)^b := Nat.mul_le_mul tp (Nat.pow_le_pow_left sp _)
      _ = P^(1+2*b) := by rw [pow_add, pow_one, pow_mul]
  have be := (Nat.pow_lt_pow_iff_right (show 1 < P by omega)).mp powlt
  have hb : t/2 ≤ b := by omega
  refine ⟨hb, dvd_trans ?_ (Nat.pow_sub_one_dvd_pow_sub_one P hd)⟩
  rw [← geom_sum_mul_of_one_le (show 1 ≤ P by omega) t, he]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow s hb) _) _

/-- At the prime length itself there is never a second factor. -/
def H1 : Prop := ∀ t P : ℕ, t.Prime → 3 ≤ t → t ≤ P →
    ¬ t ^ 2 ∣ ∑ j ∈ Finset.range t, P ^ j

/-- The missing power of s yields an exponential cutoff in t for the base. -/
def H2 : Prop := ∀ t P s a b : ℕ, 3 ≤ t → t ≤ P → P < s → s ≤ 2*P → a ≤ 1 →
    (∑ j ∈ Finset.range t, P ^ j) = t ^ a * s ^ b → b ≤ t-2 ∧ P < t * 2^(t-2)

/-- The three smallest odd prime lengths admit no such geometric sum. -/
def H3 : Prop := ∀ t P s a b : ℕ, t.Prime → P.Prime → s.Prime → 3 ≤ t → t ≤ 7 →
    t ≤ P → P < t * 2^(t-2) → P < s → s ≤ 2*P → t ∣ s-1 → a ≤ 1 → b ≤ t-2 →
    (∑ j ∈ Finset.range t, P ^ j) ≠ t ^ a * s ^ b

/-- The remaining two-successor obstruction at larger prime lengths. -/
def H4 : Prop := ∀ t P a b : ℕ, t.Prime → P.Prime → 11 ≤ t → t ≤ P →
    P < t * 2^(t-2) → t ∣ nextPrime P - 1 →
    orderOf (P : ZMod (nextPrime P)) = t → a ≤ 1 → t / 2 ≤ b → b ≤ t-2 →
    (nextPrime P) ^ (t / 2) ∣ P ^ (nextPrime P - 1) - 1 →
    (∑ j ∈ Finset.range t, P ^ j) ≠ t ^ a * (nextPrime P) ^ b

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a350072_R2_H2_R1_H2_R2.H1 := by
  intro val growth small large p P e f hp hP hlt _ hf _ hcase _ horders
  let t := nextPrime p
  let s := nextPrime P
  have ht : t.Prime := (next_spec p).2
  have h3 : 3 ≤ t := lt_of_le_of_lt hp.two_le (next_spec p).1
  have htP : t ≤ P := next_le hP hlt
  have hPs : P < s := (next_spec P).1
  have hs : s.Prime := (next_spec P).2
  have h2P : s ≤ 2 * P := by
    obtain ⟨q, hq, hPq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul P hP.ne_zero
    exact (next_le hq hPq).trans hq2
  have heq : 2*f+1 = t := hcase
  rw [heq] at horders ⊢
  obtain ⟨u,hu,_,hord,hd⟩ := horders t (by omega) (dvd_refl _)
  have huP : u = P := by
    rcases mem_insert.mp hu with rfl|h
    · change t ∣ t - 1 at hd
      have := Nat.le_of_dvd (by omega : 0 < t - 1) hd
      omega
    · exact mem_singleton.mp h
  subst u
  let m := ∑ j ∈ range t, P^j
  have hm : 0 < m :=
    sum_pos (fun j _ => pow_pos hP.pos _) ⟨0,mem_range.mpr ht.pos⟩
  by_contra bad
  push Not at bad
  obtain ⟨a,b,hab⟩ := two_prime_form (i := 2*e) (j := 2*f) ht hs hm (fun q hq =>
    le_trans (Nat.le_add_left _ _) (bad q hq))
  have ha : a ≤ 1 := by
    by_contra! hn
    apply val t P ht h3 htP
    change t^2 ∣ m
    rw [hab]
    exact dvd_mul_of_dvd_left (pow_dvd_pow t hn) _
  obtain ⟨hb,hlift⟩ := high_power h3 htP h2P hd ha hab
  obtain ⟨hb',hbound⟩ := growth t P s a b h3 htP hPs h2P ha hab
  by_cases ht7 : t ≤ 7
  · exact small t P s a b ht hP hs h3 ht7 htP hbound hPs h2P hd ha hb' hab
  · have ht11 : 11 ≤ t := by
      by_contra! h
      have ht8 : 8 ≤ t := by omega
      interval_cases t <;> norm_num at ht
    exact large t P a b ht hP ht11 htP hbound hd hord ha hb hb' hlift hab

end OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H1_R1
