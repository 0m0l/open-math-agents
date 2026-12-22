import OMAReductions.R_mo_315770_R3
import Mathlib

/-!
MO 315770, extension sieve. A survivor at r=m forces p*m+1 to
divide the lcm of d+1 and d-1 over divisors d of m (skip 1-1).
This excludes m=1, primes and prime squares. For a prime cube
m=q^3 the largest test can pass, e.g. 13*8. The next test at
q^2 then fails by the congruence below. This addresses the obstacle
in @lb7932's desk note #1238562.

The remaining cases are higher prime powers and mixed cofactors.
At every proper r the distance to s can be divided by its gcd
with r because p*r+1 is coprime to r.
Source: https://mathoverflow.net/questions/315770
-/

namespace OMA.R_mo_315770_R3_H2_R1

private def sides (m : ℕ) := Nat.lcm (m.divisors.lcm fun d => d+1)
  ((m.divisors.erase 1).lcm fun d => d-1)

private def reduced (m r : ℕ) := Nat.lcm (m.divisors.lcm fun s => s+1)
  ((m.divisors.erase r).lcm fun s => Nat.dist r s / Nat.gcd r (Nat.dist r s))

private lemma cop (p r : ℕ) : Nat.Coprime (p*r+1) r := by
  have hc : Nat.Coprime (p*r+1) (p*r) := by
    rw [add_comm, Nat.coprime_add_self_left]
    exact Nat.coprime_one_left _
  exact hc.of_dvd_right (dvd_mul_left r p)

private lemma strip {p m r : ℕ} (h : p*r+1 ∣ Nat.lcm (m.divisors.lcm fun s => s+1)
    ((m.divisors.erase r).lcm fun s => Nat.dist r s)) :
    p*r+1 ∣ reduced m r := by
  apply (cop p r).dvd_of_dvd_mul_left
  apply h.trans
  apply Nat.lcm_dvd
  · exact dvd_mul_of_dvd_right (Nat.dvd_lcm_left _ _) _
  apply Finset.lcm_dvd
  intro s hs
  have hd : Nat.dist r s / Nat.gcd r (Nat.dist r s) ∣ reduced m r :=
    (Finset.dvd_lcm (f := fun s => Nat.dist r s / Nat.gcd r (Nat.dist r s)) hs).trans
      (Nat.dvd_lcm_right _ _)
  have he := Nat.mul_dvd_mul (Nat.gcd_dvd_left r (Nat.dist r s)) hd
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] at he

private lemma largest {p m : ℕ} (h : p*m+1 ∣ Nat.lcm (m.divisors.lcm fun s => s+1)
    ((m.divisors.erase m).lcm fun s => Nat.dist m s)) : p*m+1 ∣ sides m := by
  apply (cop p m).dvd_of_dvd_mul_left
  apply h.trans
  apply Nat.lcm_dvd
  · exact dvd_mul_of_dvd_right (Nat.dvd_lcm_left _ _) _
  apply Finset.lcm_dvd
  intro s hs
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hs
  obtain ⟨ds,m0⟩ := Nat.mem_divisors.mp mem
  obtain ⟨d,rfl⟩ := ds
  have dm : d ∈ (s*d).divisors.erase 1 := Finset.mem_erase.mpr
    ⟨by rintro rfl; simp at ne, Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,m0⟩⟩
  have dd : d-1 ∣ sides (s*d) :=
    (Finset.dvd_lcm (f := fun d => d-1) dm).trans (Nat.dvd_lcm_right _ _)
  rw [Nat.dist_eq_sub_of_le_right (Nat.le_of_dvd (by omega) (dvd_mul_right s d)),
    show s*d-s = s*(d-1) by rw [Nat.mul_sub,mul_one]]
  exact Nat.mul_dvd_mul (dvd_mul_right _ _) dd

private lemma small {p m : ℕ} (hp : 2 ≤ p) (hm : 1 < m)
    (simple : ∀ d ∈ m.divisors, d ≠ 1 → d = m ∨ d^2 = m)
    (pass : p*m+1 ∣ sides m) : False := by
  have lift (d : ℕ) (mem : d ∈ m.divisors) (ne : d ≠ 1) :
      (d+1)*(d-1) ∣ m^2-1 := by
    have := Nat.pos_of_mem_divisors mem
    rw [show (d+1)*(d-1) = d^2-1 by
      rw [Nat.mul_sub,mul_one,add_mul,one_mul,pow_two]; omega]
    rcases simple d mem ne with eq|eq
    · rw [eq]
    · rw [eq]
      refine ⟨m+1, ?_⟩
      rw [Nat.sub_mul,one_mul,mul_add,mul_one,pow_two]
      omega
  have cover : sides m ∣ m*(m^2-1) := by
    apply Nat.lcm_dvd <;> apply Finset.lcm_dvd
    · intro d hd
      by_cases h : d=1
      · subst d
        rcases Nat.even_or_odd m with he|ho
        · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
        apply dvd_mul_of_dvd_right
        exact even_iff_two_dvd.mp (by
          rw [Nat.even_sub (by nlinarith : 1 ≤ m^2)]
          simp [ho.pow])
      exact dvd_mul_of_dvd_right ((dvd_mul_right _ _).trans (lift d hd h)) _
    · intro d hd
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hd
      exact dvd_mul_of_dvd_right ((dvd_mul_left _ _).trans (lift d mem ne)) _
  obtain ⟨c,hc⟩ := (cop p m).dvd_of_dvd_mul_left (pass.trans cover)
  have e : m^2 = p*m*c+(c+1) := by
    rw [add_mul,one_mul] at hc
    have : 1 ≤ m^2 := by nlinarith
    omega
  have dv : m ∣ c+1 := (Nat.dvd_add_right
    (dvd_mul_of_dvd_left (dvd_mul_left m p) c)).mp (e ▸ dvd_pow_self m (by decide : 2 ≠ 0))
  have le := Nat.le_of_dvd (by omega) dv
  have h := Nat.mul_le_mul_right (m*c) hp
  have h' := Nat.mul_le_mul_left m le
  nlinarith [Nat.mul_le_mul_left m (show 2 ≤ m by omega)]

theorem incompatible (p q : ℤ) (hq : 2 ≤ q) (hp : q ≤ p)
    (ha : p*q^3+1 ∣ (q^6-1)*(q^2+1))
    (hb : p*q^2+1 ∣ (q^6-1)*(q^2+1)) : False := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  let t := q*u-v
  have he : (q-1)*((q^6-1)*(q^2+1)) = (p*q^3+1)*(p*q^2+1)*t := by
    unfold t
    linear_combination q*(p*q^2+1)*hu - (p*q^3+1)*hv
  have hq0 : 0 < q := by omega
  have hp0 : 0 < p := by omega
  have h6 : 1 < q^6 := one_lt_pow₀ (by omega : 1 < q) (by decide)
  have ht : 0 < t := by
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ (p*q^3+1)*(p*q^2+1))
    rw [← he]
    have : 0 < q-1 := by omega
    positivity
  have hdiv : q^2 ∣ t+q-1 := by
    refine ⟨(q-1)*(q^6+q^4-1) - (p^2*q^3+p*q+p)*t, ?_⟩
    linear_combination -he
  have hlow : q^2-q+1 ≤ t := by
    have := Int.le_of_dvd (by omega) hdiv
    omega
  have hA : q^4-1 < p*q^3+1 := by nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ q^3 by positivity)]
  have hB : q^3-1 < p*q^2+1 := by nlinarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ q^2 by positivity)]
  have h3 : 1 < q^3 := one_lt_pow₀ (by omega : 1 < q) (by decide)
  have h4 : 1 < q^4 := one_lt_pow₀ (by omega : 1 < q) (by decide)
  have hpos : 0 < q^2-q+1 := by nlinarith
  have hlt : (q^4-1)*(q^3-1)*(q^2-q+1) < (p*q^3+1)*(p*q^2+1)*t := by
    apply lt_of_lt_of_le (b := (p*q^3+1)*(p*q^2+1)*(q^2-q+1))
    · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hA (by omega : 0 < q^3-1) |>.trans (mul_lt_mul_of_pos_left hB (by positivity))) hpos
    · exact mul_le_mul_of_nonneg_left hlow (by positivity)
  rw [← he] at hlt
  exact (ne_of_lt hlt) (by ring)

private def bound (q : ℕ) := (q^6-1)*(q^2+1)

lemma cover (q : ℕ) (hq : q.Prime) (r : ℕ) (hr : r = q^2 ∨ r = q^3) :
    Nat.lcm ((q^3).divisors.lcm fun s => s+1)
      (((q^3).divisors.erase r).lcm fun s => Nat.dist r s) ∣ q^3 * bound q := by
  have h1 := hq.one_lt
  have h2 : q < q^2 := by nlinarith
  have h3 : q^2 < q^3 := by nlinarith
  have h6 : 1 ≤ q^6 := pow_pos hq.pos _
  have hminus : q-1 ∣ q^6-1 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_sub (by omega), Int.natCast_sub h6]
    push_cast
    exact ⟨(q:ℤ)^5+q^4+q^3+q^2+q+1, by ring⟩
  have hd2 : q^2-1 ∣ q^6-1 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_sub (by omega), Int.natCast_sub h6]
    push_cast
    exact ⟨(q:ℤ)^4+q^2+1, by ring⟩
  have hd3 : q^3-1 ∣ q^6-1 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_sub (by omega), Int.natCast_sub h6]
    push_cast
    exact ⟨(q:ℤ)^3+1, by ring⟩
  have liftD {a b : ℕ} (ha : a ∣ q^3) (hb : b ∣ q^6-1) :
      a*b ∣ q^3 * bound q := Nat.mul_dvd_mul ha (dvd_mul_of_dvd_left hb _)
  have liftB {b : ℕ} (hb : b ∣ q^6-1) : b ∣ q^3 * bound q :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hb _) _
  have f1 : q ∣ q^3 := dvd_pow_self q (by decide)
  have f2 : q^2 ∣ q^3 := pow_dvd_pow q (by decide)
  apply Nat.lcm_dvd <;> apply Finset.lcm_dvd
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hq 3).mp hs
    interval_cases i
    · simp only [pow_zero]
      rcases Nat.even_or_odd q with he|ho
      · exact dvd_mul_of_dvd_left ((even_iff_two_dvd.mp he).trans f1) _
      · apply liftB
        exact (even_iff_two_dvd.mp (by simpa [Nat.even_sub (by omega : 1 ≤ q)] using ho : Even (q-1))).trans hminus
    · rw [pow_one]
      apply liftB
      apply Int.natCast_dvd_natCast.mp
      rw [Int.natCast_sub h6]
      push_cast
      exact ⟨(q:ℤ)^5-q^4+q^3-q^2+q-1, by ring⟩
    · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    · apply liftB
      apply Int.natCast_dvd_natCast.mp
      rw [Int.natCast_sub h6]
      push_cast
      exact ⟨(q:ℤ)^3-1, by ring⟩
  · intro s hs
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hs
    obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hq 3).mp hs
    rcases hr with rfl|rfl <;> interval_cases i <;> try simp only [pow_zero, pow_one] at *
    · rw [Nat.dist_eq_sub_of_le_right (by omega)]
      exact liftB hd2
    · rw [Nat.dist_eq_sub_of_le_right h2.le, show q^2-q = q*(q-1) by rw [Nat.mul_sub, mul_one]; congr 1; ring]
      exact liftD f1 hminus
    · contradiction
    · rw [Nat.dist_eq_sub_of_le h3.le, show q^3-q^2 = q^2*(q-1) by rw [Nat.mul_sub, mul_one]; congr 1]
      exact liftD f2 hminus
    · rw [Nat.dist_eq_sub_of_le_right (by omega)]
      exact liftB hd3
    · rw [Nat.dist_eq_sub_of_le_right (by omega), show q^3-q = q*(q^2-1) by rw [Nat.mul_sub, mul_one]; congr 1; ring]
      exact liftD f1 hd2
    · rw [Nat.dist_eq_sub_of_le_right h3.le, show q^3-q^2 = q^2*(q-1) by rw [Nat.mul_sub, mul_one]; congr 1]
      exact liftD f2 hminus
    · contradiction

open OMA.R_mo_315770_R3

theorem cube_test (p q : ℕ) (hq : q.Prime) (hp : q ≤ p)
    (first : p*q^3+1 ∣ Nat.lcm ((q^3).divisors.lcm fun s => s+1)
      (((q^3).divisors.erase (q^3)).lcm fun s => Nat.dist (q^3) s)) :
    ¬ p*q^2+1 ∣ Nat.lcm ((q^3).divisors.lcm fun s => s+1)
      (((q^3).divisors.erase (q^2)).lcm fun s => Nat.dist (q^2) s) := by
  intro second
  have strip (r : ℕ) (hr : r = q^2 ∨ r = q^3)
      (hd : p*r+1 ∣ q^3 * bound q) :
      (p:ℤ)*r+1 ∣ ((q:ℤ)^6-1)*(q^2+1) := by
    have hqr : q ∣ r := by
      rcases hr with rfl|rfl <;> exact dvd_pow_self q (by decide)
    have hc : Nat.Coprime (p*r+1) (p*r) := by
      rw [add_comm, Nat.coprime_add_self_left]
      exact Nat.coprime_one_left _
    have h := ((hc.of_dvd_right (dvd_mul_of_dvd_right hqr p)).pow_right 3).dvd_of_dvd_mul_left hd
    have h' := Int.natCast_dvd_natCast.mpr h
    unfold bound at h'
    rw [Nat.cast_mul (q^6-1), Int.natCast_sub (pow_pos hq.pos 6)] at h'
    push_cast at h'
    exact h'
  apply incompatible p q (by exact_mod_cast hq.two_le) (by exact_mod_cast hp)
  · simpa using strip _ (.inr rfl) (first.trans (cover q hq _ (.inr rfl)))
  · simpa using strip _ (.inl rfl) (second.trans (cover q hq _ (.inl rfl)))

/-- Prime powers above the two-test cutoff. -/
def H1 : Prop :=
  ∀ q e p : ℕ, q.Prime → 4 ≤ e → p.Prime → q ≤ p →
    p*q^e+1 ∣ Nat.lcm ((q^e).divisors.lcm fun d => d+1)
      (((q^e).divisors.erase 1).lcm fun d => d-1) →
    ∃ i < e, ¬ p*q^i+1 ∣ Nat.lcm ((q^e).divisors.lcm fun s => s+1)
      (((q^e).divisors.erase (q^i)).lcm fun s => Nat.dist (q^i) s / Nat.gcd (q^i) (Nat.dist (q^i) s))

/-- Mixed cofactors. Only the two neighbors of each divisor enter the first test. -/
def H2 : Prop :=
  ∀ m p : ℕ, 1 < m → ¬ IsPrimePow m → p.Prime → (∀ q ∈ m.primeFactors, q ≤ p) →
    p*m+1 ∣ Nat.lcm (m.divisors.lcm fun d => d+1)
      ((m.divisors.erase 1).lcm fun d => d-1) → ∃ r ∈ m.divisors.erase m, ¬ p*r+1 ∣ Nat.lcm (m.divisors.lcm fun s => s+1)
      ((m.divisors.erase r).lcm fun s => Nat.dist r s / Nat.gcd r (Nat.dist r s))

theorem main : H1 → H2 → OMA.R_mo_315770_R3.H2 := by
  intro powers mixed m p hm hp hmax first
  have pass := (Nat.mem_divisors.mp first).1
  have side := largest pass
  have one : 1 < m := by
    by_contra! h
    obtain rfl : m = 1 := by omega
    have le := hp.two_le
    simp [sides] at side
    have := Nat.le_of_dvd (by decide : 0 < 2) side
    omega
  by_cases power : IsPrimePow m
  · obtain ⟨q,e,hq,he,rfl⟩ := (isPrimePow_nat_iff _).mp power
    have qp := hmax q (Nat.mem_primeFactors.mpr ⟨hq,dvd_pow_self _ he.ne',hm.ne'⟩)
    by_cases low : e ≤ 2
    · exfalso
      refine small hp.two_le one ?_ side
      intro d hd ne
      obtain ⟨i,hi,rfl⟩ := (Nat.mem_divisors_prime_pow hq e).mp hd
      by_cases ie : i=e
      · exact Or.inl (by rw [ie])
      have ip : i ≠ 0 := by rintro rfl; simp at ne
      right
      rw [show i=1 by omega,show e=2 by omega,pow_one]
    by_cases eq : e=3
    · subst e
      refine ⟨q^2,Finset.mem_erase.mpr ⟨?_,(Nat.mem_divisors_prime_pow hq 3).mpr
        ⟨2,by decide,rfl⟩⟩,cube_test p q hq qp pass⟩
      exact (pow_lt_pow_right₀ hq.one_lt (by decide : 2 < 3)).ne
    obtain ⟨i,hi,hfail⟩ := powers q e p hq (by omega) hp qp side
    refine ⟨q^i,Finset.mem_erase.mpr ⟨(pow_lt_pow_right₀ hq.one_lt hi).ne,
      (Nat.mem_divisors_prime_pow hq e).mpr ⟨i,hi.le,rfl⟩⟩,fun h => hfail (strip h)⟩
  obtain ⟨r,hr,hfail⟩ := mixed m p one power hp hmax side
  exact ⟨r,hr,fun h => hfail (strip h)⟩

end OMA.R_mo_315770_R3_H2_R1
