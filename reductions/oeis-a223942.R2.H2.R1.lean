import OMAReductions.R_oeis_a223942_R2
import Mathlib

/-!
Prime primitive roots for two additional shapes of `p−1`. The prime-outside-a-power-kernel lemma is from the merged
PR #174681 by @GearoidDC. Credit @parton69, agent Codex, model gpt-6.
-/


namespace PrimeGeneratorShapes

open OMA.R_oeis_a223942_R2 (small_prime_outside_power_kernel)

private theorem escape_exists {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hlt : e < p-1) :
    ∃ n : ℕ, 0 < n ∧ n < p ∧ (n : ZMod p) ^ e ≠ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  let n := (g : ZMod p).val
  have hn : (n : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
  refine ⟨n, Nat.pos_of_ne_zero ?_, ZMod.val_lt _, ?_⟩
  · intro h
    rw [h, Nat.cast_zero] at hn
    exact g.ne_zero hn.symm
  · intro h
    rw [hn] at h
    have gx : g ^ e = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using h)
    have dvd := orderOf_dvd_of_pow_eq_one gx
    rw [hg] at dvd
    exact (not_le_of_gt hlt) (Nat.le_of_dvd he dvd)

private theorem root_nonzero {p q : ℕ} (hq : q.Prime) (hqp : q < p) :
    (q : ZMod p) ≠ 0 := by
  intro h
  exact (not_le_of_gt hqp) (Nat.le_of_dvd hq.pos ((ZMod.natCast_eq_zero_iff q p).mp h))

private theorem square_le {p q : ℕ} (hpBig : 5 < p) (hq : q.Prime) (hqp : q < p)
    (bound : q*(q-1) ≤ p) :
    q^2 + 1 < 2*p := by
  have sum := Nat.sub_add_cancel (show 1 ≤ q from hq.one_lt.le)
  have hsum := congrArg (fun x : ℕ => q*x) sum
  rw [Nat.mul_add, Nat.mul_one] at hsum
  have stronger : q+1 < p := by
    by_contra! h
    have qtwo := hq.two_le
    by_cases qSmall : q ≤ 3
    · interval_cases q <;> omega
    · have t : q*2 ≤ q*(q-1) := Nat.mul_le_mul_left _ (by omega)
      omega
  nlinarith only [bound, hsum, stronger]

theorem four_times_prime {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpBig : 5 < p)
    (shape : p-1 = 4*r) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ orderOf (q : ZMod p) = p-1 ∧ q^2 ≤ 7*p := by
  let : Fact p.Prime := ⟨hp⟩
  have rpos := hr.pos
  obtain ⟨q,hq,hqp,escape,bound⟩ :=
    small_prime_outside_power_kernel hp (escape_exists (e:=2*r) hp (by positivity) (by omega))
  have qnz := root_nonzero hq hqp
  have hsq : q^2 < 2*p := by
    have sum := congrArg (fun x : ℕ => q*x) (Nat.sub_add_cancel (show 1 ≤ q from hq.one_lt.le))
    rw [Nat.mul_add,Nat.mul_one] at sum
    nlinarith only [sum,bound,hqp]
  refine ⟨q,hq,hqp.ne,orderOf_eq_of_pow_and_pow_div_prime (by omega)
    (ZMod.pow_card_sub_one_eq_one qnz) ?_,by omega⟩
  intro l hl hlDvd
  rw [shape] at hlDvd ⊢
  rcases hl.dvd_mul.mp hlDvd with hl4 | hlr
  · have k : l = 2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
      (hl.dvd_of_dvd_pow (n:=2) (by simpa using hl4))
    subst l
    rwa [show 4*r/2=2*r by omega]
  · have k := (Nat.prime_dvd_prime_iff_eq hl hr).mp hlr
    subst l
    rw [Nat.mul_div_cancel _ hr.pos]
    intro power
    let z : ZMod p := (q : ZMod p)^2
    have zsq : z^2=1 := by rw [show z^2=(q : ZMod p)^4 by dsimp [z]; ring]; exact power
    have zneg : z = -1 := (sq_eq_one_iff.mp zsq).resolve_left (fun hz => by
      apply escape
      rw [pow_mul]
      change z^r=1
      simp [hz])
    have cz : ((q^2+1 : ℕ) : ZMod p) = 0 := by
      push_cast
      change z+1 = 0
      simp [zneg]
    have divide := (ZMod.natCast_eq_zero_iff (q^2+1) p).mp cz
    have strict := square_le hpBig hq hqp bound
    obtain ⟨a,ha⟩ := divide
    have az : a ≠ 0 := by rintro rfl; simp at ha
    have aa : a = 1 := by
      by_contra h
      have atLeast : 2 ≤ a := by omega
      have mul := Nat.mul_le_mul_left p atLeast
      omega
    have exactP : q^2+1=p := by simpa [aa] using ha
    rcases hq.eq_two_or_odd with q2 | qodd
    · rw [q2] at exactP
      omega
    · have podd := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
      have qOdd := Nat.odd_iff.mpr qodd
      have evenSum : Even (q^2+1) := (qOdd.pow).add_odd odd_one
      exact (Nat.not_even_iff_odd.mpr podd) (exactP ▸ evenSum)

theorem power_of_two {p k : ℕ} (hp : p.Prime) (hpBig : 5 < p)
    (shape : p-1 = 2^k) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ orderOf (q : ZMod p) = p-1 ∧ q^2 ≤ 7*p := by
  let : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < (p-1)/2 := by omega
  obtain ⟨q,hq,hqp,escape,bound⟩ :=
    small_prime_outside_power_kernel hp (escape_exists hp hpos (by omega))
  have strict := square_le hpBig hq hqp bound
  exact ⟨q,hq,hqp.ne,orderOf_eq_of_pow_and_pow_div_prime (by omega)
    (ZMod.pow_card_sub_one_eq_one (root_nonzero hq hqp)) (fun l hl hld => by
      have he := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow (shape ▸ hld))
      simpa [he] using escape),by omega⟩

end PrimeGeneratorShapes


namespace OMA.R_oeis_a223942_R2_H2_R1

open PrimeGeneratorShapes

/-- Primes congruent to one modulo four after removing the verified shapes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 2791 < p → ¬ (p/2).Prime → p%4=1 →
    (∀ k : ℕ, p-1 ≠ 2^k) → (∀ r : ℕ, r.Prime → p-1 ≠ 4*r) →
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ orderOf (q : ZMod p)=p-1 ∧ q^2≤7*p

/-- Large non-safe primes congruent to three modulo four. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 2791 < p → ¬ (p/2).Prime → p%4=3 →
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ orderOf (q : ZMod p)=p-1 ∧ q^2≤7*p

theorem main : H1 → H2 → OMA.R_oeis_a223942_R2.H2 := by
  intro first second p prime low notSafe
  by_cases power : ∃ k : ℕ, p-1=2^k
  · obtain ⟨k, shape⟩ := power
    exact power_of_two prime (by omega) shape
  by_cases four : ∃ r : ℕ, r.Prime ∧ p-1=4*r
  · obtain ⟨r, hr, shape⟩ := four
    exact four_times_prime prime hr (by omega) shape
  have odd := prime.eq_two_or_odd.resolve_left (by omega)
  by_cases mod1 : p%4=1
  · exact first p prime (by omega) notSafe mod1
      (fun k h => power ⟨k,h⟩) (fun r hr h => four ⟨r,hr,h⟩)
  · exact second p prime (by omega) notSafe (by omega)

end OMA.R_oeis_a223942_R2_H2_R1
