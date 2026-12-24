import OMAReductions.R_mo_303516_R1_H1_R1

/-!
# At least 7865 distinct prime factors
Credit: @Topgrace
Source: https://mathoverflow.net/questions/303516

Put A = 3^a. The equations m+φ(m)=A² and m+φ(m)/2=z² imply
m=2z²−A². Thus two is a square modulo every prime p dividing m.
Also 3 does not divide p−1. These facts leave only 17 and 23 mod 24.

After excluding multiples of 5, the ith possible prime, numbering
from zero, is at least 15i+2. A telescoping product with exponent 15,
starting with the sharper bound 17 on the first prime, proves
6m^15 ≤ (25ω(m)−10)φ(m)^15. Since 2φ(m) ≤ m this gives ω(m) ≥ 7865.
-/

namespace OddTotientSupport

open Finset

private theorem residues {m a z : ℕ} (hm : 42 < m) (ho : Odd m) (n3 : ¬ 3 ∣ m)
    (sq : m+m.totient = (3^a)^2) (sq' : m+m.totient/2 = z^2)
    (p : ℕ) (hp : p ∈ m.primeFactors) : p%24 = 17 ∨ p%24 = 23 := by
  have pr := Nat.prime_of_mem_primeFactors hp
  have dv := Nat.dvd_of_mem_primeFactors hp
  have ne : p ≠ 2 := fun e => ho.not_two_dvd_nat (e ▸ dv)
  have ne3 : p ≠ 3 := fun e => n3 (e ▸ dv)
  have pos : a ≠ 0 := by intro az; rw [az] at sq; norm_num at sq; omega
  have three : 3 ∣ m+m.totient := by
    rw [sq]
    exact dvd_pow (dvd_pow_self 3 pos) (by decide : 2 ≠ 0)
  have div := Nat.totient_dvd_of_dvd dv
  rw [Nat.totient_prime pr] at div
  have mod3 : p%3 = 2 := by
    have n1 : ¬ 3 ∣ p-1 := fun h => (by omega : ¬ 3 ∣ m.totient) (h.trans div)
    have n0 : ¬ 3 ∣ p := fun h => n3 (h.trans dv)
    omega
  let : Fact p.Prime := ⟨pr⟩
  have even := (Nat.totient_even (by omega : 2 < m)).two_dvd
  have eq : m+(3^a)^2 = 2*z^2 := by omega
  have mp : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr dv
  have threep : (3 : ZMod p) ≠ 0 := by
    intro h
    have pd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    exact ne3 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp pd)
  have eqp : ((3 : ZMod p)^a)^2 = 2*(z : ZMod p)^2 := by
    have e : (m : ZMod p)+((3 : ZMod p)^a)^2 = 2*(z : ZMod p)^2 := by
      simpa using congrArg (fun n : ℕ => (n : ZMod p)) eq
    simpa only [mp, zero_add] using e
  have nz : (z : ZMod p) ≠ 0 := by
    intro hz
    exact (pow_ne_zero 2 (pow_ne_zero a threep)) (eqp.trans (by simp [hz]))
  have isSq : IsSquare (2 : ZMod p) := by
    refine ⟨(3 : ZMod p)^a / z, ?_⟩
    rw [← pow_two, div_pow, eqp, mul_div_cancel_right₀ _ (pow_ne_zero 2 nz)]
  have mod8 := (ZMod.exists_sq_eq_two_iff ne).mp isSq
  omega

private def allowed (r : ℕ) : Prop := (r%24 = 17 ∨ r%24 = 23) ∧ ¬ 5 ∣ r

private instance (r : ℕ) : Decidable (allowed r) := by unfold allowed; infer_instance

/-- The eight possible residues in one block are 17, 23, 41, 47, 71, 89, 113, 119. -/
private def slot (r : ℕ) : ℕ := r/15 - if r = 17 ∨ r = 113 then 1 else 0

private theorem slot_bounds : ∀ r : Fin 120, allowed r.val →
    slot r.val < 8 ∧ 15*slot r.val+2 ≤ r.val := by decide +kernel

private theorem slot_strict : ∀ r : Fin 120, allowed r.val →
    ∀ s : Fin 120, allowed s.val → r.val < s.val → slot r.val < slot s.val := by
  decide +kernel

private def idx (p : ℕ) : ℕ := 8*(p/120) + slot (p%120)

private theorem block {p : ℕ} (hp : allowed p) : allowed (p%120) := by
  unfold allowed at *
  omega

private theorem increasing {p q : ℕ} (hp : allowed p) (hq : allowed q)
    (lt : p < q) : idx p < idx q := by
  unfold idx
  have h : slot (p%120) < 8 := (slot_bounds ⟨p%120, by omega⟩ (block hp)).1
  by_cases same : p/120 = q/120
  · exact Nat.add_lt_add_of_le_of_lt (by omega)
      (slot_strict ⟨_, by omega⟩ (block hp) ⟨_, by omega⟩ (block hq) (by change p%120 < q%120; omega))
  · omega

private theorem rank_bound (p : ℕ) (s : Finset ℕ) (top : ∀ q ∈ s, q < p)
    (rp : allowed p) (res : ∀ q ∈ s, allowed q) :
    15*s.card+2 ≤ p := by
  have bound : s.card ≤ idx p := by
    rw [← Finset.card_range (idx p)]
    refine Finset.card_le_card_of_injOn idx ?_ ?_
    · intro q hq
      exact Finset.mem_range.mpr (increasing (res q hq) rp (top q hq))
    · intro x hx y hy eq
      rcases lt_trichotomy x y with lt | eq' | gt
      · exact ((increasing (res x hx) (res y hy) lt).ne eq).elim
      · exact eq'
      · exact ((increasing (res y hy) (res x hx) gt).ne eq.symm).elim
  have h : 15*slot (p%120)+2 ≤ p%120 := (slot_bounds ⟨p%120, by omega⟩ (block rp)).2
  unfold idx at bound
  omega

private def coefficient (i : ℕ) : ℕ := if i = 0 then 6 else 25*i-10

set_option maxHeartbeats 3000000 in
private theorem polynomial (i : ℕ) :
    (25*i+15)*(15*i+17)^15 ≤ (25*i+40)*(15*i+16)^15 := by
  ring_nf
  omega

private theorem transfer {a b t p : ℕ} (large : t+1 ≤ p)
    (poly : a*(t+1)^15 ≤ b*t^15) : a*p^15 ≤ b*(p-1)^15 := by
  have ratio : t*p ≤ (p-1)*(t+1) := by
    rw [Nat.sub_mul, one_mul]
    have h : t*p+(t+1) ≤ p*(t+1) := by nlinarith
    omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (t+1)^15)
  calc
    _ = a*(t+1)^15*p^15 := by ac_rfl
    _ ≤ b*t^15*p^15 := Nat.mul_le_mul_right _ poly
    _ = b*(t*p)^15 := by rw [mul_pow, mul_assoc]
    _ ≤ b*((p-1)*(t+1))^15 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ratio _)
    _ = _ := by rw [mul_pow, mul_assoc]

private theorem step (i p : ℕ) (rp : allowed p) (large : 15*i+2 ≤ p) :
    coefficient i*p^15 ≤ coefficient (i+1)*(p-1)^15 := by
  cases i with
  | zero => exact transfer (t := 16) (by unfold allowed at rp; omega) (by decide)
  | succ i =>
    have h := transfer (t := 15*i+16) (p := p) (by omega) (polynomial i)
    rw [show coefficient (i+1) = 25*i+15 by simp [coefficient]; omega,
        show coefficient (i+1+1) = 25*i+40 by simp [coefficient]; omega]
    exact h

private theorem telescope (s : Finset ℕ) (res : ∀ p ∈ s, allowed p) :
    6*(∏ p ∈ s, p)^15 ≤ coefficient s.card*(∏ p ∈ s, (p-1))^15 := by
  induction s using Finset.induction_on_max with
  | empty => simp [coefficient]
  | insert p s top ih =>
    have non : p ∉ s := fun h => (top p h).false
    have rp := res p (Finset.mem_insert_self ..)
    have rs := fun q hq => res q (Finset.mem_insert_of_mem hq)
    have bound := rank_bound p s top rp rs
    rw [Finset.prod_insert non, Finset.prod_insert non, Finset.card_insert_of_notMem non,
      mul_pow, mul_pow]
    calc
      _ = 6*(∏ x ∈ s, x)^15*p^15 := by ac_rfl
      _ ≤ coefficient s.card*(∏ x ∈ s, (x-1))^15*p^15 := Nat.mul_le_mul_right _ (ih rs)
      _ = coefficient s.card*p^15*(∏ x ∈ s, (x-1))^15 := by ac_rfl
      _ ≤ coefficient (s.card+1)*(p-1)^15*(∏ x ∈ s, (x-1))^15 :=
        Nat.mul_le_mul_right _ (step _ _ rp bound)
      _ = _ := by rw [mul_assoc]

theorem support : OMA.R_mo_303516_R1_H1_R1.H4 := by
  intro m hm ho n3 mod8 half a z sq sq'
  have res := residues hm ho n3 sq sq'
  refine ⟨?_, res⟩
  have even := (Nat.totient_even (by omega : 2 < m)).two_dvd
  have low : 2*m.totient ≤ m := by omega
  have good (p : ℕ) (hp : p ∈ m.primeFactors) : allowed p := by
    refine ⟨res p hp, ?_⟩
    intro h5
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5)
      (Nat.prime_of_mem_primeFactors hp)).mp h5
    have := res p hp
    omega
  let d := m / ∏ p ∈ m.primeFactors, p
  have one : d * (∏ p ∈ m.primeFactors, p) = m :=
    Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)
  have two : d * (∏ p ∈ m.primeFactors, (p-1)) = m.totient :=
    (Nat.totient_eq_div_primeFactors_mul m).symm
  have bound : 6*m^15 ≤ coefficient m.primeFactors.card*m.totient^15 := by
    calc
      _ = (6*(∏ p ∈ m.primeFactors, p)^15)*d^15 := by
        rw [mul_assoc, mul_comm _ (d^15), ← mul_pow, one]
      _ ≤ (coefficient m.primeFactors.card*(∏ p ∈ m.primeFactors, (p-1))^15)*d^15 :=
        Nat.mul_le_mul_right _ (telescope _ good)
      _ = _ := by rw [mul_assoc, mul_comm _ (d^15), ← mul_pow, two]
  have pos := Nat.totient_pos.mpr (by omega : 0 < m)
  have scaled := (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left low 15)).trans bound
  rw [mul_pow, ← mul_assoc] at scaled
  have h := Nat.le_of_mul_le_mul_right scaled (by positivity)
  unfold coefficient at h
  split at h <;> omega

end OddTotientSupport

theorem OMA.solution : OMA.R_mo_303516_R1_H1_R1.H4 := OddTotientSupport.support
