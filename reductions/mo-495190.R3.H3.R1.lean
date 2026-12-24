import OMAReductions.R_mo_495190_R3

/-!
# Prime powers of full order at the first level

For p = 2r + 1 with r an odd prime, a prime factor of p - 4 suffices at
the first level. Elsewhere at the first level use a lower bound on the
number of prime powers in the generating classes modulo p.

At the second level the same count, in a longer interval, can absorb
all the exceptional lifts. At most totient (p - 1) admissible integers
in the interval can fail to acquire the extra factor p in their order.
A successful prime power always yields its prime base.
-/

namespace OMA.R_mo_495190_R3_H3_R1

open Finset

/-- The safe-prime family admits a small witness dividing p - 4. -/
def H1 : Prop :=
  ∀ p r : ℕ, p.Prime → r.Prime → Odd r → p = 2*r + 1 →
    ∃ q : ℕ, q.Prime ∧ q ∣ p - 4 ∧ orderOf (q : ZMod p) = p - 1

/-- A quantitative first-level estimate away from the safe-prime family. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≠ 3 → (¬ ∃ r : ℕ, r.Prime ∧ Odd r ∧ p = 2*r+1) →
    (p-1).totient ≤ Nat.log 2 p * ((range (2*p)).filter fun a : ℕ =>
      IsPrimePow a ∧ a.Coprime (2*p) ∧ orderOf (a : ZMod p) = p-1).card

/-- A lower bound using the same classes modulo p up to twice the square. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → p ≠ 3 →
    (p-1).totient < ((range (2*p^2)).filter fun a : ℕ =>
      IsPrimePow a ∧ a.Coprime (2*p^2) ∧ orderOf (a : ZMod p) = p-1).card

theorem order_bound {a n : ℕ} (h : a.Coprime n) :
    orderOf (a : ZMod n) ∣ n.totient := by
  apply orderOf_dvd_of_pow_eq_one
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient h)

theorem base_of_power {a n : ℕ} (ha : IsPrimePow a) (hb : a < n) (hc : a.Coprime n)
    (ho : orderOf (a : ZMod n) = n.totient) :
    ∃ q : ℕ, q.Prime ∧ q < n ∧ orderOf (q : ZMod n) = n.totient := by
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff _).mp ha
  have hd := dvd_pow_self q hk.ne'
  refine ⟨q, hq, lt_of_le_of_lt (Nat.le_of_dvd (pow_pos hq.pos k) hd) hb, ?_⟩
  refine Nat.dvd_antisymm (order_bound (hc.coprime_dvd_left hd)) ?_
  rw [← ho, Nat.cast_pow]
  exact orderOf_pow_dvd _

theorem first_level {p a : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : a.Coprime (2*p)) (ha : orderOf (a : ZMod p) = p-1) :
    orderOf (a : ZMod (2*p)) = (2*p).totient := by
  refine Nat.dvd_antisymm (order_bound hc) ?_
  rw [Nat.totient_two_mul_of_odd ho, Nat.totient_prime hp, ← ha]
  exact OMA.R_mo_495190_R3.order_dvd_on_reduction (dvd_mul_left p 2) a

/-- In a cyclic unit group there are at most totient d representatives
of exact order d in the full interval. -/
theorem few_of_order {n d : ℕ} [NeZero n] [IsCyclic (ZMod n)ˣ]
    (hd : d ∣ n.totient) (S : Finset ℕ)
    (hS : ∀ a ∈ S, a < n ∧ a.Coprime n ∧ orderOf (a : ZMod n) = d) :
    S.card ≤ d.totient := by
  classical
  have hd' : d ∣ Fintype.card (ZMod n)ˣ := by rwa [ZMod.card_units_eq_totient]
  let T := univ.filter fun u : (ZMod n)ˣ => orderOf u = d
  have ht : T.card = d.totient := IsCyclic.card_orderOf_eq_totient hd'
  rw [← ht]
  let f : S → T := fun a =>
    ⟨ZMod.unitOfCoprime a.val (hS a.val a.property).2.1, mem_filter.mpr
      ⟨mem_univ _, by rw [← orderOf_units, ZMod.coe_unitOfCoprime]; exact (hS a.val a.property).2.2⟩⟩
  apply card_le_card_of_injective (f := f)
  intro a b hab
  have he : (a.val : ZMod n) = (b.val : ZMod n) := by
    simpa only [f, ZMod.coe_unitOfCoprime] using congrArg (fun u : T => (u.val : ZMod n)) hab
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hS a.val a.property).1,
    Nat.mod_eq_of_lt (hS b.val b.property).1] at he
  exact Subtype.ext he

theorem square_dichotomy {p a : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : a.Coprime (2*p^2)) (ha : orderOf (a : ZMod p) = p-1) :
    orderOf (a : ZMod (2*p^2)) = p-1 ∨
    orderOf (a : ZMod (2*p^2)) = (2*p^2).totient := by
  have h := OMA.R_mo_495190_R3.order_dvd_on_reduction
    (dvd_mul_of_dvd_right (dvd_pow_self p (by decide : 2 ≠ 0)) 2) a
  rw [ha] at h
  have ht : (2*p^2).totient = (p-1)*p := by
    rw [Nat.totient_two_mul_of_odd ho.pow, Nat.totient_prime_pow_succ hp 1, pow_one, mul_comm]
  have hd := order_bound hc
  obtain ⟨b,hb⟩ := h
  rw [ht,hb] at hd ⊢
  have hb' := (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left
    (Nat.sub_pos_of_lt hp.one_lt) hd)
  rcases hb' with rfl | rfl <;> simp

theorem square_witness {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (S : Finset ℕ) (hS : ∀ a ∈ S, a < 2*p^2 ∧ IsPrimePow a ∧
      a.Coprime (2*p^2) ∧ orderOf (a : ZMod p) = p-1) (h : (p-1).totient < S.card) :
    ∃ q : ℕ, q.Prime ∧ q < 2*p^2 ∧ orderOf (q : ZMod (2*p^2)) = (2*p^2).totient := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : IsCyclic (ZMod (2*p^2))ˣ :=
    (ZMod.isCyclic_units_two_mul_iff_of_odd _ ho.pow).mpr
      (ZMod.isCyclic_units_of_prime_pow p hp (ho.ne_two_of_dvd_nat dvd_rfl) 2)
  by_contra hn
  apply h.not_ge
  have hd : p-1 ∣ (2*p^2).totient := by
    rw [Nat.totient_two_mul_of_odd ho.pow, Nat.totient_prime_pow_succ hp 1]
    exact dvd_mul_left _ _
  refine few_of_order hd S ?_
  intro a ha
  obtain ⟨hb, hw, hc, hh⟩ := hS a ha
  exact ⟨hb,hc,(square_dichotomy hp ho hc hh).resolve_right fun hfull =>
    hn (base_of_power hw hb hc hfull)⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_495190_R3.H3 := by
  intro h1 h2 h3 p k hp ho hn hk
  rcases hk with rfl | rfl
  · rw [pow_one]
    by_cases hs : ∃ r : ℕ, r.Prime ∧ Odd r ∧ p = 2*r+1
    · obtain ⟨r,hr,hro,he⟩ := hs
      obtain ⟨q,hq,hd,hqord⟩ := h1 p r hp hr hro he
      have hr2 := hr.two_le
      have hb := Nat.le_of_dvd (show 0 < p-4 by omega) hd
      have hodd : Odd (p-4) := by rw [Nat.odd_iff] at ho ⊢; omega
      have hc : q.Coprime (2*p) := Nat.Coprime.mul_right (hodd.of_dvd_nat hd).coprime_two_right
        (Nat.coprime_primes hq hp |>.mpr (by omega))
      exact ⟨q, hq, by omega, first_level hp ho hc hqord⟩
    · have h := h2 p hp ho hn hs
      have hpos := lt_of_lt_of_le (Nat.totient_pos.mpr (Nat.sub_pos_of_lt hp.one_lt)) h
      obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_mul_pos_left hpos)
      obtain ⟨ha, hw, hc, hh⟩ := mem_filter.mp ha
      exact base_of_power hw (mem_range.mp ha) hc (first_level hp ho hc hh)
  · refine square_witness hp ho _ ?_ (h3 p hp ho hn)
    intro a ha
    exact ⟨mem_range.mp (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩

end OMA.R_mo_495190_R3_H3_R1

