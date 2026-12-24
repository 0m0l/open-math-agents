import OMAStatements.S_oeis_a085909

/-!
# Repeating a gap by preserving small divisors

Let p < q be consecutive primes. Every integer strictly between them
has a prime factor r with r² < q. Translating by a multiple of all such
small primes keeps the interior composite. By Bertrand these primes are
all below p. Dirichlet therefore gives infinitely many such translations
preserving either endpoint separately.

The two open steps ask for unbounded prime pairs at the original
distance, then for the ability to impose one more small prime divisor
on translations. Neither step requires the translated pair to be
consecutive. The conclusion below gives arbitrarily late recurrences.
-/

namespace OMA.R_oeis_a085909_R1

open Nat

/-- Each observed odd-prime gap occurs between arbitrarily large
primes, with intervening primes allowed. -/
def H1 : Prop := ∀ i : ℕ, 1 ≤ i → ∀ N : ℕ, ∃ t ≥ N,
    (nth Nat.Prime i + t).Prime ∧ (nth Nat.Prime (i+1) + t).Prime

/-- Impose one additional prime divisor r on translations of a prime
pair. Only the range r² < q and r < p is needed. -/
def H2 : Prop := ∀ p q r : ℕ, p.Prime → q.Prime → p < q →
    r.Prime → r < p → r^2 < q →
    (∀ N : ℕ, ∃ t ≥ N, (p+t).Prime ∧ (q+t).Prime ∧
      ∀ s : ℕ, s.Prime → s < r → s ∣ t) →
    ∀ N : ℕ, ∃ t ≥ N, (p+t).Prime ∧ (q+t).Prime ∧
      ∀ s : ℕ, s.Prime → s ≤ r → s ∣ t

lemma prime_mono : StrictMono (nth Nat.Prime) :=
  nth_strictMono infinite_setOfPred_prime

lemma least_next {i x : ℕ} (hx : x.Prime) (lt : nth Nat.Prime i < x) :
    nth Nat.Prime (i+1) ≤ x := by
  have id : nth Nat.Prime (Nat.count Nat.Prime x) = x := nth_count hx
  have le : i < Nat.count Nat.Prime x := prime_mono.lt_iff_lt.mp (by rwa [id])
  exact (prime_mono.monotone le).trans_eq id

lemma consecutive {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (empty : ∀ x : ℕ, p < x → x < q → ¬ x.Prime) :
    ∃ m, nth Nat.Prime m = p ∧ nth Nat.Prime (m+1) = q := by
  let m := Nat.count Nat.Prime p
  have e : nth Nat.Prime m = p := nth_count hp
  refine ⟨m,e,le_antisymm (least_next hq (by rwa [e])) ?_⟩
  by_contra! low
  exact empty _ (e ▸ prime_mono (Nat.lt_succ_self m)) low (prime_nth_prime _)

lemma bertrand (i : ℕ) : nth Nat.Prime (i+1) ≤ 2 * nth Nat.Prime i := by
  obtain ⟨x,hx,lt,le⟩ := exists_prime_lt_and_le_two_mul _ (prime_nth_prime i).ne_zero
  exact (least_next hx lt).trans le

lemma cutoff (i : ℕ) : (nth Nat.Prime (i+1) - 1).sqrt < nth Nat.Prime i := by
  have h := bertrand i
  have hp := (prime_nth_prime i).two_le
  rw [Nat.sqrt_lt]
  have hsq := Nat.mul_le_mul_right (nth Nat.Prime i) hp
  omega

/-- The original least prime factor of each interior number still
divides its translate. It is strictly smaller than that translate. -/
lemma interior (i t : ℕ)
    (div : ∀ s : ℕ, s.Prime → s ≤ (nth Nat.Prime (i+1) - 1).sqrt → s ∣ t) :
    ∀ y : ℕ, nth Nat.Prime i + t < y → y < nth Nat.Prime (i+1) + t → ¬ y.Prime := by
  intro y lo hi hy
  let x := y-t
  have left : nth Nat.Prime i < x := by unfold x; omega
  have right : x < nth Nat.Prime (i+1) := by unfold x; omega
  have hp := (prime_nth_prime i).two_le
  have non : ¬ x.Prime := fun hx => right.not_ge (least_next hx left)
  have pr := Nat.minFac_prime (show x ≠ 1 by omega)
  have le : x.minFac ≤ (nth Nat.Prime (i+1) - 1).sqrt := by
    rw [Nat.le_sqrt]
    have sq := Nat.minFac_sq_le_self (by omega : 0 < x) non
    rw [pow_two] at sq
    omega
  have d : x.minFac ∣ y := by
    have sum := dvd_add (minFac_dvd x) (div _ pr le)
    rwa [show x + t = y by unfold x; omega] at sum
  have eq := (Nat.prime_dvd_prime_iff_eq pr hy).mp d
  have := cutoff i
  omega

/-- Unconditional one-endpoint version. For either choice of the
endpoint e, arbitrarily late translates keep e prime and the entire
interior composite. -/
theorem one_endpoint (i e : ℕ)
    (he : e = nth Nat.Prime i ∨ e = nth Nat.Prime (i+1)) (N : ℕ) :
    ∃ t ≥ N, (e+t).Prime ∧
      ∀ y : ℕ, nth Nat.Prime i + t < y → y < nth Nat.Prime (i+1) + t → ¬ y.Prime := by
  let B := (nth Nat.Prime (i+1) - 1).sqrt
  have pe : e.Prime := by rcases he with rfl | rfl <;> exact prime_nth_prime _
  have lt : B < e := by
    rcases he with rfl | rfl
    · exact cutoff i
    · exact (cutoff i).trans (prime_mono (Nat.lt_succ_self i))
  have cop : e.Coprime (B.factorial) := by
    rw [pe.coprime_iff_not_dvd,pe.dvd_factorial]
    exact not_le.mpr lt
  obtain ⟨x,gt,px,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (e+N)
    (factorial_pos B).ne' cop
  have d : B.factorial ∣ x-e := (Nat.modEq_iff_dvd' (by omega : e ≤ x)).mp eq.symm
  refine ⟨x-e,by omega,by rwa [Nat.add_sub_of_le (by omega : e ≤ x)],interior i _ ?_⟩
  exact fun s hs le => (Nat.dvd_factorial hs.pos le).trans d

/-- Induct on the bound for the prime divisors to be preserved. -/
lemma refine_shifts (pairs : H1) (step : H2) (i : ℕ) (hi : 1 ≤ i)
    (b : ℕ) (hb : b ≤ (nth Nat.Prime (i+1) - 1).sqrt) :
    ∀ N : ℕ, ∃ t ≥ N, (nth Nat.Prime i+t).Prime ∧ (nth Nat.Prime (i+1)+t).Prime ∧
      ∀ s : ℕ, s.Prime → s ≤ b → s ∣ t := by
  induction b with
  | zero =>
    intro N
    obtain ⟨t,le,h,g⟩ := pairs i hi N
    refine ⟨t,le,h,g,?_⟩
    intro s hs l
    have := hs.two_le
    omega
  | succ b ih =>
    have prev := ih (by omega)
    by_cases pr : Nat.Prime (b+1)
    · have lt := hb.trans_lt (cutoff i)
      have sq : (b+1)^2 < nth Nat.Prime (i+1) := by
        rw [Nat.le_sqrt] at hb
        have := (prime_nth_prime (i+1)).pos
        rw [pow_two]
        omega
      apply step _ _ _ (prime_nth_prime i) (prime_nth_prime (i+1))
        (prime_mono (Nat.lt_succ_self i)) pr lt sq
      simpa only [Nat.lt_succ_iff] using prev
    · intro N
      obtain ⟨t,le,h,g,div⟩ := prev N
      refine ⟨t,le,h,g,?_⟩
      intro s hs l
      exact div s hs (by have : s ≠ b+1 := fun e => pr (e ▸ hs); omega)

/-- The construction moves the gap past any prescribed prime index. -/
theorem arbitrarily_late (pairs : H1) (step : H2) (i : ℕ) (hi : 1 ≤ i) (B : ℕ) :
    ∃ m > B, nth Nat.Prime (m+1) - nth Nat.Prime m =
      nth Nat.Prime (i+1) - nth Nat.Prime i := by
  obtain ⟨t,le,h,g,div⟩ := refine_shifts pairs step i hi _ le_rfl (nth Nat.Prime B + 1)
  have lt := prime_mono (Nat.lt_succ_self i)
  obtain ⟨m,e,f⟩ := consecutive h g (Nat.add_lt_add_right lt t) (interior i t div)
  refine ⟨m,prime_mono.lt_iff_lt.mp ?_,?_⟩
  · omega
  · rw [f,e]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085909.main := by
  exact fun h g i hi => arbitrarily_late h g i hi i

/-- The first step is necessary, by iterating recurrence and forgetting
that the two translated primes were consecutive. -/
theorem pairs_necessary (repeat_gap : type_of% @OMA.S_oeis_a085909.main) : H1 := by
  intro i hi N
  have late (B : ℕ) : ∃ m ≥ i+B, nth Nat.Prime (m+1) - nth Nat.Prime m =
      nth Nat.Prime (i+1) - nth Nat.Prime i := by
    induction B with
    | zero => exact ⟨i,le_rfl,rfl⟩
    | succ B ih =>
      obtain ⟨m,le,eq⟩ := ih
      obtain ⟨k,lt,g⟩ := repeat_gap m (by omega)
      exact ⟨k,by omega,g.trans eq⟩
  obtain ⟨m,le,eq⟩ := late (N + nth Nat.Prime i)
  have lower : m ≤ nth Nat.Prime m := prime_mono.id_le m
  have gap : N + nth Nat.Prime i ≤ nth Nat.Prime m := (Nat.le_add_left _ i).trans (le.trans lower)
  have li : nth Nat.Prime i < nth Nat.Prime (i+1) := prime_mono (Nat.lt_succ_self i)
  have lm : nth Nat.Prime m < nth Nat.Prime (m+1) := prime_mono (Nat.lt_succ_self m)
  let t := nth Nat.Prime m - nth Nat.Prime i
  have left : nth Nat.Prime i + t = nth Nat.Prime m := by unfold t; omega
  have right : nth Nat.Prime (i+1) + t = nth Nat.Prime (m+1) := by unfold t; omega
  refine ⟨t,by unfold t; omega,?_⟩
  rw [left,right]
  exact ⟨prime_nth_prime _,prime_nth_prime _⟩

end OMA.R_oeis_a085909_R1
