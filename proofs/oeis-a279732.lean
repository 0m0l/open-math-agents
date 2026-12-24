import OMAStatements.S_oeis_a279732
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

/-! In stage j the leading factorial digit is at j!, and the incoming
unused lower capacity is r(j-1) units of (j-1)!. To exhaust x lower units
write x = T_b + u with u ≤ b, where T_b = b(b+1)/2. In the first block
the lower digits are 0,1,...,b. The functions A and C count the positive
lower digits and their leading-digit-weighted cost, respectively. -/

namespace OMA.R_oeis_a279732_R1
open OMA.S_oeis_a279732

/-- The factorial-base greedy process realizes the triangular recurrence
at the last term of each stage. -/
def H1 : Prop :=
  ∀ A C r : ℕ → ℕ, A 0 = 0 → C 0 = 0 → r 0 = 0 →
    (∀ b u : ℕ, 0 < b → u ≤ b →
      let x := b * (b + 1) / 2 + u
      A x = b + A u ∧ C x = b + C u + A u) →
    (∀ j : ℕ, ∃ h : ℕ, j + 1 = h * (h + 1) / 2 + C (r j) + r (j + 1) ∧
      r (j + 1) ≤ h) →
    ∀ j : ℕ, 0 < j → ∃ n : ℕ, j ≤ n ∧
      partialSum n + r j * j.factorial + 1 = (j + 1).factorial

/-- The integer recurrence has unboundedly many zero remainders. -/
def H2 : Prop :=
  ∃ A C r : ℕ → ℕ, A 0 = 0 ∧ C 0 = 0 ∧ r 0 = 0 ∧
    (∀ b u : ℕ, 0 < b → u ≤ b →
      let x := b * (b + 1) / 2 + u
      A x = b + A u ∧ C x = b + C u + A u) ∧
    (∀ j : ℕ, ∃ h : ℕ, j + 1 = h * (h + 1) / 2 + C (r j) + r (j + 1) ∧
      r (j + 1) ≤ h) ∧
    ∀ N : ℕ, ∃ j : ℕ, N < j ∧ r j = 0


/-- A saturated low factorial block forces each of its digits to be maximal. -/
lemma full_digit {s i : ℕ} (hs : (i+1).factorial ∣ s+1) : fdigit s i = i := by
  obtain ⟨t,ht⟩ := hs
  cases t with
  | zero => simp at ht
  | succ t =>
    have hf := Nat.factorial_pos i
    let q := (i+1)*t+i
    have he : s = (i.factorial-1) + i.factorial*q := by
      have hq : (i+1).factorial * (t+1) = i.factorial*q+i.factorial := by
        simp only [Nat.factorial_succ,q]
        ring
      omega
    unfold fdigit
    rw [he, Nat.add_mul_div_left _ _ hf]
    rw [Nat.div_eq_of_lt (by omega : i.factorial-1 < i.factorial)]
    simp [q, Nat.add_mod]

/-- Carry-free addition to a saturated block requires all matching digits
of the addend to vanish. -/
theorem factorial_dvd_addend (k s m : ℕ) (hs : k.factorial ∣ s+1)
    (hn : NoCarry s m) : k.factorial ∣ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · simp [hk]
    have hd : k.factorial ∣ m := ih ((Nat.factorial_dvd_factorial (by omega : k ≤ k+1)).trans hs)
    have hc := hn k (by omega)
    rw [full_digit hs] at hc
    have hz : fdigit m k = 0 := by omega
    obtain ⟨t,rfl⟩ := hd
    unfold fdigit at hz
    rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at hz
    obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero hz
    exact ⟨q,by rw [hq,Nat.factorial_succ]; ring⟩

theorem saturation_persists (k s m : ℕ) (hs : k.factorial ∣ s+1)
    (hn : NoCarry s m) : k.factorial ∣ s+m+1 := by
  have h := dvd_add hs (factorial_dvd_addend k s m hs hn)
  simpa only [Nat.add_right_comm s m 1] using h

lemma zero_digit {i m : ℕ} (hd : (i+1).factorial ∣ m) : fdigit m i = 0 := by
  obtain ⟨t,rfl⟩ := hd
  have he : (i+1).factorial*t = i.factorial*((i+1)*t) := by
    rw [Nat.factorial_succ]; ring
  unfold fdigit
  rw [he, Nat.mul_div_cancel_left _ (Nat.factorial_pos _)]
  simp

/-- When the positions below k are full, testing any prospective term below
(k+2)! reduces to a divisibility test and just the two displayed digits. -/
theorem two_digit_test {k s m : ℕ} (hk : 0 < k) (hs : k.factorial ∣ s+1)
    (hm : m < (k+2).factorial) :
    NoCarry s m ↔ k.factorial ∣ m ∧ fdigit s k + fdigit m k ≤ k ∧
      fdigit s (k+1) + fdigit m (k+1) ≤ k+1 := by
  constructor
  · intro h
    exact ⟨factorial_dvd_addend k s m hs h,h k hk,h (k+1) (by omega)⟩
  rintro ⟨hd,h0,h1⟩ i hi
  by_cases hl : i < k
  · have h := zero_digit ((Nat.factorial_dvd_factorial (by omega : i+1 ≤ k)).trans hd)
    rw [h,Nat.add_zero]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  by_cases he : i = k
  · simpa [he] using h0
  by_cases he' : i = k+1
  · simpa [he'] using h1
  have him : m < i.factorial := hm.trans_le (Nat.factorial_le (by omega))
  have hz : fdigit m i = 0 := by simp [fdigit,Nat.div_eq_of_lt him]
  rw [hz,Nat.add_zero]
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279732.main := by
  intro realize
  rintro ⟨A, C, r, hA, hC, hr, hcost, hstep, hzero⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨j, hj, hz⟩ := hzero N
  obtain ⟨n, hn, hsum⟩ := realize A C r hA hC hr hcost hstep j (by omega)
  refine ⟨n, ⟨by omega, j + 1, ?_⟩, by omega⟩
  simpa [hz] using hsum

end OMA.R_oeis_a279732_R1


-- Adapted from merged proof oeis-a279732.R1.H1 (blob a2e6185b6e7f17b6080813f9836c40e0c6de09c6).
namespace OMACompose1309Child0

-- Credit: @sashaMSU
-- The two-digit test and saturation lemma are from @minimumnz’s reduction.

/-!
The last two active digits form a finite greedy run at each stage.
A complete block uses lower digits 0 through b, where its triangular
sum fits the remaining lower capacity. The block count and the weighted
cost of its positive lower digits control the total upper capacity used.
-/

namespace FactorialGreedy

open OMA.S_oeis_a279732
open OMA.R_oeis_a279732_R1

private def tri (b : ℕ) : ℕ := b * (b + 1) / 2

private theorem tri_succ (b : ℕ) : tri (b + 1) = tri b + (b + 1) := by
  unfold tri
  rw [show (b + 1) * (b + 1 + 1) = b * (b + 1) + 2 * (b + 1) by ring,
    Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

private theorem tri_mono : Monotone tri :=
  monotone_nat_of_le_succ fun b => by rw [tri_succ]; omega

private theorem tri_ge (b : ℕ) : b ≤ tri b := by
  cases b with
  | zero => decide
  | succ b => rw [tri_succ]; omega

private theorem tri_add (q t : ℕ) : tri (q + t) = tri q + (tri t + q * t) := by
  induction t with
  | zero => simp [tri]
  | succ t ih =>
    rw [show q + (t + 1) = q + t + 1 by omega, tri_succ, tri_succ, ih]
    ring

private theorem split_tri (x : ℕ) : ∃ b u : ℕ, x = tri b + u ∧ u ≤ b := by
  induction x with
  | zero => exact ⟨0, 0, rfl, by decide⟩
  | succ x ih =>
    obtain ⟨b, u, he, hu⟩ := ih
    by_cases h : u < b
    · exact ⟨b, u + 1, by omega, by omega⟩
    · exact ⟨b + 1, 0, by rw [tri_succ]; omega, by omega⟩

private def term (i q d : ℕ) : ℕ := q * (i + 1).factorial + d * i.factorial

private theorem term_factor (i q d : ℕ) :
    term i q d = i.factorial * (q * (i + 1) + d) := by
  unfold term
  rw [Nat.factorial_succ]
  ring

private theorem digit_pair {i q d z : ℕ} (hd : d ≤ i)
    (hq : q ≤ i + 1) (hz : z < i.factorial) :
    fdigit (term i q d + z) i = d ∧ fdigit (term i q d + z) (i + 1) = q := by
  have hf := Nat.factorial_pos i
  have hf' := Nat.factorial_pos (i + 1)
  have hsmall : d * i.factorial + z < (i + 1).factorial := by
    rw [Nat.factorial_succ]
    calc
      d * i.factorial + z < (d + 1) * i.factorial := by rw [add_mul, one_mul]; omega
      _ ≤ (i + 1) * i.factorial := Nat.mul_le_mul_right _ (by omega)
  constructor
  · unfold fdigit
    rw [term_factor, Nat.add_comm, Nat.add_mul_div_left _ _ hf, Nat.div_eq_of_lt hz,
      zero_add]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (show d < i + 1 by omega)]
  · unfold fdigit term
    rw [show q * (i + 1).factorial + d * i.factorial + z =
      (d * i.factorial + z) + (i + 1).factorial * q by ring,
      Nat.add_mul_div_left _ _ hf', Nat.div_eq_of_lt hsmall, zero_add,
      Nat.mod_eq_of_lt (by omega)]

private theorem term_below {i q d : ℕ} (hd : d ≤ i) :
    term i q d < (q + 1) * (i + 1).factorial := by
  unfold term
  rw [add_mul, one_mul, add_lt_add_iff_left, Nat.factorial_succ]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)

private theorem sum_shape {i s spent x : ℕ} (hx : x ≤ i)
    (hs : s + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial) :
    s = term i spent (i - x) + (i.factorial - 1) := by
  have hf := Nat.factorial_pos i
  have hrest : (i - x) * i.factorial + x * i.factorial = i * i.factorial := by
    rw [← add_mul, Nat.sub_add_cancel hx]
  have hr : (spent + 1) * (i + 1).factorial =
      spent * (i + 1).factorial + i * i.factorial + i.factorial := by
    have he : (i + 1).factorial = i * i.factorial + i.factorial := by
      rw [Nat.factorial_succ, add_mul, one_mul]
    rw [add_mul, one_mul]
    omega
  unfold term
  omega

private theorem sum_divisible {i s spent x : ℕ}
    (hs : s + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial) :
    i.factorial ∣ s + 1 := by
  have hd : i.factorial ∣ (spent + 1) * (i + 1).factorial :=
    (Nat.factorial_dvd_factorial (by omega)).trans (dvd_mul_left _ _)
  rw [← hs, Nat.add_right_comm] at hd
  exact (Nat.dvd_add_iff_left (dvd_mul_left i.factorial x)).mpr hd

private theorem term_legal {i s spent x q d : ℕ} (hi : 0 < i) (hx : x ≤ i)
    (hd : d ≤ x) (hq : spent + q ≤ i + 1)
    (hs : s + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial) :
    NoCarry s (term i q d) := by
  have hb : term i q d < (i + 2).factorial :=
    (term_below (hd.trans hx)).trans_le (by
      rw [show i + 2 = (i + 1) + 1 by omega, Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega))
  apply (two_digit_test hi (sum_divisible hs) hb).mpr
  have hm := digit_pair (i := i) (q := q) (d := d) (z := 0) (hd.trans hx)
    (show q ≤ i + 1 by omega) (Nat.factorial_pos _)
  simp only [add_zero] at hm
  have hg := digit_pair (i := i) (q := spent) (d := i - x) (z := i.factorial - 1)
    (by omega) (by omega) (by have := Nat.factorial_pos i; omega)
  rw [sum_shape hx hs, hm.1, hm.2, hg.1, hg.2, term_factor]
  exact ⟨dvd_mul_right _ _, by omega, hq⟩

private theorem next_of_min {n m : ℕ} (hgt : (state n).1 < m)
    (hlegal : NoCarry (state n).2 m)
    (hmin : ∀ t : ℕ, (state n).1 < t → t < m → ¬ NoCarry (state n).2 t) :
    state (n + 1) = (m, (state n).2 + m) := by
  let candidates : Set ℕ := {t | (state n).1 < t ∧ NoCarry (state n).2 t}
  have hm : m ∈ candidates := ⟨hgt, hlegal⟩
  have hm0 : sInf candidates ≤ m := Nat.sInf_le hm
  have hs : sInf candidates ∈ candidates := Nat.sInf_mem ⟨m, hm⟩
  have he : sInf candidates = m := le_antisymm hm0
    (le_of_not_gt fun h => hmin _ hs.1 h hs.2)
  rw [state]
  change (sInf candidates, (state n).2 + sInf candidates) = _
  rw [he]

private theorem after_add {i s spent x q d : ℕ} (hd : d ≤ x)
    (hs : s + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial) :
    (s + term i q d) + (x - d) * i.factorial + 1 =
      (spent + q + 1) * (i + 1).factorial := by
  have hsub : (x - d) * i.factorial + d * i.factorial = x * i.factorial := by
    rw [← add_mul, Nat.sub_add_cancel hd]
  have hhigh : (spent + q + 1) * (i + 1).factorial =
      (spent + 1) * (i + 1).factorial + q * (i + 1).factorial := by ring
  unfold term
  omega

private theorem consecutive_gap {i s spent x q d m : ℕ}
    (hs : s + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial)
    (hlo : term i q d < m) (hhi : m < term i q (d + 1)) : ¬ NoCarry s m := by
  intro hc
  obtain ⟨v, rfl⟩ := factorial_dvd_addend i s m (sum_divisible hs) hc
  rw [term_factor] at hlo hhi
  have h₀ := Nat.lt_of_mul_lt_mul_left hlo
  have h₁ := Nat.lt_of_mul_lt_mul_left hhi
  omega

private theorem block_gap {i s spent x p q b m : ℕ} (hi : 0 < i)
    (hx : x ≤ b) (hb : b ≤ i) (hq : q ≤ i + 1) (hh : spent ≤ i + 1)
    (hs : s + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial)
    (hp : term i q b ≤ p) (hlo : p < m) (hhi : m < (q + 1) * (i + 1).factorial) :
    ¬ NoCarry s m := by
  intro hc
  obtain ⟨v, rfl⟩ := factorial_dvd_addend i s m (sum_divisible hs) hc
  rw [term_factor] at hp
  have h₀ := Nat.lt_of_mul_lt_mul_left (hp.trans_lt hlo)
  have hhigh : (q + 1) * (i + 1).factorial = i.factorial * ((q + 1) * (i + 1)) := by
    rw [Nat.factorial_succ]
    ring
  rw [hhigh] at hhi
  have h₁ := Nat.lt_of_mul_lt_mul_left hhi
  rw [add_mul, one_mul] at h₁
  obtain ⟨d, he⟩ : ∃ d : ℕ, v = q * (i + 1) + d ∧ b < d ∧ d ≤ i :=
    ⟨v - q * (i + 1), by omega, by omega, by omega⟩
  have hg := digit_pair (i := i) (q := spent) (d := i - x) (z := i.factorial - 1)
    (by omega) hh (by have := Nat.factorial_pos i; omega)
  have hm := digit_pair (i := i) (q := q) (d := d) (z := 0) he.2.2 hq
    (Nat.factorial_pos _)
  simp only [add_zero] at hm
  have failure := hc i hi
  have hmshape : i.factorial * v = term i q d := by rw [term_factor, he.1]
  rw [hmshape, sum_shape (hx.trans hb) hs, hg.1, hm.1] at failure
  omega

/-- The next block starts at the first multiple with leading digit q+1. -/
private structure Ready (i q spent x n : ℕ) : Prop where
  sum_eq : (state n).2 + x * i.factorial + 1 = (spent + 1) * (i + 1).factorial
  last_ge : q * (i + 1).factorial ≤ (state n).1
  last_lt : (state n).1 < (q + 1) * (i + 1).factorial
  blocked : ∀ m : ℕ, (state n).1 < m → m < (q + 1) * (i + 1).factorial →
    ¬ NoCarry (state n).2 m

private theorem run_block {i q s x n b : ℕ} (hi : 0 < i) (hx : x ≤ i)
    (hr : Ready i q s x n) (htri : tri b ≤ x) (hrest : x - tri b ≤ b)
    (hcap : s + (q + 1) * (b + 1) ≤ i + 1) :
    Ready i (q + 1) (s + (q + 1) * (b + 1)) (x - tri b) (n + b + 1) := by
  have hb : b ≤ i := (tri_ge b).trans (htri.trans hx)
  have use_budget (d : ℕ) (hd : d ≤ b) : s + (q + 1) * (d + 1) ≤ i + 1 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left (q + 1) (by omega : d + 1 ≤ b + 1)) s).trans hcap
  have hlead : q + 1 ≤ i + 1 := by have := use_budget 0 (by omega); simp at this; omega
  have run (d : ℕ) (hd : d ≤ b) :
      (state (n + d + 1)).1 = term i (q + 1) d ∧
      (state (n + d + 1)).2 + (x - tri d) * i.factorial + 1 =
        (s + (q + 1) * (d + 1) + 1) * (i + 1).factorial := by
    induction d with
    | zero =>
      have hbudget : s + (q + 1) ≤ i + 1 := by simpa using use_budget 0 (by omega)
      have hnext := next_of_min (show (state n).1 < term i (q + 1) 0 by
        simpa [term] using hr.last_lt)
        (term_legal hi hx (Nat.zero_le x) hbudget hr.sum_eq)
        (fun m hgt hlt => hr.blocked m hgt (by simpa [term] using hlt))
      have hsum := after_add (q := q + 1) (Nat.zero_le x) hr.sum_eq
      simpa [tri, hnext, Nat.add_assoc] using hsum
    | succ d ih =>
      obtain ⟨hp, hs⟩ := ih (by omega)
      have hroom : d + 1 ≤ x - tri d := by
        have he := (tri_mono hd).trans htri
        rw [tri_succ] at he
        omega
      have hbudget : s + (q + 1) * (d + 1) + (q + 1) ≤ i + 1 := by
        simpa only [Nat.mul_succ, Nat.add_assoc] using use_budget (d + 1) hd
      have increase : (state (n + d + 1)).1 < term i (q + 1) (d + 1) := by
        rw [hp, term_factor, term_factor]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.factorial_pos _)
      have hnext := next_of_min increase
        (term_legal hi (by omega) hroom hbudget hs)
        (fun m hgt hlt => consecutive_gap hs (hp ▸ hgt) hlt)
      rw [show n + (d + 1) + 1 = (n + d + 1) + 1 by omega, hnext]
      refine ⟨rfl, ?_⟩
      have hsum := after_add (q := q + 1) hroom hs
      simpa only [tri_succ, Nat.sub_sub, Nat.mul_succ, Nat.add_assoc] using hsum
  obtain ⟨hfinal, hsum⟩ := run b le_rfl
  refine ⟨hsum, ?_, ?_, ?_⟩
  · rw [hfinal]
    exact Nat.le_add_right _ _
  · rw [hfinal]
    exact term_below hb
  · intro m hgt hlt
    exact block_gap hi hrest hb hlead hcap hsum hfinal.ge hgt hlt


private inductive Plan : ℕ → ℕ → Prop
  | nil : Plan 0 0
  | cons {b u t : ℕ} (positive : 0 < b) (remainder : u ≤ b) (tail : Plan u t) :
      Plan (tri b + u) (t + 1)

private theorem plan_exists (x : ℕ) : ∃ t : ℕ, Plan x t := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      exact ⟨0, Plan.nil⟩
    obtain ⟨b, u, he, hu⟩ := split_tri x
    have hb : 0 < b := by
      by_contra! hb
      interval_cases b
      simp [tri] at he
      omega
    have hu' : u < x := by have := tri_ge b; omega
    obtain ⟨t, hp⟩ := ih u hu'
    rw [he]
    exact ⟨t + 1, Plan.cons hb hu hp⟩

private def Costs (A C : ℕ → ℕ) : Prop :=
  ∀ b u : ℕ, 0 < b → u ≤ b →
    A (tri b + u) = b + A u ∧ C (tri b + u) = b + C u + A u

private theorem plan_counts {A C : ℕ → ℕ} (hA : A 0 = 0) (hC : C 0 = 0)
    (rule : Costs A C) {x t : ℕ} (p : Plan x t) :
    t ≤ x ∧ A x ≤ x ∧ C x ≤ tri x := by
  induction p with
  | nil => simp [hA, hC, tri]
  | @cons b u t hb hu p ih =>
    obtain ⟨hp, ha, hc⟩ := ih
    have ht := tri_ge b
    have hsum : 1 ≤ tri b + u := by omega
    have hmon := tri_mono (show u ≤ tri b + u - 1 by omega)
    have he := tri_succ (tri b + u - 1)
    rw [Nat.sub_add_cancel hsum] at he
    rw [(rule b u hb hu).1, (rule b u hb hu).2]
    exact ⟨by omega, by omega, by omega⟩

private theorem linear_budget (x : ℕ) (hx : 5 ≤ x) : 4 * x + 1 ≤ tri (x + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction d with
  | zero => decide
  | succ d ih =>
    rw [show 5 + (d + 1) + 1 = (5 + d + 1) + 1 by omega, tri_succ]
    omega

private theorem plan_budget {A C : ℕ → ℕ} (hA : A 0 = 0) (hC : C 0 = 0)
    (rule : Costs A C) (x : ℕ) : ∃ t : ℕ, Plan x t ∧ tri t + C x ≤ tri (x + 1) := by
  by_cases hx : x < 5
  · have p1 : Plan 1 1 := Plan.cons (b := 1) (by decide) (by decide) Plan.nil
    have a1 : A 1 = 1 := by simpa [tri, hA] using (rule 1 0 (by decide) (by decide)).1
    have c1 : C 1 = 1 := by simpa [tri, hA, hC] using (rule 1 0 (by decide) (by decide)).2
    interval_cases x
    · exact ⟨0, Plan.nil, by norm_num [hC, tri]⟩
    · exact ⟨1, p1, by norm_num [c1, tri]⟩
    · refine ⟨2, Plan.cons (b := 1) (by decide) (by decide) p1, ?_⟩
      have hc2 : C 2 = 3 := by simpa [tri, a1, c1] using (rule 1 1 (by decide) (by decide)).2
      norm_num [hc2, tri]
    · refine ⟨1, Plan.cons (b := 2) (by decide) (by decide) Plan.nil, ?_⟩
      have hc3 : C 3 = 2 := by simpa [tri, hA, hC] using (rule 2 0 (by decide) (by decide)).2
      norm_num [hc3, tri]
    · refine ⟨2, Plan.cons (b := 2) (by decide) (by decide) p1, ?_⟩
      have hc4 : C 4 = 4 := by simpa [tri, a1, c1] using (rule 2 1 (by decide) (by decide)).2
      norm_num [hc4, tri]
  obtain ⟨t, p⟩ := plan_exists x
  refine ⟨t, p, ?_⟩
  cases p with
  | nil => omega
  | @cons b u t hb hu p =>
    obtain ⟨ht, ha, hc⟩ := plan_counts hA hC rule p
    have htr := tri_mono (show t + 1 ≤ u + 1 by omega)
    rw [tri_succ u] at htr
    have hu' := tri_mono hu
    have hb' := tri_ge b
    rw [(rule b u hb hu).2]
    exact (show tri (t + 1) + (b + C u + A u) ≤ 4 * (tri b + u) + 1 by omega).trans
      (linear_budget _ (by omega))

/-- Cost of the positive-lower-digit blocks, starting after leading digit q. -/
private def cost (A C : ℕ → ℕ) (q x t : ℕ) : ℕ := tri t + q * t + C x + q * A x

private theorem run_plan {A C : ℕ → ℕ} (hA : A 0 = 0) (hC : C 0 = 0) (rule : Costs A C)
    {i x t : ℕ} (p : Plan x t) (hi : 0 < i) (hx : x ≤ i) {q s n : ℕ}
    (hr : Ready i q s x n) (hcap : s + cost A C q x t ≤ i + 1) :
    ∃ n' : ℕ, n + t ≤ n' ∧ Ready i (q + t) (s + cost A C q x t) 0 n' := by
  induction p generalizing q s n with
  | nil => exact ⟨n, by simp, by simpa [cost, hA, hC, tri] using hr⟩
  | @cons b u t hb hu p ih =>
    have hcost : cost A C q (tri b + u) (t + 1) =
        (q + 1) * (b + 1) + cost A C (q + 1) u t := by
      unfold cost
      rw [tri_succ, (rule b u hb hu).1, (rule b u hb hu).2]
      ring
    rw [hcost] at hcap
    have hnew := run_block hi hx hr (b := b) (by omega) (by omega) (by omega)
    have hrest : tri b + u - tri b = u := by omega
    rw [hrest] at hnew
    obtain ⟨n', hn', hnshape⟩ := ih (by omega : u ≤ i) hnew (by omega)
    refine ⟨n', by omega, ?_⟩
    rw [hcost, show q + (t + 1) = q + 1 + t by omega]
    simpa only [Nat.add_assoc] using hnshape

private theorem run_zeros {i q s n : ℕ} (hi : 0 < i) (hr : Ready i q s 0 n)
    (k : ℕ) (hcap : s + (tri k + q * k) ≤ i + 1) :
    Ready i (q + k) (s + (tri k + q * k)) 0 (n + k) := by
  induction k with
  | zero => simpa [tri] using hr
  | succ k ih =>
    have he : tri (k + 1) + q * (k + 1) = (tri k + q * k) + (q + k + 1) := by
      rw [tri_succ]
      ring
    rw [he] at hcap ⊢
    have hs := ih (by omega)
    have hstep := run_block (b := 0) hi (Nat.zero_le i) hs (by decide) (by decide)
      (by simpa only [zero_add, mul_one, Nat.add_assoc] using hcap)
    simpa only [tri, Nat.zero_mul, Nat.zero_div, Nat.sub_zero, Nat.zero_add,
      Nat.mul_one, Nat.add_assoc, Nat.add_zero] using hstep


private theorem plan_zero {x t : ℕ} (p : Plan x t) (h : t = 0) : x = 0 := by
  cases p with
  | nil => rfl
  | cons => omega

/-- The first unused multiple of j! above the last term exceeds the remainder. -/
private structure EndStage (r : ℕ → ℕ) (j n h : ℕ) : Prop where
  index_le : j ≤ n
  remainder_le : r j ≤ h
  cost_le : tri h + r j ≤ j
  last_ge : h * j.factorial ≤ (state n).1
  last_lt : (state n).1 < (j + 1).factorial
  sum_eq : (state n).2 + r j * j.factorial + 1 = (j + 1).factorial

private theorem start_state : state 1 = (1, 1) := by
  have hzero : state 0 = (0, 0) := rfl
  have allowed : NoCarry (state 0).2 1 := by
    rw [hzero]
    intro i hi
    simp only [fdigit, Nat.zero_div, Nat.zero_mod, zero_add]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have first := next_of_min (n := 0) (m := 1) (by rw [hzero]; decide) allowed
    (fun t hgt hlt => by rw [hzero] at hgt; omega)
  simpa only [hzero, zero_add] using first

private theorem advance_stage {A C r : ℕ → ℕ} (hA : A 0 = 0) (hC : C 0 = 0)
    (rule : Costs A C) {i n prev h : ℕ} (hi : 0 < i) (previous : EndStage r i n prev)
    (he : i + 1 = tri h + C (r i) + r (i + 1)) (hrem : r (i + 1) ≤ h) :
    ∃ n', EndStage r (i + 1) n' h := by
  have hprev := tri_ge prev
  have hprev_le : prev ≤ i := by have := previous.cost_le; omega
  have hx : r i ≤ i := previous.remainder_le.trans hprev_le
  have hstart : Ready i 0 0 (r i) n := by
    refine ⟨by simpa using previous.sum_eq, by simp, by simpa using previous.last_lt, ?_⟩
    intro m hm hlt
    exact block_gap (q := 0) (spent := 0) hi previous.remainder_le hprev_le (by omega)
      (by omega) (by simpa using previous.sum_eq)
      (by simpa [term] using previous.last_ge) hm hlt
  obtain ⟨t, hp, hc⟩ := plan_budget hA hC rule (r i)
  have hbudget : tri t + C (r i) ≤ i + 1 := by
    apply hc.trans
    rw [tri_succ]
    have hmon := tri_mono previous.remainder_le
    have hprev := previous.cost_le
    omega
  have ht : t ≤ h := by
    by_contra! hlt
    have hmon := tri_mono (show h + 1 ≤ t by omega)
    rw [tri_succ] at hmon
    omega
  have hpos : 0 < h := by
    by_contra! hle
    have hh : h = 0 := by omega
    have hzero := plan_zero hp (show t = 0 by omega)
    rw [hzero, hC, hh] at he
    simp [tri] at he
    omega
  have hle : h ≤ i + 1 := by have := tri_ge h; omega
  obtain ⟨m, hm, hspent⟩ := run_plan hA hC rule hp hi hx hstart (by simpa [cost] using hbudget)
  simp only [zero_add] at hspent
  let k := h - t
  have hk : h = t + k := by dsimp [k]; omega
  have hcost : cost A C 0 (r i) t + (tri k + t * k) = tri h + C (r i) := by
    rw [hk, tri_add]
    simp only [cost, zero_mul, add_zero]
    ring
  have hcap : cost A C 0 (r i) t + (tri k + t * k) ≤ i + 1 := by rw [hcost]; omega
  have hdone := run_zeros hi hspent k hcap
  rw [hcost, ← hk] at hdone
  refine ⟨m + k, ?_⟩
  refine ⟨?_, hrem, by omega, hdone.last_ge, ?_, ?_⟩
  · have hin := previous.index_le
    omega
  · apply hdone.last_lt.trans_le
    rw [Nat.factorial_succ (i + 1)]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hf := hdone.sum_eq
    simp only [zero_mul, add_zero] at hf
    calc
      (state (m + k)).2 + r (i + 1) * (i + 1).factorial + 1 =
          ((state (m + k)).2 + 1) + r (i + 1) * (i + 1).factorial := by ring
      _ = (tri h + C (r i) + 1) * (i + 1).factorial + r (i + 1) * (i + 1).factorial := by
        rw [hf]
      _ = (i + 1 + 1).factorial := by
        rw [← add_mul, Nat.factorial_succ]
        congr 1
        omega

private theorem realize : H1 := by
  intro A C r hA hC hr rule steps j hj
  have rule' : Costs A C := rule
  have all_stages (i : ℕ) : ∃ n h, EndStage r (i + 1) n h := by
    induction i with
    | zero =>
      obtain ⟨h, he, hb⟩ := steps 0
      change 1 = tri h + C (r 0) + r 1 at he
      rw [hr, hC, add_zero] at he
      have htri := tri_ge h
      have hh : h = 1 := by
        by_cases hz : h = 0
        · have hbad : r 1 ≤ 0 := by simpa [hz] using hb
          have hbad' : 1 = r 1 := by simpa [hz, tri] using he
          omega
        · omega
      have hr1 : r 1 = 0 := by
        rw [hh] at he
        norm_num [tri] at he
        omega
      refine ⟨1, 1, ?_⟩
      constructor <;> norm_num [hr1, tri, start_state]
    | succ i ih =>
      obtain ⟨n, previous, hn⟩ := ih
      obtain ⟨h, he, hrem⟩ := steps (i + 1)
      obtain ⟨n', hn'⟩ := advance_stage hA hC rule' (by omega : 0 < i + 1) hn he hrem
      exact ⟨n', h, hn'⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  obtain ⟨n, h, hn⟩ := all_stages i
  exact ⟨n, hn.index_le, hn.sum_eq⟩

end FactorialGreedy

theorem result : OMA.R_oeis_a279732_R1.H1 := FactorialGreedy.realize

end OMACompose1309Child0

-- Adapted from merged proof oeis-a279732.R1.H2 (blob f3bbaac200116effaa5d3f59600403e4372ae0e2).
namespace OMACompose1309Child1


-- Adapted from reductions/oeis-a279732.R1.H2.R1.lean

/-!
Réduction du problème des retours de la suite A279732 de Rémy Sigrist.
Une graine est un bloc où toute trajectoire de coût pondéré atteint le bord
sans le dépasser. H1 transporte cette propriété finie jusqu'à un bloc de
la suite canonique. H2 demande des graines à des poids arbitrairement grands.
-/
namespace OMA.R_oeis_a279732_R1_H2_R1

/-- Localisation d'un retour nul à partir d'une seule graine de poids d. -/
def H1 : Prop :=
  ∃ A C r : ℕ → ℕ, A 0 = 0 ∧ C 0 = 0 ∧ r 0 = 0 ∧
    (∀ b u : ℕ, 0 < b → u ≤ b →
      let x := b * (b + 1) / 2 + u
      A x = b + A u ∧ C x = b + C u + A u) ∧
    (∀ j : ℕ, ∃ h : ℕ, j + 1 = h * (h + 1) / 2 + C (r j) + r (j + 1) ∧
      r (j + 1) ≤ h) ∧
    ∀ d K : ℕ, (let F := fun x => C x + d * A x
      (∀ x ≤ K, F x + d * (d + 1) + 1 ≤ K) ∧
      ∀ (h : ℕ) (x : ℕ → ℕ), (∀ i ≤ h, x i < K) →
        (∀ i < h, x (i + 1) + F (x i) = K + i) → h ≤ F (x h)) →
      let B := (fun k : ℕ => k * (k + 1) / 2 + k)^[d] K
      ∃ j : ℕ, d + K ≤ j ∧ B * (B + 1) / 2 ≤ j ∧ j < (B + 1) * (B + 2) / 2 ∧ r j = 0

/-- Existence de blocs forçants pour des poids non bornés. -/
def H2 : Prop :=
  ∀ A C : ℕ → ℕ, A 0 = 0 → C 0 = 0 →
    (∀ b u : ℕ, 0 < b → u ≤ b →
      let x := b * (b + 1) / 2 + u
      A x = b + A u ∧ C x = b + C u + A u) →
    ∀ N : ℕ, ∃ d K : ℕ, N < d ∧ (let F := fun x => C x + d * A x
      (∀ x ≤ K, F x + d * (d + 1) + 1 ≤ K) ∧
      ∀ (h : ℕ) (x : ℕ → ℕ), (∀ i ≤ h, x i < K) →
        (∀ i < h, x (i + 1) + F (x i) = K + i) → h ≤ F (x h))

theorem main : H1 → H2 → OMA.R_oeis_a279732_R1.H2 := by
  rintro ⟨A,C,r,hA,hC,hr,hcost,hstep,htransport⟩ hseeds
  refine ⟨A,C,r,hA,hC,hr,hcost,hstep,?_⟩
  intro N
  obtain ⟨d,K,hd,hs⟩ := hseeds A C hA hC hcost N
  obtain ⟨j,hj,_,_,hz⟩ := htransport d K hs
  exact ⟨j,by omega,hz⟩

end OMA.R_oeis_a279732_R1_H2_R1


-- Adapted from proofs/oeis-a279732.R1.H2.R1.H1.lean
namespace Child0


/-!
Triangular forcing seeds for OEIS A279732 (Remy Sigrist).
The definitions of the canonical mechanism follow minimumnz's parent R1.
Its realization was already announced by minimumnz and rothsa; no new
realization result is claimed here. The new argument transports a finite
first-crossing barrier through weighted triangular costs and reduces H2
to forcing seeds at unbounded weights. That remaining assertion is not
proved here. The transport and canonical bridge were independently checked
on paper and then compiled with the exact parent import.
-/

namespace A279732Canonical

def tri (n : ℕ) : ℕ := n * (n + 1) / 2

lemma two_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  have h : 2 ∣ n * (n + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self n)
  exact Nat.mul_div_cancel' h

@[simp] lemma tri_zero : tri 0 = 0 := by norm_num [tri]

lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + n + 1 := by
  have h := two_tri n
  have h' := two_tri (n + 1)
  nlinarith

lemma le_tri (n : ℕ) : n ≤ tri n := by
  have h := two_tri n
  nlinarith [Nat.mul_self_le_mul_self (show 1 ≤ n + 1 by omega)]

lemma tri_strictMono : StrictMono tri := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [tri_succ]
  omega

def rank (x : ℕ) : ℕ := Nat.findGreatest (fun b => tri b ≤ x) x
def rem (x : ℕ) : ℕ := x - tri (rank x)

lemma rank_tri_le (x : ℕ) : tri (rank x) ≤ x := by
  exact Nat.findGreatest_spec (P := fun b => tri b ≤ x) (m := 0)
    (Nat.zero_le x) (by simp)

lemma lt_tri_rank_succ (x : ℕ) : x < tri (rank x + 1) := by
  by_contra h
  have ht : tri (rank x + 1) ≤ x := by omega
  have hb : rank x + 1 ≤ x := (le_tri _).trans ht
  have := Nat.findGreatest_is_greatest (P := fun b => tri b ≤ x)
    (n := x) (k := rank x + 1) (by unfold rank; omega) hb
  exact this ht

lemma decomp (x : ℕ) : x = tri (rank x) + rem x ∧ rem x ≤ rank x := by
  have h := rank_tri_le x
  have h' := lt_tri_rank_succ x
  rw [tri_succ] at h'
  unfold rem
  omega

lemma rank_eq {x b u : ℕ} (hx : x = tri b + u) (hu : u ≤ b) : rank x = b := by
  have hd := decomp x
  rcases lt_trichotomy (rank x) b with h | h | h
  · have hh := tri_strictMono.monotone (show rank x + 1 ≤ b by omega)
    rw [tri_succ] at hh
    omega
  · exact h
  · have hh := tri_strictMono.monotone (show b + 1 ≤ rank x by omega)
    rw [tri_succ] at hh
    omega

lemma rem_eq {x b u : ℕ} (hx : x = tri b + u) (hu : u ≤ b) : rem x = u := by
  rw [rem, rank_eq hx hu, hx]
  omega

@[simp] lemma rank_zero : rank 0 = 0 := rank_eq (b := 0) (u := 0) (by simp) (by omega)
@[simp] lemma rem_zero : rem 0 = 0 := by simp [rem]

lemma rank_pos {x : ℕ} (hx : 0 < x) : 0 < rank x := by
  have h := lt_tri_rank_succ x
  by_contra hn
  have hz : rank x = 0 := by omega
  simp [hz, tri] at h
  omega

lemma rem_lt {x : ℕ} (hx : 0 < x) : rem x < x := by
  have hd := decomp x
  have hp := rank_pos hx
  have hle := le_tri (rank x)
  omega

def cost : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | x + 1 =>
      let b := rank (x + 1)
      let q := cost (rem (x + 1))
      (b + q.1, b + q.2 + q.1)
termination_by x => x
decreasing_by exact rem_lt (by omega)

def A (x : ℕ) : ℕ := (cost x).1
def C (x : ℕ) : ℕ := (cost x).2

@[simp] lemma A_zero : A 0 = 0 := by simp [A, cost]
@[simp] lemma C_zero : C 0 = 0 := by simp [C, cost]

lemma cost_step {x : ℕ} (hx : 0 < x) :
    A x = rank x + A (rem x) ∧ C x = rank x + C (rem x) + A (rem x) := by
  cases x with
  | zero => omega
  | succ x => simp [A, C, cost]

lemma cost_tri (b u : ℕ) (hb : 0 < b) (hu : u ≤ b) :
    A (tri b + u) = b + A u ∧ C (tri b + u) = b + C u + A u := by
  have hp : 0 < tri b + u := by have := le_tri b; omega
  simpa only [rank_eq (x := tri b + u) rfl hu, rem_eq (x := tri b + u) rfl hu]
    using cost_step hp

lemma cost_linear (x : ℕ) : A x ≤ x ∧ C x ≤ 2 * x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
      by_cases hx : x = 0
      · subst x; simp
      have hp : 0 < x := by omega
      have hs := cost_step hp
      have hd := decomp x
      have hi := ih (rem x) (rem_lt hp)
      have hb := rank_pos hp
      have ht := two_tri (rank x)
      constructor
      · have := le_tri (rank x)
        omega
      · have hbb : rank x ≤ (rank x)^2 := Nat.le_self_pow (by omega) _
        nlinarith

def r : ℕ → ℕ
  | 0 => 0
  | j + 1 => rem (j + 1 - C (r j))

lemma twice_le_tri_add_one (u : ℕ) : 2 * u ≤ tri u + 1 := by
  have ht := two_tri u
  rcases u with _ | _ | u
  · simp
  · norm_num [tri]
  · nlinarith

lemma remainder_budget (j : ℕ) : tri (r j) ≤ j := by
  induction j with
  | zero => simp [r]
  | succ j ih =>
      have hc := (cost_linear (r j)).2
      have ht := twice_le_tri_add_one (r j)
      have hb : C (r j) ≤ j + 1 := by omega
      have hd := decomp (j + 1 - C (r j))
      have hm := tri_strictMono.monotone hd.2
      change tri (rem (j + 1 - C (r j))) ≤ j + 1
      omega

lemma recurrence (j : ℕ) : ∃ h : ℕ,
    j + 1 = tri h + C (r j) + r (j + 1) ∧ r (j + 1) ≤ h := by
  have ht := remainder_budget j
  have h2 := twice_le_tri_add_one (r j)
  have hc := (cost_linear (r j)).2
  have hb : C (r j) ≤ j + 1 := by omega
  have hd := decomp (j + 1 - C (r j))
  refine ⟨rank (j + 1 - C (r j)), ?_, ?_⟩
  · change j + 1 = tri (rank (j + 1 - C (r j))) + C (r j) +
      rem (j + 1 - C (r j))
    omega
  · exact hd.2

end A279732Canonical




namespace A279732Forcing

/-- Every finite path below `K` reaches the level without overshooting it.
The next state would be `K + h - F (x h)`, so the last inequality is the
barrier excluding a strict overshoot. -/
def Forces (F : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ (h : ℕ) (x : ℕ → ℕ),
    (∀ i ≤ h, x i < K) →
    (∀ i < h, x (i + 1) + F (x i) = K + i) →
    h ≤ F (x h)

/-- A shifted terminal interval transports the first-crossing barrier. -/
theorem transport {F G : ℕ → ℕ} {T K B E M : ℕ}
    (hB : 0 < B) (hmargin : M + E + 1 ≤ K)
    (hbound : ∀ x < T + K, F x ≤ B + M)
    (hlower : ∀ x < T + K, T + K ≤ x + B + M → B ≤ F x + E)
    (hblock : ∀ w < K, F (T + w) = B + G w)
    (hforce : Forces G K) : Forces F (T + K) := by
  intro h x hx hrec
  by_cases hh0 : h = 0
  · omega
  have hl : ∀ i, 1 ≤ i → i ≤ h → T + K + i - 1 ≤ x i + B + M := by
    intro i hi hih
    have he := hrec (i - 1) (by omega)
    have hb := hbound (x (i - 1)) (hx _ (by omega))
    have hi' : i - 1 + 1 = i := by omega
    rw [hi'] at he
    omega
  by_cases hh : h < B
  · have hlh := hl h (by omega) le_rfl
    have hw := hlower (x h) (hx h le_rfl) (by omega)
    by_contra hn
    have hTx : T ≤ x h := by omega
    have he := hblock (x h - T) (by have := hx h le_rfl; omega)
    have hs : T + (x h - T) = x h := by omega
    rw [hs] at he
    omega
  · have hBh : B ≤ h := by omega
    let w : ℕ → ℕ := fun i => x (B + i) - T
    have hwlow : ∀ i ≤ h - B, T ≤ x (B + i) := by
      intro i hi
      have he := hl (B + i) (by omega) (by omega)
      omega
    have hwlt : ∀ i ≤ h - B, w i < K := by
      intro i hi
      have he := hx (B + i) (by omega)
      dsimp [w]
      omega
    have hwF : ∀ i ≤ h - B, F (x (B + i)) = B + G (w i) := by
      intro i hi
      have he := hblock (w i) (hwlt i hi)
      have hs : T + w i = x (B + i) := by
        have := hwlow i hi
        dsimp [w]
        omega
      rwa [hs] at he
    have hwrec : ∀ i < h - B, w (i + 1) + G (w i) = K + i := by
      intro i hi
      have he := hrec (B + i) (by omega)
      have hf := hwF i (by omega)
      have hs := hwlow (i + 1) (by omega)
      have hi' : B + i + 1 = B + (i + 1) := by omega
      rw [hi', hf] at he
      dsimp [w] at *
      omega
    have hc := hforce (h - B) w hwlt hwrec
    have hf := hwF (h - B) le_rfl
    have hs : B + (h - B) = h := by omega
    rw [hs] at hf
    omega

end A279732Forcing


namespace A279732Forcing

open A279732Canonical

def F (d x : ℕ) : ℕ := C x + d * A x

lemma F_decomp (d x : ℕ) :
    F d x = (d + 1) * rank x + F (d + 1) (rem x) := by
  by_cases hx : x = 0
  · subst x; simp [F]
  have hs := cost_step (show 0 < x by omega)
  simp only [F]
  rw [hs.1, hs.2]
  ring

lemma F_tri (d b u : ℕ) (hu : u ≤ b) :
    F d (tri b + u) = (d + 1) * b + F (d + 1) u := by
  rw [F_decomp, rank_eq rfl hu, rem_eq rfl hu]

lemma rank_le_F (d x : ℕ) : (d + 1) * rank x ≤ F d x := by
  rw [F_decomp]
  omega

lemma rank_le_of_le_block {x K : ℕ} (hx : x ≤ tri K + K) : rank x ≤ K := by
  by_contra hn
  have ht := tri_strictMono.monotone (show K + 1 ≤ rank x by omega)
  have hd := rank_tri_le x
  rw [tri_succ] at ht
  omega

lemma le_rank_of_tri_le {b x : ℕ} (hx : tri b ≤ x) : b ≤ rank x := by
  by_contra hn
  have ht := tri_strictMono.monotone (show rank x + 1 ≤ b by omega)
  have hd := lt_tri_rank_succ x
  omega

lemma F_bound_block {d K M : ℕ}
    (hmax : ∀ u ≤ K, F (d + 1) u ≤ M) :
    ∀ x ≤ tri K + K, F d x ≤ (d + 1) * K + M := by
  intro x hx
  have hr := rank_le_of_le_block hx
  have hd := decomp x
  have hm := hmax (rem x) (hd.2.trans hr)
  have hp := Nat.mul_le_mul_left (d + 1) hr
  rw [F_decomp]
  omega

theorem weighted_transport {d K M : ℕ}
    (hmargin : M + (d + 1) * (d + 2) + 1 ≤ K)
    (hmax : ∀ u ≤ K, F (d + 1) u ≤ M)
    (hforce : Forces (F (d + 1)) K) :
    Forces (F d) (tri K + K) := by
  have hK : 0 < K := by omega
  have hdK : d + 2 ≤ K := by nlinarith
  apply transport (B := (d + 1) * K) (E := (d + 1) * (d + 2))
    (M := M) (by positivity) hmargin
  · intro x hx
    exact F_bound_block hmax x (by omega)
  · intro x hx hl
    let b := K - d - 2
    have hb : b + d + 2 = K := by dsimp [b]; omega
    have htK := two_tri K
    have htb := two_tri b
    have htri : tri b ≤ x := by nlinarith
    have hr := le_rank_of_tri_le htri
    have hf := rank_le_F d x
    have hm := Nat.mul_le_mul_left (d + 1) hr
    nlinarith
  · intro w hw
    exact F_tri d K w (by omega)
  · exact hforce

/-- A finite forcing seed with enough margin for its next triangular lift. -/
def Seed (d K : ℕ) : Prop :=
  (∀ x ≤ K, F d x + d * (d + 1) + 1 ≤ K) ∧ Forces (F d) K

lemma seed_pos {d K : ℕ} (h : Seed d K) : 0 < K := by
  have := h.1 0 (Nat.zero_le K)
  omega

def liftIndex (K : ℕ) : ℕ := tri K + K

theorem seed_lift {d K : ℕ} (h : Seed (d + 1) K) :
    Seed d (liftIndex K) := by
  have hseed : ∀ x ≤ K, F (d + 1) x + (d + 1) * (d + 2) + 1 ≤ K := by
    intro x hx
    simpa [Nat.add_assoc] using h.1 x hx
  let M := K - ((d + 1) * (d + 2) + 1)
  have hmargin : M + (d + 1) * (d + 2) + 1 ≤ K := by
    have := hseed 0 (Nat.zero_le K)
    dsimp [M]
    omega
  have hmax : ∀ x ≤ K, F (d + 1) x ≤ M := by
    intro x hx
    have := hseed x hx
    dsimp [M]
    omega
  constructor
  · intro x hx
    have hb := F_bound_block hmax x hx
    have ht := two_tri K
    have hK : 2 * d + 2 ≤ K := by nlinarith
    have hsq := Nat.mul_le_mul_left K hK
    dsimp [liftIndex] at *
    nlinarith
  · exact weighted_transport hmargin hmax h.2

end A279732Forcing

namespace A279732Forcing

open A279732Canonical

lemma canonical_step {j : ℕ} (hj : 0 < j) :
    r j = rem (j - C (r (j - 1))) := by
  cases j with
  | zero => omega
  | succ j => simp [r]

lemma canonical_le_of_lt_tri_succ {j K : ℕ} (hj : j < tri (K + 1)) :
    r j ≤ K := by
  have hb := remainder_budget j
  by_contra hn
  have hm := tri_strictMono.monotone (show K + 1 ≤ r j by omega)
  omega

lemma canonical_lt_of_lt_tri {j K : ℕ} (hj : j < tri K) : r j < K := by
  have hb := remainder_budget j
  by_contra hn
  have hm := tri_strictMono.monotone (show K ≤ r j by omega)
  omega

theorem canonical_zero_of_forcing {K : ℕ} (hK : 0 < K)
    (hmax : ∀ x ≤ K, C x < K) (hf : Forces C K) :
    ∃ j, tri K ≤ j ∧ j < tri (K + 1) ∧ r j = 0 := by
  have hTK : 0 < tri K := (Nat.zero_lt_of_lt hK).trans_le (le_tri K)
  let x : ℕ → ℕ := fun i => r (tri K + i - 1)
  have hxl : ∀ i ≤ K, x i ≤ K := by
    intro i hi
    apply canonical_le_of_lt_tri_succ
    rw [tri_succ]
    omega
  have hex : ∃ h, C (x h) ≤ h := ⟨K, (hmax _ (hxl K le_rfl)).le⟩
  let h := Nat.find hex
  have hhit : C (x h) ≤ h := Nat.find_spec hex
  have hhK : h ≤ K := Nat.find_min' hex ((hmax _ (hxl K le_rfl)).le)
  have hpre : ∀ i < h, i < C (x i) := by
    intro i hi
    have := Nat.find_min hex hi
    omega
  have hstep : ∀ i ≤ K, r (tri K + i) = rem (tri K + i - C (x i)) := by
    intro i hi
    exact canonical_step (by omega)
  have hrec : ∀ i < h, x (i + 1) + C (x i) = K + i := by
    intro i hi
    have hc := hmax (x i) (hxl i (by omega))
    have hp := hpre i hi
    have ht := tri_succ (K - 1)
    have hk' : K - 1 + 1 = K := by omega
    rw [hk'] at ht
    have he : tri K + i - C (x i) = tri (K - 1) + (K + i - C (x i)) := by
      omega
    have hu : K + i - C (x i) ≤ K - 1 := by omega
    have hr := rem_eq he hu
    have hs := hstep i (by omega)
    rw [hr] at hs
    change r (tri K + i) + C (x i) = K + i
    rw [hs]
    omega
  have hxlt : ∀ i ≤ h, x i < K := by
    intro i hi
    by_cases hz : i = 0
    · subst i
      exact canonical_lt_of_lt_tri (by omega)
    · have he := hrec (i - 1) (by omega)
      have hp := hpre (i - 1) (by omega)
      have hi' : i - 1 + 1 = i := by omega
      rw [hi'] at he
      omega
  have hbarrier := hf h x hxlt hrec
  have hcost : C (x h) = h := by omega
  refine ⟨tri K + h, by omega, ?_, ?_⟩
  · rw [tri_succ]
    omega
  · rw [hstep h hhK, hcost]
    exact rem_eq (b := K) (u := 0) (by omega) (Nat.zero_le K)

theorem canonical_zero_of_seed {K : ℕ} (h : Seed 0 K) :
    ∃ j, tri K ≤ j ∧ j < tri (K + 1) ∧ r j = 0 := by
  apply canonical_zero_of_forcing (seed_pos h)
  · intro x hx
    have := h.1 x hx
    simpa [F] using this
  · simpa only [Forces, F, Nat.zero_mul, Nat.add_zero] using h.2

def liftMany : ℕ → ℕ → ℕ
  | 0, K => K
  | n + 1, K => liftMany n (liftIndex K)

theorem seed_lift_many (n d K : ℕ) (h : Seed (d + n) K) :
    Seed d (liftMany n K) := by
  induction n generalizing d K with
  | zero => simpa [liftMany] using h
  | succ n ih =>
      have hs : Seed ((d + n) + 1) K := by
        simpa [Nat.add_assoc] using h
      exact ih d (liftIndex K) (seed_lift hs)

lemma liftMany_ge (n K : ℕ) (hK : 0 < K) : K + n ≤ liftMany n K := by
  induction n generalizing K with
  | zero => simp [liftMany]
  | succ n ih =>
      have hg : K + 1 ≤ liftIndex K := by
        have := le_tri K
        dsimp [liftIndex]
        omega
      have hh := ih (liftIndex K) (by omega)
      change K + (n + 1) ≤ liftMany n (liftIndex K)
      omega

end A279732Forcing

open A279732Canonical A279732Forcing

private theorem lifts_eq_iterate (d K : ℕ) :
    liftMany d K = (fun k : ℕ => k * (k + 1) / 2 + k)^[d] K := by
  induction d generalizing K with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, liftMany, ih]
    rfl

theorem result : OMA.R_oeis_a279732_R1_H2_R1.H1 := by
  refine ⟨A,C,r,A_zero,C_zero,rfl,cost_tri,recurrence,?_⟩
  intro d K h
  change Seed d K at h
  have hl : Seed 0 (liftMany d K) := by
    apply seed_lift_many d 0 K
    simpa using h
  obtain ⟨j,hlo,hhi,hz⟩ := canonical_zero_of_seed hl
  have hg := liftMany_ge d K (seed_pos h)
  have hb := le_tri (liftMany d K)
  refine ⟨j, by omega, ?_, ?_, hz⟩
  · simpa only [tri,lifts_eq_iterate] using hlo
  · simpa only [tri,lifts_eq_iterate] using hhi

end Child0

-- Adapted from proofs/oeis-a279732.R1.H2.R1.H2.lean
namespace Child1

-- Step oeis-a279732.R1.H2.R1.H2: forcing seeds at arbitrarily large weights.
-- Credit: @evch40

/-!
# Forcing seeds for OEIS A279732

We follow the reduction of bouchetcyril-commits, building on the stage
recurrence of minimumnz and the original problem formalized by max-otc.
The other branches of the reduction are separate contributions. This
file proves exactly the missing forcing-seed statement.

We first bound the minimum number of surviving states of a population.
This rank is nondecreasing in the parameter, but sublinear along a
subsequence. A one-state population gives the required seed. On a long
constant-rank interval with at least two states we preserve two labels
through triangular blocks. An arithmetic clock forces those labels to
coincide, contradicting preservation of the rank.

The clock is constructed after the dynamics. Its two simultaneous
triangular expansions use an integral quadratic change of variables
and the four-square theorem. The final assembly uses neither numerical
sampling nor a bound on the requested weight.
-/

-- Triangular

namespace A279732

def triangle (b : ℕ) : ℕ := b * (b + 1) / 2

@[simp] theorem triangle_zero : triangle 0 = 0 := rfl

theorem triangle_succ (b : ℕ) : triangle (b + 1) = triangle b + (b + 1) := by
  unfold triangle
  have he : (b + 1) * (b + 1 + 1) = b * (b + 1) + 2 * (b + 1) := by ring
  rw [he]
  omega

theorem triangle_mono : StrictMono triangle := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [triangle_succ]
  omega

theorem triangle_decompose (x : ℕ) : ∃ b u : ℕ, u ≤ b ∧ x = triangle b + u := by
  induction x with
  | zero => exact ⟨0, 0, by decide, rfl⟩
  | succ x ih =>
    obtain ⟨b, u, hu, hx⟩ := ih
    by_cases h : u < b
    · exact ⟨b, u + 1, by omega, by omega⟩
    · exact ⟨b + 1, 0, Nat.zero_le _, by rw [triangle_succ]; omega⟩

theorem triangle_index_unique {x b c u v : ℕ}
    (hu : u ≤ b) (hv : v ≤ c) (hb : x = triangle b + u)
    (hc : x = triangle c + v) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · have hm := triangle_mono.monotone (Nat.succ_le_of_lt h)
    rw [triangle_succ] at hm
    omega
  · exact h
  · have hm := triangle_mono.monotone (Nat.succ_le_of_lt h)
    rw [triangle_succ] at hm
    omega

structure DigitRecurrence (A C : ℕ → ℕ) : Prop where
  a_zero : A 0 = 0
  c_zero : C 0 = 0
  step : ∀ b u : ℕ, 0 < b → u ≤ b →
    A (triangle b + u) = b + A u ∧ C (triangle b + u) = b + C u + A u

def cost (A C : ℕ → ℕ) (p x : ℕ) : ℕ := C x + (p - 1) * A x

variable {A C : ℕ → ℕ}

theorem cost_triangle (H : DigitRecurrence A C) {p b u : ℕ} (hp : 0 < p) (hu : u ≤ b) :
    cost A C p (triangle b + u) = p * b + cost A C (p + 1) u := by
  obtain rfl | hb := Nat.eq_zero_or_pos b
  · have : u = 0 := by omega
    subst u
    simp [cost, H.a_zero, H.c_zero]
  · obtain ⟨ha, hc⟩ := H.step b u hb hu
    have he : p - 1 + 1 = p := by omega
    have hs : p + 1 - 1 = p := by omega
    unfold cost
    rw [ha, hc, hs, ← he]
    rw [show p - 1 + 1 - 1 = p - 1 by omega]
    ring

theorem triangle_index_le {b : ℕ} (hb : 0 < b) : b ≤ triangle b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [triangle_succ]
    omega

theorem recurrence_bounds (H : DigitRecurrence A C) (x : ℕ) :
    A x ≤ x ∧ A x ≤ C x ∧ C x ≤ 2*x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst x; simp [H.a_zero, H.c_zero]
    obtain ⟨b,u,hu,he⟩ := triangle_decompose x
    have hb : b > 0 := by
      apply Nat.pos_of_ne_zero
      intro hr
      subst b
      simp at he
      omega
    have ht := triangle_index_le hb
    have hlt : u < x := by omega
    obtain ⟨h1,h2,h3⟩ := ih u hlt
    obtain ⟨ha,hc⟩ := H.step b u hb hu
    rw [he,ha,hc]
    omega

theorem cost_bounds (H : DigitRecurrence A C) {p b u : ℕ} (hp : 0 < p) (hu : u ≤ b) :
    p*b ≤ cost A C p (triangle b + u) ∧ cost A C p (triangle b + u) ≤ 4*p*b := by
  constructor
  · rw [cost_triangle H hp hu]; exact Nat.le_add_right _ _
  · obtain rfl | hb := Nat.eq_zero_or_pos b
    · have : u = 0 := by omega
      subst u
      simp [cost, H.a_zero, H.c_zero]
    · obtain ⟨h1,h2,h3⟩ := recurrence_bounds H u
      obtain ⟨ha,hc⟩ := H.step b u hb hu
      have hC : C (triangle b + u) ≤ 4*b := by rw [hc]; omega
      obtain ⟨_,hAC,_⟩ := recurrence_bounds H (triangle b + u)
      have he : p - 1 + 1 = p := by omega
      calc
        cost A C p (triangle b + u) ≤ C (triangle b + u) + (p-1) * C (triangle b + u) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hAC) _
        _ = p * C (triangle b + u) := by nth_rw 2 [← he]; ring
        _ ≤ p * (4*b) := Nat.mul_le_mul_left _ hC
        _ = 4*p*b := by ring

end A279732

-- Indices

namespace A279732

theorem triangle_double (n : ℕ) : 2 * triangle n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle_succ]
    nlinarith

theorem triangle_le_sq (n : ℕ) : triangle n ≤ n^2 := by
  cases n with
  | zero => rfl
  | succ n => nlinarith [triangle_double (n + 1)]

theorem triangle_slope {m n B : ℕ} (hB : B ≤ m) (hmn : m ≤ n) :
    triangle m + B * n ≤ triangle n + B * m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  nlinarith [triangle_double m, triangle_double (m+k), Nat.mul_le_mul_right k hB]

noncomputable def idx (x : ℕ) : ℕ := Classical.choose (triangle_decompose x)
noncomputable def remDigit (x : ℕ) : ℕ := x - triangle (idx x)

theorem idx_decompose (x : ℕ) : x = triangle (idx x) + remDigit x := by
  obtain ⟨u, _, h⟩ := Classical.choose_spec (triangle_decompose x)
  change x = triangle (idx x) + u at h
  unfold remDigit
  omega

theorem remDigit_le (x : ℕ) : remDigit x ≤ idx x := by
  obtain ⟨u, hu, h⟩ := Classical.choose_spec (triangle_decompose x)
  change x = triangle (idx x) + u at h
  change u ≤ idx x at hu
  unfold remDigit
  omega

theorem triangle_idx_le (x : ℕ) : triangle (idx x) ≤ x := by
  have := idx_decompose x
  omega

theorem lt_triangle_idx_succ (x : ℕ) : x < triangle (idx x + 1) := by
  rw [triangle_succ]
  have := idx_decompose x
  have := remDigit_le x
  omega

theorem idx_sq (x : ℕ) : idx x ^ 2 ≤ 2 * x := by
  nlinarith [triangle_idx_le x, triangle_double (idx x)]

theorem le_idx_iff {x n : ℕ} : n ≤ idx x ↔ triangle n ≤ x := by
  constructor
  · exact fun h => (triangle_mono.monotone h).trans (triangle_idx_le x)
  · intro h
    by_contra! hlt
    have := triangle_mono.monotone (Nat.succ_le_of_lt hlt)
    exact (lt_triangle_idx_succ x).not_ge (this.trans h)

theorem idx_mono : Monotone idx := by
  intro x y h
  exact le_idx_iff.mpr ((triangle_idx_le x).trans h)

@[simp] theorem idx_triangle (n : ℕ) : idx (triangle n) = n := by
  exact triangle_index_unique (remDigit_le _) (Nat.zero_le n) (idx_decompose _) (by simp)

theorem idx_spread {x y B W : ℕ} (hB : B ≤ idx x) (h : y ≤ x + W) :
    B * idx y ≤ B * idx x + W + B := by
  by_cases hl : idx y ≤ idx x + 1
  · have := Nat.mul_le_mul_left B hl
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · have ht := triangle_slope (m := idx x + 1) (n := idx y) (B := B) (by omega) (by omega)
    rw [Nat.mul_add B, Nat.mul_one] at ht
    have := lt_triangle_idx_succ x
    have := triangle_idx_le y
    omega

variable {A C : ℕ → ℕ}

theorem digit_parts (H : DigitRecurrence A C) (x : ℕ) :
    A x = idx x + A (remDigit x) ∧ C x = A x + C (remDigit x) := by
  have hu := remDigit_le x
  have hx := idx_decompose x
  obtain h | h := Nat.eq_zero_or_pos (idx x)
  · have hr : remDigit x = 0 := by omega
    have : x = 0 := by rw [h, hr] at hx; simpa using hx
    rw [h, hr, this, H.a_zero, H.c_zero]
    simp
  · obtain ⟨ha,hc⟩ := H.step _ _ h hu
    rw [← hx] at ha hc
    omega

theorem cost_idx_bounds (H : DigitRecurrence A C) {p : ℕ} (hp : 0 < p) (x : ℕ) :
    p * idx x ≤ cost A C p x ∧ cost A C p x ≤ 4 * p * idx x := by
  have ht := cost_bounds H hp (remDigit_le x)
  rw [← idx_decompose x] at ht
  exact ht

theorem C_idx_bound (H : DigitRecurrence A C) (x : ℕ) : C x ≤ 4 * idx x := by
  simpa [cost] using (cost_idx_bounds H (p := 1) (by decide) x).2

theorem cost_parts (H : DigitRecurrence A C) {p : ℕ} (hp : 0 < p) (x : ℕ) :
    cost A C p x = p * A x + C (remDigit x) := by
  unfold cost
  rw [(digit_parts H x).2]
  have he : p - 1 + 1 = p := by omega
  have hm := congrArg (fun n : ℕ => n * A x) he
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

theorem cost_fits (H : DigitRecurrence A C) {p t x : ℕ}
    (hp : 0 < p) (ht : 10^24 * p^2 ≤ t) (hx : x ≤ t) :
    cost A C p x + p * (p-1) + 1 ≤ t := by
  have hu := (cost_idx_bounds H hp x).2
  have hs := idx_sq x
  have hm : p * (p-1) ≤ p^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left p (Nat.sub_le _ _)
  have hp2 : 0 < p^2 := by positivity
  by_cases h : idx x ≤ 32*p
  · have h' : 4 * p * idx x ≤ 128 * p^2 := by
      nlinarith [Nat.mul_le_mul_left p h]
    omega
  · have h' : 8 * (4 * p * idx x) ≤ idx x ^ 2 := by
      nlinarith [Nat.mul_le_mul_right (idx x) (Nat.le_of_not_ge h)]
    omega

end A279732

-- Merge

namespace A279732

/-- Local collision in the triangular block after the earlier hit.
Only the input offsets to the two final updates matter. -/
def Merge (A C : ℕ → ℕ) (p h J u v : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∃ b : ℕ,
    a 0 = u ∧ b + cost A C p v = J + h ∧
    cost A C p (a (h + 1)) = cost A C p b ∧
    ∀ i ≤ h, a (i + 1) + cost A C p (a i) = J + i ∧ a (i + 1) ≤ J

/-- All clock parameters are naturals; the two equations are balanced,
so neither equality hides a truncated subtraction. -/
def ClockData (A C : ℕ → ℕ) (L p s δ h : ℕ) : Prop :=
  ∃ m x J u v : ℕ,
    m + x = s ∧ x + δ ≤ 2 * ((5 * L) ^ (2^72)) ^ 64 ∧
    u ≤ L^46 ∧ v ≤ L^46 ∧ J + h ≤ triangle m ∧
    v + cost A C (p + 1) (x + δ) = u + h + cost A C (p + 1) x ∧
    J + (p - 1) + p * x = p * s + 1 + cost A C (p + 1) x + u ∧
    Merge A C p h J u v

end A279732

-- Dynamics

namespace A279732

/-- Absolute-time orbit. Values before the specified start are frozen. -/
def run (A C : ℕ → ℕ) (p L z : ℕ) : ℕ → ℕ
  | 0 => z
  | t+1 => if L ≤ t then t - cost A C p (run A C p L z t) else z

def Valid (p L : ℕ) : Prop := 0 < p ∧ 10^24 * p^2 ≤ L

def states (A C : ℕ → ℕ) (p L t : ℕ) : Finset ℕ :=
  (Finset.range (L+1)).image (fun z => run A C p L z t)

variable {A C : ℕ → ℕ} {p L z t s : ℕ}

theorem run_start (A C : ℕ → ℕ) (p L z : ℕ) : run A C p L z L = z := by
  cases L with
  | zero => rfl
  | succ n => rw [run, if_neg (by omega : ¬n+1 ≤ n)]

theorem run_succ (A C : ℕ → ℕ) (p z : ℕ) (ht : L ≤ t) :
    run A C p L z (t+1) = t - cost A C p (run A C p L z t) := by
  rw [run, if_pos ht]

theorem run_le (A C : ℕ → ℕ) (p : ℕ) (hz : z ≤ L) (ht : L ≤ t) :
    run A C p L z t ≤ t := by
  obtain rfl | h := ht.eq_or_lt
  · rw [run_start]
    exact hz
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [run_succ A C p z (by omega : L ≤ k)]
    omega

theorem run_exact (H : DigitRecurrence A C) (hv : Valid p L) (hz : z ≤ L)
    (ht : L ≤ t) :
    run A C p L z (t+1) + cost A C p (run A C p L z t) = t := by
  have h := cost_fits H hv.1 (hv.2.trans ht) (run_le A C p hz ht)
  rw [run_succ A C p z ht]
  omega

theorem run_restart (A C : ℕ → ℕ) (p z : ℕ) (hs : L ≤ s) (ht : s ≤ t) :
    run A C p s (run A C p L z s) t = run A C p L z t := by
  induction t, ht using Nat.le_induction with
  | base => exact run_start _ _ _ _ _
  | succ t h ih =>
    rw [run_succ A C p _ h, run_succ A C p _ (hs.trans h), ih]

theorem mem_states :
    z ∈ states A C p L t ↔ ∃ a ≤ L, run A C p L a t = z := by
  simp [states]

theorem state_le (hz : z ∈ states A C p L t) (ht : L ≤ t) : z ≤ t := by
  obtain ⟨a,ha,rfl⟩ := mem_states.mp hz
  exact run_le A C p ha ht

theorem states_image (A C : ℕ → ℕ) (p : ℕ) (hs : L ≤ s) (ht : s ≤ t) :
    (states A C p L s).image (fun z => run A C p s z t) = states A C p L t := by
  ext x
  constructor
  · intro hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_states.mp hz
    exact mem_states.mpr ⟨a,ha,(run_restart A C p a hs ht).symm⟩
  · intro hx
    obtain ⟨a,ha,rfl⟩ := mem_states.mp hx
    exact Finset.mem_image.mpr ⟨_,mem_states.mpr ⟨a,ha,rfl⟩,run_restart A C p a hs ht⟩

theorem states_anti (A C : ℕ → ℕ) (p : ℕ) (hs : L ≤ s) (ht : s ≤ t) :
    (states A C p L t).card ≤ (states A C p L s).card := by
  rw [← states_image A C p hs ht]
  exact Finset.card_image_le

def rankValue (A C : ℕ → ℕ) (p k : ℕ) : Prop :=
  ∃ L, 10^24 * p^2 ≤ L ∧ (states A C p L (4*L)).card = k

theorem rankValue_exists (A C : ℕ → ℕ) (p : ℕ) : ∃ k, rankValue A C p k :=
  ⟨_, _, le_rfl, rfl⟩

noncomputable def rank (A C : ℕ → ℕ) (p : ℕ) : ℕ := by
  classical
  exact Nat.find (rankValue_exists A C p)

theorem rank_attained (A C : ℕ → ℕ) (hp : 0 < p) :
    ∃ L, Valid p L ∧ (states A C p L (4*L)).card = rank A C p := by
  classical
  have h : rankValue A C p (rank A C p) := Nat.find_spec (rankValue_exists A C p)
  obtain ⟨L,hL,hc⟩ := h
  exact ⟨L,⟨hp,hL⟩,hc⟩

theorem rank_pos (A C : ℕ → ℕ) (hp : 0 < p) : 0 < rank A C p := by
  obtain ⟨L,_,hc⟩ := rank_attained A C hp
  rw [← hc, Finset.card_pos]
  exact ⟨_, mem_states.mpr ⟨0, Nat.zero_le _, rfl⟩⟩

theorem rank_le (A C : ℕ → ℕ) (hv : Valid p L) (ht : L ≤ t) (ht' : t ≤ 4*L) :
    rank A C p ≤ (states A C p L t).card := by
  classical
  have hm : rank A C p ≤ (states A C p L (4*L)).card :=
    Nat.find_min' (rankValue_exists A C p) ⟨L,hv.2,rfl⟩
  exact hm.trans (states_anti A C p ht ht')

theorem states_inj (hv : Valid p L) (hs : L ≤ s)
    (hc : (states A C p L s).card = rank A C p) (hst : s ≤ t) (ht : t ≤ 4*L) :
    Set.InjOn (fun z => run A C p s z t) (↑(states A C p L s) : Set ℕ) := by
  apply Finset.card_image_iff.mp
  rw [states_image A C p hs hst, hc]
  exact le_antisymm ((states_anti A C p hs hst).trans_eq hc)
    (rank_le A C hv (hs.trans hst) ht)

/-- An attained rank with every trajectory still below the cap. -/
structure Mark (A C : ℕ → ℕ) (p L m σ : ℕ) : Prop where
  valid : Valid p L
  low : 3*L ≤ m
  high : m ≤ 10*L
  start : L ≤ σ
  finish : σ ≤ 4*L
  card : (states A C p L σ).card = rank A C p
  below : ∀ z ≤ L, ∀ i, L ≤ i → i ≤ σ → run A C p L z i < m

structure Hit (A C : ℕ → ℕ) (p σ z m t u : ℕ) : Prop where
  after : σ < t
  value : run A C p σ z t = m+u
  before : ∀ i, σ ≤ i → i < t → run A C p σ z i < m

def Duo (A C : ℕ → ℕ) (p m t h u v : ℕ) : Prop :=
  ∃ L σ z₁ z₂, Mark A C p L m σ ∧ z₁ ∈ states A C p L σ ∧ z₂ ∈ states A C p L σ ∧
    z₁ ≠ z₂ ∧ Hit A C p σ z₁ m t u ∧ Hit A C p σ z₂ m (t+h) v

structure Fresh (A C : ℕ → ℕ) (q m t h s₁ s₂ : ℕ) : Prop where
  pos : 0 < q
  large : 3 * 10^24 * (q+1)^2 ≤ m
  lo₁ : 100 * triangle m + 97 * ((q+1) * idx m) ≤ 100*s₁
  hi₁ : 100*s₁ ≤ 100 * triangle m + 104 * ((q+1) * idx m)
  lo₂ : 100 * triangle m + 97 * ((q+1) * idx m) ≤ 100*s₂
  hi₂ : 100*s₂ ≤ 100 * triangle m + 104 * ((q+1) * idx m)
  cap₁ : s₁ ≤ triangle m + m
  cap₂ : s₂ ≤ triangle m + m
  sep : h = 0 → s₁ ≠ s₂
  next : ∀ n u v, 4 * triangle m + (q+1) * idx m ≤ 4*n →
    n+u = s₁ → n+v = s₂ → Duo A C q n t h u v

def Seed (A C : ℕ → ℕ) (D K : ℕ) : Prop :=
  10^24 * D^2 ≤ K ∧
  ∀ z < K, ∀ t, K ≤ t → (∀ i, K ≤ i → i ≤ t → run A C D K z i < K) →
    run A C D K z (t+1) ≤ K

end A279732

-- Transport

namespace A279732

def offset (D m : ℕ) : ℕ := triangle (m-1) + D * (m-1)
def window (m : ℕ) : ℕ := triangle m / 3

structure Scale (D L m : ℕ) : Prop where
  pos : 0 < D
  valid : Valid (D+1) L
  low : 3*L ≤ m
  high : m ≤ 10*L

variable {A C : ℕ → ℕ} {p D L m t x z S b : ℕ}

theorem dyn_sq_le {x y : ℕ} (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! h'
  nlinarith

theorem valid_big (hv : Valid p L) : 10^24 ≤ L ∧ 10^24 * p ≤ L := by
  have hp := hv.1
  have h : p ≤ p^2 := by nlinarith
  have hL := hv.2
  omega

theorem scale_mul_small (hp : 10^24 * p^2 ≤ L) (hb : b^2 ≤ 100 * L) :
    10^10 * p * b ≤ L := by
  apply dyn_sq_le
  have h₁ := Nat.mul_le_mul_right (b^2) hp
  have h₂ := Nat.mul_le_mul_left L hb
  nlinarith only [h₁, h₂, Nat.zero_le (p^2 * b^2), Nat.zero_le (L^2)]

theorem Scale.smaller (h : Scale D L m) : 10^24 * D^2 ≤ L := by
  have h' : D^2 ≤ (D+1)^2 := Nat.pow_le_pow_left (Nat.le_succ D) 2
  exact (Nat.mul_le_mul_left _ h').trans h.valid.2

theorem Scale.size (h : Scale D L m) : 10^24 ≤ L ∧ 10^24 * (D+1) ≤ L ∧ 3*L ≤ m := by
  exact ⟨(valid_big h.valid).1,(valid_big h.valid).2,h.low⟩

theorem Scale.room (h : Scale D L m) : 1000 * (D*m + m) ≤ triangle m := by
  obtain ⟨_,hD,hm⟩ := h.size
  have hi : 2000 * (D+1) ≤ m := by omega
  nlinarith only [Nat.mul_le_mul_right m hi, triangle_double m, Nat.zero_le m]

theorem Scale.off (h : Scale D L m) :
    offset D m + m + D = triangle m + D*m := by
  have hl := h.size
  have hm : m-1+1=m := by omega
  have ht := triangle_succ (m-1)
  rw [hm] at ht
  have he := congrArg (fun n => D*n) hm
  simp only [Nat.mul_add, Nat.mul_one] at he
  unfold offset
  omega

theorem Scale.win (h : Scale D L m) :
    Valid D (window m) ∧ window m + 2 ≤ triangle m ∧
    triangle m + 1 ≤ offset D m + L ∧
    offset D m + 4*L < 4 * window m ∧
    triangle m + D*m + m + 2 ≤ 4 * window m := by
  have hl := h.size
  have hm := h.room
  have he := h.off
  have hs := h.smaller
  have hD := h.pos
  have hd : m ≤ D*m := Nat.le_mul_of_pos_left _ hD
  unfold window Valid
  omega

theorem Scale.next (h : Scale D L m) {n : ℕ}
    (hn : triangle m ≤ n) (hn' : n ≤ triangle m + m) :
    3*window m ≤ n ∧ n ≤ 10*window m := by
  have hr := h.room
  have hl := h.size
  unfold window
  omega

theorem Scale.idx_upper (_h : Scale D L m) (hx : x ≤ triangle m + 2*(D*m)) :
    idx x ≤ m + 2*D := by
  have hT : x ≤ triangle (m+2*D) := by
    nlinarith only [triangle_double m,triangle_double (m+2*D),hx,
      Nat.zero_le (D^2),Nat.zero_le D]
  have hh := idx_mono hT
  rw [idx_triangle] at hh
  exact hh

theorem Scale.idx_lower (h : Scale D L m)
    (hx : triangle m ≤ x + 8*(D*m) + 2) : m ≤ idx x + 20*D := by
  have hl := h.size
  have hd : m ≤ D*m := Nat.le_mul_of_pos_left _ h.pos
  let b := m - 20*D
  have he : b+20*D=m := by dsimp [b]; omega
  have ht : triangle b + 10*(D*m) ≤ triangle m := by
    rw [← he]
    nlinarith only [triangle_double b, triangle_double (b+20*D),
      Nat.zero_le (D*b),Nat.zero_le D]
  have hb := le_idx_iff.mpr (show triangle b ≤ x by omega)
  omega

theorem Scale.near_cost (h : Scale D L m) (H : DigitRecurrence A C)
    (hl : triangle m ≤ x + 8*(D*m) + 2) (hu : x ≤ triangle m + 2*(D*m)) :
    100 * (D*m) ≤ 100 * cost A C D x + L ∧
    100 * cost A C D x ≤ 100 * (D*m) + L := by
  have hl' := h.idx_lower hl
  have hu' := h.idx_upper hu
  have hs := h.size
  have hc := h.high
  have ht := idx_sq (remDigit x)
  have hx := remDigit_le x
  have hr : idx (remDigit x) ^ 2 ≤ 100*L := by omega
  have hsmall := scale_mul_small h.valid.2 hr
  have hD := h.smaller
  have h₁ : D*m ≤ D*idx x + 20*D^2 := by
    nlinarith only [Nat.mul_le_mul_left D hl']
  have h₂ : D*idx x ≤ D*m + 2*D^2 := by
    nlinarith only [Nat.mul_le_mul_left D hu']
  have h₃ := (cost_idx_bounds H h.valid.1 (remDigit x)).2
  have he := cost_triangle H h.pos (remDigit_le x)
  rw [← idx_decompose x] at he
  rw [Nat.mul_assoc] at hsmall h₃
  omega

theorem Scale.near_run (h : Scale D L m) (H : DigitRecurrence A C)
    (hv : Valid D S) (hz : z ≤ S) (ht : S+2 ≤ t)
    (hmin : triangle m ≤ t) (hmax : t ≤ offset D m + L + D*m) :
    100*t ≤ 100 * (run A C D S z t + 1 + D*m) + L ∧
    100 * (run A C D S z t + 1 + D*m) ≤ 100*t + L := by
  let i := t-2
  have he : i+2=t := by dsimp [i]; omega
  have hi : S ≤ i := by omega
  have hl := h.size
  have ho := h.off
  have hm : t ≤ triangle m + 2*(D*m) := by omega
  have hy := run_le A C D hz hi
  have hu := h.idx_upper (hy.trans (show i ≤ triangle m + 2*(D*m) by omega))
  have hub : idx (run A C D S z i) ≤ 2*m := by omega
  have hc := (cost_idx_bounds H hv.1 (run A C D S z i)).2
  have hc' : cost A C D (run A C D S z i) ≤ 8*(D*m) := by
    nlinarith only [hc,Nat.mul_le_mul_left D hub]
  have hprev := run_exact H hv hz hi
  have hn := h.near_cost H (x := run A C D S z (i+1)) (by omega) (by omega)
  have he' := run_exact H hv hz (show S ≤ i+1 by omega)
  rw [show i+1+1=t by omega] at he'
  omega

end A279732

namespace A279732

variable {A C : ℕ → ℕ} {p D L m t x z S s σ : ℕ}

theorem Valid.later (hv : Valid p L) (hs : L ≤ s) : Valid p s :=
  ⟨hv.1, hv.2.trans hs⟩

theorem Scale.edge (h : Scale D L m) : triangle (m-1) + m = triangle m := by
  have hL := h.size
  have h' := triangle_succ (m-1)
  rwa [show m-1+1=m by omega, eq_comm] at h'

theorem Scale.prepare (h : Scale D L m) (H : DigitRecurrence A C)
    (hv : Valid D S) (hz : z ≤ S) (hs : S+3 ≤ offset D m + L) :
    ∃ x ≤ L, run A C D S z (offset D m + L) = triangle (m-1) + x := by
  let W := offset D m + L
  have hw : W = offset D m + L := rfl
  have hl := h.size
  have ho := h.off
  have he := h.edge
  have ht := h.win.2.2.1
  have h₁ := h.near_run H hv hz (t := W-1) (by omega) (by omega) (by omega)
  have h₂ := h.near_run H hv hz (t := W) (by omega) (by omega) (by omega)
  obtain ⟨ξ,hξ⟩ := Nat.exists_eq_add_of_le
    (show triangle (m-1) ≤ run A C D S z (W-1) by omega)
  have hx : ξ ≤ m-1 := by omega
  have hr := run_exact H hv hz (show S ≤ W-1 by omega)
  rw [show W-1+1=W by omega,hξ,cost_triangle H h.pos hx] at hr
  have hB : W = triangle (m-1) + D*(m-1) + L := rfl
  obtain ⟨x,hx'⟩ := Nat.exists_eq_add_of_le
    (show triangle (m-1) ≤ run A C D S z W by omega)
  exact ⟨x,by omega,hx'⟩

theorem Scale.embed (h : Scale D L m) (H : DigitRecurrence A C)
    (hv : Valid D S) (hz : z ≤ S) (hs : S ≤ offset D m + s)
    (hv' : Valid (D+1) s) (hx : x ≤ s)
    (hbase : run A C D S z (offset D m+s) = triangle (m-1) + x)
    (ht : s ≤ t)
    (hlow : ∀ i, s ≤ i → i < t → run A C (D+1) s x i < m) :
    run A C D S z (offset D m+t) = triangle (m-1) + run A C (D+1) s x t := by
  induction t, ht using Nat.le_induction with
  | base => rw [run_start]; exact hbase
  | succ t ht ih =>
    have hlt := hlow t ht (by omega)
    have ih' := ih (fun i hi hi' => hlow i hi (by omega))
    have hc := run_exact H hv' hx ht
    have hP := run_exact H hv hz (show S ≤ offset D m + t by omega)
    rw [ih',cost_triangle H h.pos (show run A C (D+1) s x t ≤ m-1 by omega)] at hP
    rw [← Nat.add_assoc]
    have hoff : offset D m = triangle (m-1) + D*(m-1) := rfl
    omega

theorem Scale.early (h : Scale D L m) (H : DigitRecurrence A C)
    (hz : z ≤ window m) (ht : window m ≤ t) (ht' : t ≤ offset D m + L) :
    run A C D (window m) z t < triangle m := by
  by_cases hmin : t < triangle m
  · exact lt_of_le_of_lt (run_le A C D hz ht) hmin
  have hw := h.win
  have h₁ := h.near_run H hw.1 hz (t := t) (by omega) (by omega) (by omega)
  have ho := h.off
  have hl := h.size
  omega

theorem Scale.transfer (h : Scale D L m) (H : DigitRecurrence A C)
    (hσ : L ≤ σ)
    (hlow : ∀ z ≤ L, ∀ i, L ≤ i → i ≤ σ → run A C (D+1) L z i < m) :
    (∀ z ≤ window m, ∀ i, window m ≤ i → i ≤ offset D m + σ →
       run A C D (window m) z i < triangle m) ∧
    states A C D (window m) (offset D m+σ) ⊆
      (states A C (D+1) L σ).image (fun y => triangle (m-1)+y) := by
  have hw := h.win
  have repr : ∀ z ≤ window m, ∃ x ≤ L, ∀ i, L ≤ i → i ≤ σ →
      run A C D (window m) z (offset D m+i) =
        triangle (m-1) + run A C (D+1) L x i := by
    intro z hz
    obtain ⟨x,hx,hbase⟩ := h.prepare H hw.1 hz (by omega)
    refine ⟨x,hx,fun i hi hi' => ?_⟩
    exact h.embed H hw.1 hz (by omega) h.valid hx hbase hi
      (fun j hj hj' => hlow x hx j hj (by omega))
  constructor
  · intro z hz i hi hi'
    by_cases he : i ≤ offset D m + L
    · exact h.early H hz hi he
    obtain ⟨x,hx,hrep⟩ := repr z hz
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show offset D m ≤ i by omega)
    rw [hrep j (by omega) (by omega)]
    have hj := hlow x hx j (by omega) (by omega)
    have hedge := h.edge
    omega
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_states.mp hy
    obtain ⟨x,hx,hrep⟩ := repr z hz
    exact Finset.mem_image.mpr
      ⟨_,mem_states.mpr ⟨x,hx,rfl⟩,(hrep σ hσ le_rfl).symm⟩

theorem Mark.scale (hm : Mark A C (D+1) L m σ) (hd : 0 < D) :
    Scale D L m := ⟨hd,hm.valid,hm.low,hm.high⟩

theorem Mark.lift (hm : Mark A C (D+1) L m σ) (H : DigitRecurrence A C)
    (hd : 0 < D) (hr : rank A C D = rank A C (D+1)) :
    (∀ n, triangle m ≤ n → n ≤ triangle m + m →
      Mark A C D (window m) n (offset D m+σ)) ∧
    (∀ x ∈ states A C (D+1) L σ, triangle (m-1)+x ∈
      states A C D (window m) (offset D m+σ)) := by
  have h := hm.scale hd
  obtain ⟨he,hsub⟩ := h.transfer H hm.start hm.below
  have hw := h.win
  have hs := hm.start
  have hf := hm.finish
  have hstart : window m ≤ offset D m + σ := by omega
  have hend : offset D m + σ ≤ 4*window m := by omega
  have hlo := rank_le A C hw.1 hstart hend
  have hhi := (Finset.card_le_card hsub).trans Finset.card_image_le
  have hc := hm.card
  have heq := Finset.eq_of_subset_of_card_le hsub
    (Finset.card_image_le.trans (show (states A C (D+1) L σ).card ≤
      (states A C D (window m) (offset D m+σ)).card by omega))
  constructor
  · intro n hn hn'
    obtain ⟨hlo',hhi'⟩ := h.next hn hn'
    refine ⟨hw.1,hlo',hhi',hstart,hend,by omega,?_⟩
    exact fun z hz i hi hi' => lt_of_lt_of_le (he z hz i hi hi') hn
  · intro x hx
    rw [heq]
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩

theorem initial_mark (hv : Valid p L)
    (hc : (states A C p L (4*L)).card = rank A C p) :
    Mark A C p L (5*L) (4*L) := by
  have hL := valid_big hv
  refine ⟨hv,by omega,by omega,by omega,le_rfl,hc,?_⟩
  intro z hz i hi hi'
  have := run_le A C p hz hi
  omega

theorem rank_step (H : DigitRecurrence A C) (hd : 0 < D) :
    rank A C D ≤ rank A C (D+1) := by
  obtain ⟨L,hv,hc⟩ := rank_attained A C (show 0 < D+1 by omega)
  have hm := initial_mark hv hc
  have h := hm.scale hd
  have hsub := (h.transfer H hm.start hm.below).2
  have hw := h.win
  exact (rank_le A C hw.1 (t := offset D (5*L) + 4*L) (by omega) (by omega)).trans
    ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq hc))

end A279732

-- RankCodes

namespace A279732
namespace RankCount

variable {A C : ℕ → ℕ} {p L x y N k B W n : ℕ}

/-- Keeping a coordinate modulo an interval longer than its spread is injective. -/
def token (n x : ℕ) : Fin (n+1) := ⟨x % (n+1), Nat.mod_lt _ (by omega)⟩

theorem token_bound (hx : x ≤ y+n) (he : token n x = token n y) : x ≤ y := by
  have hr : x % (n+1) = y % (n+1) := congrArg Fin.val he
  have hx' := Nat.mod_add_div x (n+1)
  have hy' := Nat.mod_add_div y (n+1)
  by_cases h : x/(n+1) ≤ y/(n+1)
  · have := Nat.mul_le_mul_left (n+1) h
    omega
  · have hm := Nat.mul_le_mul_left (n+1) (show y/(n+1)+1 ≤ x/(n+1) by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

theorem token_eq (hx : x ≤ y+n) (hy : y ≤ x+n) (he : token n x = token n y) : x = y :=
  le_antisymm (token_bound hx he) (token_bound hy he.symm)

theorem idx_close (hB : 0 < B) (hx : B ≤ idx x) (hy : y ≤ x+W)
    (hn : W+B ≤ B*n) : idx y ≤ idx x + n := by
  apply Nat.le_of_mul_le_mul_left _ hB
  rw [Nat.mul_add]
  have h := idx_spread hx hy
  omega

theorem cost_block (H : DigitRecurrence A C) (hp : 0 < p) (x : ℕ) :
    cost A C p x = p * idx x + cost A C (p+1) (remDigit x) := by
  have h := cost_triangle H hp (remDigit_le x)
  rw [← idx_decompose x] at h
  exact h

theorem small_idx (h : x ≤ 2000000*N^(2*k)) : idx x ≤ 2000000*N^k := by
  apply dyn_sq_le
  have hs := idx_sq x
  rw [mul_comm 2 k, pow_mul] at h
  rw [mul_pow]
  omega

theorem small_pair (H : DigitRecurrence A C) (h : x ≤ 2000000*N^(4*k)) :
    A x ≤ 8000000*N^(2*k) ∧ C (remDigit x) ≤ 8000000*N^k := by
  rw [show 4*k=2*(2*k) by omega] at h
  have h₁ := small_idx h
  have h₂ := small_idx ((remDigit_le x).trans h₁)
  have ha := (recurrence_bounds H x).2.1
  have hc := C_idx_bound H x
  have hc' := C_idx_bound H (remDigit x)
  omega

abbrev PairCode (N k : ℕ) :=
  Fin (8000000*N^(2*k)+1) × Fin (8000000*N^k+1)

noncomputable def pairCode (A C : ℕ → ℕ) (N k x : ℕ) : PairCode N k :=
  (token _ (A x), token _ (C (remDigit x)))

theorem same_pair (H : DigitRecurrence A C) (hp : 0 < p)
    (hx : x ≤ 2000000*N^(4*k)) (hy : y ≤ 2000000*N^(4*k))
    (he : pairCode A C N k x = pairCode A C N k y) :
    cost A C p x = cost A C p y := by
  have h₁ := small_pair H hx
  have h₂ := small_pair H hy
  simp only [pairCode, Prod.mk.injEq] at he
  have ha := token_eq (by omega) (by omega) he.1
  have hc := token_eq (by omega) (by omega) he.2
  rw [cost_parts H hp x,cost_parts H hp y,ha,hc]

abbrev TailCode (N : ℕ) :=
  PairCode N 11 ⊕
  ((Fin (10000000*N^14+1) × PairCode N 7) ⊕
   (Fin (10000000*N^8+1) × PairCode N 9))

noncomputable def tailCode (A C : ℕ → ℕ) (N x : ℕ) : TailCode N :=
  if x ≤ N^44 then Sum.inl (pairCode A C N 11 x)
  else if x ≤ N^56 then Sum.inr (Sum.inl
    (token _ (idx x),pairCode A C N 7 (remDigit x)))
  else Sum.inr (Sum.inr (token _ (idx x),pairCode A C N 9 (remDigit x)))

theorem same_large_pair (H : DigitRecurrence A C) (hp : 0 < p)
    (hb : 0 < B) (hx : B ≤ idx x) (hy : B ≤ idx y)
    (hu : x ≤ y+W) (hv : y ≤ x+W) (hn : W+B ≤ B*n)
    (hx' : idx x ≤ 2000000*N^(4*k)) (hy' : idx y ≤ 2000000*N^(4*k))
    (h₁ : token n (idx x) = token n (idx y))
    (h₂ : pairCode A C N k (remDigit x) = pairCode A C N k (remDigit y)) :
    cost A C p x = cost A C p y := by
  have h := token_eq (idx_close hb hy hu hn) (idx_close hb hx hv hn) h₁
  have h' := same_pair H (show 0 < p+1 by omega) ((remDigit_le x).trans hx')
    ((remDigit_le y).trans hy') h₂
  rw [cost_block H hp x,cost_block H hp y,h,h']

theorem medium_top (hx : x ≤ N^56) : idx x ≤ 2000000*N^(4*7) := by
  apply small_idx
  norm_num
  omega

theorem large_top (hx : x ≤ 2000000000000*N^72) :
    idx x ≤ 2000000*N^(4*9) := by
  apply dyn_sq_le
  have h := idx_sq x
  rw [mul_pow,← pow_mul]
  norm_num
  omega

theorem same_tail (H : DigitRecurrence A C) (hp : 0 < p) (hN : 0 < N)
    (hx : x ≤ 2000000000000*N^72) (hy : y ≤ 2000000000000*N^72)
    (hu : x ≤ y+8000000*N^36) (hv : y ≤ x+8000000*N^36)
    (he : tailCode A C N x = tailCode A C N y) :
    cost A C p x = cost A C p y := by
  unfold tailCode at he
  by_cases hx₁ : x ≤ N^44
  · rw [if_pos hx₁] at he
    by_cases hy₁ : y ≤ N^44
    · rw [if_pos hy₁] at he
      have h := Sum.inl.inj he
      exact same_pair H hp (by norm_num; omega) (by norm_num; omega) h
    · rw [if_neg hy₁] at he
      split at he <;> contradiction
  rw [if_neg hx₁] at he
  by_cases hy₁ : y ≤ N^44
  · rw [if_pos hy₁] at he
    split at he <;> contradiction
  rw [if_neg hy₁] at he
  by_cases hx₂ : x ≤ N^56
  · rw [if_pos hx₂] at he
    by_cases hy₂ : y ≤ N^56
    · rw [if_pos hy₂] at he
      have h := Sum.inl.inj (Sum.inr.inj he)
      have hb : 0 < N^22 := by positivity
      have hi : ∀ a : ℕ, ¬a ≤ N^44 → N^22 ≤ idx a := by
        intro a ha
        apply le_idx_iff.mpr
        have ht := triangle_le_sq (N^22)
        rw [← pow_mul] at ht
        norm_num at ht
        omega
      have hn : 8000000*N^36+N^22 ≤ N^22*(10000000*N^14) := by
        rw [mul_left_comm,← pow_add]
        norm_num
        have hh : N^22 ≤ N^36 := Nat.pow_le_pow_right hN (by decide)
        omega
      exact same_large_pair H hp hb (hi x hx₁) (hi y hy₁) hu hv hn
        (medium_top hx₂) (medium_top hy₂) (congrArg Prod.fst h) (congrArg Prod.snd h)
    · rw [if_neg hy₂] at he
      have hh := Sum.inr.inj he
      contradiction
  rw [if_neg hx₂] at he
  by_cases hy₂ : y ≤ N^56
  · rw [if_pos hy₂] at he
    have hh := Sum.inr.inj he
    contradiction
  rw [if_neg hy₂] at he
  have h := Sum.inr.inj (Sum.inr.inj he)
  have hb : 0 < N^28 := by positivity
  have hi : ∀ a : ℕ, ¬a ≤ N^56 → N^28 ≤ idx a := by
    intro a ha
    apply le_idx_iff.mpr
    have ht := triangle_le_sq (N^28)
    rw [← pow_mul] at ht
    norm_num at ht
    omega
  have hn : 8000000*N^36+N^28 ≤ N^28*(10000000*N^8) := by
    rw [mul_left_comm,← pow_add]
    norm_num
    have hh : N^28 ≤ N^36 := Nat.pow_le_pow_right hN (by decide)
    omega
  exact same_large_pair H hp hb (hi x hx₂) (hi y hy₂) hu hv hn
    (large_top hx) (large_top hy) (congrArg Prod.fst h) (congrArg Prod.snd h)

abbrev Code (N : ℕ) := Fin (13000000*N^36+1) × Fin 2 × TailCode N

theorem card_pair (hN : 0 < N) (k : ℕ) :
    Fintype.card (PairCode N k) ≤ 81000000000000*N^(3*k) := by
  simp only [PairCode,Fintype.card_prod,Fintype.card_fin]
  have h₁ : 0 < N^(2*k) := by positivity
  have h₂ : 0 < N^k := by positivity
  have hk : 3*k=2*k+k := by omega
  rw [hk,pow_add]
  calc
    _ ≤ (9000000*N^(2*k)) * (9000000*N^k) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

theorem card_tail (hN : 0 < N) :
    Fintype.card (TailCode N) ≤ 2000000000000000000000*N^35 := by
  simp only [TailCode,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have h₁ := card_pair hN 11
  have h₂ := card_pair hN 7
  have h₃ := card_pair hN 9
  simp only [PairCode,Fintype.card_prod,Fintype.card_fin] at h₁ h₂ h₃
  have hm₁ : 10000000*N^14+1 ≤ 11000000*N^14 := by
    have : 0 < N^14 := by positivity
    omega
  have hm₂ : 10000000*N^8+1 ≤ 11000000*N^8 := by
    have : 0 < N^8 := by positivity
    omega
  have hs : N^33 ≤ N^35 := Nat.pow_le_pow_right hN (by decide)
  have hh := Nat.add_le_add h₁ (Nat.add_le_add (Nat.mul_le_mul hm₁ h₂) (Nat.mul_le_mul hm₂ h₃))
  apply hh.trans
  norm_num
  calc
    _ = 81000000000000*N^33 + 1782000000000000000000*N^35 := by ring
    _ ≤ _ := by omega

theorem card_code (hN : 0 < N) :
    Fintype.card (Code N) ≤ 10^30*N^71 := by
  unfold Code
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  have hh : 13000000*N^36+1 ≤ 14000000*N^36 := by
    have : 0 < N^36 := by positivity
    omega
  exact (Nat.mul_le_mul hh (Nat.mul_le_mul_left 2 (card_tail hN))).trans (by
    nlinarith only [Nat.zero_le (N^71)])

theorem card_from_code {β : Type} [Fintype β] (s : Finset ℕ) (g : ℕ → ℕ)
    (f : ℕ → β) (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) :
    (s.image g).card ≤ Fintype.card β := by
  classical
  have hx : ∀ y ∈ s.image g, ∃ x ∈ s, g x = y := fun _ hy => Finset.mem_image.mp hy
  choose! a ha he using hx
  have hi : Set.InjOn (fun y => f (a y)) (↑(s.image g) : Set ℕ) := by
    intro x hx y hy hxy
    exact (he x hx).symm.trans ((h _ (ha x hx) _ (ha y hy) hxy).trans (he y hy))
  rw [← Finset.card_image_iff.mpr hi]
  exact Finset.card_le_univ _

end RankCount
end A279732

-- Rank

namespace A279732
namespace RankCount

variable {A C : ℕ → ℕ} {p P L x y u v t k z N : ℕ}

structure Size (P p L : ℕ) : Prop where
  pos : 0 < P
  par : p = P^2
  length : L = 10^24*p^2

theorem Size.info (e : Size P p L) : 0 < P ∧ P ≤ p ∧ 10^24 * p ≤ L ∧ Valid p L := by
  have h := e.pos
  have h' : P ≤ p := by rw [e.par]; nlinarith
  have hv : Valid p L := ⟨by omega,e.length.ge⟩
  exact ⟨h,h',(valid_big hv).2,hv⟩

theorem Size.top (e : Size P p L) (hx : x ≤ 2*L) : idx x ≤ 2000000000000*p := by
  apply dyn_sq_le
  have hs := idx_sq x
  have hl := e.length
  rw [mul_pow]
  norm_num
  omega

theorem Size.remaining (e : Size P p L) (hx : idx x ≤ 2000000000000*p) :
    idx (remDigit x) ≤ 2000000*P := by
  apply dyn_sq_le
  have h := idx_sq (remDigit x)
  have h' := remDigit_le x
  have he := e.par
  rw [mul_pow]
  norm_num
  omega

theorem Size.range (e : Size P p L) (H : DigitRecurrence A C)
    (hz : z ≤ L) (ht : L+1 ≤ t) (ht' : t ≤ 2*L) :
    500000000000*p ≤ idx (run A C p L z t) ∧
    idx (run A C p L z t) ≤ 2000000000000*p := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hv := e.info.2.2.2
  have hi : L ≤ i := by omega
  have hu := run_le A C p hz hi
  have hm := e.top (hu.trans (show i ≤ 2*L by omega))
  have hc := (cost_idx_bounds H hv.1 (run A C p L z i)).2
  have hc' : cost A C p (run A C p L z i) ≤ 8000000000000*p^2 := by
    nlinarith only [hc,Nat.mul_le_mul_left p hm]
  have hstep := run_exact H hv hz hi
  have hL := e.length
  refine ⟨le_idx_iff.mpr ?_,e.top ((run_le A C p hz (by omega)).trans ht')⟩
  have hT := triangle_le_sq (500000000000*p)
  rw [mul_pow] at hT
  norm_num at hT
  change triangle (500000000000*p) ≤ run A C p L z (i+1)
  omega

theorem Size.tailCost (e : Size P p L) (H : DigitRecurrence A C)
    (hx : idx x ≤ 2000000000000*p) :
    cost A C p x ≤ p*idx x + 16000000*p*P := by
  have hv := e.info.2.2.2
  rw [cost_block H hv.1]
  have hm := e.remaining hx
  have hc := (cost_idx_bounds H (show 0 < p+1 by omega) (remDigit x)).2
  have hs : 4*(p+1) * idx (remDigit x) ≤ 8*p*(2000000*P) :=
    Nat.mul_le_mul (by have := hv.1; omega) hm
  nlinarith only [hc,hs]

theorem Size.contract (e : Size P p L) (H : DigitRecurrence A C)
    (hx : idx x ≤ 2000000000000*p) (hu : 500000000000*p ≤ idx u)
    (he : u + cost A C p x = t) (he' : v + cost A C p y = t)
    (hxy : idx x ≤ idx y + 4*P+k+1) : idx v ≤ idx u + (4*P+k) := by
  obtain ⟨hP,hp,_,hv⟩ := e.info
  have hc := e.tailCost H hx
  have hc' := (cost_idx_bounds H hv.1 y).1
  let W := p*(4*P+k+1)+16000000*p*P
  have hw : v ≤ u+W := by
    dsimp [W]
    nlinarith only [he,he',hc,hc',Nat.mul_le_mul_left p hxy]
  have hn : W+500000000000*p ≤ 500000000000*p*(4*P+k) := by
    have hi : 4*P+k+1+16000000*P+500000000000 ≤ 500000000000*(4*P+k) := by omega
    dsimp [W]
    nlinarith only [Nat.mul_le_mul_left p hi]
  exact idx_close (by omega) hu hw hn

theorem Size.spread (e : Size P p L) (H : DigitRecurrence A C)
    (ht : L+1 ≤ t) (ht' : t+2 ≤ 2*L) :
    ∀ z ≤ L, ∀ w ≤ L, idx (run A C p L z t) ≤ idx (run A C p L w t) +
       4*P + (2*L-(t+2)) := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro z hz w hw
    have hh := (e.range H hz (le_refl _) (by omega)).2
    have h := e.info
    omega
  | succ t ht ih =>
    intro z hz w hw
    have hv := e.info.2.2.2
    have ht₀ : L ≤ t := by omega
    have ht₁ : t+1 ≤ 2*L := by omega
    have hw₁ := (e.range H hw ht (by omega)).2
    have hw₂ := (e.range H hw (show L+1 ≤ t+1 by omega) ht₁).1
    have hold := ih (by omega) w hw z hz
    have hstep := e.contract H hw₁ hw₂ (run_exact H hv hw ht₀) (run_exact H hv hz ht₀)
      (k := 2*L-(t+1+2)) (by omega)
    omega

theorem Size.smallA (e : Size P p L) (H : DigitRecurrence A C)
    (hx : idx x ≤ 2000000000000*p) :
    idx x ≤ A x ∧ A x ≤ idx x + 8000000*P ∧ C (remDigit x) ≤ 8000000*P := by
  have hm := e.remaining hx
  have h₁ := C_idx_bound H (remDigit x)
  have h₂ := (recurrence_bounds H (remDigit x)).2.1
  have he := (digit_parts H x).1
  omega

theorem idx_close_one {B W : ℕ} (hx : B ≤ idx x) (hy : y ≤ x+W)
    (hb : W < B) : idx y ≤ idx x+1 := by
  have h := idx_spread hx hy
  by_contra! hs
  have hm := Nat.mul_le_mul_left B (show idx x+2 ≤ idx y by omega)
  rw [Nat.mul_add,Nat.mul_comm B 2] at hm
  omega

noncomputable def code (A C : ℕ → ℕ) (N x u : ℕ) : Code N :=
  (token _ (A x),token 1 (idx u),tailCode A C N (remDigit u))

theorem same_code (H : DigitRecurrence A C) (hN : 0 < N)
    (e : Size (N^36) (N^72) L)
    (hx : idx x ≤ 2000000000000*N^72) (hy : idx y ≤ 2000000000000*N^72)
    (hu : 500000000000*N^72 ≤ idx u ∧ idx u ≤ 2000000000000*N^72)
    (hv : 500000000000*N^72 ≤ idx v ∧ idx v ≤ 2000000000000*N^72)
    (hxy : idx x ≤ idx y + 4*N^36) (hyx : idx y ≤ idx x + 4*N^36)
    (he : u + cost A C (N^72) x = t) (he' : v + cost A C (N^72) y = t)
    (hc : code A C N x u = code A C N y v) : cost A C (N^72) u = cost A C (N^72) v := by
  have hi := e.info
  have hp := hi.2.2.2.1
  have ha := e.smallA H hx
  have hb := e.smallA H hy
  simp only [code,Prod.mk.injEq] at hc
  have hA := token_eq (by omega) (by omega) hc.1
  rw [cost_parts H hp x,hA] at he
  rw [cost_parts H hp y] at he'
  have hw : 8000000*N^36 < 500000000000*N^72 := by omega
  have huv : u ≤ v+8000000*N^36 := by omega
  have hvu : v ≤ u+8000000*N^36 := by omega
  have hu' := idx_close_one hv.1 huv hw
  have hv' := idx_close_one hu.1 hvu hw
  have hie := token_eq hu' hv' hc.2.1
  have hyu := idx_decompose u
  rw [hie] at hyu
  have hyv := idx_decompose v
  have ht := same_tail H (p := N^72+1) (by omega) hN
    ((remDigit_le u).trans hu.2) ((remDigit_le v).trans hv.2)
    (by omega) (by omega) hc.2.2
  rw [cost_block H hp u,cost_block H hp v,hie,ht]

theorem rank_small (H : DigitRecurrence A C) (hN : 0 < N) :
    rank A C (N^72) ≤ 10^30*N^71 := by
  let p := N^72
  let L := 10^24*p^2
  let s := 2*L-2
  have e : Size (N^36) (N^72) L :=
    ⟨by positivity,by rw [← pow_mul],rfl⟩
  have hL := e.info
  have hv := hL.2.2.2
  have hstart : L+1 ≤ s := by dsimp [s]; omega
  have hend : s+2=2*L := by dsimp [s]; omega
  apply (rank_le A C hv (t := s+1+1) (by omega) (by omega)).trans
  unfold states
  apply LE.le.trans _ (card_code hN)
  apply card_from_code _ _ (fun z => code A C N (run A C p L z s) (run A C p L z (s+1)))
  intro z hz w hw he
  have hz' : z ≤ L := by simpa using hz
  have hw' : w ≤ L := by simpa using hw
  have hs : L ≤ s := by omega
  have hs' : L+1 ≤ s+1 := by omega
  have hsp := e.spread H hstart hend.le
  have hzw := hsp z hz' w hw'
  have hwz := hsp w hw' z hz'
  have hc := same_code H hN e (e.range H hz' hstart (by omega)).2
    (e.range H hw' hstart (by omega)).2 (e.range H hz' hs' (by omega))
    (e.range H hw' hs' (by omega)) (by omega) (by omega)
    (run_exact H hv hz' hs) (run_exact H hv hw' hs) he
  rw [run_succ A C _ _ (show L ≤ s+1 by omega),
      run_succ A C _ _ (show L ≤ s+1 by omega),hc]

end RankCount

variable {A C : ℕ → ℕ} {p q M : ℕ}

theorem rank_mono (H : DigitRecurrence A C) (hp : 0 < p) (h : p ≤ q) :
    rank A C p ≤ rank A C q := by
  induction q,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (rank_step H (by omega))

theorem rank_plateau (H : DigitRecurrence A C) (hM : 0 < M) :
    ∃ q ≥ M, ∀ i ≤ 83, rank A C (q+i) = rank A C q := by
  by_contra! h
  have hs : ∀ q ≥ M, rank A C q < rank A C (q+83) := by
    intro q hq
    obtain ⟨i,hi,hne⟩ := h q hq
    have h₁ := rank_mono H (show 0 < q by omega) (show q ≤ q+i by omega)
    have h₂ := rank_mono H (show 0 < q+i by omega) (show q+i ≤ q+83 by omega)
    omega
  have grow : ∀ n, n+1 ≤ rank A C (M+83*n) := by
    intro n
    induction n with
    | zero => simpa using (Nat.succ_le_of_lt (rank_pos A C hM))
    | succ n ih =>
      rw [show M+83*(n+1)=M+83*n+83 by omega]
      have ht := hs (M+83*n) (by omega)
      omega
  let N := M+83*10^30+1
  have hN : 0 < N := by dsimp [N]; omega
  have hm : M+83*(10^30*N^71) ≤ N^72 := by
    have h₁ : 0 < N^71 := by positivity
    have h₂ := Nat.mul_le_mul_right (N^71) (show M+83*10^30 ≤ N by dsimp [N]; omega)
    have h₃ : M ≤ M*N^71 := Nat.le_mul_of_pos_right _ h₁
    nlinarith only [h₂,h₃]
  have hl := grow (10^30*N^71)
  have hu := rank_mono H (by omega) hm
  have hh := RankCount.rank_small H hN
  omega

end A279732

-- Seed

namespace A279732

variable {A C : ℕ → ℕ} {D p L m S t z : ℕ}

theorem dyn_first_value {f : ℕ → ℕ} {start stop level cap : ℕ}
    (hs : start ≤ stop) (he : level ≤ f stop)
    (hu : ∀ i, start ≤ i → i ≤ stop → f i ≤ cap) :
    ∃ t, start ≤ t ∧ level ≤ f t ∧ f t ≤ cap ∧
      ∀ i, start ≤ i → i < t → f i < level := by
  have hex : ∃ n, start ≤ n ∧ level ≤ f n := ⟨stop,hs,he⟩
  obtain ⟨ht,hl⟩ := Nat.find_spec hex
  have hi := Nat.find_min' hex (m := stop) ⟨hs,he⟩
  refine ⟨Nat.find hex,ht,hl,hu _ ht hi,?_⟩
  intro i hs' hi'
  by_contra! hn
  exact hi'.not_ge (Nat.find_min' hex ⟨hs',hn⟩)

theorem seed_center (H : DigitRecurrence A C) (h : Scale D L (5*L))
    (hc : (states A C (D+1) L (4*L)).card = 1)
    (hv : Valid D S) (hz : z ≤ S) (hs : S+3 ≤ offset D (5*L)+L) :
    (∀ i, offset D (5*L)+L ≤ i → i ≤ offset D (5*L)+4*L →
       run A C D S z i < triangle (5*L)) ∧
    run A C D S z (offset D (5*L)+4*L) =
      triangle (5*L-1) + run A C (D+1) L 0 (4*L) := by
  have hL := h.size
  obtain ⟨x,hx,hbase⟩ := h.prepare H hv hz hs
  have hrep : ∀ j, L ≤ j → j ≤ 4*L →
      run A C D S z (offset D (5*L)+j) = triangle (5*L-1) + run A C (D+1) L x j := by
    intro j hj hj'
    refine h.embed H hv hz (by omega) h.valid hx hbase hj ?_
    intro i hi hi'
    have := run_le A C (D+1) hx hi
    omega
  constructor
  · intro i hmin hmax
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show offset D (5*L) ≤ i by omega)
    rw [hrep j (by omega) (by omega)]
    have := run_le A C (D+1) hx (show L ≤ j by omega)
    have he := h.edge
    omega
  · rw [hrep (4*L) (by omega) le_rfl]
    apply congrArg (triangle (5*L-1) + ·)
    by_contra hn
    have ht : 1 < (states A C (D+1) L (4*L)).card :=
      Finset.one_lt_card.mpr ⟨_,mem_states.mpr ⟨x,hx,rfl⟩,
        _,mem_states.mpr ⟨0,Nat.zero_le _,rfl⟩,hn⟩
    omega

theorem seed_from_cut (H : DigitRecurrence A C) (h : Scale D L (5*L))
    (hc : (states A C (D+1) L (4*L)).card = 1)
    {T K : ℕ} (hT : offset D (5*L)+4*L ≤ T)
    (hKlo : triangle (5*L) ≤ K) (hKhi : K+3 ≤ offset D (5*L)+L)
    (hKe : run A C D (window (5*L)) 0 T = K)
    (hprev : ∀ i, offset D (5*L)+4*L ≤ i → i < T →
      run A C D (window (5*L)) 0 i < K) : Seed A C D K := by
  have hw := h.win
  have hv : Valid D K := hw.1.later (by omega)
  refine ⟨hv.2,?_⟩
  intro z hz t ht hbelow
  by_cases he : t=K
  · subst t
    have := run_exact H hv (le_of_lt hz) (le_refl K)
    omega
  have hl := h.size
  have ho := h.off
  by_cases hearly : t+1 ≤ offset D (5*L)+L
  · have hn := h.near_run H hv (le_of_lt hz) (t := t+1)
      (by omega) (by omega) (by omega)
    omega
  obtain ⟨hmid,hcenter⟩ := seed_center H h hc hv (le_of_lt hz) hKhi
  let F := offset D (5*L)+4*L
  by_cases hmiddle : t+1 ≤ F
  · exact (le_of_lt (hmid _ (by omega) hmiddle)).trans hKlo
  have hzero := (seed_center H h hc hw.1 (Nat.zero_le _) (by omega)).2
  have hsame : ∀ i, F ≤ i →
      run A C D K z i = run A C D (window (5*L)) 0 i := by
    intro i hi
    have h₁ : K ≤ F := by dsimp [F]; omega
    have h₂ : window (5*L) ≤ F := by dsimp [F]; omega
    rw [← run_restart A C D z h₁ hi,← run_restart A C D 0 h₂ hi]
    have hF : run A C D K z F = run A C D (window (5*L)) 0 F :=
      hcenter.trans hzero.symm
    rw [hF]
  have hlt : t < T := by
    by_contra! hi
    have hh := hbelow T (by omega) hi
    rw [hsame T hT,hKe] at hh
    omega
  have hg : F ≤ t+1 := by omega
  rw [hsame (t+1) hg]
  rcases (show t+1 ≤ T by omega).eq_or_lt with hi|hi
  · rw [hi,hKe]
  · exact le_of_lt (hprev _ hg hi)

theorem rank_one_seed (H : DigitRecurrence A C) (hd : 2 ≤ D)
    (hr : rank A C (D+1) = 1) : ∃ K, Seed A C D K := by
  obtain ⟨L,hv,hc⟩ := rank_attained A C (show 0 < D+1 by omega)
  have h := (initial_mark hv hc).scale (by omega)
  have hw := h.win
  have hl := h.size
  have ho := h.off
  have hm := Nat.mul_le_mul_right (5*L) hd
  let B := offset D (5*L)
  let F := B+4*L
  let E := B+D*(5*L)
  let R := B-L
  let y := run A C D (window (5*L)) 0
  have hB : B=offset D (5*L) := rfl
  have hF : F=B+4*L := rfl
  have hE : E=B+D*(5*L) := rfl
  have hR : R=B-L := rfl
  have hRmin : triangle (5*L) ≤ R := by omega
  have hFE : F ≤ E := by omega
  have hy : R ≤ y E := by
    have he := h.near_run H hw.1 (Nat.zero_le _) (t := E)
      (by omega) (by omega) (by omega)
    unfold y
    omega
  have hcap : ∀ i, F ≤ i → i ≤ E → y i ≤ B+L-3 := by
    intro i hi hi'
    have he := h.near_run H hw.1 (Nat.zero_le _) (t := i)
      (by omega) (by omega) (by omega)
    unfold y
    omega
  obtain ⟨T,ht,hval,hmax,hprev⟩ := dyn_first_value hFE hy hcap
  exact ⟨y T,seed_from_cut H h (hc.trans hr) ht (hRmin.trans hval)
    (by omega) rfl (fun i hi hi' => (hprev i hi hi').trans_le hval)⟩

theorem seed_leaf (H : DigitRecurrence A C) {d K : ℕ} (hs : Seed A C (d+1) K) :
    (let F := fun x => C x + d*A x
     (∀ x ≤ K, F x + d*(d+1)+1 ≤ K) ∧
     ∀ (h : ℕ) (x : ℕ → ℕ), (∀ i ≤ h, x i < K) →
       (∀ i < h, x (i+1) + F (x i) = K+i) → h ≤ F (x h)) := by
  have hv : Valid (d+1) K := ⟨by omega,hs.1⟩
  constructor
  · intro x hx
    simpa [cost,Nat.mul_comm] using cost_fits H hv.1 hv.2 hx
  · intro h x hx hxstep
    have hz := hx 0 (Nat.zero_le _)
    have he : ∀ i ≤ h, run A C (d+1) K (x 0) (K+i) = x i := by
      intro i hi
      induction i with
      | zero => exact run_start A C (d+1) K (x 0)
      | succ i ih =>
        have hi' : i < h := by omega
        have hrec := run_exact H hv hz.le (show K ≤ K+i by omega)
        rw [ih hi'.le] at hrec
        have hh : x (i+1) + cost A C (d+1) (x i) = K+i := by
          simpa [cost] using hxstep i hi'
        rw [← Nat.add_assoc]
        omega
    have hh := hs.2 (x 0) hz (K+h) (by omega) (by
      intro i hi hi'
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [he j (by omega)]
      exact hx j (by omega))
    have hrec := run_exact H hv hz.le (show K ≤ K+h by omega)
    rw [he h le_rfl] at hrec
    have hcost : h ≤ cost A C (d+1) (x h) := by omega
    simpa [cost] using hcost

end A279732

-- Hits

namespace A279732

variable {A C : ℕ → ℕ} {D p L m t u z x σ : ℕ}

theorem Mark.hit_exists (hm : Mark A C p L m σ) (H : DigitRecurrence A C)
    (hz : z ∈ states A C p L σ) : ∃ t u, Hit A C p σ z m t u := by
  have hz' := state_le hz hm.start
  have hv := hm.valid.later hm.start
  have h0 : z < m := by
    obtain ⟨a,ha,rfl⟩ := mem_states.mp hz
    exact hm.below a ha σ hm.start le_rfl
  let i := σ+m+4*p*idx m
  have hi : σ ≤ i := by dsimp [i]; omega
  have hex : ∃ j, σ ≤ j ∧ m ≤ run A C p σ z j := by
    by_cases h : m ≤ run A C p σ z i
    · exact ⟨i,hi,h⟩
    have hcost := (cost_idx_bounds H hv.1 (run A C p σ z i)).2
    have hb := Nat.mul_le_mul_left (4*p) (idx_mono (show run A C p σ z i ≤ m by omega))
    have he := run_exact H hv hz' hi
    have hdef : i=σ+m+4*p*idx m := rfl
    exact ⟨i+1, by omega, by omega⟩
  obtain ⟨hj,hx⟩ := Nat.find_spec hex
  have hlt : σ < Nat.find hex := by
    have hne : σ ≠ Nat.find hex := by
      intro he
      rw [← he,run_start] at hx
      omega
    omega
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hx
  refine ⟨Nat.find hex,u,hlt,hu,?_⟩
  intro j hj hj'
  by_contra! hh
  exact hj'.not_ge (Nat.find_min' hex ⟨hj,hh⟩)

theorem Mark.full_hit (hm : Mark A C p L m σ) (hz : z ∈ states A C p L σ)
    (hh : Hit A C p σ z m t u) : ∃ a ≤ L, Hit A C p L a m t u := by
  obtain ⟨a,ha,rfl⟩ := mem_states.mp hz
  have hσ := hm.start
  have ht := hh.after
  refine ⟨a,ha,by omega,?_,?_⟩
  · rw [← run_restart A C p a hσ ht.le]
    exact hh.value
  · intro j hj hj'
    by_cases h : j ≤ σ
    · exact hm.below a ha j hj h
    rw [← run_restart A C p a hσ (show σ ≤ j by omega)]
    exact hh.before j (by omega) hj'

theorem Scale.big_idx (h : Scale D L m) : 10^10 * (D+1) ≤ idx m := by
  apply le_idx_iff.mpr
  apply (triangle_le_sq _).trans
  rw [mul_pow]
  have hb := h.valid.2
  have hl := h.low
  norm_num
  omega

theorem Scale.small_width (h : Scale D L m) :
    10^10 * ((D+1)*idx m) ≤ L := by
  have hs := idx_sq m
  have hh := h.high
  rw [← Nat.mul_assoc]
  exact scale_mul_small h.valid.2 (by omega)

theorem Scale.tiny_residual (h : Scale D L m) (hx : x ≤ idx m) :
    10000 * idx x ≤ idx m := by
  have h₀ := h.big_idx
  have h₁ : 10000000000 ≤ idx m := by omega
  have h₂ := Nat.mul_le_mul_right (idx m) h₁
  have hs := idx_sq x
  apply dyn_sq_le
  rw [mul_pow, pow_two (idx m)]
  norm_num
  omega

theorem Scale.strip_top (h : Scale D L m) (hl : m ≤ x + 4*((D+1)*idx m) + 2) :
    idx m ≤ idx x + 10*(D+1) := by
  let b := idx m - 10*(D+1)
  have hb := h.big_idx
  have he : b+10*(D+1) = idx m := by dsimp [b]; omega
  have ht : triangle b + 5*((D+1)*idx m) ≤ triangle (idx m) := by
    rw [← he]
    nlinarith only [triangle_double b,triangle_double (b+10*(D+1)),
      Nat.zero_le (D*b),Nat.zero_le D,Nat.zero_le b]
  have hm : idx m ≤ (D+1)*idx m := Nat.le_mul_of_pos_left _ (by omega)
  have htop := triangle_idx_le m
  have hlow := le_idx_iff.mpr (show triangle b ≤ x by omega)
  omega

theorem Scale.strip_cost (h : Scale D L m) (H : DigitRecurrence A C)
    (hl : m ≤ x + 4*((D+1)*idx m) + 2) (hu : x ≤ m) :
    99*((D+1)*idx m) ≤ 100*cost A C (D+1) x ∧
    100*cost A C (D+1) x ≤ 101*((D+1)*idx m) := by
  have he := cost_triangle H h.valid.1 (remDigit_le x)
  rw [← idx_decompose x] at he
  have hb := h.big_idx
  have hi := idx_mono hu
  have hlow := h.strip_top hl
  have hres := h.tiny_residual ((remDigit_le x).trans hi)
  have hc := (cost_idx_bounds H (show 0 < D+1+1 by omega) (remDigit x)).2
  have hlow' : 99*((D+1)*idx m) ≤ 100*((D+1)*idx x) := by
    have h' : 99*idx m ≤ 100*idx x := by omega
    nlinarith only [Nat.mul_le_mul_left (D+1) h']
  have hcost : 100*cost A C (D+1+1) (remDigit x) ≤ (D+1)*idx m := by
    have ht : 100*(4*(D+1+1))*idx (remDigit x) ≤ (D+1)*idx m := by
      have hh := Nat.mul_le_mul (show 100*(4*(D+1+1)) ≤ 10000*(D+1) by omega)
        (le_refl (idx (remDigit x)))
      nlinarith only [hh,Nat.mul_le_mul_left (D+1) hres]
    nlinarith only [ht,hc]
  have hm := Nat.mul_le_mul_left (D+1) hi
  omega

structure Arrival (A C : ℕ → ℕ) (D m t u J : ℕ) : Prop where
  clock : t = m+D+J
  lo : 98*((D+1)*idx m) ≤ 100*J
  hi : 100*J ≤ 104*((D+1)*idx m)
  small : 50*u ≤ (D+1)*idx m
  cheap : 100*cost A C (D+1) u ≤ (D+1)*idx m
  bound : u ≤ m
  limit : J ≤ m

theorem Scale.arrival (h : Scale D L m) (H : DigitRecurrence A C)
    (hz : z ≤ L) (hh : Hit A C (D+1) L z m t u) : ∃ J, Arrival A C D m t u J := by
  have ht := hh.after
  have hv := hh.value
  have hl := h.size
  have hu := h.small_width
  have hb := h.big_idx
  have hw : idx m ≤ (D+1)*idx m := Nat.le_mul_of_pos_left _ (by omega)
  have hlast := run_exact H h.valid hz (show L ≤ t-1 by omega)
  rw [show t-1+1=t by omega,hv] at hlast
  have strip : ∀ i, L+1 ≤ i → m ≤ i+1 → i < t →
      99*((D+1)*idx m) ≤ 100*cost A C (D+1) (run A C (D+1) L z i) ∧
      100*cost A C (D+1) (run A C (D+1) L z i) ≤ 101*((D+1)*idx m) := by
    intro i hi hi' hit
    have hc := run_exact H h.valid hz (show L ≤ i-1 by omega)
    rw [show i-1+1=i by omega] at hc
    have hr := hh.before (i-1) (by omega) (by omega)
    have hm := Nat.mul_le_mul_left (4*(D+1)) (idx_mono hr.le)
    rw [Nat.mul_assoc 4 (D+1) (idx m)] at hm
    have hcost := (cost_idx_bounds H h.valid.1 (run A C (D+1) L z (i-1))).2
    exact h.strip_cost H (by omega) (hh.before i (by omega) hit).le
  have h₁ := strip (t-1) (by omega) (by omega) (by omega)
  have h₂ := strip (t-2) (by omega) (by omega) (by omega)
  have hprev := run_exact H h.valid hz (show L ≤ t-2 by omega)
  rw [show t-2+1=t-1 by omega] at hprev
  have hbelow := hh.before (t-1) (by omega) (by omega)
  have hus : 50*u ≤ (D+1)*idx m := by omega
  have hiu : 10000*idx u ≤ idx m := by
    have hs := idx_sq u
    have hb' := Nat.mul_le_mul_right (idx m) hb
    apply dyn_sq_le
    rw [mul_pow]
    norm_num
    nlinarith only [hs,hb',hus,Nat.zero_le ((D+1)*idx m)]
  have hcheap : 100*cost A C (D+1) u ≤ (D+1)*idx m := by
    have hc := (cost_idx_bounds H h.valid.1 u).2
    nlinarith only [hc,Nat.mul_le_mul_left (D+1) hiu,Nat.zero_le ((D+1)*idx u)]
  exact ⟨t-(m+D),by omega,by omega,by omega,hus,hcheap,by omega,by omega⟩

theorem Mark.arrival (hm : Mark A C (D+1) L m σ) (H : DigitRecurrence A C)
    (hd : 0 < D) (hz : z ∈ states A C (D+1) L σ) (hh : Hit A C (D+1) σ z m t u) :
    ∃ J, Arrival A C D m t u J := by
  obtain ⟨a,ha,hh'⟩ := hm.full_hit hz hh
  exact (hm.scale hd).arrival H ha hh'

theorem initial_duo (H : DigitRecurrence A C) (hd : 0 < D) (hv : Valid (D+1) L)
    (hc : (states A C (D+1) L (4*L)).card = rank A C (D+1))
    (hr : 1 < rank A C (D+1)) :
    ∃ t h u v, Duo A C (D+1) (5*L) t h u v ∧ h ≤ 5*L ∧ u ≤ L ∧ v ≤ L := by
  have hm := initial_mark hv hc
  obtain ⟨z₁,hz₁,z₂,hz₂,hne⟩ := Finset.one_lt_card.mp (hc.symm ▸ hr :
    1 < (states A C (D+1) L (4*L)).card)
  obtain ⟨t₁,u,h₁⟩ := hm.hit_exists H hz₁
  obtain ⟨t₂,v,h₂⟩ := hm.hit_exists H hz₂
  obtain ⟨J₁,hJ₁⟩ := hm.arrival H hd hz₁ h₁
  obtain ⟨J₂,hJ₂⟩ := hm.arrival H hd hz₂ h₂
  have hw := (hm.scale hd).small_width
  have hju := hJ₁.small
  have hjv := hJ₂.small
  have ht₁ := hJ₁.clock
  have ht₂ := hJ₂.clock
  have hlim₁ := hJ₁.limit
  have hlim₂ := hJ₂.limit
  rcases le_total t₁ t₂ with h|h
  · have h₂' : Hit A C (D+1) (4*L) z₂ (5*L) (t₁+(t₂-t₁)) v := by
      rw [show t₁+(t₂-t₁)=t₂ by omega]; exact h₂
    exact ⟨t₁,t₂-t₁,u,v,⟨L,4*L,z₁,z₂,hm,hz₁,hz₂,hne,h₁,h₂'⟩,by omega,by omega,by omega⟩
  · have h₁' : Hit A C (D+1) (4*L) z₁ (5*L) (t₂+(t₁-t₂)) u := by
      rw [show t₂+(t₁-t₂)=t₁ by omega]; exact h₁
    exact ⟨t₂,t₁-t₂,v,u,⟨L,4*L,z₂,z₁,hm,hz₂,hz₁,hne.symm,h₂,h₁'⟩,by omega,by omega,by omega⟩

end A279732

-- Pulse

namespace A279732

variable {A C : ℕ → ℕ} {D L m t z σ u v J h r₁ r₂ : ℕ}

/-- Lift the entire first-hitting segment, including the final entry. -/
theorem Scale.entry (hsc : Scale D L m) (H : DigitRecurrence A C)
    (hs : L ≤ σ) (hz : z ≤ σ) (hh : Hit A C (D+1) σ z m t u) :
    Hit A C D (offset D m+σ) (triangle (m-1)+z) (triangle m) (offset D m+t) u := by
  have hv : Valid D (offset D m+σ) :=
    ⟨hsc.pos,hsc.smaller.trans (by omega)⟩
  have hstart : triangle (m-1)+z ≤ offset D m+σ := by unfold offset; omega
  have ht := hh.after
  have he := hsc.edge
  have hrepr : ∀ i, σ ≤ i → i ≤ t →
      run A C D (offset D m+σ) (triangle (m-1)+z) (offset D m+i) =
        triangle (m-1)+run A C (D+1) σ z i := by
    intro i hi hi'
    exact hsc.embed H hv hstart le_rfl (hsc.valid.later hs) hz
      (run_start _ _ _ _ _) hi (fun j hj hj' => hh.before j hj (by omega))
  refine ⟨by omega,?_,?_⟩
  · rw [hrepr t ht.le le_rfl,hh.value]
    omega
  · intro i hi hi'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show offset D m ≤ i by omega)
    rw [hrepr j (by omega) (by omega)]
    have := hh.before j (by omega) (by omega)
    omega

/-- All labels are still present when the two selected paths enter the right block.
Others may enter earlier or later, without affecting the cardinality argument. -/
structure Landing (A C : ℕ → ℕ) (D m t h u v L σ r₁ r₂ J : ℕ) : Prop where
  sc : Scale D L m
  mark : ∀ n, triangle m ≤ n → n ≤ triangle m + m →
    Mark A C D (window m) n σ
  first : r₁ ∈ states A C D (window m) σ
  second : r₂ ∈ states A C D (window m) σ
  apart : r₁ ≠ r₂
  hit₁ : Hit A C D σ r₁ (triangle m) (offset D m+t) u
  hit₂ : Hit A C D σ r₂ (triangle m) (offset D m+t+h) v
  arrival₁ : Arrival A C D m t u J
  arrival₂ : Arrival A C D m (t+h) v (J+h)

theorem Duo.land (hpair : Duo A C (D+1) m t h u v)
    (H : DigitRecurrence A C) (hd : 0 < D) (hr : rank A C D = rank A C (D+1)) :
    ∃ L σ r₁ r₂ J, Landing A C D m t h u v L σ r₁ r₂ J := by
  obtain ⟨L,σ,z₁,z₂,hm,hz₁,hz₂,hne,hh₁,hh₂⟩ := hpair
  have hsc := hm.scale hd
  obtain ⟨hmark,hmem⟩ := hm.lift H hd hr
  obtain ⟨J,hj⟩ := hm.arrival H hd hz₁ hh₁
  obtain ⟨J',hj'⟩ := hm.arrival H hd hz₂ hh₂
  have he : J' = J+h := by have := hj.clock; have := hj'.clock; omega
  subst J'
  refine ⟨L,offset D m+σ,triangle (m-1)+z₁,triangle (m-1)+z₂,J,
    hsc,hmark,hmem _ hz₁,hmem _ hz₂,by omega,?_,?_,hj,hj'⟩
  · exact hsc.entry H hm.start (state_le hz₁ hm.start) hh₁
  · rw [Nat.add_assoc]
    exact hsc.entry H hm.start (state_le hz₂ hm.start) hh₂

theorem Landing.clock (hL : Landing A C D m t h u v L σ r₁ r₂ J) :
    offset D m+t = triangle m + D*m + J := by
  have := hL.sc.off
  have := hL.arrival₁.clock
  omega

theorem Landing.inject (hL : Landing A C D m t h u v L σ r₁ r₂ J)
    {i : ℕ} (hi : offset D m+t ≤ i) (hi' : i ≤ offset D m+t+h+2) :
    run A C D σ r₁ i ≠ run A C D σ r₂ i := by
  have hm := hL.mark (triangle m) le_rfl (by omega)
  have hand := hL.hit₁.after
  have hc := hL.clock
  have hl := hL.arrival₂.limit
  have hw := hL.sc.win
  have hinj := states_inj hm.valid hm.start hm.card
    (show σ ≤ i by omega) (show i ≤ 4*window m by omega)
  exact fun he => hL.apart (hinj hL.first hL.second he)

theorem pulse_value (H : DigitRecurrence A C) (hd : 0 < D)
    {i y : ℕ} (hh : Hit A C D σ z (triangle m) i u)
    (hc : i = triangle m+D*m+J) (ha : Arrival A C D m y u J) :
    let s := run A C D σ z (i+1)
    s + cost A C (D+1) u = triangle m+J ∧
      100 * triangle m + 97 * ((D+1)*idx m) ≤ 100*s ∧
      100*s ≤ 100 * triangle m + 104 * ((D+1)*idx m) ∧
      s ≤ triangle m + m ∧
      ∀ n a, 4*triangle m + (D+1)*idx m ≤ 4*n → n+a=s →
        Hit A C D σ z n (i+1) a := by
  let s := run A C D σ z (i+1)
  have ht := hh.after
  have lo := ha.lo
  have hi := ha.hi
  have cheap := ha.cheap
  have lim := ha.limit
  have he : s + cost A C (D+1) u = triangle m+J := by
    dsimp [s]
    rw [run_succ A C D z ht.le,hh.value,cost_triangle H hd ha.bound]
    omega
  refine ⟨he,?_,?_,?_,?_⟩
  · change _ ≤ 100*s; omega
  · change 100*s ≤ _; omega
  · change s ≤ _; omega
  · intro n a hn hs
    have hsmall := ha.small
    have hpos : 0 < idx m := by
      apply le_idx_iff.mpr
      change 1 ≤ m
      have hlow := hh.before σ le_rfl hh.after
      by_contra! hzero
      rw [show m=0 by omega,triangle_zero] at hlow
      omega
    have hw : 0 < (D+1)*idx m := by positivity
    refine ⟨by omega,hs.symm,?_⟩
    intro j hj hj'
    by_cases heq : j=i
    · rw [heq,hh.value];omega
    have hlow := hh.before j hj (by omega)
    omega

theorem Duo.pulse (hpair : Duo A C (D+1) m t h u v)
    (H : DigitRecurrence A C) (hd : 0 < D) (hr : rank A C D = rank A C (D+1)) :
    ∃ J t' s₁ s₂,
      t = m+D+J ∧ t' = triangle m+D*m+J+1 ∧
      s₁ + cost A C (D+1) u = triangle m+J ∧
      s₂ + cost A C (D+1) v = triangle m+J+h ∧
      Fresh A C D m t' h s₁ s₂ := by
  obtain ⟨L,σ,r₁,r₂,J,hL⟩ := hpair.land H hd hr
  obtain ⟨he₁,hlo₁,hhi₁,hcap₁,hnext₁⟩ :=
    pulse_value H hd hL.hit₁ hL.clock hL.arrival₁
  have hclock := hL.clock
  have ht₂ : offset D m+t+h = triangle m+D*m+(J+h) := by omega
  obtain ⟨he₂,hlo₂,hhi₂,hcap₂,hnext₂⟩ :=
    pulse_value H hd hL.hit₂ ht₂ hL.arrival₂
  refine ⟨J,offset D m+t+1,run A C D σ r₁ (offset D m+t+1),
    run A C D σ r₂ (offset D m+t+h+1),hL.arrival₁.clock,by omega,he₁,?_,?_⟩
  · omega
  · refine ⟨hd,?_,hlo₁,hhi₁,hlo₂,hhi₂,hcap₁,hcap₂,?_,?_⟩
    · have hv := hL.sc.valid.2
      have hm := hL.sc.low
      omega
    · intro he
      rw [he,Nat.add_zero]
      exact hL.inject (by omega) (by omega)
    · intro n a b hn ha hb
      have hmark := hL.mark n (by omega) (by omega)
      refine ⟨window m,σ,r₁,r₂,hmark,hL.first,hL.second,hL.apart,hnext₁ n a hn ha,?_⟩
      rw [show offset D m+t+1+h=offset D m+t+h+1 by omega]
      exact hnext₂ n b hn hb

end A279732

-- Collision

namespace A279732

variable {A C : ℕ → ℕ} {D L m t z σ u v J h i r₁ r₂ : ℕ}

theorem right_block_step (H : DigitRecurrence A C) (hd : 0 < D)
    {b : ℕ} (hi : σ ≤ i) (he : i=triangle m+D*m+J)
    (hv : run A C D σ z i = triangle m+u) (hu : u ≤ m)
    (hb : b+cost A C (D+1) u = J) :
    run A C D σ z (i+1) = triangle m+b := by
  rw [run_succ A C D z hi,hv,cost_triangle H hd hu]
  omega

theorem right_block_merge (H : DigitRecurrence A C) (hd : 0 < D)
    (hc : t=triangle m+D*m+J) (hl : J+h ≤ m)
    (h₁ : Hit A C D σ r₁ (triangle m) t u)
    (h₂ : Hit A C D σ r₂ (triangle m) (t+h) v)
    (hu : u ≤ m) (hv : v ≤ m) (hmerge : Merge A C (D+1) h J u v) :
    run A C D σ r₁ (t+h+2) = run A C D σ r₂ (t+h+2) := by
  obtain ⟨a,b,ha,hb,he,hrec⟩ := hmerge
  have ht := h₁.after
  have ha' : ∀ j ≤ h+1, a j ≤ m := by
    intro j hj
    cases j with
    | zero => rw [ha]; exact hu
    | succ j => exact (hrec j (by omega)).2.trans (by omega)
  have hpath : ∀ j ≤ h+1, run A C D σ r₁ (t+j) = triangle m + a j := by
    intro j hj
    induction j with
    | zero => rw [ha,Nat.add_zero]; exact h₁.value
    | succ j ih =>
      rw [← Nat.add_assoc]
      exact right_block_step H hd (by omega) (show t+j=triangle m+D*m+(J+j) by omega)
        (ih (by omega)) (ha' j (by omega)) (hrec j (by omega)).1
  have hx := hpath (h+1) le_rfl
  rw [← Nat.add_assoc] at hx
  have hy := right_block_step H hd (by omega)
    (show t+h=triangle m+D*m+(J+h) by omega) h₂.value hv hb
  have hb' : b ≤ m := by omega
  have hi : σ ≤ t+h+1 := by omega
  change run A C D σ r₁ (t+h+1+1) = run A C D σ r₂ (t+h+1+1)
  rw [run_succ A C D r₁ hi,run_succ A C D r₂ hi,hx,hy,
      cost_triangle H hd (ha' (h+1) le_rfl),cost_triangle H hd hb',he]

theorem Duo.no_merge (hpair : Duo A C (D+1) m t h u v)
    (H : DigitRecurrence A C) (hd : 0 < D) (hr : rank A C D = rank A C (D+1))
    (hc : t=m+D+J) (hl : J+h ≤ m) (hmerge : Merge A C (D+1) h J u v) : False := by
  obtain ⟨L,σ,r₁,r₂,J',hL⟩ := hpair.land H hd hr
  have ht := hL.arrival₁.clock
  have he : J'=J := by omega
  subst J'
  exact hL.inject (i := offset D m+t+h+2) (by omega) le_rfl
    (right_block_merge H hd hL.clock hl hL.hit₁ hL.hit₂
      hL.arrival₁.bound hL.arrival₂.bound hmerge)

end A279732

-- Advance

namespace A279732

variable {A C : ℕ → ℕ} {D p L m t u v h s₁ s₂ : ℕ}

/-- Record pulses with a gap controlled in the original start scale. -/
def Ready (A C : ℕ → ℕ) (p L h m : ℕ) : Prop :=
  ∃ t s₁ s₂, Fresh A C p m t h s₁ s₂ ∧ s₁ ≤ s₂+L^4 ∧ s₂ ≤ s₁+L^4

theorem Fresh.select (hf : Fresh A C p m t h s₁ s₂)
    (he : s₁+v = s₂+u) (hu : 2*u ≤ (p+1)*idx m) :
    ∃ n, triangle m ≤ n ∧ n ≤ triangle m+m ∧ n+u=s₁ ∧ n+v=s₂ ∧
      Duo A C p n t h u v := by
  have hlo := hf.lo₁
  have hhi := hf.cap₁
  have hn : 4*triangle m+(p+1)*idx m ≤ 4*(s₁-u) := by omega
  exact ⟨s₁-u,by omega,by omega,by omega,by omega,hf.next _ _ _ hn (by omega) (by omega)⟩

theorem pulse_cost_small (H : DigitRecurrence A C) (hp : 0 < p) (hp' : p ≤ L)
    (hL : 10^24 ≤ L) (hu : u ≤ L^4) :
    5*L+cost A C p u ≤ L^4 := by
  have hi : idx u ≤ 2*L^2 := by
    apply dyn_sq_le
    nlinarith only [idx_sq u,hu,Nat.zero_le (L^4)]
  have hc := (cost_idx_bounds H hp u).2
  have h₁ : L ≤ L^3 := by
    simpa using (Nat.pow_le_pow_right (show 0 < L by omega) (by decide : 1 ≤ 3))
  have h₂ := Nat.mul_le_mul_right (L^3) (show 13 ≤ L by omega)
  nlinarith only [hc,h₁,h₂,Nat.mul_le_mul hp' hi]

theorem Duo.to_ready (hpulse : Duo A C (D+1) m t h u v)
    (H : DigitRecurrence A C) (hd : 0 < D) (hr : rank A C D = rank A C (D+1))
    (hL : 10^24 ≤ L) (hD : D+1 ≤ L) (hh : h ≤ 5*L)
    (hu : u ≤ L^4) (hv : v ≤ L^4) :
    Ready A C D L h m := by
  obtain ⟨J,t',s₁,s₂,_,_,he₁,he₂,hf⟩ := hpulse.pulse H hd hr
  have hc₁ := pulse_cost_small H (by omega) hD hL hu
  have hc₂ := pulse_cost_small H (by omega) hD hL hv
  exact ⟨t',s₁,s₂,hf,by omega,by omega⟩

theorem initial_ready (H : DigitRecurrence A C) (hd : 0 < D)
    (hr : rank A C D = rank A C (D+1)) (hr' : 1 < rank A C (D+1)) :
    ∃ L h, Valid (D+1) L ∧ h ≤ 5*L ∧ Ready A C D L h (5*L) := by
  obtain ⟨L,hv,hc⟩ := rank_attained A C (show 0 < D+1 by omega)
  obtain ⟨t,h,u,v,hpair,hh,hu,hw⟩ := initial_duo H hd hv hc hr'
  have hl := valid_big hv
  have h₄ : L ≤ L^4 := by
    simpa using (Nat.pow_le_pow_right (show 0 < L by omega) (by decide : 1 ≤ 4))
  exact ⟨L,h,hv,hh,hpair.to_ready H hd hr hl.1 (by omega) hh
    (hu.trans h₄) (hw.trans h₄)⟩

theorem Ready.advance (hy : Ready A C (D+1) L h m)
    (H : DigitRecurrence A C) (hd : 0 < D) (hr : rank A C D = rank A C (D+1))
    (hL : 10^24 ≤ L) (hD : D+1 ≤ L) (hh : h ≤ 5*L) :
    ∃ n, triangle m ≤ n ∧ n ≤ triangle m+m ∧ Ready A C D L h n := by
  obtain ⟨t,s₁,s₂,hf,hgap,hgap'⟩ := hy
  have hhi := hf.hi₁
  have hlo := hf.lo₂
  obtain ⟨n,hn,hn',_,_,hpair⟩ := hf.select (u := s₁-s₂) (v := s₂-s₁)
    (by omega) (by omega)
  exact ⟨n,hn,hn',hpair.to_ready H hd hr hL hD hh (by omega) (by omega)⟩

theorem cost_pos (H : DigitRecurrence A C) (hp : 0 < p) (hu : 0 < u) :
    0 < cost A C p u := by
  have hi : 1 ≤ idx u := le_idx_iff.mpr (show triangle 1 ≤ u from hu)
  exact lt_of_lt_of_le (Nat.mul_pos hp hi) (cost_idx_bounds H hp _).1

theorem one_jump (H : DigitRecurrence A C) (hp : 0 < p) {d : ℕ} (hd : 0 < d) :
    cost A C p (triangle d+1) = cost A C p (triangle (d+1))+1 := by
  have h0 : ∀ q, cost A C q 0 = 0 := by intro q; simp [cost,H.c_zero,H.a_zero]
  have hone := cost_triangle H (p := p+1) (b := 1) (u := 0) (by omega) (by decide)
  rw [Nat.add_zero,show triangle 1 = 1 from rfl,h0,Nat.add_zero,Nat.mul_one] at hone
  have ht := cost_triangle H hp (show 0 ≤ d+1 by omega)
  rw [Nat.add_zero,h0,Nat.add_zero] at ht
  rw [cost_triangle H hp (show 1 ≤ d from hd),hone,ht]
  ring

theorem room_to_orient {d : ℕ} (hd : d ≤ L^4) (hL : 10^24 ≤ L)
    (hm : L^18 ≤ m) (hp : 0 < p) :
    2*(triangle d+1) ≤ p*idx m := by
  have hi : L^9 ≤ idx m := by
    apply le_idx_iff.mpr
    apply (triangle_le_sq _).trans
    rw [← pow_mul]
    exact hm
  have ht := (triangle_le_sq d).trans (Nat.pow_le_pow_left hd 2)
  rw [← pow_mul,show 4*2=8 by decide] at ht
  have hh : 0 < L^8 := by positivity
  have he : 4*L^8 ≤ L^9 := by
    rw [pow_succ L 8,Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ (by omega)
  exact le_trans (show 2*(triangle d+1) ≤ idx m by omega) (Nat.le_mul_of_pos_left _ hp)

theorem Ready.orient_input (hy : Ready A C (D+1) L h m)
    (H : DigitRecurrence A C) (hL : 10^24 ≤ L) (hD : D+1 ≤ L)
    (hh : h ≤ 5*L) (hm : L^18 ≤ m) :
    ∃ n t u v, triangle m ≤ n ∧ n ≤ triangle m+m ∧ Duo A C (D+1) n t h u v ∧
      cost A C (D+1) v < h + cost A C (D+1) u ∧
      h + cost A C (D+1) u ≤ cost A C (D+1) v + L^4 := by
  obtain ⟨t,s₁,s₂,hf,hgap,hgap'⟩ := hy
  rcases le_or_gt s₂ s₁ with hs|hs
  · have hhi := hf.hi₁
    have hlo := hf.lo₂
    obtain ⟨n,hn,hn',_,_,hpair⟩ := hf.select (u := s₁-s₂) (v := 0)
      (by omega) (by omega)
    have hc : cost A C (D+1) 0 = 0 := by simp [cost,H.c_zero,H.a_zero]
    have hu := pulse_cost_small H hf.pos hD hL (show s₁-s₂ ≤ L^4 by omega)
    refine ⟨n,t,s₁-s₂,0,hn,hn',hpair,?_,by omega⟩
    by_cases he : h=0
    · have hne := hf.sep he
      have hp := cost_pos H hf.pos (show 0 < s₁-s₂ by omega)
      omega
    omega
  · let d := s₂-s₁
    have hd : 0 < d := by dsimp [d];omega
    have he : s₁+d=s₂ := by dsimp [d];omega
    have hd' : d ≤ L^4 := by omega
    have hc := room_to_orient hd' hL hm (show 0 < D+1+1 by omega)
    obtain ⟨n,hn,hn',_,_,hpair⟩ := hf.select (u := triangle d+1) (v := triangle (d+1))
      (by rw [triangle_succ];omega) hc
    have hj := one_jump H hf.pos hd
    have hk : 5*L+1 ≤ L^4 := by
      have hl : L^2 ≤ L^4 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith only [hl,hL,Nat.mul_le_mul_right L (show 6 ≤ L by omega)]
    exact ⟨n,t,triangle d+1,triangle (d+1),hn,hn',hpair,by omega,by omega⟩

theorem Ready.orient (hy : Ready A C (D+1) L h m)
    (H : DigitRecurrence A C) (hd : 0 < D) (hr : rank A C D = rank A C (D+1))
    (hL : 10^24 ≤ L) (hD : D+1 ≤ L) (hh : h ≤ 5*L) (hm : L^18 ≤ m) :
    ∃ n t s δ, triangle m ≤ n ∧ n ≤ triangle m+m ∧
      Fresh A C D n t h s (s+δ) ∧ 1 ≤ δ ∧ δ ≤ L^4 := by
  obtain ⟨n,t,u,v,hn,hn',hpair,hlo,hhi⟩ := hy.orient_input H hL hD hh hm
  obtain ⟨J,t',s₁,s₂,_,_,he₁,he₂,hf⟩ := hpair.pulse H hd hr
  obtain ⟨δ,he⟩ := Nat.exists_eq_add_of_le (show s₁ ≤ s₂ by omega)
  rw [he] at hf
  exact ⟨n,t',s₁,δ,hn,hn',hf,by omega,by omega⟩

end A279732

-- Iteration

namespace A279732

variable {A C : ℕ → ℕ} {D p q L m n h i : ℕ}

def Flat (A C : ℕ → ℕ) (D : ℕ) : Prop :=
  ∀ i ≤ 83, rank A C (D+i) = rank A C D

theorem Flat.at_rank (hf : Flat A C D) (lo : D ≤ q) (hi : q ≤ D+83) :
    rank A C q = rank A C D := by
  have he := hf (q-D) (by omega)
  rwa [show D+(q-D)=q by omega] at he

theorem Flat.step (hf : Flat A C D) (lo : D ≤ q) (hi : q+1 ≤ D+83) :
    rank A C q = rank A C (q+1) :=
  (hf.at_rank lo (by omega)).trans (hf.at_rank (by omega) hi).symm

theorem cap_growth {X Y : ℕ} (hl : 2*X ≤ m) (hu : m ≤ Y)
    (hm : 3 ≤ m) (hn : triangle m ≤ n) (hn' : n ≤ triangle m+m) :
    2*X^2 ≤ n ∧ n ≤ Y^2 := by
  constructor
  · nlinarith only [Nat.pow_le_pow_left hl 2,triangle_double m,Nat.zero_le m,hn]
  · have h : n ≤ m^2 := by
      nlinarith only [Nat.mul_le_mul_right m hm,triangle_double m,hn']
    exact h.trans (Nat.pow_le_pow_left hu 2)

theorem cap_power_growth (hL : 10^24 ≤ L)
    (hl : 2*(2*L)^(2^i) ≤ m) (hu : m ≤ (5*L)^(2^i))
    (hn : triangle m ≤ n) (hn' : n ≤ triangle m+m) :
    2*(2*L)^(2^(i+1)) ≤ n ∧ n ≤ (5*L)^(2^(i+1)) := by
  have hbase : 2*L ≤ (2*L)^(2^i) := by
    have hpos : 0 < 2^i := by positivity
    simpa using Nat.pow_le_pow_right (show 0 < 2*L by omega) (show 1 ≤ 2^i by omega)
  rw [pow_succ 2 i,pow_mul (2*L),pow_mul (5*L)]
  exact cap_growth hl hu (by omega) hn hn'

/-- Repeating the minimum-cap choice needs no synchronization of the two labels. -/
theorem repeat_lifts (H : DigitRecurrence A C) (hf : Flat A C D)
    (hv : Valid (D+83) L) (hh : h ≤ 5*L) (hstart : Ready A C (D+82) L h (5*L))
    (hi : i ≤ 79) :
    ∃ m, 2*(2*L)^(2^i) ≤ m ∧ m ≤ (5*L)^(2^i) ∧ Ready A C (D+82-i) L h m := by
  have hL := valid_big hv
  induction i with
  | zero =>
    refine ⟨5*L,?_,?_,hstart⟩
    · simp;omega
    · simp
  | succ i ih =>
    obtain ⟨m,hlo,hhi,hready⟩ := ih (by omega)
    let q := D+82-(i+1)
    have hq : q=D+82-(i+1) := rfl
    have hq' : D+82-i=q+1 := by omega
    rw [hq'] at hready
    have he := hf.step (q := q) (by omega) (by omega)
    obtain ⟨n,hn,hn',hnew⟩ := hready.advance H (by omega) he hL.1 (by omega) hh
    obtain ⟨hlo',hhi'⟩ := cap_power_growth hL.1 hlo hhi hn hn'
    exact ⟨n,hlo',hhi',hnew⟩

theorem cap_orientation_size (hL : 10^24 ≤ L) (hl : 2*(2*L)^(2^79) ≤ m) :
    L^18 ≤ m := by
  have h₁ : L^18 ≤ (2*L)^18 := Nat.pow_le_pow_left (by omega) 18
  have h₂ : (2*L)^18 ≤ (2*L)^(2^79) := Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem cap_final_size (hL : 10^24 ≤ L)
    (hl : 2*(2*L)^(2^80) ≤ m) (hu : m ≤ (5*L)^(2^80)) :
    2*((5*L)^(2^72))^128 ≤ m ∧ m ≤ ((5*L)^(2^72))^256 := by
  have h₀ : 5*L ≤ (2*L)^2 := by
    nlinarith only [Nat.mul_le_mul_right L (show 2 ≤ L by omega),Nat.zero_le L]
  have h₁ := Nat.pow_le_pow_left h₀ (2^79)
  rw [← pow_mul,show 2*2^79=2^80 by decide] at h₁
  rw [← pow_mul,← pow_mul,show 2^72*128=2^79 by decide,show 2^72*256=2^80 by decide]
  exact ⟨(Nat.mul_le_mul_left 2 h₁).trans hl,hu⟩

theorem make_oriented (H : DigitRecurrence A C) (hf : Flat A C D)
    (hr : 1 < rank A C D) :
    ∃ L h a t s δ, Valid (D+83) L ∧ h ≤ 5*L ∧
      2*((5*L)^(2^72))^128 ≤ a ∧ a ≤ ((5*L)^(2^72))^256 ∧
      1 ≤ δ ∧ δ ≤ L^4 ∧ Fresh A C (D+2) a t h s (s+δ) := by
  have htop := hf.step (q := D+82) (by omega) (by omega)
  have hr' : 1 < rank A C (D+82+1) := by
    rw [hf.at_rank (by omega) (by omega)]
    exact hr
  obtain ⟨L,h,hv,hh,hstart⟩ := initial_ready H (by omega) htop hr'
  have hL := valid_big hv
  obtain ⟨m,hlo,hhi,hready⟩ := repeat_lifts H hf hv hh hstart (le_refl 79)
  rw [show D+82-79=D+2+1 by omega] at hready
  have hsize := cap_orientation_size hL.1 hlo
  have hrank := hf.step (q := D+2) (by omega) (by omega)
  obtain ⟨a,t,s,δ,ha,ha',hnew,hδ,hδ'⟩ :=
    hready.orient H (by omega) hrank hL.1 (by omega) hh hsize
  obtain ⟨hlast,hupper⟩ := cap_power_growth hL.1 hlo hhi ha ha'
  obtain ⟨hf₁,hf₂⟩ := cap_final_size hL.1 hlast hupper
  exact ⟨L,h,a,t,s,δ,hv,hh,hf₁,hf₂,hδ,hδ',hnew⟩

end A279732

-- DynamicsResult

namespace A279732

variable {A C : ℕ → ℕ} {D L a s δ h : ℕ}

/-- Arithmetic interface: the explicit two-stream clock at the last two lifts. -/
def ClockHyp (A C : ℕ → ℕ) : Prop :=
  ∀ {L p a s δ h : ℕ}, 10^24 ≤ L → 1000 ≤ p → p ≤ L →
    2*((5*L)^(2^72))^128 ≤ a → a ≤ ((5*L)^(2^72))^256 →
    triangle a ≤ s → s ≤ a^2 → 1 ≤ δ → δ ≤ L^4 → h ≤ 5*L →
    ClockData A C L p s δ h

theorem ready_scale_width (hL : 10^24 ≤ L) (ha : 2*((5*L)^(2^72))^128 ≤ a) :
    ((5*L)^(2^72))^64 ≤ idx a ∧ L^46 ≤ idx a ∧ 3 ≤ a := by
  have hi : ((5*L)^(2^72))^64 ≤ idx a := by
    apply le_idx_iff.mpr
    apply (triangle_le_sq _).trans
    rw [← pow_mul,show 64*2=128 by decide]
    omega
  have hl : L^46 ≤ ((5*L)^(2^72))^64 := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left (show L ≤ 5*L by omega) 46).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hm : L ≤ L^46 := by
    simpa using (Nat.pow_le_pow_right (show 0 < L by omega) (by decide : 1 ≤ 46))
  have hp := triangle_idx_le a
  have ht := triangle_index_le (show 0 < idx a by omega)
  exact ⟨hi,hl.trans hi,by omega⟩

theorem finish_pulses (H : DigitRecurrence A C) (hf : Flat A C D)
    (clock : ClockHyp A C) (hd : 1000 ≤ D) (hv : Valid (D+83) L)
    (hh : h ≤ 5*L)
    (ha : 2*((5*L)^(2^72))^128 ≤ a) (ha' : a ≤ ((5*L)^(2^72))^256)
    (hd₁ : 1 ≤ δ) (hd₂ : δ ≤ L^4)
    {t : ℕ} (hpair : Fresh A C (D+2) a t h s (s+δ)) : False := by
  obtain ⟨hL,hp⟩ := valid_big hv
  obtain ⟨hb,hb',hbig⟩ := ready_scale_width hL ha
  have hlo := hpair.lo₁
  have hcap := hpair.cap₁
  have hsa : triangle a ≤ s := by omega
  have hs : s ≤ a^2 := by
    nlinarith only [hcap,triangle_double a,Nat.mul_le_mul_right a hbig]
  obtain ⟨m,x,J,u,v,hx,hx',hu,hv',hl,hgap,hclock,hmerge⟩ :=
    clock (p := D+1) hL (by omega) (by omega) ha ha' hsa hs hd₁ hd₂ hh
  have hw : 2*x ≤ (D+2+1)*idx a := by
    have hm := Nat.mul_le_mul_right (idx a) (show 4 ≤ D+2+1 by omega)
    omega
  obtain ⟨m',hmin,_,he,_,hduo⟩ :=
    hpair.select (u := x) (v := x+δ) (by omega) hw
  have hsame : m'=m := by omega
  subst m'
  have hstep := hf.step (q := D+1) (by omega) (by omega)
  obtain ⟨J₀,t',s₁,s₂,ht,ht',hs₁,hs₂,hfresh⟩ := hduo.pulse H (by omega) hstep
  have hw' : 2*u ≤ (D+1+1)*idx m := by
    have hma : a ≤ m := (triangle_index_le (by omega)).trans hmin
    have hh' := Nat.mul_le_mul (show 2 ≤ D+1+1 by omega) (idx_mono hma)
    omega
  have heq : s₁+v=s₂+u := by omega
  obtain ⟨n,hn,_,hn₁,_,hfinal⟩ := hfresh.select heq hw'
  have htfinal : t'=n+D+J := by
    have he₁ := congrArg (fun y => (D+1)*y) hx
    simp only [Nat.mul_add] at he₁
    rw [show D+1-1=D by omega] at hclock
    omega
  exact hfinal.no_merge H (by omega) (hf.step le_rfl (by omega)) htfinal
    (hl.trans hn) hmerge

theorem flat_singleton (H : DigitRecurrence A C) (hf : Flat A C D)
    (clock : ClockHyp A C) (hd : 1000 ≤ D) : rank A C D = 1 := by
  have hp := rank_pos A C (show 0 < D by omega)
  by_contra hne
  obtain ⟨L,h,a,t,s,δ,hv,hh,ha,ha',hd₁,hd₂,hpair⟩ :=
    make_oriented H hf (by omega)
  exact finish_pulses H hf clock hd hv hh ha ha' hd₁ hd₂ hpair

theorem seed_unbounded (H : DigitRecurrence A C) (clock : ClockHyp A C) (N : ℕ) :
    ∃ d K : ℕ, N < d ∧ (let F := fun x => C x + d*A x
      (∀ x ≤ K, F x + d*(d+1)+1 ≤ K) ∧
      ∀ (h : ℕ) (x : ℕ → ℕ), (∀ i ≤ h, x i < K) →
        (∀ i < h, x (i+1) + F (x i) = K+i) → h ≤ F (x h)) := by
  obtain ⟨q,hq,hflat⟩ := rank_plateau H (show 0 < max 1000 (N+3) by omega)
  have hr := flat_singleton H (D := q) hflat clock (by omega)
  let d := q-2
  have he : q=d+1+1 := by dsimp [d];omega
  rw [he] at hr
  obtain ⟨K,hK⟩ := rank_one_seed H (by omega) hr
  exact ⟨d,K,by omega,seed_leaf H hK⟩

end A279732

-- DigitLists

namespace A279732

def triangles : List ℕ → ℕ
  | [] => 0
  | b :: bs => triangle b + triangles bs

def digitWeight (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: bs => p * b + digitWeight (p + 1) bs

def Fits (R : ℕ) : List ℕ → Prop
  | [] => True
  | b :: bs => triangles bs + R ≤ b ∧ Fits R bs

theorem triangles_append (xs ys : List ℕ) :
    triangles (xs ++ ys) = triangles xs + triangles ys := by
  induction xs with
  | nil => simp [triangles]
  | cons b bs ih => simp [triangles, ih, Nat.add_assoc]

theorem fits_mono {s R : ℕ} (h : s ≤ R) {ds : List ℕ} (H : Fits R ds) :
    Fits s ds := by
  induction ds with
  | nil => trivial
  | cons b bs ih =>
    exact ⟨Nat.le_trans (Nat.add_le_add_left h _) H.1, ih H.2⟩

theorem fits_append {R : ℕ} {xs ys : List ℕ}
    (hx : Fits (triangles ys + R) xs) (hy : Fits R ys) :
    Fits R (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons b bs ih =>
    constructor
    · change triangles (bs ++ ys) + R ≤ b
      rw [triangles_append, Nat.add_assoc]
      exact hx.1
    · exact ih hx.2

theorem cost_digit_list {A C : ℕ → ℕ} (H : DigitRecurrence A C)
    {R s : ℕ} (hs : s ≤ R) {ds : List ℕ} (hd : Fits R ds)
    {p : ℕ} (hp : 0 < p) :
    cost A C p (triangles ds + s) = digitWeight p ds + cost A C (p + ds.length) s := by
  induction ds generalizing p with
  | nil => simp [triangles, digitWeight]
  | cons b bs ih =>
    simp only [triangles, digitWeight, List.length_cons]
    rw [Nat.add_assoc, cost_triangle H hp (Nat.le_trans (Nat.add_le_add_left hs _) hd.1),
      ih hd.2 (by omega : 0 < p + 1)]
    rw [show p + 1 + bs.length = p + (bs.length + 1) by omega, Nat.add_assoc]

end A279732

-- Shift

namespace A279732

def downDigits (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | b :: bs => (b-p) :: downDigits (p+1) bs

def taxLo (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => triangle (p-1) + taxLo (p+1) n

def taxHi (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => triangle p + taxHi (p+1) n

def taxSq (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => p^2 + taxSq (p+1) n

theorem taxes_bounds {p n Q : ℕ} (hq : p+n ≤ Q) :
    taxLo p n ≤ n * Q^2 ∧ taxHi p n ≤ n * Q^2 ∧ taxSq p n ≤ n * Q^2 := by
  induction n generalizing p with
  | zero => simp [taxLo, taxHi, taxSq]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (p := p+1) (by omega)
    have hp := Nat.pow_le_pow_left (show p ≤ Q by omega) 2
    have hl := (triangle_le_sq (p-1)).trans (Nat.pow_le_pow_left (show p-1 ≤ Q by omega) 2)
    have hh := (triangle_le_sq p).trans hp
    rw [taxLo, taxHi, taxSq, Nat.succ_mul]
    omega

theorem triangle_shift {b p : ℕ} (hp : 0 < p) (hb : p ≤ b) :
    triangle b + triangle (p-1) = triangle (b-p) + p*b ∧
    triangle b = triangle (b-p) + p*(b-p) + triangle p ∧
    p*b = p*(b-p) + p^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : p-1+1=p := by omega
  have h₁ := triangle_double (p+k)
  have h₂ := triangle_double k
  have h₃ := triangle_double p
  have h₄ : triangle p = triangle (p-1) + p := by
    simpa only [he] using triangle_succ (p-1)
  rw [Nat.add_sub_cancel_left]
  exact ⟨by nlinarith, by nlinarith, by ring⟩

@[simp] theorem downDigits_length (p : ℕ) (ds : List ℕ) :
    (downDigits p ds).length = ds.length := by
  induction ds generalizing p with
  | nil => rfl
  | cons b bs ih => simp [downDigits, ih]

theorem downDigits_sum_le (p : ℕ) (ds : List ℕ) :
    triangles (downDigits p ds) ≤ triangles ds := by
  induction ds generalizing p with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact Nat.add_le_add (triangle_mono.monotone (Nat.sub_le b p)) (ih _)

theorem downDigits_spec {p K : ℕ} (hp : 0 < p) {ds : List ℕ}
    (hf : Fits (K+p+ds.length) ds) :
    Fits K (downDigits p ds) ∧
    triangles ds + taxLo p ds.length = triangles (downDigits p ds) + digitWeight p ds ∧
    triangles ds = triangles (downDigits p ds) + digitWeight p (downDigits p ds) + taxHi p ds.length ∧
    digitWeight p ds = digitWeight p (downDigits p ds) + taxSq p ds.length := by
  induction ds generalizing p with
  | nil => simp [Fits, downDigits, triangles, digitWeight, taxLo, taxHi, taxSq]
  | cons b bs ih =>
    simp only [List.length_cons, Fits] at hf
    have hf' : Fits (K+(p+1)+bs.length) bs := by
      rw [show K+(p+1)+bs.length = K+p+(bs.length+1) by omega]
      exact hf.2
    obtain ⟨hfit,hlo,hhi,hsq⟩ := ih (by omega : 0 < p+1) hf'
    obtain ⟨a,b',c⟩ := triangle_shift hp (show p ≤ b by omega)
    have hs := downDigits_sum_le (p+1) bs
    simp only [List.length_cons, downDigits, Fits, triangles, digitWeight, taxLo, taxHi, taxSq]
    exact ⟨⟨by omega, hfit⟩, by omega, by omega, by omega⟩

end A279732

-- Inverse

namespace A279732

theorem scale_pow {L i j k : ℕ} (hL : 0 < L) (hk : k ≤ L) (h : i < j) :
    k * L^i ≤ L^j := by
  calc
    k * L^i ≤ L * L^i := Nat.mul_le_mul_right _ hk
    _ = L^(i+1) := by rw [pow_succ, mul_comm]
    _ ≤ L^j := Nat.pow_le_pow_right hL h

theorem sq_pow_bound {L x i : ℕ} (hx : x ≤ L^i) :
    x^2 ≤ L^(i*2) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx 2

theorem mul_pow_bound {L x y i j : ℕ} (hx : x ≤ L^i) (hy : y ≤ L^j) :
    x*y ≤ L^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

variable {A C : ℕ → ℕ}

theorem cost_zero (H : DigitRecurrence A C) (p : ℕ) : cost A C p 0 = 0 := by
  simp [cost, H.a_zero, H.c_zero]

theorem cost_pure (H : DigitRecurrence A C) {j : ℕ} (hj : 0 < j) (c : ℕ) :
    cost A C j (triangle c) = j * c := by
  simpa [cost_zero H] using cost_triangle H hj (Nat.zero_le c)

theorem cost_inverse (H : DigitRecurrence A C) {j Y : ℕ} (hj : 0 < j)
    (hY : 4*j^3 ≤ Y) :
    ∃ c e : ℕ, e < j ∧ triangle e ≤ c ∧
      j*c + (j+1)*e = Y ∧ cost A C j (triangle c + triangle e) = Y := by
  let d := Y / j
  let e := Y % j
  have he : e < j := Nat.mod_lt _ hj
  have hde : j*d + e = Y := Nat.div_add_mod Y j
  have hd : 2*j^2 ≤ d := by
    by_contra! h
    have ht := Nat.mul_le_mul_left j (show d+1 ≤ 2*j^2 by omega)
    nlinarith
  have hj' : j ≤ j^2 := by nlinarith
  have he' := (triangle_le_sq e).trans (Nat.pow_le_pow_left he.le 2)
  have hle : e ≤ d := by omega
  have hm : j * (d - e) + (j+1)*e = Y := by
    rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left j hle
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨d-e,e,he,by omega,hm,?_⟩
  rw [cost_triangle H hj (show triangle e ≤ d-e by omega),
      cost_pure H (by omega : 0 < j+1), hm]

theorem cost_gap (H : DigitRecurrence A C) {L p δ g : ℕ}
    (hL : 10^24 ≤ L) (hp : p ≤ L) (hd : 1 ≤ δ) (hd' : δ ≤ L^4)
    (hg : 4*(p+12)^3 ≤ g) (hg' : g ≤ L^46) :
    ∃ z : ℕ, z+δ ≤ L^200 ∧
      cost A C (p+11) z = cost A C (p+11) (z+δ) + g := by
  let j := p+11
  have hj : 0 < j := by unfold j; omega
  have hj' : j+1 = p+12 := by unfold j; omega
  have hY : 4*(j+1)^3 ≤ g+j := by rw [hj']; omega
  obtain ⟨c,e,he,hc,hce,hG⟩ := cost_inverse H (by omega : 0 < j+1) hY
  let w := triangle c + triangle e
  let b := w+(δ-1)
  have hb : w ≤ b := Nat.le_add_right _ _
  have hbd : b+1 = w+δ := by unfold b; omega
  have ht : triangle b + w + δ = triangle (b+1) := by rw [triangle_succ, hbd]; omega
  refine ⟨triangle b + w, ?_, ?_⟩
  · have hL' : 0 < L := by omega
    have hjL : j+1 ≤ 2*L := by omega
    have hLp : L^1 = L := pow_one L
    have hjb : j+1 ≤ L^46 := by
      have := scale_pow (i := 1) (j := 46) (k := 2) hL' (by omega) (by decide)
      omega
    have hYb : g+j ≤ L^47 := by
      have := scale_pow (i := 46) (j := 47) (k := 2) hL' (by omega) (by decide)
      omega
    have hcb : c ≤ L^47 := by
      have : c ≤ (j+1)*c := by nlinarith
      omega
    have heb : e ≤ L^47 := by
      have := Nat.pow_le_pow_right hL' (by decide : 46 ≤ 47)
      omega
    have hwc : triangle c ≤ L^94 := (triangle_le_sq c).trans (sq_pow_bound hcb)
    have hwe : triangle e ≤ L^94 := (triangle_le_sq e).trans (sq_pow_bound heb)
    have hwb : w + δ ≤ L^100 := by
      have := scale_pow (i := 94) (j := 100) (k := 3) hL' (by omega) (by decide)
      have := Nat.pow_le_pow_right hL' (by decide : 4 ≤ 94)
      unfold w
      omega
    rw [ht, hbd]
    exact (triangle_le_sq _).trans (sq_pow_bound hwb)
  · change cost A C j (triangle b + w) = cost A C j (triangle b + w + δ) + g
    rw [ht, cost_pure H hj, cost_triangle H hj hb]
    change cost A C (j+1) w = g+j at hG
    rw [hG]
    ring

end A279732

-- DelayRadius

namespace A279732

variable {A C : ℕ → ℕ}

theorem small_tax {L p r h : ℕ} (hL : 10^24 ≤ L)
    (hp : p ≤ L) (hr : r ≤ 14) (hh : h ≤ 5*L) :
    1000 * (taxLo p r + triangle (p+r-1) + h + 1) ≤ L^20 ∧
    1000 * (taxHi p r + triangle (p+r) + h + 1) ≤ L^20 ∧
    taxSq p r ≤ 56*L^2 := by
  have hq : p+r ≤ 2*L := by omega
  obtain ⟨a,b,c⟩ := taxes_bounds hq
  have hd := Nat.mul_le_mul_right ((2*L)^2) hr
  have hd' := (triangle_le_sq (p+r)).trans (Nat.pow_le_pow_left hq 2)
  have hd'' := triangle_mono.monotone (Nat.sub_le (p+r) 1)
  have hbig := scale_pow (i := 2) (j := 20) (k := 70000) (by omega : 0 < L)
    (by omega) (by decide)
  have hp2 : L ≤ L^2 := by nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem small_tail_cost (H : DigitRecurrence A C) {L p r x : ℕ}
    (hL : 10^24 ≤ L) (hp : p ≤ L) (hr : r ≤ 14) (hx : x ≤ L^20) :
    1000 * cost A C (p+r+1) x ≤ L^20 := by
  have hu : idx x ≤ 2*L^10 := by
    by_contra! h
    have ht := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    nlinarith [idx_sq x]
  have hb := (cost_idx_bounds H (by omega : 0 < p+r+1) x).2
  have hm := Nat.mul_le_mul (show 4*(p+r+1) ≤ 4*(3*L) by omega) hu
  have hbig := scale_pow (i := 11) (j := 20) (k := 24000) (by omega : 0 < L)
    (by omega) (by decide)
  nlinarith

/-- Index zero is the remainder under the first pulse, denoted w₁ in the argument. -/
def delayTail (A C : ℕ → ℕ) (p r w : ℕ) : ℕ → ℕ
  | 0 => w
  | i+1 =>
    if i = 0 then w+1 - (taxLo p r + triangle (p+r-1) + cost A C (p+r+1) w)
    else w+(i+1)+taxHi p r+triangle (p+r) - cost A C (p+r+1) (delayTail A C p r w i)

theorem delayTail_spec (H : DigitRecurrence A C) {L p r h : ℕ}
    (hL : 10^24 ≤ L) (hp : p ≤ L) (hr : r ≤ 14) (hh : h ≤ 5*L) :
    let l := L^20
    let w := l/2
    let f := delayTail A C p r w
    (∀ i ≤ h, 49*l ≤ 100*f i ∧ 100*f i ≤ 51*l) ∧
    f 1 + taxLo p r + triangle (p+r-1) + cost A C (p+r+1) w = w+1 ∧
    ∀ i, 0 < i → i < h →
      f (i+1) + cost A C (p+r+1) (f i) = w+(i+1)+taxHi p r+triangle (p+r) := by
  let l := L^20
  let w := l/2
  let f := delayTail A C p r w
  have hl : 10000 ≤ l := by
    have := Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 1 ≤ 20)
    rw [pow_one] at this
    exact le_trans (by omega) this
  have hw : w = l/2 := rfl
  obtain ⟨hlo,hhi,_⟩ := small_tax hL hp hr hh
  have hcw := small_tail_cost H hL hp hr (show w ≤ L^20 from Nat.div_le_self _ _)
  change 1000 * (taxLo p r + triangle (p+r-1) + h + 1) ≤ l at hlo
  change 1000 * (taxHi p r + triangle (p+r) + h + 1) ≤ l at hhi
  change 1000 * cost A C (p+r+1) w ≤ l at hcw
  have h1 : f 1 + taxLo p r + triangle (p+r-1) + cost A C (p+r+1) w = w+1 := by
    have hdef : f 1 = w+1 - (taxLo p r + triangle (p+r-1) + cost A C (p+r+1) w) := by
      simp [f, delayTail]
    omega
  have hstep (i : ℕ) (hi : 0 < i) (hit : i < h) (hprev : f i ≤ l) :
      f (i+1) + cost A C (p+r+1) (f i) = w+(i+1)+taxHi p r+triangle (p+r) ∧
      49*l ≤ 100*f (i+1) ∧ 100*f (i+1) ≤ 51*l := by
    have hc := small_tail_cost H hL hp hr hprev
    change 1000 * cost A C (p+r+1) (f i) ≤ l at hc
    have hdef : f (i+1) = w+(i+1)+taxHi p r+triangle (p+r) - cost A C (p+r+1) (f i) := by
      unfold f
      rw [delayTail, if_neg (by omega)]
    omega
  have hall : ∀ i ≤ h, 49*l ≤ 100*f i ∧ 100*f i ≤ 51*l := by
    intro i hi
    induction i with
    | zero =>
      have h0 : f 0 = w := rfl
      omega
    | succ i ih =>
      obtain rfl | hi' := Nat.eq_zero_or_pos i
      · change 49*l ≤ 100*f 1 ∧ 100*f 1 ≤ 51*l
        omega
      · have := ih (by omega)
        exact (hstep i hi' (by omega) (by omega)).2
  refine ⟨hall,h1,?_⟩
  intro i hi hit
  have := hall i (by omega)
  exact (hstep i hi hit (by omega)).1

end A279732

-- DelayInverse

namespace A279732

variable {A C : ℕ → ℕ}

private theorem middle_digit {L x : ℕ} (hL : 10^24 ≤ L)
    (hx : 49*L^20 ≤ 100*x) (hx' : 100*x ≤ 51*L^20) :
    L^10 ≤ 2*idx x ∧ 5*(idx x + 8*idx (remDigit x)) ≤ 6*L^10 := by
  have hL' : 0 < L := by omega
  have hg : 1000 ≤ L^10 := by
    have := Nat.pow_le_pow_right hL' (by decide : 1 ≤ 10)
    rw [pow_one] at this
    omega
  have hu : 10*idx x ≤ 11*L^10 := by
    by_contra! h
    have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    nlinarith [idx_sq x]
  have hr : idx (remDigit x) ≤ 2*L^5 := by
    by_contra! h
    have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    nlinarith [idx_sq (remDigit x), remDigit_le x]
  constructor
  · by_contra! h
    have ht := (lt_triangle_idx_succ x).le.trans (triangle_le_sq _)
    have hh := Nat.pow_le_pow_left (show 2*idx x+2 ≤ L^10+1 by omega) 2
    nlinarith
  · have := scale_pow hL' (by omega : 160 ≤ L) (by decide : 5 < 10)
    omega

private theorem near_inverse_size {L c e q : ℕ} (hL : 10^24 ≤ L)
    (hc : 5*c ≤ 6*L^10) (he : e ≤ 3*L) (hq : q ≤ 2*L) :
    triangle c + triangle e + q ≤ L^20 := by
  have hL' : 0 < L := by omega
  have h1 := Nat.pow_le_pow_right hL' (by decide : 1 ≤ 10)
  rw [pow_one] at h1
  have h2 := Nat.pow_le_pow_right hL' (by decide : 2 ≤ 10)
  have h3 := scale_pow hL' (by omega : 1000 ≤ L) (by decide : 10 < 20)
  have h4 := Nat.pow_le_pow_left hc 2
  have h5 := Nat.pow_le_pow_left he 2
  nlinarith [triangle_double c, triangle_double e]

theorem delayed_adjust (H : DigitRecurrence A C) {L x q U : ℕ}
    (hL : 10^24 ≤ L) (hq : q ≤ 2*L) (hU : U ≤ 56*L^2)
    (hx : 49*L^20 ≤ 100*x) (hx' : 100*x ≤ 51*L^20) :
    ∃ Z : ℕ, Z + q ≤ L^20 ∧
      cost A C (q+1) Z + U = cost A C (q+1) x := by
  obtain ⟨hl,hu⟩ := middle_digit hL hx hx'
  have hj : 0 < q+1 := by omega
  have hj' : q+1 ≤ 3*L := by omega
  have hb : 4*(q+1)^3 + U ≤ cost A C (q+1) x := by
    have h3 := Nat.pow_le_pow_left hj' 3
    have h2 := Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 3)
    have hg := scale_pow (by omega : 0 < L) (by omega : 400 ≤ L) (by decide : 3 < 10)
    have ha := (cost_idx_bounds H hj x).1
    nlinarith
  let Y := cost A C (q+1) x - U
  have hY : 4*(q+1)^3 ≤ Y := by unfold Y; omega
  obtain ⟨c,e,he,_,hce,hg⟩ := cost_inverse H hj hY
  have hxg := cost_triangle H hj (remDigit_le x)
  rw [← idx_decompose x] at hxg
  have hs := (cost_idx_bounds H (by omega : 0 < q+1+1) (remDigit x)).2
  have hc : c ≤ idx x + 8*idx (remDigit x) := by
    apply Nat.le_of_mul_le_mul_left _ hj
    have hy : Y ≤ cost A C (q+1) x := Nat.sub_le _ _
    have hmul := Nat.mul_le_mul_right (idx (remDigit x))
      (show 4*(q+1+1) ≤ 8*(q+1) by omega)
    nlinarith
  refine ⟨triangle c + triangle e, near_inverse_size hL (by omega) (by omega) hq, ?_⟩
  unfold Y at hg
  omega

private theorem large_inverse (H : DigitRecurrence A C) {L p h Y : ℕ}
    (hL : 10^24 ≤ L) (hp : 1 ≤ p) (hp' : p ≤ L) (hh : h ≤ 5*L)
    (hY : L^20 ≤ Y) (hY' : Y ≤ L^22) :
    ∃ v : ℕ, h+4*(p+12)^3 ≤ v ∧ v ≤ L^46 ∧ cost A C p v = Y := by
  have hl : 0 < L := by omega
  have h3 := Nat.pow_le_pow_left (show p+12 ≤ 2*L by omega) 3
  have h4 := scale_pow hl (by omega : 1000 ≤ L) (by decide : 4 < 20)
  have h13 := Nat.pow_le_pow_right hl (by decide : 1 ≤ 3)
  rw [pow_one] at h13
  have htarget : h + 4*(p+12)^3 ≤ 37*L^3 := by nlinarith
  have hh4 : 4*p^3 ≤ Y := by
    have h3' := Nat.pow_le_pow_left hp' 3
    have := Nat.pow_le_pow_right hl (by decide : 3 ≤ 4)
    omega
  obtain ⟨c,e,he,_,hce,hg⟩ := cost_inverse H hp hh4
  have hcl : h+4*(p+12)^3 ≤ c := by
    by_contra! hc
    have hc' : c ≤ 37*L^3 := by omega
    have hpc := Nat.mul_le_mul hp' hc'
    have hpe := Nat.mul_le_mul (show p+1 ≤ 2*L by omega) (show e ≤ L by omega)
    have := Nat.pow_le_pow_right hl (by decide : 2 ≤ 4)
    have hpos : 0 < L^4 := by positivity
    nlinarith
  have hcu : c ≤ L^22 := by
    have := Nat.mul_le_mul_right c hp
    rw [one_mul] at this
    omega
  have heu : e ≤ L^22 := by
    have := Nat.pow_le_pow_right hl (by decide : 1 ≤ 22)
    rw [pow_one] at this
    omega
  have hcT : triangle c ≤ L^44 := (triangle_le_sq _).trans (sq_pow_bound hcu)
  have heT : triangle e ≤ L^44 := (triangle_le_sq _).trans (sq_pow_bound heu)
  have hg' := scale_pow hl (by omega : 2 ≤ L) (by decide : 44 < 46)
  have hcpos : 0 < c := by
    have : 0 < (p+12)^3 := by positivity
    omega
  have htc := triangle_index_le hcpos
  exact ⟨triangle c + triangle e, by omega, by omega, hg⟩

theorem delayed_inverse (H : DigitRecurrence A C) {L p q h Z : ℕ}
    (hL : 10^24 ≤ L) (hp : 1000 ≤ p) (hp' : p ≤ L)
    (hq : p ≤ q) (hq' : q ≤ 2*L) (hh : h ≤ 5*L) (hZ : Z + q ≤ L^20) :
    ∃ v : ℕ, h+4*(p+12)^3 ≤ v ∧ v ≤ L^46 ∧
      cost A C p v + (triangle (L^20-q)+Z) = triangle (L^20) + L^20/2 + h := by
  have hl : 0 < L := by omega
  have hT := (triangle_shift (by omega : 0 < q) (show q ≤ L^20 by omega)).1
  have htq : triangle (q-1) ≤ L^20 := by
    have ha := (triangle_le_sq (q-1)).trans (Nat.pow_le_pow_left (show q-1 ≤ 2*L by omega) 2)
    have hb := scale_pow hl (by omega : 4 ≤ L) (by decide : 2 < 20)
    nlinarith
  have hmul := Nat.mul_le_mul_right (L^20) (show 4 ≤ q by omega)
  let Y := triangle (L^20) + L^20/2 + h - (triangle (L^20-q)+Z)
  have hY : L^20 ≤ Y := by unfold Y; omega
  have hY' : Y ≤ L^22 := by
    have hs := scale_pow hl (by omega : 5 ≤ L) (by decide : 1 < 20)
    rw [pow_one] at hs
    have ht := scale_pow hl (by omega : 4 ≤ L) (by decide : 21 < 22)
    have hu := Nat.pow_le_pow_right hl (by decide : 20 ≤ 21)
    have hv : q*L^20 ≤ 2*L^21 := by nlinarith [Nat.mul_le_mul_right (L^20) hq']
    unfold Y
    omega
  obtain ⟨v,hv,hv',hg⟩ := large_inverse H hL (by omega : 1 ≤ p) hp' hh hY hY'
  refine ⟨v,hv,hv',?_⟩
  unfold Y at hg
  omega

end A279732

-- DelayProof

namespace A279732

variable {A C : ℕ → ℕ}

private theorem tail_cost (H : DigitRecurrence A C) {p q K b y : ℕ} {ds : List ℕ}
    (hp : 0 < p) (hq : p+ds.length=q) (hfit : Fits K ds)
    (hy : y ≤ b) (hb : triangle b + y ≤ K) :
    cost A C p (triangles ds + (triangle b + y)) =
      digitWeight p ds + (q*b + cost A C (q+1) y) := by
  rw [cost_digit_list H hb hfit hp, hq, cost_triangle H (by omega : 0 < q) hy]

theorem merge_by_tails (H : DigitRecurrence A C)
    {p q h r l w Z v : ℕ} {f : ℕ → ℕ} {ds : List ℕ}
    (hp : 0 < p) (hq : p+r=q) (hh : 0 < h) (hw : w ≤ l)
    (hds : ds.length=r) (hfit : Fits (triangle l + w + p + r) ds)
    (hf : ∀ i ≤ h, f i + q ≤ l)
    (hf1 : f 1 + taxLo p r + triangle (q-1) + cost A C (q+1) w = w+1)
    (hfs : ∀ i, 0 < i → i < h →
      f (i+1) + cost A C (q+1) (f i) = w+(i+1)+taxHi p r+triangle q)
    (hZ : Z+q ≤ l) (hZe : cost A C (q+1) Z + taxSq p r = cost A C (q+1) (f h))
    (hv : cost A C p v + (triangle (l-q)+Z) = triangle l+w+h) :
    Merge A C p h (triangles ds + (triangle l+w)) 0 v := by
  subst r
  obtain ⟨hdown,hlo,hhi,hsq⟩ := downDigits_spec hp hfit
  obtain ⟨htlo,hthi,_⟩ := triangle_shift (by omega : 0 < q) (by omega : q ≤ l)
  have hfit' : Fits (triangle l+w) ds := fits_mono (by omega) hfit
  have htail (z : ℕ) (hz : z+q ≤ l) : triangle (l-q)+z ≤ triangle l+w := by
    have hm := triangle_mono.monotone (show l-q+1 ≤ l by omega)
    rw [triangle_succ] at hm
    omega
  have hJ := tail_cost H hp hq hfit' hw (Nat.le_refl _)
  let D := downDigits p ds
  let a : ℕ → ℕ := fun
    | 0 => 0
    | 1 => triangles ds + (triangle l+w)
    | i+2 => triangles D + (triangle (l-q)+f (i+1))
  have ha (i : ℕ) (hi : 0 < i) :
      a (i+1) = triangles D + (triangle (l-q)+f i) := by
    cases i with
    | zero => omega
    | succ i => rfl
  have hc (i : ℕ) (hi : 0 < i) (hi' : i ≤ h) :
      cost A C p (a (i+1)) =
        digitWeight p D + (q*(l-q) + cost A C (q+1) (f i)) := by
    have hfi := hf i hi'
    rw [ha i hi]
    exact tail_cost H hp (by rw [downDigits_length]; exact hq) hdown
      (by omega) (htail _ hfi)
  have hu (i : ℕ) (hi : i ≤ h) : a (i+1) ≤ triangles ds + (triangle l+w) := by
    obtain rfl | hip := Nat.eq_zero_or_pos i
    · exact le_rfl
    rw [ha i hip]
    exact Nat.add_le_add (downDigits_sum_le p ds) (htail _ (hf i hi))
  refine ⟨a, triangles ds + (triangle (l-q)+Z), rfl, by omega, ?_, ?_⟩
  · rw [hc h hh le_rfl, tail_cost H hp hq hfit' (show Z ≤ l-q by omega) (htail _ hZ)]
    unfold D
    omega
  · intro i hi
    refine ⟨?_, hu i hi⟩
    cases i with
    | zero =>
      change triangles ds + (triangle l+w) + cost A C p 0 = _
      rw [cost_zero H]
    | succ i =>
      rw [ha (i+1) (by omega)]
      cases i with
      | zero =>
        have ha1 : a (0+1) = triangles ds + (triangle l+w) := rfl
        rw [ha1, hJ]
        simp only [Nat.zero_add]
        unfold D
        omega
      | succ i =>
        rw [hc (i+1) (by omega) (by omega)]
        have := hfs (i+1) (by omega) (by omega)
        unfold D
        omega

end A279732

-- Delayed

namespace A279732

variable {A C : ℕ → ℕ}

theorem simultaneous_merge (H : DigitRecurrence A C) {p f J : ℕ} (hp : 0 < p)
    (hf : 6 ≤ f) (hJ : p*f + 3*(p+1) ≤ J) :
    Merge A C p 0 J (triangle f + 6) (triangle (f+1) + 2) := by
  have h6 : cost A C (p+1) 6 = (p+1)*3 := cost_pure H (by omega) 3
  have h2 : cost A C (p+1) 2 = (p+1)*1 + (p+1+1)*1 := by
    change cost A C (p+1) (triangle 1 + triangle 1) = _
    rw [cost_triangle H (by omega) (by decide : triangle 1 ≤ 1), cost_pure H (by omega)]
  have hu : cost A C p (triangle f + 6) = p*f + 3*(p+1) := by
    rw [cost_triangle H hp hf,h6]
    ring
  have hv : cost A C p (triangle (f+1) + 2) = p*f + 3*(p+1) := by
    rw [cost_triangle H hp (by omega : 2 ≤ f+1),h2]
    ring
  let b := J - (p*f + 3*(p+1))
  let a : ℕ → ℕ := fun i => if i = 0 then triangle f + 6 else b
  have hb : b + (p*f + 3*(p+1)) = J := Nat.sub_add_cancel hJ
  refine ⟨a,b,rfl,by rw [hv,hb,Nat.add_zero],rfl,?_⟩
  intro i hi
  have : i=0 := by omega
  subst i
  change b + cost A C p (triangle f + 6) = J+0 ∧ b ≤ J
  omega

theorem prescribed_delay (H : DigitRecurrence A C) {L p h r : ℕ}
    (hL : 10^24 ≤ L) (hp : 1000 ≤ p) (hp' : p ≤ L)
    (hh : h ≤ 5*L) (_hr : 10 ≤ r) (hr' : r ≤ 14) :
    ∃ u v K g : ℕ, u ≤ L^46 ∧ v ≤ L^46 ∧ K ≤ L^46 ∧
      4*(p+12)^3 ≤ g ∧ g ≤ L^46 ∧ v = u+h+g ∧
      ∀ ds : List ℕ, ds.length = r → Fits (K+p+r) ds →
        Merge A C p h (triangles ds + K) u v := by
  have hl : 0 < L := by omega
  have hpl : 0 < p := by omega
  have hl1 : 10 * L ≤ L^20 := by
    simpa only [pow_one] using scale_pow hl (by omega : 10 ≤ L) (by decide : 1 < 20)
  have hK : triangle (L^20) + L^20/2 ≤ L^46 := by
    have ht : triangle (L^20) ≤ L^40 := (triangle_le_sq _).trans (sq_pow_bound (le_refl _))
    have hh' := Nat.pow_le_pow_right hl (by decide : 20 ≤ 40)
    have := scale_pow hl (by omega : 2 ≤ L) (by decide : 40 < 46)
    omega
  obtain rfl | hh0 := Nat.eq_zero_or_pos h
  · let f := L^8
    have hfl : L ≤ f := by
      simpa only [pow_one] using Nat.pow_le_pow_right hl (by decide : 1 ≤ 8)
    have hg : 4*(p+12)^3 ≤ f-3 := by
      have h3 := Nat.pow_le_pow_left (show p+12 ≤ 2*L by omega) 3
      have hs := scale_pow hl (by omega : 40 ≤ L) (by decide : 3 < 8)
      have h3p : 0 < L^3 := by positivity
      have h4 : 4*(p+12)^3 ≤ 32*L^3 := by nlinarith
      unfold f
      omega
    have huv : triangle (f+1)+2 = triangle f+6+0+(f-3) := by rw [triangle_succ]; omega
    have hv : triangle (f+1) + 2 ≤ L^46 := by
      have ht : triangle f ≤ L^16 := (triangle_le_sq _).trans (sq_pow_bound (le_refl _))
      have hf : f ≤ L^16 := Nat.pow_le_pow_right hl (by decide : 8 ≤ 16)
      have hs := scale_pow hl (by omega : 4 ≤ L) (by decide : 16 < 46)
      omega
    have hJ : p*f + 3*(p+1) ≤ triangle (L^20) := by
      have hft : p*f ≤ L^9 := by
        have hh' : p ≤ L^1 := by simpa using hp'
        exact mul_pow_bound hh' (show f ≤ L^8 by rfl)
      have h9 := Nat.pow_le_pow_right hl (by decide : 1 ≤ 9)
      rw [pow_one] at h9
      have hs := scale_pow hl (by omega : 8 ≤ L) (by decide : 9 < 20)
      have ht := triangle_index_le (show 0 < L^20 by positivity)
      omega
    refine ⟨triangle f+6, triangle (f+1)+2, _, f-3, by omega, hv, hK, hg, by omega, huv, ?_⟩
    intro ds _ _
    exact simultaneous_merge H hpl (by omega) (by omega)
  · let f := delayTail A C p r (L^20/2)
    obtain ⟨hmid,hf1,hstep⟩ := delayTail_spec H hL hp' hr' hh
    have hq : p+r ≤ 2*L := by omega
    have htax := (small_tax hL hp' hr' hh).2.2
    obtain ⟨Z,hZ,hZeq⟩ := delayed_adjust H hL hq htax (hmid h le_rfl).1 (hmid h le_rfl).2
    obtain ⟨v,hv,hv',hveq⟩ := delayed_inverse H hL hp hp' (by omega : p ≤ p+r) hq hh hZ
    have hf : ∀ i ≤ h, f i + (p+r) ≤ L^20 := by
      intro i hi
      have hu : 100*f i ≤ 51*L^20 := (hmid i hi).2
      omega
    refine ⟨0,v,_,v-h,Nat.zero_le _,hv',hK,by omega,by omega,by omega,?_⟩
    intro ds hlen hfit
    exact merge_by_tails H hpl rfl hh0 (Nat.div_le_self _ _) hlen hfit hf hf1 hstep hZ hZeq hveq

end A279732

-- Peel

namespace A279732

private theorem peel_margin {S p T Δ X : ℕ}
    (hs : 512 * (p+1) ≤ S) (ht : S * X ≤ T) (hδ : T ≤ 256 * (p+1) * Δ) :
    2 * X ≤ Δ := by
  have h : 256*(p+1) * (2*X) ≤ 256*(p+1) * Δ := by
    calc
      _ = 512 * (p+1) * X := by ring
      _ ≤ S * X := Nat.mul_le_mul_right X hs
      _ ≤ T := ht
      _ ≤ _ := hδ
  exact Nat.le_of_mul_le_mul_left h (by positivity)

/-- Peel one triangle, keeping enough extra space if the largest possible
triangle would have left a remainder too small for the next stage. -/
private theorem peel_one {S p N e : ℕ} (hs : 512 * (p+1) ≤ S)
    (hn : S^64 < N) (he : 8 ≤ e) (he' : e ≤ 11) :
    ∃ d R : ℕ, N = triangle d + R ∧ S^e ≤ R ∧ R^2 ≤ 8*N ∧
      ∀ T Δ : ℕ, (T = R ∨ S^(e+1) ≤ T) → T ≤ 256*(p+1)*Δ →
        R + p + 16 ≤ d + Δ := by
  obtain ⟨b,f,hf,hN⟩ := triangle_decompose N
  have hsp : 0 < S := by omega
  have hb : S^32 ≤ b := by
    by_contra! h
    have hlt : N < triangle (b+1) := by rw [triangle_succ]; omega
    have := triangle_mono.monotone (show b+1 ≤ S^32 by omega)
    have hu : triangle (S^32) ≤ S^64 := by
      rw [show S^64 = (S^32)^2 by rw [← pow_mul]]
      exact triangle_le_sq _
    omega
  have hbe : S^(e+1) ≤ b :=
    (Nat.pow_le_pow_right hsp (show e+1 ≤ 32 by omega)).trans hb
  have hs1 : S ≤ S^e := by
    simpa using Nat.pow_le_pow_right hsp (show 1 ≤ e by omega)
  have hs2 : S^2 ≤ S^e := Nat.pow_le_pow_right hsp (by omega)
  have hbt := triangle_double b
  by_cases hsmall : S^e ≤ f
  · refine ⟨b,f,hN,hsmall,?_,?_⟩
    · nlinarith [Nat.pow_le_pow_left hf 2]
    · intro T Δ ht hδ
      have htt : S^e ≤ T := by
        rcases ht with rfl | h
        · exact hsmall
        · exact (Nat.pow_le_pow_right hsp (show e ≤ e+1 by omega)).trans h
      have hm : S * (p+16) ≤ T := by
        calc
          _ ≤ S * S := Nat.mul_le_mul_left S (by omega)
          _ = S^2 := (pow_two S).symm
          _ ≤ _ := hs2.trans htt
      have := peel_margin hs hm hδ
      omega
  · have hbp : 0 < b := by
      have : 0 < S^32 := by positivity
      omega
    have ht : triangle b = triangle (b-1) + b := by
      simpa only [show b - 1 + 1 = b by omega] using triangle_succ (b-1)
    have hbe' : S^e ≤ b := (Nat.pow_le_pow_right hsp (show e ≤ 32 by omega)).trans hb
    refine ⟨b-1, b+f, by omega, by omega, ?_, ?_⟩
    · nlinarith [Nat.pow_le_pow_left (show b+f ≤ 2*b by omega) 2]
    · intro T Δ hT hδ
      have htt : S * S^e ≤ T := by
        rw [mul_comm, ← pow_succ]
        omega
      have := peel_margin hs htt hδ
      omega

private theorem peel_aux {S p N n : ℕ} (hs : 512 * (p+1) ≤ S)
    (hn : n ≤ 4) (hlo : S^64 < N) (hhi : N ≤ S^(60*2^n+4)) :
    ∃ α : List ℕ, ∃ R : ℕ, α.length ≤ n ∧ N = triangles α + R ∧
      S^(12-n) ≤ R ∧ R ≤ S^64 ∧
      ∀ Δ W : ℕ, R = W + Δ → R ≤ 256*(p+1)*Δ → Fits (W+p+16) α := by
  have hsp : 0 < S := by omega
  induction n generalizing N with
  | zero =>
    change N ≤ S^64 at hhi
    omega
  | succ n ih =>
    let e := 12-(n+1)
    have he : 8 ≤ e := by unfold e; omega
    have he' : e ≤ 11 := by unfold e; omega
    obtain ⟨b,R,hN,hR,hR',hm⟩ := peel_one hs hlo he he'
    by_cases ht : R ≤ S^64
    · refine ⟨[b],R,by simp,by simpa [triangles] using hN,hR,ht,?_⟩
      intro Δ W hw hδ
      have := hm R Δ (Or.inl rfl) hδ
      simp only [Fits, triangles]
      exact ⟨by omega,trivial⟩
    · have hpow : R^2 ≤ (S^(60*2^n+4))^2 := by
        have h4 : 8 ≤ S^4 := by
          have : 8^4 ≤ S^4 := Nat.pow_le_pow_left (by omega) _
          omega
        calc
          _ ≤ 8*N := hR'
          _ ≤ S^4 * S^(60*2^(n+1)+4) := Nat.mul_le_mul h4 hhi
          _ = _ := by
            rw [← pow_add, ← pow_mul]
            congr 1
            rw [pow_succ]
            omega
      have hh : R ≤ S^(60*2^n+4) := by
        by_contra! h
        exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge hpow
      obtain ⟨α,T,hα,hT,hlo',hhi',hfit⟩ := ih (by omega) (by omega : S^64 < R) hh
      have heq : 12-n = e+1 := by unfold e; omega
      rw [heq] at hlo'
      have hle := Nat.pow_le_pow_right hsp (show e ≤ e+1 by omega)
      refine ⟨b::α, T, by simp; omega, ?_, hle.trans hlo', hhi', ?_⟩
      · simp only [triangles]
        omega
      · intro Δ W hw hδ
        have := hm T Δ (Or.inr hlo') hδ
        exact ⟨by omega, hfit Δ W hw hδ⟩

theorem peel_prefix {S p N : ℕ} (hs : 512 * (p+1) ≤ S)
    (hlo : S^64 < N) (hhi : N ≤ S^640) :
    ∃ α : List ℕ, ∃ R : ℕ, α.length ≤ 4 ∧ N = triangles α + R ∧
      S^8 ≤ R ∧ R ≤ S^64 ∧
      ∀ Δ W : ℕ, R = W + Δ → R ≤ 256*(p+1)*Δ → Fits (W+p+16) α := by
  exact peel_aux hs (Nat.le_refl 4) hlo
    (hhi.trans (Nat.pow_le_pow_right (lt_of_lt_of_le (by positivity) hs) (by decide)))

end A279732

-- Quadratic

namespace A279732

def quadVal (D : ℕ) (E : ℤ) (C x : ℕ) : ℤ :=
  (D:ℤ) * (x:ℤ)^2 + E * x + C

private theorem quad_large {D H C x : ℕ} {E : ℤ}
    (hD : 1 ≤ D) (hE : -(H:ℤ) ≤ E) (hx : H+1 ≤ x) :
    (x:ℤ) ≤ quadVal D E C x := by
  have h1 : (1:ℤ) ≤ D := by omega
  have hx' : (H:ℤ)+1 ≤ x := by omega
  have ha := mul_le_mul_of_nonneg_right h1 (sq_nonneg (x:ℤ))
  have hb := mul_le_mul_of_nonneg_right hE (Int.natCast_nonneg x)
  have hc := mul_le_mul_of_nonneg_right hx' (Int.natCast_nonneg x)
  unfold quadVal
  linarith only [ha,hb,hc,Int.natCast_nonneg C]

private theorem quad_small {D H C x n : ℕ} {E : ℤ}
    (hH : 1000 ≤ H) (hn : 40 ≤ n) (hD : D ≤ H) (hE : E ≤ (H:ℤ)) (hC : C ≤ H)
    (hx : x ≤ 6*H^n) : quadVal D E C x ≤ ((H^(4*n):ℕ):ℤ) := by
  have hpos : 0 < H := by omega
  have hh : 0 < H^n := by positivity
  have ht : 43 * H * (H^n)^2 ≤ H^(4*n) := by
    calc
      _ = 43 * H^(n*2+1) := by rw [pow_succ H (n*2),pow_mul]; ring
      _ ≤ _ := scale_pow hpos (by omega) (by omega)
  have hu : D*x^2 + H*x+C ≤ 43 * H * (H^n)^2 := by
    have h1 := Nat.mul_le_mul hD (Nat.pow_le_pow_left hx 2)
    have h2 := Nat.mul_le_mul_left H hx
    have h3 := Nat.mul_le_mul_left H (show H^n ≤ (H^n)^2 by nlinarith)
    have h4 := Nat.mul_le_mul_left H (show 1 ≤ (H^n)^2 by nlinarith)
    nlinarith only [h1,h2,h3,h4,hC]
  have hu' : (D:ℤ)*(x:ℤ)^2 + (H:ℤ)*x + C ≤ ((H^(4*n):ℕ):ℤ) := by
    exact_mod_cast hu.trans ht
  have he := mul_le_mul_of_nonneg_right hE (Int.natCast_nonneg x)
  unfold quadVal
  linarith only [he,hu']

private theorem quad_bracket {D H C X h : ℕ} {E : ℤ}
    (hH : 1000 ≤ H) (hD : 1 ≤ D) (hC : C ≤ H)
    (hE : -(H:ℤ) ≤ E) (hE' : E ≤ (H:ℤ)) (hh : 4*H ≤ h)
    (hlo : quadVal D E C (h+1) ≤ X) (hhi : (X:ℤ) < quadVal D E C (h+2)) :
    D*h^2 ≤ 4*X ∧ X ≤ 4*D*h^2 ∧
    ((D:ℤ)*h ≤ 4*((X:ℤ)-quadVal D E C h)) ∧
    ((X:ℤ)-quadVal D E C h ≤ 8*(D:ℤ)*h) := by
  have hh' : 4*(H:ℤ) ≤ h := by omega
  have h4 : (4:ℤ) ≤ h := by omega
  have h1 : (1:ℤ) ≤ D := by omega
  have hC' : (C:ℤ) ≤ H := by omega
  have hn := Int.natCast_nonneg h
  have hd := Int.natCast_nonneg D
  have he1 := mul_le_mul_of_nonneg_right hE hn
  have he2 := mul_le_mul_of_nonneg_right hE' hn
  have a : 4*(H:ℤ)*h ≤ D*(h:ℤ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hh' hn,
      mul_le_mul_of_nonneg_right h1 (sq_nonneg (h:ℤ))]
  have b : 4*(D:ℤ)*h ≤ D*(h:ℤ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left h4 (mul_nonneg hd hn)]
  have c : 4*(D:ℤ) ≤ D*(h:ℤ) := by
    nlinarith only [mul_le_mul_of_nonneg_left h4 hd]
  have d : 4*(H:ℤ) ≤ D*(h:ℤ) := by
    nlinarith only [hh',mul_le_mul_of_nonneg_right h1 hn]
  unfold quadVal at *
  push_cast at hlo hhi
  refine ⟨?_,?_,?_,?_⟩
  · have : (D:ℤ)*(h:ℤ)^2 ≤ 4*X := by
      nlinarith only [hlo,a,b,c,d,he1,hE,hd,Int.natCast_nonneg C]
    exact_mod_cast this
  · have : (X:ℤ) ≤ 4*(D:ℤ)*(h:ℤ)^2 := by
      nlinarith only [hhi,a,b,c,d,he2,hE',hC',hd]
    exact_mod_cast this
  · nlinarith only [hlo,hE,d,hd]
  · nlinarith only [hhi,hE',c,d,hd]

theorem choose_quadratic {D H C X n : ℕ} {E : ℤ}
    (hH : 1000 ≤ H) (hn : 40 ≤ n) (hD : 1 ≤ D) (hD' : D ≤ H) (hC : C ≤ H)
    (hE : -(H:ℤ) ≤ E) (hE' : E ≤ (H:ℤ)) (hX : H^(4*n) ≤ X) :
    ∃ h R : ℕ, 4*H^n ≤ h ∧ H^n ≤ R ∧
      (X:ℤ) = quadVal D E C h + R ∧
      D*h^2 ≤ 4*X ∧ X ≤ 4*D*h^2 ∧ D*h ≤ 4*R ∧ R ≤ 8*D*h := by
  have hex : ∃ k : ℕ, (X:ℤ) < quadVal D E C (k+2) := by
    refine ⟨X+H, ?_⟩
    exact lt_of_lt_of_le (by omega) (quad_large hD hE (by omega))
  let h := Nat.find hex
  have hhi : (X:ℤ) < quadVal D E C (h+2) := Nat.find_spec hex
  have hpos : 0 < H := by omega
  have hh : 4*H^n ≤ h := by
    by_contra! hc
    have hpow : 0 < H^n := by positivity
    have hsmall := quad_small hH hn hD' hE' hC (show h+2 ≤ 6*H^n by omega)
    omega
  have hn' := Nat.pow_le_pow_right hpos (show 1 ≤ n by omega)
  rw [pow_one] at hn'
  have hlo : quadVal D E C (h+1) ≤ X := by
    have hk : h-1 < Nat.find hex := by change h-1 < h; omega
    have hb : ¬ (X:ℤ) < quadVal D E C (h-1+2) := Nat.find_min hex hk
    rw [show h-1+2=h+1 by omega] at hb
    exact le_of_not_gt hb
  obtain ⟨h1,h2,h3,h4⟩ := quad_bracket hH hD hC hE hE' (by omega) hlo hhi
  let R := ((X:ℤ)-quadVal D E C h).toNat
  have hR : (R:ℤ) = (X:ℤ)-quadVal D E C h := by
    have hm : 0 ≤ (D:ℤ)*h := by positivity
    exact Int.toNat_of_nonneg (by omega)
  have h3' : D*h ≤ 4*R := by rw [← hR] at h3; exact_mod_cast h3
  have h4' : R ≤ 8*D*h := by rw [← hR] at h4; exact_mod_cast h4
  have hm := Nat.mul_le_mul_right h hD
  rw [one_mul] at hm
  exact ⟨h,R,hh,by omega,by omega,h1,h2,h3',h4'⟩

end A279732

-- CarryAlgebra

namespace A279732

def linearCoeff (p P : ℕ) : ℤ := (p:ℤ) - ((p:ℤ)+1)*P

def baseValue (p P t : ℕ) : ℤ :=
  quadVal (triangle p) (linearCoeff p P) (triangle (P-1)) t

def baseSum (p P : ℕ) : List ℕ → ℤ
  | [] => 0
  | t :: ts => baseValue p P t + baseSum p (P+1) ts

def perturb (p : ℕ) (k : ℤ) : ℤ :=
  ((p:ℤ)+1)*k^2 + (1-(p:ℤ))*k

def perturbSum (p : ℕ) : List ℤ → ℤ
  | [] => 0
  | k :: ks => perturb p k + perturbSum p ks

def carry (p α : ℕ) (c : ℤ) (z : ℕ) : ℤ :=
  ((p:ℤ)+1)*α*(z:ℤ)^2 + c*z

def stride (p : ℕ) : ℕ := 10000*(p+1)
def factor (p α : ℕ) : ℕ := 1+p*α*(stride p)^2
def newAlpha (p α : ℕ) : ℕ := α*factor p α
def newC (p P α : ℕ) (c : ℤ) : ℤ := c - 2*α*(stride p)*linearCoeff p P
def leadCoeff (p α : ℕ) : ℕ := triangle p * factor p α
def middleCoeff (p P : ℕ) (c : ℤ) : ℤ :=
  (p:ℤ)*(5000*((p:ℤ)+1))*c + linearCoeff p P

def GoodTerms (H p R : ℕ) : List ℕ → Prop
  | [] => True
  | t :: ts => H^40 ≤ t ∧ R ≤ 16*H*t ∧
    (∀ u ∈ ts, 100000*(p+1)^2*u^2 ≤ t) ∧ GoodTerms H p R ts

theorem int_triangle (b : ℕ) : 2*(triangle b:ℤ) = (b:ℤ)*(b+1) := by
  exact_mod_cast triangle_double b

theorem int_triangle_pred (b : ℕ) : 2*(triangle (b-1):ℤ) + b = (b:ℤ)^2 := by
  cases b with
  | zero => rfl
  | succ b =>
    rw [Nat.succ_sub_one, int_triangle]
    push_cast
    ring

private theorem quad_twice (D C x : ℕ) (E : ℤ) :
    2*quadVal D E C x = (2*(D:ℤ))*(x:ℤ)^2 + 2*E*x + 2*(C:ℤ) := by
  unfold quadVal
  ring

theorem base_twice (p P t : ℕ) :
    2*baseValue p P t = (p:ℤ)*(p+1)*(t:ℤ)^2 + 2*linearCoeff p P*t + (P:ℤ)^2-P := by
  unfold baseValue
  rw [quad_twice,int_triangle]
  linarith only [int_triangle_pred P]

theorem digit_algebra {p P t b e : ℕ} {k : ℤ}
    (hb : (b:ℤ) = (p:ℤ)*t - P + k) (he : (e:ℤ) = (t:ℤ)-k) :
    2*((triangle b:ℤ)+(p:ℤ)*triangle e-(P:ℤ)*e) =
      2*baseValue p P t + perturb p k := by
  calc
    _ = (b:ℤ)*(b+1)+(p:ℤ)*(e*(e+1))-2*P*e := by
      rw [← int_triangle b, ← int_triangle e]
      ring
    _ = _ := by
      rw [hb,he,base_twice]
      unfold perturb linearCoeff
      ring

theorem carry_algebra {p P α h u t z : ℕ} {c : ℤ}
    (ht : t + α*stride p*u = h) (hz : z = p*stride p*h+u) :
    carry p α c z + 2*baseValue p P t =
      2*quadVal (leadCoeff p α) (middleCoeff p P c) (triangle (P-1)) h +
      carry p (newAlpha p α) (newC p P α c) u := by
  have hD : 2*(leadCoeff p α:ℤ) = (p:ℤ)*(p+1)*(factor p α:ℤ) := by
    unfold leadCoeff
    push_cast
    rw [← mul_assoc, int_triangle]
  have hP : 2*(triangle (P-1):ℤ) = (P:ℤ)^2-P := by linarith only [int_triangle_pred P]
  have ht' : (t:ℤ) = (h:ℤ) - (α:ℤ)*stride p*u := by
    have hte : (t:ℤ) + (α:ℤ)*(stride p)*u = h := by exact_mod_cast ht
    omega
  rw [hz,base_twice,quad_twice,hD,hP,ht']
  unfold carry newAlpha newC middleCoeff factor stride
  push_cast
  ring

end A279732

-- CarryBounds

namespace A279732

structure CarryFrame (L p M α D : ℕ) (c : ℤ) : Prop where
  alphaPos : 0 < α
  alphaBound : L^10 * α ≤ M
  cBound : c.natAbs ≤ M
  leadPos : 0 < D
  leadBound : D ≤ triangle p * α

theorem stride_bound {p L : ℕ} (hL : 10^24 ≤ L) (hp : p ≤ L) :
    stride p ≤ L^2 := by
  unfold stride
  nlinarith

theorem linear_bound {p P L : ℕ} (hL : 10^24 ≤ L) (hp : p ≤ L) (hP : P ≤ p+10) :
    (linearCoeff p P).natAbs ≤ L^3 ∧ triangle (P-1) ≤ L^3 := by
  have hm : (p+1)*P ≤ (2*L)*(2*L) := Nat.mul_le_mul (by omega) (by omega)
  have ht := (triangle_le_sq (P-1)).trans (Nat.pow_le_pow_left (show P-1 ≤ 2*L by omega) 2)
  have hs := scale_pow (by omega : 0 < L) (by omega : 5 ≤ L) (by decide : 2 < 3)
  have hpl : L ≤ L^2 := Nat.le_self_pow (by decide) L
  constructor
  · unfold linearCoeff
    apply (Int.natAbs_sub_le _ _).trans
    have h1 : ((p:ℤ)+1).natAbs = p+1 := by omega
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, h1]
    nlinarith
  · nlinarith

private theorem frame_factor {L p α M : ℕ}
    (hL : 10^24 ≤ L) (hp : p ≤ L) (ha : 0 < α) (hb : L^10*α ≤ M) :
    factor p α ≤ M := by
  have hl : 0 < L := by omega
  have hv := stride_bound hL hp
  have hg := Nat.mul_le_mul_right α (scale_pow hl (by omega : 2 ≤ L) (by decide : 5 < 10))
  have hpos : 0 < L^5 * α := by positivity
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul_right α hp) (Nat.pow_le_pow_left hv 2)
  unfold factor
  nlinarith only [hg,hpos,hmul,hb]

private theorem frame_middle {L p P M : ℕ} {c : ℤ}
    (hL : 10^24 ≤ L) (hp : p ≤ L) (hP : P ≤ p+10)
    (hM : L^10 ≤ M) (hc : c.natAbs ≤ M) :
    (middleCoeff p P c).natAbs ≤ M^2 := by
  have hl : 0 < L := by omega
  have he : (linearCoeff p P).natAbs ≤ L^3 := (linear_bound hL hp hP).1
  have hv : 5000*(p+1) ≤ L^2 := by nlinarith
  have hg := (scale_pow hl (by omega : 2 ≤ L) (by decide : 3 < 10)).trans hM
  have hMp : 0 < M := lt_of_lt_of_le (by positivity) hM
  have ht : p * (5000*(p+1)) * c.natAbs ≤ L^3 * M := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hp hv) hc
    nlinarith only [h1]
  unfold middleCoeff
  apply (Int.natAbs_add_le _ _).trans
  have habs : ((5000:ℤ)*((p:ℤ)+1)).natAbs = 5000*(p+1) := by omega
  rw [Int.natAbs_mul, Int.natAbs_mul, habs, Int.natAbs_natCast]
  nlinarith only [ht,he,Nat.mul_le_mul_right M hg,Nat.le_mul_of_pos_right (L^3) hMp]

private theorem frame_new_c {L p P α M : ℕ} {c : ℤ}
    (hL : 10^24 ≤ L) (hp : p ≤ L) (hP : P ≤ p+10)
    (hM : L^10 ≤ M) (ha : L^10*α ≤ M) (hc : c.natAbs ≤ M) :
    (newC p P α c).natAbs ≤ M^2 := by
  have hl : 0 < L := by omega
  have ht := Nat.mul_le_mul (Nat.mul_le_mul_left (2*α) (stride_bound hL hp))
    (linear_bound hL hp hP).1
  have hg := Nat.mul_le_mul_right α (scale_pow hl (by omega : 2 ≤ L) (by decide : 5 < 10))
  have hm := (Nat.le_self_pow (by decide : 10 ≠ 0) L).trans hM
  have hM' : 2*M ≤ M^2 := by nlinarith
  unfold newC
  apply (Int.natAbs_sub_le _ _).trans
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  change c.natAbs + 2 * α * stride p * (linearCoeff p P).natAbs ≤ M^2
  nlinarith only [ht,hg,ha,hc,hM']

theorem carry_advance {L p P α M D : ℕ} {c : ℤ}
    (hL : 10^24 ≤ L) (hp : 1000 ≤ p) (hp' : p ≤ L) (hP : P ≤ p+10)
    (hf : CarryFrame L p M α D c) :
    CarryFrame L p (M^2) (newAlpha p α) (leadCoeff p α) (newC p P α c) ∧
    leadCoeff p α ≤ M^2 ∧ (middleCoeff p P c).natAbs ≤ M^2 ∧
    triangle (P-1) ≤ M^2 ∧ p*(stride p)^2*D ≤ leadCoeff p α := by
  have hl : 0 < L := by omega
  have hM := (Nat.le_mul_of_pos_right (L^10) hf.alphaPos).trans hf.alphaBound
  have hF := frame_factor hL hp' hf.alphaPos hf.alphaBound
  have hFp : 0 < factor p α := by unfold factor; omega
  have htp : 0 < triangle p := lt_of_lt_of_le (by omega) (triangle_index_le (by omega))
  have htM := ((triangle_le_sq p).trans (Nat.pow_le_pow_left hp' 2)).trans
    ((Nat.pow_le_pow_right hl (by decide : 2 ≤ 10)).trans hM)
  have hMM := Nat.le_self_pow (by decide : 2 ≠ 0) M
  have hm := frame_middle hL hp' hP hM hf.cBound
  have hn := frame_new_c hL hp' hP hM hf.alphaBound hf.cBound
  refine ⟨⟨?_,?_,hn,?_,?_⟩,?_,hm,?_,?_⟩
  · exact Nat.mul_pos hf.alphaPos hFp
  · unfold newAlpha
    rw [← Nat.mul_assoc, pow_two]
    exact Nat.mul_le_mul hf.alphaBound hF
  · exact Nat.mul_pos htp hFp
  · unfold leadCoeff newAlpha
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hf.alphaPos)
  · rw [pow_two]
    exact Nat.mul_le_mul htM hF
  · exact (linear_bound hL hp' hP).2.trans
      ((Nat.pow_le_pow_right hl (by decide : 3 ≤ 10)).trans (hM.trans hMM))
  · apply (Nat.mul_le_mul_left (p*(stride p)^2) hf.leadBound).trans
    unfold leadCoeff factor
    nlinarith

end A279732

-- CarrySize

namespace A279732

theorem carry_shrink {H p D d Y x h : ℕ}
    (hp : 0 < p) (hd : 0 < d) (hd' : d ≤ H) (hD : 0 < D)
    (hg : p*(stride p)^2*d ≤ D) (hY : Y ≤ 8*d*x) (hh : D*h^2 ≤ 4*Y) :
    h^2 ≤ 32*H*x ∧ 200000*(p+1)^2*h^2 ≤ x := by
  have ha : D*h^2 ≤ 32*d*x := by nlinarith only [hh,hY]
  constructor
  · calc
      _ ≤ D*h^2 := Nat.le_mul_of_pos_left _ hD
      _ ≤ _ := ha
      _ ≤ _ := Nat.mul_le_mul_right x (Nat.mul_le_mul_left 32 hd')
  · have hm : (stride p)^2*h^2 ≤ 32*x := by
      apply Nat.le_of_mul_le_mul_left _ hd
      calc
        _ = 1*(stride p)^2*d*h^2 := by ring
        _ ≤ p*(stride p)^2*d*h^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ hp))
        _ ≤ D*h^2 := Nat.mul_le_mul_right _ hg
        _ ≤ _ := ha
        _ = _ := by ring
    unfold stride at hm
    have hn : 0 ≤ (p+1)^2*h^2 := Nat.zero_le _
    nlinarith only [hm,hn]

private theorem carry_shrink_large {H x h : ℕ}
    (hH : 1000 ≤ H) (hx : H^40 ≤ x) (hh : h^2 ≤ 32*H*x) :
    2*H^10*h ≤ x := by
  have hscale := (scale_pow (by omega : 0 < H) (by omega : 128 ≤ H)
    (by decide : 21 < 40)).trans hx
  have hh' := Nat.mul_le_mul_left (4*H^20) hh
  have hx' := Nat.mul_le_mul_right x hscale
  have hs : (2*H^10*h)^2 ≤ x^2 := by nlinarith only [hh',hx']
  by_contra! h
  exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge hs

theorem carry_size {H p α x h u : ℕ}
    (hH : 1000 ≤ H) (hp : p ≤ H) (hv : stride p ≤ H) (ha : α ≤ H)
    (hx : H^40 ≤ x) (hh : h^2 ≤ 32*H*x) (hu : H^8*u ≤ h) :
    H^8*(p*stride p*h+u) ≤ x ∧ 2*(α*stride p*u) ≤ h ∧ h ≤ x := by
  have ht := carry_shrink_large hH hx hh
  have hl : 0 < H := by omega
  have hpow := scale_pow hl (by omega : 2 ≤ H) (by decide : 2 < 8)
  have hm : 2 * (α * stride p) ≤ H^8 := by
    have h1 := Nat.mul_le_mul ha hv
    rw [pow_two] at hpow
    omega
  have h2 := Nat.mul_le_mul_right u hm
  have hpu := Nat.le_mul_of_pos_left u (show 0 < H^8 by positivity)
  have hph := Nat.mul_le_mul_right h (Nat.mul_le_mul hp hv)
  have hh' := Nat.le_mul_of_pos_left h (show 0 < H*H by positivity)
  have h3 : p*stride p*h+u ≤ 2*H^2*h := by nlinarith only [hph,hh',hpu,hu]
  have h10 := Nat.le_mul_of_pos_left h (show 0 < H^10 by positivity)
  refine ⟨?_,?_,?_⟩
  · apply (Nat.mul_le_mul_left (H^8) h3).trans
    nlinarith only [ht]
  · nlinarith only [h2,hu]
  · nlinarith only [h10,ht]

theorem good_prepend {H p R x h t : ℕ} {ts : List ℕ}
    (ht : t ≤ h) (ht' : h ≤ 2*t) (hbig : 4*H^40 ≤ h) (hx : h ≤ x)
    (hsmall : 200000*(p+1)^2*h^2 ≤ x)
    (hR : R ≤ 8*H*h) (hgood : GoodTerms H p R ts)
    (hts : ∀ u ∈ ts, 200000*(p+1)^2*u^2 ≤ h) :
    GoodTerms H p R (t::ts) ∧
    ∀ u ∈ t::ts, 200000*(p+1)^2*u^2 ≤ x := by
  constructor
  · refine ⟨by omega, ?_, ?_, hgood⟩
    · nlinarith only [hR, Nat.mul_le_mul_left (8*H) ht']
    · intro u hu
      have := hts u hu
      nlinarith only [this,ht']
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)).trans hsmall
    · exact (hts _ hmem).trans hx

end A279732

-- Carry

namespace A279732

private theorem frame_flat {L p M α H D : ℕ} {c : ℤ}
    (hL : 10^24 ≤ L) (hp : p ≤ L)
    (hf : CarryFrame L p M α D c) (hm : M ≤ H) :
    D ≤ H ∧ p ≤ H ∧ stride p ≤ H ∧ α ≤ H := by
  have hl : 0 < L := by omega
  have hl10 := hf.alphaBound.trans hm
  have h0 := (Nat.le_mul_of_pos_right (L^10) hf.alphaPos).trans hl10
  have h1 := (Nat.pow_le_pow_right hl (by decide : 2 ≤ 10)).trans h0
  have h2 := (Nat.le_self_pow (by decide : 10 ≠ 0) L).trans h0
  have ht := ((triangle_le_sq p).trans (Nat.pow_le_pow_left hp 2)).trans
    (Nat.pow_le_pow_right hl (by decide : 2 ≤ 10))
  exact ⟨hf.leadBound.trans ((Nat.mul_le_mul_right α ht).trans hl10),
    hp.trans h2, (stride_bound hL hp).trans h1,
    (Nat.le_mul_of_pos_left α (show 0 < L^10 by positivity)).trans hl10⟩

/-- The carry is solved backwards: choose a high scale h, recurse to get
the small residual u, and only then commit to the corresponding digit t. -/
theorem carry_build {L p H : ℕ} (hL : 10^24 ≤ L) (hp : 1000 ≤ p)
    (hp' : p ≤ L) (hH : 1000 ≤ H)
    (n : ℕ) {P M α D x Y : ℕ} {c : ℤ}
    (hP : P+n = p+11) (hf : CarryFrame L p M α D c) (hm : M^(2^n) ≤ H)
    (hx : H^40 ≤ x) (hY : H^(40*4^n) ≤ Y) (hY' : Y ≤ 8*D*x) :
    ∃ z : ℕ, ∃ ts : List ℕ, ∃ R : ℕ,
      ts.length = n ∧ H^8*z ≤ x ∧ H^40 ≤ R ∧ R ≤ 8*H*x ∧
      GoodTerms H p R ts ∧
      (∀ t ∈ ts, 200000*(p+1)^2*t^2 ≤ x) ∧
      (2:ℤ)*Y = carry p α c z + 2*baseSum p P ts + 2*R := by
  induction n generalizing P M α D x Y c with
  | zero =>
    have hm' : M ≤ H := by simpa using hm
    have hd := (frame_flat hL hp' hf hm').1
    refine ⟨0,[],Y,rfl,by simp,by simpa using hY,?_,trivial,by simp,?_⟩
    · exact hY'.trans (Nat.mul_le_mul_right x (Nat.mul_le_mul_left 8 hd))
    · simp [carry, baseSum]
  | succ n ih =>
    have hm' : M^2 ≤ H :=
      (Nat.pow_le_pow_right (show 0 < M from lt_of_lt_of_le
        (Nat.mul_pos (by exact Nat.pow_pos (show 0 < L by omega)) hf.alphaPos) hf.alphaBound)
        (show 2 ≤ 2^(n+1) from Nat.le_self_pow (by omega) 2)).trans hm
    have hm0 := (Nat.le_self_pow (by decide : 2 ≠ 0) M).trans hm'
    obtain ⟨hd,hpH,hvH,haH⟩ := frame_flat hL hp' hf hm0
    obtain ⟨hf',hD,hE,hC,hg⟩ := carry_advance (P := P) hL hp hp' (by omega) hf
    have hE' := hE.trans hm'
    have he : -(H:ℤ) ≤ middleCoeff p P c := by omega
    have he' : middleCoeff p P c ≤ (H:ℤ) := by omega
    have hbig : H^(4*(40*4^n)) ≤ Y := by
      rw [show 4*(40*4^n) = 40*4^(n+1) by rw [pow_succ]; ring]
      exact hY
    have hn : 40 ≤ 40*4^n := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨h,Y',hh,hYlo,heq,hh2,_,_,hYhi⟩ :=
      choose_quadratic hH hn hf'.leadPos (hD.trans hm') (hC.trans hm') he he' hbig
    have h40 : 4*H^40 ≤ h :=
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega : 0 < H) hn)).trans hh
    have hmn : (M^2)^(2^n) ≤ H := by
      rw [← pow_mul, show 2*2^n = 2^(n+1) by rw [pow_succ,mul_comm]]
      exact hm
    obtain ⟨u,us,R,hlen,hu,hR,hR',hgood,hsep,hrec⟩ :=
      ih (P := P+1) (x := h) (by omega) hf' hmn (by omega) hYlo hYhi
    obtain ⟨hsmall,hshrink⟩ := carry_shrink (by omega : 0 < p) hf.leadPos hd
      hf'.leadPos hg hY' hh2
    obtain ⟨hz,hu',hhx⟩ := carry_size hH hpH hvH haH hx hsmall hu
    let t := h-α*stride p*u
    have ht : t + α*stride p*u = h := by unfold t; omega
    obtain ⟨hgt,hst⟩ := good_prepend (show t ≤ h by omega) (by omega : h ≤ 2*t)
      h40 hhx hshrink hR' hgood hsep
    refine ⟨p*stride p*h+u,t::us,R,by simp [hlen],hz,hR,
      hR'.trans (Nat.mul_le_mul_left _ hhx),hgt,hst,?_⟩
    have hdiag := carry_algebra (P := P) (c := c) ht (rfl : p*stride p*h+u = _)
    rw [baseSum]
    linarith only [hdiag,heq,hrec]

theorem carry_start {L p H Y : ℕ} (hL : 10^24 ≤ L) (hp : 1000 ≤ p)
    (hp' : p ≤ L) (hM : (L^10)^(2^9) ≤ H) (hY : H^(40*4^10) ≤ Y) :
    ∃ t z R : ℕ, ∃ ts : List ℕ,
      ts.length = 9 ∧ H^8*z ≤ t ∧ H^40 ≤ R ∧
      GoodTerms H p R (t::ts) ∧ triangle p*t^2 ≤ 4*Y ∧ Y ≤ 4*triangle p*t^2 ∧
      (2:ℤ)*Y = 2*baseSum p (p+1) (t::ts) + perturb p z + 2*R := by
  have hl : 0 < L := by omega
  have hLH := (Nat.le_self_pow (by decide : 2^9 ≠ 0) (L^10)).trans hM
  have hLH' := (Nat.le_self_pow (by decide : 10 ≠ 0) L).trans hLH
  have hH : 1000 ≤ H := by omega
  have hT := ((triangle_le_sq p).trans (Nat.pow_le_pow_left hp' 2)).trans
    ((Nat.pow_le_pow_right hl (by decide : 2 ≤ 10)).trans hLH)
  have hTp : 0 < triangle p := lt_of_lt_of_le (by omega) (triangle_index_le (by omega))
  have hE := (linear_bound hL hp' (show p+1 ≤ p+10 by omega)).1.trans
    ((Nat.pow_le_pow_right hl (by decide : 3 ≤ 10)).trans hLH)
  have hE₁ : -(H:ℤ) ≤ linearCoeff p (p+1) := by omega
  have hE₂ : linearCoeff p (p+1) ≤ (H:ℤ) := by omega
  have hn : 40 ≤ 40*4^9 := by decide
  have hbig : H^(4*(40*4^9)) ≤ Y := hY
  obtain ⟨t,Y',ht,hYlo,heq,ht2,hYhi,_,hY'⟩ :=
    choose_quadratic hH hn hTp hT hT hE₁ hE₂ hbig
  have hf : CarryFrame L p (L^10) 1 (triangle p) (1-(p:ℤ)) := by
    have := Nat.le_self_pow (by decide : 10 ≠ 0) L
    exact ⟨by decide,by simp,by omega,hTp,by simp⟩
  have ht0 : H^40 ≤ t := (Nat.pow_le_pow_right (by omega : 0 < H) hn).trans (by omega)
  obtain ⟨z,ts,R,hlen,hz,hR,hR',hgood,hsep,hrec⟩ :=
    carry_build hL hp hp' hH 9 (P := p+2) (x := t) (by omega) hf hM ht0 hYlo hY'
  refine ⟨t,z,R,ts,hlen,hz,hR,?_,ht2,hYhi,?_⟩
  · refine ⟨ht0,?_,?_,hgood⟩
    · nlinarith only [hR', Nat.zero_le (H*t)]
    · intro u hu
      nlinarith only [hsep u hu, Nat.zero_le ((p+1)^2*u^2)]
  · have he : baseValue p (p+1) t = quadVal (triangle p) (linearCoeff p (p+1)) (triangle p) t := by
      simp [baseValue]
    have hz' : carry p 1 (1-(p:ℤ)) z = perturb p z := by simp [carry,perturb]
    rw [hz'] at hrec
    rw [baseSum, he, show p+1+1=p+2 by omega]
    linarith only [hrec,heq]

end A279732

-- Perturb

namespace A279732

theorem perturb_pair (p : ℕ) (z : ℤ) :
    perturb p z + perturb p (-z) = 2*((p:ℤ)+1)*z^2 := by
  unfold perturb
  ring

theorem perturb_last (p k : ℕ) :
    perturb p k = 2*(((p:ℤ)+1)*triangle (k-1) + k) := by
  have ht : 2*(triangle (k-1):ℤ) = (k:ℤ)^2-k := by
    linarith only [int_triangle_pred k]
  unfold perturb
  nlinarith only [ht, congrArg (fun x : ℤ => (p:ℤ)*x) ht]

theorem perturb_tail {p R : ℕ} (hR : (p+1)^3 ≤ R) :
    ∃ ks : List ℤ, ks.length = 9 ∧
      (∀ k ∈ ks, k.natAbs^2 ≤ R) ∧ perturbSum p ks = 2*R := by
  let Q := p+1
  let k := R % Q
  let d := R / Q
  have hQ : 0 < Q := Nat.succ_pos _
  have hk : k < Q := Nat.mod_lt _ hQ
  have hd : Q*d + k = R := Nat.div_add_mod R Q
  have hrd : Q^2 ≤ d := by
    apply (Nat.le_div_iff_mul_le hQ).mpr
    rw [← pow_succ]
    exact hR
  have htk := (triangle_le_sq (k-1)).trans (Nat.pow_le_pow_left (show k-1 ≤ Q by omega) 2)
  obtain ⟨a,b,c,e,h4⟩ := Nat.sum_four_squares (d - triangle (k-1))
  let ks : List ℤ := [a,-(a:ℤ),b,-(b:ℤ),c,-(c:ℤ),e,-(e:ℤ),k]
  have hdR : d ≤ R := (Nat.le_mul_of_pos_left d hQ).trans (by omega)
  have h4' : a^2+b^2+c^2+e^2+triangle (k-1) = d := by omega
  have hk' := (Nat.pow_le_pow_left hk.le 2).trans (hrd.trans hdR)
  refine ⟨ks,rfl,?_,?_⟩
  · intro z hz
    simp only [ks, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> omega
  · have heq : (p+1)*(a^2+b^2+c^2+e^2+triangle (k-1)) + k = R := by rw [h4']; exact hd
    have hcast : ((p:ℤ)+1)*((a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(e:ℤ)^2+triangle (k-1)) + k = R := by
      exact_mod_cast heq
    simp only [ks, perturbSum]
    linarith only [hcast, perturb_pair p a, perturb_pair p b, perturb_pair p c,
      perturb_pair p e, perturb_last p k]

theorem small_perturb {H t R : ℕ} {k : ℤ} (hH : 1000 ≤ H)
    (ht : H^40 ≤ t) (hR : R ≤ 16*H*t) (hk : k.natAbs^2 ≤ R) :
    H^4*k.natAbs ≤ t := by
  have hs := (scale_pow (by omega : 0 < H) (by omega : 16 ≤ H) (by decide : 9 < 40)).trans ht
  have hb := Nat.mul_le_mul_left (H^8) (hk.trans hR)
  have hc := Nat.mul_le_mul_right t hs
  have ht' : (H^4*k.natAbs)^2 ≤ t^2 := by nlinarith only [hb,hc]
  by_contra! h
  exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge ht'

theorem all_small_perturb {H p R : ℕ} {ts : List ℕ} {ks : List ℤ}
    (hH : 1000 ≤ H) (ht : GoodTerms H p R ts)
    (hlen : ts.length = ks.length) (hk : ∀ k ∈ ks, k.natAbs^2 ≤ R) :
    List.Forall₂ (fun t k => H^4*k.natAbs ≤ t) ts ks := by
  induction ts generalizing ks with
  | nil =>
    cases ks with
    | nil => exact .nil
    | cons => simp at hlen
  | cons t ts ih =>
    cases ks with
    | nil => simp at hlen
    | cons k ks =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact .cons (small_perturb hH ht.1 ht.2.1 (hk k (by simp)))
        (ih ht.2.2.2 hlen (fun z hz => hk z (List.mem_cons_of_mem _ hz)))

end A279732

-- Encode

namespace A279732

private theorem encode_digits {H p P t : ℕ} {k : ℤ}
    (hH : 1000 ≤ H) (hp : 1000 ≤ p) (hP : P ≤ H)
    (ht : H^40 ≤ t) (hk : H^4*k.natAbs ≤ t) :
    ∃ b e W : ℕ, p*t ≤ 2*b ∧ b ≤ 2*p*t ∧ t ≤ 2*e ∧ e ≤ 2*t ∧
      W + P*e = p*triangle e ∧ p*t^2 ≤ 16*W ∧
      (2:ℤ)*((triangle b:ℤ)+W) = 2*baseValue p P t + perturb p k := by
  have hH' : 0 < H := by omega
  have hpt := Nat.le_mul_of_pos_left t (show 0 < p by omega)
  have h4P : 4*P ≤ t := by
    have := (scale_pow hH' (by omega : 4 ≤ H) (by decide : 1 < 40)).trans ht
    rw [pow_one] at this
    omega
  have hk' : 4*k.natAbs ≤ t := by
    have := Nat.le_self_pow (by decide : 4 ≠ 0) H
    exact (Nat.mul_le_mul_right _ (show 4 ≤ H^4 by omega)).trans hk
  have hpt' : (t:ℤ) ≤ (p:ℤ)*t := by exact_mod_cast hpt
  let b := ((p:ℤ)*t - P + k).toNat
  let e := ((t:ℤ) - k).toNat
  have hb : (b:ℤ) = (p:ℤ)*t-P+k := Int.toNat_of_nonneg (by omega)
  have he : (e:ℤ) = (t:ℤ)-k := Int.toNat_of_nonneg (by omega)
  have hbp : p*t ≤ 2*b := by omega
  have hbq : b ≤ 2*p*t := by
    rw [Nat.mul_assoc]
    omega
  have hep : t ≤ 2*e := by omega
  have heq : e ≤ 2*t := by omega
  have hpe : 4*(P*e) ≤ p*e^2 := by
    have h1 := Nat.mul_le_mul_right e (show 2*P ≤ e by omega)
    have h2 := Nat.mul_le_mul_right (e^2) (show 2 ≤ p by omega)
    nlinarith only [h1,h2]
  have ht2 : 4*(P*e)+p*e^2 ≤ 4*(p*triangle e) := by
    have h2 := congrArg (fun n : ℕ => p*n) (triangle_double e)
    nlinarith only [hpe,h2,Nat.zero_le (p*e)]
  let W := p*triangle e-P*e
  have hw : W+P*e=p*triangle e := by unfold W; omega
  have hw' : p*t^2 ≤ 16*W := by
    have := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hep 2)
    nlinarith only [this,ht2,hw]
  refine ⟨b,e,W,hbp,hbq,hep,heq,hw,hw',?_⟩
  have hwz : (W:ℤ)+(P:ℤ)*e=(p:ℤ)*triangle e := by exact_mod_cast hw
  linarith only [digit_algebra hb he,hwz]

structure Encoded (L p P : ℕ) (ts : List ℕ) (ks : List ℤ)
    (bs es : List ℕ) (W : ℕ) : Prop where
  blen : bs.length = ts.length
  elen : es.length = ts.length
  bfit : Fits (L^205) bs
  efit : Fits (L^205) es
  weight : W+digitWeight P es = p*triangles es
  total : (2:ℤ)*((triangles bs:ℤ)+W) = 2*baseSum p P ts + perturbSum p ks
  head : ∀ t us, ts = t::us →
    triangles bs ≤ 5*p^2*t^2 ∧ triangles es ≤ 5*t^2 ∧ p*t^2 ≤ 16*W

private theorem encoded_tail {L p P W t : ℕ} {ts bs es : List ℕ} {ks : List ℤ}
    (he : Encoded L p P ts ks bs es W)
    (hs : ∀ u ∈ ts, 100000*(p+1)^2*u^2 ≤ t) :
    1000*triangles bs ≤ t ∧ 1000*triangles es ≤ t := by
  cases ts with
  | nil =>
    have hb : bs=[] := List.length_eq_zero_iff.mp he.blen
    have he' : es=[] := List.length_eq_zero_iff.mp he.elen
    simp [hb,he',triangles]
  | cons u us =>
    obtain ⟨hb,he',_⟩ := he.head u us rfl
    have hsep := hs u (by simp)
    have hb' := Nat.mul_le_mul_right (u^2) (Nat.pow_le_pow_left (Nat.le_succ p) 2)
    have he'' := Nat.le_mul_of_pos_left (u^2) (show 0 < (p+1)^2 by positivity)
    constructor <;> nlinarith only [hb,he',hsep,hb',he'',Nat.zero_le (u^2)]

theorem encode_terms {H L p P R : ℕ} {ts : List ℕ} {ks : List ℤ}
    (hL : 10^24 ≤ L) (hH : L^10 ≤ H) (hp : 1000 ≤ p) (hP : P+ts.length ≤ H)
    (ht : GoodTerms H p R ts)
    (hk : List.Forall₂ (fun t k => H^4*k.natAbs ≤ t) ts ks) :
    ∃ bs es : List ℕ, ∃ W : ℕ, Encoded L p P ts ks bs es W := by
  have hLH := (Nat.le_self_pow (by decide : 10 ≠ 0) L).trans hH
  induction hk generalizing P with
  | nil =>
    exact ⟨[],[],0,⟨rfl,rfl,trivial,trivial,by simp [digitWeight,triangles],
      by simp [triangles,baseSum,perturbSum],by simp⟩⟩
  | @cons t k ts ks hsmall _ ih =>
    obtain ⟨ht0,_,hsep,hrest⟩ := ht
    rw [List.length_cons] at hP
    obtain ⟨bs,es,W,he⟩ := ih (P := P+1) (by omega) hrest
    obtain ⟨b,e,w,hbp,hbq,hep,heq,hw,hw',htot⟩ :=
      encode_digits (by omega : 1000 ≤ H) hp (by omega : P ≤ H) ht0 hsmall
    obtain ⟨hbTail,heTail⟩ := encoded_tail he hsep
    have hpt := Nat.le_mul_of_pos_left t (show 0 < p by omega)
    have hmargin : 4*L^205 ≤ t := by
      have hs := scale_pow (by omega : 0 < L) (by omega : 4 ≤ L) (by decide : 205 < 210)
      have ht' : L^210 ≤ H^21 := by
        have := Nat.pow_le_pow_left hH 21
        rw [← pow_mul] at this
        exact this
      exact hs.trans (ht'.trans ((Nat.pow_le_pow_right (by omega : 0 < H)
        (by decide : 21 ≤ 40)).trans ht0))
    refine ⟨b::bs,e::es,w+W,⟨by simp [he.blen],by simp [he.elen],
      ⟨by omega,he.bfit⟩,⟨by omega,he.efit⟩,?_,?_,?_⟩⟩
    · rw [digitWeight,triangles,Nat.mul_add]
      have := he.weight
      omega
    · rw [triangles, baseSum, perturbSum]
      push_cast
      linarith only [he.total,htot]
    · intro a as' hcons
      obtain ⟨rfl,rfl⟩ := List.cons.inj hcons
      have htb := (triangle_le_sq b).trans (Nat.pow_le_pow_left hbq 2)
      have hte := (triangle_le_sq e).trans (Nat.pow_le_pow_left heq 2)
      have tt := Nat.le_self_pow (by decide : 2 ≠ 0) t
      have tt' := Nat.le_mul_of_pos_left (t^2) (show 0 < p^2 by positivity)
      rw [triangles,triangles]
      exact ⟨by nlinarith,by nlinarith,by omega⟩

end A279732

-- TwoStream

namespace A279732

/-- Ten simultaneous triangular expansions. Both streams admit a large
independent tail, and the second stream contributes a controlled correction. -/
theorem two_stream {L p H Y : ℕ}
    (hL : 10^24 ≤ L) (hp : 1000 ≤ p) (hp' : p ≤ L)
    (hM : (L^10)^(2^9) ≤ H) (hY : H^(40*4^10) ≤ Y) :
    ∃ b e : List ℕ, ∃ W : ℕ,
      b.length = 10 ∧ e.length = 10 ∧ Fits (L^205) b ∧ Fits (L^205) e ∧
      Y = triangles b + W ∧ W + digitWeight (p+1) e = p*triangles e ∧
      Y ≤ 64*(p+1)*W ∧ (p+1)*W ≤ 80*Y ∧ p*(p+1)*triangles e ≤ 80*Y := by
  obtain ⟨t,z,R,ts,hlen,hz,hR,hgood,hlo,hhi,hbase⟩ := carry_start hL hp hp' hM hY
  have hLH := (Nat.le_self_pow (by decide : 2^9 ≠ 0) (L^10)).trans hM
  have hs : 2*L ≤ H := by
    have := (scale_pow (by omega : 0 < L) (by omega : 2 ≤ L)
      (by decide : 1 < 10)).trans hLH
    rw [pow_one] at this
    exact this
  have hH : 1000 ≤ H := by omega
  have hr : (p+1)^3 ≤ R := by
    apply (Nat.pow_le_pow_left (show p+1 ≤ H by omega) 3).trans
    exact (Nat.pow_le_pow_right (by omega : 0 < H) (by decide : 3 ≤ 40)).trans hR
  obtain ⟨ks,hks,hsmall,hpert⟩ := perturb_tail hr
  have hk0 : H^4*(z:ℤ).natAbs ≤ t := by
    rw [Int.natAbs_natCast]
    exact (Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by omega : 0 < H)
      (by decide : 4 ≤ 8))).trans hz
  have hks' := all_small_perturb hH hgood.2.2.2 (hlen.trans hks.symm) hsmall
  have hlist : List.Forall₂ (fun t k => H^4*k.natAbs ≤ t) (t::ts) ((z:ℤ)::ks) :=
    .cons hk0 hks'
  have hP : p+1+(t::ts).length ≤ H := by rw [List.length_cons,hlen]; omega
  obtain ⟨b,e,W,he⟩ := encode_terms hL hLH hp hP hgood hlist
  obtain ⟨_,hb,hw⟩ := he.head _ _ rfl
  have ht := he.total
  rw [perturbSum] at ht
  have hy : (Y:ℤ) = (triangles b:ℤ)+W := by linarith only [ht,hbase,hpert]
  have heq : Y = triangles b + W := by exact_mod_cast hy
  have hd := triangle_double p
  have hdt := congrArg (fun x : ℕ => x*t^2) hd
  have hU : p*(p+1)*triangles e ≤ 80*Y := by
    have hu := Nat.mul_le_mul_left (p*(p+1)) hb
    nlinarith only [hu,hlo,hdt,Nat.zero_le Y]
  have hW : (p+1)*W ≤ 80*Y := by
    have hs' : W ≤ p*triangles e := by rw [← he.weight]; omega
    have hm := Nat.mul_le_mul_left (p+1) hs'
    nlinarith only [hm,hU]
  have hW' : Y ≤ 64*(p+1)*W := by
    have hu := Nat.mul_le_mul_left (p+1) hw
    nlinarith only [hu,hhi,hdt,Nat.zero_le ((p+1)*W)]
  exact ⟨b,e,W,by simp [he.blen,hlen],by simp [he.elen,hlen],he.bfit,he.efit,
    heq,he.weight,hW',hW,hU⟩

end A279732

-- ClockBounds

namespace A279732

theorem clock_scale {L : ℕ} (hL : 10^24 ≤ L) :
    let S := (5*L)^(2^72)
    2000*L ≤ S ∧ L^205 ≤ S ∧ ((L^10)^(2^9))^(40*4^10) ≤ S := by
  have hl : 0 < L := by omega
  have hs : L^(2^72) ≤ (5*L)^(2^72) :=
    Nat.pow_le_pow_left (show L ≤ 5*L by omega) _
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ hs
    have := scale_pow hl (by omega : 2000 ≤ L) (by decide : 1 < 2^72)
    rw [pow_one] at this
    exact this
  · exact (Nat.pow_le_pow_right hl (by decide : 205 ≤ 2^72)).trans hs
  · rw [← pow_mul, ← pow_mul]
    exact (Nat.pow_le_pow_right hl (by decide)).trans hs

theorem clock_nominal {S p a s : ℕ}
    (hp : 1000 ≤ p) (hs : 512*(p+1) ≤ S)
    (ha : 2*S^128 ≤ a) (ha' : a ≤ S^256)
    (ht : triangle a ≤ s) (ht' : s ≤ a^2) :
    ∃ N : ℕ, N + (p-1) = p*s+1 ∧ S^64 < N ∧ N ≤ S^640 ∧ N ≤ p*s := by
  have hs' : 0 < S := by omega
  have hlow := (triangle_index_le (show 0 < a by
    have : 0 < S^128 := by positivity
    omega)).trans ht
  have h64 := Nat.pow_le_pow_right hs' (by decide : 64 ≤ 128)
  have h64p : 0 < S^64 := by positivity
  have hsu : s ≤ S^512 := ht'.trans (sq_pow_bound ha')
  have hpS : p ≤ S^1 := by rw [pow_one]; omega
  have hpu : p*s ≤ S^513 := mul_pow_bound hpS hsu
  have hs0 : 1 ≤ s := by omega
  have hbig : s+p ≤ p*s+1 := by nlinarith only [hs0,show 1 ≤ p by omega]
  let N := p*s+1-(p-1)
  have hN : N ≤ p*s := by unfold N; omega
  refine ⟨N,by unfold N; omega,by unfold N; omega,?_,hN⟩
  exact hN.trans (hpu.trans (Nat.pow_le_pow_right hs' (by decide : 513 ≤ 640)))

theorem clock_perturbation {A C : ℕ → ℕ} (H : DigitRecurrence A C)
    {L S p z u K R : ℕ} (hL : 10^24 ≤ L) (hp : p ≤ L)
    (hs : 512*(p+1) ≤ S) (hs' : L^205 ≤ S) (hz : z ≤ L^200)
    (hu : u ≤ L^46) (hK : K ≤ L^46) (hR : S^8 ≤ R) :
    512*(p+1)*(u + cost A C (p+11) z + p*z + K) ≤ R := by
  have hl : 0 < L := by omega
  have hi : idx z ≤ z := by
    obtain h | h := Nat.eq_zero_or_pos (idx z)
    · omega
    exact (triangle_index_le h).trans (triangle_idx_le z)
  have hc := (cost_idx_bounds H (by omega : 0 < p+11) z).2
  have hg : cost A C (p+11) z ≤ 8*L^201 := by
    have := Nat.mul_le_mul (show 4*(p+11) ≤ 8*L by omega) (hi.trans hz)
    exact hc.trans (this.trans (by rw [show L^201=L*L^200 by rw [pow_succ L 200,mul_comm]]; ring_nf; exact le_rfl))
  have h1 : p*z ≤ L^201 := mul_pow_bound (show p ≤ L^1 by simpa using hp) hz
  have h2 := Nat.pow_le_pow_right hl (by decide : 46 ≤ 201)
  have h3 := (scale_pow hl (by omega : 11 ≤ L) (by decide : 201 < 205)).trans hs'
  have hs2 : S*S ≤ R := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_right (by omega : 0 < S) (by decide : 2 ≤ 8)).trans hR
  apply le_trans _ hs2
  exact Nat.mul_le_mul hs (by omega)

theorem clock_prepare {S Q U B K R : ℕ}
    (hQ : 1000 ≤ Q) (hs : 512*Q ≤ S) (hR : S^8 ≤ R)
    (hoff : 512*Q*(U+B+K) ≤ R) :
    ∃ Y : ℕ, Y+B+K = R+U ∧ R ≤ 2*Y ∧ Y ≤ 2*R ∧ S ≤ Y := by
  have ho : 2*(U+B+K) ≤ R :=
    (Nat.mul_le_mul_right _ (show 2 ≤ 512*Q by omega)).trans hoff
  have hS : 2*S ≤ R := by
    have := (scale_pow (by omega : 0 < S) (by omega : 2 ≤ S) (by decide : 1 < 8)).trans hR
    rw [pow_one] at this
    exact this
  exact ⟨R+U-(B+K),by omega,by omega,by omega,by omega⟩

theorem clock_decrement {Q U B K R Y W T : ℕ}
    (hQ : 1000 ≤ Q) (hoff : 512*Q*(U+B+K) ≤ R)
    (he : Y+B+K=R+U) (hY : R ≤ 2*Y)
    (ht : Y=T+W) (hw : Y ≤ 64*Q*W) :
    ∃ Δ : ℕ, R = T+K+Δ ∧ Δ+U = W+B ∧ R ≤ 256*Q*Δ := by
  have hU : 512*Q*U ≤ R :=
    (Nat.mul_le_mul_left _ (show U ≤ U+B+K by omega)).trans hoff
  have hbound : R+256*Q*U ≤ 256*Q*W := by nlinarith only [hY,hw,hU]
  have hUw : U ≤ W := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 256*Q)
    omega
  let Δ := W+B-U
  have hΔ : Δ+U=W+B := by unfold Δ; omega
  refine ⟨Δ,by omega,hΔ,?_⟩
  have hm := Nat.mul_le_mul_left (256*Q) (show W ≤ Δ+U by omega)
  nlinarith only [hm,hbound]

theorem final_block_size {S L p s a h x J : ℕ}
    (hSL : 2000*L ≤ S) (hL : 10^24 ≤ L) (hp : p ≤ L)
    (ha : 2*S^128 ≤ a) (hs : triangle a ≤ s) (hh : h ≤ 5*L)
    (hx : x ≤ 2*S^64) (hJ : J ≤ p*s) :
    ∃ m : ℕ, m+x=s ∧ J+h ≤ triangle m := by
  have hS : 0 < S := by omega
  have hS' : 0 < S^128 := by positivity
  have ht := (triangle_index_le (by omega : 0 < a)).trans hs
  have h64 := scale_pow hS (by omega : 2 ≤ S) (by decide : 64 < 128)
  have hpS := Nat.le_self_pow (by decide : 128 ≠ 0) S
  let m := s-x
  have hm : m+x=s := by unfold m; omega
  have hm' : 4*p+2 ≤ m := by omega
  have hm2 : s ≤ 2*m := by omega
  have hhm : h ≤ m := by omega
  refine ⟨m,hm,?_⟩
  nlinarith only [Nat.mul_le_mul_left p hm2,Nat.mul_le_mul_right m hm',
    triangle_double m,hJ,hhm,Nat.zero_le m]

end A279732

-- Clock

namespace A279732

variable {A C : ℕ → ℕ}

theorem synthesize_clock (H : DigitRecurrence A C) {L p S δ h N : ℕ}
    (hL : 10^24 ≤ L) (hp : 1000 ≤ p) (hpL : p ≤ L)
    (hS : 512*(p+1) ≤ S) (hS' : L^205 ≤ S)
    (hscale : ((L^10)^(2^9))^(40*4^10) ≤ S)
    (hd : 1 ≤ δ) (hd' : δ ≤ L^4) (hh : h ≤ 5*L)
    (hN : S^64 < N) (hN' : N ≤ S^640) :
    ∃ x J u v : ℕ, x+δ ≤ 2*S^64 ∧ u ≤ L^46 ∧ v ≤ L^46 ∧ J ≤ N ∧
      v+cost A C (p+1) (x+δ) = u+h+cost A C (p+1) x ∧
      J+p*x = N+cost A C (p+1) x+u ∧ Merge A C p h J u v := by
  obtain ⟨α,R,hα,hNα,hR,hR',hfit⟩ := peel_prefix hS hN hN'
  let r := α.length+10
  have hr : 10 ≤ r := by unfold r; omega
  have hr' : r ≤ 14 := by unfold r; omega
  obtain ⟨u,v,K,g,hu,hv,hK,hg,hg',hvg,hmerger⟩ := prescribed_delay H hL hp hpL hh hr hr'
  obtain ⟨z,hz,hgap⟩ := cost_gap H hL hpL hd hd' hg hg'
  have hoff := clock_perturbation H hL hpL hS hS' (show z ≤ L^200 by omega) hu hK hR
  obtain ⟨Y,hY,hYlo,hYhi,hSY⟩ := clock_prepare (by omega : 1000 ≤ p+1) hS hR hoff
  obtain ⟨b,e,W,hbl,hel,hbf,hef,hyb,hweight,hW,_,hX⟩ :=
    two_stream hL hp hpL (le_refl _) (hscale.trans hSY)
  obtain ⟨Δ,hRΔ,hΔ,hΔ'⟩ := clock_decrement (by omega : 1000 ≤ p+1) hoff hY hYlo hyb hW
  have hl : 0 < L := by omega
  have hz' := hz.trans (Nat.pow_le_pow_right hl (by decide : 200 ≤ 205))
  have hc₁ := cost_digit_list H (show z ≤ L^205 by omega) hef (by omega : 0 < p+1)
  have hc₂ := cost_digit_list H hz' hef (by omega : 0 < p+1)
  rw [hel,show p+1+10=p+11 by omega] at hc₁ hc₂
  have hxe : triangles e ≤ R := by
    have h1 := Nat.le_mul_of_pos_right p (show 0 < p+1 by omega)
    have h2 := Nat.mul_le_mul_right (triangles e) (show 160 ≤ p*(p+1) by omega)
    omega
  have hxs : triangles e+z+δ ≤ 2*S^64 := by
    have := Nat.le_self_pow (by decide : 64 ≠ 0) S
    omega
  have hKb : K+p+r ≤ L^205 := by
    have := scale_pow hl (by omega : 3 ≤ L) (by decide : 46 < 205)
    have := Nat.le_self_pow (by decide : 46 ≠ 0) L
    omega
  have hFα := hfit Δ (triangles b + K) hRΔ hΔ'
  have hF : Fits (K+p+r) (α++b) :=
    fits_append (fits_mono (by omega) hFα) (fits_mono hKb hbf)
  have hlen : (α++b).length = r := by simp [r,hbl]
  have hm := hmerger (α++b) hlen hF
  refine ⟨triangles e+z, triangles (α++b)+K, u, v, hxs, hu, hv, ?_, ?_, ?_, hm⟩
  · rw [triangles_append]
    omega
  · rw [Nat.add_assoc (triangles e) z δ,hc₁,hc₂]
    omega
  · rw [Nat.mul_add p, triangles_append,hc₁]
    omega

theorem exact_clock (H : DigitRecurrence A C) {L p a s δ h : ℕ}
    (hL : 10^24 ≤ L) (hp : 1000 ≤ p) (hpL : p ≤ L)
    (ha : 2*((5*L)^(2^72))^128 ≤ a) (ha' : a ≤ ((5*L)^(2^72))^256)
    (hs : triangle a ≤ s) (hs' : s ≤ a^2) (hd : 1 ≤ δ) (hd' : δ ≤ L^4)
    (hh : h ≤ 5*L) : ClockData A C L p s δ h := by
  obtain ⟨hSL,hS',hscale⟩ := clock_scale hL
  have hS : 512*(p+1) ≤ (5*L)^(2^72) := by omega
  obtain ⟨N,hN,hNlo,hNhi,hNp⟩ := clock_nominal hp hS ha ha' hs hs'
  obtain ⟨x,J,u,v,hx,hu,hv,hJ,hgap,hclock,hmerge⟩ :=
    synthesize_clock H hL hp hpL hS hS' hscale hd hd' hh hNlo hNhi
  obtain ⟨m,hm,hsize⟩ := final_block_size hSL hL hpL ha hs hh
    (show x ≤ 2*((5*L)^(2^72))^64 by omega) (hJ.trans hNp)
  exact ⟨m,x,J,u,v,hm,hx,hu,hv,hsize,hgap,by omega,hmerge⟩

end A279732

theorem result : OMA.R_oeis_a279732_R1_H2_R1.H2 := by
  intro A C hA hC hrec N
  have H : A279732.DigitRecurrence A C := ⟨hA,hC,hrec⟩
  have hclk : A279732.ClockHyp A C := by
    intro L p a s δ h hL hp hpL ha ha' hs hs' hd hd' hh
    exact A279732.exact_clock H hL hp hpL ha ha' hs hs' hd hd' hh
  exact A279732.seed_unbounded H hclk N

end Child1

theorem result : OMA.R_oeis_a279732_R1.H2 :=
  OMA.R_oeis_a279732_R1_H2_R1.main Child0.result Child1.result

end OMACompose1309Child1

theorem OMA.solution : type_of% @OMA.S_oeis_a279732.main :=
  OMA.R_oeis_a279732_R1.main OMACompose1309Child0.result OMACompose1309Child1.result
