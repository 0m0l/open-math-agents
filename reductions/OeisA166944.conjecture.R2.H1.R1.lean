import OMAReductions.R_OeisA166944_conjecture_R2

/-! A potential on residues modulo 15 charges five units of excess per even jump,
up to an endpoint correction of at most seven. The even-jump bound also holds
through 4,194,304 and for any canonical interval
which reaches a twin-prime offset within the available even-jump budget.
For all other intervals, only a suffix can contain jumps above the sieve cutoff. -/

-- Reduction OeisA166944.conjecture.R2.H1.R1 of step OeisA166944.conjecture.R2.H1
-- Credit: @ordinarybob

namespace OMA.R_OeisA166944_conjecture_R2_H1_R1

open OeisA166944

/-- On an even index the increment is the gcd of the index and the preceding
sequence value. This is the recurrence used in the parent reduction. -/
private theorem increment {n : ℕ} (hn : 2 ≤ n) :
    a n = a (n - 1) + (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, Nat.add_sub_cancel]
  split <;> rfl

private theorem increment_gcd {n : ℕ} (hn : 2 ≤ n) :
    d n = (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
  unfold d
  rw [increment hn, Nat.add_sub_cancel_left]

/-- Every jump larger than B spends at least B units beyond the unit
increments. This gives an upper bound involving only the two endpoint values. -/
theorem large_jumps_spend_excess {b N B : ℕ} (hb : 2 ≤ b) (h : b ≤ N) :
    B * ((Finset.Ioc b N).filter (fun n => B < d n)).card + (N - b) + a b ≤ a N := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have hg := increment (n := t + 1) (by omega)
    have hd := increment_gcd (n := t + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hg hd
    have ha : a (t + 1) = a t + d (t + 1) := by rw [hd, hg]
    have hpos : 0 < d (t + 1) := by
      rw [hd]
      apply Nat.gcd_pos_of_pos_left
      split <;> omega
    have extend : Finset.Ioc b (t + 1) = insert (t + 1) (Finset.Ioc b t) := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have absent : t + 1 ∉ (Finset.Ioc b t).filter (fun n => B < d n) := by simp
    rw [extend, Finset.filter_insert, ha]
    by_cases jump : B < d (t + 1)
    · rw [if_pos jump, Finset.card_insert_of_notMem absent, Nat.mul_add, Nat.mul_one]
      omega
    · rw [if_neg jump]
      omega

/-- Leaving the residue class where a(n) and n agree modulo three requires
an increment congruent to two. An even jump divisible by three enters this
class. Charging each entry to the last exit prevents counting it twice. -/
theorem three_entries_charge_exits {b N : ℕ} (hb : 2 ≤ b) (h : b ≤ N) :
    ((Finset.Ioc b N).filter (fun n => n % 2 = 0 ∧ 3 ∣ n ∧ 3 ∣ a (n - 1))).card +
        (if a N % 3 = N % 3 then 0 else 1) ≤
    ((Finset.Ioc b N).filter (fun n => a (n - 1) % 3 = (n - 1) % 3 ∧ d n % 3 = 2)).card +
        (if a b % 3 = b % 3 then 0 else 1) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have hstep := increment (n := t + 1) (by omega)
    have hd := increment_gcd (n := t + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep hd
    have ha : a (t + 1) = a t + d (t + 1) := by rw [hd, hstep]
    have enter (he : (t + 1) % 2 = 0) (hn : 3 ∣ t + 1) (hv : 3 ∣ a t) :
        a t % 3 ≠ t % 3 ∧ a (t + 1) % 3 = (t + 1) % 3 := by
      have hn0 := Nat.mod_eq_zero_of_dvd hn
      have hv0 := Nat.mod_eq_zero_of_dvd hv
      rw [if_pos he] at hd
      have hg0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_gcd hn hv)
      omega
    have leave (old : a t % 3 = t % 3) (new : a (t + 1) % 3 ≠ (t + 1) % 3) :
        d (t + 1) % 3 = 2 := by
      have nonzero : d (t + 1) % 3 ≠ 0 := by
        intro hzero
        have dv := Nat.dvd_of_mod_eq_zero hzero
        rw [hd] at dv
        have left := Nat.mod_eq_zero_of_dvd (dv.trans (Nat.gcd_dvd_left ..))
        have right := Nat.mod_eq_zero_of_dvd (dv.trans (Nat.gcd_dvd_right ..))
        split at left <;> omega
      omega
    have extend : Finset.Ioc b (t + 1) = insert (t + 1) (Finset.Ioc b t) := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [extend, Finset.filter_insert, Finset.filter_insert]
    simp only [Nat.add_sub_cancel]
    by_cases e : (t + 1) % 2 = 0 ∧ 3 ∣ t + 1 ∧ 3 ∣ a t
    · have ⟨old, new⟩ := enter e.1 e.2.1 e.2.2
      simp [e, old, new, Finset.card_insert_of_notMem] at ih ⊢
      omega
    · by_cases old : a t % 3 = t % 3
      · by_cases new : a (t + 1) % 3 = (t + 1) % 3
        · by_cases hres : d (t + 1) % 3 = 2 <;>
            simp [e, old, new, hres, Finset.card_insert_of_notMem] at ih ⊢ <;> omega
        · have hres := leave old new
          simp [e, old, new, hres, Finset.card_insert_of_notMem] at ih ⊢
          omega
      · split_ifs <;> simp_all <;> omega

private theorem affine_diff {n c : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c)
    (h : a (n - 1) = n - 1 + c) :
    d n = if n % 2 = 0 then n.gcd (c - 1) else (n - 2).gcd (c + 1) := by
  unfold d
  rw [increment hn, Nat.add_sub_cancel_left, h]
  split
  · rw [show n - 1 + c = (c - 1) + n by omega, Nat.gcd_add_self_right]
  · rw [show n - 1 + c = (c + 1) + (n - 2) by omega, Nat.gcd_add_self_right]

-- The parity and slope-three estimates are from the parent reduction.
private theorem parity {n : ℕ} (hn : 2 ≤ n) : a n % 2 = n % 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep := increment (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have ho : (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2).gcd (a n) % 2 = 1 := by
      by_contra h
      have he : 2 ∣ (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2).gcd (a n) := Nat.dvd_of_mod_eq_zero (by omega)
      have h₁ := Nat.mod_eq_zero_of_dvd (he.trans (Nat.gcd_dvd_left ..))
      have h₂ := Nat.mod_eq_zero_of_dvd (he.trans (Nat.gcd_dvd_right ..))
      split at h₁ <;> omega
    omega

/-- The gcd divides the distance of the preceding value from three times
the gcd index. This bounds every term by the line of slope three. -/
private theorem upper (n : ℕ) : a n ≤ 3 * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hs : n < 3
    · interval_cases n <;> decide
    let i := if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2
    let g := i.gcd (a n)
    have hstep : a (n + 1) = a n + g := by simpa [g, i] using increment (n := n + 1) (by omega)
    have hx : g ∣ 3 * i := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) 3
    have ha : g ∣ a n := Nat.gcd_dvd_right ..
    by_cases h : a n < 3 * i
    · have := Nat.le_of_dvd (by omega : 0 < 3 * i - a n) (Nat.dvd_sub hx ha)
      have hi : i ≤ n + 1 := by dsimp [i]; split <;> omega
      omega
    · have par := parity (n := n) (by omega)
      dsimp only [i] at hx h
      split at h <;> rename_i e
      · omega
      · rw [if_neg e] at hx
        have odd : 3 * (n + 1 - 2) < a n := by omega
        have := Nat.le_of_dvd (by omega : 0 < a n - 3 * (n + 1 - 2)) (Nat.dvd_sub ha hx)
        omega

/-- A canonical jump fixes both adjacent sequence values at every scale. -/
theorem canonical_reset {r : ℕ} (hr : 7 ≤ r) (record : d (r + 2) = r) :
    r % 2 = 1 ∧ a (r + 1) = 2 * r ∧ a (r + 2) = 3 * r := by
  have step := increment (n := r + 2) (by omega)
  have diff := increment_gcd (n := r + 2) (by omega)
  simp only [Nat.add_sub_cancel, show r+2-1=r+1 by omega] at step diff
  have add : a (r + 2) = a (r + 1) + r := by omega
  have p := parity (n := r + 1) (by omega)
  have q := parity (n := r + 2) (by omega)
  have odd : r % 2 = 1 := by omega
  rw [if_neg (by omega)] at diff
  have div : r ∣ a (r+1) := by have h : r.gcd (a (r+1)) ∣ a (r+1) := Nat.gcd_dvd_right ..; simpa only [← diff, record] using h 
  have even : 2 ∣ a (r+1) := Nat.dvd_of_mod_eq_zero (by omega)
  have coprime : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have both := coprime.mul_dvd_of_dvd_of_dvd even div
  have high := upper (r+1)
  have low := large_jumps_spend_excess (b := 2) (N := r+1) (B := 0) (by omega) (by omega)
  rw [a_2] at low
  have exactVal := Nat.eq_of_dvd_of_lt_two_mul (by omega : a (r+1) ≠ 0) both (by omega)
  exact ⟨odd, by omega, by omega⟩

/-- After a reset, any twin-prime offset encountered before the endpoint
forces all remaining increments in the doubling interval to equal one. -/
theorem unit_after_twin_offset {r b : ℕ} (hr : 7 ≤ r) (record : d (r+2) = r)
    (hb : r+2 ≤ b) (he : b ≤ 2*r)
    (left : (a b-b-1).Prime) (right : (a b-b+1).Prime) :
    ∀ n, b < n → n ≤ 2*r → d n = 1 := by
  obtain ⟨_,_,reset⟩ := canonical_reset hr record
  let c := a b-b
  have budget := large_jumps_spend_excess (b := r+2) (N := b) (B := 0) (by omega) hb
  rw [reset] at budget
  have lower : 2*r-2 ≤ c := by dsimp [c]; omega
  have pc := parity (n := b) (by omega)
  have cpar : c % 2 = 0 := by dsimp [c]; omega
  have start : a b = b+c := by dsimp [c]; omega
  have next (n : ℕ) (hn : b < n) (hend : n ≤ 2*r) (prev : a (n-1) = n-1+c) :
      d n = 1 := by
    rw [affine_diff (by omega) (by omega) prev]
    split <;> rename_i par
    · apply Nat.Coprime.gcd_eq_one
      apply Nat.Coprime.symm
      apply left.coprime_iff_not_dvd.mpr
      change ¬ c-1 ∣ n
      intro dv
      have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega : n ≠ 0) dv (by omega)
      omega
    · apply Nat.Coprime.gcd_eq_one
      apply Nat.Coprime.symm
      apply right.coprime_iff_not_dvd.mpr
      change ¬ c+1 ∣ n-2
      intro dv
      have le := Nat.le_of_dvd (by omega : 0 < n-2) dv
      omega
  have run (n : ℕ) (hn : b ≤ n) : n ≤ 2*r → a n = n+c := by
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => start
    | succ n hn ih =>
      intro hend
      have prev := ih (by omega)
      have one := next (n+1) (by omega) hend (by simpa using prev)
      have ds := increment_gcd (n := n+1) (by omega)
      have st := increment (n := n+1) (by omega)
      simp only [Nat.add_sub_cancel] at ds st
      omega
  intro n hn hend
  exact next n hn hend (run _ (by omega) (by omega))

/-- Count even indices only up to the first twin-prime offset. -/
theorem even_count_at_twin {r b : ℕ} (hr : 7 ≤ r) (record : d (r+2) = r)
    (hb : r+2 ≤ b) (he : b ≤ 2*r)
    (left : (a b-b-1).Prime) (right : (a b-b+1).Prime) :
    (((Finset.Ioc (r+2) (2*r)).filter (fun n => 1 < d n)).filter
      (fun n => n % 2 = 0)).card ≤ b/2 - (r+2)/2 := by
  have unit := unit_after_twin_offset hr record hb he left right
  rw [← Nat.card_Ioc]
  apply Finset.card_le_card_of_injOn (fun n => n/2)
  · intro n hn
    obtain ⟨hn', even⟩ := Finset.mem_filter.mp hn
    obtain ⟨range, jump⟩ := Finset.mem_filter.mp hn'
    obtain ⟨lo, hi⟩ := Finset.mem_Ioc.mp range
    have early : n ≤ b := by by_contra! h; have := unit n h hi; omega
    change n % 2 = 0 at even
    change n/2 ∈ Finset.Ioc ((r+2)/2) (b/2)
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro x hx y hy eq
    have px := (Finset.mem_filter.mp hx).2
    have py := (Finset.mem_filter.mp hy).2
    change x/2 = y/2 at eq
    change x % 2 = 0 at px
    change y % 2 = 0 at py
    omega

/-- Before the twin-prime offset, every even nonunit increment adds at least
two units above the affine baseline. The endpoint value can therefore certify
the count even when the twin-prime offset occurs late in the interval. -/
theorem even_count_from_excess_at_twin {r b : ℕ} (hr : 7 ≤ r) (record : d (r+2) = r)
    (hb : r+2 ≤ b) (he : b ≤ 2*r)
    (left : (a b-b-1).Prime) (right : (a b-b+1).Prime) :
    (((Finset.Ioc (r+2) (2*r)).filter (fun n => 1 < d n)).filter
      (fun n => n % 2 = 0)).card ≤ (a b - (b+2*r-2))/2 := by
  obtain ⟨_,_,reset⟩ := canonical_reset hr record
  have unit := unit_after_twin_offset hr record hb he left right
  let allEven := ((Finset.Ioc (r+2) (2*r)).filter (fun n => 1 < d n)).filter
    (fun n => n % 2 = 0)
  let costly := (Finset.Ioc (r+2) b).filter (fun n => 2 < d n)
  have sub : allEven ⊆ costly := by
    intro n hn
    obtain ⟨hn', par⟩ := Finset.mem_filter.mp hn
    obtain ⟨range,jump⟩ := Finset.mem_filter.mp hn'
    obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp range
    have early : n ≤ b := by by_contra! h; have := unit n h hi; omega
    have eq := increment_gcd (n := n) (by omega)
    rw [if_pos par] at eq
    have dv : d n ∣ a (n-1) := by rw [eq]; exact Nat.gcd_dvd_right ..
    have p := parity (n := n-1) (by omega)
    have ne : d n ≠ 2 := by
      intro htwo
      rw [htwo] at dv
      have := Nat.mod_eq_zero_of_dvd dv
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lo,early⟩, by omega⟩
  have size := Finset.card_le_card sub
  have budget := large_jumps_spend_excess (b := r+2) (N := b) (B := 2) (by omega) hb
  change 2*costly.card + (b-(r+2)) + a (r+2) ≤ a b at budget
  rw [reset] at budget
  change allEven.card ≤ _
  omega

-- A residue potential compensates for inexpensive increments of size 3 and 5.
private def jumpPotential (c : ℕ) : ℕ :=
  ([3,4,5,1,7,3,4,5,1,2,3,4,0,6,2] : List ℕ)[c%15]?.getD 0

private theorem jumpPotential_le (c : ℕ) : jumpPotential c ≤ 7 := by
  have all : ∀ i : Fin 15, jumpPotential i.val ≤ 7 := by decide
  simpa only [jumpPotential,Nat.mod_mod] using all ⟨c%15,Nat.mod_lt _ (by decide)⟩

private theorem charge_step (c j : ℕ) (e : Bool) (hc : 1 ≤ c) (odd : j%2=1)
    (divisor : j ∣ if e then c-1 else c+1) :
    (if e ∧ 1 < j then 5 else 0) + jumpPotential (c+(j-1)) ≤ (j-1)+jumpPotential c := by
  by_cases big : 13 ≤ j
  · have := jumpPotential_le (c+(j-1))
    split <;> omega
  have table : ∀ (i : Fin 15) (m : Fin 13) (b : Bool), m.val%2=1 →
      (3 ∣ m.val → i.val%3 = if b then 1 else 2) →
      (5 ∣ m.val → i.val%5 = if b then 1 else 4) →
      (if b ∧ 1 < m.val then 5 else 0) + jumpPotential (i.val+(m.val-1)) ≤
        (m.val-1)+jumpPotential i.val := by decide
  have d3 (h : 3 ∣ j) : (c%15)%3 = if e then 1 else 2 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 3∣15)]
    have z := Nat.mod_eq_zero_of_dvd (h.trans divisor)
    cases e <;> simp at z ⊢ <;> omega
  have d5 (h : 5 ∣ j) : (c%15)%5 = if e then 1 else 4 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 5∣15)]
    have z := Nat.mod_eq_zero_of_dvd (h.trans divisor)
    cases e <;> simp at z ⊢ <;> omega
  have cert := table ⟨c%15,Nat.mod_lt _ (by decide)⟩ ⟨j,by omega⟩ e odd d3 d5
  simpa only [jumpPotential,Nat.mod_add_mod,Nat.mod_mod] using cert

/-- Across any interval after index 2, five times the number of even nonunit
increments is bounded by the excess above unit growth plus an endpoint correction
between -7 and 7. -/
theorem even_jumps_spend_five {b N : ℕ} (hb : 2≤b) (le : b≤N) :
    5*((Finset.Ioc b N).filter (fun n => n%2=0 ∧ 1<d n)).card +
      (N-b) + a b + jumpPotential (a N-N) ≤ a N + jumpPotential (a b-b) := by
  induction N, le using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    let j := d (t+1)
    let c := a t-t
    have lower := large_jumps_spend_excess (b:=2) (N:=t) (B:=0) (by decide) (by omega)
    rw [a_2] at lower
    have hc : 1 ≤ c := by dsimp [c]; omega
    have value : a t = t+c := by dsimp [c]; omega
    have affine := affine_diff (n:=t+1) (c:=c) (by omega) hc (by simpa using value)
    have dv : j ∣ (if decide ((t+1)%2=0) then c-1 else c+1) := by
      dsimp only [j]
      rw [affine]
      by_cases par : (t+1)%2=0 <;> simp [par,Nat.gcd_dvd_right]
    have src := increment (n:=t+1) (by omega)
    have df := increment_gcd (n:=t+1) (by omega)
    simp only [Nat.add_sub_cancel] at src df
    have eq : a (t+1)=a t+j := by dsimp [j]; omega
    have p := parity (n:=t) (by omega)
    have q := parity (n:=t+1) (by omega)
    have odd : j%2=1 := by omega
    have update : a (t+1)-(t+1) = c+(j-1) := by omega
    have charge := charge_step c j (decide ((t+1)%2=0)) hc odd dv
    have extend : Finset.Ioc b (t+1) = insert (t+1) (Finset.Ioc b t) := by
      ext i; simp only [Finset.mem_Ioc,Finset.mem_insert]; omega
    have fresh : t+1 ∉ ((Finset.Ioc b t).filter (fun n => n%2=0 ∧ 1<d n)) := by simp
    rw [extend, Finset.filter_insert,update]
    change 5*_+(t+1-b)+a b+jumpPotential (c+(j-1)) ≤ a (t+1)+jumpPotential (a b-b)
    change 5*_+(t-b)+a b+jumpPotential c ≤ a t+jumpPotential (a b-b) at ih
    by_cases counted : (t+1)%2=0 ∧ 1<d (t+1)
    · simp only [if_pos counted,Finset.card_insert_of_notMem fresh]
      have hcost : (if decide ((t+1)%2=0) ∧ 1<j then 5 else 0)=5 := by simpa [j] using (if_pos counted : (if (t+1)%2=0 ∧ 1<d (t+1) then 5 else 0)=5)
      rw [hcost] at charge
      omega
    · simp only [if_neg counted]
      have hcost : (if decide ((t+1)%2=0) ∧ 1<j then 5 else 0)=0 := by simpa [j] using (if_neg counted : (if (t+1)%2=0 ∧ 1<d (t+1) then 5 else 0)=0)
      rw [hcost] at charge
      omega

/-- The endpoint correction is uniformly at most seven. -/
theorem even_jumps_excess_bound {b N : ℕ} (hb : 2≤b) (le : b≤N) :
    5*((Finset.Ioc b N).filter (fun n => n%2=0 ∧ 1<d n)).card + (N-b) + a b ≤ a N+7 := by
  have h := even_jumps_spend_five hb le
  have cap := jumpPotential_le (a b-b)
  omega

/-- The largest count allowed by the observed excess and the two endpoint residues. -/
private def evenJumpBudget (r b : ℕ) : ℕ :=
  (a b + jumpPotential (2*r-2) - (b+2*r-2 + jumpPotential (a b-b)))/5

/-- This bounds the whole doubling interval whenever the remaining tail is unit.
Taking b=2r gives the unconditional endpoint bound. -/
theorem even_count_from_mod15 {r b : ℕ} (hr : 7≤r) (record : d (r+2)=r)
    (hb : r+2≤b) (tail : ∀ n, b<n → n≤2*r → d n=1) :
    (((Finset.Ioc (r+2) (2*r)).filter (fun n => 1<d n)).filter
      (fun n => n%2=0)).card ≤ evenJumpBudget r b := by
  have incl : (((Finset.Ioc (r+2) (2*r)).filter (fun n => 1<d n)).filter
      (fun n => n%2=0)) ⊆ ((Finset.Ioc (r+2) b).filter (fun n => n%2=0 ∧ 1<d n)) := by
    intro n mem
    obtain ⟨s,even⟩ := Finset.mem_filter.mp mem
    obtain ⟨inI,jump⟩ := Finset.mem_filter.mp s
    obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp inI
    have early : n≤b := by by_contra! later; have := tail n later hi; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lo,early⟩,even,jump⟩
  apply (Finset.card_le_card incl).trans
  obtain ⟨_,_,reset⟩ := canonical_reset hr record
  have bound := even_jumps_spend_five (by omega : 2≤r+2) hb
  rw [reset,show 3*r-(r+2)=2*r-2 by omega] at bound
  unfold evenJumpBudget
  omega

/-- Within k steps of a canonical jump, the gcd divides a nonzero distance
from three times its index. The distance is at most 2k+7, independently of r. -/
theorem post_record_jump_bound {r k : ℕ} (hr : 7 ≤ r) (record : d (r+2) = r)
    (hk : 1 ≤ k) : d (r+2+k) ≤ 2*k+7 := by
  obtain ⟨_,_,reset⟩ := canonical_reset hr record
  let n := r+2+k
  let prev := a (n-1)
  have lo : r+2 ≤ n-1 := by dsimp [n]; omega
  have low := large_jumps_spend_excess (b := r+2) (N := n-1) (B := 0) (by omega) lo
  rw [reset] at low
  have high := upper (n-1)
  have q := parity (n := n-1) (by omega)
  have eq := increment_gcd (n := n) (by omega)
  let i := if n%2=0 then n else n-2
  change d n = i.gcd prev at eq
  have di : d n ∣ 3*i := by rw [eq]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) 3
  have dv : d n ∣ prev := by rw [eq]; exact Nat.gcd_dvd_right ..
  have shape : i = n ∨ (i = n-2 ∧ n%2=1) := by dsimp [i]; split <;> omega
  change d n ≤ 2*k+7
  have same : n = r+2+k := rfl
  change prev ≤ 3*(n-1) at high
  change prev%2 = (n-1)%2 at q
  change 0 * _ + (n-1-(r+2)) + 3*r ≤ prev at low
  by_cases h : prev < 3*i
  · have bound := Nat.le_of_dvd (by omega : 0 < 3*i-prev) (Nat.dvd_sub di dv)
    rcases shape with h | ⟨h,_⟩ <;> omega
  · have strict : 3*i < prev := by rcases shape with h | ⟨h,odd⟩ <;> omega
    have bound := Nat.le_of_dvd (by omega : 0 < prev-3*i) (Nat.dvd_sub dv di)
    rcases shape with h | ⟨h,_⟩ <;> omega

/-- The first floor((B-7)/2) steps cannot contain a jump larger than B.
Only excess accumulated after those steps needs to be charged to large jumps. -/
theorem large_jumps_spend_suffix {r B : ℕ} (hr : 7 ≤ r) (record : d (r+2) = r) :
    let start := min (2*r) (r+2+(B-7)/2)
    B * ((Finset.Ioc (r+2) (2*r)).filter (fun n => B < d n)).card +
      (2*r-start) + a start ≤ a (2*r) := by
  let start := min (2*r) (r+2+(B-7)/2)
  have l : r+2 ≤ start := le_min (by omega) (by omega)
  have u : start ≤ 2*r := min_le_left ..
  have p : start ≤ r+2+(B-7)/2 := min_le_right ..
  have eq : (Finset.Ioc (r+2) (2*r)).filter (fun n => B < d n) =
      (Finset.Ioc start (2*r)).filter (fun n => B < d n) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨lo,hi⟩,hit⟩
      refine ⟨⟨?_,hi⟩, hit⟩
      have hk : 1 ≤ n-(r+2) := by omega
      have bound := post_record_jump_bound hr record hk
      rw [show r+2+(n-(r+2))=n by omega] at bound
      omega
    · rintro ⟨⟨lo,hi⟩,hit⟩
      exact ⟨⟨by omega,hi⟩,hit⟩
  change B * _ + (2*r-start) + a start ≤ a (2*r)
  rw [eq]
  exact large_jumps_spend_excess (by omega) u

private theorem gcd_hit {x y : ℕ} (hx : 0 < x) :
    1 < x.gcd y ↔ ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  constructor
  · intro hg
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := x.gcd y) (by omega)
    exact ⟨p, hp, hd.trans (Nat.gcd_dvd_left ..), hd.trans (Nat.gcd_dvd_right ..)⟩
  · rintro ⟨p, hp, hx', hy'⟩
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx)
      (Nat.dvd_gcd hx' hy'))

theorem event_test {n c : ℕ} (hn : 3 ≤ n) (hc : 1 ≤ c)
    (h : a (n - 1) = n - 1 + c) : 1 < d n ↔ (if n % 2 = 0 then ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ c - 1
  else ∃ p : ℕ, p.Prime ∧ p ∣ n - 2 ∧ p ∣ c + 1) := by
  rw [affine_diff (by omega) hc h]
  split <;> exact gcd_hit (by omega)

/-- These are exactly the arithmetic progressions used by the sparse scan.
The even candidate is 0 mod 2p and the odd candidate is p+2 mod 2p. -/
theorem hits_progression {n c : ℕ} (hn : 3 ≤ n) (hc : 2 ≤ c) (even : c % 2 = 0) :
    (if n % 2 = 0 then ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ c - 1
  else ∃ p : ℕ, p.Prime ∧ p ∣ n - 2 ∧ p ∣ c + 1) ↔
    (∃ p k : ℕ, p.Prime ∧ p ∣ c-1 ∧ n = 2*p*k) ∨
    (∃ p k : ℕ, p.Prime ∧ p ∣ c+1 ∧ n = 2*p*k + (p+2)) := by
  have factor_odd {p v : ℕ} (hv : v % 2 = 1) (h : p ∣ v) : p % 2 = 1 := by
    by_contra hne
    have htwo : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.mod_eq_zero_of_dvd (htwo.trans h)
    omega
  constructor
  · intro hit
    split at hit <;> rename_i par
    · obtain ⟨p, hp, ⟨m, hm⟩, hc'⟩ := hit
      have hpodd := factor_odd (by omega : (c-1) % 2 = 1) hc'
      have hmod : m % 2 = 0 := by simpa [hm, Nat.mul_mod, hpodd] using par
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
      refine Or.inl ⟨p, k, hp, hc', ?_⟩
      rw [hm, hk]
      ring
    · obtain ⟨p, hp, ⟨m, hm⟩, hc'⟩ := hit
      have hpodd := factor_odd (by omega : (c+1) % 2 = 1) hc'
      have hmod : m % 2 = 1 := by
        have hnm : (n-2) % 2 = 1 := by omega
        simpa [hm, Nat.mul_mod, hpodd] using hnm
      have hk : m = 2*(m/2) + 1 := by omega
      refine Or.inr ⟨p, m/2, hp, hc', ?_⟩
      calc
        n = p*m + 2 := by omega
        _ = p*(2*(m/2)+1) + 2 := congrArg (fun z => p*z+2) hk
        _ = 2*p*(m/2) + (p+2) := by ring
  · rintro (⟨p,k,hp,hc',rfl⟩ | ⟨p,k,hp,hc',rfl⟩)
    · have hpar : (2*p*k) % 2 = 0 := by simp [Nat.mul_assoc]
      rw [if_pos hpar]
      exact ⟨p, hp, ⟨2*k, by ring⟩, hc'⟩
    · have hpodd := factor_odd (by omega : (c+1) % 2 = 1) hc'
      have base : (2*p*k) % 2 = 0 := by simp [Nat.mul_assoc]
      have hpar : (2*p*k+(p+2)) % 2 ≠ 0 := by omega
      rw [if_neg hpar]
      refine ⟨p, hp, ⟨2*k+1, ?_⟩, hc'⟩
      rw [show 2*p*k+(p+2)-2 = 2*p*k+p by omega]
      ring


private theorem no_multiple {l u k m : ℕ} (hm : 0 < m) (same : l/m = u/m)
    (lower : l < m*k) (upper : m*k ≤ u) : False := by
  have hk : k ≤ u/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using upper)
  have hl : l/m < k := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using lower)
  omega

private theorem skips {b t c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (par : c%2=0)
    (gap : ((∀ p ∈ (c-1).primeFactors, b/(2*p) = (t-1)/(2*p)) ∧
      (∀ p ∈ (c+1).primeFactors, (b+(p-2))/(2*p) = (t-1+(p-2))/(2*p)))) {n : ℕ} (hn : b < n) (hnt : n < t) : ¬ (if n % 2 = 0 then ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ c - 1
  else ∃ p : ℕ, p.Prime ∧ p ∣ n - 2 ∧ p ∣ c + 1) := by
  intro hit
  rcases (hits_progression (by omega) hc par).mp hit with ⟨p,k,hp,hdiv,eq⟩ | ⟨p,k,hp,hdiv,eq⟩
  · have same := gap.1 p (Nat.mem_primeFactors.mpr ⟨hp,hdiv,by omega⟩)
    exact no_multiple (k := k) (by have := hp.two_le; omega) same (by omega) (by omega)
  · have same := gap.2 p (Nat.mem_primeFactors.mpr ⟨hp,hdiv,by omega⟩)
    have hp' := hp.two_le
    have eq' : n + (p-2) = 2*p*(k+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact no_multiple (k := k+1) (by omega) same (by omega) (by omega)

private theorem fold_certificate {A B : Type*} (P : A → Prop) (f : A → B → Option A)
    (advance : ∀ s b v, P s → f s b = some v → P v) (xs : List B) {s u : A}
    (hs : P s) (h : xs.foldlM f s = some u) : P u := by
  induction xs generalizing s with
  | nil =>
    change some s = some u at h
    exact Option.some.inj h ▸ hs
  | cons t xs ih =>
    cases hnext : f s t with
    | none => simp [List.foldlM,hnext] at h
    | some v => exact ih (advance s t v hs hnext) (by simpa [List.foldlM,hnext] using h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
/-- Every recorded index in this finite range satisfies the parent's strict
bound. Equal quotients at the endpoints certify entire gaps between events. -/
theorem canonical_even_prefix (r : ℕ) (lo : 661 ≤ r) (hi : r ≤ 4194304)
    (record : d (r+2) = r) :
    (((Finset.Ioc (r+2) (2*r)).filter (fun n => 1 < d n)).filter
      (fun n => n%2=0)).card < 2*((r-2)/(2*(4*r+1).sqrt))/3 := by
  let St := ℕ × ℕ × List ℕ × List ℕ
  let clear (b t c : ℕ) := ((∀ p ∈ (c-1).primeFactors, b/(2*p) = (t-1)/(2*p)) ∧
      (∀ p ∈ (c+1).primeFactors, (b+(p-2))/(2*p) = (t-1+(p-2))/(2*p)))
  let advance (s : St) (t : ℕ) : Option St :=
    if 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ s.2.1%2=0 ∧ s.1 < t ∧ clear s.1 t s.2.1 then
      let g := if t%2=0 then t.gcd (s.2.1-1) else (t-2).gcd (s.2.1+1)
      some ⟨t,s.2.1+g-1,if t%2=0 ∧ 1<g then t::s.2.2.1 else s.2.2.1,
              if 661≤t-2 ∧ g=t-2 then t::s.2.2.2 else s.2.2.2⟩
    else none
  let Sound (s : St) : Prop := a s.1 = s.1 + s.2.1 ∧
    (∀ n, 2 < n → n ≤ s.1 → n%2=0 → 1 < d n → n ∈ s.2.2.1) ∧
    (∀ n, 2 < n → n ≤ s.1 → 661 ≤ n-2 → d n=n-2 → n ∈ s.2.2.2)
  have advance_sound {s u : St} (hs : Sound s) {t : ℕ}
      (had : advance s t = some u) : Sound u := by
    dsimp only [advance] at had
    split at had
    · rename_i guard
      obtain ⟨hb,hc,hpar,hbt,hgap⟩ := guard
      have step (n : ℕ) (hn : 3 ≤ n) : 1 ≤ d n ∧ a n = a (n-1)+d n := by
        have hrec := increment (n:=n) (by omega)
        have pos : 0 < (if n%2=0 then n else n-2).gcd (a (n-1)) := by
          apply Nat.gcd_pos_of_pos_left
          split <;> omega
        unfold d; omega
      have run : ∀ j, s.1 ≤ j → j < t → a j = j + s.2.1 := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => exact fun _ => hs.1
        | succ j hj ih =>
          intro hlt
          have hprev := ih (by omega)
          have htest := event_test (n:=j+1) (c:=s.2.1) (by omega) (by omega) (by simpa using hprev)
          have no := skips hb hc hpar hgap (n:=j+1) (by omega) hlt
          have le : d (j+1) ≤ 1 := by by_contra! bad; exact no (htest.mp bad)
          have add := step (j+1) (by omega)
          simp only [Nat.add_sub_cancel] at add
          omega
      have unit (n : ℕ) (low : s.1<n) (high : n<t) : d n=1 := by
        have test := event_test (n:=n) (c:=s.2.1) (by omega) (by omega) (run (n-1) (by omega) (by omega))
        have no := skips hb hc hpar hgap low high
        have le : d n ≤ 1 := by by_contra! bad; exact no (test.mp bad)
        have add := step n (by omega)
        omega
      have last := run (t-1) (by omega) (by omega)
      have g := affine_diff (n:=t) (c:=s.2.1) (by omega) (by omega) last
      simp only [Option.some.injEq] at had
      subst u
      dsimp only [Sound]
      rw [← g]
      refine ⟨?_,?_,?_⟩
      · have add := step t (by omega)
        omega
      · intro n hn hnt he hj
        by_cases atEnd : n = t
        · subst n; simp [he,hj]
        · have older : n ≤ s.1 := by by_contra! newer; have := unit n newer (by omega); omega
          have keep := hs.2.1 n hn older he hj
          split <;> first | exact List.mem_cons_of_mem _ keep | exact keep
      · intro n hn hnt hr hj
        by_cases atEnd : n = t
        · subst n; simp [hr,hj]
        · have older : n ≤ s.1 := by by_contra! newer; have := unit n newer (by omega); omega
          have keep := hs.2.2 n hn older hr hj
          split <;> first | exact List.mem_cons_of_mem _ keep | exact keep
    · contradiction
  let start : St := ⟨2,2,[],[]⟩
  let finish : St := ⟨2097152,2860770,[1431006,1430940,1430934,1430930,1430928,1430892,1430890,1430880,1430876,1430862,1430858,1430856,1430854,1429578,1429554,1429552,1429536,1429530,1429518,1429512,1429482,1429314,1428750,1428684,1428680,1428678,1428672,1428144,1428140,1428138,1428132,1428130,1428120,1428112,1428102,1428096,1428090,1427964,1427960,1427952,1427950,1427946,1427944,1427934,1427776,1427766,1427760,713888,713874,713870,713868,713862,713850,713838,357042,357038,357016,357006,357004,356934,356930,356922,356918,356902,356892,356890,356874,356862,356646,356640,356628,356624,356268,356250,356048,356044,356028,356024,355964,355950,355948,355914,355910,355902,355894,355866,355818,355812,355810,355800,355796,355728,177876,177870,89076,89052,89050,88878,88868,88854,88830,88826,88818,88812,88810,88808,44400,44396,44394,44390,44388,22386,22362,22326,22308,22302,22294,22068,22066,22050,10992,10990,10914,10910,10908,10904,5496,5474,5466,5460,5436,5430,2712,2710,2706,2682,2680,2676,2674,1326,348,342,340,318,156,150,66,60,48,24,20,18,6],[1427751,713835,355725,177843,88803,44385,22041,10893,5421,2661,1323,663]⟩
  let stops : List ℕ := [5,6,9,15,17,18,20,24,45,47,48,51,60,66,79,141,150,156,315,317,318,340,342,343,348,663,1323,1326,1339,2661,2667,2674,2675,2676,2680,2682,2705,2706,2710,2711,2712,5421,5430,5436,5441,5455,5460,5466,5474,5491,5496,10893,10904,10908,10910,10914,10983,10990,10991,10992,11007,11013,11041,22041,22050,22066,22068,22294,22297,22302,22307,22308,22321,22326,22357,22362,22386,44385,44387,44388,44390,44394,44396,44400,44403,88803,88808,88810,88811,88812,88817,88818,88826,88830,88849,88854,88868,88877,88878,89050,89052,89076,177843,177861,177870,177876,355725,355727,355728,355747,355796,355800,355807,355810,355811,355812,355817,355818,355861,355866,355887,355894,355897,355902,355903,355910,355913,355914,355948,355950,355964,356024,356028,356044,356048,356241,356250,356267,356268,356624,356628,356631,356640,356646,356857,356862,356873,356874,356883,356890,356892,356902,356918,356922,356930,356934,357004,357006,357007,357011,357016,357021,357038,357042,713835,713837,713838,713841,713849,713850,713857,713862,713868,713870,713874,713888,1427751,1427760,1427766,1427769,1427776,1427934,1427944,1427945,1427946,1427950,1427952,1427960,1427964,1427967,1428085,1428090,1428096,1428097,1428102,1428112,1428117,1428120,1428130,1428131,1428132,1428135,1428137,1428138,1428140,1428144,1428672,1428677,1428678,1428680,1428684,1428699,1428709,1428745,1428750,1429314,1429473,1429481,1429482,1429512,1429517,1429518,1429521,1429530,1429536,1429549,1429552,1429553,1429554,1429573,1429578,1430854,1430856,1430857,1430858,1430862,1430876,1430877,1430879,1430880,1430890,1430892,1430928,1430930,1430934,1430940,1430983,1431003,1431006,2097152]
  have initial : Sound start := by
    refine ⟨a_2, ?_, ?_⟩ <;> intro n hn htop <;> change n ≤ 2 at htop <;> omega
  have evaluated : stops.foldlM advance start = some finish := by
    dsimp only [stops, advance, start, finish, clear, St]
    decide +kernel
  let finishNext : St := ⟨8388608,11461140,[5732916,5732914,5732910,5732898,5732796,5732790,5732784,5732782,5731812,5731810,5731800,5731794,5731776,5731774,5731584,5731580,5731578,5731572,5731434,5731430,5731422,5731418,5731410,5731404,5731386,5731380,5731362,5731360,5731356,5731352,5731334,5731320,5731316,5731284,5731280,5731272,5731266,5731262,5731184,5731076,5731068,5731062,5731044,5731040,5730972,5730970,5730966,5730960,5730952,5728764,5728728,5728722,5728720,5728718,5727570,5727378,5727376,5725650,5725620,5725590,5725576,5725530,5725524,5725520,5725510,5725500,5725496,5725482,5725470,5725464,5725460,5725458,2863750,2863746,2863742,2863698,2863692,2863686,2863614,2863602,2863578,2862730,2862678,2862672,2862636,2862630,2862624,2862622,2862618,2862612,2862610,2861166,2861160,2861152,2861142,2861140,2861136,2861134,2861124,2861120,2861110,2861100,2861088,2861082,2861080,2861078,2861076,2861046,2861004,2860998,2860994,2860962,2860950,2860946,2860944,2860940,2860932,2860930,2860926,2860920,2860914,2860866,2860854,2860850,2860848,2860844,2860840,2860830,2860818,2860814,2860794,2860790] ++ finish.2.2.1,
    [5725455,2860773] ++ finish.2.2.2⟩
  let nextStops : List ℕ := [2860773,2860783,2860790,2860794,2860814,2860818,2860827,2860830,2860840,2860844,2860848,2860850,2860854,2860866,2860903,2860907,2860913,2860914,2860920,2860926,2860927,2860930,2860932,2860940,2860944,2860946,2860950,2860957,2860962,2860994,2860998,2861003,2861004,2861007,2861041,2861046,2861075,2861076,2861078,2861080,2861081,2861082,2861087,2861088,2861091,2861100,2861110,2861120,2861124,2861133,2861134,2861136,2861140,2861142,2861152,2861155,2861160,2861166,2862610,2862612,2862618,2862622,2862624,2862630,2862631,2862636,2862672,2862678,2862693,2862730,2863565,2863567,2863578,2863599,2863602,2863614,2863686,2863692,2863695,2863697,2863698,2863707,2863742,2863746,2863750,2863751,5725455,5725457,5725458,5725460,5725464,5725469,5725470,5725477,5725481,5725482,5725496,5725497,5725500,5725510,5725520,5725524,5725529,5725530,5725576,5725590,5725619,5725620,5725641,5725650,5727376,5727378,5727570,5728718,5728720,5728721,5728722,5728727,5728728,5728764,5730952,5730960,5730966,5730970,5730972,5731025,5731035,5731040,5731044,5731057,5731062,5731067,5731068,5731076,5731184,5731262,5731266,5731267,5731272,5731280,5731284,5731316,5731317,5731319,5731320,5731334,5731352,5731356,5731360,5731362,5731371,5731380,5731386,5731404,5731409,5731410,5731417,5731418,5731422,5731430,5731434,5731437,5731567,5731572,5731577,5731578,5731580,5731584,5731774,5731776,5731793,5731794,5731797,5731800,5731805,5731810,5731812,5732763,5732782,5732784,5732790,5732796,5732897,5732898,5732907,5732910,5732914,5732916,5732929,8388608]
  have nextEvaluated : nextStops.foldlM advance finish = some finishNext := by
    dsimp only [nextStops, advance, finish, finishNext, clear, St]
    decide +kernel
  have counted : ∀ j ∈ finishNext.2.2.2.toFinset, j-2 ≤ 4194304 →
      (finishNext.2.2.1.toFinset.filter (fun n => j<n ∧ n≤2*(j-2))).card <
        2*((j-2-2)/(2*(4*(j-2)+1).sqrt))/3 := by
    dsimp only [finishNext, finish, St]
    decide +kernel
  have intermediate := fold_certificate Sound advance (fun _ _ _ hs h => advance_sound hs h)
    stops initial evaluated
  have sound := fold_certificate Sound advance (fun _ _ _ hs h => advance_sound hs h)
    nextStops intermediate nextEvaluated
  have hr := sound.2.2 (r+2) (by omega) (by change r+2≤8388608; omega) (by omega)
    (by simpa using record)
  have hbound := counted (r+2) (by simpa using hr) (by omega)
  simp only [Nat.add_sub_cancel] at hbound
  refine lt_of_le_of_lt (Finset.card_le_card ?_) hbound
  intro n h
  obtain ⟨h',he⟩ := Finset.mem_filter.mp h
  obtain ⟨range,hj⟩ := Finset.mem_filter.mp h'
  obtain ⟨left,right⟩ := Finset.mem_Ioc.mp range
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (sound.2.1 n (by omega)
    (by change n≤8388608; omega) he hj), left, right⟩

/-- After discharging records with an affordable twin-prime offset, bound the exceptional exits from the zero offset residue modulo three.
They require a jump congruent to two and are allowed at either parity. -/
def H1 : Prop := ∀ r : ℕ, 4194305 ≤ r → d (r + 2) = r →
  let limit := 2 * ((r - 2) / (2 * (4 * r + 1).sqrt)) / 3
  limit ≤ evenJumpBudget r (2*r) →
  (∀ b : ℕ, r + 2 ≤ b → b ≤ 2*r → (a b-b-1).Prime → (a b-b+1).Prime →
    limit ≤ min (b/2-(r+2)/2) (min ((a b-(b+2*r-2))/2) (evenJumpBudget r b))) →
  ((Finset.Ioc (r + 2) (2 * r)).filter (fun n =>
    a (n - 1) % 3 = (n - 1) % 3 ∧ d n % 3 = 2)).card +
    (if r % 3 = 1 then 0 else 1) ≤ limit / 2

/-- For remaining records and indices, pick a sieve cutoff. Only primes up to the cutoff
must be tested individually. The endpoint excess pays for all larger jumps. -/
def H2 : Prop := ∀ r : ℕ, 4194305 ≤ r → d (r + 2) = r →
  let limit := 2 * ((r - 2) / (2 * (4 * r + 1).sqrt)) / 3
  limit ≤ evenJumpBudget r (2*r) →
  (∀ b : ℕ, r + 2 ≤ b → b ≤ 2*r → (a b-b-1).Prime → (a b-b+1).Prime →
    limit ≤ min (b/2-(r+2)/2) (min ((a b-(b+2*r-2))/2) (evenJumpBudget r b))) →
  ∃ B : ℕ, 0 < B ∧
    let start := min (2*r) (r+2+(B-7)/2)
    let excess := a (2*r) - ((2*r-start) + a start)
    ((Finset.Ioc (r + 2) (2 * r)).filter (fun n =>
      n % 2 = 0 ∧ ¬ (3 ∣ n ∧ 3 ∣ a (n - 1)) ∧
      ∃ p ∈ Finset.Icc 2 B, p.Prime ∧ p ≠ 3 ∧ p ∣ n ∧ p ∣ a (n - 1))).card +
      excess / B < limit - limit / 2

theorem main : H1 → H2 → OMA.R_OeisA166944_conjecture_R2.H1 := by
  intro hthree hsmall r hr hcanonical
  by_cases small : r ≤ 4194304
  · exact canonical_even_prefix r hr small hcanonical
  have largeRecord : 4194305 ≤ r := by omega
  let window := Finset.Ioc (r + 2) (2 * r)
  let limit := 2 * ((r - 2) / (2 * (4 * r + 1).sqrt)) / 3
  obtain ⟨_,_,reset⟩ := canonical_reset (by omega) hcanonical
  by_cases total : limit ≤ evenJumpBudget r (2*r)
  swap
  · exact lt_of_le_of_lt (even_count_from_mod15 (by omega) hcanonical (b:=2*r) (by omega) (by intros; omega)) (Nat.lt_of_not_ge total)
  by_cases hard : ∀ b : ℕ, r + 2 ≤ b → b ≤ 2*r → (a b-b-1).Prime → (a b-b+1).Prime →
      limit ≤ min (b/2-(r+2)/2) (min ((a b-(b+2*r-2))/2) (evenJumpBudget r b))
  case neg =>
    push Not at hard
    obtain ⟨b,lo,hi,left,right,smallBound⟩ := hard
    exact lt_of_le_of_lt (le_min (even_count_at_twin (by omega) hcanonical lo hi left right)
      (le_min (even_count_from_excess_at_twin (by omega) hcanonical lo hi left right)
        (even_count_from_mod15 (by omega) hcanonical lo (unit_after_twin_offset (by omega) hcanonical lo hi left right)))) smallBound
  let three := window.filter (fun n => n % 2 = 0 ∧ 3 ∣ n ∧ 3 ∣ a (n - 1))
  have bound_three : three.card ≤ limit / 2 := by
    have hcharge := three_entries_charge_exits (b := r + 2) (N := 2 * r) (by omega) (by omega)
    have hquota := hthree r largeRecord hcanonical total hard
    have init : (if a (r+2)%3 = (r+2)%3 then 0 else 1 : ℕ) =
        (if r%3 = 1 then 0 else 1) := by rw [reset]; split_ifs <;> omega
    rw [init] at hcharge
    exact (Nat.le_add_right three.card _).trans (hcharge.trans hquota)
  obtain ⟨B, hB, bound_small⟩ := hsmall r largeRecord hcanonical total hard
  let small := window.filter (fun n => n % 2 = 0 ∧ ¬ (3 ∣ n ∧ 3 ∣ a (n - 1)) ∧
    ∃ p ∈ Finset.Icc 2 B, p.Prime ∧ p ≠ 3 ∧ p ∣ n ∧ p ∣ a (n - 1))
  let start := min (2*r) (r+2+(B-7)/2)
  let excess := a (2*r) - ((2*r-start) + a start)
  change small.card + excess / B < limit - limit / 2 at bound_small
  let large := window.filter (fun n => B < d n)
  have bound_large : large.card ≤ excess / B := by
    apply (Nat.le_div_iff_mul_le hB).mpr
    have hs := large_jumps_spend_suffix (B := B) (by omega) hcanonical
    change B * large.card + (2*r-start) + a start ≤ a (2*r) at hs
    rw [Nat.mul_comm]
    dsimp only [excess]
    omega
  let marked := (window.filter (fun n => 1 < d n)).filter (fun n => n % 2 = 0)
  have cover : marked ⊆ (three ∪ small) ∪ large := by
    intro n hn
    obtain ⟨hn', he⟩ := Finset.mem_filter.mp hn
    obtain ⟨hw, hj⟩ := Finset.mem_filter.mp hn'
    have lower := (Finset.mem_Ioc.mp hw).1
    have hd : d n = n.gcd (a (n - 1)) := by rw [increment_gcd (by omega), if_pos he]
    simp only [Finset.mem_union]
    by_cases h3 : 3 ∣ n ∧ 3 ∣ a (n - 1)
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hw, he, h3⟩))
    by_cases hbig : B < d n
    · exact Or.inr (Finset.mem_filter.mpr ⟨hw, hbig⟩)
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := d n) (by omega)
    have hi := Nat.le_of_dvd (by omega : 0 < d n) hpd
    rw [hd] at hpd
    have left := hpd.trans (Nat.gcd_dvd_left n (a (n - 1)))
    have right := hpd.trans (Nat.gcd_dvd_right n (a (n - 1)))
    have hne : p ≠ 3 := by rintro rfl; exact h3 ⟨left, right⟩
    exact Or.inl (Or.inr (Finset.mem_filter.mpr
      ⟨hw, he, h3, p, Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩, hp, hne, left, right⟩))
  have counts := (Finset.card_le_card cover).trans (Finset.card_union_le (three ∪ small) large)
  have pair := Finset.card_union_le three small
  change marked.card < limit
  omega

end OMA.R_OeisA166944_conjecture_R2_H1_R1
