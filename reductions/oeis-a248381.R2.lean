import OMAStatements.S_oeis_a248381

/-!
# Reducing the multiple-of-three conjecture for A247665

Amarnath Murthy observed in OEIS A247665 that every power of two appears in the computed terms and suggested this holds in general. In fact every
positive power of every prime appears. If a prime power stays unused, any term divisible
by that prime is bounded by the unused power, by the greedy choice. Since the terms are
distinct, there are then only finitely many such terms. Once they leave the coprimality
window, the unused power bounds every new term, contradicting distinctness again.

Thus every 3-hit has a next hit. Coprimality gives the lower bound 2(i+1) ≤ j+1 for
consecutive hits i,j. The two hypotheses give a strict upper bound 3(i+1) and divisibility
by i+1, forcing j=2i+1. The initial hit at 28 is verified by a finite greedy certificate.

Sources: https://oeis.org/A247665 and https://oeis.org/A248381.
-/

namespace OMA.R_oeis_a248381_R2
open OMA.S_oeis_a248381

private theorem list_prod_support (L : List Nat) (pos : ∀ x ∈ L, 0 < x) :
    0 < L.prod ∧ ∀ x ∈ L, x ∣ L.prod := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    have ⟨hp, hd⟩ := ih (fun z hz => pos z (by simp [hz]))
    constructor
    · exact Nat.mul_pos (pos y (by simp)) hp
    · intro z hz
      cases List.mem_cons.mp hz with
      | inl h => subst z; exact Nat.dvd_mul_right _ _
      | inr h => exact Nat.dvd_trans (hd z h) (Nat.dvd_mul_left _ _)

private theorem ready (L : List Nat) (pos : ∀ x ∈ L, 0 < x) :
    2 ≤ next L ∧ next L ∉ L ∧
      ∀ j : Nat, j < L.length → L.length + 1 ≤ 2 * (j + 1) →
        Nat.Coprime (next L) (L.getD j 0) := by
  let choices : Set ℕ := {m | 2 ≤ m ∧ m ∉ L ∧ ∀ j, j < L.length →
    L.length + 1 ≤ 2 * (j + 1) → Nat.Coprime m (L.getD j 0)}
  change sInf choices ∈ choices
  apply Nat.sInf_mem
  obtain ⟨hp, hd⟩ := list_prod_support L pos
  refine ⟨L.prod + 1, by omega, ?_, ?_⟩
  · intro h
    have := Nat.le_of_dvd hp (hd _ h)
    omega
  · intro j hj _
    have he : L.getD j 0 = L[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [he]
    apply Nat.eq_one_of_dvd_one
    have gd := Nat.dvd_trans (Nat.gcd_dvd_right (L.prod + 1) L[j]) (hd _ (List.getElem_mem hj))
    exact (Nat.dvd_add_iff_right gd).mpr (Nat.gcd_dvd_left _ _)

private theorem positive (k : Nat) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    intro x hx
    cases List.mem_append.mp hx with
    | inl h => exact ih x h
    | inr h =>
      have he : x = next (terms k) := List.mem_singleton.mp h
      have := (ready (terms k) ih).1
      omega

private theorem len (k : Nat) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem entry (k j : Nat) (hjk : j ≤ k) :
    (terms k).getD j 0 = a (j + 1) := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ k ih =>
    by_cases hj : j ≤ k
    · have hlen : j < (terms k).length := by rw [len]; omega
      simpa only [terms, List.getD_eq_getElem?_getD, List.getElem?_append_left hlen] using ih hj
    · have he : j = k + 1 := by omega
      subst j
      simp [a, terms, List.getD_eq_getElem?_getD, len]

private theorem greedy_bounds (L : List Nat) (m : Nat) (witness :
    2 ≤ m ∧ m ∉ L ∧ ∀ j, j < L.length → L.length + 1 ≤ 2*(j+1) → Nat.Coprime m (L.getD j 0)) :
    2 ≤ next L ∧ next L ∉ L ∧ (∀ j, j < L.length → L.length + 1 ≤ 2*(j+1) →
      Nat.Coprime (next L) (L.getD j 0)) ∧ next L ≤ m := by
  let choices : Set ℕ := {x | 2 ≤ x ∧ x ∉ L ∧ ∀ j, j < L.length → L.length + 1 ≤ 2*(j+1) →
      Nat.Coprime x (L.getD j 0)}
  have hm : m ∈ choices := witness
  obtain ⟨two, fresh, cop⟩ := Nat.sInf_mem (show choices.Nonempty from ⟨m,hm⟩)
  exact ⟨two, fresh, cop, Nat.sInf_le hm⟩

/-- Distinct positive-index terms eventually exceed every finite bound. -/
private theorem eventually_above {f : Nat → Nat}
    (distinct : ∀ i j, 0 < i → i < j → f i ≠ f j) (B : Nat) :
    ∃ K, ∀ i, K < i → B < f i := by
  have avoids (v : Nat) : ∃ K, ∀ i, K < i → f i ≠ v := by
    by_cases h : ∃ i, 0 < i ∧ f i = v
    · obtain ⟨k,hk,e⟩ := h
      exact ⟨k,fun i hi he => distinct k i hk hi (e.trans he.symm)⟩
    · exact ⟨0,fun i hi he => h ⟨i,hi,he⟩⟩
  induction B with
  | zero =>
    obtain ⟨k,hk⟩ := avoids 0
    exact ⟨k,fun i hi => Nat.pos_of_ne_zero (hk i hi)⟩
  | succ b ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := avoids (b+1)
    exact ⟨k+l,fun i hi => by have := hk i (by omega); have := hl i (by omega); omega⟩

/-- If m is missing, a term carrying p is bounded by m; and after the last
such term has left the window every subsequent term is bounded by m. -/
private theorem forced_occurrence {f : Nat → Nat} {p m : Nat}
    (distinct : ∀ i j, 0 < i → i < j → f i ≠ f j)
    (at_hit : (∀ i, 0 < i → f i ≠ m) → ∀ i, 1 < i → p ∣ f i → f i ≤ m)
    (after : (∀ i, 0 < i → f i ≠ m) → ∀ K, (∀ i, K < i → ¬ p ∣ f i) →
      f (2*K+2) ≤ m) : ∃ i, 0 < i ∧ f i = m := by
  apply Classical.byContradiction
  intro none
  have miss : ∀ i, 0 < i → f i ≠ m := fun i hi he => none ⟨i,hi,he⟩
  obtain ⟨K,hK⟩ := eventually_above distinct m
  have last (i : Nat) (hi : K+1 < i) : ¬ p ∣ f i := by
    intro h
    exact Nat.not_lt_of_ge (at_hit miss i (by omega) h) (hK i (by omega))
  have small := after miss (K+1) last
  exact Nat.not_lt_of_ge small (hK _ (by omega))

private theorem value_mem (k j : Nat) (hj : j ≤ k) : a (j+1) ∈ terms k := by
  rw [←entry k j hj]
  have h : j < (terms k).length := by rw [len]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

private theorem mem_value (k x : Nat) (hx : x ∈ terms k) : ∃ j ≤ k, a (j+1) = x := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hx
  have hj' : j ≤ k := by rw [len] at hj; omega
  refine ⟨j,hj',?_⟩
  rw [←entry k j hj']
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] using he

private theorem next_value (k : Nat) : next (terms k) = a (k+2) := by
  simp [a, terms]

private theorem distinct {i j : Nat} (hi : 0 < i) (hij : i < j) : a i ≠ a j := by
  have he : j = (j-2)+2 := by omega
  have no := (ready (terms (j-2)) (positive _)).2.1
  have yes := value_mem (j-2) (i-1) (by omega)
  rw [Nat.sub_add_cancel hi] at yes
  rw [next_value, ← he] at no
  intro h
  exact no (h ▸ yes)

/-- A missing prime power bounds the value at every hit of its prime. -/
private theorem bound_at_hit (r e : Nat) (hr : 2 ≤ r) (he : 0 < e)
    (missing : ∀ j, 0 < j → a j ≠ r^e) (k : Nat) (hk : 2 ≤ k) (hit : r ∣ a k) :
    a k ≤ r^e := by
  let L := terms (k-2)
  have eq : k-2+2=k := by omega
  have fresh : r^e ∉ L := by
    intro hm
    obtain ⟨j,_,hx⟩ := mem_value _ _ hm
    exact missing (j+1) (by omega) hx
  have ok : 2 ≤ r^e ∧ r^e ∉ L ∧ ∀ j, j < L.length → L.length + 1 ≤ 2*(j+1) →
      Nat.Coprime (r^e) (L.getD j 0) := by
    refine ⟨Nat.le_trans hr (Nat.le_pow he), fresh, ?_⟩
    intro j hj hw
    have h := (ready L (positive _)).2.2 j hj hw
    change Nat.Coprime (next (terms (k-2))) _ at h
    rw [next_value,eq] at h
    exact Nat.Coprime.pow_left e (Nat.Coprime.coprime_dvd_left hit h)
  have le := (greedy_bounds L (r^e) ok).2.2.2
  change next (terms (k-2)) ≤ _ at le
  rwa [next_value, eq] at le

private theorem bound_after_hits (r e : Nat) (hr : 2 ≤ r) (he : 0 < e)
    (test : ∀ x, ¬ r ∣ x → Nat.Coprime r x) (missing : ∀ j, 0 < j → a j ≠ r^e)
    (K : Nat) (no : ∀ i, K < i → ¬r ∣ a i) : a (2*K+2) ≤ r^e := by
  let L := terms (2*K)
  have fresh : r^e ∉ L := by
    intro hm
    obtain ⟨j,_,hx⟩ := mem_value _ _ hm
    exact missing (j+1) (by omega) hx
  have ok : 2 ≤ r^e ∧ r^e ∉ L ∧ ∀ j, j < L.length → L.length + 1 ≤ 2*(j+1) →
      Nat.Coprime (r^e) (L.getD j 0) := by
    refine ⟨Nat.le_trans hr (Nat.le_pow he), fresh, ?_⟩
    intro j hj hw
    change j < (terms (2*K)).length at hj
    change (terms (2*K)).length + 1 ≤ 2 * (j+1) at hw
    rw [len] at hj hw
    change Nat.Coprime (r^e) ((terms (2*K)).getD j 0)
    rw [entry (2*K) j (by omega)]
    exact Nat.Coprime.pow_left e (test _ (no _ (by omega)))
  have le := (greedy_bounds L (r^e) ok).2.2.2
  change next (terms (2*K)) ≤ _ at le
  rwa [next_value] at le

/-- Every positive power of every prime occurs in the greedy coprimality sequence A247665. -/
theorem prime_power_occurs (r e : Nat) (hr : r.Prime) (he : 0 < e) :
    ∃ n : Nat, 0 < n ∧ a n = r^e := by
  exact forced_occurrence (fun _ _ hi hij => distinct hi hij)
    (bound_at_hit r e hr.two_le he)
    (bound_after_hits r e hr.two_le he (fun _ h => hr.coprime_iff_not_dvd.mpr h))

private theorem window {i j : Nat} (hi : 0 < i) (hij : i < j) (hji : j ≤ 2 * i) :
    Nat.Coprime (a j) (a i) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show 2 ≤ j by omega)
  have hidx : i - 1 ≤ r := by omega
  have hs := (ready (terms r) (positive r)).2.2 (i - 1)
    (by rw [len]; omega) (by rw [len]; omega)
  rw [entry r (i-1) hidx, Nat.sub_add_cancel hi] at hs
  have hj : j = (r+1)+1 := by omega
  simpa only [hj, a, Nat.add_sub_cancel, terms, List.getLastD_concat] using hs

private theorem cover (n : Nat) (hn : 14 ≤ n) :
    ∃ k : Nat, n ≤ 29 * 2^k - 1 ∧ 29 * 2^k - 1 ≤ 2*n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ m ih =>
    obtain ⟨k,hl,hr⟩ := ih (by omega)
    by_cases h : 14 + (m + 1) ≤ 29 * 2^k - 1
    · exact ⟨k, h, by omega⟩
    · refine ⟨k+1, ?_, ?_⟩ <;> rw [Nat.pow_succ] <;> omega

private theorem scheduled_suffices
    (hits : ∀ k : Nat, 3 ∣ a (29 * 2^k - 1))
    (n : Nat) (hn : 13 < n) (h3 : 3 ∣ a n) : ∃ k : Nat, n = 29 * 2^k - 1 := by
  obtain ⟨k,hl,hr⟩ := cover n hn
  refine ⟨k, ?_⟩
  by_cases he : n = 29 * 2^k - 1
  · exact he
  · have hc := window (show 0 < n by omega) (show n < 29 * 2^k - 1 by omega) hr
    have hd := Nat.dvd_gcd (hits k) h3
    change Nat.gcd _ _ = 1 at hc
    rw [hc] at hd
    omega



private theorem extend {k : Nat} {L : List Nat} (prefix_eq : terms k = L) (m : Nat)
    (allowed : 2 ≤ m ∧ m ∉ L ∧ ∀ j : Fin L.length,
      L.length + 1 ≤ 2 * (j.val + 1) → Nat.Coprime m (L.getD j.val 0))
    (minimal : ∀ x : Fin m, ¬ (2 ≤ x.val ∧ x.val ∉ L ∧ ∀ j : Fin L.length,
      L.length + 1 ≤ 2 * (j.val + 1) → Nat.Coprime x.val (L.getD j.val 0))) :
    terms (k+1) = L ++ [m] := by
  have witness : 2 ≤ m ∧ m ∉ L ∧ ∀ j, j < L.length →
      L.length + 1 ≤ 2*(j+1) → Nat.Coprime m (L.getD j 0) :=
    ⟨allowed.1, allowed.2.1, fun j hj => allowed.2.2 ⟨j,hj⟩⟩
  have ⟨small, fresh, cop, least⟩ := greedy_bounds L m witness
  have he : next L = m := by
    apply Nat.le_antisymm least
    by_cases h : next L < m
    · exact False.elim (minimal ⟨next L,h⟩ ⟨small, fresh, fun j => cop j.val j.isLt⟩)
    · omega
  rw [terms,prefix_eq,he]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem first_hit : 3 ∣ a 28 := by
  have e0 : terms 0 = [2] := rfl
  have e1 := extend e0 3 (by decide) (by decide)
  have e2 := extend e1 4 (by decide) (by decide)
  have e3 := extend e2 5 (by decide) (by decide)
  have e4 := extend e3 7 (by decide) (by decide)
  have e5 := extend e4 9 (by decide) (by decide)
  have e6 := extend e5 8 (by decide) (by decide)
  have e7 := extend e6 11 (by decide) (by decide)
  have e8 := extend e7 13 (by decide) (by decide)
  have e9 := extend e8 17 (by decide) (by decide)
  have e10 := extend e9 19 (by decide) (by decide)
  have e11 := extend e10 23 (by decide) (by decide)
  have e12 := extend e11 15 (by decide) (by decide)
  have e13 := extend e12 29 (by decide) (by decide)
  have e14 := extend e13 14 (by decide) (by decide)
  have e15 := extend e14 31 (by decide) (by decide)
  have e16 := extend e15 37 (by decide) (by decide)
  have e17 := extend e16 41 (by decide) (by decide)
  have e18 := extend e17 43 (by decide) (by decide)
  have e19 := extend e18 47 (by decide) (by decide)
  have e20 := extend e19 53 (by decide) (by decide)
  have e21 := extend e20 59 (by decide) (by decide)
  have e22 := extend e21 61 (by decide) (by decide)
  have e23 := extend e22 67 (by decide) (by decide)
  have e24 := extend e23 71 (by decide) (by decide)
  have e25 := extend e24 73 (by decide) (by decide)
  have e26 := extend e25 25 (by decide) (by decide)
  have e27 := extend e26 27 (by decide) (by decide)
  change 3 ∣ (terms 27).getLastD 0
  rw [e27]
  decide



private theorem mem_le_sum {L : List Nat} {x : Nat} (h : x ∈ L) : x ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons y ys ih =>
    cases List.mem_cons.mp h with
    | inl eq => subst x; simp
    | inr hy => have := ih hy; simp only [List.sum_cons]; omega

/-- Consecutive hits after the initial prefix have shifted-index ratio strictly below three. -/
def H1 : Prop := ∀ i j : Nat, 28 ≤ i → i < j → 3 ∣ a i → 3 ∣ a j →
  (∀ k : Nat, i < k → k < j → ¬ 3 ∣ a k) → j+1 < 3*(i+1)

/-- The shifted index of a hit divides the shifted index of the next hit. -/
def H2 : Prop := ∀ i j : Nat, 28 ≤ i → i < j → 3 ∣ a i → 3 ∣ a j →
  (∀ k : Nat, i < k → k < j → ¬ 3 ∣ a k) → i+1 ∣ j+1

/-- Multiples of three occur at arbitrarily large indices. -/
theorem hits_above (i : Nat) : ∃ j : Nat, i < j ∧ 3 ∣ a j := by
  let e := (terms i).sum + 1
  have giant : (terms i).sum < 3^e := by
    have lt := Nat.lt_two_pow_self (n:=e)
    have le := Nat.pow_le_pow_left (by decide : 2 ≤ 3) e
    dsimp [e] at lt le ⊢
    omega
  obtain ⟨j,hj,eq⟩ := prime_power_occurs 3 e Nat.prime_three (by dsimp [e];omega)
  refine ⟨j, ?_, ?_⟩
  · by_cases h : i < j
    · exact h
    · have hm := value_mem i (j-1) (by omega)
      rw [Nat.sub_add_cancel hj, eq] at hm
      exact False.elim ((Nat.not_le_of_lt giant) (mem_le_sum hm))
  · rw [eq]
    dsimp [e]
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left _ _

private theorem least_witness {P : Nat → Prop} (n : Nat) (h : P n) :
    ∃ m : Nat, P m ∧ ∀ s, s < m → ¬P s := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ s : Nat, s < n ∧ P s
    · obtain ⟨s,lt,ok⟩ := earlier
      exact ih s lt ok
    · exact ⟨n,h,fun s lt ok => earlier ⟨s,lt,ok⟩⟩

private theorem double_hit (gap : H1) (divides : H2) (i : Nat) (hi : 28 ≤ i)
    (hit : 3 ∣ a i) : 3 ∣ a (2*i+1) := by
  obtain ⟨w,hw⟩ := hits_above i
  obtain ⟨j,⟨hij,hj⟩,first⟩ := least_witness (P:=fun n => i < n ∧ 3 ∣ a n) w hw
  have between : ∀ k : Nat, i < k → k < j → ¬3 ∣ a k :=
    fun k h1 h2 h3 => first k h2 ⟨h1,h3⟩
  have above : 2*i < j := by
    by_cases h : j ≤ 2*i
    · have cop := (window (by omega : 0 < i) hij h).gcd_eq_one
      have dv := Nat.dvd_gcd hj hit
      rw [cop] at dv
      omega
    · omega
  have bound := gap i j hi hij hit hj between
  obtain ⟨q,hq⟩ := divides i j hi hij hit hj between
  have lo : 2 ≤ q := by
    by_cases h : q ≤ 1
    · have le := Nat.mul_le_mul_left (i+1) h
      rw [Nat.mul_one] at le
      omega
    · omega
  have hiq : q < 3 := by
    by_cases h : 3 ≤ q
    · have le := Nat.mul_le_mul_left (i+1) h
      omega
    · omega
  have eq : q = 2 := by omega
  rw [eq] at hq
  have jeq : j = 2*i+1 := by omega
  rwa [←jeq]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248381.main := by
  intro gap divides
  have hits : ∀ k : Nat, 3 ∣ a (29*2^k-1) := by
    intro k
    induction k with
    | zero => exact first_hit
    | succ k ih =>
      have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
      have h := double_hit gap divides (29*2^k-1) (by omega) ih
      rw [Nat.pow_succ]
      have eq : 29*(2^k*2)-1 = 2*(29*2^k-1)+1 := by omega
      rwa [eq]
  intro n hn
  constructor
  · exact scheduled_suffices hits n hn
  · intro ⟨k,h⟩
    rw [h]
    exact hits k

end OMA.R_oeis_a248381_R2
