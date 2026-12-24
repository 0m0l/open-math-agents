import OMAReductions.R_Erdos261_erdos_261_parts_ii_R1

/-!
# A one-unit approximation and a graph of restarts

Scale the contributions of levels n+1 through n+k by 2^(n+k), numbering the
bits backwards. Allow a shortfall of one unit. For example n = 10 admits
a first shortfall at level 79, long before the canonical hit at 55328.

Until the first remainder 0 or 1, ordinary modular doubling tracks half
the canonical residual. The bound on the unused suffix forces every
approximation to encounter such a remainder. Remainder 0 gives a hit.
Remainder 1 gives a tie at level L, and two canonical moves then reproduce
the initial state for seed L+1.

The last three transitions into a tie restrict these new seeds to two
classes modulo 16 once n ≥ 6. Thus even a seed outside the graph needs
at most one restart before well-founded induction applies.
-/

namespace OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R2

/-- Approximate covering by subset sums. Only the final sum is constrained. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → ∃ (k : ℕ) (b : ℕ → Bool) (e : ℕ), e ≤ 1 ∧
    2^k * n = (∑ i ∈ Finset.range k, if b i then 2^i * (n+k-i) else 0) + e

/-- Finite tail bound. Taking all bits gives exactly
`2^k * (a+2) - (a+k+2)`, by induction using the last summand. -/
def H2 : Prop := ∀ (a k : ℕ) (b : ℕ → Bool),
    (∑ i ∈ Finset.range k, if b i then 2^i * (a+k-i) else 0) + 1 < 2^k * (a+2)

/-- No infinite chain of first remainders equal to one on the indicated
residue classes. A modular orbit that stays above one contributes no edge. -/
def H3 : Prop := WellFounded (fun m n : ℕ =>
    (n % 16 = 0 ∨ n % 16 = 12) ∧ (m % 16 = 0 ∨ m % 16 = 12) ∧
    ∃ (t : ℕ) (r : ℕ → ℕ), m = n+2+t ∧ r 0 = n ∧
      (∀ i < t, r (i+1) = (2 * r i) % (n+1+i)) ∧
      (∀ i ≤ t, 1 < r i) ∧ 2 * r t = m)

/-- Peel off the earliest bit. If the remainders stay above one, the bit is
forced and the shorter sum would give the same approximation one level later. -/
lemma force_small (bound : H2) (a k : ℕ) (r : ℕ → ℕ) (b : ℕ → Bool) (e : ℕ)
    (he : e ≤ 1) (hr : r 0 ≤ a)
    (step : ∀ i : ℕ, r (i+1) = (2 * r i) % (a+1+i))
    (eqn : 2^k * r 0 = (∑ i ∈ Finset.range k, if b i then 2^i * (a+k-i) else 0) + e) :
    ∃ i : ℕ, r i ≤ 1 := by
  induction k generalizing a r with
  | zero =>
    simp at eqn
    exact ⟨0, by omega⟩
  | succ k ih =>
    let s := ∑ i ∈ Finset.range k, if b i then 2^i * (a+1+k-i) else 0
    rw [Finset.sum_range_succ, show a + (k+1) - k = a+1 by omega,
        pow_succ, mul_assoc] at eqn
    have shift : a + (k+1) = a+1+k := by omega
    simp only [shift] at eqn
    change 2^k * (2 * r 0) = s + (if b k then 2^k * (a+1) else 0) + e at eqn
    have pos : 0 < (2 : ℕ)^k := by positivity
    have st : r 1 = 2 * r 0 % (a+1) := step 0
    by_cases h : r 1 ≤ 1
    · exact ⟨1, h⟩
    have next : 2^k * r 1 = s + e := by
      split at eqn
      · have lo : a+1 ≤ 2 * r 0 := by
          apply Nat.le_of_mul_le_mul_left _ pos
          omega
        rw [st, Nat.mod_eq_sub_mod lo, Nat.mod_eq_of_lt (by omega), Nat.mul_sub]
        omega
      · have ub : s + 1 < 2^k * (a+1+2) := bound (a+1) k b
        have hi : 2 * r 0 < a+1+2 := by
          apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
          omega
        have lt : 2 * r 0 < a+1 := by
          by_contra! ge
          rw [st, Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (by omega)] at h
          omega
        rw [st, Nat.mod_eq_of_lt lt]
        omega
    obtain ⟨i, hi⟩ := ih (a+1) (fun j => r (j+1))
      (by change r 1 ≤ a+1; rw [st]; exact (Nat.mod_lt _ (by omega)).le)
      (fun j => by simpa only [Nat.add_assoc, Nat.add_comm 1 j] using step (j+1)) next
    exact ⟨i+1, hi⟩

/-- At each modular transition there are only two possible quotients. -/
lemma transition (n : ℕ) (r : ℕ → ℕ) (init : r 0 = n)
    (step : ∀ i : ℕ, r (i+1) = (2 * r i) % (n+1+i)) (i : ℕ) :
    r (i+1) = 2 * r i ∨ r (i+1) + (n+1+i) = 2 * r i := by
  have lt : r i < n+1+i := by
    cases i with
    | zero => omega
    | succ j =>
      rw [step]
      have := Nat.mod_lt (2 * r j) (show 0 < n+1+j by omega)
      omega
  rw [step]
  by_cases h : 2 * r i < n+1+i
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · rw [Nat.mod_eq_sub_mod (by omega : n+1+i ≤ 2 * r i), Nat.mod_eq_of_lt (by omega)]
    omega

lemma last_three (m x y z w : ℕ) (hw : 2*w = m)
    (p : y = 2*x ∨ y + (m-4) = 2*x)
    (q : z = 2*y ∨ z + (m-3) = 2*y)
    (u : w = 2*z ∨ w + (m-2) = 2*z)
    (hm : 4 ≤ m) : m % 16 = 0 ∨ m % 16 = 12 := by
  rcases p with p | p <;> rcases q with q | q <;> rcases u with u | u <;> omega

lemma restart_class (n t : ℕ) (r : ℕ → ℕ) (hn : 6 ≤ n) (init : r 0 = n)
    (step : ∀ i : ℕ, r (i+1) = (2 * r i) % (n+1+i))
    (tie : 2 * r t = n+2+t) :
    (n+2+t) % 16 = 0 ∨ (n+2+t) % 16 = 12 := by
  have tr := transition n r init step
  have first : r 1 = n-1 := by
    have h := step 0
    simp only [init, Nat.add_zero] at h
    rw [Nat.mod_eq_sub_mod (by omega : n+1 ≤ 2 * n), Nat.mod_eq_of_lt (by omega)] at h
    change r 1 = 2*n - (n+1) at h
    omega
  match t with
  | 0 => omega
  | 1 => omega
  | 2 =>
    have h := tr 1
    norm_num at h
    omega
  | j+3 =>
    apply last_three _ (r j) (r (j+1)) (r (j+2)) (r (j+3)) tie
    · rw [show n+2+(j+3)-4 = n+1+j by omega]
      exact tr j
    · rw [show n+2+(j+3)-3 = n+1+(j+1) by omega]
      exact tr (j+1)
    · rw [show n+2+(j+3)-2 = n+1+(j+2) by omega]
      exact tr (j+2)
    · omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos261_erdos_261_parts_ii_R1.H1 := by
  intro cover bound wf
  let T := fun p : ℕ × ℕ =>
    (p.1 + 1, if p.1 + 1 < p.2 then 2 * (p.2 - p.1) else 2 * p.2)
  let hit := fun n : ℕ => ∃ j : ℕ, 0 < j ∧ (T^[j] (n+1, 2*n)).2 = n+1+j
  let good := fun m : ℕ => m % 16 = 0 ∨ m % 16 = 12
  let edge := fun m n : ℕ => ∃ (t : ℕ) (r : ℕ → ℕ), m = n+2+t ∧ r 0 = n ∧
      (∀ i < t, r (i+1) = (2 * r i) % (n+1+i)) ∧
      (∀ i ≤ t, 1 < r i) ∧ 2 * r t = m
  change WellFounded (fun m n => good n ∧ good m ∧ edge m n) at wf
  have advance (n : ℕ) (hn : 6 ≤ n)
      (resume : ∀ m : ℕ, 6 ≤ m → good m → edge m n → hit m) : hit n := by
    obtain ⟨k, b, e, he, eqn⟩ := cover n hn
    let r : ℕ → ℕ := Nat.rec n (fun i x => (2*x) % (n+1+i))
    have init : r 0 = n := rfl
    have step (i : ℕ) : r (i+1) = (2 * r i) % (n+1+i) := rfl
    have small := force_small bound n k r b e he init.le step eqn
    obtain ⟨t, last, before⟩ : ∃ t : ℕ, r (t+1) ≤ 1 ∧ ∀ i ≤ t, 1 < r i := by
      have h := Nat.find_spec small
      cases hidx : Nat.find small with
      | zero => rw [hidx] at h; omega
      | succ t =>
        rw [hidx] at h
        refine ⟨t, h, fun i hi => ?_⟩
        exact Nat.lt_of_not_ge (Nat.find_min small (show i < Nat.find small by omega))
    have tr := transition n r init step
    have track (i : ℕ) (hi : i ≤ t) :
        T^[i] (n+1,2*n) = (n+1+i, 2 * r i) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        have big := before (i+1) hi
        have rem : r (i+1) < n+1+i := by rw [step]; exact Nat.mod_lt _ (by omega)
        have u := tr i
        simp only [T, Prod.mk.injEq]
        split <;> omega
    have contact : 2 * r t = n+1+t ∨ 2 * r t = n+2+t := by
      have := tr t
      have := before t le_rfl
      omega
    rcases contact with finish | tie
    · refine ⟨t, ?_, ?_⟩
      · by_contra! h
        have : t = 0 := by omega
        subst t
        omega
      · rw [track t le_rfl]; exact finish
    · let m := n+2+t
      have cls : good m := restart_class n t r hn init step tie
      have link : edge m n := ⟨t, r, rfl, init, fun i _ => step i, before, tie⟩
      obtain ⟨j, hj, h⟩ := resume m (by unfold m; omega) cls link
      have reset : T^[t+2] (n+1,2*n) = (m+1,2*m) := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', track t le_rfl]
        simp only [T, m, Prod.mk.injEq]
        split_ifs <;> omega
      refine ⟨j + (t+2), by omega, ?_⟩
      rw [Function.iterate_add_apply, reset, h]
      unfold m
      omega
  have core (n : ℕ) : 6 ≤ n → good n → hit n := by
    induction n using wf.induction with
    | h n ih =>
      intro hn gn
      exact advance n hn (fun m hm gm rel => ih m ⟨gn, gm, rel⟩ hm gm)
  intro n hn
  change hit n
  by_cases h : 6 ≤ n
  · exact advance n h (fun m hm gm _ => core m hm gm)
  interval_cases n
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨3, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨26, by decide, by decide⟩

end OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R2
