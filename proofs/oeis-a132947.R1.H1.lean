import OMAReductions.R_oeis_a132947_R1
-- uses note #485175
-- uses note #695151
-- uses note #1023605

/-!
A132948. The least preimage is obtained by the inverse greedy rule

Credit to @perturbedmuffin for the permutation argument
https://lefttosolve.com/api/desk/board?problem=oeis-a132947

Adapted from the team's A132990 inverse matching proof. The argument for
prime plus one uses @AllInStride's note 1023605 and @perturbedmuffin's
note 695151 at https://lefttosolve.com/api/desk/board?problem=oeis-a132990.
Here prime minus one is still positive and strictly increasing. We work
directly with the least positive preimage specified in A132947.
-/

namespace OMA.S_oeis_a132947

private theorem lengths (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem seen {d n : ℕ} : d ∈ terms n ↔ ∃ j, 0 < j ∧ j ≤ n ∧ f j = d := by
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms, List.mem_cons, ih]
    constructor
    · rintro (eq | ⟨j, hj, le, eq⟩)
      · exact ⟨n+1, Nat.succ_pos _, le_rfl, eq.symm⟩
      · exact ⟨j, hj, by omega, eq⟩
    · rintro ⟨j, hj, le, eq⟩
      rcases le.eq_or_lt with rfl | lt
      · exact Or.inl eq.symm
      · exact Or.inr ⟨j, hj, by omega, eq⟩

private theorem primes_increase : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Earlier choices are bounded by strictly smaller prime predecessors.
Consequently the whole current prime predecessor is available. -/
theorem row_choice (n : ℕ) : IsLeast
    {d : ℕ | 1 ≤ d ∧ d ∉ terms n ∧ d ∣ Nat.nth Nat.Prime n - 1} (f (n+1)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let S := {d : ℕ | 1 ≤ d ∧ d ∉ terms n ∧ d ∣ Nat.nth Nat.Prime n - 1}
    have available : S.Nonempty := by
      have large := (Nat.prime_nth_prime n).two_le
      have pos : 0 < Nat.nth Nat.Prime n - 1 := by omega
      refine ⟨Nat.nth Nat.Prime n - 1, pos, ?_, dvd_refl _⟩
      intro mem
      obtain ⟨j, hj, le, eq⟩ := seen.mp mem
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      have div := (ih k le).1.2.2
      rw [eq] at div
      have bound := Nat.le_of_dvd (by have p := (Nat.prime_nth_prime k).two_le; omega) div
      have lt := primes_increase (show k < n from le)
      omega
    have value : f (n+1) = sInf S := by
      change OMA.S_oeis_a132947.next (terms n) = sInf S
      unfold OMA.S_oeis_a132947.next
      rw [lengths]
    rw [value]
    exact ⟨Nat.sInf_mem available, fun _ h => Nat.sInf_le h⟩

/-- Freshness implies that each positive row is the least row for its value. -/
theorem preimage_at (j : ℕ) (hj : 0 < j) : finv (f j) = j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have mem : n+1 ∈ {m : ℕ | 1 ≤ m ∧ f m = f (n+1)} := ⟨hj, rfl⟩
  have spec := Nat.sInf_mem ⟨n+1, mem⟩
  have le : finv (f (n+1)) ≤ n+1 := Nat.sInf_le mem
  apply le_antisymm le
  by_contra! lt
  exact (row_choice n).1.2.1 (seen.mpr ⟨finv (f (n+1)), spec.1, by omega, spec.2⟩)

/-- A row at arbitrarily large index with prime equal to 1 modulo d. -/
theorem late_row (d : ℕ) (hd : 0 < d) (B : ℕ) :
    ∃ n > B, d ∣ Nat.nth Nat.Prime n - 1 := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨p, lt, hp, residue⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (show IsUnit (1 : ZMod d) from isUnit_one) (Nat.nth Nat.Prime B)
  refine ⟨Nat.count Nat.Prime p, ?_, ?_⟩
  · apply primes_increase.lt_iff_lt.mp
    rwa [Nat.nth_count hp]
  · rw [Nat.nth_count hp, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp.one_lt.le,
      Nat.cast_one, residue, sub_self]

/-- Beyond the maximum of finv on 0 through d, a fresh choice
cannot be at most d. Thus d must occur by the next eligible row. -/
theorem preimage_spec (d : ℕ) (hd : 0 < d) : 0 < finv d ∧ f (finv d) = d := by
  apply Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ f m = d})
  obtain ⟨n, hn, div⟩ := late_row d hd ((Finset.range (d+1)).sup finv)
  by_cases used : d ∈ terms n
  · obtain ⟨j, pos, _, eq⟩ := seen.mp used
    exact ⟨j, pos, eq⟩
  have small : f (n+1) ≤ d := (row_choice n).2 ⟨hd, used, div⟩
  have bound := Finset.le_sup (f := finv) (Finset.mem_range.mpr (Nat.lt_succ_of_le small))
  rw [preimage_at (n+1) (Nat.succ_pos _)] at bound
  exact (Nat.not_lt_of_ge (Nat.le_of_succ_le bound) hn).elim

/-- An eligible earlier row must already have taken a smaller divisor. -/
theorem greedy_inverse (d : ℕ) (hd : 0 < d) : IsLeast
    {j : ℕ | 0 < j ∧ d ∣ Nat.nth Nat.Prime (j - 1) - 1 ∧
      ∀ e : ℕ, 0 < e → e < d → finv e ≠ j} (finv d) := by
  obtain ⟨pos, eq⟩ := preimage_spec d hd
  constructor
  · refine ⟨pos, ?_, ?_⟩
    · have div := (row_choice (finv d - 1)).1.2.2
      rw [Nat.sub_add_cancel pos, eq] at div
      exact div
    · intro e he lt same
      exact lt.ne ((preimage_spec e he).2.symm.trans ((congrArg f same).trans eq))
  · rintro j ⟨hj, div, free⟩
    by_contra! early
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have unused : d ∉ terms n := by
      intro mem
      obtain ⟨i, hi, le, same⟩ := seen.mp mem
      rw [← same, preimage_at i hi] at early
      omega
    have le : f (n+1) ≤ d := (row_choice n).2 ⟨hd, unused, div⟩
    have lt : f (n+1) < d := by
      apply lt_of_le_of_ne le
      intro same
      rw [← same, preimage_at (n+1) hj] at early
      omega
    exact free _ (row_choice n).1.1 lt (preimage_at _ hj)

end OMA.S_oeis_a132947

theorem OMA.solution : OMA.R_oeis_a132947_R1.H1 :=
  OMA.S_oeis_a132947.greedy_inverse
