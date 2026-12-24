import OMAReductions.R_mo_372572_R2

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_372572 (p f1 f2)

private def primeTable : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
   313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
   617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
   727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
   829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
   947, 953, 967, 971, 977, 983, 991, 997]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem primeTable_checked :
    primeTable = (List.range 1001).filter (fun n => decide (Nat.Prime n)) := by
  decide

private theorem nth_lt_cutoff {i m : ℕ} :
    i < Nat.count Nat.Prime m ↔ p i < m :=
  Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime

private theorem primeTable_indices :
    primeTable = List.ofFn (fun i : Fin (Nat.count Nat.Prime 1001) => p i) := by
  apply List.SortedLT.eq_of_mem_iff
  · rw [primeTable_checked]
    exact (List.Pairwise.filter _ (List.sortedLT_range _).pairwise).sortedLT
  · exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime |>.comp
      (fun _ _ h => h : StrictMono (fun i : Fin (Nat.count Nat.Prime 1001) => (i : ℕ)))).sortedLT_ofFn
  · intro x
    rw [primeTable_checked, List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_ofFn]
    constructor
    · rintro ⟨hx, hp⟩
      have he : p (Nat.count Nat.Prime x) = x := Nat.nth_count hp
      refine ⟨⟨Nat.count Nat.Prime x, nth_lt_cutoff.mpr ?_⟩, he⟩
      rw [he]
      exact hx
    · rintro ⟨i, rfl⟩
      exact ⟨nth_lt_cutoff.mp i.isLt, Nat.prime_nth_prime i⟩

private theorem count_bound : Nat.count Nat.Prime 1001 = 168 := by
  have h := congrArg List.length primeTable_indices
  rw [List.length_ofFn] at h
  exact h.symm.trans (show primeTable.length = 168 by rfl)

private def q (i : ℕ) : ℕ := primeTable.getD i 0

private theorem q_eq_p {i : ℕ} (hi : i < 168) : q i = p i := by
  have hi' : i < Nat.count Nat.Prime 1001 := by rwa [count_bound]
  unfold q
  rw [primeTable_indices, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi'),
    List.getElem_ofFn]

private def prefix1 (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i => q i % 3 ≠ q (i + 1) % 3).card

private def prefix2 (k : ℕ) : ℕ :=
  ((Finset.range k).filter fun i => q i % 3 = q (i + 1) % 3).card

private def step (i a b : ℕ) : ℕ × ℕ :=
  if q i % 3 = q (i + 1) % 3 then (a, b + 1) else (a + 1, b)

private theorem prefix_succ (i : ℕ) :
    (prefix1 (i + 1), prefix2 (i + 1)) = step i (prefix1 i) (prefix2 i) := by
  by_cases h : q i % 3 = q (i + 1) % 3 <;>
    simp [prefix1, prefix2, step, Finset.range_add_one, Finset.filter_insert,
      Finset.card_insert_eq_ite, h]

/-- Check the current prefix counts, then extend by one pair until the fuel runs out. -/
private def verify : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, i, a, b => decide (b ≤ a ∧ (0 < i → b < a))
  | fuel + 1, i, a, b => decide (b ≤ a ∧ (0 < i → b < a)) &&
      verify fuel (i + 1) (step i a b).1 (step i a b).2

private theorem verify_sound (fuel i k : ℕ) (hmin : i ≤ k) (hmax : k ≤ i + fuel)
    (hv : verify fuel i (prefix1 i) (prefix2 i) = true) :
    prefix2 k ≤ prefix1 k ∧ (0 < k → prefix2 k < prefix1 k) := by
  induction fuel generalizing i with
  | zero =>
    have : k = i := by omega
    subst k
    exact of_decide_eq_true hv
  | succ fuel ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
    by_cases he : k = i
    · exact he.symm ▸ hv.1
    · have hv' := hv.2
      rw [← prefix_succ i] at hv'
      exact ih (i + 1) (by omega) (by omega) hv'

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem prefix_certificate : verify 167 0 0 0 = true := by
  decide

private theorem prefix_checked (k : ℕ) (hk : k < 168) :
    prefix2 k ≤ prefix1 k ∧ (0 < k → prefix2 k < prefix1 k) :=
  verify_sound 167 0 k (Nat.zero_le _) (by omega)
    (by simpa [prefix1, prefix2] using prefix_certificate)

theorem OMA.solution : OMA.R_mo_372572_R2.H1 := by
  intro n hn
  let k := Nat.count Nat.Prime (n + 1) - 1
  have hk : k < 168 := by
    have hc := Nat.count_monotone Nat.Prime (show n + 1 ≤ 1001 by omega)
    rw [count_bound] at hc
    dsimp [k]
    omega
  have hkn : k ≤ n := by
    have hc : Nat.count Nat.Prime (n + 1) ≤ n + 1 := Nat.count_le _
    dsimp [k]
    omega
  have hcut (i : ℕ) : p (i + 1) ≤ n ↔ i < k := by
    have h := nth_lt_cutoff (i := i + 1) (m := n + 1)
    dsimp [k]
    omega
  have hfilters (R : ℕ → ℕ → Prop) [DecidableRel R] :
      ((Finset.range n).filter fun i => p (i + 1) ≤ n ∧ R (p i % 3) (p (i + 1) % 3)) =
      ((Finset.range k).filter fun i => R (q i % 3) (q (i + 1) % 3)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, hcut]
    by_cases hi : i < k
    · rw [q_eq_p (by omega : i < 168), q_eq_p (by omega : i + 1 < 168)]
      have hin : i < n := hi.trans_le hkn
      simp [hi, hin]
    · simp [hi]
  have h1 : f1 n = prefix1 k := congrArg Finset.card (hfilters (· ≠ ·))
  have h2 : f2 n = prefix2 k := congrArg Finset.card (hfilters (· = ·))
  rw [h1, h2]
  have h := prefix_checked k hk
  refine ⟨h.1, fun h3 => h.2 ?_⟩
  apply (hcut 0).mp
  simpa only [p, zero_add, Nat.nth_prime_one_eq_three] using h3
