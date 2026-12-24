import OMAReductions.R_oeis_a083557_R1

/- A kernel check for the finite basin of attraction. The statement is due to
Gabriel Blacher (#24049); the reduction and its orbit composition lemma are
by Shiva Pochampally (#48281). Jud McCranie reported a larger numerical
periodicity check on OEIS A083557. Trial division and the descending walk are
adapted from @bennybuoy's merged proof (#54505). This replacement uses standard
list lemmas instead of the custom block verifier. -/

section

open OMA.S_oeis_a083557 OMA.R_oeis_a083557_R1

private def trial (n : Nat) : Nat → Nat → Nat
  | 0, k => Nat.minFacAux n k
  | t+1, k => if n < k*k then n else if n % k = 0 then k else trial n t (k+2)

private theorem trial_spec (n t k : Nat) : trial n t k = Nat.minFacAux n k := by
  induction t generalizing k with
  | zero => rfl
  | succ t ih => rw [trial, Nat.minFacAux]; simp only [Nat.dvd_iff_mod_eq_zero, ih]

private def least (n : Nat) := if n % 2 = 0 then 2 else trial n 2048 3

private theorem least_spec (n : Nat) : least n = n.minFac := by
  simp only [least, Nat.minFac_eq, Nat.dvd_iff_mod_eq_zero, trial_spec]

private def greatest : Nat → Nat → Nat
  | 0, n => gpf n
  | _+1, 0 => 0
  | _+1, 1 => 0
  | t+1, k+2 => let p := least (k+2); max p (greatest t ((k+2)/p))

private theorem greatest_spec (t n : Nat) : greatest t n = gpf n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rcases n with _ | _ | n
    iterate 2 simp [greatest, gpf]
    simp only [greatest, least_spec, ih]
    unfold gpf Nat.primeFactors
    rw [Nat.primeFactorsList, List.toFinset_cons, Finset.sup_insert]
    rfl

private def wins (x : Nat) := ∃ n, orbit x n = 2 ∨ orbit x n = 5 ∨ orbit x n = 167

private def walk (s : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | t+1, x => (x = 2 ∨ x = 5 ∨ x = 167) ∨ (0 < x ∧ x < s) ∨ walk s t (greatest 32 (3*x+2))

private theorem walk_sound (m t x : Nat) (ih : ∀ y, 0 < y → y < m → wins y)
    (h : walk m t x) : wins x := by
  induction t generalizing x with
  | zero => contradiction
  | succ t ht =>
    simp only [walk, decide_eq_true_eq, greatest_spec] at h
    rcases h with h | ⟨hp, hl⟩ | h
    · exact ⟨0, h⟩
    · exact ih x hp hl
    · obtain ⟨n, hn⟩ := ht _ h
      exact ⟨1+n, by rwa [orbit_add]⟩

set_option maxHeartbeats 0 in
private theorem checks : (List.range 10000).all fun m => walk m 37 m := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a083557_R1.H1 := fun m =>
  Nat.strong_induction_on m fun m ih _ hm =>
    walk_sound m 37 m (fun y hy h => ih y h hy (by omega))
      (List.all_eq_true.mp checks m (List.mem_range.2 hm))

end
