import OMAReductions.R_oeis_a345654_R1

/-!
# OEIS A345654: Outside the two prime-neighbor regions, every cell has at least two composite neighbors

Outside `InRegion` (and excluding `label i ∈ {1, 15}`), every cell on ring `r ≥ 2` has
two distinct neighbors whose odd labels are multiples of 3 greater than 3 (and for `r = 1`,
cells 3, 5, 6 each have two explicit non-prime neighbors). Since `spiral` is injective and
every hex cell has at most 6 neighbors, no such cell can have 5 prime neighbors.
-/

-- Step oeis-a345654.R1.H1
-- Credit: @Cameron-Lyons

open OMA.S_oeis_a345654

private lemma ringStart_succ (r : ℕ) : ringStart (r + 1) = ringStart r + 6 * r := by
  unfold ringStart
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    ring

private lemma ringStart_pred {r : ℕ} (hr : 1 ≤ r) :
    ringStart r = ringStart (r - 1) + 6 * (r - 1) := by
  have h := ringStart_succ (r - 1)
  rwa [Nat.sub_add_cancel hr] at h

private lemma ringStart_mono {a b : ℕ} (h : a ≤ b) : ringStart a ≤ ringStart b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [ringStart_succ]
    omega

private lemma le_ringStart (r : ℕ) : r ≤ ringStart r := by
  unfold ringStart
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    nlinarith

private lemma ringStart_ge_one (r : ℕ) : 1 ≤ ringStart r := by
  unfold ringStart
  omega

private lemma ringStart_ge_seven {r : ℕ} (hr : 2 ≤ r) : 7 ≤ ringStart r := by
  have h : ringStart 2 ≤ ringStart r := ringStart_mono hr
  have h2 : ringStart 2 = 7 := by decide
  omega

private lemma ringStart_mod3 (r : ℕ) : ringStart r % 3 = 1 := by
  unfold ringStart
  rw [Nat.mul_assoc]
  omega

private lemma ring_eq_of_bounds {r i : ℕ} (hlo : ringStart r ≤ i)
    (hhi : i < ringStart (r + 1)) : ring i = r := by
  unfold ring
  rw [Nat.findGreatest_eq_iff]
  have hri : r ≤ i := (le_ringStart r).trans hlo
  refine ⟨hri, fun _ => hlo, ?_⟩
  intro s hs _ hsr
  have hle : ringStart (r + 1) ≤ ringStart s := ringStart_mono (by omega)
  omega

private lemma ring_zero : ring 0 = 0 := by
  unfold ring ringStart
  decide

private lemma ring_pos_bounds {i : ℕ} (hi : 0 < i) :
    1 ≤ ring i ∧ ringStart (ring i) ≤ i ∧ i < ringStart (ring i + 1) := by
  have h1 : ringStart 1 ≤ i := by unfold ringStart; omega
  have hr_ge1 : 1 ≤ ring i := by
    unfold ring
    exact Nat.le_findGreatest (by omega) h1
  have hr_le : ringStart (ring i) ≤ i := by
    unfold ring
    exact Nat.findGreatest_spec (P := fun r => ringStart r ≤ i) (m := 1) (by omega) h1
  have hr_lt : i < ringStart (ring i + 1) := by
    by_contra hge
    push Not at hge
    have hle_i : ring i + 1 ≤ i := (le_ringStart (ring i + 1)).trans hge
    have hbig : ring i + 1 ≤ ring i := by
      unfold ring
      exact Nat.le_findGreatest hle_i hge
    omega
  exact ⟨hr_ge1, hr_le, hr_lt⟩

private def spiralFormula (r q t : ℕ) : ℤ × ℤ :=
  match q with
  | 0 => ((r : ℤ), 1 - (r : ℤ) + (t : ℤ))
  | 1 => ((r : ℤ) - (t : ℤ) - 1, (t : ℤ) + 1)
  | 2 => (-(t : ℤ) - 1, (r : ℤ))
  | 3 => (-(r : ℤ), (r : ℤ) - (t : ℤ) - 1)
  | 4 => (-(r : ℤ) + (t : ℤ) + 1, -(t : ℤ) - 1)
  | _ => ((t : ℤ) + 1, -(r : ℤ))

private lemma spiral_at (r q t : ℕ) (hr : 1 ≤ r) (hq : q < 6) (ht : t < r) :
    spiral (ringStart r + q * r + t) = spiralFormula r q t := by
  have hne : ringStart r + q * r + t ≠ 0 := by unfold ringStart; omega
  have hhi : ringStart r + q * r + t < ringStart (r + 1) := by
    rw [ringStart_succ]
    have : q * r + t < 6 * r := by nlinarith
    omega
  have hring : ring (ringStart r + q * r + t) = r :=
    ring_eq_of_bounds (by omega) hhi
  have hoff : ringStart r + q * r + t - ringStart r = q * r + t := by omega
  have hdiv : (q * r + t) / r = q := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero]
  have hmod : (q * r + t) % r = t := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  unfold spiral spiralFormula
  simp only [hne, ↓reduceIte, hring, hoff, hdiv, hmod]
  rfl

private lemma spiral_q0 {r t : ℕ} (hr : 1 ≤ r) (ht : t < r) :
    spiral (ringStart r + t) = ((r : ℤ), 1 - (r : ℤ) + (t : ℤ)) := by
  simpa [spiralFormula] using spiral_at r 0 t hr (by decide) ht

private lemma spiral_q1 {r t : ℕ} (hr : 1 ≤ r) (ht : t < r) :
    spiral (ringStart r + r + t) = ((r : ℤ) - (t : ℤ) - 1, (t : ℤ) + 1) := by
  simpa [spiralFormula] using spiral_at r 1 t hr (by decide) ht

private lemma spiral_q2 {r t : ℕ} (hr : 1 ≤ r) (ht : t < r) :
    spiral (ringStart r + 2 * r + t) = (-(t : ℤ) - 1, (r : ℤ)) := by
  simpa [spiralFormula] using spiral_at r 2 t hr (by decide) ht

private lemma spiral_q3 {r t : ℕ} (hr : 1 ≤ r) (ht : t < r) :
    spiral (ringStart r + 3 * r + t) = (-(r : ℤ), (r : ℤ) - (t : ℤ) - 1) := by
  simpa [spiralFormula] using spiral_at r 3 t hr (by decide) ht

private lemma spiral_q4 {r t : ℕ} (hr : 1 ≤ r) (ht : t < r) :
    spiral (ringStart r + 4 * r + t) = (-(r : ℤ) + (t : ℤ) + 1, -(t : ℤ) - 1) := by
  simpa [spiralFormula] using spiral_at r 4 t hr (by decide) ht

private lemma spiral_q5 {r t : ℕ} (hr : 1 ≤ r) (ht : t < r) :
    spiral (ringStart r + 5 * r + t) = ((t : ℤ) + 1, -(r : ℤ)) := by
  simpa [spiralFormula] using spiral_at r 5 t hr (by decide) ht

private def hexNorm (p : ℤ × ℤ) : ℕ :=
  max p.1.natAbs (max p.2.natAbs (p.1 + p.2).natAbs)

private lemma decomp_pos {i : ℕ} (hi : 0 < i) :
    ∃ r q t : ℕ, 1 ≤ r ∧ q < 6 ∧ t < r ∧ r = ring i ∧ i = ringStart r + q * r + t := by
  obtain ⟨hr, hlo, hhi⟩ := ring_pos_bounds hi
  set r := ring i
  set off := i - ringStart r
  have hoff_lt : off < 6 * r := by rw [ringStart_succ] at hhi; omega
  refine ⟨r, off / r, off % r, hr, Nat.div_lt_of_lt_mul (by omega),
    Nat.mod_lt off (by omega), rfl, ?_⟩
  have hdm : r * (off / r) + off % r = off := Nat.div_add_mod off r
  have hmc : r * (off / r) = (off / r) * r := Nat.mul_comm r (off / r)
  omega

private lemma hexNorm_spiral (i : ℕ) : hexNorm (spiral i) = ring i := by
  by_cases hi : i = 0
  · subst hi
    simp [hexNorm, spiral, ring_zero]
  · obtain ⟨r, q, t, hr, hq, ht, hr_eq, hi_eq⟩ := decomp_pos (Nat.pos_of_ne_zero hi)
    rw [← hr_eq]
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hi_eq, zero_mul, add_zero, spiral_q0 hr ht]; simp only [hexNorm]; omega
    · rw [hi_eq, one_mul, spiral_q1 hr ht]; simp only [hexNorm]; omega
    · rw [hi_eq, spiral_q2 hr ht]; simp only [hexNorm]; omega
    · rw [hi_eq, spiral_q3 hr ht]; simp only [hexNorm]; omega
    · rw [hi_eq, spiral_q4 hr ht]; simp only [hexNorm]; omega
    · rw [hi_eq, spiral_q5 hr ht]; simp only [hexNorm]; omega

private lemma spiral_injective : Function.Injective spiral := by
  intro i₁ i₂ heq
  have hring : ring i₁ = ring i₂ := by
    rw [← hexNorm_spiral i₁, ← hexNorm_spiral i₂, heq]
  by_cases h1 : i₁ = 0
  · subst h1
    by_cases h2 : i₂ = 0
    · exact h2.symm
    · have := (ring_pos_bounds (Nat.pos_of_ne_zero h2)).1
      rw [← hring, ring_zero] at this
      omega
  · have h2 : i₂ ≠ 0 := by
      intro hz; subst hz
      have := (ring_pos_bounds (Nat.pos_of_ne_zero h1)).1
      rw [hring, ring_zero] at this
      omega
    obtain ⟨r, q₁, t₁, hr, hq1, ht1, hr1, hi1⟩ := decomp_pos (Nat.pos_of_ne_zero h1)
    obtain ⟨r₂, q₂, t₂, _, hq2, ht2, hr2, hi2⟩ := decomp_pos (Nat.pos_of_ne_zero h2)
    have hrr : r₂ = r := by rw [hr2, hr1, hring]
    subst hrr
    rw [hi1, hi2] at heq ⊢
    have hc1 : q₁ = 0 ∨ q₁ = 1 ∨ q₁ = 2 ∨ q₁ = 3 ∨ q₁ = 4 ∨ q₁ = 5 := by omega
    have hc2 : q₂ = 0 ∨ q₂ = 1 ∨ q₂ = 2 ∨ q₂ = 3 ∨ q₂ = 4 ∨ q₂ = 5 := by omega
    rcases hc1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [zero_mul, one_mul, add_zero] at heq ⊢) <;>
      (first
      | rw [spiral_q0 hr ht1] at heq
      | rw [spiral_q1 hr ht1] at heq
      | rw [spiral_q2 hr ht1] at heq
      | rw [spiral_q3 hr ht1] at heq
      | rw [spiral_q4 hr ht1] at heq
      | rw [spiral_q5 hr ht1] at heq) <;>
      (first
      | rw [spiral_q0 hr ht2] at heq
      | rw [spiral_q1 hr ht2] at heq
      | rw [spiral_q2 hr ht2] at heq
      | rw [spiral_q3 hr ht2] at heq
      | rw [spiral_q4 hr ht2] at heq
      | rw [spiral_q5 hr ht2] at heq) <;>
      simp only [Prod.mk.injEq] at heq <;> omega

private def nbrFinset (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1),
   (p.1, p.2 - 1), (p.1 + 1, p.2 - 1), (p.1 - 1, p.2 + 1)}

private lemma neighbor_mem_nbrFinset {p q : ℤ × ℤ} (h : Neighbor p q) :
    q ∈ nbrFinset p := by
  unfold Neighbor at h
  simp only [nbrFinset, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  omega

private lemma not_hasFive_of_two_nonprime {i j₁ j₂ : ℕ}
    (hne : j₁ ≠ j₂)
    (hn1 : Neighbor (spiral i) (spiral j₁))
    (hn2 : Neighbor (spiral i) (spiral j₂))
    (np1 : ¬ (label j₁).Prime)
    (np2 : ¬ (label j₂).Prime) : ¬ HasFive i := by
  intro hfive
  unfold HasFive at hfive
  let S : Set ℕ := {j : ℕ | Neighbor (spiral i) (spiral j) ∧ (label j).Prime}
  let T : Set ℕ := S ∪ {j₁, j₂}
  have hT_sub : spiral '' T ⊆ (nbrFinset (spiral i) : Set (ℤ × ℤ)) := by
    rintro _ ⟨j, hj, rfl⟩
    simp only [Finset.mem_coe]
    rcases hj with ⟨hnj, _⟩ | hpair
    · exact neighbor_mem_nbrFinset hnj
    · rcases hpair with rfl | rfl
      · exact neighbor_mem_nbrFinset hn1
      · exact neighbor_mem_nbrFinset hn2
  have hT_fin : T.Finite :=
    Set.Finite.of_finite_image ((nbrFinset (spiral i)).finite_toSet.subset hT_sub)
      spiral_injective.injOn
  have hS_fin : S.Finite := hT_fin.subset Set.subset_union_left
  have hcard_T : T.ncard ≤ 6 := by
    calc
      T.ncard = (spiral '' T).ncard := (Set.ncard_image_of_injective T spiral_injective).symm
      _ ≤ (nbrFinset (spiral i) : Set (ℤ × ℤ)).ncard :=
        Set.ncard_le_ncard hT_sub (nbrFinset (spiral i)).finite_toSet
      _ = (nbrFinset (spiral i)).card := Set.ncard_coe_finset _
      _ ≤ 6 := by
        set p := spiral i
        unfold nbrFinset
        have c1 := Finset.card_insert_le (p.1 + 1, p.2)
          {(p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1), (p.1 + 1, p.2 - 1), (p.1 - 1, p.2 + 1)}
        have c2 := Finset.card_insert_le (p.1 - 1, p.2)
          {(p.1, p.2 + 1), (p.1, p.2 - 1), (p.1 + 1, p.2 - 1), (p.1 - 1, p.2 + 1)}
        have c3 := Finset.card_insert_le (p.1, p.2 + 1)
          {(p.1, p.2 - 1), (p.1 + 1, p.2 - 1), (p.1 - 1, p.2 + 1)}
        have c4 := Finset.card_insert_le (p.1, p.2 - 1)
          {(p.1 + 1, p.2 - 1), (p.1 - 1, p.2 + 1)}
        have c5 := Finset.card_insert_le (p.1 + 1, p.2 - 1) {(p.1 - 1, p.2 + 1)}
        have c6 : ({(p.1 - 1, p.2 + 1)} : Finset (ℤ × ℤ)).card = 1 := Finset.card_singleton _
        omega
  have hdisj : Disjoint S ({j₁, j₂} : Set ℕ) := by
    rw [Set.disjoint_left]
    intro j hjS hjP
    rcases hjP with rfl | rfl
    · exact np1 hjS.2
    · exact np2 hjS.2
  have hpair_card : ({j₁, j₂} : Set ℕ).ncard = 2 := Set.ncard_pair hne
  have hunion : T.ncard = S.ncard + 2 := by
    rw [Set.ncard_union_eq hdisj hS_fin (Set.toFinite _), hpair_card]
  have hS5 : S.ncard = 5 := hfive
  omega

private lemma not_prime_of_mod3 {j : ℕ} (hj : 2 ≤ j) (h3 : (2 * j + 1) % 3 = 0) :
    ¬ (label j).Prime := by
  intro hp
  have hdvd : 3 ∣ label j := Nat.dvd_of_mod_eq_zero h3
  have hgt : 3 < label j := by unfold label; omega
  rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega

private lemma nbr_of_coords {p q : ℤ × ℤ}
    (h : max (p.1 - q.1).natAbs (max (p.2 - q.2).natAbs ((p.1 - q.1) + (p.2 - q.2)).natAbs) = 1) :
    Neighbor p q := h

private lemma case_q0 {r t : ℕ} (hr : 2 ≤ r) (ht : t < r - 1)
    (hnot15 : label (ringStart r + t) ≠ 15) :
    ¬ HasFive (ringStart r + t) := by
  have hpi : spiral (ringStart r + t) = ((r : ℤ), 1 - (r : ℤ) + (t : ℤ)) :=
    spiral_q0 (by omega) (by omega)
  have hrSp := ringStart_succ r
  have hrSm := ringStart_pred (show 1 ≤ r by omega)
  have hm_r := ringStart_mod3 r
  have hm_rp := ringStart_mod3 (r + 1)
  have hm_rm := ringStart_mod3 (r - 1)
  have hge_r := ringStart_ge_seven hr
  have hge_rm := ringStart_ge_one (r - 1)
  by_cases ht0 : t = 0
  · subst ht0
    have hr3 : 3 ≤ r := by
      by_contra hlt
      have hr2 : r = 2 := by omega
      subst hr2
      apply hnot15
      unfold label ringStart
      decide
    have hge_rm7 := ringStart_ge_seven (show 2 ≤ r - 1 by omega)
    let j₁ := ringStart (r + 1) + 0
    let j₂ := ringStart (r - 1) + 0
    have hsp1 := spiral_q0 (r := r + 1) (t := 0) (by omega) (by omega)
    have hsp2 := spiral_q0 (r := r - 1) (t := 0) (by omega) (by omega)
    exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
      (by unfold j₁ j₂; omega)
      (nbr_of_coords (by rw [hpi, hsp1]; omega))
      (nbr_of_coords (by rw [hpi, hsp2]; omega))
      (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
      (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
  · have hr3 : 3 ≤ r := by omega
    have hge_rm7 := ringStart_ge_seven (show 2 ≤ r - 1 by omega)
    have hmod_cases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod_cases with hm | hm | hm
    · let j₁ := ringStart (r + 1) + t
      let j₂ := ringStart (r - 1) + t
      have hsp1 := spiral_q0 (r := r + 1) (t := t) (by omega) (by omega)
      have hsp2 := spiral_q0 (r := r - 1) (t := t) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
    · let j₁ := ringStart r + (t - 1)
      let j₂ := ringStart (r - 1) + (t - 1)
      have hsp1 := spiral_q0 (r := r) (t := t - 1) (by omega) (by omega)
      have hsp2 := spiral_q0 (r := r - 1) (t := t - 1) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
    · let j₁ := ringStart r + (t + 1)
      let j₂ := ringStart (r + 1) + (t + 1)
      have hsp1 := spiral_q0 (r := r) (t := t + 1) (by omega) (by omega)
      have hsp2 := spiral_q0 (r := r + 1) (t := t + 1) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))

private lemma case_q2 {r t : ℕ} (hr : 2 ≤ r) (ht : t < r) :
    ¬ HasFive (ringStart r + 2 * r + t) := by
  have hpi := spiral_q2 (r := r) (t := t) (by omega) ht
  have hrSp := ringStart_succ r
  have hrSm := ringStart_pred (show 1 ≤ r by omega)
  have hm_r := ringStart_mod3 r
  have hm_rp := ringStart_mod3 (r + 1)
  have hm_rm := ringStart_mod3 (r - 1)
  have hge_r := ringStart_ge_seven hr
  have hge_rm := ringStart_ge_one (r - 1)
  have hmod_cases : (2 * r + t) % 3 = 0 ∨ (2 * r + t) % 3 = 1 ∨ (2 * r + t) % 3 = 2 := by omega
  rcases hmod_cases with hm | hm | hm
  · let j₁ := ringStart (r + 1) + 2 * (r + 1) + (t + 1)
    have hsp1 := spiral_q2 (r := r + 1) (t := t + 1) (by omega) (by omega)
    by_cases ht0 : t = 0
    · subst ht0
      let j₂ := ringStart (r - 1) + (r - 1) + (r - 2)
      have hsp2 := spiral_q1 (r := r - 1) (t := r - 2) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
    · let j₂ := ringStart (r - 1) + 2 * (r - 1) + (t - 1)
      have hsp2 := spiral_q2 (r := r - 1) (t := t - 1) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
  · let j₂ := ringStart (r + 1) + 2 * (r + 1) + t
    have hsp2 := spiral_q2 (r := r + 1) (t := t) (by omega) (by omega)
    by_cases ht0 : t = 0
    · subst ht0
      let j₁ := ringStart r + r + (r - 1)
      have hsp1 := spiral_q1 (r := r) (t := r - 1) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
    · let j₁ := ringStart r + 2 * r + (t - 1)
      have hsp1 := spiral_q2 (r := r) (t := t - 1) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
  · by_cases hlast : t = r - 1
    · subst hlast
      let j₁ := ringStart r + 3 * r + 0
      let j₂ := ringStart (r + 1) + 3 * (r + 1) + 0
      have hsp1 := spiral_q3 (r := r) (t := 0) (by omega) (by omega)
      have hsp2 := spiral_q3 (r := r + 1) (t := 0) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
    · let j₁ := ringStart r + 2 * r + (t + 1)
      let j₂ := ringStart (r - 1) + 2 * (r - 1) + t
      have hsp1 := spiral_q2 (r := r) (t := t + 1) (by omega) (by omega)
      have hsp2 := spiral_q2 (r := r - 1) (t := t) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))

private lemma case_q3 {r t : ℕ} (hr : 2 ≤ r) (ht : t < r - 1) :
    ¬ HasFive (ringStart r + 3 * r + t) := by
  have hpi := spiral_q3 (r := r) (t := t) (by omega) (by omega)
  have hrSp := ringStart_succ r
  have hrSm := ringStart_pred (show 1 ≤ r by omega)
  have hm_r := ringStart_mod3 r
  have hm_rp := ringStart_mod3 (r + 1)
  have hm_rm := ringStart_mod3 (r - 1)
  have hge_r := ringStart_ge_seven hr
  have hge_rm := ringStart_ge_one (r - 1)
  have hmod_cases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases hmod_cases with hm | hm | hm
  · let j₁ := ringStart (r + 1) + 3 * (r + 1) + t
    let j₂ := ringStart (r - 1) + 3 * (r - 1) + t
    have hsp1 := spiral_q3 (r := r + 1) (t := t) (by omega) (by omega)
    have hsp2 := spiral_q3 (r := r - 1) (t := t) (by omega) (by omega)
    exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
      (by unfold j₁ j₂; omega)
      (nbr_of_coords (by rw [hpi, hsp1]; omega))
      (nbr_of_coords (by rw [hpi, hsp2]; omega))
      (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
      (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
  · by_cases ht0 : t = 0
    · omega
    · let j₁ := ringStart r + 3 * r + (t - 1)
      let j₂ := ringStart (r - 1) + 3 * (r - 1) + (t - 1)
      have hsp1 := spiral_q3 (r := r) (t := t - 1) (by omega) (by omega)
      have hsp2 := spiral_q3 (r := r - 1) (t := t - 1) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
  · let j₁ := ringStart r + 3 * r + (t + 1)
    let j₂ := ringStart (r + 1) + 3 * (r + 1) + (t + 1)
    have hsp1 := spiral_q3 (r := r) (t := t + 1) (by omega) (by omega)
    have hsp2 := spiral_q3 (r := r + 1) (t := t + 1) (by omega) (by omega)
    exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
      (by unfold j₁ j₂; omega)
      (nbr_of_coords (by rw [hpi, hsp1]; omega))
      (nbr_of_coords (by rw [hpi, hsp2]; omega))
      (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
      (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))

private lemma case_q5 {r t : ℕ} (hr : 2 ≤ r) (ht : t < r) :
    ¬ HasFive (ringStart r + 5 * r + t) := by
  have hpi := spiral_q5 (r := r) (t := t) (by omega) ht
  have hrSp := ringStart_succ r
  have hrSm := ringStart_pred (show 1 ≤ r by omega)
  have hm_r := ringStart_mod3 r
  have hm_rp := ringStart_mod3 (r + 1)
  have hm_rm := ringStart_mod3 (r - 1)
  have hge_r := ringStart_ge_seven hr
  have hge_rm := ringStart_ge_one (r - 1)
  have hmod_cases : (5 * r + t) % 3 = 0 ∨ (5 * r + t) % 3 = 1 ∨ (5 * r + t) % 3 = 2 := by omega
  rcases hmod_cases with hm | hm | hm
  · let j₁ := ringStart (r + 1) + 5 * (r + 1) + (t + 1)
    have hsp1 := spiral_q5 (r := r + 1) (t := t + 1) (by omega) (by omega)
    by_cases ht0 : t = 0
    · subst ht0
      let j₂ := ringStart (r - 1) + 4 * (r - 1) + (r - 2)
      have hsp2 := spiral_q4 (r := r - 1) (t := r - 2) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
    · let j₂ := ringStart (r - 1) + 5 * (r - 1) + (t - 1)
      have hsp2 := spiral_q5 (r := r - 1) (t := t - 1) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
  · let j₂ := ringStart (r + 1) + 5 * (r + 1) + t
    have hsp2 := spiral_q5 (r := r + 1) (t := t) (by omega) (by omega)
    by_cases ht0 : t = 0
    · subst ht0
      let j₁ := ringStart r + 4 * r + (r - 1)
      have hsp1 := spiral_q4 (r := r) (t := r - 1) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
    · let j₁ := ringStart r + 5 * r + (t - 1)
      have hsp1 := spiral_q5 (r := r) (t := t - 1) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
  · by_cases hlast : t = r - 1
    · subst hlast
      let j₁ := ringStart (r + 1) + 0
      let j₂ := ringStart r + 0
      have hsp1 := spiral_q0 (r := r + 1) (t := 0) (by omega) (by omega)
      have hsp2 := spiral_q0 (r := r) (t := 0) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))
    · let j₁ := ringStart r + 5 * r + (t + 1)
      let j₂ := ringStart (r - 1) + 5 * (r - 1) + t
      have hsp1 := spiral_q5 (r := r) (t := t + 1) (by omega) (by omega)
      have hsp2 := spiral_q5 (r := r - 1) (t := t) (by omega) (by omega)
      exact not_hasFive_of_two_nonprime (j₁ := j₁) (j₂ := j₂)
        (by unfold j₁ j₂; omega)
        (nbr_of_coords (by rw [hpi, hsp1]; omega))
        (nbr_of_coords (by rw [hpi, hsp2]; omega))
        (not_prime_of_mod3 (by unfold j₁; omega) (by unfold j₁; omega))
        (not_prime_of_mod3 (by unfold j₂; omega) (by unfold j₂; omega))

private lemma inRegion_of_bounds {r q t : ℕ} (hr : 1 ≤ r) (hq : q < 6) (ht : t < r)
    (hreg : (r - 1 ≤ q * r + t ∧ q * r + t ≤ 2 * r - 1) ∨
      (4 * r - 1 ≤ q * r + t ∧ q * r + t ≤ 5 * r - 1)) :
    InRegion (ringStart r + q * r + t) := by
  have hring : ring (ringStart r + q * r + t) = r := by
    apply ring_eq_of_bounds (by omega)
    rw [ringStart_succ]
    have : q * r + t < 6 * r := by nlinarith
    omega
  unfold InRegion
  rw [hring]
  have hlab : (label (ringStart r + q * r + t) : ℤ) =
      2 * (1 + 3 * (r : ℤ) * ((r : ℤ) - 1) + ((q : ℤ) * (r : ℤ) + (t : ℤ))) + 1 := by
    unfold label ringStart
    push_cast [Nat.cast_sub hr]
    ring
  rw [hlab]
  rcases hreg with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    zify [hr, show 1 ≤ 2 * r by omega] at h1 h2
    constructor <;> nlinarith
  · right
    zify [show 1 ≤ 4 * r by omega, show 1 ≤ 5 * r by omega] at h1 h2
    constructor <;> nlinarith

theorem OMA.solution : OMA.R_oeis_a345654_R1.H1 := by
  intro i hfive hne1 hne15
  by_contra hnot
  have hi0 : i ≠ 0 := by intro hz; subst hz; exact hne1 rfl
  obtain ⟨r, q, t, hr1, hq, ht, hr_eq, hi_eq⟩ := decomp_pos (Nat.pos_of_ne_zero hi0)
  by_cases hr2 : 2 ≤ r
  · rw [hi_eq] at hfive hnot hne15
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [zero_mul, add_zero] at hfive hnot hne15
      by_cases hlast : t = r - 1
      · apply hnot
        simpa using inRegion_of_bounds (r := r) (q := 0) (t := t) hr1 (by decide) ht
          (Or.inl (by omega))
      · exact case_q0 hr2 (by omega) hne15 hfive
    · exact hnot (inRegion_of_bounds hr1 (by decide) ht (Or.inl (by omega)))
    · exact case_q2 hr2 ht hfive
    · by_cases hlast : t = r - 1
      · exact hnot (inRegion_of_bounds hr1 (by decide) ht (Or.inr (by omega)))
      · exact case_q3 hr2 (by omega) hfive
    · exact hnot (inRegion_of_bounds hr1 (by decide) ht (Or.inr (by omega)))
    · exact case_q5 hr2 ht hfive
  · have hr_one : r = 1 := by omega
    subst hr_one
    have ht0 : t = 0 := by omega
    subst ht0
    have hsp0 : spiral 0 = (0, 0) := by simp [spiral]
    have hsp3 : spiral 3 = (-1, 1) := by
      simpa [ringStart] using spiral_q2 (r := 1) (t := 0) (by decide) (by decide)
    have hsp4 : spiral 4 = (-1, 0) := by
      simpa [ringStart] using spiral_q3 (r := 1) (t := 0) (by decide) (by decide)
    have hsp5 : spiral 5 = (0, -1) := by
      simpa [ringStart] using spiral_q4 (r := 1) (t := 0) (by decide) (by decide)
    have hsp6 : spiral 6 = (1, -1) := by
      simpa [ringStart] using spiral_q5 (r := 1) (t := 0) (by decide) (by decide)
    have hsp7 : spiral 7 = (2, -1) := by
      simpa [ringStart] using spiral_q0 (r := 2) (t := 0) (by decide) (by decide)
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hi_eq] at hnot
      exact hnot (inRegion_of_bounds (r := 1) (q := 0) (t := 0) (by decide) (by decide) (by decide) (Or.inl (by decide)))
    · rw [hi_eq] at hnot
      exact hnot (inRegion_of_bounds (r := 1) (q := 1) (t := 0) (by decide) (by decide) (by decide) (Or.inl (by decide)))
    · have hi3 : i = 3 := by rw [hi_eq]; decide
      subst hi3
      exact not_hasFive_of_two_nonprime (i := 3) (j₁ := 0) (j₂ := 4)
        (by decide) (nbr_of_coords (by rw [hsp3, hsp0]; decide))
        (nbr_of_coords (by rw [hsp3, hsp4]; decide)) (by decide) (by decide) hfive
    · rw [hi_eq] at hnot
      exact hnot (inRegion_of_bounds (r := 1) (q := 3) (t := 0) (by decide) (by decide) (by decide) (Or.inr (by decide)))
    · have hi5 : i = 5 := by rw [hi_eq]; decide
      subst hi5
      exact not_hasFive_of_two_nonprime (i := 5) (j₁ := 0) (j₂ := 4)
        (by decide) (nbr_of_coords (by rw [hsp5, hsp0]; decide))
        (nbr_of_coords (by rw [hsp5, hsp4]; decide)) (by decide) (by decide) hfive
    · have hi6 : i = 6 := by rw [hi_eq]; decide
      subst hi6
      exact not_hasFive_of_two_nonprime (i := 6) (j₁ := 0) (j₂ := 7)
        (by decide) (nbr_of_coords (by rw [hsp6, hsp0]; decide))
        (nbr_of_coords (by rw [hsp6, hsp7]; decide)) (by decide) (by decide) hfive
