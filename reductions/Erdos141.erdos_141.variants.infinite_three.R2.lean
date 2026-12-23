import FormalConjectures.ErdosProblems.«141»

namespace OMA.R_Erdos141_erdos_141_variants_infinite_three_R2

/-- The count of prime endpoint pairs is unbounded. -/
def H1 : Prop :=
  let x := fun t : ℕ => 210 * t + 47
  ∀ m : ℕ, ∃ n : ℕ,
    m ≤ ((Finset.range n).filter
      (fun t => (x t).Prime ∧ (x t + 12).Prime)).card

/-- At arbitrarily large cutoffs, the composite midpoints leave a square-root margin. -/
def H2 : Prop :=
  let x := fun t : ℕ => 210 * t + 47
  let pairs := fun n : ℕ => (Finset.range n).filter
    (fun t => (x t).Prime ∧ (x t + 12).Prime)
  ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
    ((pairs n).filter (fun t => ¬ (x t + 6).Prime)).card +
      Nat.sqrt (pairs n).card ≤ (pairs n).card

/-- Two parameter values suffice to certify admissibility of the triple. -/
theorem admissible (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, ¬ p ∣ (210 * t + 47) * (210 * t + 53) * (210 * t + 59) := by
  by_cases h : p ∣ 146969
  · refine ⟨1, ?_⟩
    change ¬ p ∣ 18181979
    intro h'
    have hg : Nat.gcd 146969 18181979 = 1 := by decide
    have hd := Nat.dvd_gcd h h'
    rw [hg] at hd
    exact hp.not_dvd_one hd
  · exact ⟨0, h⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @Erdos141.erdos_141.variants.infinite_three := by
  intro h1 h2
  let x := fun t : ℕ => 210 * t + 47
  let A := fun n : ℕ => (Finset.range n).filter
    (fun t => (x t).Prime ∧ (x t + 12).Prime)
  let B := fun n : ℕ => (A n).filter (fun t => ¬ (x t + 6).Prime)
  let G := fun n : ℕ => (A n).filter (fun t => (x t + 6).Prime)
  change (∀ m : ℕ, ∃ n : ℕ, m ≤ (A n).card) at h1
  change (∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧
    (B n).card + Nat.sqrt (A n).card ≤ (A n).card) at h2

  let T : Set ℕ := {t | (x t).Prime ∧ (x t + 6).Prime ∧ (x t + 12).Prime}
  have hT : T.Infinite := by
    apply Set.infinite_of_not_bddAbove
    apply not_bddAbove_iff.mpr
    intro k
    obtain ⟨n₀, hn₀⟩ := h1 ((k + 2) * (k + 2))
    obtain ⟨n, hn, hbound⟩ := h2 n₀
    have hsub : A n₀ ⊆ A n := by
      intro t ht
      simp only [A, Finset.mem_filter, Finset.mem_range] at ht ⊢
      exact ⟨ht.1.trans_le hn, ht.2⟩
    have hsqrt : k + 2 ≤ Nat.sqrt (A n).card :=
      Nat.le_sqrt.mpr (hn₀.trans (Finset.card_le_card hsub))
    have hsplit : (G n).card + (B n).card = (A n).card :=
      Finset.card_filter_add_card_filter_not (s := A n) (fun t => (x t + 6).Prime)
    have hcard : (Finset.range (k + 1)).card < (G n).card := by
      rw [Finset.card_range]
      omega
    obtain ⟨t, ht, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have hkt : ¬ t < k + 1 := fun h => hout (Finset.mem_range.mpr h)
    simp only [G, A, Finset.mem_filter, Finset.mem_range] at ht
    exact ⟨t, ⟨ht.1.2.1, ht.2, ht.1.2.2⟩, by omega⟩

  have firstThree (f : ℕ → ℕ) :
      {f n | (n : ℕ) (_ : (n : ℕ∞) < 3)} = ({f 0, f 1, f 2} : Set ℕ) := by
    ext y
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < 3 := ENat.natCast_lt_natCast.mp hn
      interval_cases n <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact ⟨0, ENat.natCast_lt_natCast.mpr (by decide : (0 : ℕ) < 3), rfl⟩
      · exact ⟨1, ENat.natCast_lt_natCast.mpr (by decide : (1 : ℕ) < 3), rfl⟩
      · exact ⟨2, ENat.natCast_lt_natCast.mpr (by decide : (2 : ℕ) < 3), rfl⟩

  have hnext {i u v : ℕ} (hi : Nat.nth Nat.Prime i = u)
      (hv : v.Prime) (huv : u < v) (hgap : ∀ q, u < q → q < v → ¬ q.Prime) :
      Nat.nth Nat.Prime (i + 1) = v := by
    have hlo : u < Nat.nth Nat.Prime (i + 1) := by
      rw [← hi]
      exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    have hle : Nat.nth Nat.Prime (i + 1) ≤ v := by
      apply le_of_not_gt
      intro h
      have hb := Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) h hv
      rw [hi] at hb
      exact (not_le_of_gt huv) hb
    exact (lt_or_eq_of_le hle).resolve_left
      (fun h => hgap _ hlo h (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _))

  let F := fun t : ℕ => ({x t, x t + 6, x t + 12} : Set ℕ)
  refine Set.infinite_of_injOn_mapsTo (s := T) (f := F) ?_ ?_ hT
  · intro t _ u _ e
    have ht : x t ∈ F u := by
      rw [← e]
      simp [F]
    have hu : x u ∈ F t := by
      rw [e]
      simp [F]
    simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at ht hu
    dsimp only [x] at ht hu
    omega
  · intro t ht
    let a := x t
    change a.Prime ∧ (a + 6).Prime ∧ (a + 12).Prime at ht
    obtain ⟨h₀, h₆, h₁₂⟩ := ht
    have ha : 47 ≤ a := by
      dsimp [a, x]
      omega
    have hcomp (j : ℕ) (hj : 0 < j) (hj' : j < 12) (hne : j ≠ 6) :
        ¬ (a + j).Prime := by
      let d := Nat.gcd 210 (47 + j)
      have hd : 1 < d ∧ d ≤ 14 := by
        dsimp only [d]
        interval_cases j <;> first | contradiction | decide
      have hdiv : d ∣ a + j := by
        change d ∣ (210 * t + 47) + j
        rw [Nat.add_assoc]
        exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left 210 (47 + j)) t)
          (Nat.gcd_dvd_right 210 (47 + j))
      intro hp
      rcases hp.eq_one_or_self_of_dvd d hdiv with he | he
      · exact (ne_of_gt hd.1) he
      · exact (ne_of_lt (lt_of_le_of_lt hd.2 (by omega : 14 < a + j))) he
    have hgap (q : ℕ) (hlo : a < q) (hhi : q < a + 12) (hne : q ≠ a + 6) :
        ¬ q.Prime := by
      have he : a + (q - a) = q := by omega
      simpa only [he] using hcomp (q - a) (by omega) (by omega) (by omega)

    have hc : ENat.card ({a, a + 6, a + 12} : Set ℕ) = 3 := by
      change ({a, a + 6, a + 12} : Set ℕ).encard = 3
      exact Set.encard_eq_three.mpr
        ⟨a, a + 6, a + 12, by omega, by omega, by omega, rfl⟩
    change ({a, a + 6, a + 12} : Set ℕ).IsAPOfLength 3 ∧
      Erdos141.Set.IsPrimeProgressionOfLength ({a, a + 6, a + 12} : Set ℕ) 3
    constructor
    · unfold Set.IsAPOfLength Set.IsAPOfLengthWith
      refine ⟨a, 6, hc, ?_⟩
      simpa [nsmul_eq_mul] using (firstThree (fun n => a + n • (6 : ℕ))).symm
    · obtain ⟨i, _, hi⟩ := Nat.exists_lt_card_nth_eq h₀
      have hi₁ : Nat.nth Nat.Prime (i + 1) = a + 6 := by
        refine hnext hi h₆ (by omega) ?_
        intro q hlo hhi
        exact hgap q hlo (by omega) (by omega)
      have hi₂ : Nat.nth Nat.Prime (i + 2) = a + 12 := by
        have hj : Nat.nth Nat.Prime ((i + 1) + 1) = a + 12 := by
          refine hnext hi₁ h₁₂ (by omega) ?_
          intro q hlo hhi
          exact hgap q (by omega) hhi (by omega)
        simpa only [Nat.add_assoc] using hj
      unfold Erdos141.Set.IsPrimeProgressionOfLength
      refine ⟨i, hc, ?_⟩
      simpa only [Nat.add_zero, hi, hi₁, hi₂] using
        (firstThree (fun n => Nat.nth Nat.Prime (i + n))).symm

end OMA.R_Erdos141_erdos_141_variants_infinite_three_R2
