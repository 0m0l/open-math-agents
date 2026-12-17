import OMAStatements.S_oeis_a047947

open scoped Classical

namespace OMA.S_oeis_a047947

private lemma exists_admissible_large (n : ℕ) :
    ∃ offsets : Finset ℕ,
      0 ∈ offsets ∧ IsAdmissible offsets ∧ offsets.card = n + 1 ∧
      ∀ a ∈ offsets, a ≤ n * Nat.factorial (n + 1) := by
  classical
  let P : ℕ := Nat.factorial (n + 1)
  have hP : 0 < P := by
    dsimp [P]
    exact Nat.factorial_pos (n + 1)
  let f : ℕ → ℕ := fun j => j * P
  have hf : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    exact Nat.eq_of_mul_eq_mul_right hP hab
  let e : ℕ ↪ ℕ := ⟨f, hf⟩
  let offsets : Finset ℕ := (Finset.range (n + 1)).map e
  have hcard : offsets.card = n + 1 := by
    simp [offsets]
  refine ⟨offsets, ?_, ?_, hcard, ?_⟩
  · dsimp [offsets]
    rw [Finset.mem_map]
    exact ⟨0, by simp, by simp [e, f]⟩
  · intro p hp
    by_cases hple : p ≤ n + 1
    · refine ⟨1, ?_, ?_⟩
      · have hp2 : 2 ≤ p := hp.two_le
        omega
      · intro a ha
        rcases (Finset.mem_map.mp ha) with ⟨j, hj, hja⟩
        rw [← hja]
        change (j * P) % p ≠ 1
        have hp_dvd_P : p ∣ P := by
          dsimp [P]
          exact Nat.dvd_factorial (Nat.Prime.pos hp) hple
        have hp_dvd : p ∣ j * P := dvd_mul_of_dvd_right hp_dvd_P j
        have hmod : (j * P) % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd
        rw [hmod]
        norm_num
    · have hplt : n + 1 < p := Nat.lt_of_not_ge hple
      let T : Finset ℕ := offsets.image (fun a => a % p)
      have hTsub : T ⊆ Finset.range p := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt a (Nat.Prime.pos hp))
      have hTcard : T.card ≤ offsets.card := by
        dsimp [T]
        exact Finset.card_image_le
      have hTlt : T.card < p := by
        calc
          T.card ≤ offsets.card := hTcard
          _ = n + 1 := hcard
          _ < p := hplt
      have hne : T ≠ Finset.range p := by
        intro hEq
        have : T.card = p := by
          rw [hEq]
          exact Finset.card_range p
        omega
      have hExists : ∃ r, r ∈ Finset.range p ∧ r ∉ T := by
        by_contra h
        push_neg at h
        apply hne
        ext r
        constructor
        · intro hr
          exact hTsub hr
        · intro hr
          exact h r hr
      rcases hExists with ⟨r, hr, hrn⟩
      refine ⟨r, Finset.mem_range.mp hr, ?_⟩
      intro a ha hmod
      apply hrn
      exact Finset.mem_image.mpr ⟨a, ha, hmod⟩
  · intro a ha
    rcases (Finset.mem_map.mp ha) with ⟨j, hj, hja⟩
    rw [← hja]
    change j * P ≤ n * Nat.factorial (n + 1)
    have hjle : j ≤ n := by
      have : j < n + 1 := Finset.mem_range.mp hj
      omega
    have hPeq : P = Nat.factorial (n + 1) := rfl
    rw [hPeq]
    exact Nat.mul_le_mul_right _ hjle

private lemma card_le_widthMaximum {k : ℕ} {offsets : Finset ℕ}
    (hsub : offsets ⊆ Finset.range k)
    (h0 : 0 ∈ offsets) (hadm : IsAdmissible offsets) :
    offsets.card ≤ widthMaximum k := by
  classical
  let S : Finset (Finset ℕ) :=
    (Finset.range k).powerset.filter (fun s => 0 ∈ s ∧ IsAdmissible s)
  have hmem : offsets ∈ S := by
    dsimp [S]
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hsub, h0, hadm⟩
  have hle : offsets.card ≤ S.sup Finset.card := by
    exact Finset.le_sup hmem
  simpa [widthMaximum, S] using hle

private lemma widthMaximum_gt_of_large {n k : ℕ}
    (hk : n * Nat.factorial (n + 1) < k) :
    n < widthMaximum k := by
  classical
  rcases exists_admissible_large n with ⟨offsets, h0, hadm, hcard, hbound⟩
  have hsub : offsets ⊆ Finset.range k := by
    intro a ha
    have hale : a ≤ n * Nat.factorial (n + 1) := hbound a ha
    exact Finset.mem_range.mpr (lt_of_le_of_lt hale hk)
  have hle : offsets.card ≤ widthMaximum k := card_le_widthMaximum hsub h0 hadm
  have : n + 1 ≤ widthMaximum k := by
    simpa [hcard] using hle
  omega

private lemma finite_widthsWithMaximum (n : ℕ) :
    (widthsWithMaximum n).Finite := by
  classical
  let K : ℕ := n * Nat.factorial (n + 1)
  have hsub : widthsWithMaximum n ⊆ (Finset.range (K + 1) : Set ℕ) := by
    intro k hk
    rcases hk with ⟨hkpos, hkmax⟩
    by_contra hnot
    have hnotlt : ¬ k < K + 1 := by simpa using hnot
    have hle : K + 1 ≤ k := Nat.le_of_not_lt hnotlt
    have hk_gt : K < k := by omega
    have hgt : n < widthMaximum k :=
      widthMaximum_gt_of_large (n := n) (k := k) (by simpa [K] using hk_gt)
    omega
  exact (Finset.finite_toSet (Finset.range (K + 1))).subset hsub

private lemma finite_toFinset_card_eq {α : Type*} {s : Set α}
    (h1 h2 : s.Finite) :
    h1.toFinset.card = h2.toFinset.card := by
  have hEq : h1.toFinset = h2.toFinset := by
    ext x
    simp [Set.Finite.mem_toFinset]
  rw [hEq]

end OMA.S_oeis_a047947

open OMA.S_oeis_a047947

theorem OMA.solution : type_of% @OMA.S_oeis_a047947.main := by
  classical
  let a : {n : ℕ // 0 < n} → ℕ :=
    fun n => (finite_widthsWithMaximum n.1).toFinset.card
  refine ⟨a, ?_, ?_⟩
  · intro n
    exact ⟨finite_widthsWithMaximum n.1, rfl⟩
  · intro b hb
    funext n
    rcases hb n with ⟨hfin, hbeq⟩
    calc
      b n = hfin.toFinset.card := hbeq
      _ = (finite_widthsWithMaximum n.1).toFinset.card :=
        finite_toFinset_card_eq hfin (finite_widthsWithMaximum n.1)
      _ = a n := rfl
