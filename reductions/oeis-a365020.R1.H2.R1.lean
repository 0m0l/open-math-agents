import OMAReductions.R_oeis_a365020_R1

/-
  Each of the 35 known terms of A365020 that are strictly less than 78
  is exhibited as a sum of seven positive fifth powers.  The leftover
  claims are that these are the only terms below 78, and that every
  integer k ≥ 78 is a term; together they give a(n) = n + 42 for n ≥ 36.
-/

namespace OMA.R_oeis_a365020_R1_H2_R1

open OMA.S_oeis_a365020

private theorem isTerm_of (k : ℕ) (y : Fin 7 → ℕ)
    (hpos : ∀ i, 0 < y i) (hs : k ^ 5 = ∑ i, y i ^ 5) : IsTerm k :=
  ⟨y, hpos, hs⟩

private theorem listed_card :
    ({23, 26, 30, 34, 35, 38, 40, 41, 42, 46, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76} : Finset ℕ).card = 35 := by
  decide

private theorem listed_lt {k : ℕ}
    (hk : k ∈ ({23, 26, 30, 34, 35, 38, 40, 41, 42, 46, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76} : Finset ℕ)) :
    k < 78 := by
  fin_cases hk <;> decide

private theorem listed_term {k : ℕ}
    (hk : k ∈ ({23, 26, 30, 34, 35, 38, 40, 41, 42, 46, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76} : Finset ℕ)) :
    IsTerm k := by
  fin_cases hk
  · exact isTerm_of 23 ![1, 7, 8, 14, 15, 18, 20] (by decide) (by decide)
  · exact isTerm_of 26 ![3, 5, 5, 11, 19, 21, 22] (by decide) (by decide)
  · exact isTerm_of 30 ![1, 6, 6, 14, 15, 19, 29] (by decide) (by decide)
  · exact isTerm_of 34 ![1, 4, 5, 12, 13, 29, 30] (by decide) (by decide)
  · exact isTerm_of 35 ![6, 8, 12, 19, 23, 25, 32] (by decide) (by decide)
  · exact isTerm_of 38 ![1, 5, 5, 8, 18, 24, 37] (by decide) (by decide)
  · exact isTerm_of 40 ![1, 10, 10, 14, 29, 31, 35] (by decide) (by decide)
  · exact isTerm_of 41 ![9, 11, 11, 17, 18, 25, 40] (by decide) (by decide)
  · exact isTerm_of 42 ![4, 7, 12, 16, 25, 28, 40] (by decide) (by decide)
  · exact isTerm_of 46 ![2, 14, 16, 28, 30, 36, 40] (by decide) (by decide)
  · exact isTerm_of 49 ![7, 18, 28, 34, 37, 37, 38] (by decide) (by decide)
  · exact isTerm_of 51 ![11, 20, 24, 30, 31, 41, 44] (by decide) (by decide)
  · exact isTerm_of 52 ![6, 10, 10, 22, 38, 42, 44] (by decide) (by decide)
  · exact isTerm_of 53 ![6, 21, 24, 34, 34, 36, 48] (by decide) (by decide)
  · exact isTerm_of 54 ![2, 14, 15, 21, 30, 43, 49] (by decide) (by decide)
  · exact isTerm_of 55 ![3, 9, 13, 22, 37, 41, 50] (by decide) (by decide)
  · exact isTerm_of 56 ![2, 18, 26, 33, 33, 47, 47] (by decide) (by decide)
  · exact isTerm_of 57 ![4, 21, 24, 27, 38, 41, 52] (by decide) (by decide)
  · exact isTerm_of 58 ![6, 14, 18, 20, 25, 39, 56] (by decide) (by decide)
  · exact isTerm_of 59 ![2, 24, 27, 28, 34, 38, 56] (by decide) (by decide)
  · exact isTerm_of 60 ![2, 12, 12, 28, 30, 38, 58] (by decide) (by decide)
  · exact isTerm_of 61 ![1, 6, 9, 19, 45, 50, 51] (by decide) (by decide)
  · exact isTerm_of 62 ![10, 19, 32, 36, 45, 48, 52] (by decide) (by decide)
  · exact isTerm_of 63 ![10, 24, 26, 39, 43, 45, 56] (by decide) (by decide)
  · exact isTerm_of 64 ![2, 12, 28, 28, 37, 48, 59] (by decide) (by decide)
  · exact isTerm_of 67 ![3, 15, 32, 40, 49, 52, 56] (by decide) (by decide)
  · exact isTerm_of 68 ![2, 8, 10, 24, 26, 58, 60] (by decide) (by decide)
  · exact isTerm_of 69 ![3, 10, 15, 28, 47, 57, 59] (by decide) (by decide)
  · exact isTerm_of 70 ![12, 16, 24, 38, 46, 50, 64] (by decide) (by decide)
  · exact isTerm_of 71 ![20, 23, 31, 32, 35, 41, 69] (by decide) (by decide)
  · exact isTerm_of 72 ![5, 7, 12, 39, 45, 46, 68] (by decide) (by decide)
  · exact isTerm_of 73 ![2, 4, 7, 38, 51, 58, 63] (by decide) (by decide)
  · exact isTerm_of 74 ![2, 9, 21, 27, 39, 58, 68] (by decide) (by decide)
  · exact isTerm_of 75 ![5, 16, 19, 36, 57, 59, 63] (by decide) (by decide)
  · exact isTerm_of 76 ![2, 10, 10, 16, 36, 48, 74] (by decide) (by decide)

private theorem isTerm_infinite (h2 : ∀ k : ℕ, 78 ≤ k → IsTerm k) :
    (Set.ofPred IsTerm).Infinite := by
  have hinj : Function.Injective (fun n : ℕ => n + 78) :=
    fun a b h => Nat.add_right_cancel h
  have hsub : Set.range (fun n : ℕ => n + 78) ⊆ Set.ofPred IsTerm := by
    intro k hk
    rcases hk with ⟨n, rfl⟩
    exact h2 (n + 78) (Nat.le_add_left 78 n)
  exact Set.Infinite.mono hsub (Set.infinite_range_of_injective hinj)

private theorem nth_35 (h1 : ∀ k : ℕ, k < 78 → IsTerm k → k ∈ ({23, 26, 30, 34, 35, 38, 40, 41, 42, 46, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76} : Finset ℕ)) (h2 : ∀ k : ℕ, 78 ≤ k → IsTerm k) : Nat.nth IsTerm 35 = 78 := by
  have hinf := isTerm_infinite h2
  have h78 : IsTerm 78 := h2 78 (by decide)
  obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := IsTerm) h78
  let F : Finset ℕ :=
    {23, 26, 30, 34, 35, 38, 40, 41, 42, 46, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59,
      60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76}
  have himage : (Finset.range k).image (Nat.nth IsTerm) ⊆ F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hi' : i < k := Finset.mem_range.mp hi
    have hlt : Nat.nth IsTerm i < 78 := by
      rw [← hk]
      exact (Nat.nth_lt_nth hinf).mpr hi'
    exact h1 _ hlt (Nat.nth_mem_of_infinite hinf i)
  have hinj : Set.InjOn (Nat.nth IsTerm) (Finset.range k : Set ℕ) := by
    intro a _ b _ heq
    exact Nat.nth_injective hinf heq
  have hk_le : k ≤ 35 := by
    have : k ≤ F.card := by
      have hceq : ((Finset.range k).image (Nat.nth IsTerm)).card = k := by
        simpa [Finset.card_range] using (Finset.card_image_iff.2 hinj)
      have : ((Finset.range k).image (Nat.nth IsTerm)).card ≤ F.card :=
        Finset.card_le_card himage
      omega
    have Fcard : F.card = 35 := listed_card
    omega
  have hFsub : F ⊆ (Finset.range k).image (Nat.nth IsTerm) := by
    intro x hx
    obtain ⟨j, hj⟩ := Nat.subset_range_nth (p := IsTerm) (listed_term hx)
    have hjk : j < k :=
      (Nat.nth_lt_nth hinf).mp (by
        rw [hj, hk]
        exact listed_lt hx)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjk, hj⟩
  have hkeq : k = 35 := by
    have himg_eq : (Finset.range k).image (Nat.nth IsTerm) = F :=
      Finset.Subset.antisymm himage hFsub
    have : k = F.card := by
      have hceq : ((Finset.range k).image (Nat.nth IsTerm)).card = k := by
        simpa [Finset.card_range] using (Finset.card_image_iff.2 hinj)
      rw [← hceq, himg_eq]
    have Fcard : F.card = 35 := listed_card
    omega
  rw [← hkeq, hk]


private theorem sInf_Ioi (n : ℕ) : sInf (Set.Ioi n) = n + 1 := by
  have hleast : IsLeast (Set.Ioi n) (n + 1) := by
    refine ⟨Nat.lt_succ_self n, ?_⟩
    intro m hm
    exact Nat.succ_le_of_lt hm
  exact hleast.csInf_eq

private theorem nth_tail (h1 : ∀ k : ℕ, k < 78 → IsTerm k → k ∈ ({23, 26, 30, 34, 35, 38, 40, 41, 42, 46, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76} : Finset ℕ)) (h2 : ∀ k : ℕ, 78 ≤ k → IsTerm k) (i : ℕ) :
    Nat.nth IsTerm (35 + i) = 78 + i := by
  induction i with
  | zero =>
      simpa using nth_35 h1 h2
  | succ i ih =>
      have hinf := isTerm_infinite h2
      have hsInf :
          Nat.nth IsTerm (35 + i + 1) =
            sInf {x | IsTerm x ∧ ∀ j < 35 + i + 1, Nat.nth IsTerm j < x} :=
        Nat.nth_eq_sInf IsTerm (35 + i + 1)
      have hset :
          {x | IsTerm x ∧ ∀ j < 35 + i + 1, Nat.nth IsTerm j < x} =
            Set.Ioi (78 + i) := by
        ext x
        constructor
        · intro hx
          have : Nat.nth IsTerm (35 + i) < x := hx.2 (35 + i) (by omega)
          simpa [ih] using this
        · intro hx
          have hx' : 78 + i < x := Set.mem_Ioi.mp hx
          refine ⟨h2 x (by omega), fun j hj => ?_⟩
          have hj' : j ≤ 35 + i := by omega
          have : Nat.nth IsTerm j ≤ Nat.nth IsTerm (35 + i) :=
            (Nat.nth_le_nth hinf).mpr hj'
          omega
      have hs : sInf (Set.Ioi (78 + i)) = 78 + i + 1 := sInf_Ioi (78 + i)
      calc
        Nat.nth IsTerm (35 + (i + 1)) = Nat.nth IsTerm (35 + i + 1) := by ring_nf
        _ = sInf (Set.Ioi (78 + i)) := by rw [hsInf, hset]
        _ = 78 + i + 1 := hs
        _ = 78 + (i + 1) := by ring

/-- There is no term of A365020 below 78 other than the 35 listed values. -/
def H1 : Prop :=
  ∀ k : ℕ, k < 78 → IsTerm k →
    k ∈ ({23, 26, 30, 34, 35, 38, 40, 41, 42, 46, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76} : Finset ℕ)

/-- Every integer k ≥ 78 is a term of A365020. -/
def H2 : Prop :=
  ∀ k : ℕ, 78 ≤ k → IsTerm k

theorem main : H1 → H2 → OMA.R_oeis_a365020_R1.H2 := by
  intro h1 h2 n hn
  have hidx : n - 1 = 35 + (n - 36) := by omega
  have hval : Nat.nth IsTerm (n - 1) = 78 + (n - 36) := by
    rw [hidx]
    exact nth_tail h1 h2 (n - 36)
  have harith : 78 + (n - 36) = n + 42 := by omega
  simpa [a, harith] using hval

end OMA.R_oeis_a365020_R1_H2_R1
