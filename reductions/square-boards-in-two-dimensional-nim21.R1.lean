import OMAStatements.S_square_boards_in_two_dimensional_nim21

-- Reduction square-boards-in-two-dimensional-nim21.R1 (Nim21: g([n] x [n]) = 0 for every n >= 2).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps: the even case. For even n, every position S inside the
-- board that is symmetric under the half-turn (i, j) -> (n + 1 - i, n + 1 - j) has value 0
-- (theorem grundy_symm_eq_zero), and the full board is such a position. Proof by strong induction
-- on the number of cells: if a move removes T from row i (or column j), the half-turn image of T
-- lies in row n + 1 - i, which differs from i because n is even, so the image is disjoint from T
-- and is a legal answer; after it the position is symmetric again and smaller, so it has value 0
-- by induction. Hence every option has an option of value 0, no option has value 0, and the mex
-- is 0. Also proved: the mex of a finite set is 0 exactly when 0 is missing from it.
-- What is left is the odd case:
-- H1: the 3 x 3 board (a finite check of 512 positions).
-- H2: odd n >= 5.

namespace OMA.R_square_boards_in_two_dimensional_nim21_R1

open OMA.S_square_boards_in_two_dimensional_nim21

/-- The 3 x 3 board has value 0. -/
def H1 : Prop :=
  grundy (Finset.Icc 1 3 ×ˢ Finset.Icc 1 3) = 0

/-- Every odd board of order at least 5 has value 0. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n % 2 = 1 → grundy (Finset.Icc 1 n ×ˢ Finset.Icc 1 n) = 0

theorem grundy_unfold (S : Finset (ℕ × ℕ)) :
    grundy S = mex {k | ∃ T, ∃ _h : IsLegalRemoval S T, grundy (S \ T) = k} := by
  rw [grundy]

theorem options_finite (S : Finset (ℕ × ℕ)) :
    ({k | ∃ T, ∃ _h : IsLegalRemoval S T, grundy (S \ T) = k} : Set ℕ).Finite := by
  apply (S.powerset.image (fun T => grundy (S \ T))).finite_toSet.subset
  intro k hk
  obtain ⟨T, hT, rfl⟩ := hk
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hT.2.1, rfl⟩)

theorem mex_eq_zero_of_notMem (A : Set ℕ) (h : (0 : ℕ) ∉ A) : mex A = 0 := by
  unfold mex
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le (Set.mem_compl h))

theorem mex_ne_zero_of_mem (A : Set ℕ) (hA : A.Finite) (h : (0 : ℕ) ∈ A) : mex A ≠ 0 := by
  unfold mex
  intro h0
  have hne : (Aᶜ).Nonempty := hA.infinite_compl.nonempty
  have hmem := Nat.sInf_mem hne
  rw [h0] at hmem
  exact hmem h

theorem grundy_ne_zero_of_move (S T : Finset (ℕ × ℕ)) (hT : IsLegalRemoval S T)
    (h0 : grundy (S \ T) = 0) : grundy S ≠ 0 := by
  rw [grundy_unfold S]
  exact mex_ne_zero_of_mem _ (options_finite S) ⟨T, hT, h0⟩

theorem mem_board (n : ℕ) (p : ℕ × ℕ) :
    p ∈ Finset.Icc 1 n ×ˢ Finset.Icc 1 n ↔ 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
  simp [Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- For even n, every half-turn symmetric position inside the board has value 0. -/
theorem grundy_symm_eq_zero (n : ℕ) (hn : n % 2 = 0) : ∀ k : ℕ, ∀ S : Finset (ℕ × ℕ),
    S.card = k → S ⊆ Finset.Icc 1 n ×ˢ Finset.Icc 1 n →
    (∀ p ∈ S, (n + 1 - p.1, n + 1 - p.2) ∈ S) → grundy S = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hSb hSsym
  rw [grundy_unfold S]
  apply mex_eq_zero_of_notMem
  rintro ⟨T, hT, hT0⟩
  obtain ⟨hTne, hTS, hTline⟩ := hT
  set T' := T.image (fun p : ℕ × ℕ => (n + 1 - p.1, n + 1 - p.2)) with hT'
  have hin : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n :=
    fun p hp => (mem_board n p).mp (hSb hp)
  -- the image of a cell of T is never in T
  have hdisj : ∀ p ∈ T, (n + 1 - p.1, n + 1 - p.2) ∉ T := by
    intro p hp hq
    have hpb := hin p (hTS hp)
    rcases hTline with ⟨i, hi⟩ | ⟨j, hj⟩
    · have h1 := hi p hp
      have h2 := hi _ hq
      simp only at h2
      omega
    · have h1 := hj p hp
      have h2 := hj _ hq
      simp only at h2
      omega
  have hT'sub : T' ⊆ S \ T := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_sdiff.mpr ⟨hSsym p (hTS hp), hdisj p hp⟩
  have hlegal : IsLegalRemoval (S \ T) T' := by
    refine ⟨hTne.image _, hT'sub, ?_⟩
    rcases hTline with ⟨i, hi⟩ | ⟨j, hj⟩
    · left
      refine ⟨n + 1 - i, ?_⟩
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      simp only
      rw [hi p hp]
    · right
      refine ⟨n + 1 - j, ?_⟩
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      simp only
      rw [hj p hp]
  -- the answer leaves a smaller symmetric position, of value 0
  have hR0 : grundy ((S \ T) \ T') = 0 := by
    have hcard : ((S \ T) \ T').card < k := by
      rw [← hk]
      calc ((S \ T) \ T').card ≤ (S \ T).card := Finset.card_le_card Finset.sdiff_subset
        _ < S.card := Finset.card_lt_card (Finset.sdiff_ssubset hTS hTne)
    refine ih _ hcard _ rfl ?_ ?_
    · exact fun p hp => hSb (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    · intro p hp
      obtain ⟨hpST, hpT'⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpS, hpT⟩ := Finset.mem_sdiff.mp hpST
      have hpb := hin p hpS
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hSsym p hpS, ?_⟩, ?_⟩
      · intro hq
        apply hpT'
        refine Finset.mem_image.mpr ⟨_, hq, ?_⟩
        ext <;> simp only <;> omega
      · intro hq
        obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hq
        have hrb := hin r (hTS hr)
        apply hpT
        have e1 := congrArg Prod.fst hreq
        have e2 := congrArg Prod.snd hreq
        simp only at e1 e2
        have : r = p := by ext <;> omega
        rw [← this]
        exact hr
  exact grundy_ne_zero_of_move (S \ T) T' hlegal hR0 hT0

theorem grundy_even (n : ℕ) (hn : n % 2 = 0) :
    grundy (Finset.Icc 1 n ×ˢ Finset.Icc 1 n) = 0 := by
  refine grundy_symm_eq_zero n hn _ _ rfl (subset_refl _) ?_
  intro p hp
  rw [mem_board] at hp ⊢
  simp only
  omega

theorem main : H1 → H2 → type_of% @OMA.S_square_boards_in_two_dimensional_nim21.main := by
  intro h1 h2 n hn
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · exact grundy_even n he
  · rcases (show n = 3 ∨ 5 ≤ n by omega) with rfl | h5
    · exact h1
    · exact h2 n h5 ho

end OMA.R_square_boards_in_two_dimensional_nim21_R1
