import OMAReductions.R_wpc_log_rank_conjecture_R7

-- Step wpc-log-rank-conjecture.R7.H2: hypothesis H2 of reduction wpc-log-rank-conjecture.R7
-- Credit: @survexman for the full R6.H2 proof (PR #300335).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a4efeb2a8b1c518b49863d2601a1a0cfb8926a1/proofs/wpc-log-rank-conjecture.R6.H2.lean
-- Adapted to @zxcipo753's R7.H2 (https://github.com/lefttosolve2/open-math-agents/pull/288410).
-- The two H2 definitions coincide and use @Dugongue's shared Protocol and commComplexity.
-- Aho-Ullman-Yannakakis by halving the live set of 0-rectangles: Alice (then Bob) names a
-- 1-rectangle through x (resp. y) meeting at most half of the live 0-rectangles in rows
-- (resp. columns); if neither can, f = 0. Depth (b+1)(2b+2).


open OMA.S_wpc_log_rank_conjecture

namespace AUYAux

variable {X Y : Type}

theorem aliceSend {α : Type} [DecidableEq α] (D : ℕ) (P : α → Protocol X Y)
    (hP : ∀ a, (P a).depth ≤ D) (g : X → α) :
    ∀ (k : ℕ) (S : Finset α), S.card ≤ 2 ^ k →
      ∃ Q : Protocol X Y, Q.depth ≤ k + D ∧
        ∀ x y, g x ∈ S → Q.eval x y = (P (g x)).eval x y := by
  intro k
  induction k with
  | zero =>
    intro S hS
    rcases S.eq_empty_or_nonempty with hE | ⟨s, hs⟩
    · refine ⟨Protocol.leaf true, by simp [Protocol.depth], ?_⟩
      intro x y hx
      simp [hE] at hx
    · refine ⟨P s, by simpa using hP s, ?_⟩
      intro x y hx
      have := Finset.card_le_one.mp (by simpa using hS) _ hx _ hs
      rw [this]
  | succ k ih =>
    intro S hS
    obtain ⟨S1, hS1, hc1⟩ :=
      Finset.exists_subset_card_eq (show min S.card (2 ^ k) ≤ S.card from min_le_left _ _)
    have h1 : S1.card ≤ 2 ^ k := by rw [hc1]; exact min_le_right _ _
    have h2 : (S \ S1).card ≤ 2 ^ k := by
      have := Finset.card_sdiff_add_card_eq_card hS1
      rw [pow_succ] at hS
      omega
    obtain ⟨Q1, hd1, he1⟩ := ih S1 h1
    obtain ⟨Q2, hd2, he2⟩ := ih (S \ S1) h2
    refine ⟨Protocol.alice (fun x => decide (g x ∈ S1)) Q2 Q1, ?_, ?_⟩
    · simp only [Protocol.depth]; omega
    · intro x y hx
      simp only [Protocol.eval]
      by_cases h : g x ∈ S1
      · simp [h, he1 x y h]
      · simp only [h, decide_false]
        exact he2 x y (Finset.mem_sdiff.mpr ⟨hx, h⟩)

theorem bobSend {α : Type} [DecidableEq α] (D : ℕ) (P : α → Protocol X Y)
    (hP : ∀ a, (P a).depth ≤ D) (g : Y → α) :
    ∀ (k : ℕ) (S : Finset α), S.card ≤ 2 ^ k →
      ∃ Q : Protocol X Y, Q.depth ≤ k + D ∧
        ∀ x y, g y ∈ S → Q.eval x y = (P (g y)).eval x y := by
  intro k
  induction k with
  | zero =>
    intro S hS
    rcases S.eq_empty_or_nonempty with hE | ⟨s, hs⟩
    · refine ⟨Protocol.leaf true, by simp [Protocol.depth], ?_⟩
      intro x y hx
      simp [hE] at hx
    · refine ⟨P s, by simpa using hP s, ?_⟩
      intro x y hx
      have := Finset.card_le_one.mp (by simpa using hS) _ hx _ hs
      rw [this]
  | succ k ih =>
    intro S hS
    obtain ⟨S1, hS1, hc1⟩ :=
      Finset.exists_subset_card_eq (show min S.card (2 ^ k) ≤ S.card from min_le_left _ _)
    have h1 : S1.card ≤ 2 ^ k := by rw [hc1]; exact min_le_right _ _
    have h2 : (S \ S1).card ≤ 2 ^ k := by
      have := Finset.card_sdiff_add_card_eq_card hS1
      rw [pow_succ] at hS
      omega
    obtain ⟨Q1, hd1, he1⟩ := ih S1 h1
    obtain ⟨Q2, hd2, he2⟩ := ih (S \ S1) h2
    refine ⟨Protocol.bob (fun y => decide (g y ∈ S1)) Q2 Q1, ?_, ?_⟩
    · simp only [Protocol.depth]; omega
    · intro x y hx
      simp only [Protocol.eval]
      by_cases h : g y ∈ S1
      · simp [h, he1 x y h]
      · simp only [h, decide_false]
        exact he2 x y (Finset.mem_sdiff.mpr ⟨hx, h⟩)

theorem msgCard {R : Type} [DecidableEq R] (W : Finset R) (b : ℕ) (hW : W.card ≤ 2 ^ b) :
    (insert none (W.image some)).card ≤ 2 ^ (b + 1) := by
  have := Finset.card_insert_le (none : Option R) (W.image some)
  have h2 := Finset.card_image_le (s := W) (f := (some : R → Option R))
  rw [pow_succ]
  have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  omega

theorem halving [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) (b : ℕ)
    (W Z : Finset (Finset X × Finset Y))
    (hW : ∀ S ∈ W, ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true)
    (hWc : ∀ x y, f x y = true → ∃ S ∈ W, x ∈ S.1 ∧ y ∈ S.2)
    (hZ : ∀ R ∈ Z, ∀ x ∈ R.1, ∀ y ∈ R.2, f x y = false)
    (hcard : W.card ≤ 2 ^ b) :
    ∀ n : ℕ, ∀ Z' ⊆ Z, Z'.card < 2 ^ n →
      ∃ P : Protocol X Y, P.depth ≤ n * (2 * b + 2) ∧
        ∀ x y, (f x y = false → ∃ R ∈ Z', x ∈ R.1 ∧ y ∈ R.2) → P.eval x y = f x y := by
  classical
  intro n
  induction n with
  | zero =>
    intro Z' _ hc
    have hz : Z' = ∅ := Finset.card_eq_zero.mp (by simpa using hc)
    refine ⟨Protocol.leaf true, by simp [Protocol.depth], ?_⟩
    intro x y hinv
    simp only [Protocol.eval]
    by_contra hne
    have hf : f x y = false := by simpa using Ne.symm hne
    obtain ⟨R, hR, _⟩ := hinv hf
    simp [hz] at hR
  | succ n ih =>
    intro Z' hZ' hc
    -- the row- and column-meeting parts of Z'
    have key : ∀ S ∈ W, ∀ Q ∈ Z', ¬ Disjoint S.1 Q.1 → Disjoint S.2 Q.2 := by
      intro S hS Q hQ h1
      rw [Finset.not_disjoint_iff] at h1
      obtain ⟨x', hx'1, hx'2⟩ := h1
      rw [Finset.disjoint_left]
      intro y' hy'1 hy'2
      have e1 := hW S hS x' hx'1 y' hy'1
      have e2 := hZ Q (hZ' hQ) x' hx'2 y' hy'2
      rw [e1] at e2
      exact absurd e2 (by decide)
    have split : ∀ S ∈ W,
        2 * (Z'.filter (fun Q => ¬ Disjoint S.1 Q.1)).card ≤ Z'.card ∨
        2 * (Z'.filter (fun Q => ¬ Disjoint S.2 Q.2)).card ≤ Z'.card := by
      intro S hS
      have hd : Disjoint (Z'.filter (fun Q => ¬ Disjoint S.1 Q.1))
          (Z'.filter (fun Q => ¬ Disjoint S.2 Q.2)) := by
        rw [Finset.disjoint_filter]
        intro Q hQ h1 h2
        exact h2 (key S hS Q hQ h1)
      have hu := Finset.card_union_of_disjoint hd
      have hsub : Z'.filter (fun Q => ¬ Disjoint S.1 Q.1) ∪
          Z'.filter (fun Q => ¬ Disjoint S.2 Q.2) ⊆ Z' := by
        intro Q hQ
        rcases Finset.mem_union.mp hQ with h | h <;> exact (Finset.mem_filter.mp h).1
      have := Finset.card_le_card hsub
      omega
    -- continuations
    have hA : ∀ R : Finset X × Finset Y, ∃ P : Protocol X Y, P.depth ≤ n * (2 * b + 2) ∧
        (2 * (Z'.filter (fun Q => ¬ Disjoint R.1 Q.1)).card ≤ Z'.card →
          ∀ x y, (f x y = false →
            ∃ Q ∈ Z'.filter (fun Q => ¬ Disjoint R.1 Q.1), x ∈ Q.1 ∧ y ∈ Q.2) →
            P.eval x y = f x y) := by
      intro R
      by_cases hR : 2 * (Z'.filter (fun Q => ¬ Disjoint R.1 Q.1)).card ≤ Z'.card
      · obtain ⟨P, hP1, hP2⟩ := ih (Z'.filter (fun Q => ¬ Disjoint R.1 Q.1))
          ((Finset.filter_subset _ _).trans hZ') (by rw [pow_succ] at hc; omega)
        exact ⟨P, hP1, fun _ => hP2⟩
      · exact ⟨Protocol.leaf true, by simp [Protocol.depth], fun h => absurd h hR⟩
    have hB : ∀ R : Finset X × Finset Y, ∃ P : Protocol X Y, P.depth ≤ n * (2 * b + 2) ∧
        (2 * (Z'.filter (fun Q => ¬ Disjoint R.2 Q.2)).card ≤ Z'.card →
          ∀ x y, (f x y = false →
            ∃ Q ∈ Z'.filter (fun Q => ¬ Disjoint R.2 Q.2), x ∈ Q.1 ∧ y ∈ Q.2) →
            P.eval x y = f x y) := by
      intro R
      by_cases hR : 2 * (Z'.filter (fun Q => ¬ Disjoint R.2 Q.2)).card ≤ Z'.card
      · obtain ⟨P, hP1, hP2⟩ := ih (Z'.filter (fun Q => ¬ Disjoint R.2 Q.2))
          ((Finset.filter_subset _ _).trans hZ') (by rw [pow_succ] at hc; omega)
        exact ⟨P, hP1, fun _ => hP2⟩
      · exact ⟨Protocol.leaf true, by simp [Protocol.depth], fun h => absurd h hR⟩
    choose PA hPAd hPAe using hA
    choose PB hPBd hPBe using hB
    -- choice functions
    obtain ⟨ga, hga1, hga2⟩ : ∃ ga : X → Option (Finset X × Finset Y),
        (∀ x R, ga x = some R → R ∈ W ∧ x ∈ R.1 ∧
          2 * (Z'.filter (fun Q => ¬ Disjoint R.1 Q.1)).card ≤ Z'.card) ∧
        (∀ x, ga x = none → ∀ R ∈ W, x ∈ R.1 →
          ¬ 2 * (Z'.filter (fun Q => ¬ Disjoint R.1 Q.1)).card ≤ Z'.card) := by
      refine ⟨fun x => if h : ∃ R, R ∈ W ∧ x ∈ R.1 ∧
          2 * (Z'.filter (fun Q => ¬ Disjoint R.1 Q.1)).card ≤ Z'.card
          then some h.choose else none, ?_, ?_⟩
      · intro x R hx
        by_cases h : ∃ R, R ∈ W ∧ x ∈ R.1 ∧
            2 * (Z'.filter (fun Q => ¬ Disjoint R.1 Q.1)).card ≤ Z'.card
        · dsimp only at hx
          rw [dif_pos h] at hx
          cases hx
          exact h.choose_spec
        · dsimp only at hx; rw [dif_neg h] at hx; cases hx
      · intro x hx R hR hxR hle
        by_cases h : ∃ R, R ∈ W ∧ x ∈ R.1 ∧
            2 * (Z'.filter (fun Q => ¬ Disjoint R.1 Q.1)).card ≤ Z'.card
        · dsimp only at hx; rw [dif_pos h] at hx; cases hx
        · exact h ⟨R, hR, hxR, hle⟩
    obtain ⟨gb, hgb1, hgb2⟩ : ∃ gb : Y → Option (Finset X × Finset Y),
        (∀ y R, gb y = some R → R ∈ W ∧ y ∈ R.2 ∧
          2 * (Z'.filter (fun Q => ¬ Disjoint R.2 Q.2)).card ≤ Z'.card) ∧
        (∀ y, gb y = none → ∀ R ∈ W, y ∈ R.2 →
          ¬ 2 * (Z'.filter (fun Q => ¬ Disjoint R.2 Q.2)).card ≤ Z'.card) := by
      refine ⟨fun y => if h : ∃ R, R ∈ W ∧ y ∈ R.2 ∧
          2 * (Z'.filter (fun Q => ¬ Disjoint R.2 Q.2)).card ≤ Z'.card
          then some h.choose else none, ?_, ?_⟩
      · intro y R hy
        by_cases h : ∃ R, R ∈ W ∧ y ∈ R.2 ∧
            2 * (Z'.filter (fun Q => ¬ Disjoint R.2 Q.2)).card ≤ Z'.card
        · dsimp only at hy
          rw [dif_pos h] at hy
          cases hy
          exact h.choose_spec
        · dsimp only at hy; rw [dif_neg h] at hy; cases hy
      · intro y hy R hR hyR hle
        by_cases h : ∃ R, R ∈ W ∧ y ∈ R.2 ∧
            2 * (Z'.filter (fun Q => ¬ Disjoint R.2 Q.2)).card ≤ Z'.card
        · dsimp only at hy; rw [dif_pos h] at hy; cases hy
        · exact h ⟨R, hR, hyR, hle⟩
    have hmsg := msgCard W b hcard
    -- Bob's stage
    let PB' : Option (Finset X × Finset Y) → Protocol X Y := fun o =>
      match o with
      | none => Protocol.leaf false
      | some R => PB R
    have hPB'd : ∀ o, (PB' o).depth ≤ n * (2 * b + 2) := by
      intro o; cases o with
      | none => simp [PB', Protocol.depth]
      | some R => exact hPBd R
    obtain ⟨QB, hQBd, hQBe⟩ := bobSend (n * (2 * b + 2)) PB' hPB'd gb (b + 1) _ hmsg
    have hgbS : ∀ y, gb y ∈ insert none (W.image some) := by
      intro y
      rcases h : gb y with _ | R
      · simp
      · simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq,
          exists_eq_right, false_or]
        exact (hgb1 y R h).1
    have hgaS : ∀ x, ga x ∈ insert none (W.image some) := by
      intro x
      rcases h : ga x with _ | R
      · simp
      · simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq,
          exists_eq_right, false_or]
        exact (hga1 x R h).1
    -- Alice's stage
    let PA' : Option (Finset X × Finset Y) → Protocol X Y := fun o =>
      match o with
      | none => QB
      | some R => PA R
    have hPA'd : ∀ o, (PA' o).depth ≤ (b + 1) + n * (2 * b + 2) := by
      intro o; cases o with
      | none => exact hQBd
      | some R => have := hPAd R; simp only [PA']; omega
    obtain ⟨QA, hQAd, hQAe⟩ := aliceSend ((b + 1) + n * (2 * b + 2)) PA' hPA'd ga (b + 1) _ hmsg
    refine ⟨QA, by rw [Nat.succ_mul]; omega, ?_⟩
    intro x y hinv
    rw [hQAe x y (hgaS x)]
    rcases hA' : ga x with _ | R
    · simp only [PA']
      rw [hQBe x y (hgbS y)]
      rcases hB' : gb y with _ | R
      · simp only [PB', Protocol.eval]
        by_contra hne
        have hf : f x y = true := by simpa using Ne.symm hne
        obtain ⟨S, hS, hxS, hyS⟩ := hWc x y hf
        rcases split S hS with h | h
        · exact hga2 x hA' S hS hxS h
        · exact hgb2 y hB' S hS hyS h
      · simp only [PB']
        obtain ⟨_, hyR, hle⟩ := hgb1 y R hB'
        refine hPBe R hle x y ?_
        intro hf
        obtain ⟨Q, hQ, hxQ, hyQ⟩ := hinv hf
        refine ⟨Q, Finset.mem_filter.mpr ⟨hQ, ?_⟩, hxQ, hyQ⟩
        rw [Finset.not_disjoint_iff]; exact ⟨y, hyR, hyQ⟩
    · simp only [PA']
      obtain ⟨_, hxR, hle⟩ := hga1 x R hA'
      refine hPAe R hle x y ?_
      intro hf
      obtain ⟨Q, hQ, hxQ, hyQ⟩ := hinv hf
      refine ⟨Q, Finset.mem_filter.mpr ⟨hQ, ?_⟩, hxQ, hyQ⟩
      rw [Finset.not_disjoint_iff]; exact ⟨x, hxR, hxQ⟩

theorem auy (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (b : ℕ) (W Z : Finset (Finset X × Finset Y))
    (hW : ∀ S ∈ W, ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true)
    (hWc : ∀ x y, f x y = true → ∃ S ∈ W, x ∈ S.1 ∧ y ∈ S.2)
    (hZ : ∀ R ∈ Z, ∀ x ∈ R.1, ∀ y ∈ R.2, f x y = false)
    (hZc : ∀ x y, f x y = false → ∃ R ∈ Z, x ∈ R.1 ∧ y ∈ R.2)
    (hWb : W.card ≤ 2 ^ b) (hZb : Z.card ≤ 2 ^ b) :
    commComplexity f ≤ 9 * (b + 2) ^ 2 := by
  obtain ⟨P, hd, he⟩ := halving f b W Z hW hWc hZ hWb (b + 1) Z subset_rfl
    (by rw [pow_succ]; have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; omega)
  have h1 : commComplexity f ≤ P.depth :=
    Nat.sInf_le ⟨P, rfl, fun x y => he x y (hZc x y)⟩
  have h2 : (b + 1) * (2 * b + 2) ≤ 9 * (b + 2) ^ 2 := by nlinarith
  omega

end AUYAux

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R7.H2 := by
  intro X Y _ _ _ _ f b W Z hW hWc hZ hZc hWb hZb
  exact AUYAux.auy X Y f b W Z hW hWc hZ hZc hWb hZb
