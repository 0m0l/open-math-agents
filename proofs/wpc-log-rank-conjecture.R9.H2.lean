import OMAReductions.R_wpc_log_rank_conjecture_R9

-- Step wpc-log-rank-conjecture.R9.H2: hypothesis H2 of reduction wpc-log-rank-conjecture.R9
-- Aho-Ullman-Yannakakis theorem: monochromatic rectangle covers of size <= 2^b give
-- deterministic communication complexity D(f) <= (b + 1) * (b + 2) <= 9 * (b + 2)^2.

namespace OMA.P_wpc_log_rank_conjecture_R9_H2

open OMA.S_wpc_log_rank_conjecture

/-- Alice sends the lowest `k` bits of `g x` (LSB first) and continues with `cont (g x)`. -/
private def aliceSendBits {X Y : Type} :
    ℕ → (X → ℕ) → (ℕ → Protocol X Y) → Protocol X Y
  | 0, _, cont => cont 0
  | k + 1, g, cont =>
      Protocol.alice (fun x => decide (g x % 2 = 1))
        (aliceSendBits k (fun x => g x / 2) (fun q => cont (2 * q)))
        (aliceSendBits k (fun x => g x / 2) (fun q => cont (2 * q + 1)))

private lemma aliceSendBits_eval {X Y : Type} (k : ℕ) (g : X → ℕ)
    (cont : ℕ → Protocol X Y) (x : X) (y : Y) (hg : g x < 2 ^ k) :
    (aliceSendBits k g cont).eval x y = (cont (g x)).eval x y := by
  induction k generalizing g cont with
  | zero =>
      have hx : g x = 0 := by
        simpa using hg
      simp [aliceSendBits, hx]
  | succ k ih =>
      have hdiv : g x / 2 < 2 ^ k := by
        rw [pow_succ'] at hg
        omega
      dsimp only [aliceSendBits, Protocol.eval]
      by_cases hmod : g x % 2 = 1
      · simp only [hmod, decide_true, ↓reduceIte]
        rw [ih (fun x => g x / 2) (fun q => cont (2 * q + 1)) hdiv]
        have hrec : 2 * (g x / 2) + 1 = g x := by omega
        rw [hrec]
      · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ih (fun x => g x / 2) (fun q => cont (2 * q)) hdiv]
        have hrec : 2 * (g x / 2) = g x := by omega
        rw [hrec]

private lemma aliceSendBits_depth {X Y : Type} (k : ℕ) (g : X → ℕ)
    (cont : ℕ → Protocol X Y) (D : ℕ) (hD : ∀ m, (cont m).depth ≤ D) :
    (aliceSendBits k g cont).depth ≤ k + D := by
  induction k generalizing g cont with
  | zero =>
      simpa [aliceSendBits] using hD 0
  | succ k ih =>
      dsimp only [aliceSendBits, Protocol.depth]
      have h0 : (aliceSendBits k (fun x => g x / 2) (fun q => cont (2 * q))).depth ≤ k + D :=
        ih (fun x => g x / 2) (fun q => cont (2 * q)) (fun q => hD (2 * q))
      have h1 : (aliceSendBits k (fun x => g x / 2) (fun q => cont (2 * q + 1))).depth ≤ k + D :=
        ih (fun x => g x / 2) (fun q => cont (2 * q + 1)) (fun q => hD (2 * q + 1))
      have hmax : max (aliceSendBits k (fun x => g x / 2) (fun q => cont (2 * q))).depth
          (aliceSendBits k (fun x => g x / 2) (fun q => cont (2 * q + 1))).depth ≤ k + D :=
        max_le h0 h1
      omega

/-- Bob sends the lowest `k` bits of `g y` (LSB first) and continues with `cont (g y)`. -/
private def bobSendBits {X Y : Type} :
    ℕ → (Y → ℕ) → (ℕ → Protocol X Y) → Protocol X Y
  | 0, _, cont => cont 0
  | k + 1, g, cont =>
      Protocol.bob (fun y => decide (g y % 2 = 1))
        (bobSendBits k (fun y => g y / 2) (fun q => cont (2 * q)))
        (bobSendBits k (fun y => g y / 2) (fun q => cont (2 * q + 1)))

private lemma bobSendBits_eval {X Y : Type} (k : ℕ) (g : Y → ℕ)
    (cont : ℕ → Protocol X Y) (x : X) (y : Y) (hg : g y < 2 ^ k) :
    (bobSendBits k g cont).eval x y = (cont (g y)).eval x y := by
  induction k generalizing g cont with
  | zero =>
      have hy : g y = 0 := by
        simpa using hg
      simp [bobSendBits, hy]
  | succ k ih =>
      have hdiv : g y / 2 < 2 ^ k := by
        rw [pow_succ'] at hg
        omega
      dsimp only [bobSendBits, Protocol.eval]
      by_cases hmod : g y % 2 = 1
      · simp only [hmod, decide_true, ↓reduceIte]
        rw [ih (fun y => g y / 2) (fun q => cont (2 * q + 1)) hdiv]
        have hrec : 2 * (g y / 2) + 1 = g y := by omega
        rw [hrec]
      · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [ih (fun y => g y / 2) (fun q => cont (2 * q)) hdiv]
        have hrec : 2 * (g y / 2) = g y := by omega
        rw [hrec]

private lemma bobSendBits_depth {X Y : Type} (k : ℕ) (g : Y → ℕ)
    (cont : ℕ → Protocol X Y) (D : ℕ) (hD : ∀ m, (cont m).depth ≤ D) :
    (bobSendBits k g cont).depth ≤ k + D := by
  induction k generalizing g cont with
  | zero =>
      simpa [bobSendBits] using hD 0
  | succ k ih =>
      dsimp only [bobSendBits, Protocol.depth]
      have h0 : (bobSendBits k (fun y => g y / 2) (fun q => cont (2 * q))).depth ≤ k + D :=
        ih (fun y => g y / 2) (fun q => cont (2 * q)) (fun q => hD (2 * q))
      have h1 : (bobSendBits k (fun y => g y / 2) (fun q => cont (2 * q + 1))).depth ≤ k + D :=
        ih (fun y => g y / 2) (fun q => cont (2 * q + 1)) (fun q => hD (2 * q + 1))
      have hmax : max (bobSendBits k (fun y => g y / 2) (fun q => cont (2 * q))).depth
          (bobSendBits k (fun y => g y / 2) (fun q => cont (2 * q + 1))).depth ≤ k + D :=
        max_le h0 h1
      omega

/-- A `1`-rectangle and a `0`-rectangle must be either row-disjoint or column-disjoint. -/
private lemma rect_row_or_col_disjoint {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (S R : Finset X × Finset Y)
    (hS : ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true)
    (hR : ∀ x ∈ R.1, ∀ y ∈ R.2, f x y = false) :
    Disjoint S.1 R.1 ∨ Disjoint S.2 R.2 := by
  by_contra h
  push Not at h
  obtain ⟨x, hxS, hxR⟩ := Finset.not_disjoint_iff.mp h.1
  obtain ⟨y, hyS, hyR⟩ := Finset.not_disjoint_iff.mp h.2
  have ht := hS x hxS y hyS
  have hf := hR x hxR y hyR
  rw [ht] at hf
  exact Bool.noConfusion hf

/-- Eliminating at least half of `Z'` halves the `2 ^ (r + 1)` cardinality ceiling to `< 2 ^ r`. -/
private lemma card_filter_not_lt {α : Type} [DecidableEq α] (Z' : Finset α) (p : α → Prop)
    [DecidablePred p] (r : ℕ) (hZ' : Z'.card < 2 ^ (r + 1))
    (hhalf : Z'.card ≤ 2 * (Z'.filter p).card) :
    (Z'.filter (fun a => ¬ p a)).card < 2 ^ r := by
  have hdisj : Disjoint (Z'.filter p) (Z'.filter (fun a => ¬ p a)) :=
    Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp)
  have hunion : (Z'.filter p) ∪ (Z'.filter (fun a => ¬ p a)) = Z' := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hpa : p a
    · exact ⟨fun h => h.elim And.left And.left, fun ha => Or.inl ⟨ha, hpa⟩⟩
    · exact ⟨fun h => h.elim And.left And.left, fun ha => Or.inr ⟨ha, hpa⟩⟩
  have hsum : (Z'.filter p).card + (Z'.filter (fun a => ¬ p a)).card = Z'.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [pow_succ'] at hZ'
  omega

/-- Inductive core of Aho-Ullman-Yannakakis: if every `0`-input is still covered by `Z' ⊆ Z`
with `Z'.card < 2 ^ r`, there is a protocol of depth `≤ r * (b + 2)` exact on all such inputs. -/
private lemma exists_protocol_aux {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (b : ℕ) (W Z : Finset (Finset X × Finset Y))
    (hW : ∀ S ∈ W, ∀ x ∈ S.1, ∀ y ∈ S.2, f x y = true)
    (hWcov : ∀ x y, f x y = true → ∃ S ∈ W, x ∈ S.1 ∧ y ∈ S.2)
    (hZ : ∀ R ∈ Z, ∀ x ∈ R.1, ∀ y ∈ R.2, f x y = false)
    (hWcard : W.card ≤ 2 ^ b) :
    ∀ (r : ℕ) (Z' : Finset (Finset X × Finset Y)), Z' ⊆ Z → Z'.card < 2 ^ r →
      ∃ P : Protocol X Y, P.depth ≤ r * (b + 2) ∧
        ∀ x y, (f x y = false → ∃ R ∈ Z', x ∈ R.1 ∧ y ∈ R.2) → P.eval x y = f x y := by
  classical
  intro r
  induction r with
  | zero =>
      intro Z' _ hcard
      have hemp : Z' = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
      refine ⟨Protocol.leaf true, by simp [Protocol.depth], ?_⟩
      intro x y hcov
      cases hfx : f x y with
      | true => rfl
      | false =>
          obtain ⟨R, hR, _⟩ := hcov hfx
          rw [hemp] at hR
          exact False.elim (Finset.notMem_empty R hR)
  | succ r ih =>
      intro Z' hZ'sub hZ'card
      let W_A : Finset (Finset X × Finset Y) :=
        W.filter (fun S => Z'.card ≤ 2 * (Z'.filter (fun R => Disjoint S.1 R.1)).card)
      let W_B : Finset (Finset X × Finset Y) :=
        W.filter (fun S => Z'.card ≤ 2 * (Z'.filter (fun R => Disjoint S.2 R.2)).card)
      have hW_split : ∀ S ∈ W, S ∈ W_A ∨ S ∈ W_B := by
        intro S hS
        have hsub : Z' ⊆
            (Z'.filter (fun R => Disjoint S.1 R.1)) ∪
            (Z'.filter (fun R => Disjoint S.2 R.2)) := by
          intro R hR
          rcases rect_row_or_col_disjoint f S R (hW S hS) (hZ R (hZ'sub hR)) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hR, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR, h2⟩)
        have hle : Z'.card ≤
            (Z'.filter (fun R => Disjoint S.1 R.1)).card +
            (Z'.filter (fun R => Disjoint S.2 R.2)).card :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        by_cases hA : Z'.card ≤ 2 * (Z'.filter (fun R => Disjoint S.1 R.1)).card
        · exact Or.inl (Finset.mem_filter.mpr ⟨hS, hA⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hS, by omega⟩)
      let lA : List (Finset X × Finset Y) := W_A.toList
      let lB : List (Finset X × Finset Y) := W_B.toList
      have hlA_le : lA.length ≤ 2 ^ b := by
        calc lA.length = W_A.card := Finset.length_toList W_A
          _ ≤ W.card := Finset.card_filter_le W _
          _ ≤ 2 ^ b := hWcard
      have hlB_le : lB.length ≤ 2 ^ b := by
        calc lB.length = W_B.card := Finset.length_toList W_B
          _ ≤ W.card := Finset.card_filter_le W _
          _ ≤ 2 ^ b := hWcard
      let Z_A : ℕ → Finset (Finset X × Finset Y) := fun m =>
        if hm : m < lA.length then Z'.filter (fun R => ¬ Disjoint (lA[m]'hm).1 R.1) else ∅
      let Z_B : ℕ → Finset (Finset X × Finset Y) := fun m =>
        if hm : m < lB.length then Z'.filter (fun R => ¬ Disjoint (lB[m]'hm).2 R.2) else ∅
      have hZA_step : ∀ m : ℕ, ∃ P : Protocol X Y, P.depth ≤ r * (b + 2) ∧
          ∀ x y, (f x y = false → ∃ R ∈ Z_A m, x ∈ R.1 ∧ y ∈ R.2) → P.eval x y = f x y := by
        intro m
        by_cases hm : m < lA.length
        · have hmem : lA[m]'hm ∈ W_A := Finset.mem_toList.mp (List.getElem_mem hm)
          have hhalf : Z'.card ≤ 2 * (Z'.filter (fun R => Disjoint (lA[m]'hm).1 R.1)).card :=
            (Finset.mem_filter.mp hmem).2
          have hsub : Z_A m ⊆ Z := by
            simpa [Z_A, hm] using (Finset.filter_subset _ Z').trans hZ'sub
          have hlt : (Z_A m).card < 2 ^ r := by
            simpa [Z_A, hm] using card_filter_not_lt Z' (fun R => Disjoint (lA[m]'hm).1 R.1) r hZ'card hhalf
          exact ih (Z_A m) hsub hlt
        · have hsub : Z_A m ⊆ Z := by simp [Z_A, hm]
          have hlt : (Z_A m).card < 2 ^ r := by simp [Z_A, hm]
          exact ih (Z_A m) hsub hlt
      have hZB_step : ∀ m : ℕ, ∃ P : Protocol X Y, P.depth ≤ r * (b + 2) ∧
          ∀ x y, (f x y = false → ∃ R ∈ Z_B m, x ∈ R.1 ∧ y ∈ R.2) → P.eval x y = f x y := by
        intro m
        by_cases hm : m < lB.length
        · have hmem : lB[m]'hm ∈ W_B := Finset.mem_toList.mp (List.getElem_mem hm)
          have hhalf : Z'.card ≤ 2 * (Z'.filter (fun R => Disjoint (lB[m]'hm).2 R.2)).card :=
            (Finset.mem_filter.mp hmem).2
          have hsub : Z_B m ⊆ Z := by
            simpa [Z_B, hm] using (Finset.filter_subset _ Z').trans hZ'sub
          have hlt : (Z_B m).card < 2 ^ r := by
            simpa [Z_B, hm] using card_filter_not_lt Z' (fun R => Disjoint (lB[m]'hm).2 R.2) r hZ'card hhalf
          exact ih (Z_B m) hsub hlt
        · have hsub : Z_B m ⊆ Z := by simp [Z_B, hm]
          have hlt : (Z_B m).card < 2 ^ r := by simp [Z_B, hm]
          exact ih (Z_B m) hsub hlt
      choose P_A hPA_depth hPA_eval using hZA_step
      choose P_B hPB_depth hPB_eval using hZB_step
      let gA : X → ℕ := fun x =>
        if h : ∃ m : ℕ, ∃ hm : m < lA.length, x ∈ (lA[m]'hm).1 then h.choose else 0
      let gB : Y → ℕ := fun y =>
        if h : ∃ m : ℕ, ∃ hm : m < lB.length, y ∈ (lB[m]'hm).2 then h.choose else 0
      let PA : Protocol X Y := aliceSendBits b gA P_A
      let PB : Protocol X Y := bobSendBits b gB P_B
      let P : Protocol X Y :=
        Protocol.alice (fun x => decide (∃ S ∈ W_A, x ∈ S.1))
          (Protocol.bob (fun y => decide (∃ S ∈ W_B, y ∈ S.2))
            (Protocol.leaf false)
            PB)
          PA
      refine ⟨P, ?_, ?_⟩
      · have hdA : PA.depth ≤ b + r * (b + 2) := aliceSendBits_depth b gA P_A _ hPA_depth
        have hdB : PB.depth ≤ b + r * (b + 2) := bobSendBits_depth b gB P_B _ hPB_depth
        dsimp only [P, Protocol.depth]
        have hbob : max 0 PB.depth + 1 ≤ b + 1 + r * (b + 2) := by omega
        have hall : max (max 0 PB.depth + 1) PA.depth + 1 ≤ (r + 1) * (b + 2) := by
          have : (r + 1) * (b + 2) = b + 2 + r * (b + 2) := by ring
          omega
        exact hall
      · intro x y hcov
        dsimp only [P, Protocol.eval]
        by_cases hxA : ∃ S ∈ W_A, x ∈ S.1
        · simp only [hxA, decide_true, ↓reduceIte]
          have hexA : ∃ m : ℕ, ∃ hm : m < lA.length, x ∈ (lA[m]'hm).1 := by
            obtain ⟨S, hSW, hxS⟩ := hxA
            obtain ⟨m, hm, hEq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hSW)
            exact ⟨m, hm, hEq ▸ hxS⟩
          have hgA_def : gA x = hexA.choose := dif_pos hexA
          have hm : gA x < lA.length := by
            rw [hgA_def]
            exact hexA.choose_spec.1
          have hx_in : x ∈ (lA[gA x]'hm).1 := by
            have hspec := hexA.choose_spec.2
            simpa [hgA_def] using hspec
          have hlt2 : gA x < 2 ^ b := lt_of_lt_of_le hm hlA_le
          rw [show PA.eval x y = (P_A (gA x)).eval x y from aliceSendBits_eval b gA P_A x y hlt2]
          apply hPA_eval (gA x) x y
          intro hfx
          obtain ⟨R, hR, hxR, hyR⟩ := hcov hfx
          refine ⟨R, ?_, hxR, hyR⟩
          simp only [Z_A, hm, ↓reduceDIte, Finset.mem_filter]
          exact ⟨hR, Finset.not_disjoint_iff.mpr ⟨x, hx_in, hxR⟩⟩
        · simp only [hxA, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hyB : ∃ S ∈ W_B, y ∈ S.2
          · simp only [hyB, decide_true, ↓reduceIte]
            have hexB : ∃ m : ℕ, ∃ hm : m < lB.length, y ∈ (lB[m]'hm).2 := by
              obtain ⟨S, hSW, hyS⟩ := hyB
              obtain ⟨m, hm, hEq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hSW)
              exact ⟨m, hm, hEq ▸ hyS⟩
            have hgB_def : gB y = hexB.choose := dif_pos hexB
            have hm : gB y < lB.length := by
              rw [hgB_def]
              exact hexB.choose_spec.1
            have hy_in : y ∈ (lB[gB y]'hm).2 := by
              have hspec := hexB.choose_spec.2
              simpa [hgB_def] using hspec
            have hlt2 : gB y < 2 ^ b := lt_of_lt_of_le hm hlB_le
            rw [show PB.eval x y = (P_B (gB y)).eval x y from bobSendBits_eval b gB P_B x y hlt2]
            apply hPB_eval (gB y) x y
            intro hfx
            obtain ⟨R, hR, hxR, hyR⟩ := hcov hfx
            refine ⟨R, ?_, hxR, hyR⟩
            simp only [Z_B, hm, ↓reduceDIte, Finset.mem_filter]
            exact ⟨hR, Finset.not_disjoint_iff.mpr ⟨y, hy_in, hyR⟩⟩
          · simp only [hyB, decide_false, Bool.false_eq_true, ↓reduceIte]
            cases hfx : f x y with
            | false => rfl
            | true =>
                obtain ⟨S, hS, hxS, hyS⟩ := hWcov x y hfx
                rcases hW_split S hS with hSA | hSB
                · exact False.elim (hxA ⟨S, hSA, hxS⟩)
                · exact False.elim (hyB ⟨S, hSB, hyS⟩)

end OMA.P_wpc_log_rank_conjecture_R9_H2

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R9.H2 := by
  intro X Y _ _ _ _ f b W Z hW hWcov hZ hZcov hWcard hZcard
  have hZlt : Z.card < 2 ^ (b + 1) := by
    rw [pow_succ']
    have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
    omega
  obtain ⟨P, hPdepth, hPeval⟩ :=
    OMA.P_wpc_log_rank_conjecture_R9_H2.exists_protocol_aux
      f b W Z hW hWcov hZ hWcard (b + 1) Z (Finset.Subset.refl Z) hZlt
  have hinf : OMA.S_wpc_log_rank_conjecture.commComplexity f ≤ P.depth :=
    Nat.sInf_le ⟨P, rfl, fun x y => hPeval x y (hZcov x y)⟩
  have hbound : (b + 1) * (b + 2) ≤ 9 * (b + 2) ^ 2 := by nlinarith
  exact hinf.trans (hPdepth.trans hbound)
