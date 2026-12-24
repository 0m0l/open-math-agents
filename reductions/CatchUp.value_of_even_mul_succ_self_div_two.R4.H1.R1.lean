import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R4

/-!
Reduction of step H1 of CatchUp.value_of_even_mul_succ_self_div_two.R4 (linear-deficit non-loss for
positions with at most 2 and at most 3 holes) to its open band.

A symbolic weighted-charge argument, included below, proves that a position with at most h holes
inside the interval from 1 to N and deficit d at most N is not a loss as soon as
9 N + 68 h + 153 is at most 17 d. So only the deficits below that line remain, namely
2 h + 3 ≤ d and 17 d < 9 N + 68 h + 153, for h = 2 and h = 3.
-/

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H1_R1

open CatchUp

/-- Open band, at most two holes: for every N at least 4 with even total, every set S inside 1..N
missing at most 2 numbers, and every deficit d at most N with S.sum + d even, 7 ≤ d and
17 d < 9 N + 289, the player to move at deficit d does not lose. -/
def H1 : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even (N * (N + 1) / 2) →
    ∀ (S : Finset ℕ) (d : ℕ), S ⊆ Finset.Icc 1 N → (Finset.Icc 1 N \ S).card ≤ 2 → d ≤ N →
      Even (S.sum id + d) → 2 * 2 + 3 ≤ d → 17 * d < 9 * N + 68 * 2 + 153 →
      CatchUp.valueAux S 0 d false ≠ CatchUp.Outcome.loss

/-- Open band, at most three holes: for every N at least 4 with even total, every set S inside 1..N
missing at most 3 numbers, and every deficit d at most N with S.sum + d even, 9 ≤ d and
17 d < 9 N + 357, the player to move at deficit d does not lose. -/
def H2 : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even (N * (N + 1) / 2) →
    ∀ (S : Finset ℕ) (d : ℕ), S ⊆ Finset.Icc 1 N → (Finset.Icc 1 N \ S).card ≤ 3 → d ≤ N →
      Even (S.sum id + d) → 2 * 3 + 3 ≤ d → 17 * d < 9 * N + 68 * 3 + 153 →
      CatchUp.valueAux S 0 d false ≠ CatchUp.Outcome.loss

/- ### Self-contained `valueAux` and `Outcome.best` primitives -/

lemma valueAux_add_right (S : Finset ℕ) :
    ∀ (s_me s_opp k : ℕ) (isFirst : Bool),
      valueAux S (s_me + k) (s_opp + k) isFirst = valueAux S s_me s_opp isFirst := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro s_me s_opp k isFirst
    rw [valueAux, valueAux]
    by_cases hE : S = ∅
    · simp [hE]
    · simp only [hE, ↓reduceIte]
      have hsum : (s_me + k + S.sum (fun x => x) < s_opp + k) ↔
          (s_me + S.sum (fun x => x) < s_opp) := by omega
      by_cases hlt : s_me + S.sum (fun x => x) < s_opp
      · have hlt' : s_me + k + S.sum (fun x => x) < s_opp + k := hsum.mpr hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (s_me + k + S.sum (fun x => x) < s_opp + k) := by omega
        simp only [hlt, hlt', ↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro x _
        have hlt_card : S.erase x.1 ⊂ S := Finset.erase_ssubset x.2
        cases isFirst with
        | true =>
          simp only [↓reduceIte]
          have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
          rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hge : (s_me + k + x.1 ≥ s_opp + k) ↔ (s_me + x.1 ≥ s_opp) := by omega
          by_cases hc : s_me + x.1 ≥ s_opp
          · have hc' : s_me + k + x.1 ≥ s_opp + k := hge.mpr hc
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
          · have hc' : ¬ (s_me + k + x.1 ≥ s_opp + k) := by omega
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card (s_me + x.1) s_opp k false]

lemma valueAux_shift_sub (S : Finset ℕ) (s_me s_opp : ℕ) (h : s_me ≤ s_opp)
    (isFirst : Bool) :
    valueAux S s_me s_opp isFirst = valueAux S 0 (s_opp - s_me) isFirst := by
  have h1 : s_me = 0 + s_me := by omega
  have h2 : s_opp = (s_opp - s_me) + s_me := by omega
  conv_lhs => rw [h1, h2]
  exact valueAux_add_right S 0 (s_opp - s_me) s_me isFirst

lemma foldl_eq_win_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .win ↔ a = .win ∨ b = .win) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .win ↔ (acc = .win ∨ .win ∈ os) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, ih, hf]
    tauto

lemma best_eq_win_iff (os : List Outcome) :
    Outcome.best os = .win ↔ .win ∈ os := by
  unfold Outcome.best
  rw [foldl_eq_win_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

lemma foldl_eq_loss_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .loss ↔ a = .loss ∧ b = .loss) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .loss ↔ (acc = .loss ∧ ∀ o ∈ os, o = .loss) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih, hf]
    tauto

lemma best_eq_loss_iff (os : List Outcome) :
    Outcome.best os = .loss ↔ ∀ o ∈ os, o = .loss := by
  unfold Outcome.best
  rw [foldl_eq_loss_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

lemma neg_eq_loss_iff {o : Outcome} : o.neg = .loss ↔ o = .win := by
  cases o <;> simp [Outcome.neg]

lemma neg_eq_win_iff {o : Outcome} : o.neg = .win ↔ o = .loss := by
  cases o <;> simp [Outcome.neg]

lemma loss_underpick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hlt : x < d) :
    valueAux (S.erase x) 0 (d - x) false = .loss := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  simp only [hne, ↓reduceIte] at hL
  by_cases hsum : 0 + S.sum (fun y => y) < d
  · have hsum' : 0 + (S.erase x).sum (fun y => y) < d - x := by
      have hadd := Finset.add_sum_erase S (fun y => y) hx
      omega
    rw [valueAux]
    by_cases hE : S.erase x = ∅
    · simp [hE, show d - x > 0 by omega]
    · simp only [hE, hsum', ↓reduceIte]
  · simp only [hsum, ↓reduceIte] at hL
    rw [best_eq_loss_iff] at hL
    have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
    have hout := hL _ (List.mem_map.mpr ⟨⟨x, hx⟩, hmem, rfl⟩)
    simp only [Bool.false_eq_true, ↓reduceIte, show ¬ (0 + x ≥ d) by omega] at hout
    rw [valueAux_shift_sub (S.erase x) (0 + x) d (by omega) false] at hout
    simpa using hout

lemma loss_catch_pick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hge : d ≤ x) :
    valueAux (S.erase x) 0 (x - d) false = .win := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hsum_ge : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, hsum_ge, ↓reduceIte] at hL
  rw [best_eq_loss_iff] at hL
  have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
  have hout := hL _ (List.mem_map.mpr ⟨⟨x, hx⟩, hmem, rfl⟩)
  simp only [Bool.false_eq_true, ↓reduceIte, show 0 + x ≥ d by omega, neg_eq_loss_iff] at hout
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hout
  simpa using hout

lemma win_of_catch_pick_loss {S : Finset ℕ} {d x : ℕ}
    (hx : x ∈ S) (hge : d ≤ x) (hL : valueAux (S.erase x) 0 (x - d) false = .loss) :
    valueAux S 0 d false = .win := by
  rw [valueAux]
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hsum_ge : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, hsum_ge, ↓reduceIte]
  rw [best_eq_win_iff]
  refine List.mem_map.mpr ⟨⟨x, hx⟩, by simp, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte, show 0 + x ≥ d by omega, neg_eq_win_iff]
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false]
  simpa using hL

lemma loss_underpick_set :
    ∀ (U : Finset ℕ) {S : Finset ℕ} {d : ℕ},
      valueAux S 0 d false = .loss → U ⊆ S → U.sum id < d →
      valueAux (S \ U) 0 (d - U.sum id) false = .loss := by
  intro U
  induction U using Finset.induction_on with
  | empty => intro S d hL _ _; simpa using hL
  | @insert x U' hx ih =>
    intro S d hL hsub hsum
    have hxS : x ∈ S := hsub (Finset.mem_insert_self x U')
    have hsum_eq : (insert x U').sum id = x + U'.sum id := Finset.sum_insert hx
    have hL1 : valueAux (S.erase x) 0 (d - x) false = .loss := loss_underpick hL hxS (by omega)
    have hsub' : U' ⊆ S.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun h => hx (h ▸ hy), hsub (Finset.mem_insert_of_mem hy)⟩
    have hL2 := ih hL1 hsub' (by omega)
    have hset : S.erase x \ U' = S \ insert x U' := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    have hdiff : d - x - U'.sum id = d - (insert x U').sum id := by omega
    rw [hset, hdiff] at hL2
    exact hL2

lemma loss_completed_turn {S A : Finset ℕ} {d z : ℕ}
    (hL : valueAux S 0 d false = .loss) (hAsub : A ⊆ S) (hz : z ∈ A)
    (hge : d ≤ A.sum id) (hlt : (A.erase z).sum id < d) :
    valueAux (S \ A) 0 (A.sum id - d) false = .win := by
  have hsub1 : A.erase z ⊆ S := Finset.Subset.trans (Finset.erase_subset z A) hAsub
  have hL1 : valueAux (S \ A.erase z) 0 (d - (A.erase z).sum id) false = .loss :=
    loss_underpick_set (A.erase z) hL hsub1 hlt
  have hz_mem : z ∈ S \ A.erase z :=
    Finset.mem_sdiff.mpr ⟨hAsub hz, Finset.notMem_erase z A⟩
  have hadd : z + (A.erase z).sum id = A.sum id := Finset.add_sum_erase A id hz
  have hW := loss_catch_pick hL1 hz_mem (by omega)
  have hset : (S \ A.erase z).erase z = S \ A := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_sdiff]
    by_cases hyz : y = z
    · subst hyz; simp [hz]
    · simp [hyz]
  have hdiff : z - (d - (A.erase z).sum id) = A.sum id - d := by omega
  rw [hset, hdiff] at hW
  exact hW

lemma exists_winning_turn_of_win (S : Finset ℕ) :
    ∀ {d : ℕ}, 0 < d → valueAux S 0 d false = .win →
      ∃ Y ⊆ S, ∃ z ∈ Y, d ≤ Y.sum id ∧ (Y.erase z).sum id < d ∧
        valueAux (S \ Y) 0 (Y.sum id - d) false = .loss := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro d hd hW
    rw [valueAux] at hW
    by_cases hE : S = ∅
    · simp only [hE, ↓reduceIte] at hW
      have hgt : d > 0 := hd
      simp [hgt] at hW
    · simp only [hE, ↓reduceIte] at hW
      by_cases hsum : 0 + S.sum (fun y => y) < d
      · simp only [hsum, ↓reduceIte] at hW; exact Outcome.noConfusion hW
      · simp only [hsum, ↓reduceIte] at hW
        rw [best_eq_win_iff] at hW
        rcases List.mem_map.mp hW with ⟨⟨x, hx⟩, _, hout⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hout
        by_cases hge : 0 + x ≥ d
        · simp only [hge, ↓reduceIte, neg_eq_win_iff] at hout
          rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hout
          refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, x, Finset.mem_singleton_self x,
            by simpa using hge, by simp [hd], ?_⟩
          have hset : S \ {x} = S.erase x := Finset.sdiff_singleton_eq_erase x S
          rw [hset]; simpa using hout
        · simp only [hge, ↓reduceIte] at hout
          rw [valueAux_shift_sub (S.erase x) (0 + x) d (by omega) false] at hout
          have hW' : valueAux (S.erase x) 0 (d - x) false = .win := by simpa using hout
          rcases ih (S.erase x) (Finset.erase_ssubset hx) (by omega) hW' with
            ⟨Y', hY'sub, z, hzY', hY'ge, hY'lt, hY'L⟩
          have hxY' : x ∉ Y' := fun h => (Finset.mem_erase.mp (hY'sub h)).1 rfl
          have hxz : x ≠ z := fun h => hxY' (h ▸ hzY')
          refine ⟨insert x Y', Finset.insert_subset hx (Finset.Subset.trans hY'sub (Finset.erase_subset x S)),
            z, Finset.mem_insert_of_mem hzY', ?_, ?_, ?_⟩
          · have hsum_ins : (insert x Y').sum id = x + Y'.sum id := Finset.sum_insert hxY'
            omega
          · have herase : (insert x Y').erase z = insert x (Y'.erase z) :=
              Finset.erase_insert_of_ne hxz
            have hsum_er : ((insert x Y').erase z).sum id = x + (Y'.erase z).sum id := by
              rw [herase, Finset.sum_insert (fun h => hxY' (Finset.mem_of_mem_erase h))]; rfl
            omega
          · have hset : S \ insert x Y' = (S.erase x) \ Y' := by
              ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
            have hsum_ins : (insert x Y').sum id = x + Y'.sum id := Finset.sum_insert hxY'
            have hdiff : (insert x Y').sum id - d = Y'.sum id - (d - x) := by omega
            rw [hset, hdiff]; exact hY'L

lemma exists_winning_opening_of_zero_win {S : Finset ℕ} (hW : valueAux S 0 0 false = .win) :
    ∃ w ∈ S, valueAux (S.erase w) 0 w false = .loss := by
  rw [valueAux] at hW
  by_cases hE : S = ∅
  · simp [hE] at hW
  · simp only [hE, ↓reduceIte] at hW
    have hnotlt : ¬ (0 + S.sum (fun y => y) < 0) := by omega
    simp only [hnotlt, ↓reduceIte] at hW
    rw [best_eq_win_iff] at hW
    rcases List.mem_map.mp hW with ⟨⟨w, hw⟩, _, hout⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ge_iff_le, Nat.zero_le,
      neg_eq_win_iff] at hout
    exact ⟨w, hw, hout⟩

lemma exact_sum_gt {S : Finset ℕ} {b w : ℕ}
    (hb : b ∈ S) (hLb : valueAux S 0 b false = .loss)
    (hw : w ∈ S.erase b) (hLw : valueAux ((S.erase b).erase w) 0 w false = .loss) :
    b < w := by
  by_contra hle
  have hne : w ≠ b := (Finset.mem_erase.mp hw).1
  have hwlt : w < b := by omega
  have hwS : w ∈ S := Finset.mem_of_mem_erase hw
  have hL1 : valueAux (S.erase w) 0 (b - w) false = .loss := loss_underpick hLb hwS hwlt
  have hb' : b ∈ S.erase w := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  have hW : valueAux ((S.erase w).erase b) 0 (b - (b - w)) false = .win :=
    loss_catch_pick hL1 hb' (by omega)
  have hcomm : (S.erase w).erase b = (S.erase b).erase w := Finset.erase_right_comm
  have hdiff : b - (b - w) = w := by omega
  rw [hcomm, hdiff, hLw] at hW
  exact Outcome.noConfusion hW

lemma gap_coupling {S A : Finset ℕ} {b w : ℕ}
    (hb : b ∈ S) (hLb : valueAux S 0 b false = .loss)
    (hw : w ∈ S.erase b) (hbw : b < w)
    (hLw : valueAux ((S.erase b).erase w) 0 w false = .loss)
    (hcb : w - b < b)
    (hAsub : A ⊆ (S.erase b).erase w) (hAsum : A.sum id = b)
    (hAgt : ∀ x ∈ A, w - b < x) :
    ∃ z ∈ (S.erase b).erase w, b < z ∧ z < w ∧
      ∃ U ⊆ ((S.erase b).erase w).erase z, U.sum id = w - z ∧ U.sum id < w - b := by
  set C : Finset ℕ := (S.erase b).erase w
  set c : ℕ := w - b
  have hc_pos : 0 < c := by omega
  have hwS : w ∈ S := Finset.mem_of_mem_erase hw
  have hne_wb : w ≠ b := (Finset.mem_erase.mp hw).1
  have hbC : b ∉ C := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hSw : S.erase w = insert b C := by
    ext x; simp only [C, Finset.mem_erase, Finset.mem_insert]
    by_cases hxb : x = b
    · subst hxb; simp [hne_wb.symm, hb]
    · simp [hxb]
  have hWc : valueAux (insert b C) 0 c false = .win := by
    have h1 := loss_catch_pick hLb hwS (by omega)
    rw [hSw] at h1; exact h1
  rcases exists_winning_turn_of_win (insert b C) hc_pos hWc with
    ⟨Y, hYsub, z, hzY, hYge, hYlt, hYL⟩
  by_cases hbY : b ∈ Y
  · have hbz : b = z := by
      by_contra hne
      have hb_er : b ∈ Y.erase z := Finset.mem_erase.mpr ⟨hne, hbY⟩
      have hble : b ≤ (Y.erase z).sum id :=
        Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hb_er
      omega
    subst hbz
    set P : Finset ℕ := Y.erase b
    have hPsub : P ⊆ C := by
      intro x hx
      exact (Finset.mem_insert.mp (hYsub (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.mem_erase.mp hx).1
    have hSdiff : insert b C \ Y = C \ P := by
      ext x; simp only [P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hxb : x = b
      · subst hxb; simp [hbY, hbC]
      · simp [hxb]
    have hYsum : Y.sum id = b + P.sum id := (Finset.add_sum_erase Y id hbY).symm
    have hLe : valueAux (C \ P) 0 (b + P.sum id - c) false = .loss := by
      rw [hSdiff, hYsum] at hYL; exact hYL
    have hL2 : valueAux (C \ P) 0 (w - P.sum id) false = .loss :=
      loss_underpick_set P hLw hPsub (by omega)
    have hAsubCP : A ⊆ C \ P := by
      intro x hxA
      refine Finset.mem_sdiff.mpr ⟨hAsub hxA, fun hxP => ?_⟩
      have hxgt : c < x := hAgt x hxA
      have hxle : x ≤ P.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxP
      omega
    have hAne : A.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty] at hAsum; simp at hAsum; omega
    rcases hAne with ⟨a0, ha0⟩
    have ha0_gt : c < a0 := hAgt a0 ha0
    have hA_er_lt : (A.erase a0).sum id < b + P.sum id - c := by
      have hadd : a0 + (A.erase a0).sum id = A.sum id := Finset.add_sum_erase A id ha0
      omega
    have hW_cross : valueAux ((C \ P) \ A) 0 (A.sum id - (b + P.sum id - c)) false = .win :=
      loss_completed_turn hLe hAsubCP ha0 (by omega) hA_er_lt
    have hL_cross : valueAux ((C \ P) \ A) 0 ((w - P.sum id) - A.sum id) false = .loss :=
      loss_underpick_set A hL2 hAsubCP (by omega)
    have heq_def : A.sum id - (b + P.sum id - c) = (w - P.sum id) - A.sum id := by omega
    rw [heq_def, hL_cross] at hW_cross
    exact Outcome.noConfusion hW_cross
  · have hYsubC : Y ⊆ C := by
      intro x hx
      exact (Finset.mem_insert.mp (hYsub hx)).resolve_left (fun h => hbY (h ▸ hx))
    have hSdiff : insert b C \ Y = insert b (C \ Y) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hxb : x = b
      · subst hxb; simp [hbY]
      · simp [hxb]
    rw [hSdiff] at hYL
    by_cases hltw : Y.sum id < w
    · have hL1 : valueAux (C \ Y) 0 (w - Y.sum id) false = .loss := loss_underpick_set Y hLw hYsubC hltw
      have hb_not_CY : b ∉ C \ Y := fun h => hbC (Finset.mem_sdiff.mp h).1
      have hW1 : valueAux (insert b (C \ Y)) 0 (Y.sum id - c) false = .win := by
        apply win_of_catch_pick_loss (Finset.mem_insert_self b (C \ Y)) (by omega)
        rw [Finset.erase_insert hb_not_CY]
        have hdiff : b - (Y.sum id - c) = w - Y.sum id := by omega
        rw [hdiff]; exact hL1
      rw [hYL] at hW1; exact Outcome.noConfusion hW1
    · by_cases hgtw : w < Y.sum id
      · have hW1 : valueAux (C \ Y) 0 (Y.sum id - w) false = .win :=
          loss_completed_turn hLw hYsubC hzY (by omega) (by omega)
        have hb_not_CY : b ∉ C \ Y := fun h => hbC (Finset.mem_sdiff.mp h).1
        have hL1 : valueAux ((insert b (C \ Y)).erase b) 0 ((Y.sum id - c) - b) false = .loss :=
          loss_underpick hYL (Finset.mem_insert_self b (C \ Y)) (by omega)
        rw [Finset.erase_insert hb_not_CY] at hL1
        have hdiff : (Y.sum id - c) - b = Y.sum id - w := by omega
        rw [hdiff, hW1] at hL1; exact Outcome.noConfusion hL1
      · have hYeqw : Y.sum id = w := by omega
        have hadd : z + (Y.erase z).sum id = Y.sum id := Finset.add_sum_erase Y id hzY
        have hzC : z ∈ C := hYsubC hzY
        have hUsub : Y.erase z ⊆ C.erase z := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hYsubC (Finset.mem_of_mem_erase hx)⟩
        have hUpos : 0 < (Y.erase z).sum id := by
          by_contra h0
          have hz_eq : z = w := by omega
          exact (Finset.mem_erase.mp hzC).1 hz_eq
        exact ⟨z, hzC, by omega, by omega, Y.erase z, hUsub, by omega, by omega⟩

/- ### Elementary Combinatorial Helpers -/

lemma sum_Icc_one (R : ℕ) : 2 * (Finset.Icc 1 R).sum id = R * (R + 1) := by
  induction R with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    change 2 * ((k + 1) + (Finset.Icc 1 k).sum id) = (k + 1) * (k + 1 + 1)
    nlinarith only [ih]

/-- Pigeonhole pair avoiding a forbidden set `F`: if `lo + F.card ≤ hi` and `2 * hi < d`,
there exists `u ∈ Icc lo hi` with `u ∉ F` and `d - u ∉ F`. -/
lemma exists_pair_avoiding (F : Finset ℕ) (d lo hi : ℕ)
    (hhi : 2 * hi < d) (hcard : lo + F.card ≤ hi) :
    ∃ u ∈ Finset.Icc lo hi, u ∉ F ∧ d - u ∉ F := by
  classical
  set I := Finset.Icc lo hi
  set Hit := I.filter (fun u => u ∈ F ∨ d - u ∈ F)
  let pick : ℕ → ℕ := fun u => if u ∈ F then u else d - u
  have hsub : Hit.image pick ⊆ F := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    have hu' := (Finset.mem_filter.mp hu).2
    dsimp only [pick]
    split_ifs with h1
    · exact h1
    · exact hu'.resolve_left h1
  have hinj : Set.InjOn pick Hit := by
    intro u1 hu1 u2 hu2 heq
    have hb1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu1).1
    have hb2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu2).1
    dsimp only [pick] at heq
    split_ifs at heq <;> omega
  have hHit_le : Hit.card ≤ F.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hI_card : I.card = hi + 1 - lo := Nat.card_Icc lo hi
  have hne : (I \ Hit).Nonempty := by
    apply Finset.card_pos.mp
    have hsubH : Hit ⊆ I := Finset.filter_subset _ I
    have hsdiff : (I \ Hit).card = I.card - Hit.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubH]
    omega
  rcases hne with ⟨u, hu⟩
  have huI : u ∈ I := (Finset.mem_sdiff.mp hu).1
  have huNotHit : u ∉ Hit := (Finset.mem_sdiff.mp hu).2
  refine ⟨u, huI, ?_, ?_⟩
  · intro h; exact huNotHit (Finset.mem_filter.mpr ⟨huI, Or.inl h⟩)
  · intro h; exact huNotHit (Finset.mem_filter.mpr ⟨huI, Or.inr h⟩)

/- ### Upper Phase (`b ≥ T`) with `H_lo` Holes in `[B + 1, b0 - 1]` -/

lemma upper_phase_false (N B b0 : ℕ) (H_lo : Finset ℕ)
    (hNB : 3 * B + 2 * H_lo.card + 3 ≤ N)
    (hb0_mid : N + 2 * H_lo.card + 3 ≤ 2 * b0)
    (hb0_le_N : b0 ≤ N) :
    ∀ j ≤ B, b0 ≤ N - j → ∀ (S : Finset ℕ),
      S ⊆ Finset.Icc 1 N →
      (∀ x ∈ Finset.Icc (B + 1) (b0 - 1), x ∉ S → x ∈ H_lo) →
      N - j ∈ S →
      valueAux S 0 (N - j) false = .loss →
      False := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hjB hb0_le_b S hSI hMid hNj hL
    set b : ℕ := N - j
    have hW0 : valueAux (S.erase b) 0 (b - b) false = .win := loss_catch_pick hL hNj (le_refl b)
    rw [Nat.sub_self] at hW0
    rcases exists_winning_opening_of_zero_win hW0 with ⟨w, hw, hLw⟩
    have hbw : b < w := exact_sum_gt hNj hL hw hLw
    have hw_le_N : w ≤ N := (Finset.mem_Icc.mp (hSI (Finset.mem_of_mem_erase hw))).2
    set C : Finset ℕ := (S.erase b).erase w
    set lo : ℕ := max (B + 1) (b - b0 + 1)
    set hi : ℕ := (b - 1) / 2
    have hlo_card : lo + H_lo.card ≤ hi := by omega
    rcases exists_pair_avoiding H_lo b lo hi (by omega) hlo_card with ⟨u, huI, hunH, hbunH⟩
    have hub := Finset.mem_Icc.mp huI
    have hmemC : ∀ x, B + 1 ≤ x → x ≤ b0 - 1 → x ∉ H_lo → x ∈ C := by
      intro x hx1 hx2 hxnH
      have hxS : x ∈ S := by
        by_contra hxnS
        exact hxnH (hMid x (Finset.mem_Icc.mpr ⟨hx1, hx2⟩) hxnS)
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hxS⟩⟩
    have huC : u ∈ C := hmemC u (by omega) (by omega) hunH
    have hbuC : b - u ∈ C := hmemC (b - u) (by omega) (by omega) hbunH
    have hAsub : ({u, b - u} : Finset ℕ) ⊆ C := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact huC
      · rw [Finset.mem_singleton.mp hx']; exact hbuC
    have hAsum : ({u, b - u} : Finset ℕ).sum id = b := by
      rw [Finset.sum_pair (by omega : u ≠ b - u)]; simp only [id]; omega
    have hAgt : ∀ x ∈ ({u, b - u} : Finset ℕ), w - b < x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · omega
      · rw [Finset.mem_singleton.mp hx']; omega
    rcases gap_coupling hNj hL hw hbw hLw (by omega) hAsub hAsum hAgt with
      ⟨z, hzC, hbz, hzw, U, hUsub, hUsum, hUltc⟩
    have hUsubC : U ⊆ C := Finset.Subset.trans hUsub (Finset.erase_subset z C)
    have hLnext : valueAux (C \ U) 0 (w - U.sum id) false = .loss :=
      loss_underpick_set U hLw hUsubC (by omega)
    have hLz : valueAux (C \ U) 0 z false = .loss := by
      have hdef : w - U.sum id = z := by omega
      rw [hdef] at hLnext; exact hLnext
    have hCSI : C \ U ⊆ Finset.Icc 1 N :=
      Finset.Subset.trans Finset.sdiff_subset
        (Finset.Subset.trans (Finset.erase_subset w _)
          (Finset.Subset.trans (Finset.erase_subset b _) hSI))
    have hMid' : ∀ x ∈ Finset.Icc (B + 1) (b0 - 1), x ∉ C \ U → x ∈ H_lo := by
      intro x hxI hxnCU
      have hxb := Finset.mem_Icc.mp hxI
      have hxnU : x ∉ U := by
        intro hxU
        have hle : x ≤ U.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxU
        omega
      have hxnS : x ∉ S := fun hxS =>
        hxnCU (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
          ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hxS⟩⟩, hxnU⟩)
      exact hMid x hxI hxnS
    have hzCU : z ∈ C \ U := by
      refine Finset.mem_sdiff.mpr ⟨hzC, fun hzU => ?_⟩
      have hle : z ≤ U.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hzU
      omega
    set j' : ℕ := N - z
    have hNj' : N - j' = z := by omega
    exact ih j' (by omega) (by omega) (by omega) (C \ U) hCSI hMid' (hNj'.symm ▸ hzCU) (hNj'.symm ▸ hLz)

/- ### Exact 21-Term Manifestly-Positive Jump Arithmetic Certificate -/

lemma jump_arith_cert_holes (N h b0 b m w : ℕ)
    (hb0 : 9 * N + 51 * h + 85 ≤ 17 * b0)
    (hb_lo : b0 ≤ b)
    (hB_ok : 2 * h + 3 ≤ N)
    (hb_hi : b < N - (N - 2 * h - 3) / 3)
    (hm : m ≤ b - b0)
    (hjump : b + min ((b - 1) / 2) ((N - 2 * h - 3) / 3) ≤ w + h)
    (hw_le_N : w ≤ N) :
    let B := (N - 2 * h - 3) / 3
    let T := N - B
    T < w ∧
      2 * (m * (w - b0)) - m * (m + 1) + 2 * h * (w - T) < (w - T) * ((w - T) + 1) := by
  intro B T
  have hB_def : B = (N - 2 * h - 3) / 3 := rfl
  have hT_def : T = N - B := rfl
  have h3B_le : 3 * B + 2 * h + 3 ≤ N := by omega
  have hN_le_3B : N ≤ 3 * B + 2 * h + 5 := by omega
  have h3T_lo : 2 * N + 2 * h + 3 ≤ 3 * T := by omega
  have h3T_hi : 3 * T ≤ 2 * N + 2 * h + 5 := by omega
  -- min ((b - 1)/2) B ≥ (b - 1)/2 - (h + 1), hence 2 * w ≥ 3 * b - 4 * h - 4
  have h2w_ge : 3 * b ≤ 2 * w + 4 * h + 4 := by
    have hmin_ge : (b - 1) / 2 ≤ min ((b - 1) / 2) B + h + 1 := by omega
    omega
  have hTw : T < w := by omega
  refine ⟨hTw, ?_⟩
  -- Pass to ℤ in nonnegative variables (s, t, h, e, r)
  set s : ℤ := (b : ℤ) - (b0 : ℤ)
  set t : ℤ := (T : ℤ) - (b : ℤ)
  set hz : ℤ := (h : ℤ)
  set e : ℤ := 17 * (b0 : ℤ) - (9 * (N : ℤ) + 51 * hz + 85)
  set r : ℤ := 2 * (N : ℤ) + 2 * hz + 5 - 3 * (T : ℤ)
  set M : ℤ := (T : ℤ) - (b0 : ℤ)
  set R : ℤ := (w : ℤ) - (T : ℤ)
  set mz : ℤ := (m : ℤ)
  have hs0 : 0 ≤ s := by omega
  have ht0 : 0 ≤ t := by omega
  have hh0 : 0 ≤ hz := by omega
  have he0 : 0 ≤ e := by omega
  have hr0 : 0 ≤ r := by omega
  have hmz0 : 0 ≤ mz := by omega
  have hmz_le : mz ≤ s := by omega
  have hM_eq : M = s + t := by omega
  have h7N : 7 * (N : ℤ) = 51 * (s + t) + 119 * hz + 3 * e + 17 * r + 170 := by omega
  have h7b0 : 7 * (b0 : ℤ) = 27 * (s + t) + 84 * hz + 2 * e + 9 * r + 125 := by omega
  -- Monotonicity in m (decreasing for m ≤ s)
  have hQ_m :
      R * (R + 1) - 2 * hz * R - (2 * mz * ((w : ℤ) - (b0 : ℤ)) - mz * (mz + 1))
        ≥ R * (R + 1) - 2 * hz * R - (2 * s * (M + R) - s * (s + 1)) := by
    have hw_eq : (w : ℤ) - (b0 : ℤ) = M + R := by omega
    rw [hw_eq]
    have hdiff :
        (R * (R + 1) - 2 * hz * R - (2 * mz * (M + R) - mz * (mz + 1))) -
          (R * (R + 1) - 2 * hz * R - (2 * s * (M + R) - s * (s + 1)))
        = (s - mz) * (2 * (M + R) - s - mz - 1) := by ring
    have hfac : 0 ≤ 2 * (M + R) - s - mz - 1 := by omega
    have hprod : 0 ≤ (s - mz) * (2 * (M + R) - s - mz - 1) := mul_nonneg (by omega) hfac
    linarith only [hdiff, hprod]
  -- Monotonicity in 2*R ≥ L := A + 3*s
  set A : ℤ := (b0 : ℤ) - 2 * M - 4 * hz - 4
  set L : ℤ := A + 3 * s
  have h7A : 7 * A = 13 * s + 13 * t + 56 * hz + 2 * e + 9 * r + 97 := by omega
  have h2R_ge_L : L ≤ 2 * R := by omega
  have hderiv : 0 ≤ L + 1 - 2 * hz - 2 * s := by
    have h7d : 7 * (L + 1 - 2 * hz - 2 * s) =
        20 * s + 13 * t + 42 * hz + 2 * e + 9 * r + 104 := by omega
    nlinarith only [h7d, hs0, ht0, hh0, he0, hr0]
  have h4Q_R :
      4 * (R * (R + 1) - 2 * hz * R - (2 * s * (M + R) - s * (s + 1)))
        ≥ (A + s) * (A + s) + 2 * (1 - 2 * hz) * L + 4 * s - 8 * s * M := by
    have hdiff :
        4 * (R * (R + 1) - 2 * hz * R - (2 * s * (M + R) - s * (s + 1))) -
          ((A + s) * (A + s) + 2 * (1 - 2 * hz) * L + 4 * s - 8 * s * M)
        = (2 * R - L) * ((2 * R - L) + 2 * (L + 1 - 2 * hz - 2 * s)) := by
      dsimp only [L]; ring
    have hprod : 0 ≤ (2 * R - L) * ((2 * R - L) + 2 * (L + 1 - 2 * hz - 2 * s)) :=
      mul_nonneg (by omega) (by linarith only [h2R_ge_L, hderiv])
    linarith only [hdiff, hprod]
  -- Exact 21-term manifestly-positive identity for 49 * P
  have h49P :
      49 * ((A + s) * (A + s) + 2 * (1 - 2 * hz) * L + 4 * s - 8 * s * M)
        = 8 * s * s + 128 * s * t + 1288 * s * hz + 80 * s * e + 360 * s * r + 4552 * s
          + 169 * t * t + 1092 * t * hz + 52 * t * e + 234 * t * r + 2704 * t
          + 1568 * hz * hz + 168 * hz * e + 756 * hz * r + 8932 * hz
          + 4 * e * e + 36 * e * r + 416 * e + 81 * r * r + 1872 * r + 10767 := by
    have h7L : 7 * L = 34 * s + 13 * t + 56 * hz + 2 * e + 9 * r + 97 := by
      dsimp only [L]; linarith only [h7A]
    have h7ApS : 7 * (A + s) = 20 * s + 13 * t + 56 * hz + 2 * e + 9 * r + 97 := by
      linarith only [h7A]
    have h1 : 49 * ((A + s) * (A + s) + 2 * (1 - 2 * hz) * L + 4 * s - 8 * s * M)
        = (7 * (A + s)) * (7 * (A + s)) + 14 * (1 - 2 * hz) * (7 * L) + 196 * s - 392 * s * M := by
      ring
    rw [h1, h7ApS, h7L, hM_eq]
    ring
  have hP_pos : 0 < (A + s) * (A + s) + 2 * (1 - 2 * hz) * L + 4 * s - 8 * s * M := by
    have hpos49 : 0 < 49 * ((A + s) * (A + s) + 2 * (1 - 2 * hz) * L + 4 * s - 8 * s * M) := by
      rw [h49P]
      linarith only [hs0, ht0, hh0, he0, hr0,
        mul_nonneg hs0 hs0, mul_nonneg hs0 ht0, mul_nonneg hs0 hh0, mul_nonneg hs0 he0, mul_nonneg hs0 hr0,
        mul_nonneg ht0 ht0, mul_nonneg ht0 hh0, mul_nonneg ht0 he0, mul_nonneg ht0 hr0,
        mul_nonneg hh0 hh0, mul_nonneg hh0 he0, mul_nonneg hh0 hr0,
        mul_nonneg he0 he0, mul_nonneg he0 hr0, mul_nonneg hr0 hr0]
    linarith only [hpos49]
  have hQ_pos : 0 < R * (R + 1) - 2 * hz * R - (2 * mz * ((w : ℤ) - (b0 : ℤ)) - mz * (mz + 1)) := by
    linarith only [hQ_m, h4Q_R, hP_pos]
  -- Convert back to ℕ (noting m * (m + 1) ≤ 2 * m * (w - b0))
  have hm_le_wb0 : m ≤ w - b0 := by omega
  have hsub_le : m * (m + 1) ≤ 2 * (m * (w - b0)) := by
    have h1 : m * m ≤ m * (w - b0) := Nat.mul_le_mul_left m hm_le_wb0
    have h2 : m ≤ m * (w - b0) := by
      cases m with
      | zero => simp
      | succ k =>
        have hpos : 1 ≤ w - b0 := by omega
        nlinarith only [hpos]
    nlinarith only [h1, h2]
  have hgoal_z :
      ((2 * (m * (w - b0)) - m * (m + 1) + 2 * h * (w - T) : ℕ) : ℤ) <
        (((w - T) * ((w - T) + 1) : ℕ) : ℤ) := by
    have hcast1 : ((2 * (m * (w - b0)) - m * (m + 1) + 2 * h * (w - T) : ℕ) : ℤ)
        = 2 * mz * ((w : ℤ) - (b0 : ℤ)) - mz * (mz + 1) + 2 * hz * R := by
      zify [hsub_le, show b0 ≤ w by omega, show T ≤ w by omega]
      dsimp only [mz, hz, R]; ring
    have hcast2 : (((w - T) * ((w - T) + 1) : ℕ) : ℤ) = R * (R + 1) := by
      zify [show T ≤ w by omega]; rfl
    linarith only [hQ_pos, hcast1, hcast2]
  exact_mod_cast hgoal_z

/- ### Weighted-Charge Helpers with Arbitrary Hole Sets `H_lo, H_hi` -/

lemma blocked_weight_le_holes (R w T : ℕ) (U_all W_all H_lo H_hi C : Finset ℕ)
    (hRT : R = w - T) (hTw : T < w)
    (hcov_low : ∀ r ∈ Finset.Icc 1 R, r ∉ C → r ∈ U_all ∪ H_lo)
    (hcov_high : ∀ r ∈ Finset.Icc 1 R, w - r ∉ C → w - r ∈ W_all ∪ H_hi)
    (hblocked : ∀ r ∈ Finset.Icc 1 R, r ∉ C ∨ w - r ∉ C) :
    (Finset.Icc 1 R).sum id ≤
      U_all.sum id + (W_all.filter (fun x => T ≤ x ∧ x < w)).sum (fun x => w - x) +
        (H_lo.card + H_hi.card) * R := by
  classical
  let A := (Finset.Icc 1 R).filter (fun r => r ∉ C)
  let B := (Finset.Icc 1 R).filter (fun r => r ∈ C)
  have hsplit : (Finset.Icc 1 R).sum id = A.sum id + B.sum id := by
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
    have hunion : A ∪ B = Finset.Icc 1 R := by
      ext r; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunion, Finset.sum_union hdisj]
  -- Split A into (A ∩ U_all) and (A \ U_all ⊆ H_lo)
  have hA_le : A.sum id ≤ U_all.sum id + H_lo.card * R := by
    let A1 := A.filter (fun r => r ∈ U_all)
    let A2 := A.filter (fun r => r ∉ U_all)
    have hAsplit : A.sum id = A1.sum id + A2.sum id := by
      have hdisj : Disjoint A1 A2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hunion : A1 ∪ A2 = A := by
        ext r; simp only [A1, A2, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hunion, Finset.sum_union hdisj]
    have hA1 : A1.sum id ≤ U_all.sum id :=
      Finset.sum_le_sum_of_subset (fun r hr => (Finset.mem_filter.mp hr).2)
    have hA2_sub : A2 ⊆ H_lo := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrA, hrnU⟩
      rcases Finset.mem_filter.mp hrA with ⟨hrI, hrnC⟩
      exact (Finset.mem_union.mp (hcov_low r hrI hrnC)).resolve_left hrnU
    have hA2_le : A2.sum id ≤ A2.card * R := by
      calc A2.sum id ≤ A2.sum (fun _ => R) := by
            apply Finset.sum_le_sum
            intro r hr
            have hrI := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
            exact (Finset.mem_Icc.mp hrI).2
        _ = A2.card * R := by simp
    have hA2_card : A2.card ≤ H_lo.card := Finset.card_le_card hA2_sub
    have hmul : A2.card * R ≤ H_lo.card * R := Nat.mul_le_mul_right R hA2_card
    omega
  -- Split B into {w - r ∈ W_all} and {w - r ∉ W_all} (which maps injectively into H_hi)
  have hB_le : B.sum id ≤ (W_all.filter (fun x => T ≤ x ∧ x < w)).sum (fun x => w - x) + H_hi.card * R := by
    let B1 := B.filter (fun r => w - r ∈ W_all)
    let B2 := B.filter (fun r => w - r ∉ W_all)
    have hBsplit : B.sum id = B1.sum id + B2.sum id := by
      have hdisj : Disjoint B1 B2 := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hunion : B1 ∪ B2 = B := by
        ext r; simp only [B1, B2, Finset.mem_union, Finset.mem_filter]; tauto
      rw [← hunion, Finset.sum_union hdisj]
    have hB1 : B1.sum id ≤ (W_all.filter (fun x => T ≤ x ∧ x < w)).sum (fun x => w - x) := by
      have hinj : ∀ r₁ ∈ B1, ∀ r₂ ∈ B1, w - r₁ = w - r₂ → r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂ heq
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1).2
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1).2
        omega
      have himg_sub : B1.image (fun r => w - r) ⊆ W_all.filter (fun x => T ≤ x ∧ x < w) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, hrB1, rfl⟩
        rcases Finset.mem_filter.mp hrB1 with ⟨hrB, hwrW⟩
        have hrI := (Finset.mem_filter.mp hrB).1
        have hrb := Finset.mem_Icc.mp hrI
        exact Finset.mem_filter.mpr ⟨hwrW, by omega, by omega⟩
      have hsum_img : (B1.image (fun r => w - r)).sum (fun x => w - x) = B1.sum id := by
        rw [Finset.sum_image hinj]
        apply Finset.sum_congr rfl
        intro r hrB1
        have hrb := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hrB1).1).1
        simp only [id]; omega
      rw [← hsum_img]
      exact Finset.sum_le_sum_of_subset himg_sub
    have hB2_card : B2.card ≤ H_hi.card := by
      have hinj : Set.InjOn (fun r => w - r) B2 := by
        intro r₁ hr₁ r₂ hr₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1).2
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1).2
        omega
      have himg_sub : B2.image (fun r => w - r) ⊆ H_hi := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, hrB2, rfl⟩
        rcases Finset.mem_filter.mp hrB2 with ⟨hrB, hwrnW⟩
        rcases Finset.mem_filter.mp hrB with ⟨hrI, hrC⟩
        have hwrnC : w - r ∉ C := (hblocked r hrI).resolve_left (fun h => h hrC)
        exact (Finset.mem_union.mp (hcov_high r hrI hwrnC)).resolve_left hwrnW
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card himg_sub
    have hB2_le : B2.sum id ≤ B2.card * R := by
      calc B2.sum id ≤ B2.sum (fun _ => R) := by
            apply Finset.sum_le_sum
            intro r hr
            have hrI := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
            exact (Finset.mem_Icc.mp hrI).2
        _ = B2.card * R := by simp
    have hmul : B2.card * R ≤ H_hi.card * R := Nat.mul_le_mul_right R hB2_card
    omega
  have hdist : (H_lo.card + H_hi.card) * R = H_lo.card * R + H_hi.card * R := Nat.add_mul _ _ _
  omega

lemma charge_step_le_holes (T b0 b z m w w' : ℕ) (U_all U W_all : Finset ℕ)
    (hb_lo : b0 ≤ b) (hm : m ≤ b - b0) (hbz : b < z) (hzw : z < w)
    (hUsum : U.sum id = w - z) (hTw' : T ≤ w') (hwz_le : w - z ≤ w' - z) (hzw' : z < w')
    (hparent : 2 * (U_all.sum id + (W_all.filter (fun x => T ≤ x ∧ x < w')).sum (fun x => w' - x))
      ≤ 2 * (m * (w' - b0)) - m * (m + 1)) :
    let U_all' := U_all ∪ U
    let W_all' := if T ≤ w then insert w W_all else W_all
    2 * (U_all'.sum id + (W_all'.filter (fun x => T ≤ x ∧ x < w')).sum (fun x => w' - x))
      ≤ 2 * ((m + 1) * (w' - b0)) - (m + 1) * ((m + 1) + 1) := by
  classical
  dsimp only
  have hU'_sum : (U_all ∪ U).sum id ≤ U_all.sum id + U.sum id := by
    have h : (U_all ∪ U).sum id + (U_all ∩ U).sum id = U_all.sum id + U.sum id :=
      Finset.sum_union_inter (s₁ := U_all) (s₂ := U) (f := id)
    omega
  have hW'_sum :
      ((if T ≤ w then insert w W_all else W_all).filter (fun x => T ≤ x ∧ x < w')).sum (fun x => w' - x) ≤
        (W_all.filter (fun x => T ≤ x ∧ x < w')).sum (fun x => w' - x) +
          (if T ≤ w ∧ w < w' then w' - w else 0) := by
    by_cases hTw_cur : T ≤ w
    · rw [if_pos hTw_cur]
      by_cases hww' : w < w'
      · rw [if_pos ⟨hTw_cur, hww'⟩]
        have hsub : (insert w W_all).filter (fun x => T ≤ x ∧ x < w') ⊆
            insert w (W_all.filter (fun x => T ≤ x ∧ x < w')) := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hx1, hx2⟩
          rcases Finset.mem_insert.mp hx1 with hxw | hxW
          · rw [hxw]; exact Finset.mem_insert_self w _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxW, hx2⟩)
        have h1 := Finset.sum_le_sum_of_subset (f := fun x => w' - x) hsub
        have h2 : (insert w (W_all.filter (fun x => T ≤ x ∧ x < w'))).sum (fun x => w' - x) ≤
            (w' - w) + (W_all.filter (fun x => T ≤ x ∧ x < w')).sum (fun x => w' - x) := by
          by_cases hmem : w ∈ W_all.filter (fun x => T ≤ x ∧ x < w')
          · rw [Finset.insert_eq_of_mem hmem]; omega
          · rw [Finset.sum_insert hmem]
        omega
      · rw [if_neg (fun h => hww' h.2)]
        have hsub : (insert w W_all).filter (fun x => T ≤ x ∧ x < w') ⊆
            W_all.filter (fun x => T ≤ x ∧ x < w') := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hx1, hx2⟩
          rcases Finset.mem_insert.mp hx1 with hxw | hxW
          · exact absurd (hxw ▸ hx2.2) hww'
          · exact Finset.mem_filter.mpr ⟨hxW, hx2⟩
        have h1 := Finset.sum_le_sum_of_subset (f := fun x => w' - x) hsub
        omega
    · rw [if_neg hTw_cur, if_neg (fun h => hTw_cur h.1)]
      omega
  have hstep : U.sum id + (if T ≤ w ∧ w < w' then w' - w else 0) ≤ (w' - b0) - (m + 1) := by
    split_ifs with hboth <;> omega
  have hmb_le : m + 1 ≤ w' - b0 := by omega
  have hsub_le : (m + 1) * ((m + 1) + 1) ≤ 2 * ((m + 1) * (w' - b0)) := by
    have h2 := Nat.mul_le_mul_left (m + 1) hmb_le
    nlinarith only [h2]
  have hsub_le0 : m * (m + 1) ≤ 2 * (m * (w' - b0)) := by
    have h1 : m ≤ w' - b0 := by omega
    have h2 := Nat.mul_le_mul_left m h1
    cases m with
    | zero => simp
    | succ k => nlinarith only [h1, h2]
  have hrhs_step :
      2 * ((m + 1) * (w' - b0)) - (m + 1) * ((m + 1) + 1) =
        (2 * (m * (w' - b0)) - m * (m + 1)) + 2 * ((w' - b0) - (m + 1)) := by
    zify [hsub_le, hsub_le0, hmb_le]
    ring
  omega

/- ### Lower Phase (`b0 ≤ b < T`) with Arbitrary Holes `H_lo, H_hi` -/

lemma lower_phase_false (N h b0 : ℕ) (H_lo H_hi : Finset ℕ)
    (hH_sum : H_lo.card + H_hi.card ≤ h)
    (hb0 : 9 * N + 51 * h + 85 ≤ 17 * b0)
    (hb0_le_N : b0 ≤ N) :
    let B := (N - 2 * h - 3) / 3
    let T := N - B
    ∀ k, ∀ (S U_all W_all : Finset ℕ) (b m : ℕ),
      T - b = k →
      b0 ≤ b →
      b < T →
      m ≤ b - b0 →
      S ⊆ Finset.Icc 1 N →
      b ∈ S →
      valueAux S 0 b false = .loss →
      (∀ u ∈ U_all, u < min ((b - 1) / 2) B - H_lo.card) →
      (∀ x ∈ W_all, T ≤ x ∧ x ≤ N) →
      (∀ x ∈ Finset.Icc 1 (b0 - 1), x ∉ S → x ∈ U_all ∪ H_lo) →
      (∀ x ∈ Finset.Icc T N, x ∉ S → x ∈ W_all ∪ H_hi) →
      (∀ w, T ≤ w → w ≤ N → b + (min ((b - 1) / 2) B - H_lo.card) ≤ w →
        2 * (U_all.sum id + (W_all.filter (fun x => T ≤ x ∧ x < w)).sum (fun x => w - x))
          ≤ 2 * (m * (w - b0)) - m * (m + 1)) →
      False := by
  intro B T k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S U_all W_all b m hkb hb_lo hb_hi hm hSI hbS hLb hU_lt hW_ran hcov_low hcov_high hcharge
    have hB_ok : 2 * h + 3 ≤ N := by omega
    have hNB : 3 * B + 2 * H_lo.card + 3 ≤ N := by omega
    have hb0_mid : N + 2 * H_lo.card + 3 ≤ 2 * b0 := by omega
    have hB_ge : H_lo.card + 2 ≤ B := by omega
    -- 1. Exact exchange on `{b}` gives winning opening `w > b` with the position (C, w) is a loss.
    have hW0 : valueAux (S.erase b) 0 (b - b) false = .win := loss_catch_pick hLb hbS (le_refl b)
    rw [Nat.sub_self] at hW0
    rcases exists_winning_opening_of_zero_win hW0 with ⟨w, hw, hLw⟩
    have hbw : b < w := exact_sum_gt hbS hLb hw hLw
    have hw_le_N : w ≤ N := (Finset.mem_Icc.mp (hSI (Finset.mem_of_mem_erase hw))).2
    set C : Finset ℕ := (S.erase b).erase w
    set hi : ℕ := min ((b - 1) / 2) B
    set p_lo : ℕ := hi - H_lo.card
    have hhi_ge : H_lo.card + 1 ≤ hi := by omega
    by_cases hjump : b + p_lo ≤ w
    · -- JUMP CASE: `w - b ≥ hi - H_lo.card`
      have hjump_h : b + min ((b - 1) / 2) B ≤ w + h := by omega
      have ⟨hTw, hstrict⟩ := jump_arith_cert_holes N h b0 b m w hb0 hb_lo hB_ok hb_hi hm hjump_h hw_le_N
      set R : ℕ := w - T
      have hRB : R ≤ B := by omega
      have hcharge_w := hcharge w hTw.le hw_le_N hjump
      have hex_r : ∃ r ∈ Finset.Icc 1 R, r ∈ C ∧ w - r ∈ C := by
        by_contra hnone
        push Not at hnone
        have hblocked : ∀ r ∈ Finset.Icc 1 R, r ∉ C ∨ w - r ∉ C := by
          intro r hr
          by_cases hrC : r ∈ C
          · exact Or.inr (hnone r hr hrC)
          · exact Or.inl hrC
        have hcovC_low : ∀ r ∈ Finset.Icc 1 R, r ∉ C → r ∈ U_all ∪ H_lo := by
          intro r hr hrnC
          have hrb := Finset.mem_Icc.mp hr
          have hrnS : r ∉ S := fun hrS =>
            hrnC (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hrS⟩⟩)
          exact hcov_low r (Finset.mem_Icc.mpr ⟨hrb.1, by omega⟩) hrnS
        have hcovC_high : ∀ r ∈ Finset.Icc 1 R, w - r ∉ C → w - r ∈ W_all ∪ H_hi := by
          intro r hr hwrnC
          have hrb := Finset.mem_Icc.mp hr
          have hwrnS : w - r ∉ S := fun hwrS =>
            hwrnC (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hwrS⟩⟩)
          exact hcov_high (w - r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hwrnS
        have hle := blocked_weight_le_holes R w T U_all W_all H_lo H_hi C rfl hTw hcovC_low hcovC_high hblocked
        have hsumR := sum_Icc_one R
        have hHmul : (H_lo.card + H_hi.card) * R ≤ h * R := Nat.mul_le_mul_right R hH_sum
        have h2hR : 2 * (h * R) = 2 * h * R := by ring
        omega
      rcases hex_r with ⟨r, hrI, hrC, hwrC⟩
      have hrb := Finset.mem_Icc.mp hrI
      have hLnext : valueAux (C.erase r) 0 (w - r) false = .loss := loss_underpick hLw hrC (by omega)
      have hCrI : C.erase r ⊆ Finset.Icc 1 N :=
        Finset.Subset.trans (Finset.erase_subset r _)
          (Finset.Subset.trans (Finset.erase_subset w _)
            (Finset.Subset.trans (Finset.erase_subset b _) hSI))
      have hMidCr : ∀ x ∈ Finset.Icc (B + 1) (b0 - 1), x ∉ C.erase r → x ∈ H_lo := by
        intro x hxI hxnCr
        have hxb := Finset.mem_Icc.mp hxI
        have hxnS : x ∉ S := fun hxS =>
          hxnCr (Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr
            ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hxS⟩⟩⟩)
        rcases Finset.mem_union.mp (hcov_low x (Finset.mem_Icc.mpr ⟨by omega, hxb.2⟩) hxnS) with hxU | hxH
        · have := hU_lt x hxU; omega
        · exact hxH
      set j' : ℕ := N - (w - r)
      have hNj' : N - j' = w - r := by omega
      exact upper_phase_false N B b0 H_lo hNB hb0_mid hb0_le_N j' (by omega) (by omega) (C.erase r) hCrI hMidCr
        (hNj'.symm ▸ Finset.mem_erase.mpr ⟨by omega, hwrC⟩) (hNj'.symm ▸ hLnext)
    · -- GAP-COUPLING STEP: `w - b < p_lo = hi - H_lo.card`
      rcases exists_pair_avoiding H_lo b p_lo hi (by omega) (by omega) with ⟨p', hp'I, hp'nH, hbp'nH⟩
      have hp'b := Finset.mem_Icc.mp hp'I
      have hmemC_low : ∀ x, p_lo ≤ x → x ≤ b0 - 1 → x ∉ H_lo → x ∈ C := by
        intro x hx1 hx2 hxnH
        have hxS : x ∈ S := by
          by_contra hxnS
          rcases Finset.mem_union.mp (hcov_low x (Finset.mem_Icc.mpr ⟨by omega, hx2⟩) hxnS) with hxU | hxH
          · have := hU_lt x hxU; omega
          · exact hxnH hxH
        exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hxS⟩⟩
      have hp'C : p' ∈ C := hmemC_low p' hp'b.1 (by omega) hp'nH
      have hbp'C : b - p' ∈ C := hmemC_low (b - p') (by omega) (by omega) hbp'nH
      have hAsubC : ({p', b - p'} : Finset ℕ) ⊆ C := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hp'C
        · rw [Finset.mem_singleton.mp hx']; exact hbp'C
      have hAsum : ({p', b - p'} : Finset ℕ).sum id = b := by
        rw [Finset.sum_pair (by omega : p' ≠ b - p')]; simp only [id]; omega
      have hAgt : ∀ x ∈ ({p', b - p'} : Finset ℕ), w - b < x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · omega
        · rw [Finset.mem_singleton.mp hx']; omega
      rcases gap_coupling hbS hLb hw hbw hLw (by omega) hAsubC hAsum hAgt with
        ⟨z, hzC, hbz, hzw, U, hUsub, hUsum, hUltc⟩
      have hUsubC : U ⊆ C := Finset.Subset.trans hUsub (Finset.erase_subset z C)
      have hLnext : valueAux (C \ U) 0 (w - U.sum id) false = .loss :=
        loss_underpick_set U hLw hUsubC (by omega)
      have hLz : valueAux (C \ U) 0 z false = .loss := by
        have hdef : w - U.sum id = z := by omega
        rw [hdef] at hLnext; exact hLnext
      have hUlt_plo : ∀ u ∈ U, u < p_lo := by
        intro u hu
        have hle : u ≤ U.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hu
        omega
      have hCSI : C \ U ⊆ Finset.Icc 1 N :=
        Finset.Subset.trans Finset.sdiff_subset
          (Finset.Subset.trans (Finset.erase_subset w _)
            (Finset.Subset.trans (Finset.erase_subset b _) hSI))
      have hzCU : z ∈ C \ U :=
        Finset.mem_sdiff.mpr ⟨hzC, fun hzU => by have := hUlt_plo z hzU; omega⟩
      by_cases hzT : T ≤ z
      · -- Landed directly in upper phase `z ≥ T`!
        have hMidCU : ∀ x ∈ Finset.Icc (B + 1) (b0 - 1), x ∉ C \ U → x ∈ H_lo := by
          intro x hxI hxnCU
          have hxb := Finset.mem_Icc.mp hxI
          have hxnU : x ∉ U := fun hxU => by have := hUlt_plo x hxU; omega
          have hxnS : x ∉ S := fun hxS =>
            hxnCU (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
              ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hxS⟩⟩, hxnU⟩)
          rcases Finset.mem_union.mp (hcov_low x (Finset.mem_Icc.mpr ⟨by omega, hxb.2⟩) hxnS) with hxU | hxH
          · have := hU_lt x hxU; omega
          · exact hxH
        set j' : ℕ := N - z
        have hNj' : N - j' = z := by omega
        exact upper_phase_false N B b0 H_lo hNB hb0_mid hb0_le_N j' (by omega) (by omega) (C \ U) hCSI hMidCU
          (hNj'.symm ▸ hzCU) (hNj'.symm ▸ hLz)
      · -- Advance to `(C \ U, z, m + 1)` in lower phase!
        classical
        set U_all' : Finset ℕ := U_all ∪ U
        set W_all' : Finset ℕ := if T ≤ w then insert w W_all else W_all
        have hU'_lt : ∀ u ∈ U_all', u < min ((z - 1) / 2) B - H_lo.card := by
          intro u hu
          rcases Finset.mem_union.mp hu with hu1 | hu2
          · have := hU_lt u hu1; omega
          · have := hUlt_plo u hu2; omega
        have hW'_ran : ∀ x ∈ W_all', T ≤ x ∧ x ≤ N := by
          intro x hx
          dsimp only [W_all'] at hx
          split_ifs at hx with hTw_cur
          · rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ⟨hTw_cur, hw_le_N⟩
            · exact hW_ran x hx'
          · exact hW_ran x hx
        have hcov'_low : ∀ x ∈ Finset.Icc 1 (b0 - 1), x ∉ C \ U → x ∈ U_all' ∪ H_lo := by
          intro x hxI hxnCU
          have hxb := Finset.mem_Icc.mp hxI
          by_cases hxU : x ∈ U
          · exact Finset.mem_union_left H_lo (Finset.mem_union_right U_all hxU)
          · have hxnS : x ∉ S := fun hxS =>
              hxnCU (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
                ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hxS⟩⟩, hxU⟩)
            rcases Finset.mem_union.mp (hcov_low x hxI hxnS) with hxUa | hxH
            · exact Finset.mem_union_left H_lo (Finset.mem_union_left U hxUa)
            · exact Finset.mem_union_right U_all' hxH
        have hcov'_high : ∀ x ∈ Finset.Icc T N, x ∉ C \ U → x ∈ W_all' ∪ H_hi := by
          intro x hxI hxnCU
          have hxb := Finset.mem_Icc.mp hxI
          have hxnU : x ∉ U := fun hxU => by have := hUlt_plo x hxU; omega
          by_cases hxw : x = w
          · subst hxw
            refine Finset.mem_union_left H_hi ?_
            dsimp only [W_all']
            rw [if_pos hxb.1]
            exact Finset.mem_insert_self x W_all
          · have hxnS : x ∉ S := fun hxS =>
              hxnCU (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
                ⟨hxw, Finset.mem_erase.mpr ⟨by omega, hxS⟩⟩, hxnU⟩)
            rcases Finset.mem_union.mp (hcov_high x hxI hxnS) with hxWa | hxH
            · refine Finset.mem_union_left H_hi ?_
              dsimp only [W_all']
              split_ifs
              · exact Finset.mem_insert_of_mem hxWa
              · exact hxWa
            · exact Finset.mem_union_right W_all' hxH
        have hcharge' : ∀ w', T ≤ w' → w' ≤ N → z + (min ((z - 1) / 2) B - H_lo.card) ≤ w' →
            2 * (U_all'.sum id + (W_all'.filter (fun x => T ≤ x ∧ x < w')).sum (fun x => w' - x))
              ≤ 2 * ((m + 1) * (w' - b0)) - (m + 1) * ((m + 1) + 1) := by
          intro w' hTw' hw'N hjump'
          exact charge_step_le_holes T b0 b z m w w' U_all U W_all hb_lo hm hbz hzw hUsum hTw'
            (by omega) (by omega) (hcharge w' hTw' hw'N (by omega))
        exact ih (T - z) (by omega) (C \ U) U_all' W_all' z (m + 1) rfl (by omega) (by omega)
          (by omega) hCSI hzCU hLz hU'_lt hW'_ran hcov'_low hcov'_high hcharge'

/- ### Public Arbitrary-`h`-Hole Non-Loss Theorems -/

/-- **Member-Deficit Arbitrary-`h`-Hole Non-Loss Theorem (`9N/17 + 3h + 5`):**
For every `N, h, b : ℕ` and every `S ⊆ Finset.Icc 1 N` with at most `h` arbitrary holes,
if `b ∈ S` and `9 * N + 51 * h + 85 ≤ 17 * b`, then `valueAux S 0 b false ≠ .loss`. -/
theorem dense_nine_seventeenths_mem_ne_loss
    (N h b : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N)
    (hholes : (Finset.Icc 1 N \ S).card ≤ h)
    (hbS : b ∈ S)
    (hbound : 9 * N + 51 * h + 85 ≤ 17 * b) :
    valueAux S 0 b false ≠ .loss := by
  classical
  intro hL
  have hb_le_N : b ≤ N := (Finset.mem_Icc.mp (hS hbS)).2
  set B : ℕ := (N - 2 * h - 3) / 3
  set T : ℕ := N - B
  set H : Finset ℕ := Finset.Icc 1 N \ S
  set H_lo : Finset ℕ := H.filter (fun x => x < b)
  set H_hi : Finset ℕ := H.filter (fun x => T ≤ x)
  by_cases hbT : T ≤ b
  · -- Directly in upper phase!
    have hHlo_le : H_lo.card ≤ h := le_trans (Finset.card_filter_le _ _) hholes
    have hNB : 3 * B + 2 * H_lo.card + 3 ≤ N := by omega
    have hb_mid : N + 2 * H_lo.card + 3 ≤ 2 * b := by omega
    have hMid : ∀ x ∈ Finset.Icc (B + 1) (b - 1), x ∉ S → x ∈ H_lo := by
      intro x hxI hxnS
      have hxb := Finset.mem_Icc.mp hxI
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxnS⟩, by omega⟩
    set j : ℕ := N - b
    have hNj : N - j = b := by omega
    exact upper_phase_false N B b H_lo hNB hb_mid hb_le_N j (by omega) (by omega) S hS hMid
      (hNj.symm ▸ hbS) (hNj.symm ▸ hL)
  · -- Lower phase: `b < T`, so `H_lo` and `H_hi` are disjoint subsets of `H`!
    have hdisj : Disjoint H_lo H_hi := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hH_sum : H_lo.card + H_hi.card ≤ h := by
      rw [← Finset.card_union_of_disjoint hdisj]
      have hsub : H_lo ∪ H_hi ⊆ H := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      exact le_trans (Finset.card_le_card hsub) hholes
    exact lower_phase_false N h b H_lo H_hi hH_sum hbound hb_le_N (T - b) S ∅ ∅ b 0 rfl (le_refl b)
      (by omega) (Nat.zero_le _) hS hbS hL
      (by simp) (by simp)
      (fun x hxI hxnS => by
        have hxb := Finset.mem_Icc.mp hxI
        exact Finset.mem_union_right ∅ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hxb.1, by omega⟩, hxnS⟩, by omega⟩))
      (fun x hxI hxnS => by
        have hxb := Finset.mem_Icc.mp hxI
        exact Finset.mem_union_right ∅ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hxb.2⟩, hxnS⟩, hxb.1⟩))
      (fun _ _ _ _ => by simp)

/-- **Unconditional Arbitrary-`h`-Hole Non-Loss Theorem (`9N/17 + 4h + 9`):**
For every `N, h, d : ℕ` and every `S ⊆ Finset.Icc 1 N` with at most `h` arbitrary holes,
if `d ≤ N` and `9 * N + 68 * h + 153 ≤ 17 * d`, then `valueAux S 0 d false ≠ .loss`
(with NO requirement that `d ∈ S`!). -/
theorem dense_nine_seventeenths_ne_loss
    (N h d : ℕ) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N)
    (hholes : (Finset.Icc 1 N \ S).card ≤ h)
    (hdN : d ≤ N)
    (hbound : 9 * N + 68 * h + 153 ≤ 17 * d) :
    valueAux S 0 d false ≠ .loss := by
  classical
  by_cases hdS : d ∈ S
  · exact dense_nine_seventeenths_mem_ne_loss N h d S hS hholes hdS (by omega)
  · intro hL
    set H : Finset ℕ := Finset.Icc 1 N \ S
    rcases exists_pair_avoiding H d 1 (h + 1) (by omega) (by omega) with ⟨u, huI, hunH, hdunH⟩
    have hub := Finset.mem_Icc.mp huI
    have huS : u ∈ S := by
      by_contra hxn
      exact hunH (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hub.1, by omega⟩, hxn⟩)
    have hduS : d - u ∈ S := by
      by_contra hxn
      exact hdunH (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hxn⟩)
    have hL1 : valueAux (S.erase u) 0 (d - u) false = .loss := loss_underpick hL huS (by omega)
    have hS1 : S.erase u ⊆ Finset.Icc 1 N := Finset.Subset.trans (Finset.erase_subset u S) hS
    have hholes1 : (Finset.Icc 1 N \ S.erase u).card ≤ h + 1 := by
      have hsub : Finset.Icc 1 N \ S.erase u ⊆ insert u H := by
        intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxn⟩
        by_cases hxu : x = u
        · rw [hxu]; exact Finset.mem_insert_self u H
        · exact Finset.mem_insert_of_mem
            (Finset.mem_sdiff.mpr ⟨hxI, fun hxS => hxn (Finset.mem_erase.mpr ⟨hxu, hxS⟩)⟩)
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le u H) (by omega))
    have hdu_mem : d - u ∈ S.erase u := Finset.mem_erase.mpr ⟨by omega, hduS⟩
    exact dense_nine_seventeenths_mem_ne_loss N (h + 1) (d - u) (S.erase u) hS1 hholes1 hdu_mem
      (by omega) hL1

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4.H1 := by
  intro hA hB N hN hev
  constructor
  · intro S d hS hh hdN hpar hlo
    by_cases hbig : 9 * N + 68 * 2 + 153 ≤ 17 * d
    · exact dense_nine_seventeenths_ne_loss N 2 d S hS hh hdN hbig
    · exact hA N hN hev S d hS hh hdN hpar hlo (by omega)
  · intro S d hS hh hdN hpar hlo
    by_cases hbig : 9 * N + 68 * 3 + 153 ≤ 17 * d
    · exact dense_nine_seventeenths_ne_loss N 3 d S hS hh hdN hbig
    · exact hB N hN hev S d hS hh hdN hpar hlo (by omega)

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4_H1_R1
