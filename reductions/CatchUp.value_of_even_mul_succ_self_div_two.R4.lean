import FormalConjectures.Paper.CatchUpConjecture

-- Reduction CatchUp.value_of_even_mul_succ_self_div_two.R4 of The Catch-Up game and conjecture
--
-- Openings 1 and 2 both being non-losing for the first player gives the draw.
--   H1: linear-deficit non-loss for positions with at most 2 and at most 3 holes (N at least 4).
--   H2: a bounded family of small replies (x at most 9) after the openings 1 and 2 (N at least 4).
-- For x above the bounds the replies are covered by H1. The cases N = 0 and N = 3 are proved
-- directly, and N = 1, 2 are excluded by the parity assumption.
-- Both start at N = 4 because the last family of H2 fails at N = 3.

namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4

open CatchUp

def H1 : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even (N * (N + 1) / 2) →
    (∀ (S : Finset ℕ) (d : ℕ), S ⊆ Finset.Icc 1 N → (Finset.Icc 1 N \ S).card ≤ 2 → d ≤ N →
        Even (S.sum id + d) → 2 * 2 + 3 ≤ d → CatchUp.valueAux S 0 d false ≠ CatchUp.Outcome.loss) ∧
    (∀ (S : Finset ℕ) (d : ℕ), S ⊆ Finset.Icc 1 N → (Finset.Icc 1 N \ S).card ≤ 3 → d ≤ N →
        Even (S.sum id + d) → 2 * 3 + 3 ≤ d → CatchUp.valueAux S 0 d false ≠ CatchUp.Outcome.loss)

def H2 : Prop :=
  ∀ N : ℕ, 4 ≤ N → Even (N * (N + 1) / 2) →
    (∀ x, 2 ≤ x → x ≤ 7 → x ≤ N →
      CatchUp.valueAux (((Finset.Icc 1 N).erase 1).erase x) 0 (x - 1) false ≠ CatchUp.Outcome.loss) ∧
    (∀ x, 3 ≤ x → x ≤ 8 → x ≤ N →
      CatchUp.valueAux (((Finset.Icc 1 N).erase 2).erase x) 0 (x - 2) false ≠ CatchUp.Outcome.loss) ∧
    (∀ x, 3 ≤ x → x ≤ 9 → x ≤ N →
      CatchUp.valueAux ((((Finset.Icc 1 N).erase 2).erase 1).erase x) 0 (x - 1) false ≠ CatchUp.Outcome.loss)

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

lemma ne_win_of_forall_ge_ne_loss {S : Finset ℕ} {d : ℕ}
    (hge_all : ∀ x ∈ S, d ≤ x)
    (hneL : ∀ x ∈ S, valueAux (S.erase x) 0 (x - d) false ≠ .loss) :
    valueAux S 0 d false ≠ .win := by
  rw [valueAux]
  by_cases hE : S = ∅
  · simp [hE]; by_cases hd : d > 0 <;> simp [hd]
  · simp only [hE, ↓reduceIte]
    by_cases hsum : 0 + S.sum (fun y => y) < d
    · simp only [hsum, ↓reduceIte]; decide
    · simp only [hsum, ↓reduceIte]
      intro hW
      rw [best_eq_win_iff] at hW
      rcases List.mem_map.mp hW with ⟨⟨x, hx⟩, _, hxeq⟩
      have hxd : d ≤ x := hge_all x hx
      simp only [Bool.false_eq_true, ↓reduceIte, show 0 + x ≥ d by omega, neg_eq_win_iff] at hxeq
      rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hxeq
      exact hneL x hx (by simpa using hxeq)

lemma draw_of_two_nonlosing_openings {S : Finset ℕ} {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (h1 : valueAux (S.erase a) 0 a false ≠ .win)
    (h2 : valueAux (S.erase b) 0 b false ≠ .win) :
    CatchUp.value S = .draw := by
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem ha
  have hsum_ge : ¬ (0 + S.sum (fun y => y) < 0) := by omega
  have hnotL : CatchUp.value S ≠ .loss := by
    intro hL
    unfold CatchUp.value at hL
    rw [valueAux] at hL
    simp only [hne, hsum_ge, ↓reduceIte] at hL
    rw [best_eq_loss_iff] at hL
    have hout := hL _ (List.mem_map.mpr ⟨⟨a, ha⟩, by simp, rfl⟩)
    simp only [Nat.zero_add, neg_eq_loss_iff] at hout
    exact h1 hout
  have hnotW : CatchUp.value S ≠ .win := by
    intro hW
    unfold CatchUp.value at hW
    rw [valueAux] at hW
    simp only [hne, hsum_ge, ↓reduceIte] at hW
    rw [best_eq_win_iff] at hW
    rcases List.mem_map.mp hW with ⟨⟨c, hc⟩, _, hout⟩
    simp only [Nat.zero_add, neg_eq_win_iff] at hout
    have hLc : valueAux (S.erase c) 0 c false = .loss := hout
    have hclash : ∀ {u : ℕ}, u ∈ S → u ≠ c → valueAux (S.erase u) 0 u false ≠ .win → False := by
      intro u hu huc hnu
      have hu_er : u ∈ S.erase c := Finset.mem_erase.mpr ⟨huc, hu⟩
      by_cases hlt : u < c
      · have hL1 : valueAux ((S.erase c).erase u) 0 (c - u) false = .loss := loss_underpick hLc hu_er hlt
        have hc_mem : c ∈ S.erase u := Finset.mem_erase.mpr ⟨huc.symm, hc⟩
        have hW2 : valueAux (S.erase u) 0 u false = .win := by
          apply win_of_catch_pick_loss hc_mem (by omega)
          rw [Finset.erase_right_comm]; exact hL1
        exact hnu hW2
      · have hW1 : valueAux ((S.erase c).erase u) 0 (u - c) false = .win := loss_catch_pick hLc hu_er (by omega)
        by_cases huc_eq : u = c
        · exact huc huc_eq
        have hW2 : valueAux (S.erase u) 0 u false = .win := by
          rw [valueAux]
          have hne_u : S.erase u ≠ ∅ := Finset.ne_empty_of_mem (Finset.mem_erase.mpr ⟨huc.symm, hc⟩)
          have hc_mem : c ∈ S.erase u := Finset.mem_erase.mpr ⟨huc.symm, hc⟩
          by_cases hsum_lt : 0 + (S.erase u).sum (fun y => y) < u
          · exfalso
            have hsum_lt' : 0 + ((S.erase c).erase u).sum (fun y => y) < u - c := by
              rw [Finset.erase_right_comm]
              have hadd := Finset.add_sum_erase (S.erase u) (fun y => y) hc_mem
              omega
            rw [valueAux] at hW1
            by_cases hE2 : (S.erase c).erase u = ∅
            · simp [hE2, show u - c > 0 by omega] at hW1
            · simp only [hE2, hsum_lt', ↓reduceIte] at hW1
              cases hW1
          · simp only [hne_u, hsum_lt, ↓reduceIte]
            rw [best_eq_win_iff]
            refine List.mem_map.mpr ⟨⟨c, hc_mem⟩, by simp, ?_⟩
            simp only [Bool.false_eq_true, ↓reduceIte, show ¬ (0 + c ≥ u) by omega]
            rw [valueAux_shift_sub ((S.erase u).erase c) (0 + c) u (by omega) false,
              Finset.erase_right_comm]
            simpa using hW1
        exact hnu hW2
    by_cases hac : a = c
    · exact hclash hb (hac ▸ hab.symm) h2
    · exact hclash ha hac h1
  cases h : CatchUp.value S with
  | draw => rfl
  | win => exact absurd h hnotW
  | loss => exact absurd h hnotL

lemma sum_Icc_one_eq (N : ℕ) : 2 * (Finset.Icc 1 N).sum id = N * (N + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnot]
    change 2 * ((k + 1) + (Finset.Icc 1 k).sum id) = (k + 1) * (k + 1 + 1)
    nlinarith only [ih]

/-- Position rule: no catching pick and no short pick helps, so the mover cannot win. -/
lemma ne_win_of_moves {S : Finset ℕ} {d : ℕ} (hne : S ≠ ∅)
    (hge : ∀ x ∈ S, d ≤ x → valueAux (S.erase x) 0 (x - d) false ≠ .loss)
    (hlt : ∀ x ∈ S, x < d → valueAux (S.erase x) 0 (d - x) false ≠ .win) :
    valueAux S 0 d false ≠ .win := by
  rw [valueAux]
  simp only [hne, ↓reduceIte]
  by_cases hsum : 0 + S.sum (fun y => y) < d
  · simp only [hsum, ↓reduceIte]; decide
  · simp only [hsum, ↓reduceIte]
    intro hW
    rw [best_eq_win_iff] at hW
    rcases List.mem_map.mp hW with ⟨⟨x, hx⟩, _, hxeq⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at hxeq
    by_cases hc : 0 + x ≥ d
    · simp only [hc, ↓reduceIte, neg_eq_win_iff] at hxeq
      rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hxeq
      exact hge x hx (by omega) (by simpa using hxeq)
    · simp only [hc, ↓reduceIte] at hxeq
      rw [valueAux_shift_sub (S.erase x) (0 + x) d (by omega) false] at hxeq
      exact hlt x hx (by omega) (by simpa using hxeq)

lemma empty_zero : valueAux ∅ 0 0 false = .draw := by
  rw [valueAux]; simp

lemma single_self (a : ℕ) : valueAux {a} 0 a false ≠ .win := by
  apply ne_win_of_moves (Finset.singleton_ne_empty a)
  · intro x hx _
    obtain rfl := Finset.mem_singleton.mp hx
    simp [empty_zero]
  · intro x hx h
    have := Finset.mem_singleton.mp hx
    omega

lemma value_three : CatchUp.value (Finset.Icc 1 3) = .draw := by
  have hI : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hI]
  have e1 : ({1, 2, 3} : Finset ℕ).erase 1 = {2, 3} := by decide
  have e3 : ({1, 2, 3} : Finset ℕ).erase 3 = {1, 2} := by decide
  apply draw_of_two_nonlosing_openings (a := 1) (b := 3) (by decide) (by decide) (by decide)
  · rw [e1]
    apply ne_win_of_forall_ge_ne_loss
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have e : ({2, 3} : Finset ℕ).erase 2 = {3} := by decide
        rw [e]
        have hw : valueAux {3} 0 (2 - 1) false = .win := by
          apply win_of_catch_pick_loss (Finset.mem_singleton_self 3) (by omega)
          rw [Finset.erase_singleton, valueAux]
          simp
        rw [hw]; decide
      · have e : ({2, 3} : Finset ℕ).erase 3 = {2} := by decide
        rw [e]
        intro hL
        have h := loss_catch_pick hL (Finset.mem_singleton_self 2) (by omega)
        simp [empty_zero] at h
  · rw [e3]
    apply ne_win_of_moves (by decide)
    · intro x hx h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · intro x hx _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · have e : ({1, 2} : Finset ℕ).erase 1 = {2} := by decide
        rw [e]; exact single_self 2
      · have e : ({1, 2} : Finset ℕ).erase 2 = {1} := by decide
        rw [e]; exact single_self 1

lemma catchup_of_ldnl_and_small_replies (N : ℕ) (hN : 3 ≤ N)
    (heven : Even (N * (N + 1) / 2))
    (hLDNL2 : ∀ (S : Finset ℕ) (d : ℕ), S ⊆ Finset.Icc 1 N → (Finset.Icc 1 N \ S).card ≤ 2 → d ≤ N →
        Even (S.sum id + d) → 2 * 2 + 3 ≤ d → CatchUp.valueAux S 0 d false ≠ CatchUp.Outcome.loss)
    (hLDNL3 : ∀ (S : Finset ℕ) (d : ℕ), S ⊆ Finset.Icc 1 N → (Finset.Icc 1 N \ S).card ≤ 3 → d ≤ N →
        Even (S.sum id + d) → 2 * 3 + 3 ≤ d → CatchUp.valueAux S 0 d false ≠ CatchUp.Outcome.loss)
    (h1 : ∀ x, 2 ≤ x → x ≤ 7 → x ≤ N →
      valueAux (((Finset.Icc 1 N).erase 1).erase x) 0 (x - 1) false ≠ .loss)
    (h2a : ∀ x, 3 ≤ x → x ≤ 8 → x ≤ N →
      valueAux (((Finset.Icc 1 N).erase 2).erase x) 0 (x - 2) false ≠ .loss)
    (h2b : ∀ x, 3 ≤ x → x ≤ 9 → x ≤ N →
      valueAux ((((Finset.Icc 1 N).erase 2).erase 1).erase x) 0 (x - 1) false ≠ .loss) :
    CatchUp.value (Finset.Icc 1 N) = .draw := by
  classical
  have hsumTN : (Finset.Icc 1 N).sum id = N * (N + 1) / 2 := by
    have h := sum_Icc_one_eq N; omega
  have hT_even : Even ((Finset.Icc 1 N).sum id) := hsumTN.symm ▸ heven
  have hop1 : valueAux ((Finset.Icc 1 N).erase 1) 0 1 false ≠ .win := by
    apply ne_win_of_forall_ge_ne_loss
    · intro x hx; have := Finset.mem_Icc.mp (Finset.mem_erase.mp hx).2; omega
    · intro x hx
      have hx' := Finset.mem_erase.mp hx
      have hxb := Finset.mem_Icc.mp hx'.2
      by_cases hle7 : x ≤ 7
      · exact h1 x (by omega) hle7 hxb.2
      · set S1 := ((Finset.Icc 1 N).erase 1).erase x
        have hsub : S1 ⊆ Finset.Icc 1 N :=
          Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        have hholes : (Finset.Icc 1 N \ S1).card ≤ 2 := by
          have hs : Finset.Icc 1 N \ S1 ⊆ {1, x} := by
            intro y hy
            rcases Finset.mem_sdiff.mp hy with ⟨hyI, hyn⟩
            by_cases hyx : y = x
            · rw [hyx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
            · by_cases hy1 : y = 1
              · rw [hy1]; exact Finset.mem_insert_self 1 _
              · exact absurd (Finset.mem_erase.mpr ⟨hyx, Finset.mem_erase.mpr ⟨hy1, hyI⟩⟩) hyn
          exact le_trans (Finset.card_le_card hs) (by rw [Finset.card_pair (by omega : 1 ≠ x)])
        have hsum_eq : S1.sum id + x + 1 = (Finset.Icc 1 N).sum id := by
          have h1m : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩
          have h1s : 1 + ((Finset.Icc 1 N).erase 1).sum id = (Finset.Icc 1 N).sum id :=
            Finset.add_sum_erase (Finset.Icc 1 N) id h1m
          have hxs : x + S1.sum id = ((Finset.Icc 1 N).erase 1).sum id :=
            Finset.add_sum_erase ((Finset.Icc 1 N).erase 1) id hx
          omega
        have hev1 : Even (S1.sum id + (x - 1)) := by
          rcases hT_even with ⟨k, hk⟩
          refine ⟨k - 1, ?_⟩
          omega
        exact hLDNL2 S1 (x - 1) hsub hholes (by omega) hev1 (by omega)
  have hop2_after1 : valueAux (((Finset.Icc 1 N).erase 2).erase 1) 0 1 false ≠ .win := by
    apply ne_win_of_forall_ge_ne_loss
    · intro x hx
      have := Finset.mem_Icc.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      omega
    · intro x hx
      have hx1 := Finset.mem_erase.mp hx
      have hx2 := Finset.mem_erase.mp hx1.2
      have hxb := Finset.mem_Icc.mp hx2.2
      by_cases hle9 : x ≤ 9
      · exact h2b x (by omega) hle9 hxb.2
      · set S3 := (((Finset.Icc 1 N).erase 2).erase 1).erase x
        have hsub : S3 ⊆ Finset.Icc 1 N :=
          Finset.Subset.trans (Finset.erase_subset _ _)
            (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
        have hholes : (Finset.Icc 1 N \ S3).card ≤ 3 := by
          have hs : Finset.Icc 1 N \ S3 ⊆ {1, 2, x} := by
            intro y hy
            rcases Finset.mem_sdiff.mp hy with ⟨hyI, hyn⟩
            by_cases hyx : y = x
            · rw [hyx]; simp
            · by_cases hy1 : y = 1
              · rw [hy1]; simp
              · by_cases hy2 : y = 2
                · rw [hy2]; simp
                · exact absurd (Finset.mem_erase.mpr ⟨hyx, Finset.mem_erase.mpr
                    ⟨hy1, Finset.mem_erase.mpr ⟨hy2, hyI⟩⟩⟩) hyn
          exact le_trans (Finset.card_le_card hs)
            (le_trans (Finset.card_insert_le _ _) (by rw [Finset.card_pair (by omega : 2 ≠ x)]))
        have hsum_eq : S3.sum id + x + 1 + 2 = (Finset.Icc 1 N).sum id := by
          have h2m : 2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have h1m : 1 ∈ (Finset.Icc 1 N).erase 2 :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
          have h2s : 2 + ((Finset.Icc 1 N).erase 2).sum id = (Finset.Icc 1 N).sum id :=
            Finset.add_sum_erase (Finset.Icc 1 N) id h2m
          have h1s : 1 + (((Finset.Icc 1 N).erase 2).erase 1).sum id = ((Finset.Icc 1 N).erase 2).sum id :=
            Finset.add_sum_erase ((Finset.Icc 1 N).erase 2) id h1m
          have hxs : x + S3.sum id = (((Finset.Icc 1 N).erase 2).erase 1).sum id :=
            Finset.add_sum_erase (((Finset.Icc 1 N).erase 2).erase 1) id hx
          omega
        have hev3 : Even (S3.sum id + (x - 1)) := by
          rcases hT_even with ⟨k, hk⟩
          refine ⟨k - 2, ?_⟩
          omega
        exact hLDNL3 S3 (x - 1) hsub hholes (by omega) hev3 (by omega)
  have hop2 : valueAux ((Finset.Icc 1 N).erase 2) 0 2 false ≠ .win := by
    rw [valueAux]
    have hne : (Finset.Icc 1 N).erase 2 ≠ ∅ :=
      Finset.ne_empty_of_mem (Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩)
    have hsum_ge : ¬ (0 + ((Finset.Icc 1 N).erase 2).sum (fun y => y) < 2) := by
      have h3 : 3 ∈ (Finset.Icc 1 N).erase 2 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hN⟩⟩
      have hle := Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) h3
      omega
    simp only [hne, hsum_ge, ↓reduceIte]
    intro hW
    rw [best_eq_win_iff] at hW
    rcases List.mem_map.mp hW with ⟨⟨x, hx⟩, _, hxeq⟩
    have hx' := Finset.mem_erase.mp hx
    have hxb := Finset.mem_Icc.mp hx'.2
    simp only [Bool.false_eq_true, ↓reduceIte] at hxeq
    by_cases hx1 : x = 1
    · subst hx1
      simp only [show ¬ (0 + 1 ≥ 2) by omega, ↓reduceIte] at hxeq
      rw [valueAux_shift_sub (((Finset.Icc 1 N).erase 2).erase 1) (0 + 1) 2 (by omega) false] at hxeq
      exact hop2_after1 (by simpa using hxeq)
    · have hx3 : 3 ≤ x := by omega
      simp only [show 0 + x ≥ 2 by omega, ↓reduceIte, neg_eq_win_iff] at hxeq
      rw [valueAux_shift_sub (((Finset.Icc 1 N).erase 2).erase x) 2 (0 + x) (by omega) false] at hxeq
      by_cases hle8 : x ≤ 8
      · exact h2a x hx3 hle8 hxb.2 (by simpa using hxeq)
      · set S2 := ((Finset.Icc 1 N).erase 2).erase x
        have hsub : S2 ⊆ Finset.Icc 1 N :=
          Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        have hholes : (Finset.Icc 1 N \ S2).card ≤ 2 := by
          have hs : Finset.Icc 1 N \ S2 ⊆ {2, x} := by
            intro y hy
            rcases Finset.mem_sdiff.mp hy with ⟨hyI, hyn⟩
            by_cases hyx : y = x
            · rw [hyx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
            · by_cases hy2 : y = 2
              · rw [hy2]; exact Finset.mem_insert_self 2 _
              · exact absurd (Finset.mem_erase.mpr ⟨hyx, Finset.mem_erase.mpr ⟨hy2, hyI⟩⟩) hyn
          exact le_trans (Finset.card_le_card hs) (by rw [Finset.card_pair (by omega : 2 ≠ x)])
        have hsum_eq : S2.sum id + x + 2 = (Finset.Icc 1 N).sum id := by
          have h2m : 2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have h2s : 2 + ((Finset.Icc 1 N).erase 2).sum id = (Finset.Icc 1 N).sum id :=
            Finset.add_sum_erase (Finset.Icc 1 N) id h2m
          have hxs : x + S2.sum id = ((Finset.Icc 1 N).erase 2).sum id :=
            Finset.add_sum_erase ((Finset.Icc 1 N).erase 2) id hx
          omega
        have hev2 : Even (S2.sum id + (x - 2)) := by
          rcases hT_even with ⟨k, hk⟩
          refine ⟨k - 2, ?_⟩
          omega
        exact hLDNL2 S2 (x - 2) hsub hholes (by omega) hev2 (by omega) (by simpa using hxeq)
  exact draw_of_two_nonlosing_openings
    (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (by omega) hop1 hop2

theorem main : H1 → H2 → type_of% @CatchUp.value_of_even_mul_succ_self_div_two := by
  intro hA hB N hev
  rcases (by omega : N = 0 ∨ N = 1 ∨ N = 2 ∨ N = 3 ∨ 4 ≤ N) with h | h | h | h | h
  · subst h
    have e : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
    rw [e]
    unfold CatchUp.value
    rw [CatchUp.valueAux]
    simp
  · subst h; exact absurd hev (by decide)
  · subst h; exact absurd hev (by decide)
  · subst h; exact value_three
  · obtain ⟨hL2, hL3⟩ := hA N h hev
    obtain ⟨s1, s2, s3⟩ := hB N h hev
    exact catchup_of_ldnl_and_small_replies N (by omega) hev hL2 hL3 s1 s2 s3

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R4
