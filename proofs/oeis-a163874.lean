import OMAStatements.S_oeis_a163874
import Mathlib

namespace OMA.A163874P

open OMA.S_oeis_a163874

theorem a_small (n : ℕ) (h : n < 3) : a n = 0 := by
  unfold a
  rw [aAux, dif_pos h]

theorem a_rec (n : ℕ) (h : 3 ≤ n) : a n = n - a (a (n - 3)) := by
  unfold a
  rw [aAux, dif_neg (by omega)]

/-- Hofstadter's G sequence, bundled with the bound `G n ≤ n`. -/
def hAux (n : ℕ) : { m : ℕ // m ≤ n } :=
  if h : n = 0 then
    ⟨0, Nat.zero_le n⟩
  else
    have h1 : n - 1 < n := by omega
    let x := hAux (n - 1)
    have h2 : x.1 < n := lt_of_le_of_lt x.2 h1
    let y := hAux x.1
    ⟨n - y.1, Nat.sub_le n y.1⟩
termination_by n

def H (n : ℕ) : ℕ := (hAux n).1

theorem H_zero : H 0 = 0 := by
  unfold H
  rw [hAux, dif_pos rfl]

theorem H_le (n : ℕ) : H n ≤ n := (hAux n).2

theorem H_rec (n : ℕ) (h : 1 ≤ n) : H n = n - H (H (n - 1)) := by
  unfold H
  rw [hAux, dif_neg (by omega)]

theorem H_one : H 1 = 1 := by
  rw [H_rec 1 le_rfl]
  simp [H_zero]

theorem H_step : ∀ n : ℕ, H n ≤ H (n + 1) ∧ H (n + 1) ≤ H n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [H_one, H_zero]; omega
    · have e1 := H_rec (n + 2) (by omega)
      have e0 := H_rec (n + 1) (by omega)
      simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega] at e1 e0
      have ihn := ih n (by omega)
      have hk := H_le n
      have hkk := H_le (H n)
      have hn1 := H_le (n + 1)
      have hk1 := H_le (H (n + 1))
      rcases Nat.eq_or_lt_of_le ihn.1 with h | h
      · rw [← h] at e1
        show H (n + 1) ≤ H (n + 2) ∧ H (n + 2) ≤ H (n + 1) + 1
        omega
      · have h' : H (n + 1) = H n + 1 := by omega
        have ihk := ih (H n) (by omega)
        rw [h'] at e1
        show H (n + 1) ≤ H (n + 2) ∧ H (n + 2) ≤ H (n + 1) + 1
        omega

theorem H_mono : ∀ n m : ℕ, n ≤ m → H n ≤ H m := by
  intro n m h
  induction m with
  | zero => simp at h; subst h; exact le_rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]
    · exact le_trans (ih (by omega)) (H_step m).1

theorem H_pos (n : ℕ) (h : 1 ≤ n) : 1 ≤ H n := by
  have := H_mono 1 n h
  rw [H_one] at this
  exact this

/-- `m` is the first child of its parent in the `G` tree. -/
abbrev Fst (m : ℕ) : Prop := H m = H (m - 1) + 1

theorem Fst_iff (n : ℕ) : Fst (n + 2) ↔ ¬ (Fst (n + 1) ∧ Fst (H (n + 1))) := by
  have e1 := H_rec (n + 2) (by omega)
  have e0 := H_rec (n + 1) (by omega)
  simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega] at e1 e0
  have st := H_step n
  have hk := H_le n
  have hkk := H_le (H n)
  have hn1 := H_le (n + 1)
  have hk1 := H_le (H (n + 1))
  have A : Fst (n + 2) ↔ H (n + 2) = H (n + 1) + 1 := by
    unfold Fst; rw [show n + 2 - 1 = n + 1 by omega]
  have B : Fst (n + 1) ↔ H (n + 1) = H n + 1 := by
    unfold Fst; rw [show n + 1 - 1 = n by omega]
  rw [A, B]
  rcases Nat.eq_or_lt_of_le st.1 with h | h
  · have : H (H (n + 1)) = H (H n) := by rw [h]
    constructor
    · intro _ hc; exact absurd hc.1 (by omega)
    · intro _; omega
  · have h' : H (n + 1) = H n + 1 := by omega
    have stk := H_step (H n)
    have C : Fst (H (n + 1)) ↔ H (H n + 1) = H (H n) + 1 := by
      unfold Fst; rw [h', show H n + 1 - 1 = H n by omega]
    rw [C]
    have e1' : H (n + 2) = n + 2 - H (H n + 1) := by rw [e1, h']
    constructor
    · intro hx hc
      obtain ⟨_, hc2⟩ := hc
      omega
    · intro hx
      have : ¬ H (H n + 1) = H (H n) + 1 := fun hc => hx ⟨h', hc⟩
      omega

theorem a_form : ∀ m : ℕ, 1 ≤ m → ∀ r : ℕ, r < 3 →
    a (3 * m + r) = 3 * H m + (if Fst m then r else 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm r hr
    rcases m with _ | _ | n
    · omega
    · have hF : Fst 1 := by unfold Fst; simp [H_one, H_zero]
      rw [if_pos hF, H_one, a_rec _ (by omega)]
      simp only [show 3 * (0 + 1) + r - 3 = r by omega]
      rw [a_small r hr, a_small 0 (by omega)]
      omega
    · rw [a_rec _ (by omega)]
      simp only [show 3 * (n + 1 + 1) + r - 3 = 3 * (n + 1) + r by omega]
      have i1 := ih (n + 1) (by omega) (by omega) r hr
      rw [i1]
      have hk1 := H_pos (n + 1) (by omega)
      have hkle := H_le (n + 1)
      have i2 := ih (H (n + 1)) (by omega) hk1 (if Fst (n + 1) then r else 0)
        (by split_ifs <;> omega)
      rw [i2]
      have eH := H_rec (n + 2) (by omega)
      simp only [show n + 2 - 1 = n + 1 by omega] at eH
      have hkk := H_le (H (n + 1))
      have fi := Fst_iff n
      show 3 * (n + 2) + r - (3 * H (H (n + 1)) +
          if Fst (H (n + 1)) then (if Fst (n + 1) then r else 0) else 0) =
        3 * H (n + 2) + if Fst (n + 2) then r else 0
      by_cases f1 : Fst (n + 1)
      · rw [if_pos f1]
        by_cases f2 : Fst (H (n + 1))
        · rw [if_pos f2]
          have f3 : ¬ Fst (n + 2) := fun h => (fi.1 h) ⟨f1, f2⟩
          rw [if_neg f3]; omega
        · rw [if_neg f2]
          have f3 : Fst (n + 2) := fi.2 (fun h => f2 h.2)
          rw [if_pos f3]; omega
      · rw [if_neg f1]
        have f3 : Fst (n + 2) := fi.2 (fun h => f1 h.1)
        rw [if_pos f3]
        split_ifs <;> omega

/-- Children of `m`, given its first child `c`. -/
theorem children (m c : ℕ) (hm : 1 ≤ m) (hc : 1 ≤ c) (hH : H c = m) (hF : Fst c) :
    (Fst m → H (c + 1) = m ∧ ¬ Fst (c + 1) ∧ H (c + 2) = m + 1 ∧ Fst (c + 2)) ∧
    (¬ Fst m → H (c + 1) = m + 1 ∧ Fst (c + 1)) := by
  unfold Fst at *
  have e1 := H_rec (c + 1) (by omega)
  have e2 := H_rec (c + 2) (by omega)
  have e0 := H_rec c hc
  simp only [show c + 1 - 1 = c by omega, show c + 2 - 1 = c + 1 by omega] at e1 e2 ⊢
  have hc1 : H (c - 1) = m - 1 := by omega
  rw [hc1] at e0
  rw [hH] at e1
  have hm1 := H_le m
  have hm2 := H_le (m - 1)
  have st := H_step (m - 1)
  simp only [show m - 1 + 1 = m by omega] at st
  constructor
  · intro h
    have h1 : H (c + 1) = m := by omega
    refine ⟨h1, by omega, ?_, ?_⟩
    · rw [h1] at e2; omega
    · rw [h1] at e2; omega
  · intro h
    refine ⟨by omega, by omega⟩

theorem expand_good : ∀ (bs : List BlockKind) (m c : ℕ), 1 ≤ m → 1 ≤ c → H c = m → Fst c →
    (∀ i < bs.length, (bs.getD i BlockKind.xxx = BlockKind.dcc ↔ Fst (m + i))) →
    (∀ e ∈ (expandBlocks bs (3 * m) (3 * c)).2.1, a e.1 = e.2) ∧
    ∃ c', (expandBlocks bs (3 * m) (3 * c)).2.2 = 3 * c' ∧ c ≤ c' ∧ H c' = m + bs.length ∧
      Fst c' ∧ (expandBlocks bs (3 * m) (3 * c)).1.length = c' - c ∧
      ∀ j < (expandBlocks bs (3 * m) (3 * c)).1.length,
        ((expandBlocks bs (3 * m) (3 * c)).1.getD j BlockKind.xxx = BlockKind.dcc ↔ Fst (c + j)) := by
  intro bs
  induction bs with
  | nil =>
    intro m c hm hc hH hF _
    simp only [expandBlocks, List.not_mem_nil, false_implies, implies_true, true_and,
      List.length_nil, add_zero, List.getD_nil]
    exact ⟨c, rfl, le_rfl, hH, hF, by omega, fun j hj => by omega⟩
  | cons b rest ih =>
    intro m c hm hc hH hF hk
    have hk0 := hk 0 (by simp)
    simp only [List.getD_cons_zero, add_zero] at hk0
    have hkr : ∀ i < rest.length,
        (rest.getD i BlockKind.xxx = BlockKind.dcc ↔ Fst (m + 1 + i)) := by
      intro i hi
      have := hk (i + 1) (by simp; omega)
      simp only [List.getD_cons_succ] at this
      rw [this, show m + (i + 1) = m + 1 + i by omega]
    have hch := children m c hm hc hH hF
    have edge_id : ∀ r < 3, a (3 * c + r) = 3 * m + r := by
      intro r hr
      rw [a_form c hc r hr, if_pos hF, hH]
    cases b with
    | xxx =>
      have hnot : ¬ Fst m := by
        intro h; have := hk0.2 h; cases this
      obtain ⟨h1, h2⟩ := hch.2 hnot
      obtain ⟨ihe, c', ihv, ihc, ihH, ihF, ihl, ihk⟩ :=
        ih (m + 1) (c + 1) (by omega) (by omega) h1 h2 hkr
      simp only [show 3 * (m + 1) = 3 * m + 3 by ring, show 3 * (c + 1) = 3 * c + 3 by ring] at ihe ihv ihl ihk
      rcases hE : expandBlocks rest (3 * m + 3) (3 * c + 3) with ⟨bs1, es1, v1⟩
      rw [hE] at ihe ihv ihl ihk
      simp only at ihe ihv ihl ihk
      simp only [expandBlocks, hE]
      refine ⟨?_, c', ihv, by omega, by rw [ihH]; simp; omega, ihF, ?_, ?_⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | rfl | he
        · simpa using edge_id 0 (by omega)
        · simpa using edge_id 1 (by omega)
        · simpa using edge_id 2 (by omega)
        · exact ihe e he
      · simp only [List.length_cons]; omega
      · intro j hj
        rcases j with _ | j
        · simp only [List.getD_cons_zero, add_zero, true_iff]; exact hF
        · simp only [List.getD_cons_succ]
          rw [ihk j (by simp at hj; omega), show c + 1 + j = c + (j + 1) by omega]
    | dcc =>
      have hyes : Fst m := hk0.1 rfl
      obtain ⟨h1, h2, h3, h4⟩ := hch.1 hyes
      obtain ⟨ihe, c', ihv, ihc, ihH, ihF, ihl, ihk⟩ :=
        ih (m + 1) (c + 2) (by omega) (by omega) h3 h4 hkr
      simp only [show 3 * (m + 1) = 3 * m + 3 by ring, show 3 * (c + 2) = 3 * c + 6 by ring] at ihe ihv ihl ihk
      rcases hE : expandBlocks rest (3 * m + 3) (3 * c + 6) with ⟨bs1, es1, v1⟩
      rw [hE] at ihe ihv ihl ihk
      simp only at ihe ihv ihl ihk
      have edge_x : ∀ r < 3, a (3 * c + 3 + r) = 3 * m := by
        intro r hr
        have := a_form (c + 1) (by omega) r hr
        rw [if_neg h2, h1] at this
        rw [show 3 * c + 3 + r = 3 * (c + 1) + r by ring, this]; simp
      simp only [expandBlocks, hE]
      refine ⟨?_, c', ihv, by omega, by rw [ihH]; simp; omega, ihF, ?_, ?_⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | he
        · simpa using edge_id 0 (by omega)
        · simpa using edge_id 1 (by omega)
        · simpa using edge_id 2 (by omega)
        · simpa using edge_x 0 (by omega)
        · simpa [add_assoc] using edge_x 1 (by omega)
        · simpa [add_assoc] using edge_x 2 (by omega)
        · exact ihe e he
      · simp only [List.length_cons]; omega
      · intro j hj
        rcases j with _ | _ | j
        · simp only [List.getD_cons_zero, add_zero, true_iff]; exact hF
        · simp only [List.getD_cons_succ, List.getD_cons_zero]
          constructor
          · intro h; cases h
          · intro h; exact absurd h h2
        · simp only [List.getD_cons_succ]
          rw [ihk j (by simp at hj; omega), show c + 2 + j = c + (j + 1 + 1) by omega]

theorem level_good : ∀ d : ℕ, ∃ m, (treeLevel d).start = 3 * m ∧ 1 ≤ m ∧
    H (m + (treeLevel d).blocks.length) = m ∧ Fst (m + (treeLevel d).blocks.length) ∧
    (∀ i < (treeLevel d).blocks.length,
      ((treeLevel d).blocks.getD i BlockKind.xxx = BlockKind.dcc ↔ Fst (m + i))) ∧
    ∀ e ∈ (treeLevel d).edges, a e.1 = e.2 := by
  have H2 : H 2 = 1 := by
    rw [H_rec 2 (by omega)]; simp [H_one]
  have H3 : H 3 = 2 := by
    rw [H_rec 3 (by omega)]; simp [H2, H_one]
  intro d
  induction d with
  | zero =>
    refine ⟨2, rfl, by omega, ?_, ?_, ?_, ?_⟩
    · show H 3 = 2; exact H3
    · show H 3 = H 2 + 1; rw [H3, H2]
    · intro i hi
      have : i = 0 := by simp [treeLevel] at hi; omega
      subst this
      simp only [treeLevel, List.getD_cons_zero, add_zero]
      constructor
      · intro h; cases h
      · intro h; unfold Fst at h; rw [H2] at h; simp [H_one] at h
    · have hnF : ¬ Fst 2 := by unfold Fst; rw [H2]; simp [H_one]
      have e : ∀ r < 3, a (6 + r) = 3 := by
        intro r hr
        have := a_form 2 (by omega) r hr
        rw [if_neg hnF, H2] at this
        simpa using this
      intro e he
      simp only [treeLevel, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simpa using e 0 (by omega)
      · simpa using e 1 (by omega)
      · simpa using e 2 (by omega)
  | succ d ih =>
    obtain ⟨m, hs, hm, hH, hF, hk, _⟩ := ih
    obtain ⟨ge, c', gv, gc, gH, gF, gl, gk⟩ :=
      expand_good (treeLevel d).blocks m (m + (treeLevel d).blocks.length) hm (by omega) hH hF hk
    have hstart : (treeLevel d).start + 3 * (treeLevel d).blocks.length =
        3 * (m + (treeLevel d).blocks.length) := by rw [hs]; ring
    rw [← hs, ← hstart] at ge gv gl gk
    rcases hE : expandBlocks (treeLevel d).blocks (treeLevel d).start
        ((treeLevel d).start + 3 * (treeLevel d).blocks.length) with ⟨bs, es, v⟩
    rw [hE] at ge gv gl gk
    simp only at ge gv gl gk
    refine ⟨m + (treeLevel d).blocks.length, ?_, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [treeLevel, hE]; rw [hstart]
    · simp only [treeLevel, hE]; rw [gl, show m + (treeLevel d).blocks.length +
        (c' - (m + (treeLevel d).blocks.length)) = c' by omega, gH]
    · simp only [treeLevel, hE]; rw [gl, show m + (treeLevel d).blocks.length +
        (c' - (m + (treeLevel d).blocks.length)) = c' by omega]; exact gF
    · simp only [treeLevel, hE]; exact gk
    · simp only [treeLevel, hE]; exact ge

end OMA.A163874P

theorem OMA.solution : type_of% @OMA.S_oeis_a163874.main := by
  intro d e he
  obtain ⟨m, -, -, -, -, -, h⟩ := OMA.A163874P.level_good d
  exact h e he
