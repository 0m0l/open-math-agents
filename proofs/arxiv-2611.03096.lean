import OMAStatements.S_arxiv_2611_03096

-- Counterexample to Parpalak and Utkin, Conjecture 5.1
-- Credit: @bjquinn
open OMA.S_arxiv_2611_03096
namespace Kobon28

def legal (a : List ℕ) (c : Crossing) : Bool :=
  decide (c.startSlot + c.width ≤ 28) &&
  decide (a.getD c.startSlot 0 < a.getD (c.startSlot + 1) 0) &&
  (decide (c.width = 2) || (decide (c.width = 3) &&
    decide (a.getD (c.startSlot + 1) 0 < a.getD (c.startSlot + 2) 0)))

def run (a : List ℕ) : List Crossing → Bool
  | [] => decide (a = (List.range 28).reverse)
  | c :: w => legal a c && run (reverseBlock a c) w

def closes (c : Crossing) (g : ℕ) : Bool :=
  decide (c.startSlot ≤ g ∧ g + 1 < c.startSlot + c.width)

def touches (c : Crossing) (g : ℕ) : Bool :=
  decide (c.startSlot = g + 1 ∨ c.startSlot + c.width = g + 1)

-- Look ahead to the next closing event. The flag remembers a single touch.
def good (g : ℕ) : List Crossing → Bool → Bool
  | [], _ => false
  | c :: w, b =>
    if closes c g then b else if touches c g then
      if b then false else good g w true
    else good g w b

def countGap (g : ℕ) : List Crossing → ℕ
  | [] => 0
  | c :: w => countGap g w + if closes c g && good g w false then 1 else 0

def total (w : List Crossing) : ℕ → ℕ
  | 0 => 0
  | i+1 => total w i + countGap i w

lemma legal_ok {a : List ℕ} {c : Crossing} (h : legal a c = true) :
    2 ≤ c.width ∧ c.startSlot + c.width ≤ 28 ∧
      ∀ i j : ℕ, c.startSlot ≤ i → i < j → j < c.startSlot + c.width →
        a.getD i 0 < a.getD j 0 := by
  simp only [legal, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, h01⟩, hw⟩ := h
  refine ⟨by omega, hb, ?_⟩
  intro i j hi hij hj
  rcases hw with h2 | ⟨h3, h12⟩
  · obtain rfl : i = c.startSlot := by omega
    obtain rfl : j = c.startSlot + 1 := by omega
    exact h01
  · by_cases hi' : i = c.startSlot
    · subst i
      rcases show j = c.startSlot + 1 ∨ j = c.startSlot + 2 by omega with rfl | rfl
      · exact h01
      · exact lt_trans h01 h12
    · obtain rfl : i = c.startSlot + 1 := by omega
      obtain rfl : j = c.startSlot + 2 := by omega
      exact h12

lemma run_ok (w : List Crossing) (a : List ℕ) (h : run a w = true) :
    (∀ j : Fin w.length,
      let c := w.get j
      let order := (w.take j.val).foldl reverseBlock a
      2 ≤ c.width ∧ c.startSlot + c.width ≤ 28 ∧
        ∀ i k : ℕ, c.startSlot ≤ i → i < k → k < c.startSlot + c.width →
          order.getD i 0 < order.getD k 0) ∧
    w.foldl reverseBlock a = (List.range 28).reverse := by
  induction w generalizing a with
  | nil => exact ⟨fun j => Fin.elim0 j, by simpa [run] using h⟩
  | cons c w ih =>
    rw [run, Bool.and_eq_true] at h
    obtain ⟨hs, he⟩ := ih _ h.2
    refine ⟨?_, he⟩
    intro j
    cases j using Fin.cases with
    | zero => exact legal_ok h.1
    | succ j => exact hs j

lemma quiet (g : ℕ) (w : List Crossing) (h : good g w true = true) :
    ∃ l : Fin w.length, ClosesFace (w.get l) g ∧
      ∀ j : Fin w.length, j < l → ¬ClosesFace (w.get j) g ∧ ¬TouchesFace (w.get j) g := by
  induction w with
  | nil => simp [good] at h
  | cons c w ih =>
    by_cases hc : ClosesFace c g
    · exact ⟨0, hc, fun j hj => False.elim ((Fin.not_lt_zero j) hj)⟩
    have nc : closes c g = false := decide_eq_false hc
    by_cases ht : TouchesFace c g
    · have t : touches c g = true := decide_eq_true ht
      simp [good, nc, t] at h
    have nt : touches c g = false := decide_eq_false ht
    obtain ⟨l, hl, hq⟩ := ih (by simpa [good, nc, nt] using h)
    refine ⟨l.succ, hl, ?_⟩
    intro j
    cases j using Fin.cases with
    | zero => exact fun _ => ⟨hc, ht⟩
    | succ j => exact fun hj => hq j (Fin.succ_lt_succ_iff.mp hj)

lemma singleTouch (g : ℕ) (w : List Crossing) (h : good g w false = true) :
    ∃ l : Fin w.length, ClosesFace (w.get l) g ∧
      (∀ j : Fin w.length, j < l → ¬ClosesFace (w.get j) g) ∧
      ∃! j : Fin w.length, j < l ∧ TouchesFace (w.get j) g := by
  induction w with
  | nil => simp [good] at h
  | cons c w ih =>
    by_cases hc : ClosesFace c g
    · have cl : closes c g = true := decide_eq_true hc
      simp [good, cl] at h
    have nc : closes c g = false := decide_eq_false hc
    by_cases ht : TouchesFace c g
    · have t : touches c g = true := decide_eq_true ht
      obtain ⟨l, hl, hq⟩ := quiet g w (by simpa [good, nc, t] using h)
      refine ⟨l.succ, hl, ?_, 0, ⟨Fin.succ_pos l, ht⟩, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => exact fun _ => hc
        | succ j => exact fun hj => (hq j (Fin.succ_lt_succ_iff.mp hj)).1
      · intro j
        cases j using Fin.cases with
        | zero => exact fun _ => rfl
        | succ j => exact fun hj => ((hq j (Fin.succ_lt_succ_iff.mp hj.1)).2 hj.2).elim
    · have nt : touches c g = false := decide_eq_false ht
      obtain ⟨l, hl, hn, j, ⟨hj, htj⟩, hu⟩ := ih (by simpa [good, nc, nt] using h)
      refine ⟨l.succ, hl, ?_, j.succ, ⟨Fin.succ_lt_succ_iff.mpr hj, htj⟩, ?_⟩
      · intro k
        cases k using Fin.cases with
        | zero => exact fun _ => hc
        | succ k => exact fun hk => hn k (Fin.succ_lt_succ_iff.mp hk)
      · intro k
        cases k using Fin.cases with
        | zero => exact fun hk => (ht hk.2).elim
        | succ k =>
          exact fun hk => congrArg Fin.succ (hu k ⟨Fin.succ_lt_succ_iff.mp hk.1, hk.2⟩)

lemma startsHere {g : ℕ} {c : Crossing} {w : List Crossing}
    (h : (closes c g && good g w false) = true) :
    ∃ l : Fin (c :: w).length, Triangle (c :: w) g 0 l := by
  rw [Bool.and_eq_true] at h
  obtain ⟨l, hl, hn, j, ⟨hj, ht⟩, hu⟩ := singleTouch g w h.2
  have hc : ClosesFace c g := by
    unfold ClosesFace
    exact of_decide_eq_true h.1
  refine ⟨l.succ, Fin.succ_pos l, hc, hl, ?_, j.succ,
    ⟨Fin.succ_pos j, Fin.succ_lt_succ_iff.mpr hj, ht⟩, ?_⟩
  · intro k
    cases k using Fin.cases with
    | zero => exact fun hk => (lt_irrefl _ hk).elim
    | succ k => exact fun _ hk => hn k (Fin.succ_lt_succ_iff.mp hk)
  · intro k
    cases k using Fin.cases with
    | zero => exact fun hk => (lt_irrefl _ hk.1).elim
    | succ k =>
      exact fun hk => congrArg Fin.succ (hu k ⟨Fin.succ_lt_succ_iff.mp hk.2.1, hk.2.2⟩)

lemma shift (c : Crossing) {g : ℕ} {w : List Crossing} {f l : Fin w.length}
    (h : Triangle w g f l) : Triangle (c :: w) g f.succ l.succ := by
  obtain ⟨hfl, hf, hl, hn, j, ⟨hfj, hjl, ht⟩, hu⟩ := h
  refine ⟨Fin.succ_lt_succ_iff.mpr hfl, hf, hl, ?_, j.succ,
    ⟨Fin.succ_lt_succ_iff.mpr hfj, Fin.succ_lt_succ_iff.mpr hjl, ht⟩, ?_⟩
  · intro k
    cases k using Fin.cases with
    | zero => exact fun hk => (Fin.not_lt_zero _ hk).elim
    | succ k =>
      exact fun hk hk' => hn k (Fin.succ_lt_succ_iff.mp hk) (Fin.succ_lt_succ_iff.mp hk')
  · intro k
    cases k using Fin.cases with
    | zero => exact fun hk => (Fin.not_lt_zero _ hk.1).elim
    | succ k =>
      exact fun hk => congrArg Fin.succ (hu k ⟨Fin.succ_lt_succ_iff.mp hk.1,
        Fin.succ_lt_succ_iff.mp hk.2.1, hk.2.2⟩)

open scoped Classical

-- In the double sum the new start has its own row, disjoint from the tail.
lemma gap_le (w : List Crossing) (g : ℕ) :
    countGap g w ≤ ∑ f : Fin w.length, ∑ l : Fin w.length,
        if Triangle w g f l then 1 else (0 : ℕ) := by
  induction w with
  | nil => simp [countGap]
  | cons c w ih =>
    rw [countGap, add_comm]
    change _ ≤ ∑ f : Fin (w.length + 1), ∑ l : Fin (w.length + 1),
      if Triangle (c :: w) g f l then 1 else (0 : ℕ)
    rw [Fin.sum_univ_succ]
    apply Nat.add_le_add
    · split
      next h =>
        obtain ⟨l, hl⟩ := startsHere h
        have hh := Finset.single_le_sum (f := fun k => if Triangle (c :: w) g 0 k then 1 else (0 : ℕ))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
        rw [if_pos hl] at hh
        exact hh
      next => exact Nat.zero_le _
    · refine ih.trans (Finset.sum_le_sum fun f _ => ?_)
      rw [Fin.sum_univ_succ (n := w.length)]
      refine le_add_left (Finset.sum_le_sum fun l _ => ?_)
      by_cases ht : Triangle w g f l
      · simp [ht, shift c ht]
      · simp [ht]

lemma total_eq (w : List Crossing) (n : ℕ) :
    total w n = ∑ g : Fin n, countGap g.val w := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, Fin.sum_univ_castSucc]
    rfl

lemma lower (w : List Crossing) : total w 27 ≤ triangleCount 28 w := by
  let P := fun t : Fin 27 × Fin w.length × Fin w.length =>
    Triangle w t.1.val t.2.1 t.2.2
  let F := Finset.univ.filter P
  have hc : triangleCount 28 w = F.card := by
    rw [← Set.ncard_coe_finset F]
    apply congrArg Set.ncard
    ext t
    simp [F, P]
  rw [hc, total_eq, show F = Finset.univ.filter P from rfl, Finset.card_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [Fintype.sum_prod_type]
  exact gap_le w g.val

-- Zero-based slot and block width in sweep order
set_option maxRecDepth 4096 in
def example28 : List Crossing :=
  [⟨26,2⟩, ⟨21,2⟩, ⟨23,2⟩, ⟨22,2⟩, ⟨21,2⟩, ⟨20,2⟩, ⟨23,2⟩, ⟨24,2⟩, ⟨25,2⟩, ⟨23,3⟩,
    ⟨21,3⟩, ⟨20,2⟩, ⟨19,2⟩, ⟨18,2⟩, ⟨17,2⟩, ⟨16,2⟩, ⟨15,2⟩, ⟨14,2⟩, ⟨9,2⟩, ⟨11,2⟩,
    ⟨10,2⟩, ⟨9,2⟩, ⟨8,2⟩, ⟨11,2⟩, ⟨12,2⟩, ⟨13,2⟩, ⟨11,3⟩, ⟨9,3⟩, ⟨8,2⟩, ⟨7,2⟩,
    ⟨6,2⟩, ⟨1,2⟩, ⟨3,2⟩, ⟨2,2⟩, ⟨1,2⟩, ⟨0,2⟩, ⟨3,2⟩, ⟨4,2⟩, ⟨5,2⟩, ⟨3,3⟩,
    ⟨1,3⟩, ⟨0,2⟩, ⟨6,2⟩, ⟨8,2⟩, ⟨14,2⟩, ⟨16,2⟩, ⟨18,2⟩, ⟨20,2⟩, ⟨26,2⟩, ⟨3,2⟩,
    ⟨2,2⟩, ⟨4,2⟩, ⟨11,2⟩, ⟨10,2⟩, ⟨12,2⟩, ⟨23,2⟩, ⟨22,2⟩, ⟨24,2⟩, ⟨19,2⟩, ⟨18,2⟩,
    ⟨20,2⟩, ⟨21,2⟩, ⟨20,2⟩, ⟨22,2⟩, ⟨17,2⟩, ⟨16,2⟩, ⟨18,2⟩, ⟨15,2⟩, ⟨14,2⟩, ⟨16,2⟩,
    ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨7,2⟩, ⟨6,2⟩, ⟨8,2⟩, ⟨9,2⟩, ⟨8,2⟩, ⟨10,2⟩, ⟨11,2⟩,
    ⟨10,2⟩, ⟨12,2⟩, ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨15,2⟩, ⟨14,2⟩, ⟨16,2⟩, ⟨17,2⟩, ⟨16,2⟩,
    ⟨18,2⟩, ⟨19,2⟩, ⟨18,2⟩, ⟨20,2⟩, ⟨21,2⟩, ⟨20,2⟩, ⟨22,2⟩, ⟨23,2⟩, ⟨22,2⟩, ⟨24,2⟩,
    ⟨25,2⟩, ⟨24,2⟩, ⟨26,2⟩, ⟨23,2⟩, ⟨22,2⟩, ⟨24,2⟩, ⟨17,2⟩, ⟨16,2⟩, ⟨18,2⟩, ⟨19,2⟩,
    ⟨18,2⟩, ⟨20,2⟩, ⟨21,2⟩, ⟨20,2⟩, ⟨22,2⟩, ⟨19,2⟩, ⟨18,2⟩, ⟨20,2⟩, ⟨15,2⟩, ⟨14,2⟩,
    ⟨16,2⟩, ⟨17,2⟩, ⟨16,2⟩, ⟨18,2⟩, ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨15,2⟩, ⟨14,2⟩, ⟨16,2⟩,
    ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨9,2⟩, ⟨8,2⟩, ⟨10,2⟩, ⟨11,2⟩, ⟨10,2⟩, ⟨12,2⟩, ⟨5,2⟩,
    ⟨4,2⟩, ⟨6,2⟩, ⟨7,2⟩, ⟨6,2⟩, ⟨8,2⟩, ⟨9,2⟩, ⟨8,2⟩, ⟨10,2⟩, ⟨11,2⟩, ⟨10,2⟩,
    ⟨12,2⟩, ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨15,2⟩, ⟨14,2⟩, ⟨16,2⟩, ⟨17,2⟩, ⟨16,2⟩, ⟨18,2⟩,
    ⟨19,2⟩, ⟨18,2⟩, ⟨20,2⟩, ⟨21,2⟩, ⟨20,2⟩, ⟨22,2⟩, ⟨23,2⟩, ⟨22,2⟩, ⟨24,2⟩, ⟨25,2⟩,
    ⟨24,2⟩, ⟨26,2⟩, ⟨5,2⟩, ⟨4,2⟩, ⟨6,2⟩, ⟨7,2⟩, ⟨6,2⟩, ⟨8,2⟩, ⟨9,2⟩, ⟨8,2⟩,
    ⟨10,2⟩, ⟨11,2⟩, ⟨10,2⟩, ⟨12,2⟩, ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨15,2⟩, ⟨14,2⟩, ⟨16,2⟩,
    ⟨17,2⟩, ⟨16,2⟩, ⟨18,2⟩, ⟨19,2⟩, ⟨18,2⟩, ⟨20,2⟩, ⟨21,2⟩, ⟨20,2⟩, ⟨22,2⟩, ⟨23,2⟩,
    ⟨22,2⟩, ⟨24,2⟩, ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨11,2⟩, ⟨10,2⟩, ⟨12,2⟩, ⟨3,2⟩, ⟨2,2⟩,
    ⟨4,2⟩, ⟨5,2⟩, ⟨4,2⟩, ⟨6,2⟩, ⟨7,2⟩, ⟨6,2⟩, ⟨8,2⟩, ⟨9,2⟩, ⟨8,2⟩, ⟨10,2⟩,
    ⟨11,2⟩, ⟨10,2⟩, ⟨12,2⟩, ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨15,2⟩, ⟨14,2⟩, ⟨16,2⟩, ⟨17,2⟩,
    ⟨16,2⟩, ⟨18,2⟩, ⟨19,2⟩, ⟨18,2⟩, ⟨20,2⟩, ⟨21,2⟩, ⟨20,2⟩, ⟨22,2⟩, ⟨23,2⟩, ⟨22,2⟩,
    ⟨24,2⟩, ⟨15,2⟩, ⟨14,2⟩, ⟨16,2⟩, ⟨17,2⟩, ⟨16,2⟩, ⟨18,2⟩, ⟨19,2⟩, ⟨18,2⟩, ⟨20,2⟩,
    ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨3,2⟩, ⟨2,2⟩, ⟨4,2⟩, ⟨5,2⟩, ⟨4,2⟩, ⟨6,2⟩, ⟨7,2⟩,
    ⟨6,2⟩, ⟨8,2⟩, ⟨9,2⟩, ⟨8,2⟩, ⟨10,2⟩, ⟨11,2⟩, ⟨10,2⟩, ⟨12,2⟩, ⟨13,2⟩, ⟨12,2⟩,
    ⟨14,2⟩, ⟨15,2⟩, ⟨14,2⟩, ⟨16,2⟩, ⟨17,2⟩, ⟨16,2⟩, ⟨18,2⟩, ⟨19,2⟩, ⟨18,2⟩, ⟨20,2⟩,
    ⟨21,2⟩, ⟨20,2⟩, ⟨22,2⟩, ⟨1,2⟩, ⟨2,2⟩, ⟨3,2⟩, ⟨2,2⟩, ⟨4,2⟩, ⟨5,2⟩, ⟨4,2⟩,
    ⟨6,2⟩, ⟨7,2⟩, ⟨6,2⟩, ⟨8,2⟩, ⟨9,2⟩, ⟨8,2⟩, ⟨10,2⟩, ⟨11,2⟩, ⟨10,2⟩, ⟨12,2⟩,
    ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨15,2⟩, ⟨14,2⟩, ⟨16,2⟩, ⟨17,2⟩, ⟨16,2⟩, ⟨18,2⟩, ⟨19,2⟩,
    ⟨18,2⟩, ⟨20,2⟩, ⟨21,2⟩, ⟨20,2⟩, ⟨22,2⟩, ⟨7,2⟩, ⟨6,2⟩, ⟨8,2⟩, ⟨9,2⟩, ⟨8,2⟩,
    ⟨10,2⟩, ⟨11,2⟩, ⟨10,2⟩, ⟨12,2⟩, ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨15,2⟩, ⟨14,2⟩, ⟨16,2⟩,
    ⟨17,2⟩, ⟨16,2⟩, ⟨18,2⟩, ⟨19,2⟩, ⟨18,2⟩, ⟨20,2⟩, ⟨15,2⟩, ⟨14,2⟩, ⟨16,2⟩, ⟨9,2⟩,
    ⟨8,2⟩, ⟨10,2⟩, ⟨11,2⟩, ⟨10,2⟩, ⟨12,2⟩, ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨5,2⟩, ⟨4,2⟩,
    ⟨6,2⟩, ⟨7,2⟩, ⟨6,2⟩, ⟨8,2⟩, ⟨9,2⟩, ⟨8,2⟩, ⟨10,2⟩, ⟨11,2⟩, ⟨10,2⟩, ⟨12,2⟩,
    ⟨13,2⟩, ⟨12,2⟩, ⟨14,2⟩, ⟨7,2⟩, ⟨6,2⟩, ⟨8,2⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem completeCheck : run (List.range 28) example28 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem countCheck : total example28 27 = 239 := by decide +kernel

end Kobon28

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_03096.main) := by
  intro bound
  have hc : Complete 28 Kobon28.example28 :=
    Kobon28.run_ok _ _ Kobon28.completeCheck
  have h := (Kobon28.lower _).trans (bound 28 Kobon28.example28 ⟨14, rfl⟩ hc)
  rw [Kobon28.countCheck] at h
  exact (by decide : ¬ (239 ≤ 28 * (28 - 2) / 3 - 28 / 6)) h
