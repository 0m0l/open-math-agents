import OMAStatements.S_mo_455347
import Mathlib

namespace OMA

open OMA.S_mo_455347

theorem pw_crosscut_iff {n : ℕ} (b : Board n) (i j : ℕ) : Crosscut b i j ↔
    (cell b i j = some Stone.black ∧ cell b (i+1) (j+1) = some Stone.black ∧
      cell b i (j+1) = some Stone.white ∧ cell b (i+1) j = some Stone.white) ∨
    (cell b i j = some Stone.white ∧ cell b (i+1) (j+1) = some Stone.white ∧
      cell b i (j+1) = some Stone.black ∧ cell b (i+1) j = some Stone.black) := by
  constructor
  · rintro ⟨s, h⟩
    cases s
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨Stone.black, h⟩
    · exact ⟨Stone.white, h⟩

instance pwDecCrosscut {n : ℕ} (b : Board n) (i j : ℕ) : Decidable (Crosscut b i j) :=
  decidable_of_iff _ (pw_crosscut_iff b i j).symm

instance pwDecInArea (i j r c : ℕ) : Decidable (InArea i j r c) :=
  inferInstanceAs (Decidable ((r = i ∨ r = i + 1) ∧ (c = j ∨ c = j + 1)))

theorem pw_inCrosscut_iff {n : ℕ} (b : Board n) (r c : ℕ) : InCrosscut b r c ↔
    ∃ i < r + 1, ∃ j < c + 1, InArea i j r c ∧ Crosscut b i j := by
  constructor
  · rintro ⟨i, j, ha, hc⟩
    have h1 := ha.1
    have h2 := ha.2
    exact ⟨i, by omega, j, by omega, ha, hc⟩
  · rintro ⟨i, -, j, -, ha, hc⟩
    exact ⟨i, j, ha, hc⟩

instance pwDecInCrosscut {n : ℕ} (b : Board n) (r c : ℕ) : Decidable (InCrosscut b r c) :=
  decidable_of_iff _ (pw_inCrosscut_iff b r c).symm

theorem pw_share_iff {n : ℕ} (b : Board n) (r c r' c' : ℕ) : ShareCrosscut b r c r' c' ↔
    ∃ i < r + 1, ∃ j < c + 1, InArea i j r c ∧ InArea i j r' c' ∧ Crosscut b i j := by
  constructor
  · rintro ⟨i, j, ha, hb, hc⟩
    have h1 := ha.1
    have h2 := ha.2
    exact ⟨i, by omega, j, by omega, ha, hb, hc⟩
  · rintro ⟨i, -, j, -, ha, hb, hc⟩
    exact ⟨i, j, ha, hb, hc⟩

instance pwDecShare {n : ℕ} (b : Board n) (r c r' c' : ℕ) :
    Decidable (ShareCrosscut b r c r' c') :=
  decidable_of_iff _ (pw_share_iff b r c r' c').symm

instance pwDecAdjacent (r c r' c' : ℕ) : Decidable (Adjacent r c r' c') :=
  inferInstanceAs (Decidable ((r = r' ∧ (c + 1 = c' ∨ c' + 1 = c)) ∨
    (c = c' ∧ (r + 1 = r' ∨ r' + 1 = r))))

instance pwDecCaptured {n : ℕ} (b : Board n) (s : Stone) (r c : ℕ) (i j : Fin n) :
    Decidable (Captured b s r c i j) :=
  inferInstanceAs (Decidable (b i j = some s ∧ ¬ (i.val = r ∧ j.val = c) ∧
    ShareCrosscut b i.val j.val r c))

instance pwDecLegal {n : ℕ} (late : Bool) (P : Pos n) :
    (m : Move) → (b' : Board n) → Decidable (Legal late P m b')
  | .place r c, b' => inferInstanceAs (Decidable (r < n ∧ c < n ∧ cell P.board r c = none ∧
      (∀ i j, b' i j = setCell P.board r c (some P.toMove) i j) ∧ ¬ InCrosscut b' r c))
  | .push r c r' c', b' => inferInstanceAs (Decidable (r < n ∧ c < n ∧ r' < n ∧ c' < n ∧
      Adjacent r c r' c' ∧
      cell P.board r c = some P.toMove.other ∧ cell P.board r' c' = none ∧
      (∀ i j, (Captured (pushed P r c r' c') P.toMove.other r' c' i j → b' i j = none) ∧
        (¬ Captured (pushed P r c r' c') P.toMove.other r' c' i j →
          b' i j = pushed P r c r' c' i j)) ∧
      ¬ InCrosscut (if late then b' else pushed P r c r' c') r c))

instance pwDecEdge1 : (s : Stone) → (r c : ℕ) → Decidable (Edge1 s r c)
  | .black, r, _ => inferInstanceAs (Decidable (r = 0))
  | .white, _, c => inferInstanceAs (Decidable (c = 0))

instance pwDecEdge2 (n : ℕ) : (s : Stone) → (r c : ℕ) → Decidable (Edge2 n s r c)
  | .black, r, _ => inferInstanceAs (Decidable (r + 1 = n))
  | .white, _, c => inferInstanceAs (Decidable (c + 1 = n))

theorem pw_cell_lt {n : ℕ} {b : Board n} {r c : ℕ} {s : Stone} (h : cell b r c = some s) :
    r < n ∧ c < n := by
  unfold cell at h
  split_ifs at h with h1
  exact h1

def pwC1 {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) (r c : ℕ) : Prop :=
  cell b r c = some s → Edge1 s r c → (r, c) ∈ T

def pwC2 {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) (r c r' c' : ℕ) : Prop :=
  (r, c) ∈ T → cell b r c = some s → cell b r' c' = some s → Adjacent r c r' c' → (r', c') ∈ T

def pwC3 {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) (r c : ℕ) : Prop :=
  (r, c) ∈ T → cell b r c = some s → ¬ Edge2 n s r c

instance pwDecC1 {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) (r c : ℕ) :
    Decidable (pwC1 b s T r c) :=
  inferInstanceAs (Decidable (cell b r c = some s → Edge1 s r c → (r, c) ∈ T))

instance pwDecC2 {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) (r c r' c' : ℕ) :
    Decidable (pwC2 b s T r c r' c') :=
  inferInstanceAs (Decidable ((r, c) ∈ T → cell b r c = some s → cell b r' c' = some s →
    Adjacent r c r' c' → (r', c') ∈ T))

instance pwDecC3 {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) (r c : ℕ) :
    Decidable (pwC3 b s T r c) :=
  inferInstanceAs (Decidable ((r, c) ∈ T → cell b r c = some s → ¬ Edge2 n s r c))

def NoWinCert {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) : Prop :=
  (∀ r < n, ∀ c < n, pwC1 b s T r c) ∧
  (∀ r < n, ∀ c < n, ∀ r' < n, ∀ c' < n, pwC2 b s T r c r' c') ∧
  (∀ r < n, ∀ c < n, pwC3 b s T r c)

instance pwDecCert {n : ℕ} (b : Board n) (s : Stone) (T : List (ℕ × ℕ)) :
    Decidable (NoWinCert b s T) :=
  inferInstanceAs (Decidable ((∀ r < n, ∀ c < n, pwC1 b s T r c) ∧
    (∀ r < n, ∀ c < n, ∀ r' < n, ∀ c' < n, pwC2 b s T r c r' c') ∧
    (∀ r < n, ∀ c < n, pwC3 b s T r c)))

theorem pw_not_wins {n : ℕ} {b : Board n} {s : Stone} {T : List (ℕ × ℕ)}
    (h : NoWinCert b s T) : ¬ Wins b s := by
  obtain ⟨h1, h2, h3⟩ := h
  rintro ⟨x, y, hx, he1, hy, he2, hxy⟩
  have key : ∀ z, Relation.ReflTransGen (Link b s) x z → z ∈ T := by
    intro z hz
    induction hz with
    | refl => exact h1 _ (pw_cell_lt hx).1 _ (pw_cell_lt hx).2 hx he1
    | tail _ hl ih =>
      obtain ⟨ha, hb, hadj⟩ := hl
      exact h2 _ (pw_cell_lt ha).1 _ (pw_cell_lt ha).2 _ (pw_cell_lt hb).1 _
        (pw_cell_lt hb).2 ih ha hb hadj
  exact h3 _ (pw_cell_lt hy).1 _ (pw_cell_lt hy).2 (key y hxy) hy he2

theorem pw_step {late : Bool} {n : ℕ} (P Q : Pos n) (m : Move) (Tb Tw : List (ℕ × ℕ))
    (hq : Q.toMove = P.toMove.other)
    (h : NoWinCert P.board Stone.black Tb ∧ NoWinCert P.board Stone.white Tw ∧
      Legal late P m Q.board) :
    Step late P Q := by
  obtain ⟨b, t⟩ := Q
  simp only at hq
  subst hq
  exact Step.move P m b (fun hg => hg.elim (pw_not_wins h.1) (pw_not_wins h.2.1)) h.2.2

def pwAp {n : ℕ} (P : Pos n) : Move → Pos n
  | .place r c => ⟨setCell P.board r c (some P.toMove), P.toMove.other⟩
  | .push r c r' c' => ⟨fun i j => if Captured (pushed P r c r' c') P.toMove.other r' c' i j
      then none else pushed P r c r' c' i j, P.toMove.other⟩

def pwT {n : ℕ} (b : Board n) (s : Stone) : List (ℕ × ℕ) :=
  (fun T => (List.range n ×ˢ List.range n).filter fun p => decide (cell b p.1 p.2 = some s ∧
    (Edge1 s p.1 p.2 ∨ ∃ q ∈ T, Adjacent q.1 q.2 p.1 p.2)))^[n * n] []

def pwG {n : ℕ} (M : List Move) (k : ℕ) : Pos n := (M.take k).foldl pwAp (start n)

def pwOk {n : ℕ} (late : Bool) (P : Pos n) (m : Move) : Prop :=
  NoWinCert P.board Stone.black (pwT P.board Stone.black) ∧
    NoWinCert P.board Stone.white (pwT P.board Stone.white) ∧ Legal late P m (pwAp P m).board

instance {n : ℕ} : DecidableEq (Pos n) := fun P Q =>
  decidable_of_iff (P.board = Q.board ∧ P.toMove = Q.toMove) (by cases P; cases Q; simp)

instance {n : ℕ} (late : Bool) (P : Pos n) (m : Move) : Decidable (pwOk late P m) := by
  unfold pwOk; infer_instance

theorem pw_steps {late : Bool} {n : ℕ} (M : List Move) (a : ℕ)
    (e : (pwG M M.length : Pos n) = pwG M a)
    (h : ∀ k < M.length, pwOk late (pwG M k : Pos n) (M.getD k (.place 0 0))) :
    ∀ k < M.length, Step late (pwG M k : Pos n) (pwG M (if k + 1 = M.length then a else k + 1)) := by
  intro k hk
  have : pwG M (k + 1) = pwAp (pwG M k : Pos n) (M.getD k (.place 0 0)) := by
    simp only [pwG, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hk,
      List.getD_eq_getElem _ _ hk]
    rfl
  have key : Step late (pwG M k : Pos n) (pwAp (pwG M k : Pos n) (M.getD k (.place 0 0))) := by
    have hk' := h k hk
    generalize M.getD k (.place 0 0) = m at hk'
    cases m <;> exact pw_step _ _ _ _ _ rfl hk'
  split_ifs with h1
  · rw [← e, ← h1, this]; exact key
  · rw [this]; exact key

def pwMT : List Move := [.place 0 0, .place 0 2, .place 1 1, .place 2 1, .place 1 2, .place 2 2, .place 2 0, .push 1 1 0 1, .push 1 1 1 0, .push 1 1 1 2, .push 1 1 2 1]

def pwTL : ℕ → Pos 3 := pwG pwMT

theorem pwT_steps : ∀ k < 11, Step true (pwTL k) (pwTL (if k + 1 = 11 then 7 else k + 1)) :=
  pw_steps (late := true) (n := 3) pwMT 7 (by decide +kernel) (by decide +kernel)

def pwTg (k : ℕ) : ℕ := if k < 11 then k else 7 + (k - 7) % 4

theorem pwT_reading : ∃ n : ℕ, 0 < n ∧ ∃ f : ℕ → Pos n, f 0 = start n ∧
    (∀ k, Step true (f k) (f (k + 1))) ∧
    ∃ p N : ℕ, 0 < p ∧ ∀ k, N ≤ k → f (k + p) = f k := by
  refine ⟨3, by norm_num, fun k => pwTL (pwTg k), rfl, ?_, 4, 7, by norm_num, ?_⟩
  · intro k
    have h1 : pwTg k < 11 := by unfold pwTg; split_ifs <;> omega
    have h2 : pwTg (k + 1) = (if pwTg k + 1 = 11 then 7 else pwTg k + 1) := by
      unfold pwTg; split_ifs <;> omega
    simp only
    rw [h2]
    exact pwT_steps _ h1
  · intro k hk
    have : pwTg (k + 4) = pwTg k := by unfold pwTg; split_ifs <;> omega
    simp only [this]

def pwMF : List Move := [.place 0 0, .push 0 0 1 0, .push 0 0 0 1, .push 1 0 2 0, .push 0 1 1 1, .push 0 1 0 2, .place 0 3, .push 0 2 1 2, .place 0 4, .push 0 3 1 3, .place 1 4, .push 1 2 2 2, .place 2 1, .push 2 0 3 0, .place 4 1, .place 2 4, .push 2 4 2 3, .place 3 2, .place 1 2, .place 3 4, .place 4 3, .push 4 3 3 3, .push 3 4 4 4, .push 4 1 4 2, .push 3 2 2 2, .push 1 2 1 1, .push 4 1 3 1, .push 3 2 2 2, .push 1 0 2 0, .push 3 4 3 3, .push 2 3 2 4, .push 3 0 4 0, .push 0 3 1 3, .push 4 1 4 2, .push 3 4 2 4, .push 2 1 3 1, .push 4 1 4 0, .push 2 3 2 2, .push 3 2 4 2, .push 1 4 1 3, .push 2 1 3 1, .place 0 0, .push 4 3 4 2, .push 3 2 2 2, .push 1 2 1 1, .push 4 3 3 3, .push 3 0 2 0, .push 2 1 2 2, .push 2 3 1 3, .push 3 0 3 1, .push 0 1 0 2, .push 1 2 2 2, .push 3 2 3 3, .push 0 1 1 1, .push 1 4 2 4, .push 2 3 2 2, .push 2 1 3 1, .push 1 4 1 3]

def pwFL : ℕ → Pos 5 := pwG pwMF

theorem pwF_steps : ∀ k < 58, Step false (pwFL k) (pwFL (if k + 1 = 58 then 42 else k + 1)) :=
  pw_steps (late := false) (n := 5) pwMF 42 (by decide +kernel) (by decide +kernel)
def pwFg (k : ℕ) : ℕ := if k < 58 then k else 42 + (k - 42) % 16

theorem pwF_reading : ∃ n : ℕ, 0 < n ∧ ∃ f : ℕ → Pos n, f 0 = start n ∧
    (∀ k, Step false (f k) (f (k + 1))) ∧
    ∃ p N : ℕ, 0 < p ∧ ∀ k, N ≤ k → f (k + p) = f k := by
  refine ⟨5, by norm_num, fun k => pwFL (pwFg k), rfl, ?_, 16, 42, by norm_num, ?_⟩
  · intro k
    have h1 : pwFg k < 58 := by unfold pwFg; split_ifs <;> omega
    have h2 : pwFg (k + 1) = (if pwFg k + 1 = 58 then 42 else pwFg k + 1) := by
      unfold pwFg; split_ifs <;> omega
    simp only
    rw [h2]
    exact pwF_steps _ h1
  · intro k hk
    have : pwFg (k + 16) = pwFg k := by unfold pwFg; split_ifs <;> omega
    simp only [this]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_455347.main := by
  intro late
  cases late
  · exact OMA.pwF_reading
  · exact OMA.pwT_reading
