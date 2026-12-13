import OMAReductions.R_oeis_a399659_R1

/-!
Proof of OMA.R_oeis_a399659_R1.H1: for s near 0, the generating function of
4321- and 4231-avoiding involutions evaluated at x = s / (1 + s^2) converges to
the limit of the explicit continued fraction C N s.
-/

namespace OMA_A399659_H1

open Filter
open scoped Topology BigOperators

-- ============================================================================
-- Part A: Bijection between 4321,4231-avoiding involutions and automaton walks
-- ============================================================================

inductive Step where
  | U : Step
  | D : Step
  | H : Step
  deriving DecidableEq

instance : Fintype Step where
  elems := {Step.U, Step.D, Step.H}
  complete x := by cases x <;> simp

def trans (st : ℕ × ℕ) (s : Step) : Option (ℕ × ℕ) :=
  match s with
  | Step.U => some (st.1 + 1, st.2)
  | Step.D => if st.1 = 0 then none else some (st.1 - 1, st.2 - 1)
  | Step.H => if st.2 = 0 then some (st.1, st.1) else none

def runWalk : ∀ {n : ℕ}, (Fin n → Step) → Option (ℕ × ℕ)
  | 0, _ => some (0, 0)
  | n + 1, w => (runWalk (fun i : Fin n => w i.castSucc)).bind (fun st => trans st (w (Fin.last n)))

def p : ℕ → ℕ → ℕ → ℕ
  | 0, h, r => if h = 0 ∧ r = 0 then 1 else 0
  | n + 1, h, r =>
      (if 0 < h then p n (h - 1) r else 0) +
      (if r = 0 then p n (h + 1) 0 + p n (h + 1) 1 else p n (h + 1) (r + 1)) +
      (if r = h then p n h 0 else 0)

lemma p_eq_zero_of_lt {n h r : ℕ} (hgt : h < r) : p n h r = 0 := by
  induction n generalizing h r with
  | zero =>
      simp only [p]
      split_ifs with h0
      · omega
      · rfl
  | succ n ih =>
      simp only [p]
      have h1 : (if 0 < h then p n (h - 1) r else 0) = 0 := by
        split_ifs with hp
        · exact ih (by omega)
        · rfl
      have h2 : (if r = 0 then p n (h + 1) 0 + p n (h + 1) 1 else p n (h + 1) (r + 1)) = 0 := by
        split_ifs with hr
        · omega
        · exact ih (by omega)
      have h3 : (if r = h then p n h 0 else 0) = 0 := by
        split_ifs with heq
        · omega
        · rfl
      omega

lemma p_eq_zero_of_gt_n {n h r : ℕ} (hgt : n < h) : p n h r = 0 := by
  induction n generalizing h r with
  | zero =>
      simp only [p]
      split_ifs with h0
      · omega
      · rfl
  | succ n ih =>
      simp only [p]
      have h1 : (if 0 < h then p n (h - 1) r else 0) = 0 := by
        split_ifs with hp
        · exact ih (by omega)
        · rfl
      have h2 : (if r = 0 then p n (h + 1) 0 + p n (h + 1) 1 else p n (h + 1) (r + 1)) = 0 := by
        split_ifs with hr
        · rw [ih (by omega), ih (by omega)]
        · exact ih (by omega)
      have h3 : (if r = h then p n h 0 else 0) = 0 := by
        split_ifs with heq
        · exact ih (by omega)
        · rfl
      omega

lemma runWalk_le {n : ℕ} {w : Fin n → Step} {h r : ℕ}
    (hw : runWalk w = some (h, r)) : r ≤ h ∧ h ≤ n := by
  induction n generalizing h r with
  | zero =>
      simp only [runWalk, Option.some.injEq, Prod.mk.injEq] at hw
      omega
  | succ n ih =>
      simp only [runWalk, Option.bind_eq_some_iff] at hw
      rcases hw with ⟨⟨h', r'⟩, hprev, hstep⟩
      obtain ⟨hle, hbn⟩ := ih hprev
      cases hlast : w (Fin.last n)
      · rw [hlast] at hstep; simp only [trans, Option.some.injEq, Prod.mk.injEq] at hstep; omega
      · rw [hlast] at hstep; simp only [trans] at hstep
        by_cases hz : h' = 0
        · simp [hz] at hstep
        · simp [hz] at hstep; omega
      · rw [hlast] at hstep; simp only [trans] at hstep
        by_cases hz : r' = 0
        · simp [hz] at hstep; omega
        · simp [hz] at hstep

abbrev ValidWalkTo (n h r : ℕ) := {w : Fin n → Step // runWalk w = some (h, r)}

lemma card_validWalkTo (n h r : ℕ) : Fintype.card (ValidWalkTo n h r) = p n h r := by
  induction n generalizing h r with
  | zero =>
      simp only [p]
      split_ifs with h0
      · rcases h0 with ⟨rfl, rfl⟩
        have : Unique (ValidWalkTo 0 0 0) :=
          { default := ⟨Fin.elim0, rfl⟩
            uniq := fun ⟨w, _⟩ => Subtype.ext (funext fun i => i.elim0) }
        exact Fintype.card_unique
      · have : IsEmpty (ValidWalkTo 0 h r) :=
          ⟨fun ⟨_, hw⟩ => h0 (by simp [runWalk, eq_comm] at hw; exact hw)⟩
        exact Fintype.card_eq_zero
  | succ n ih =>
      have hcard_split :
          Fintype.card (ValidWalkTo (n + 1) h r) =
          Fintype.card {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.U} +
          Fintype.card {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.D} +
          Fintype.card {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.H} := by
        let e : ValidWalkTo (n + 1) h r ≃
            ({w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.U} ⊕
             {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.D}) ⊕
            {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.H} :=
          { toFun := fun w =>
              if hU : w.1 (Fin.last n) = Step.U then Sum.inl (Sum.inl ⟨w, hU⟩)
              else if hD : w.1 (Fin.last n) = Step.D then Sum.inl (Sum.inr ⟨w, hD⟩)
              else Sum.inr ⟨w, by cases hs : w.1 (Fin.last n) <;> simp_all⟩
            invFun := fun s =>
              match s with
              | Sum.inl (Sum.inl x) => x.1
              | Sum.inl (Sum.inr x) => x.1
              | Sum.inr x => x.1
            left_inv := fun w => by
              dsimp only
              by_cases hU : w.1 (Fin.last n) = Step.U
              · simp [hU]
              · by_cases hD : w.1 (Fin.last n) = Step.D <;> simp [hU, hD]
            right_inv := fun s => by
              rcases s with (⟨w, hw⟩ | ⟨w, hw⟩) | ⟨w, hw⟩ <;> simp [hw] }
        rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum]
      rw [hcard_split, p]
      congr 1
      · congr 1
        · split_ifs with hp
          · rw [← ih (h - 1) r]
            refine Fintype.card_congr
              { toFun := fun ⟨⟨w, hw⟩, hlast⟩ => ⟨fun i => w i.castSucc, by
                  change w (Fin.last n) = Step.U at hlast
                  rw [runWalk, hlast] at hw
                  simp only [Option.bind_eq_some_iff, trans, Option.some.injEq, Prod.mk.injEq] at hw
                  rcases hw with ⟨⟨h', r'⟩, hprev, heq1, heq2⟩
                  rw [hprev]; congr 1; ext <;> dsimp only <;> omega⟩
                invFun := fun ⟨w', hw'⟩ => ⟨⟨Fin.snoc w' Step.U, by
                  rw [runWalk]
                  have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.U i.castSucc) = w' := by
                    funext i; simp
                  rw [h1, hw', Option.bind_some, Fin.snoc_last]
                  simp only [trans, Option.some.injEq, Prod.mk.injEq]
                  exact ⟨Nat.sub_add_cancel hp, trivial⟩⟩, by simp⟩
                left_inv := fun ⟨⟨w, hw⟩, hlast⟩ => by
                  change w (Fin.last n) = Step.U at hlast
                  apply Subtype.ext; apply Subtype.ext; funext i
                  dsimp only
                  refine Fin.lastCases ?_ ?_ i
                  · rw [Fin.snoc_last, hlast]
                  · intro j; simp
                right_inv := fun ⟨w', hw'⟩ => by
                  apply Subtype.ext; funext i; simp }
          · have : IsEmpty {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.U} :=
              ⟨fun ⟨⟨w, hw⟩, hlast⟩ => by
                change w (Fin.last n) = Step.U at hlast
                rw [runWalk, hlast] at hw
                simp only [Option.bind_eq_some_iff, trans, Option.some.injEq, Prod.mk.injEq] at hw
                rcases hw with ⟨⟨h', r'⟩, _, heq1, _⟩
                omega⟩
            exact Fintype.card_eq_zero
        · split_ifs with hr
          · subst hr
            rw [← ih (h + 1) 0, ← ih (h + 1) 1, ← Fintype.card_sum]
            refine Fintype.card_congr
              { toFun := fun ⟨⟨w, hw⟩, hlast⟩ =>
                  if hr0 : runWalk (fun i : Fin n => w i.castSucc) = some (h + 1, 0) then
                    Sum.inl ⟨fun i => w i.castSucc, hr0⟩
                  else
                    Sum.inr ⟨fun i => w i.castSucc, by
                      change w (Fin.last n) = Step.D at hlast
                      rw [runWalk, hlast] at hw
                      simp only [Option.bind_eq_some_iff, trans] at hw
                      rcases hw with ⟨⟨h', r'⟩, hprev, heq⟩
                      by_cases hz : h' = 0
                      · simp [hz] at heq
                      · simp [hz] at heq
                        have hr1 : r' = 1 := by
                          by_contra hne
                          have : r' = 0 := by omega
                          exact hr0 (by rw [hprev]; congr 1; ext <;> dsimp only <;> omega)
                        rw [hprev]; congr 1; ext <;> dsimp only <;> omega⟩
                invFun := fun s =>
                  match s with
                  | Sum.inl ⟨w', hw'⟩ => ⟨⟨Fin.snoc w' Step.D, by
                      rw [runWalk]
                      have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.D i.castSucc) = w' := by
                        funext i; simp
                      rw [h1, hw', Option.bind_some, Fin.snoc_last]; simp [trans]⟩, by simp⟩
                  | Sum.inr ⟨w', hw'⟩ => ⟨⟨Fin.snoc w' Step.D, by
                      rw [runWalk]
                      have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.D i.castSucc) = w' := by
                        funext i; simp
                      rw [h1, hw', Option.bind_some, Fin.snoc_last]; simp [trans]⟩, by simp⟩
                left_inv := fun ⟨⟨w, hw⟩, hlast⟩ => by
                  change w (Fin.last n) = Step.D at hlast
                  dsimp only
                  by_cases hr0 : runWalk (fun i : Fin n => w i.castSucc) = some (h + 1, 0)
                  · rw [dif_pos hr0]
                    apply Subtype.ext; apply Subtype.ext; funext i
                    dsimp only
                    refine Fin.lastCases ?_ ?_ i
                    · rw [Fin.snoc_last, hlast]
                    · intro j; simp
                  · rw [dif_neg hr0]
                    apply Subtype.ext; apply Subtype.ext; funext i
                    dsimp only
                    refine Fin.lastCases ?_ ?_ i
                    · rw [Fin.snoc_last, hlast]
                    · intro j; simp
                right_inv := fun s => by
                  rcases s with ⟨w', hw'⟩ | ⟨w', hw'⟩
                  · dsimp only
                    have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.D i.castSucc) = w' := by
                      funext i; simp
                    rw [dif_pos (by rw [h1]; exact hw')]
                    apply congrArg Sum.inl; apply Subtype.ext; exact h1
                  · dsimp only
                    have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.D i.castSucc) = w' := by
                      funext i; simp
                    have hne : ¬ runWalk (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.D i.castSucc) =
                        some (h + 1, 0) := by
                      rw [h1, hw']; simp
                    rw [dif_neg hne]
                    apply congrArg Sum.inr; apply Subtype.ext; exact h1 }
          · rw [← ih (h + 1) (r + 1)]
            refine Fintype.card_congr
              { toFun := fun ⟨⟨w, hw⟩, hlast⟩ => ⟨fun i => w i.castSucc, by
                  change w (Fin.last n) = Step.D at hlast
                  rw [runWalk, hlast] at hw
                  simp only [Option.bind_eq_some_iff, trans] at hw
                  rcases hw with ⟨⟨h', r'⟩, hprev, heq⟩
                  by_cases hz : h' = 0
                  · simp [hz] at heq
                  · simp [hz] at heq
                    rw [hprev]; congr 1; ext <;> dsimp only <;> omega⟩
                invFun := fun ⟨w', hw'⟩ => ⟨⟨Fin.snoc w' Step.D, by
                  rw [runWalk]
                  have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.D i.castSucc) = w' := by
                    funext i; simp
                  rw [h1, hw', Option.bind_some, Fin.snoc_last]; simp [trans]⟩, by simp⟩
                left_inv := fun ⟨⟨w, hw⟩, hlast⟩ => by
                  change w (Fin.last n) = Step.D at hlast
                  apply Subtype.ext; apply Subtype.ext; funext i
                  dsimp only
                  refine Fin.lastCases ?_ ?_ i
                  · rw [Fin.snoc_last, hlast]
                  · intro j; simp
                right_inv := fun ⟨w', hw'⟩ => by
                  apply Subtype.ext; funext i; simp }
      · split_ifs with heq
        · subst heq
          rw [← ih r 0]
          refine Fintype.card_congr
            { toFun := fun ⟨⟨w, hw⟩, hlast⟩ => ⟨fun i => w i.castSucc, by
                change w (Fin.last n) = Step.H at hlast
                rw [runWalk, hlast] at hw
                simp only [Option.bind_eq_some_iff, trans] at hw
                rcases hw with ⟨⟨h', r'⟩, hprev, heq⟩
                by_cases hz : r' = 0
                · simp [hz] at heq
                  rw [hprev]; congr 1; ext <;> dsimp only <;> omega
                · simp [hz] at heq⟩
              invFun := fun ⟨w', hw'⟩ => ⟨⟨Fin.snoc w' Step.H, by
                rw [runWalk]
                have h1 : (fun i : Fin n => Fin.snoc (α := fun _ => Step) w' Step.H i.castSucc) = w' := by
                  funext i; simp
                rw [h1, hw', Option.bind_some, Fin.snoc_last]; simp [trans]⟩, by simp⟩
              left_inv := fun ⟨⟨w, hw⟩, hlast⟩ => by
                change w (Fin.last n) = Step.H at hlast
                apply Subtype.ext; apply Subtype.ext; funext i
                dsimp only
                refine Fin.lastCases ?_ ?_ i
                · rw [Fin.snoc_last, hlast]
                · intro j; simp
              right_inv := fun ⟨w', hw'⟩ => by
                apply Subtype.ext; funext i; simp }
        · have : IsEmpty {w : ValidWalkTo (n + 1) h r // w.1 (Fin.last n) = Step.H} :=
            ⟨fun ⟨⟨w, hw⟩, hlast⟩ => by
              change w (Fin.last n) = Step.H at hlast
              rw [runWalk, hlast] at hw
              simp only [Option.bind_eq_some_iff, trans] at hw
              rcases hw with ⟨⟨h', r'⟩, _, hstep⟩
              by_cases hz : r' = 0
              · simp [hz] at hstep; omega
              · simp [hz] at hstep⟩
          exact Fintype.card_eq_zero

lemma sum_p_le_three_pow (n : ℕ) :
    ∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1), p n h r ≤ 3 ^ n := by
  have h1 : ∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1), p n h r =
      Fintype.card (Σ (h : Fin (n + 1)) (r : Fin (h.1 + 1)), ValidWalkTo n h.1 r.1) := by
    simp only [Fintype.card_sigma, card_validWalkTo]
    rw [← Fin.sum_univ_eq_sum_range]
    congr 1; funext h
    rw [← Fin.sum_univ_eq_sum_range]
  rw [h1]
  have hinj : Function.Injective
      (fun x : Σ (h : Fin (n + 1)) (r : Fin (h.1 + 1)), ValidWalkTo n h.1 r.1 => x.2.2.1) := by
    rintro ⟨⟨h1, _⟩, ⟨r1, _⟩, ⟨w1, hw1⟩⟩ ⟨⟨h2, _⟩, ⟨r2, _⟩, ⟨w2, hw2⟩⟩ heq
    dsimp only at heq
    subst heq
    rw [hw1] at hw2
    simp only [Option.some.injEq, Prod.mk.injEq] at hw2
    rcases hw2 with ⟨rfl, rfl⟩
    rfl
  calc Fintype.card (Σ (h : Fin (n + 1)) (r : Fin (h.1 + 1)), ValidWalkTo n h.1 r.1)
      ≤ Fintype.card (Fin n → Step) := Fintype.card_le_of_injective _ hinj
    _ = 3 ^ n := by
        rw [Fintype.card_fun, Fintype.card_fin]
        have : Fintype.card Step = 3 := by decide
        rw [this]

-- Prefix runner of a walk w : Fin n → Step up to k ≤ n
def runPrefix {n : ℕ} (w : Fin n → Step) : (k : ℕ) → k ≤ n → Option (ℕ × ℕ)
  | 0, _ => some (0, 0)
  | k + 1, hk =>
      (runPrefix w k (Nat.le_of_succ_le hk)).bind (fun st => trans st (w ⟨k, hk⟩))

lemma runPrefix_eq_runWalk {n : ℕ} (w : Fin n → Step) (k : ℕ) (hk : k ≤ n) :
    runPrefix w k hk = runWalk (fun i : Fin k => w ⟨i.1, lt_of_lt_of_le i.2 hk⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [runPrefix, runWalk]
      rw [ih (Nat.le_of_succ_le hk)]
      rfl

lemma runPrefix_n {n : ℕ} (w : Fin n → Step) :
    runPrefix w n le_rfl = runWalk w := by
  rw [runPrefix_eq_runWalk]

-- Count of a given step among indices < k
def stepCount {n : ℕ} (w : Fin n → Step) (s : Step) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.1 < k ∧ w i = s)).card

lemma stepCount_zero {n : ℕ} (w : Fin n → Step) (s : Step) : stepCount w s 0 = 0 := by
  simp [stepCount]

lemma stepCount_succ {n : ℕ} (w : Fin n → Step) (s : Step) (k : ℕ) (hk : k < n) :
    stepCount w s (k + 1) = stepCount w s k + if w ⟨k, hk⟩ = s then 1 else 0 := by
  unfold stepCount
  have hdisj :
      Finset.univ.filter (fun i : Fin n => i.1 < k + 1 ∧ w i = s) =
      Finset.univ.filter (fun i : Fin n => i.1 < k ∧ w i = s) ∪
      Finset.univ.filter (fun i : Fin n => i.1 = k ∧ w i = s) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, hws⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · exact Or.inl ⟨hlt, hws⟩
      · exact Or.inr ⟨heq, hws⟩
    · rintro (⟨hlt, hws⟩ | ⟨heq, hws⟩)
      · exact ⟨Nat.lt_succ_of_lt hlt, hws⟩
      · exact ⟨by omega, hws⟩
  rw [hdisj, Finset.card_union_of_disjoint]
  · congr 1
    split_ifs with hwk
    · have : Finset.univ.filter (fun i : Fin n => i.1 = k ∧ w i = s) = {⟨k, hk⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        constructor
        · rintro ⟨hi, _⟩; exact hi
        · rintro rfl; exact ⟨rfl, hwk⟩
      rw [this, Finset.card_singleton]
    · have : Finset.univ.filter (fun i : Fin n => i.1 = k ∧ w i = s) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hi hws
        have : i = ⟨k, hk⟩ := Fin.ext hi
        exact hwk (this ▸ hws)
      rw [this, Finset.card_empty]
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega

-- Characterization of runWalk = some (0, 0) in terms of stepCount
lemma runPrefix_some_of_le {n : ℕ} {w : Fin n → Step} {h0 r0 : ℕ}
    (hw : runWalk w = some (h0, r0)) (k : ℕ) (hk : k ≤ n) :
    ∃ h r, runPrefix w k hk = some (h, r) := by
  rw [← runPrefix_n] at hw
  have hstep : ∀ m (hm : m ≤ n), k ≤ m → (∃ h r, runPrefix w m hm = some (h, r)) →
      ∃ h r, runPrefix w k hk = some (h, r) := by
    intro m
    induction m with
    | zero =>
        intro hm hkm hex
        have : k = 0 := Nat.eq_zero_of_le_zero hkm
        subst this; exact hex
    | succ m ih =>
        intro hm hkm hex
        rcases eq_or_lt_of_le hkm with rfl | hlt
        · exact hex
        · rcases hex with ⟨h, r, hEq⟩
          simp only [runPrefix, Option.bind_eq_some_iff] at hEq
          rcases hEq with ⟨⟨h', r'⟩, hprev, _⟩
          exact ih (Nat.le_of_succ_le hm) (Nat.le_of_lt_succ hlt) ⟨h', r', hprev⟩
  exact hstep n le_rfl hk ⟨h0, r0, hw⟩

lemma runPrefix_height {n : ℕ} {w : Fin n → Step} {k h r : ℕ} (hk : k ≤ n)
    (hrun : runPrefix w k hk = some (h, r)) :
    stepCount w Step.D k ≤ stepCount w Step.U k ∧
    h = stepCount w Step.U k - stepCount w Step.D k := by
  induction k generalizing h r with
  | zero =>
      simp only [runPrefix, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      simp [stepCount_zero]
  | succ k ih =>
      simp only [runPrefix, Option.bind_eq_some_iff] at hrun
      rcases hrun with ⟨⟨h', r'⟩, hprev, htr⟩
      obtain ⟨hle, hh'⟩ := ih (Nat.le_of_succ_le hk) hprev
      have hU := stepCount_succ w Step.U k hk
      have hD := stepCount_succ w Step.D k hk
      cases hwk : w ⟨k, hk⟩
      · rw [hwk] at htr hU hD
        simp only [trans, Option.some.injEq, Prod.mk.injEq] at htr
        simp only [reduceCtorEq, ↓reduceIte] at hU hD
        omega
      · rw [hwk] at htr hU hD; simp only [trans] at htr
        simp only [reduceCtorEq, ↓reduceIte] at hU hD
        by_cases hz : h' = 0
        · simp [hz] at htr
        · simp [hz] at htr; omega
      · rw [hwk] at htr hU hD; simp only [trans] at htr
        simp only [reduceCtorEq, ↓reduceIte] at hU hD
        by_cases hz : r' = 0
        · simp [hz] at htr; omega
        · simp [hz] at htr

lemma runPrefix_r_lower_bound {n : ℕ} {w : Fin n → Step} {j k : ℕ}
    (hj : j < n) (hk : k ≤ n) (hjk : j < k) (hwj : w ⟨j, hj⟩ = Step.H)
    {hj_val rj_val hk_val rk_val : ℕ}
    (hrj : runPrefix w j (Nat.le_of_lt hj) = some (hj_val, rj_val))
    (hrk : runPrefix w k hk = some (hk_val, rk_val))
    (hnoH : ∀ m (hm : m < n), j < m → m < k → w ⟨m, hm⟩ ≠ Step.H) :
    hj_val ≤ rk_val + (stepCount w Step.D k - stepCount w Step.D j) := by
  induction k generalizing hk_val rk_val with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjk) with heq | hlt
      · have hjm : m = j := Nat.succ.inj heq.symm
        subst hjm
        simp only [runPrefix, hrj, Option.bind_some, hwj, trans] at hrk
        by_cases hz : rj_val = 0
        · simp [hz] at hrk
          have hD := stepCount_succ w Step.D m hj
          rw [hwj] at hD
          simp only [reduceCtorEq, ↓reduceIte] at hD
          omega
        · simp [hz] at hrk
      · -- j < m
        have hjm : j < m := Nat.lt_of_succ_lt_succ hlt
        simp only [runPrefix, Option.bind_eq_some_iff] at hrk
        rcases hrk with ⟨⟨hm_val, rm_val⟩, hrm, htr⟩
        have hih := ih (Nat.le_of_succ_le hk) hjm hrm
          (fun t ht hjt htm => hnoH t ht hjt (Nat.lt_succ_of_lt htm))
        have hnotH : w ⟨m, hk⟩ ≠ Step.H := hnoH m hk hjm (Nat.lt_succ_self m)
        have hD := stepCount_succ w Step.D m hk
        have hDmono : stepCount w Step.D j ≤ stepCount w Step.D m := by
          unfold stepCount
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨lt_trans hi.1 hjm, hi.2⟩
        cases hwm : w ⟨m, hk⟩
        · rw [hwm] at htr hD
          simp only [trans, Option.some.injEq, Prod.mk.injEq] at htr
          simp only [reduceCtorEq, ↓reduceIte] at hD
          omega
        · rw [hwm] at htr hD
          simp only [trans] at htr
          simp only [↓reduceIte] at hD
          by_cases hz : hm_val = 0
          · simp [hz] at htr
          · simp [hz] at htr; omega
        · exact absurd hwm hnotH

-- Converse: if height >= 0 at all prefixes and between any two H steps there are >= h(j) D steps,
-- then runPrefix succeeds at every k with exact r value
lemma runPrefix_of_conditions {n : ℕ} (w : Fin n → Step)
    (hnonneg : ∀ k ≤ n, stepCount w Step.D k ≤ stepCount w Step.U k)
    (hHcond : ∀ j k (hj : j < n) (hk : k < n), j < k →
      w ⟨j, hj⟩ = Step.H → w ⟨k, hk⟩ = Step.H →
      stepCount w Step.U j - stepCount w Step.D j ≤ stepCount w Step.D k - stepCount w Step.D j) :
    ∀ k (hk : k ≤ n), ∃ r,
      runPrefix w k hk = some (stepCount w Step.U k - stepCount w Step.D k, r) ∧
      (r = 0 ∨ ∃ j, ∃ hj : j < k, w ⟨j, lt_of_lt_of_le hj hk⟩ = Step.H ∧
        r = (stepCount w Step.U j - stepCount w Step.D j) -
            (stepCount w Step.D k - stepCount w Step.D j)) := by
  intro k
  induction k with
  | zero =>
      intro hk
      exact ⟨0, by simp [runPrefix, stepCount_zero], Or.inl rfl⟩
  | succ k ih =>
      intro hk
      obtain ⟨r, hrun, hrprop⟩ := ih (Nat.le_of_succ_le hk)
      have hU := stepCount_succ w Step.U k hk
      have hD := stepCount_succ w Step.D k hk
      have hle_k := hnonneg k (Nat.le_of_succ_le hk)
      have hle_k1 := hnonneg (k + 1) hk
      simp only [runPrefix, hrun, Option.bind_some]
      cases hwk : w ⟨k, hk⟩ <;> rw [hwk] at hU hD <;> simp only [trans]
      · -- Step.U
        simp only [↓reduceIte, reduceCtorEq] at hU hD
        refine ⟨r, ?_, ?_⟩
        · congr 1; ext <;> omega
        · rcases hrprop with rfl | ⟨j, hj, hwj, hrj⟩
          · exact Or.inl rfl
          · right
            refine ⟨j, Nat.lt_succ_of_lt hj, hwj, ?_⟩
            rw [hD, add_zero]; exact hrj
      · -- Step.D
        simp only [↓reduceIte, reduceCtorEq] at hU hD
        have hpos : stepCount w Step.U k - stepCount w Step.D k ≠ 0 := by omega
        rw [if_neg hpos]
        refine ⟨r - 1, ?_, ?_⟩
        · congr 1; ext <;> omega
        · rcases hrprop with rfl | ⟨j, hj, hwj, hrj⟩
          · exact Or.inl rfl
          · have hDj : stepCount w Step.D j ≤ stepCount w Step.D k := by
              unfold stepCount
              apply Finset.card_le_card
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact ⟨lt_trans hi.1 hj, hi.2⟩
            right
            refine ⟨j, Nat.lt_succ_of_lt hj, hwj, ?_⟩
            omega
      · -- Step.H
        simp only [reduceCtorEq, ↓reduceIte] at hU hD
        have hr0 : r = 0 := by
          rcases hrprop with h | ⟨j, hj, hwj, hrj⟩
          · exact h
          · have hbound := hHcond j k (lt_of_lt_of_le hj (Nat.le_of_succ_le hk)) hk hj hwj hwk
            omega
        rw [if_pos hr0]
        refine ⟨stepCount w Step.U k - stepCount w Step.D k, ?_, ?_⟩
        · congr 1; ext <;> omega
        · right
          refine ⟨k, Nat.lt_succ_self k, hwk, ?_⟩
          omega

-- Good involutions subtype matching OMA.S_oeis_a399659.a
abbrev GoodInv (n : ℕ) :=
  {σ : Equiv.Perm (Fin n) //
    σ * σ = 1 ∧ ¬ OMA.S_oeis_a399659.Contains4321 σ ∧ ¬ OMA.S_oeis_a399659.Contains4231 σ}

lemma inv_apply_apply {n : ℕ} {σ : Equiv.Perm (Fin n)} (hinv : σ * σ = 1) (i : Fin n) :
    σ (σ i) = i := by
  have := Equiv.Perm.ext_iff.mp hinv i
  simpa [Equiv.Perm.mul_apply] using this

def invToStep {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Step :=
  if i < σ i then Step.U
  else if σ i < i then Step.D
  else Step.H

lemma inv_openers_mono {n : ℕ} {σ : Equiv.Perm (Fin n)} (hinv : σ * σ = 1)
    (h4321 : ¬ OMA.S_oeis_a399659.Contains4321 σ) {i j : Fin n}
    (_hi : i < σ i) (hj : j < σ j) (hij : i < j) : σ i < σ j := by
  by_contra hle
  have hlt : σ j < σ i := lt_of_le_of_ne (not_lt.mp hle) (fun heq => ne_of_lt hij (σ.injective heq.symm))
  apply h4321
  refine ⟨i, j, σ j, σ i, hij, hj, hlt, ?_, ?_, ?_⟩
  · rw [inv_apply_apply hinv, inv_apply_apply hinv]; exact hij
  · rw [inv_apply_apply hinv]; exact hj
  · exact hlt

lemma inv_closers_mono {n : ℕ} {σ : Equiv.Perm (Fin n)} (hinv : σ * σ = 1)
    (h4321 : ¬ OMA.S_oeis_a399659.Contains4321 σ) {i j : Fin n}
    (hi : σ i < i) (hj : σ j < j) (hij : i < j) : σ i < σ j := by
  by_contra hle
  have hlt : σ j < σ i := lt_of_le_of_ne (not_lt.mp hle) (fun heq => ne_of_lt hij (σ.injective heq.symm))
  have h1 := inv_openers_mono hinv h4321 (by rw [inv_apply_apply hinv]; exact hj)
    (by rw [inv_apply_apply hinv]; exact hi) hlt
  rw [inv_apply_apply hinv, inv_apply_apply hinv] at h1
  exact not_lt.mpr (le_of_lt hij) h1

lemma invToStep_eq_U {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    invToStep σ i = Step.U ↔ i < σ i := by
  unfold invToStep
  by_cases h1 : i < σ i
  · simp [h1]
  · by_cases h2 : σ i < i <;> simp [h1, h2]

lemma invToStep_eq_D {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    invToStep σ i = Step.D ↔ σ i < i := by
  unfold invToStep
  by_cases h1 : i < σ i
  · have h2 : ¬ σ i < i := not_lt.mpr (le_of_lt h1)
    simp [h1, h2]
  · by_cases h2 : σ i < i <;> simp [h1, h2]

lemma invToStep_eq_H {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    invToStep σ i = Step.H ↔ σ i = i := by
  unfold invToStep
  by_cases h1 : i < σ i
  · have hne : σ i ≠ i := ne_of_gt h1
    simp [h1, hne]
  · by_cases h2 : σ i < i
    · have hne : σ i ≠ i := ne_of_lt h2
      simp [h1, h2, hne]
    · have heq : σ i = i := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
      simp [heq]

lemma invToWalk_valid {n : ℕ} (g : GoodInv n) : runWalk (invToStep g.1) = some (0, 0) := by
  rcases g with ⟨σ, hinv, h4321, h4231⟩
  have hU_eq : ∀ k, stepCount (invToStep σ) Step.U k =
      (Finset.univ.filter (fun i : Fin n => i.1 < k ∧ i < σ i)).card := by
    intro k; unfold stepCount
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, invToStep_eq_U]
  have hD_eq : ∀ k, stepCount (invToStep σ) Step.D k =
      (Finset.univ.filter (fun i : Fin n => i.1 < k ∧ σ i < i)).card := by
    intro k; unfold stepCount
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, invToStep_eq_D]
  have hnonneg : ∀ k ≤ n, stepCount (invToStep σ) Step.D k ≤ stepCount (invToStep σ) Step.U k := by
    intro k _
    rw [hU_eq, hD_eq]
    refine Finset.card_le_card_of_injOn (fun i => σ i) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      refine ⟨lt_trans hi.2 hi.1, ?_⟩
      rw [inv_apply_apply hinv]; exact hi.2
    · intro a _ b _ hab; exact σ.injective hab
  have htotal : stepCount (invToStep σ) Step.U n = stepCount (invToStep σ) Step.D n := by
    apply le_antisymm
    · rw [hU_eq, hD_eq]
      refine Finset.card_le_card_of_injOn (fun i => σ i) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨(σ i).2, by rw [inv_apply_apply hinv]; exact hi.2⟩
      · intro a _ b _ hab; exact σ.injective hab
    · exact hnonneg n le_rfl
  have hHcond : ∀ j k (hj : j < n) (hk : k < n), j < k →
      invToStep σ ⟨j, hj⟩ = Step.H → invToStep σ ⟨k, hk⟩ = Step.H →
      stepCount (invToStep σ) Step.U j - stepCount (invToStep σ) Step.D j ≤
      stepCount (invToStep σ) Step.D k - stepCount (invToStep σ) Step.D j := by
    intro j k hj hk hjk hwj hwk
    have hfixj : σ ⟨j, hj⟩ = ⟨j, hj⟩ := (invToStep_eq_H σ ⟨j, hj⟩).mp hwj
    have hfixk : σ ⟨k, hk⟩ = ⟨k, hk⟩ := (invToStep_eq_H σ ⟨k, hk⟩).mp hwk
    have hle_Uk : stepCount (invToStep σ) Step.U j ≤ stepCount (invToStep σ) Step.D k := by
      rw [hU_eq, hD_eq]
      refine Finset.card_le_card_of_injOn (fun i => σ i) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        refine ⟨?_, by rw [inv_apply_apply hinv]; exact hi.2⟩
        by_contra hge
        have hlt_k : (⟨k, hk⟩ : Fin n) < σ i := by
          have hne : σ i ≠ ⟨k, hk⟩ := fun heq => by
            have := σ.injective (heq.trans hfixk.symm)
            have : i.1 = k := congrArg Fin.val this
            omega
          exact lt_of_le_of_ne (not_lt.mp hge) hne.symm
        apply h4231
        refine ⟨i, ⟨j, hj⟩, ⟨k, hk⟩, σ i, hi.1, hjk, hlt_k, ?_, ?_, ?_⟩
        · rw [inv_apply_apply hinv, hfixj]; exact hi.1
        · rw [hfixj, hfixk]; exact hjk
        · rw [hfixk]; exact hlt_k
      · intro a _ b _ hab; exact σ.injective hab
    omega
  obtain ⟨r, hrun, hrprop⟩ := runPrefix_of_conditions (invToStep σ) hnonneg hHcond n le_rfl
  rw [← runPrefix_n, hrun]
  congr 1
  ext
  · dsimp only; omega
  · dsimp only
    rcases hrprop with hr0 | ⟨j, hj, hwj, hrj⟩
    · exact hr0
    · have hUj_le_Dn : stepCount (invToStep σ) Step.U j ≤ stepCount (invToStep σ) Step.D n := by
        rw [hU_eq, hD_eq]
        refine Finset.card_le_card_of_injOn (fun i => σ i) ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨(σ i).2, by rw [inv_apply_apply hinv]; exact hi.2⟩
        · intro a _ b _ hab; exact σ.injective hab
      omega

-- Inverse construction: from a valid walk w : ValidWalkTo n 0 0, build the FIFO involution
def walkUset {n : ℕ} (w : ValidWalkTo n 0 0) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w.1 i = Step.U)

def walkDset {n : ℕ} (w : ValidWalkTo n 0 0) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w.1 i = Step.D)

lemma walkCardEq {n : ℕ} (w : ValidWalkTo n 0 0) : (walkUset w).card = (walkDset w).card := by
  have hrun := runPrefix_height le_rfl ((runPrefix_n w.1).trans w.2)
  have hUn : (walkUset w).card = stepCount w.1 Step.U n := by
    unfold walkUset stepCount; congr 1; ext x; simp
  have hDn : (walkDset w).card = stepCount w.1 Step.D n := by
    unfold walkDset stepCount; congr 1; ext x; simp
  omega

noncomputable def walkToFun {n : ℕ} (w : ValidWalkTo n 0 0) (i : Fin n) : Fin n :=
  if hU : i ∈ walkUset w then
    (walkDset w).orderEmbOfFin (walkCardEq w).symm (((walkUset w).orderIsoOfFin rfl).symm ⟨i, hU⟩)
  else if hD : i ∈ walkDset w then
    (walkUset w).orderEmbOfFin rfl (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm ⟨i, hD⟩)
  else i

lemma walkToFun_involutive {n : ℕ} (w : ValidWalkTo n 0 0) : Function.Involutive (walkToFun w) := by
  intro i
  unfold walkToFun
  by_cases hU : i ∈ walkUset w
  · rw [dif_pos hU]
    set idx := ((walkUset w).orderIsoOfFin rfl).symm ⟨i, hU⟩
    have hmemD : (walkDset w).orderEmbOfFin (walkCardEq w).symm idx ∈ walkDset w :=
      Finset.orderEmbOfFin_mem (walkDset w) (walkCardEq w).symm idx
    have hnotU : (walkDset w).orderEmbOfFin (walkCardEq w).symm idx ∉ walkUset w := by
      simp only [walkUset, walkDset, Finset.mem_filter, Finset.mem_univ, true_and] at hmemD ⊢
      rw [hmemD]; decide
    rw [dif_neg hnotU, dif_pos hmemD]
    have hidxD : ((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm
        ⟨(walkDset w).orderEmbOfFin (walkCardEq w).symm idx, hmemD⟩ = idx := by
      apply ((walkDset w).orderIsoOfFin (walkCardEq w).symm).injective
      simp only [OrderIso.apply_symm_apply]
      rfl
    rw [hidxD]
    exact congrArg Subtype.val (((walkUset w).orderIsoOfFin rfl).apply_symm_apply ⟨i, hU⟩)
  · rw [dif_neg hU]
    by_cases hD : i ∈ walkDset w
    · rw [dif_pos hD]
      set idx := ((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm ⟨i, hD⟩
      have hmemU : (walkUset w).orderEmbOfFin rfl idx ∈ walkUset w :=
        Finset.orderEmbOfFin_mem (walkUset w) rfl idx
      rw [dif_pos hmemU]
      have hidxU : ((walkUset w).orderIsoOfFin rfl).symm
          ⟨(walkUset w).orderEmbOfFin rfl idx, hmemU⟩ = idx := by
        apply ((walkUset w).orderIsoOfFin rfl).injective
        simp only [OrderIso.apply_symm_apply]
        rfl
      rw [hidxU]
      exact congrArg Subtype.val
        (((walkDset w).orderIsoOfFin (walkCardEq w).symm).apply_symm_apply ⟨i, hD⟩)
    · rw [dif_neg hD, dif_neg hU, dif_neg hD]

noncomputable def walkToPerm {n : ℕ} (w : ValidWalkTo n 0 0) : Equiv.Perm (Fin n) :=
  (walkToFun_involutive w).toPerm (walkToFun w)

lemma walkToPerm_apply {n : ℕ} (w : ValidWalkTo n 0 0) (i : Fin n) :
    walkToPerm w i = walkToFun w i := rfl

lemma walkToPerm_mul_self {n : ℕ} (w : ValidWalkTo n 0 0) :
    walkToPerm w * walkToPerm w = 1 := by
  apply Equiv.Perm.ext
  intro i
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, walkToPerm_apply]
  exact walkToFun_involutive w i

lemma walk_order_lt {n : ℕ} (w : ValidWalkTo n 0 0) (t : Fin (walkUset w).card) :
    (walkUset w).orderEmbOfFin rfl t < (walkDset w).orderEmbOfFin (walkCardEq w).symm t := by
  by_contra hge
  have hle : (walkDset w).orderEmbOfFin (walkCardEq w).symm t ≤ (walkUset w).orderEmbOfFin rfl t :=
    not_lt.mp hge
  set d := (walkDset w).orderEmbOfFin (walkCardEq w).symm t
  have hDge : t.1 + 1 ≤ stepCount w.1 Step.D (d.1 + 1) := by
    have hsub : (Finset.univ.filter (fun s : Fin (walkUset w).card => s ≤ t)).image
        ((walkDset w).orderEmbOfFin (walkCardEq w).symm) ⊆
        Finset.univ.filter (fun x : Fin n => x.1 < d.1 + 1 ∧ w.1 x = Step.D) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have hmem := Finset.orderEmbOfFin_mem (walkDset w) (walkCardEq w).symm s
      simp only [walkDset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hle_s : (walkDset w).orderEmbOfFin (walkCardEq w).symm s ≤ d :=
        ((walkDset w).orderEmbOfFin (walkCardEq w).symm).monotone hs
      exact ⟨Nat.lt_succ_of_le hle_s, hmem⟩
    have hcard_img : ((Finset.univ.filter (fun s : Fin (walkUset w).card => s ≤ t)).image
        ((walkDset w).orderEmbOfFin (walkCardEq w).symm)).card = t.1 + 1 := by
      rw [Finset.card_image_of_injective _
        ((walkDset w).orderEmbOfFin (walkCardEq w).symm).injective]
      have : Finset.univ.filter (fun s : Fin (walkUset w).card => s ≤ t) = Finset.Iic t := by
        ext s; simp
      rw [this, Fin.card_Iic]
    exact hcard_img ▸ Finset.card_le_card hsub
  have hUle : stepCount w.1 Step.U (d.1 + 1) ≤ t.1 := by
    have hsub : Finset.univ.filter (fun x : Fin n => x.1 < d.1 + 1 ∧ w.1 x = Step.U) ⊆
        (Finset.univ.filter (fun s : Fin (walkUset w).card => s < t)).image
          ((walkUset w).orderEmbOfFin rfl) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxU : x ∈ walkUset w := by simp [walkUset, hx.2]
      let s := ((walkUset w).orderIsoOfFin rfl).symm ⟨x, hxU⟩
      refine Finset.mem_image.mpr ⟨s, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hxs : (walkUset w).orderEmbOfFin rfl s = x :=
          congrArg Subtype.val (((walkUset w).orderIsoOfFin rfl).apply_symm_apply ⟨x, hxU⟩)
        have hlt_x : (walkUset w).orderEmbOfFin rfl s < (walkUset w).orderEmbOfFin rfl t := by
          rw [hxs]
          have hne : x ≠ (walkUset w).orderEmbOfFin rfl t := by
            intro heq
            have hxD : x = d := Fin.ext (le_antisymm (Nat.le_of_lt_succ hx.1) (heq ▸ hle))
            have hdD : w.1 d = Step.D := by
              have := Finset.orderEmbOfFin_mem (walkDset w) (walkCardEq w).symm t
              simp only [walkDset, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact this
            rw [hxD, hdD] at hx; cases hx.2
          exact lt_of_le_of_ne (le_trans (Nat.le_of_lt_succ hx.1) hle) hne
        exact ((walkUset w).orderEmbOfFin rfl).lt_iff_lt.mp hlt_x
      · exact congrArg Subtype.val (((walkUset w).orderIsoOfFin rfl).apply_symm_apply ⟨x, hxU⟩)
    have hcard_img : ((Finset.univ.filter (fun s : Fin (walkUset w).card => s < t)).image
        ((walkUset w).orderEmbOfFin rfl)).card = t.1 := by
      rw [Finset.card_image_of_injective _ ((walkUset w).orderEmbOfFin rfl).injective]
      have : Finset.univ.filter (fun s : Fin (walkUset w).card => s < t) = Finset.Iio t := by
        ext s; simp
      rw [this, Fin.card_Iio]
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard_img)
  obtain ⟨h, r, hrun⟩ := runPrefix_some_of_le w.2 (d.1 + 1) d.2
  have hheight : stepCount w.1 Step.D (d.1 + 1) ≤ stepCount w.1 Step.U (d.1 + 1) :=
    (runPrefix_height d.2 hrun).1
  omega

lemma walkToPerm_step_lt {n : ℕ} (w : ValidWalkTo n 0 0) (i : Fin n) :
    (w.1 i = Step.U → i < walkToPerm w i) ∧
    (w.1 i = Step.D → walkToPerm w i < i) ∧
    (w.1 i = Step.H → walkToPerm w i = i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hU
    have hiU : i ∈ walkUset w := by simp [walkUset, hU]
    rw [walkToPerm_apply, walkToFun, dif_pos hiU]
    have hi_eq : (walkUset w).orderEmbOfFin rfl (((walkUset w).orderIsoOfFin rfl).symm ⟨i, hiU⟩) = i :=
      congrArg Subtype.val (((walkUset w).orderIsoOfFin rfl).apply_symm_apply ⟨i, hiU⟩)
    calc i = (walkUset w).orderEmbOfFin rfl (((walkUset w).orderIsoOfFin rfl).symm ⟨i, hiU⟩) := hi_eq.symm
      _ < (walkDset w).orderEmbOfFin (walkCardEq w).symm (((walkUset w).orderIsoOfFin rfl).symm ⟨i, hiU⟩) :=
          walk_order_lt w _
  · intro hD
    have hiD : i ∈ walkDset w := by simp [walkDset, hD]
    have hiNotU : i ∉ walkUset w := by simp [walkUset, hD]
    rw [walkToPerm_apply, walkToFun, dif_neg hiNotU, dif_pos hiD]
    have hi_eq : (walkDset w).orderEmbOfFin (walkCardEq w).symm
        (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm ⟨i, hiD⟩) = i :=
      congrArg Subtype.val
        (((walkDset w).orderIsoOfFin (walkCardEq w).symm).apply_symm_apply ⟨i, hiD⟩)
    calc (walkUset w).orderEmbOfFin rfl
            (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm ⟨i, hiD⟩)
        < (walkDset w).orderEmbOfFin (walkCardEq w).symm
            (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm ⟨i, hiD⟩) := walk_order_lt w _
      _ = i := hi_eq
  · intro hH
    have hiNotU : i ∉ walkUset w := by simp [walkUset, hH]
    have hiNotD : i ∉ walkDset w := by simp [walkDset, hH]
    rw [walkToPerm_apply, walkToFun, dif_neg hiNotU, dif_neg hiNotD]

lemma walkToPerm_mono_same_step {n : ℕ} (w : ValidWalkTo n 0 0) {i j : Fin n}
    (hij : i < j) (hsame : w.1 i = w.1 j) : walkToPerm w i < walkToPerm w j := by
  cases hwi : w.1 i
  · have hwj : w.1 j = Step.U := hsame.symm.trans hwi
    have hiU : i ∈ walkUset w := by simp [walkUset, hwi]
    have hjU : j ∈ walkUset w := by simp [walkUset, hwj]
    rw [walkToPerm_apply, walkToPerm_apply, walkToFun, walkToFun, dif_pos hiU, dif_pos hjU]
    have hlt_sub : (⟨i, hiU⟩ : walkUset w) < ⟨j, hjU⟩ := hij
    exact ((walkDset w).orderEmbOfFin (walkCardEq w).symm).lt_iff_lt.mpr
      (((walkUset w).orderIsoOfFin rfl).symm.lt_iff_lt.mpr hlt_sub)
  · have hwj : w.1 j = Step.D := hsame.symm.trans hwi
    have hiD : i ∈ walkDset w := by simp [walkDset, hwi]
    have hjD : j ∈ walkDset w := by simp [walkDset, hwj]
    have hiNotU : i ∉ walkUset w := by simp [walkUset, hwi]
    have hjNotU : j ∉ walkUset w := by simp [walkUset, hwj]
    rw [walkToPerm_apply, walkToPerm_apply, walkToFun, walkToFun,
      dif_neg hiNotU, dif_pos hiD, dif_neg hjNotU, dif_pos hjD]
    have hlt_sub : (⟨i, hiD⟩ : walkDset w) < ⟨j, hjD⟩ := hij
    exact ((walkUset w).orderEmbOfFin rfl).lt_iff_lt.mpr
      (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm.lt_iff_lt.mpr hlt_sub)
  · have hwj : w.1 j = Step.H := hsame.symm.trans hwi
    rw [(walkToPerm_step_lt w i).2.2 hwi, (walkToPerm_step_lt w j).2.2 hwj]
    exact hij

lemma walkToPerm_not_4321 {n : ℕ} (w : ValidWalkTo n 0 0) :
    ¬ OMA.S_oeis_a399659.Contains4321 (walkToPerm w) := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hlk, hkj, hji⟩
  have hne : ∀ a b : Fin n, a < b → walkToPerm w b < walkToPerm w a → w.1 a ≠ w.1 b := by
    intro a b hab hba heq
    exact not_lt.mpr (le_of_lt hba) (walkToPerm_mono_same_step w hab heq)
  have h1 := hne i j hij hji
  have h2 := hne i k (lt_trans hij hjk) (lt_trans hkj hji)
  have h3 := hne i l (lt_trans (lt_trans hij hjk) hkl) (lt_trans (lt_trans hlk hkj) hji)
  have h4 := hne j k hjk hkj
  have h5 := hne j l (lt_trans hjk hkl) (lt_trans hlk hkj)
  have h6 := hne k l hkl hlk
  cases hwi : w.1 i <;> cases hwj : w.1 j <;> cases hwk : w.1 k <;> cases hwl : w.1 l <;>
    simp_all

lemma walkToPerm_not_4231 {n : ℕ} (w : ValidWalkTo n 0 0) :
    ¬ OMA.S_oeis_a399659.Contains4231 (walkToPerm w) := by
  classical
  rintro ⟨i, j, k, l, hij, hjk, hkl, hlj, hjk_val, hki⟩
  have htriple : ∀ a b c : Fin n, a < b → b < c →
      walkToPerm w c < walkToPerm w b → walkToPerm w b < walkToPerm w a →
      w.1 a = Step.U ∧ w.1 b = Step.H ∧ w.1 c = Step.D := by
    intro a b c hab hbc hcb hba
    have hne : ∀ x y : Fin n, x < y → walkToPerm w y < walkToPerm w x → w.1 x ≠ w.1 y := by
      intro x y hxy hyx heq
      exact not_lt.mpr (le_of_lt hyx) (walkToPerm_mono_same_step w hxy heq)
    have h1 := hne a b hab hba
    have h2 := hne a c (lt_trans hab hbc) (lt_trans hcb hba)
    have h3 := hne b c hbc hcb
    have haU : w.1 a = Step.U := by
      by_contra hneU
      have ha_le : walkToPerm w a ≤ a := by
        cases hwa : w.1 a
        · exact absurd hwa hneU
        · exact le_of_lt ((walkToPerm_step_lt w a).2.1 hwa)
        · exact le_of_eq ((walkToPerm_step_lt w a).2.2 hwa)
      have hbD : w.1 b = Step.D := by
        have hlt : walkToPerm w b < b := lt_trans (lt_of_lt_of_le hba ha_le) hab
        cases hwb : w.1 b
        · exact absurd (lt_trans hlt ((walkToPerm_step_lt w b).1 hwb)) (lt_irrefl _)
        · rfl
        · rw [(walkToPerm_step_lt w b).2.2 hwb] at hlt; exact absurd hlt (lt_irrefl _)
      have hcD : w.1 c = Step.D := by
        have hlt : walkToPerm w c < c :=
          lt_trans (lt_trans (lt_of_lt_of_le (lt_trans hcb hba) ha_le) hab) hbc
        cases hwc : w.1 c
        · exact absurd (lt_trans hlt ((walkToPerm_step_lt w c).1 hwc)) (lt_irrefl _)
        · rfl
        · rw [(walkToPerm_step_lt w c).2.2 hwc] at hlt; exact absurd hlt (lt_irrefl _)
      exact h3 (hbD.trans hcD.symm)
    have hcD : w.1 c = Step.D := by
      by_contra hneD
      have hc_ge : c ≤ walkToPerm w c := by
        cases hwc : w.1 c
        · exact le_of_lt ((walkToPerm_step_lt w c).1 hwc)
        · exact absurd hwc hneD
        · exact le_of_eq ((walkToPerm_step_lt w c).2.2 hwc).symm
      have hbU : w.1 b = Step.U := by
        have hlt : b < walkToPerm w b := lt_trans hbc (lt_of_le_of_lt hc_ge hcb)
        cases hwb : w.1 b
        · rfl
        · exact absurd (lt_trans hlt ((walkToPerm_step_lt w b).2.1 hwb)) (lt_irrefl _)
        · rw [(walkToPerm_step_lt w b).2.2 hwb] at hlt; exact absurd hlt (lt_irrefl _)
      exact h1 (haU.trans hbU.symm)
    have hbH : w.1 b = Step.H := by
      cases hwb : w.1 b
      · exact absurd (haU.trans hwb.symm) h1
      · exact absurd (hwb.trans hcD.symm) h3
      · rfl
    exact ⟨haU, hbH, hcD⟩
  obtain ⟨hiU, hjH, hlD⟩ := htriple i j l hij (lt_trans hjk hkl) hlj (lt_trans hjk_val hki)
  obtain ⟨_, hkH, _⟩ := htriple i k l (lt_trans hij hjk) hkl (lt_trans hlj hjk_val) hki
  have hexH : ∃ m : ℕ, ∃ hm : m < n, j.1 < m ∧ m ≤ k.1 ∧ w.1 ⟨m, hm⟩ = Step.H :=
    ⟨k.1, k.2, hjk, le_rfl, hkH⟩
  set m0 := Nat.find hexH
  obtain ⟨hm0_lt, hjm0, hm0k, hwm0⟩ := Nat.find_spec hexH
  have hnoH : ∀ t (ht : t < n), j.1 < t → t < m0 → w.1 ⟨t, ht⟩ ≠ Step.H := by
    intro t ht hjt htm0 hwt
    exact Nat.find_min hexH htm0 ⟨ht, hjt, le_trans (le_of_lt htm0) hm0k, hwt⟩
  obtain ⟨hj_val, rj_val, hrj⟩ := runPrefix_some_of_le w.2 j.1 (le_of_lt j.2)
  obtain ⟨hm_val, rm_val, hrm⟩ := runPrefix_some_of_le w.2 m0 (le_of_lt hm0_lt)
  obtain ⟨hm1_val, rm1_val, hrm1⟩ := runPrefix_some_of_le w.2 (m0 + 1) hm0_lt
  have hrm0_zero : rm_val = 0 := by
    rw [runPrefix, hrm, Option.bind_some, hwm0] at hrm1
    simp only [trans] at hrm1
    by_cases hz : rm_val = 0
    · exact hz
    · simp [hz] at hrm1
  have hlb := runPrefix_r_lower_bound j.2 (le_of_lt hm0_lt) hjm0 hjH hrj hrm hnoH
  rw [hrm0_zero, zero_add] at hlb
  have hhj_eq := (runPrefix_height (le_of_lt j.2) hrj).2
  have hiUmem : i ∈ walkUset w := by simp [walkUset, hiU]
  let idx_i := ((walkUset w).orderIsoOfFin rfl).symm ⟨i, hiUmem⟩
  have hσi_eq : walkToPerm w i = (walkDset w).orderEmbOfFin (walkCardEq w).symm idx_i := by
    rw [walkToPerm_apply, walkToFun, dif_pos hiUmem]
  have hσi_gt_m0 : m0 < ((walkDset w).orderEmbOfFin (walkCardEq w).symm idx_i).1 := by
    rw [← hσi_eq]
    have hσk : walkToPerm w k = k := (walkToPerm_step_lt w k).2.2 hkH
    rw [hσk] at hki
    exact lt_of_le_of_lt hm0k hki
  have hUj_ge : idx_i.1 + 1 ≤ stepCount w.1 Step.U j.1 := by
    have hsub : (Finset.univ.filter (fun s : Fin (walkUset w).card => s ≤ idx_i)).image
        ((walkUset w).orderEmbOfFin rfl) ⊆
        Finset.univ.filter (fun x : Fin n => x.1 < j.1 ∧ w.1 x = Step.U) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      have hmem := Finset.orderEmbOfFin_mem (walkUset w) rfl s
      simp only [walkUset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hi_eq : (walkUset w).orderEmbOfFin rfl idx_i = i :=
        congrArg Subtype.val (((walkUset w).orderIsoOfFin rfl).apply_symm_apply ⟨i, hiUmem⟩)
      have hle_i : (walkUset w).orderEmbOfFin rfl s ≤ i :=
        hi_eq ▸ ((walkUset w).orderEmbOfFin rfl).monotone hs
      exact ⟨lt_of_le_of_lt hle_i hij, hmem⟩
    have hcard_img : ((Finset.univ.filter (fun s : Fin (walkUset w).card => s ≤ idx_i)).image
        ((walkUset w).orderEmbOfFin rfl)).card = idx_i.1 + 1 := by
      rw [Finset.card_image_of_injective _ ((walkUset w).orderEmbOfFin rfl).injective]
      have : Finset.univ.filter (fun s : Fin (walkUset w).card => s ≤ idx_i) = Finset.Iic idx_i := by
        ext s; simp
      rw [this, Fin.card_Iic]
    exact hcard_img ▸ Finset.card_le_card hsub
  have hDm0_le : stepCount w.1 Step.D m0 ≤ idx_i.1 := by
    have hsub : Finset.univ.filter (fun x : Fin n => x.1 < m0 ∧ w.1 x = Step.D) ⊆
        (Finset.univ.filter (fun s : Fin (walkUset w).card => s < idx_i)).image
          ((walkDset w).orderEmbOfFin (walkCardEq w).symm) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxD : x ∈ walkDset w := by simp [walkDset, hx.2]
      let s := ((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm ⟨x, hxD⟩
      refine Finset.mem_image.mpr ⟨s, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hxs : (walkDset w).orderEmbOfFin (walkCardEq w).symm s = x :=
          congrArg Subtype.val
            (((walkDset w).orderIsoOfFin (walkCardEq w).symm).apply_symm_apply ⟨x, hxD⟩)
        have hlt_x : ((walkDset w).orderEmbOfFin (walkCardEq w).symm s).1 <
            ((walkDset w).orderEmbOfFin (walkCardEq w).symm idx_i).1 := by
          rw [hxs]; exact lt_trans hx.1 hσi_gt_m0
        exact ((walkDset w).orderEmbOfFin (walkCardEq w).symm).lt_iff_lt.mp hlt_x
      · exact congrArg Subtype.val
          (((walkDset w).orderIsoOfFin (walkCardEq w).symm).apply_symm_apply ⟨x, hxD⟩)
    have hcard_img : ((Finset.univ.filter (fun s : Fin (walkUset w).card => s < idx_i)).image
        ((walkDset w).orderEmbOfFin (walkCardEq w).symm)).card = idx_i.1 := by
      rw [Finset.card_image_of_injective _
        ((walkDset w).orderEmbOfFin (walkCardEq w).symm).injective]
      have : Finset.univ.filter (fun s : Fin (walkUset w).card => s < idx_i) = Finset.Iio idx_i := by
        ext s; simp
      rw [this, Fin.card_Iio]
    exact (Finset.card_le_card hsub).trans (le_of_eq hcard_img)
  have hDj_le_Uj := (runPrefix_height (le_of_lt j.2) hrj).1
  have hDj_le_Dm0 : stepCount w.1 Step.D j.1 ≤ stepCount w.1 Step.D m0 := by
    unfold stepCount
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨lt_trans hx.1 hjm0, hx.2⟩
  have hlb' : hj_val ≤ stepCount w.1 Step.D m0 - stepCount w.1 Step.D j.1 := hlb
  omega

lemma goodInv_equiv_validWalk (n : ℕ) : Nonempty (GoodInv n ≃ ValidWalkTo n 0 0) := by
  classical
  refine ⟨{
    toFun := fun g => ⟨invToStep g.1, invToWalk_valid g⟩
    invFun := fun w => ⟨walkToPerm w, walkToPerm_mul_self w, walkToPerm_not_4321 w, walkToPerm_not_4231 w⟩
    left_inv := fun ⟨σ, hinv, h4321, h4231⟩ => by
      apply Subtype.ext
      let w : ValidWalkTo n 0 0 := ⟨invToStep σ, invToWalk_valid ⟨σ, hinv, h4321, h4231⟩⟩
      have hU_mem : ∀ x : Fin n, x ∈ walkUset w ↔ x < σ x := by
        intro x; simp only [walkUset, w, Finset.mem_filter, Finset.mem_univ, true_and, invToStep_eq_U]
      have hD_mem : ∀ x : Fin n, x ∈ walkDset w ↔ σ x < x := by
        intro x; simp only [walkDset, w, Finset.mem_filter, Finset.mem_univ, true_and, invToStep_eq_D]
      let isoUtoD : walkUset w ≃o walkDset w :=
        { toFun := fun x => ⟨σ x.1, (hD_mem _).mpr (by rw [inv_apply_apply hinv]; exact (hU_mem x.1).mp x.2)⟩
          invFun := fun y => ⟨σ y.1, (hU_mem _).mpr (by rw [inv_apply_apply hinv]; exact (hD_mem y.1).mp y.2)⟩
          left_inv := fun x => Subtype.ext (inv_apply_apply hinv x.1)
          right_inv := fun y => Subtype.ext (inv_apply_apply hinv y.1)
          map_rel_iff' := fun {a b} => by
            show σ a.1 ≤ σ b.1 ↔ a.1 ≤ b.1
            constructor
            · intro hab
              by_contra hlt
              have hba : b.1 < a.1 := lt_of_not_ge hlt
              exact not_lt.mpr hab (inv_openers_mono hinv h4321 ((hU_mem b.1).mp b.2)
                ((hU_mem a.1).mp a.2) hba)
            · intro hab
              rcases eq_or_lt_of_le hab with heq | hlt
              · exact le_of_eq (congrArg σ heq)
              · exact le_of_lt (inv_openers_mono hinv h4321 ((hU_mem a.1).mp a.2)
                  ((hU_mem b.1).mp b.2) hlt) }
      have hiso_eq : ∀ x : walkUset w, (isoUtoD x).1 =
          (walkDset w).orderEmbOfFin (walkCardEq w).symm (((walkUset w).orderIsoOfFin rfl).symm x) := by
        have h1 : ((walkUset w).orderIsoOfFin rfl).trans isoUtoD =
            (walkDset w).orderIsoOfFin (walkCardEq w).symm :=
          Subsingleton.elim _ _
        intro x
        have h2 := congrArg (fun e => (e (((walkUset w).orderIsoOfFin rfl).symm x)).1) h1
        simpa [OrderIso.trans_apply] using h2
      have hiso_symm_eq : ∀ y : walkDset w, (isoUtoD.symm y).1 =
          (walkUset w).orderEmbOfFin rfl (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm y) := by
        have h1 : ((walkDset w).orderIsoOfFin (walkCardEq w).symm).trans isoUtoD.symm =
            (walkUset w).orderIsoOfFin rfl :=
          Subsingleton.elim _ _
        intro y
        have h2 := congrArg
          (fun e => (e (((walkDset w).orderIsoOfFin (walkCardEq w).symm).symm y)).1) h1
        simpa [OrderIso.trans_apply] using h2
      apply Equiv.Perm.ext
      intro i
      show walkToPerm w i = σ i
      by_cases hU : i ∈ walkUset w
      · rw [walkToPerm_apply, walkToFun, dif_pos hU]
        exact (hiso_eq ⟨i, hU⟩).symm
      · by_cases hD : i ∈ walkDset w
        · rw [walkToPerm_apply, walkToFun, dif_neg hU, dif_pos hD]
          exact (hiso_symm_eq ⟨i, hD⟩).symm
        · rw [walkToPerm_apply, walkToFun, dif_neg hU, dif_neg hD]
          have h1 : ¬ i < σ i := fun h => hU ((hU_mem i).mpr h)
          have h2 : ¬ σ i < i := fun h => hD ((hD_mem i).mpr h)
          exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    right_inv := fun w => by
      apply Subtype.ext
      funext i
      show invToStep (walkToPerm w) i = w.1 i
      cases hwi : w.1 i
      · exact (invToStep_eq_U (walkToPerm w) i).mpr ((walkToPerm_step_lt w i).1 hwi)
      · exact (invToStep_eq_D (walkToPerm w) i).mpr ((walkToPerm_step_lt w i).2.1 hwi)
      · exact (invToStep_eq_H (walkToPerm w) i).mpr ((walkToPerm_step_lt w i).2.2 hwi) }⟩

lemma a_eq_p (n : ℕ) : OMA.S_oeis_a399659.a n = p n 0 0 := by
  classical
  obtain ⟨e⟩ := goodInv_equiv_validWalk n
  unfold OMA.S_oeis_a399659.a
  change Nat.card (GoodInv n) = p n 0 0
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_validWalkTo]

-- ============================================================================
-- Part B: Generating function, kernel functional equation, and continuants
-- ============================================================================

def Fn (n : ℕ) (u w : ℂ) : ℂ :=
  ∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1), (p n h r : ℂ) * u ^ (h - r) * w ^ r

def Hn (n : ℕ) (u : ℂ) : ℂ :=
  ∑ h ∈ Finset.range (n + 1), (p n h 0 : ℂ) * u ^ h

lemma Fn_zero (u w : ℂ) : Fn 0 u w = 1 := by
  simp [Fn, p]

lemma Hn_eq_Fn_zero (n : ℕ) (u : ℂ) : Hn n u = Fn n u 0 := by
  unfold Hn Fn
  congr 1; funext h
  rw [Finset.sum_range_succ']
  simp

lemma Hn_zero (n : ℕ) : Hn n 0 = (p n 0 0 : ℂ) := by
  unfold Hn
  rw [Finset.sum_range_succ']
  simp

lemma norm_Fn_le {n : ℕ} {u w : ℂ} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖Fn n u w‖ ≤ (3 : ℝ) ^ n := by
  unfold Fn
  calc ‖∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1),
          (p n h r : ℂ) * u ^ (h - r) * w ^ r‖
      ≤ ∑ h ∈ Finset.range (n + 1), ‖∑ r ∈ Finset.range (h + 1),
          (p n h r : ℂ) * u ^ (h - r) * w ^ r‖ := norm_sum_le _ _
    _ ≤ ∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1),
          ‖(p n h r : ℂ) * u ^ (h - r) * w ^ r‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ ∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1), (p n h r : ℝ) := by
        gcongr with h _ r _
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
        have h1 : ‖u‖ ^ (h - r) ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
        have h2 : ‖w‖ ^ r ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
        calc (p n h r : ℝ) * ‖u‖ ^ (h - r) * ‖w‖ ^ r
            ≤ (p n h r : ℝ) * 1 * 1 := by gcongr
          _ = (p n h r : ℝ) := by ring
    _ ≤ (3 : ℝ) ^ n := by
        exact_mod_cast sum_p_le_three_pow n

lemma norm_Hn_le {n : ℕ} {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖Hn n u‖ ≤ (3 : ℝ) ^ n := by
  rw [Hn_eq_Fn_zero]
  exact norm_Fn_le hu (by simp)

-- Exact finite-n polynomial identity
lemma Fn_succ_eq (n : ℕ) (u w : ℂ) :
    u * w * Fn (n + 1) u w =
      u ^ 2 * w * Fn n u w + u * w * Hn n w +
      w * (Hn n u - Hn n 0) + u * (Fn n u w - Hn n u) := by
  -- Expand p (n + 1) h r into U, D, H parts
  have hsplit : Fn (n + 1) u w =
      (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
        (if 0 < h then (p n (h - 1) r : ℂ) else 0) * u ^ (h - r) * w ^ r) +
      (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
        (if r = 0 then (p n (h + 1) 0 : ℂ) + (p n (h + 1) 1 : ℂ)
         else (p n (h + 1) (r + 1) : ℂ)) * u ^ (h - r) * w ^ r) +
      (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
        (if r = h then (p n h 0 : ℂ) else 0) * u ^ (h - r) * w ^ r) := by
    unfold Fn
    simp only [← Finset.sum_add_distrib]
    congr 1; funext h; congr 1; funext r
    simp only [p, Nat.cast_add, Nat.cast_ite, Nat.cast_zero]
    split_ifs <;> ring
  have hU_part :
      (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
        (if 0 < h then (p n (h - 1) r : ℂ) else 0) * u ^ (h - r) * w ^ r) =
      u * Fn n u w := by
    rw [Finset.sum_range_succ']
    simp only [lt_self_iff_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero,
      Nat.succ_pos, Nat.add_sub_cancel]
    unfold Fn
    rw [Finset.mul_sum]
    congr 1; funext h
    rw [Finset.sum_range_succ, Finset.mul_sum]
    have hlast : (p n h (h + 1) : ℂ) = 0 := by
      rw [p_eq_zero_of_lt (Nat.lt_succ_self h)]; simp
    rw [hlast, zero_mul, zero_mul, add_zero]
    congr 1; funext r
    by_cases hr : r ≤ h
    · have hexp : h + 1 - r = (h - r) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    · have h0 : (p n h r : ℂ) = 0 := by
        rw [p_eq_zero_of_lt (by omega)]; simp
      rw [h0]; ring
  have hH_part :
      (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
        (if r = h then (p n h 0 : ℂ) else 0) * u ^ (h - r) * w ^ r) =
      Hn n w := by
    have hinner : ∀ h,
        (∑ r ∈ Finset.range (h + 1),
          (if r = h then (p n h 0 : ℂ) else 0) * u ^ (h - r) * w ^ r) =
        (p n h 0 : ℂ) * w ^ h := by
      intro h
      rw [Finset.sum_range_succ]
      have hpre : ∑ r ∈ Finset.range h,
          (if r = h then (p n h 0 : ℂ) else 0) * u ^ (h - r) * w ^ r = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        have hne : r ≠ h := ne_of_lt (Finset.mem_range.mp hr)
        simp [hne]
      rw [hpre, zero_add]
      simp
    simp only [hinner]
    rw [Finset.sum_range_succ]
    have hlast : (p n (n + 1) 0 : ℂ) = 0 := by
      rw [p_eq_zero_of_gt_n (Nat.lt_succ_self n)]; simp
    rw [hlast, zero_mul, add_zero]
    rfl
  have hD_part :
      u * w * (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
        (if r = 0 then (p n (h + 1) 0 : ℂ) + (p n (h + 1) 1 : ℂ)
         else (p n (h + 1) (r + 1) : ℂ)) * u ^ (h - r) * w ^ r) =
      w * (Hn n u - Hn n 0) + u * (Fn n u w - Hn n u) := by
    have hinner : ∀ h,
        (∑ r ∈ Finset.range (h + 1),
          (if r = 0 then (p n (h + 1) 0 : ℂ) + (p n (h + 1) 1 : ℂ)
           else (p n (h + 1) (r + 1) : ℂ)) * u ^ (h - r) * w ^ r) =
        (p n (h + 1) 0 : ℂ) * u ^ h +
        ∑ r ∈ Finset.range (h + 1), (p n (h + 1) (r + 1) : ℂ) * u ^ (h - r) * w ^ r := by
      intro h
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [↓reduceIte, Nat.sub_zero, pow_zero, mul_one, Nat.succ_ne_zero]
      have hrest :
          ∑ x ∈ Finset.range h,
            (p n (h + 1) (x + 1 + 1) : ℂ) * u ^ (h - (x + 1)) * w ^ (x + 1) =
          ∑ x ∈ Finset.range h,
            (p n (h + 1) (x + 1 + 1) : ℂ) * u ^ (h - (x + 1)) * w ^ (x + 1) := rfl
      ring
    simp only [hinner, Finset.sum_add_distrib, mul_add]
    congr 1
    · -- First piece: u * w * sum_{h < n+2} p n (h+1) 0 * u^h = w * (Hn n u - Hn n 0)
      have h1 : ∑ h ∈ Finset.range (n + 2), (p n (h + 1) 0 : ℂ) * u ^ h =
          ∑ h ∈ Finset.range n, (p n (h + 1) 0 : ℂ) * u ^ h := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hz1 : p n (n + 1) 0 = 0 := p_eq_zero_of_gt_n (by omega)
        have hz2 : p n (n + 1 + 1) 0 = 0 := p_eq_zero_of_gt_n (by omega)
        simp [hz1, hz2]
      rw [h1, Hn_zero]
      unfold Hn
      rw [Finset.sum_range_succ']
      have hsub : (∑ x ∈ Finset.range n, (p n (x + 1) 0 : ℂ) * u ^ (x + 1)) +
          (p n 0 0 : ℂ) * u ^ 0 - (p n 0 0 : ℂ) =
          ∑ x ∈ Finset.range n, (p n (x + 1) 0 : ℂ) * u ^ (x + 1) := by simp
      rw [hsub, Finset.mul_sum, Finset.mul_sum]
      congr 1; funext h
      rw [pow_succ]; ring
    · -- Second piece: u * w * sum_{h < n+2} sum_{r < h+1} p n (h+1) (r+1) * u^(h-r) * w^r = u * (Fn n u w - Hn n u)
      have h1 : ∑ h ∈ Finset.range (n + 2),
          ∑ r ∈ Finset.range (h + 1), (p n (h + 1) (r + 1) : ℂ) * u ^ (h - r) * w ^ r =
          ∑ h ∈ Finset.range n,
          ∑ r ∈ Finset.range (h + 1), (p n (h + 1) (r + 1) : ℂ) * u ^ (h - r) * w ^ r := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hz1 : ∑ r ∈ Finset.range (n + 1), (p n (n + 1) (r + 1) : ℂ) * u ^ (n - r) * w ^ r = 0 := by
          apply Finset.sum_eq_zero; intro r _
          rw [p_eq_zero_of_gt_n (by omega)]; simp
        have hz2 : ∑ r ∈ Finset.range (n + 2),
            (p n (n + 1 + 1) (r + 1) : ℂ) * u ^ (n + 1 - r) * w ^ r = 0 := by
          apply Finset.sum_eq_zero; intro r _
          rw [p_eq_zero_of_gt_n (by omega)]; simp
        rw [hz1, hz2, add_zero, add_zero]
      rw [h1]
      have hdiff : Fn n u w - Hn n u =
          ∑ h ∈ Finset.range n,
            ∑ r ∈ Finset.range (h + 1), (p n (h + 1) (r + 1) : ℂ) * u ^ (h - r) * w ^ (r + 1) := by
        unfold Fn Hn
        rw [← Finset.sum_sub_distrib, Finset.sum_range_succ']
        have h0 : ∑ r ∈ Finset.range (0 + 1), (p n 0 r : ℂ) * u ^ (0 - r) * w ^ r -
            (p n 0 0 : ℂ) * u ^ 0 = 0 := by simp
        rw [h0, add_zero]
        congr 1; funext h
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, pow_zero, mul_one, add_sub_cancel_right, Nat.add_sub_add_right]
      rw [hdiff, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      congr 1; funext h
      rw [Finset.mul_sum]
      congr 1; funext r
      rw [pow_succ]; ring
  rw [hsplit, hU_part, hH_part]
  calc u * w * (u * Fn n u w +
          (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
            (if r = 0 then (p n (h + 1) 0 : ℂ) + (p n (h + 1) 1 : ℂ)
             else (p n (h + 1) (r + 1) : ℂ)) * u ^ (h - r) * w ^ r) +
          Hn n w)
      = u ^ 2 * w * Fn n u w + u * w * Hn n w +
        u * w * (∑ h ∈ Finset.range (n + 2), ∑ r ∈ Finset.range (h + 1),
          (if r = 0 then (p n (h + 1) 0 : ℂ) + (p n (h + 1) 1 : ℂ)
           else (p n (h + 1) (r + 1) : ℂ)) * u ^ (h - r) * w ^ r) := by ring
    _ = u ^ 2 * w * Fn n u w + u * w * Hn n w +
        w * (Hn n u - Hn n 0) + u * (Fn n u w - Hn n u) := by
        rw [hD_part]; ring

-- Generating functions F_gf and H_gf
noncomputable def Fgf (x u w : ℂ) : ℂ := ∑' n, Fn n u w * x ^ n
noncomputable def Hgf (x u : ℂ) : ℂ := ∑' n, Hn n u * x ^ n

lemma summable_Fn {x u w : ℂ} (hx : ‖x‖ < 1 / 3) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    Summable (fun n => Fn n u w * x ^ n) := by
  have hlt : 3 * ‖x‖ < 1 := by linarith
  have hgeom : Summable (fun n : ℕ => (3 * ‖x‖) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hlt
  refine Summable.of_norm_bounded hgeom (fun n => ?_)
  rw [norm_mul, norm_pow, mul_pow]
  gcongr
  exact norm_Fn_le hu hw

lemma summable_Hn {x u : ℂ} (hx : ‖x‖ < 1 / 3) (hu : ‖u‖ ≤ 1) :
    Summable (fun n => Hn n u * x ^ n) := by
  have h := summable_Fn hx hu (w := 0) (by simp)
  simpa [Hn_eq_Fn_zero] using h

lemma Hgf_func_eq {x u : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 9) (hu : ‖u‖ ≤ 1) :
    (u - x * u ^ 2 - x) * Hgf x u =
      u - x * Hgf x 0 + x * u * Hgf x (x / (1 - x * u)) := by
  have hx3 : ‖x‖ < 1 / 3 := by linarith
  have h1xu_lb : (8 : ℝ) / 9 ≤ ‖1 - x * u‖ := by
    have hxu : ‖x * u‖ ≤ 1 / 9 := by
      rw [norm_mul]
      calc ‖x‖ * ‖u‖ ≤ (1 / 9) * 1 := by gcongr
        _ = 1 / 9 := by ring
    have htri := norm_sub_norm_le (1 : ℂ) (x * u)
    rw [norm_one] at htri
    linarith
  have h1xu_ne : 1 - x * u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1xu_lb; linarith
  set w : ℂ := x / (1 - x * u)
  have hw_le : ‖w‖ ≤ 1 := by
    rw [norm_div]
    rw [div_le_one (by linarith)]
    linarith
  have hSF := summable_Fn hx3 hu hw_le
  have hSHu := summable_Hn hx3 hu
  have hSHw := summable_Hn hx3 hw_le
  have hSH0 := summable_Hn hx3 (u := 0) (by simp)
  -- Sum x^(n+1) * Fn_succ_eq over n
  have hsum_lhs : ∑' n, u * w * (Fn (n + 1) u w * x ^ (n + 1)) = u * w * (Fgf x u w - 1) := by
    rw [tsum_mul_left]
    congr 1
    have hshift : Fgf x u w = Fn 0 u w * x ^ 0 + ∑' n, Fn (n + 1) u w * x ^ (n + 1) :=
      hSF.tsum_eq_zero_add
    rw [Fn_zero, pow_zero, mul_one] at hshift
    linear_combination -hshift
  have hterm : ∀ n,
      u * w * (Fn (n + 1) u w * x ^ (n + 1)) =
      (x * u ^ 2 * w) * (Fn n u w * x ^ n) +
      (x * u * w) * (Hn n w * x ^ n) +
      (x * w) * (Hn n u * x ^ n) +
      (-(x * w)) * (Hn n 0 * x ^ n) +
      (x * u) * (Fn n u w * x ^ n) +
      (-(x * u)) * (Hn n u * x ^ n) := by
    intro n
    have h := congrArg (· * x ^ (n + 1)) (Fn_succ_eq n u w)
    rw [pow_succ'] at h
    linear_combination h
  have hsum_rhs :
      u * w * (Fgf x u w - 1) =
      (x * u ^ 2 * w) * Fgf x u w + (x * u * w) * Hgf x w +
      (x * w) * Hgf x u + (-(x * w)) * Hgf x 0 +
      (x * u) * Fgf x u w + (-(x * u)) * Hgf x u := by
    rw [← hsum_lhs]
    simp_rw [hterm]
    have s1 := hSF.mul_left (x * u ^ 2 * w)
    have s2 := hSHw.mul_left (x * u * w)
    have s3 := hSHu.mul_left (x * w)
    have s4 := hSH0.mul_left (-(x * w))
    have s5 := hSF.mul_left (x * u)
    have s6 := hSHu.mul_left (-(x * u))
    rw [Summable.tsum_add (s1.add s2 |>.add s3 |>.add s4 |>.add s5) s6,
        Summable.tsum_add (s1.add s2 |>.add s3 |>.add s4) s5,
        Summable.tsum_add (s1.add s2 |>.add s3) s4,
        Summable.tsum_add (s1.add s2) s3,
        Summable.tsum_add s1 s2]
    simp only [tsum_mul_left, Fgf, Hgf]
  -- Kernel cancellation: w * (1 - x * u) = x
  have hw_eq : w * (1 - x * u) = x := div_mul_cancel₀ x h1xu_ne
  have hker : u * w - x * u ^ 2 * w - x * u = 0 := by
    calc u * w - x * u ^ 2 * w - x * u = u * (w * (1 - x * u) - x) := by ring
      _ = 0 := by rw [hw_eq, sub_self, mul_zero]
  have hnoF : -u * w - x * u * w * Hgf x w - x * w * Hgf x u + x * w * Hgf x 0 +
      x * u * Hgf x u = 0 := by
    linear_combination hsum_rhs - Fgf x u w * hker
  have h1 : x * ((u - x * u ^ 2 - x) * Hgf x u - (u - x * Hgf x 0 + x * u * Hgf x w)) = 0 := by
    have hmul := congrArg (· * (1 - x * u)) hnoF
    rw [zero_mul] at hmul
    calc x * ((u - x * u ^ 2 - x) * Hgf x u - (u - x * Hgf x 0 + x * u * Hgf x w))
        = -u * x - x * u * x * Hgf x w - x * x * Hgf x u + x * x * Hgf x 0 +
          x * u * (1 - x * u) * Hgf x u := by ring
      _ = -u * (w * (1 - x * u)) - x * u * (w * (1 - x * u)) * Hgf x w -
          x * (w * (1 - x * u)) * Hgf x u + x * (w * (1 - x * u)) * Hgf x 0 +
          x * u * (1 - x * u) * Hgf x u := by rw [hw_eq]
      _ = (-u * w - x * u * w * Hgf x w - x * w * Hgf x u + x * w * Hgf x 0 +
          x * u * Hgf x u) * (1 - x * u) := by ring
      _ = 0 := hmul
  rcases mul_eq_zero.mp h1 with hxzero | hres
  · exact absurd hxzero hx0
  · exact sub_eq_zero.mp hres

-- Analyticity of Hgf x on ball 0 1 via power series in u
noncomputable def bCoeff (x : ℂ) (h : ℕ) : ℂ := ∑' n, (p n h 0 : ℂ) * x ^ n

lemma p_h_zero_le_three_pow (n h : ℕ) : (p n h 0 : ℝ) ≤ (3 : ℝ) ^ n := by
  by_cases hle : h ≤ n
  · have h1 : p n h 0 ≤ ∑ r ∈ Finset.range (h + 1), p n h r :=
      Finset.single_le_sum (f := fun r => p n h r) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.zero_lt_succ h))
    have h2 : ∑ r ∈ Finset.range (h + 1), p n h r ≤
        ∑ h' ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h' + 1), p n h' r :=
      Finset.single_le_sum (f := fun h' => ∑ r ∈ Finset.range (h' + 1), p n h' r)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : h < n + 1))
    exact_mod_cast (h1.trans h2).trans (sum_p_le_three_pow n)
  · rw [p_eq_zero_of_gt_n (by omega), Nat.cast_zero]; positivity

lemma summable_p_x {x : ℂ} (hx : ‖x‖ < 1 / 3) (h : ℕ) :
    Summable (fun n => (p n h 0 : ℂ) * x ^ n) := by
  have hlt : 3 * ‖x‖ < 1 := by linarith
  have hgeom : Summable (fun n : ℕ => (3 * ‖x‖) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hlt
  refine Summable.of_norm_bounded hgeom (fun n => ?_)
  rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
  gcongr
  exact p_h_zero_le_three_pow n h

lemma norm_bCoeff_le {x : ℂ} (hx : ‖x‖ < 1 / 3) (h : ℕ) :
    ‖bCoeff x h‖ ≤ ∑' n : ℕ, (3 * ‖x‖) ^ n := by
  unfold bCoeff
  have hlt : 3 * ‖x‖ < 1 := by linarith
  have hgeom : Summable (fun n : ℕ => (3 * ‖x‖) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hlt
  calc ‖∑' n, (p n h 0 : ℂ) * x ^ n‖
      ≤ ∑' n, ‖(p n h 0 : ℂ) * x ^ n‖ := norm_tsum_le_tsum_norm (summable_p_x hx h).norm
    _ ≤ ∑' n, (3 * ‖x‖) ^ n := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_p_x hx h).norm hgeom
        rw [norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
        gcongr
        exact p_h_zero_le_three_pow n h

lemma Hgf_hasSum_bCoeff {x u : ℂ} (hx : ‖x‖ < 1 / 3) (hu : ‖u‖ < 1) :
    HasSum (fun h => bCoeff x h * u ^ h) (Hgf x u) := by
  let f : ℕ × ℕ → ℂ := fun q => (p q.1 q.2 0 : ℂ) * u ^ q.2 * x ^ q.1
  have hu1 : ‖u‖ ≤ 1 := le_of_lt hu
  have hf_sum : Summable f := by
    have hlt : 3 * ‖x‖ < 1 := by linarith
    have hgeom : Summable (fun n : ℕ => (3 * ‖x‖) ^ n) :=
      summable_geometric_of_lt_one (by positivity) hlt
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => ?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) (fun h hh => ?_)
      have hgt : n < h := by simp only [Finset.mem_range, not_lt] at hh; omega
      simp [f, p_eq_zero_of_gt_n hgt]
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => norm_nonneg _))
        (fun n => ?_) hgeom
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · calc ∑ h ∈ Finset.range (n + 1), ‖f (n, h)‖
            ≤ ∑ h ∈ Finset.range (n + 1), (p n h 0 : ℝ) * ‖x‖ ^ n := by
              gcongr with h _
              simp only [f, norm_mul, norm_pow, Complex.norm_natCast]
              have hup : ‖u‖ ^ h ≤ 1 := pow_le_one₀ (norm_nonneg _) hu1
              calc (p n h 0 : ℝ) * ‖u‖ ^ h * ‖x‖ ^ n
                  ≤ (p n h 0 : ℝ) * 1 * ‖x‖ ^ n := by gcongr
                _ = (p n h 0 : ℝ) * ‖x‖ ^ n := by ring
          _ = (∑ h ∈ Finset.range (n + 1), (p n h 0 : ℝ)) * ‖x‖ ^ n := by
              rw [Finset.sum_mul]
          _ ≤ (3 : ℝ) ^ n * ‖x‖ ^ n := by
              gcongr
              have hle : ∑ h ∈ Finset.range (n + 1), p n h 0 ≤
                  ∑ h ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (h + 1), p n h r := by
                gcongr with h _
                exact Finset.single_le_sum (f := fun r => p n h r) (fun _ _ => Nat.zero_le _)
                  (Finset.mem_range.mpr (Nat.zero_lt_succ h))
              exact_mod_cast hle.trans (sum_p_le_three_pow n)
          _ = (3 * ‖x‖) ^ n := by rw [mul_pow]
      · intro h hh
        have hgt : n < h := by simp only [Finset.mem_range, not_lt] at hh; omega
        simp [f, p_eq_zero_of_gt_n hgt]
  have hswap : ∑' n, ∑' h, f (n, h) = ∑' h, ∑' n, f (n, h) :=
    (Summable.tsum_comm' (f := fun n h => f (n, h)) hf_sum
      (fun n => hf_sum.comp_injective (Prod.mk_right_injective n))
      (fun h => hf_sum.comp_injective (Prod.mk_left_injective h))).symm
  have hcol : ∀ h, ∑' n, f (n, h) = bCoeff x h * u ^ h := by
    intro h
    unfold bCoeff
    rw [← tsum_mul_right]
    congr 1; funext n; simp only [f]; ring
  have hrow : ∀ n, ∑' h, f (n, h) = Hn n u * x ^ n := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · unfold Hn; rw [Finset.sum_mul]
    · intro h hh
      have hgt : n < h := by simp only [Finset.mem_range, not_lt] at hh; omega
      simp [f, p_eq_zero_of_gt_n hgt]
  have hsum_b : Summable (fun h => bCoeff x h * u ^ h) := by
    let M : ℝ := ∑' n : ℕ, (3 * ‖x‖) ^ n
    have hgeom : Summable (fun h : ℕ => M * ‖u‖ ^ h) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hu).mul_left M
    refine Summable.of_norm_bounded hgeom (fun h => ?_)
    rw [norm_mul, norm_pow]
    gcongr
    exact norm_bCoeff_le hx h
  have heq : ∑' h, bCoeff x h * u ^ h = Hgf x u := by
    simp_rw [← hcol]
    rw [← hswap]
    simp_rw [hrow]
    rfl
  rw [← heq]
  exact hsum_b.hasSum

lemma Hgf_differentiableOn {x : ℂ} (hx : ‖x‖ < 1 / 3) :
    DifferentiableOn ℂ (Hgf x) (Metric.ball 0 1) := by
  let pser : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (bCoeff x)
  have hfps : HasFPowerSeriesOnBall (Hgf x) pser 0 ((1 : NNReal) : ENNReal) := by
    have hrad : ((1 : NNReal) : ENNReal) ≤ pser.radius := by
      let M : ℝ := ∑' n : ℕ, (3 * ‖x‖) ^ n
      refine FormalMultilinearSeries.le_radius_of_bound pser M (fun h => ?_)
      simp only [pser, NNReal.coe_one, one_pow, mul_one]
      have hnorm : ‖FormalMultilinearSeries.ofScalars ℂ (bCoeff x) h‖ ≤ ‖bCoeff x h‖ := by
        simp only [FormalMultilinearSeries.ofScalars, norm_smul]
        calc ‖bCoeff x h‖ * ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ h ℂ‖
            ≤ ‖bCoeff x h‖ * 1 := by
              gcongr
              simpa only [norm_one, max_self] using
                ContinuousMultilinearMap.norm_mkPiAlgebraFin_le (𝕜 := ℂ) (A := ℂ) (n := h)
          _ = ‖bCoeff x h‖ := mul_one _
      exact hnorm.trans (norm_bCoeff_le hx h)
    refine ⟨hrad, by simp, fun {y} hy => ?_⟩
    have hy1 : ‖y‖ < 1 := by
      rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right] at hy
      simpa using hy
    have hsum := Hgf_hasSum_bCoeff hx hy1
    simpa [pser, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hsum
  have hdiff := hfps.differentiableOn
  have heball : Metric.eball (0 : ℂ) ((1 : NNReal) : ENNReal) = Metric.ball 0 1 := by
    rw [Metric.eball_coe]; simp
  rwa [heball] at hdiff

-- Uniqueness of scalar power series coefficients (elementary strong induction)
lemma eq_zero_of_hasSum_pow_eq_zero {d : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ < r → HasSum (fun k => d k * z ^ k) 0) :
    ∀ k, d k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      -- Compare with geometric bound from summability at z = r / 2
      have hr2_pos : 0 < r / 2 := half_pos hr
      have hsum_r2 : Summable (fun m => d m * ((r / 2 : ℝ) : ℂ) ^ m) :=
        (h ((r / 2 : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr2_pos)]; linarith)).summable
      have hzero_lim : Tendsto (fun m => ‖d m * ((r / 2 : ℝ) : ℂ) ^ m‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hsum_r2.tendsto_atTop_zero.norm
      have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ m, ‖d m‖ * (r / 2) ^ m ≤ M := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hzero_lim 1 one_pos
        refine ⟨1 + ∑ m ∈ Finset.range N, ‖d m‖ * (r / 2) ^ m, by positivity, fun m => ?_⟩
        by_cases hm : m < N
        · have hle : ‖d m‖ * (r / 2) ^ m ≤ ∑ j ∈ Finset.range N, ‖d j‖ * (r / 2) ^ j :=
            Finset.single_le_sum (f := fun j => ‖d j‖ * (r / 2) ^ j)
              (fun j _ => by positivity) (Finset.mem_range.mpr hm)
          linarith
        · have h1 := hN m (not_lt.mp hm)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
            Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr2_pos)] at h1
          have hnn : 0 ≤ ∑ j ∈ Finset.range N, ‖d j‖ * (r / 2) ^ j :=
            Finset.sum_nonneg (fun j _ => by positivity)
          linarith
      obtain ⟨M, hM0, hM⟩ := hbdd
      -- For any t with 0 < t < r / 4, bound ‖d k‖ <= t * C
      have hdk_le : ∀ ε : ℝ, 0 < ε → ‖d k‖ ≤ ε := by
        intro ε hε
        let C : ℝ := 2 * M / (r / 2) ^ (k + 1)
        have hC0 : 0 ≤ C := by positivity
        let t : ℝ := min (r / 4) (ε / (C + 1))
        have ht_pos : 0 < t := lt_min (by linarith) (by positivity)
        have ht_lt : t < r / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hsum_t : HasSum (fun m => d m * (t : ℂ) ^ m) 0 :=
          h (t : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]; linarith)
        -- Shift sum by k since d j = 0 for j < k
        have hpre : ∑ j ∈ Finset.range k, d j * (t : ℂ) ^ j = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          rw [ih j (Finset.mem_range.mp hj), zero_mul]
        have hshift : HasSum (fun m => d (m + k) * (t : ℂ) ^ (m + k)) 0 := by
          have h1 := (hasSum_nat_add_iff' k (f := fun m => d m * (t : ℂ) ^ m)).mpr hsum_t
          rwa [hpre, sub_zero] at h1
        have hshift2 : HasSum (fun m => (t : ℂ) ^ k * (d (m + k) * (t : ℂ) ^ m)) 0 := by
          convert hshift using 1; funext m; rw [pow_add]; ring
        have htk_ne : (t : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr (ne_of_gt ht_pos))
        have hsum_div : HasSum (fun m => d (m + k) * (t : ℂ) ^ m) 0 := by
          have hmul := hshift2.mul_left (((t : ℂ) ^ k)⁻¹)
          simp only [inv_mul_cancel_left₀ htk_ne, mul_zero] at hmul
          exact hmul
        have htail : HasSum (fun m => d (m + 1 + k) * (t : ℂ) ^ (m + 1)) (-d k) := by
          have h1 := (hasSum_nat_add_iff' 1 (f := fun m => d (m + k) * (t : ℂ) ^ m)).mpr hsum_div
          simpa using h1
        have hnorm_eq : ‖d k‖ = ‖∑' m, d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖ := by
          rw [htail.tsum_eq, norm_neg]
        have hgeom_half : Summable (fun m : ℕ => (M / (r / 2) ^ (k + 1) * t) * ((1 / 2 : ℝ) ^ m)) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
        have hterm_le : ∀ m, ‖d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖ ≤
            (M / (r / 2) ^ (k + 1) * t) * (1 / 2 : ℝ) ^ m := by
          intro m
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht_pos)]
          have hdm : ‖d (m + 1 + k)‖ ≤ M / (r / 2) ^ (m + 1 + k) := by
            rw [le_div_iff₀ (by positivity)]
            exact hM (m + 1 + k)
          have ht_half : t / (r / 2) ≤ 1 / 2 := by
            rw [div_le_iff₀ hr2_pos]
            have : t ≤ r / 4 := min_le_left _ _
            linarith
          have hexp : t ^ (m + 1) / (r / 2) ^ (m + 1 + k) =
              (t / (r / 2) ^ (k + 1)) * (t / (r / 2)) ^ m := by
            have hpow_r : (r / 2) ^ (m + 1 + k) = (r / 2) ^ (k + 1) * (r / 2) ^ m := by
              rw [← pow_add]; congr 1; ring
            have htm : t ^ m = (r / 2) ^ m * (t / (r / 2)) ^ m := by
              rw [← mul_pow, mul_div_cancel₀ _ (ne_of_gt hr2_pos)]
            rw [hpow_r, pow_succ', htm]
            field_simp [ne_of_gt hr2_pos]
          calc ‖d (m + 1 + k)‖ * t ^ (m + 1)
              ≤ (M / (r / 2) ^ (m + 1 + k)) * t ^ (m + 1) := by gcongr
            _ = M * (t ^ (m + 1) / (r / 2) ^ (m + 1 + k)) := by ring
            _ = (M / (r / 2) ^ (k + 1) * t) * (t / (r / 2)) ^ m := by rw [hexp]; ring
            _ ≤ (M / (r / 2) ^ (k + 1) * t) * (1 / 2 : ℝ) ^ m := by gcongr
        have hsum_norm : Summable (fun m => ‖d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom_half
        rw [hnorm_eq]
        calc ‖∑' m, d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖
            ≤ ∑' m, ‖d (m + 1 + k) * (t : ℂ) ^ (m + 1)‖ := norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' m, (M / (r / 2) ^ (k + 1) * t) * (1 / 2 : ℝ) ^ m :=
              Summable.tsum_le_tsum hterm_le hsum_norm hgeom_half
          _ = (M / (r / 2) ^ (k + 1) * t) * (1 - 1 / 2)⁻¹ := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          _ = C * t := by dsimp only [C]; ring
          _ ≤ C * (ε / (C + 1)) := by gcongr; exact min_le_right _ _
          _ ≤ ε := by
              have h1 : C * (ε / (C + 1)) = ε * (C / (C + 1)) := by ring
              rw [h1]
              have h2 : C / (C + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
              calc ε * (C / (C + 1)) ≤ ε * 1 := by gcongr
                _ = ε := mul_one ε
      have h0 : ‖d k‖ ≤ 0 := le_of_forall_pos_le_add (fun ε hε => by simpa using hdk_le ε hε)
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))

-- Continuant definitions and exact algebraic identities
def diag (s : ℂ) (j : ℕ) : ℂ :=
  if j = 0 then 1 - s ^ 2 - s
  else (1 - s ^ 2) ^ 2 - s ^ (2 * j + 1) * (1 + s ^ 2)

def off (s : ℂ) (j : ℕ) : ℂ := (s ^ (2 * j + 3)) ^ 2

noncomputable def cfStep (s : ℂ) (j : ℕ) (tail : ℂ) : ℂ :=
  (diag s j - off s j * tail)⁻¹

noncomputable def cfC (N : ℕ) (s : ℂ) : ℂ :=
  (1 - s ^ 4) * (List.range N).foldr (cfStep s) 0

def Pcont (s : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | k + 2 => diag s (k + 1) * Pcont s (k + 1) - off s k * Pcont s k

def Qcont (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => diag s 0
  | k + 2 => diag s (k + 1) * Qcont s (k + 1) - off s k * Qcont s k

lemma norm_diag_ge {s : ℂ} (hs : ‖s‖ ≤ 1 / 10) (j : ℕ) : (4 : ℝ) / 5 ≤ ‖diag s j‖ := by
  unfold diag
  split_ifs with hj
  · have h1 : ‖s ^ 2 + s‖ ≤ 11 / 100 := by
      calc ‖s ^ 2 + s‖ ≤ ‖s ^ 2‖ + ‖s‖ := norm_add_le _ _
        _ = ‖s‖ ^ 2 + ‖s‖ := by rw [norm_pow]
        _ ≤ (1 / 10) ^ 2 + 1 / 10 := by gcongr
        _ = 11 / 100 := by norm_num
    have h2 : 1 - s ^ 2 - s = 1 - (s ^ 2 + s) := by ring
    rw [h2]
    have htri := norm_sub_norm_le (1 : ℂ) (s ^ 2 + s)
    rw [norm_one] at htri
    linarith
  · have h1 : (99 : ℝ) / 100 ≤ ‖1 - s ^ 2‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (s ^ 2)
      rw [norm_one, norm_pow] at htri
      have hs2 : ‖s‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by gcongr
      linarith
    have h2 : ‖(1 - s ^ 2) ^ 2‖ ≥ (99 / 100 : ℝ) ^ 2 := by
      rw [norm_pow]; gcongr
    have h3 : ‖s ^ (2 * j + 1) * (1 + s ^ 2)‖ ≤ (1 / 1000) * (101 / 100) := by
      rw [norm_mul, norm_pow]
      have hj1 : 3 ≤ 2 * j + 1 := by omega
      have hsp : ‖s‖ ^ (2 * j + 1) ≤ (1 / 10 : ℝ) ^ 3 := by
        calc ‖s‖ ^ (2 * j + 1) ≤ (1 / 10 : ℝ) ^ (2 * j + 1) := by gcongr
          _ ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj1
      have h1s : ‖1 + s ^ 2‖ ≤ 101 / 100 := by
        calc ‖1 + s ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖s ^ 2‖ := norm_add_le _ _
          _ = 1 + ‖s‖ ^ 2 := by rw [norm_one, norm_pow]
          _ ≤ 1 + (1 / 10 : ℝ) ^ 2 := by gcongr
          _ = 101 / 100 := by norm_num
      calc ‖s‖ ^ (2 * j + 1) * ‖1 + s ^ 2‖ ≤ (1 / 10) ^ 3 * (101 / 100) := by gcongr
        _ = (1 / 1000) * (101 / 100) := by norm_num
    have htri := norm_sub_norm_le ((1 - s ^ 2) ^ 2) (s ^ (2 * j + 1) * (1 + s ^ 2))
    linarith

lemma norm_off_le {s : ℂ} (hs : ‖s‖ ≤ 1 / 10) (j : ℕ) : ‖off s j‖ ≤ 1 / 100 := by
  unfold off
  rw [norm_pow, norm_pow]
  have h1 : ‖s‖ ^ (2 * j + 3) ≤ (1 / 10 : ℝ) ^ 3 := by
    calc ‖s‖ ^ (2 * j + 3) ≤ (1 / 10 : ℝ) ^ (2 * j + 3) := by gcongr
      _ ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc (‖s‖ ^ (2 * j + 3)) ^ 2 ≤ ((1 / 10 : ℝ) ^ 3) ^ 2 := by gcongr
    _ ≤ 1 / 100 := by norm_num

lemma norm_Qcont_step {s : ℂ} (hs : ‖s‖ ≤ 1 / 10) :
    ∀ k, (3 : ℝ) / 4 * ‖Qcont s k‖ ≤ ‖Qcont s (k + 1)‖ := by
  intro k
  induction k with
  | zero =>
      simp only [Qcont, norm_one, mul_one]
      linarith [norm_diag_ge hs 0]
  | succ k ih =>
      simp only [Qcont]
      have hd := norm_diag_ge hs (k + 1)
      have ha := norm_off_le hs k
      have htri := norm_sub_norm_le (diag s (k + 1) * Qcont s (k + 1)) (off s k * Qcont s k)
      rw [norm_mul, norm_mul] at htri
      have h1 : (4 / 5 : ℝ) * ‖Qcont s (k + 1)‖ ≤ ‖diag s (k + 1)‖ * ‖Qcont s (k + 1)‖ := by
        gcongr
      have h2 : ‖off s k‖ * ‖Qcont s k‖ ≤ (1 / 100) * ((4 / 3) * ‖Qcont s (k + 1)‖) := by
        have hq : ‖Qcont s k‖ ≤ (4 / 3 : ℝ) * ‖Qcont s (k + 1)‖ := by linarith
        gcongr
      linarith [norm_nonneg (Qcont s (k + 1))]

lemma norm_Qcont_ge {s : ℂ} (hs : ‖s‖ ≤ 1 / 10) (N : ℕ) :
    ((3 : ℝ) / 4) ^ N ≤ ‖Qcont s N‖ := by
  induction N with
  | zero => simp [Qcont]
  | succ N ih =>
      rw [pow_succ']
      calc (3 / 4 : ℝ) * (3 / 4 : ℝ) ^ N ≤ (3 / 4 : ℝ) * ‖Qcont s N‖ := by gcongr
        _ ≤ ‖Qcont s (N + 1)‖ := norm_Qcont_step hs N

lemma foldr_eq_div {s : ℂ} (hs : ‖s‖ ≤ 1 / 10) (N : ℕ) (hN : 1 ≤ N) :
    ∀ u : ℂ, ‖u‖ ≤ 2 →
      (List.range N).foldr (cfStep s) u =
        (Pcont s N - off s (N - 1) * Pcont s (N - 1) * u) /
        (Qcont s N - off s (N - 1) * Qcont s (N - 1) * u) := by
  induction N with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          intro u _
          have hrg : List.range 1 = [0] := rfl
          rw [hrg]
          simp only [List.foldr_cons, List.foldr_nil, cfStep, Pcont, Qcont,
            Nat.sub_self, mul_zero, zero_mul, sub_zero, mul_one, one_div]
      | succ m =>
          intro u hu
          have hstep_denom : (1 : ℝ) / 2 ≤ ‖diag s (m + 1) - off s (m + 1) * u‖ := by
            have hd := norm_diag_ge hs (m + 1)
            have ha := norm_off_le hs (m + 1)
            have htri := norm_sub_norm_le (diag s (m + 1)) (off s (m + 1) * u)
            rw [norm_mul] at htri
            have hmul : ‖off s (m + 1)‖ * ‖u‖ ≤ (1 / 100) * 2 := by gcongr
            linarith
          have hstep_ne : diag s (m + 1) - off s (m + 1) * u ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hstep_denom; linarith
          have hstep_norm : ‖cfStep s (m + 1) u‖ ≤ 2 := by
            unfold cfStep
            rw [norm_inv]
            exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
          rw [List.range_succ, List.foldr_append]
          simp only [List.foldr_cons, List.foldr_nil]
          rw [ih (Nat.succ_pos m) (cfStep s (m + 1) u) hstep_norm]
          simp only [Nat.add_sub_cancel, Pcont, Qcont, cfStep]
          set D := diag s (m + 1) - off s (m + 1) * u
          have hnum : (Pcont s (m + 1) - off s m * Pcont s m * D⁻¹) * D =
              diag s (m + 1) * Pcont s (m + 1) - off s m * Pcont s m -
              off s (m + 1) * Pcont s (m + 1) * u := by
            have hinv : D⁻¹ * D = 1 := inv_mul_cancel₀ hstep_ne
            calc (Pcont s (m + 1) - off s m * Pcont s m * D⁻¹) * D
                = Pcont s (m + 1) * D - off s m * Pcont s m * (D⁻¹ * D) := by ring
              _ = Pcont s (m + 1) * (diag s (m + 1) - off s (m + 1) * u) -
                  off s m * Pcont s m := by rw [hinv, mul_one]
              _ = diag s (m + 1) * Pcont s (m + 1) - off s m * Pcont s m -
                  off s (m + 1) * Pcont s (m + 1) * u := by ring
          have hden : (Qcont s (m + 1) - off s m * Qcont s m * D⁻¹) * D =
              diag s (m + 1) * Qcont s (m + 1) - off s m * Qcont s m -
              off s (m + 1) * Qcont s (m + 1) * u := by
            have hinv : D⁻¹ * D = 1 := inv_mul_cancel₀ hstep_ne
            calc (Qcont s (m + 1) - off s m * Qcont s m * D⁻¹) * D
                = Qcont s (m + 1) * D - off s m * Qcont s m * (D⁻¹ * D) := by ring
              _ = Qcont s (m + 1) * (diag s (m + 1) - off s (m + 1) * u) -
                  off s m * Qcont s m := by rw [hinv, mul_one]
              _ = diag s (m + 1) * Qcont s (m + 1) - off s m * Qcont s m -
                  off s (m + 1) * Qcont s (m + 1) * u := by ring
          have hden1_ne : Qcont s (m + 1) - off s m * Qcont s m * D⁻¹ ≠ 0 := by
            have hqpos : 0 < ‖Qcont s (m + 1)‖ := lt_of_lt_of_le (by positivity) (norm_Qcont_ge hs (m + 1))
            have hqstep := norm_Qcont_step hs m
            have ha := norm_off_le hs m
            have htri := norm_sub_norm_le (Qcont s (m + 1)) (off s m * Qcont s m * D⁻¹)
            rw [norm_mul, norm_mul] at htri
            have hDinv : ‖D⁻¹‖ ≤ 2 := by simpa [cfStep] using hstep_norm
            have hqm : ‖Qcont s m‖ ≤ (4 / 3 : ℝ) * ‖Qcont s (m + 1)‖ := by linarith
            have hprod : ‖off s m‖ * ‖Qcont s m‖ * ‖D⁻¹‖ ≤ (1 / 100) * ((4 / 3) * ‖Qcont s (m + 1)‖) * 2 := by
              gcongr
            intro h0
            rw [h0, norm_zero] at htri
            linarith
          have hden2_ne : diag s (m + 1) * Qcont s (m + 1) - off s m * Qcont s m -
              off s (m + 1) * Qcont s (m + 1) * u ≠ 0 := by
            have hqpos : 0 < ‖Qcont s (m + 2)‖ := lt_of_lt_of_le (by positivity) (norm_Qcont_ge hs (m + 2))
            have hqstep := norm_Qcont_step hs (m + 1)
            have ha := norm_off_le hs (m + 1)
            have htri := norm_sub_norm_le (Qcont s (m + 2)) (off s (m + 1) * Qcont s (m + 1) * u)
            rw [norm_mul, norm_mul] at htri
            have hqm : ‖Qcont s (m + 1)‖ ≤ (4 / 3 : ℝ) * ‖Qcont s (m + 2)‖ := by linarith
            have hprod : ‖off s (m + 1)‖ * ‖Qcont s (m + 1)‖ * ‖u‖ ≤
                (1 / 100) * ((4 / 3) * ‖Qcont s (m + 2)‖) * 2 := by gcongr
            intro h0
            have h0' : Qcont s (m + 2) - off s (m + 1) * Qcont s (m + 1) * u = 0 := h0
            rw [h0', norm_zero] at htri
            linarith
          rw [div_eq_div_iff hden1_ne hden2_ne]
          apply mul_right_cancel₀ hstep_ne
          linear_combination (Qcont s (m + 1) - off s m * Qcont s m * D⁻¹) *
            ((diag s (m + 1) * Pcont s (m + 1) - off s m * Pcont s m -
              off s (m + 1) * Pcont s (m + 1) * u) * (by ring : D - D = 0)) +
            (diag s (m + 1) * Qcont s (m + 1) - off s m * Qcont s m -
              off s (m + 1) * Qcont s (m + 1) * u) * hnum -
            (diag s (m + 1) * Pcont s (m + 1) - off s m * Pcont s m -
              off s (m + 1) * Pcont s (m + 1) * u) * hden

lemma cfC_eq_div {s : ℂ} (hs : ‖s‖ ≤ 1 / 10) {N : ℕ} (hN : 1 ≤ N) :
    cfC N s = (1 - s ^ 4) * Pcont s N / Qcont s N := by
  unfold cfC
  rw [foldr_eq_div hs N hN 0 (by simp)]
  simp only [mul_zero, sub_zero]
  ring

lemma continuant_error (s : ℂ) (y : ℕ → ℂ)
    (hy0 : diag s 0 * y 0 - off s 0 * y 1 = 1 - s ^ 4)
    (hy : ∀ j, diag s (j + 1) * y (j + 1) - off s (j + 1) * y (j + 2) = y j) :
    ∀ N : ℕ, Qcont s N * y 0 - (1 - s ^ 4) * Pcont s N =
      (∏ j ∈ Finset.range N, off s j) * y N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
      match N with
      | 0 => simp [Qcont, Pcont]
      | 1 =>
          simp only [Qcont, Pcont, mul_one, Finset.prod_range_one]
          linear_combination hy0
      | k + 2 =>
          have ih1 := ih (k + 1) (by omega)
          have ih0 := ih k (by omega)
          simp only [Qcont, Pcont]
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          rw [Finset.prod_range_succ] at ih1
          have hstep := hy k
          linear_combination diag s (k + 1) * ih1 - off s k * ih0 +
            (∏ x ∈ Finset.range k, off s x) * off s k * hstep

lemma prod_off_eq (s : ℂ) (N : ℕ) :
    ∏ j ∈ Finset.range N, off s j = s ^ (2 * N ^ 2 + 4 * N) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.prod_range_succ, ih]
      unfold off
      rw [← pow_mul, ← pow_add]
      congr 1; ring

-- Main case s != 0, ‖s‖ < 1 / 10
lemma main_nonzero {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 10) :
    ∃ v : ℂ,
      HasSum (fun n : ℕ => (OMA.S_oeis_a399659.a n : ℂ) * (s / (1 + s ^ 2)) ^ n) v ∧
      Tendsto (fun N => cfC N s) atTop (𝓝 v) := by
  have hs_le : ‖s‖ ≤ 1 / 10 := le_of_lt hs
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have h1s2_lb : (99 : ℝ) / 100 ≤ ‖1 + s ^ 2‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-s ^ 2)
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at htri
    have hs2 : ‖s‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by gcongr
    linarith
  have h1s2_ne : 1 + s ^ 2 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1s2_lb; linarith
  have h1ms2_lb : (99 : ℝ) / 100 ≤ ‖1 - s ^ 2‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (s ^ 2)
    rw [norm_one, norm_pow] at htri
    have hs2 : ‖s‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by gcongr
    linarith
  have h1ms2_ne : 1 - s ^ 2 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1ms2_lb; linarith
  set x : ℂ := s / (1 + s ^ 2)
  have hx0 : x ≠ 0 := div_ne_zero hs0 h1s2_ne
  have hx_le : ‖x‖ ≤ 1 / 9 := by
    rw [norm_div]
    calc ‖s‖ / ‖1 + s ^ 2‖ ≤ (1 / 10) / (99 / 100) := by gcongr
      _ ≤ 1 / 9 := by norm_num
  have hx3 : ‖x‖ < 1 / 3 := by linarith
  -- v = Hgf x 0
  refine ⟨Hgf x 0, ?_, ?_⟩
  · have hsum := (summable_Hn hx3 (u := 0) (by simp)).hasSum
    refine hsum.congr_fun (fun n => ?_)
    rw [Hn_zero, a_eq_p]
  · -- Mobius map u_mob z = (s^2 - z) / (s * (1 - z)) on closedBall 0 (‖s‖ / 2)
    let R : NNReal := ⟨‖s‖ / 2, by positivity⟩
    have hR_val : (R : ℝ) = ‖s‖ / 2 := rfl
    have hR_pos : (0 : NNReal) < R := by exact_mod_cast (half_pos hs_pos)
    let umob : ℂ → ℂ := fun z => (s ^ 2 - z) / (s * (1 - z))
    have humob_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) (R : ℝ), 1 - z ≠ 0 ∧ ‖umob z‖ < 1 := by
      intro z hz
      have hz_le : ‖z‖ ≤ ‖s‖ / 2 := by
        rw [Metric.mem_closedBall, dist_zero_right, hR_val] at hz; exact hz
      have h1z_lb : (19 : ℝ) / 20 ≤ ‖1 - z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) z
        rw [norm_one] at htri
        linarith
      have h1z_ne : 1 - z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h1z_lb; linarith
      refine ⟨h1z_ne, ?_⟩
      dsimp only [umob]
      rw [norm_div, norm_mul]
      have hnum : ‖s ^ 2 - z‖ ≤ ‖s‖ ^ 2 + ‖s‖ / 2 := by
        calc ‖s ^ 2 - z‖ ≤ ‖s ^ 2‖ + ‖z‖ := norm_sub_le _ _
          _ = ‖s‖ ^ 2 + ‖z‖ := by rw [norm_pow]
          _ ≤ ‖s‖ ^ 2 + ‖s‖ / 2 := by linarith
      have hden_pos : 0 < ‖s‖ * ‖1 - z‖ := mul_pos hs_pos (by linarith)
      rw [div_lt_one hden_pos]
      have h1 : ‖s‖ ^ 2 + ‖s‖ / 2 ≤ ‖s‖ * (3 / 5) := by nlinarith
      have h2 : ‖s‖ * (3 / 5) < ‖s‖ * ‖1 - z‖ := by nlinarith
      linarith
    let g : ℂ → ℂ := fun z => Hgf x (umob z)
    have hg_diff : DifferentiableOn ℂ g (Metric.closedBall 0 (R : ℝ)) := by
      have hu_diff : DifferentiableOn ℂ umob (Metric.closedBall 0 (R : ℝ)) := by
        intro z hz
        have h1z := (humob_bound z hz).1
        have hnum : DifferentiableAt ℂ (fun w : ℂ => s ^ 2 - w) z :=
          (differentiableAt_const _).sub differentiableAt_id
        have hden : DifferentiableAt ℂ (fun w : ℂ => s * (1 - w)) z :=
          (differentiableAt_const _).mul ((differentiableAt_const _).sub differentiableAt_id)
        exact (hnum.div hden (mul_ne_zero hs0 h1z)).differentiableWithinAt
      have hmaps : Set.MapsTo umob (Metric.closedBall 0 (R : ℝ)) (Metric.ball 0 1) := by
        intro z hz
        simpa [Metric.mem_ball] using (humob_bound z hz).2
      exact (Hgf_differentiableOn hx3).comp hu_diff hmaps
    have hg_fps := hg_diff.hasFPowerSeriesOnBall hR_pos
    let c : ℕ → ℂ := fun k => (cauchyPowerSeries g 0 (R : ℝ) k) (fun _ => 1)
    have hg_hasSum : ∀ z : ℂ, ‖z‖ < ‖s‖ / 2 → HasSum (fun k => c k * z ^ k) (g z) := by
      intro z hz
      have hmem : z ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
        rw [Metric.eball_coe, Metric.mem_ball, dist_zero_right, hR_val]
        exact hz
      have hsum := hg_fps.hasSum hmem
      simp only [zero_add] at hsum
      refine hsum.congr_fun (fun k => ?_)
      have hmap : (cauchyPowerSeries g 0 (R : ℝ) k) (fun _ => z) =
          (∏ _ : Fin k, z) • (cauchyPowerSeries g 0 (R : ℝ) k) (fun _ => 1) := by
        have := (cauchyPowerSeries g 0 (R : ℝ) k).map_smul_univ (fun _ : Fin k => z) (fun _ : Fin k => (1 : ℂ))
        simpa only [smul_eq_mul, mul_one] using this
      rw [hmap, Finset.prod_const, Finset.card_fin, smul_eq_mul, mul_comm]
    -- Functional equation for g(z) on ‖z‖ < ‖s‖ / 2
    have hg_feq : ∀ z : ℂ, ‖z‖ < ‖s‖ / 2 →
        z * (1 - s ^ 2) ^ 2 * g z + s * (s ^ 2 - z) * (1 - z) * g (s ^ 2 * z) +
        ((1 + s ^ 2) * (s ^ 2 - z) * (1 - z) - s ^ 2 * (1 - z) ^ 2 * Hgf x 0) = 0 := by
      intro z hz
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) (R : ℝ) := by
        rw [Metric.mem_closedBall, dist_zero_right, hR_val]; exact le_of_lt hz
      obtain ⟨h1z_ne, hu_lt⟩ := humob_bound z hz_cb
      have hfe := Hgf_func_eq hx0 hx_le (le_of_lt hu_lt)
      -- Check Mobius identity: x / (1 - x * umob z) = umob (s^2 * z)
      have h1s2z_ne : 1 - s ^ 2 * z ≠ 0 := by
        have hlt : ‖s ^ 2 * z‖ < 1 := by
          rw [norm_mul, norm_pow]; nlinarith
        intro h0
        have : s ^ 2 * z = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one] at hlt; linarith
      have h1xu_ne : 1 - x * umob z ≠ 0 := by
        have hlt : ‖x * umob z‖ < 1 := by
          rw [norm_mul]; nlinarith [norm_nonneg (umob z)]
        intro h0
        have : x * umob z = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one] at hlt; linarith
      have hmob : x / (1 - x * umob z) = umob (s ^ 2 * z) := by
        have hdenom_eq : 1 - x * umob z = (1 - s ^ 2 * z) / ((1 + s ^ 2) * (1 - z)) := by
          dsimp only [umob, x]
          field_simp [hs0, h1s2_ne, h1z_ne]
          ring
        rw [hdenom_eq]
        dsimp only [umob, x]
        field_simp [hs0, h1s2_ne, h1z_ne, h1s2z_ne]
      rw [hmob] at hfe
      -- Clear denominators from hfe
      set M : ℂ := s * (1 + s ^ 2) * (1 - z) ^ 2
      have hclear : (umob z - x * (umob z) ^ 2 - x) * M = -z * (1 - s ^ 2) ^ 2 := by
        dsimp only [umob, x, M]
        field_simp [hs0, h1s2_ne, h1z_ne]
        ring
      have hclear_r1 : umob z * M = (1 + s ^ 2) * (s ^ 2 - z) * (1 - z) := by
        dsimp only [umob, M]
        field_simp [hs0, h1z_ne]
      have hclear_r2 : x * M = s ^ 2 * (1 - z) ^ 2 := by
        dsimp only [x, M]
        field_simp [h1s2_ne]
      have hclear_r3 : x * umob z * M = s * (s ^ 2 - z) * (1 - z) := by
        dsimp only [umob, x, M]
        field_simp [hs0, h1s2_ne, h1z_ne]
      have hmul : ((umob z - x * (umob z) ^ 2 - x) * M) * Hgf x (umob z) =
          (umob z * M) - (x * M) * Hgf x 0 + (x * umob z * M) * Hgf x (umob (s ^ 2 * z)) := by
        have h := congrArg (· * M) hfe
        linear_combination h
      rw [hclear, hclear_r1, hclear_r2, hclear_r3] at hmul
      dsimp only [g]
      linear_combination -hmul
    -- Expand hg_feq as a power series in z to extract the coefficient recurrence
    let P0 : ℂ := s ^ 2 * (1 + s ^ 2 - Hgf x 0)
    let P1 : ℂ := -(1 + s ^ 2) ^ 2 + 2 * s ^ 2 * Hgf x 0
    let P2 : ℂ := 1 + s ^ 2 - s ^ 2 * Hgf x 0
    let err : ℕ → ℂ := fun k =>
      (match k with | 0 => 0 | k' + 1 => (1 - s ^ 2) ^ 2 * c k') +
      (s ^ 3 * (c k * (s ^ 2) ^ k)) +
      (match k with | 0 => 0 | k' + 1 => (-s * (1 + s ^ 2)) * (c k' * (s ^ 2) ^ k')) +
      (match k with | 0 => 0 | 1 => 0 | k' + 2 => s * (c k' * (s ^ 2) ^ k')) +
      (match k with | 0 => P0 | 1 => P1 | 2 => P2 | _ + 3 => 0)
    have herr_hasSum : ∀ z : ℂ, ‖z‖ < ‖s‖ / 2 → HasSum (fun k => err k * z ^ k) 0 := by
      intro z hz
      have hgz := hg_hasSum z hz
      have hs2z_lt : ‖s ^ 2 * z‖ < ‖s‖ / 2 := by
        rw [norm_mul, norm_pow]
        have hs2 : ‖s‖ ^ 2 < 1 := by nlinarith
        nlinarith [norm_nonneg z]
      have hgs2z : HasSum (fun k => (c k * (s ^ 2) ^ k) * z ^ k) (g (s ^ 2 * z)) := by
        refine (hg_hasSum (s ^ 2 * z) hs2z_lt).congr_fun (fun k => ?_)
        rw [mul_pow]; ring
      -- Term 1: z * (1 - s^2)^2 * g z
      have hT1 : HasSum (fun k => (match k with | 0 => 0 | k' + 1 => (1 - s ^ 2) ^ 2 * c k') * z ^ k)
          (z * (1 - s ^ 2) ^ 2 * g z) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, zero_mul, sub_zero]
        have hmul := hgz.mul_left (z * (1 - s ^ 2) ^ 2)
        refine hmul.congr_fun (fun k => ?_)
        rw [pow_succ]; ring
      -- Term 2: s^3 * g (s^2 * z)
      have hT2 : HasSum (fun k => (s ^ 3 * (c k * (s ^ 2) ^ k)) * z ^ k)
          (s ^ 3 * g (s ^ 2 * z)) := by
        have hmul := hgs2z.mul_left (s ^ 3)
        refine hmul.congr_fun (fun k => ?_); ring
      -- Term 3: -s * (1 + s^2) * z * g (s^2 * z)
      have hT3 : HasSum (fun k =>
          (match k with | 0 => 0 | k' + 1 => (-s * (1 + s ^ 2)) * (c k' * (s ^ 2) ^ k')) * z ^ k)
          (-s * (1 + s ^ 2) * z * g (s ^ 2 * z)) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, zero_mul, sub_zero]
        have hmul := hgs2z.mul_left (-s * (1 + s ^ 2) * z)
        refine hmul.congr_fun (fun k => ?_)
        rw [pow_succ]; ring
      -- Term 4: s * z^2 * g (s^2 * z)
      have hT4 : HasSum (fun k =>
          (match k with | 0 => 0 | 1 => 0 | k' + 2 => s * (c k' * (s ^ 2) ^ k')) * z ^ k)
          (s * z ^ 2 * g (s ^ 2 * z)) := by
        rw [← hasSum_nat_add_iff' 2]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, sub_zero]
        have hmul := hgs2z.mul_left (s * z ^ 2)
        refine hmul.congr_fun (fun k => ?_)
        rw [pow_add]; ring
      -- Term 5: P0 + P1 * z + P2 * z^2
      have hT5 : HasSum (fun k =>
          (match k with | 0 => P0 | 1 => P1 | 2 => P2 | _ + 3 => 0) * z ^ k)
          (P0 + P1 * z + P2 * z ^ 2) := by
        have h0 := hasSum_ite_eq 0 P0
        have h1 := hasSum_ite_eq 1 (P1 * z)
        have h2 := hasSum_ite_eq 2 (P2 * z ^ 2)
        refine ((h0.add h1).add h2).congr_fun (fun k => ?_)
        match k with
        | 0 => simp
        | 1 => simp
        | 2 => simp
        | _ + 3 => simp
      have hsum_all := (((hT1.add hT2).add hT3).add hT4).add hT5
      have hval :
          z * (1 - s ^ 2) ^ 2 * g z + s ^ 3 * g (s ^ 2 * z) +
          -s * (1 + s ^ 2) * z * g (s ^ 2 * z) + s * z ^ 2 * g (s ^ 2 * z) +
          (P0 + P1 * z + P2 * z ^ 2) = 0 := by
        have hfe := hg_feq z hz
        dsimp only [P0, P1, P2]
        linear_combination hfe
      rw [hval] at hsum_all
      refine hsum_all.congr_fun (fun k => ?_)
      simp only [err]; ring
    have herr0 : ∀ k, err k = 0 := eq_zero_of_hasSum_pow_eq_zero (half_pos hs_pos) herr_hasSum
    -- Define y 0 = Hgf x 0 and y k = (-1)^k * c k / ((1 - s^2) * s^(k^2 - 1)) for k >= 1
    let y : ℕ → ℂ := fun k =>
      if k = 0 then Hgf x 0
      else (-1 : ℂ) ^ k * c k / ((1 - s ^ 2) * s ^ (k ^ 2 - 1))
    have hc0_eq : Hgf x 0 = 1 + s ^ 2 + s * c 0 := by
      have h0 := herr0 0
      simp only [err, P0, pow_zero, mul_one, zero_add, add_zero] at h0
      have hfac : s ^ 2 * (1 + s ^ 2 + s * c 0 - Hgf x 0) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with hs2 | hres
      · exact absurd (eq_zero_of_pow_eq_zero hs2) hs0
      · exact (sub_eq_zero.mp hres).symm
    have hy0_rec : diag s 0 * y 0 - off s 0 * y 1 = 1 - s ^ 4 := by
      have h1 := herr0 1
      simp only [err, P1, pow_zero, pow_one, mul_one, add_zero] at h1
      have hy0 : y 0 = Hgf x 0 := by simp [y]
      have hy1 : y 1 = -c 1 / (1 - s ^ 2) := by simp [y]
      rw [hy0, hy1]
      unfold diag off
      simp only [↓reduceIte, mul_zero, zero_add]
      field_simp [h1ms2_ne]
      linear_combination s * h1 + ((1 - s ^ 2) * (1 - s ^ 2 - s) - 2 * s ^ 3) * hc0_eq
    have hy1_rec : diag s 1 * y 1 - off s 1 * y 2 = y 0 := by
      have h2 := herr0 2
      simp only [err, P2, pow_zero, pow_one, mul_one] at h2
      have hy0 : y 0 = Hgf x 0 := by simp [y]
      have hy1 : y 1 = -c 1 / (1 - s ^ 2) := by simp [y]
      have hy2 : y 2 = c 2 / ((1 - s ^ 2) * s ^ 3) := by
        simp only [y, OfNat.ofNat_ne_zero, ↓reduceIte]; norm_num
      rw [hy0, hy1, hy2]
      unfold diag off
      simp only [one_ne_zero, ↓reduceIte]
      have hmul : (1 - s ^ 2) * ((((1 - s ^ 2) ^ 2 - s ^ (2 * 1 + 1) * (1 + s ^ 2)) * (-c 1 / (1 - s ^ 2)) -
          (s ^ (2 * 1 + 3)) ^ 2 * (c 2 / ((1 - s ^ 2) * s ^ 3))) - Hgf x 0) = 0 := by
        have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs0
        field_simp [h1ms2_ne, hs3]
        linear_combination -s ^ 3 * h2 - s ^ 3 * hc0_eq
      rcases mul_eq_zero.mp hmul with h0 | hres
      · exact absurd h0 h1ms2_ne
      · exact sub_eq_zero.mp hres
    have hy_rec : ∀ j, diag s (j + 1) * y (j + 1) - off s (j + 1) * y (j + 2) = y j := by
      intro j
      cases j with
      | zero => exact hy1_rec
      | succ m =>
          have hm := herr0 (m + 3)
          simp only [err, add_zero] at hm
          have hpow1 : (s ^ 2) ^ (m + 3) = s ^ (2 * m + 6) :=
            (pow_mul s 2 (m + 3)).symm.trans (congrArg (s ^ ·) (by ring))
          have hpow2 : (s ^ 2) ^ (m + 2) = s ^ (2 * m + 4) :=
            (pow_mul s 2 (m + 2)).symm.trans (congrArg (s ^ ·) (by ring))
          have hpow3 : (s ^ 2) ^ (m + 1) = s ^ (2 * m + 2) :=
            (pow_mul s 2 (m + 1)).symm.trans (congrArg (s ^ ·) (by ring))
          rw [hpow1, hpow2, hpow3] at hm
          have hc_of_y : ∀ k, k ≠ 0 →
              c k = (-1 : ℂ) ^ k * (1 - s ^ 2) * s ^ (k ^ 2 - 1) * y k := by
            intro k hk
            simp only [y, hk, ↓reduceIte]
            have hne : (1 - s ^ 2) * s ^ (k ^ 2 - 1) ≠ 0 :=
              mul_ne_zero h1ms2_ne (pow_ne_zero _ hs0)
            have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
              rw [← mul_pow]; norm_num
            have hdiv : (-1 : ℂ) ^ k * (1 - s ^ 2) * s ^ (k ^ 2 - 1) *
                ((-1 : ℂ) ^ k * c k / ((1 - s ^ 2) * s ^ (k ^ 2 - 1))) =
                ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * c k := by
              field_simp [hne]
            rw [hdiv, hsign, one_mul]
          rw [hc_of_y (m + 1) (Nat.succ_ne_zero _),
              hc_of_y (m + 2) (Nat.succ_ne_zero _),
              hc_of_y (m + 3) (Nat.succ_ne_zero _)] at hm
          -- Factor out (-1)^(m+2) * (1 - s^2) * s^((m+2)^2 - 1)
          have hfac_ne : (-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * s ^ ((m + 2) ^ 2 - 1) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) h1ms2_ne) (pow_ne_zero _ hs0)
          have he1 : (m + 2) ^ 2 - 1 = m ^ 2 + 4 * m + 3 := by
            have : (m + 2) ^ 2 = (m ^ 2 + 4 * m + 3) + 1 := by ring
            omega
          have he2 : (m + 1) ^ 2 - 1 = m ^ 2 + 2 * m := by
            have : (m + 1) ^ 2 = (m ^ 2 + 2 * m) + 1 := by ring
            omega
          have he3 : (m + 3) ^ 2 - 1 = m ^ 2 + 6 * m + 8 := by
            have : (m + 3) ^ 2 = (m ^ 2 + 6 * m + 8) + 1 := by ring
            omega
          rw [he1] at hfac_ne
          rw [he1, he2, he3] at hm
          have hfactor :
              ((-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * s ^ (m ^ 2 + 4 * m + 3)) *
              (diag s (m + 2) * y (m + 2) - off s (m + 2) * y (m + 3) - y (m + 1)) = 0 := by
            unfold diag off
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            have hp_a : s ^ 3 * s ^ (m ^ 2 + 6 * m + 8) * s ^ (2 * m + 6) =
                s ^ (m ^ 2 + 4 * m + 3) * (s ^ (2 * (m + 2) + 3)) ^ 2 := by
              rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
            have hp_b : s * s ^ (m ^ 2 + 4 * m + 3) * s ^ (2 * m + 4) =
                s ^ (m ^ 2 + 4 * m + 3) * s ^ (2 * (m + 2) + 1) := by
              calc s * s ^ (m ^ 2 + 4 * m + 3) * s ^ (2 * m + 4)
                  = s ^ 1 * s ^ (m ^ 2 + 4 * m + 3) * s ^ (2 * m + 4) := by rw [pow_one]
                _ = s ^ (1 + (m ^ 2 + 4 * m + 3) + (2 * m + 4)) := by rw [← pow_add, ← pow_add]
                _ = s ^ ((m ^ 2 + 4 * m + 3) + (2 * (m + 2) + 1)) := by congr 1; ring
                _ = s ^ (m ^ 2 + 4 * m + 3) * s ^ (2 * (m + 2) + 1) := by rw [pow_add]
            have hp_c : s * s ^ (m ^ 2 + 2 * m) * s ^ (2 * m + 2) =
                s ^ (m ^ 2 + 4 * m + 3) := by
              calc s * s ^ (m ^ 2 + 2 * m) * s ^ (2 * m + 2)
                  = s ^ 1 * s ^ (m ^ 2 + 2 * m) * s ^ (2 * m + 2) := by rw [pow_one]
                _ = s ^ (1 + (m ^ 2 + 2 * m) + (2 * m + 2)) := by rw [← pow_add, ← pow_add]
                _ = s ^ (m ^ 2 + 4 * m + 3) := by congr 1; ring
            have hs_3 : (-1 : ℂ) ^ (m + 3) = -((-1 : ℂ) ^ (m + 2)) := by
              rw [pow_succ]; ring
            have hs_2 : (-1 : ℂ) ^ (m + 2) = -((-1 : ℂ) ^ (m + 1)) := by
              rw [pow_succ]; ring
            rw [hs_3] at hm
            calc ((-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * s ^ (m ^ 2 + 4 * m + 3)) *
                  (((1 - s ^ 2) ^ 2 - s ^ (2 * (m + 2) + 1) * (1 + s ^ 2)) * y (m + 2) -
                   (s ^ (2 * (m + 2) + 3)) ^ 2 * y (m + 3) - y (m + 1))
                = (1 - s ^ 2) ^ 2 * ((-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * s ^ (m ^ 2 + 4 * m + 3) * y (m + 2)) -
                  (-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * (1 + s ^ 2) * (s ^ (m ^ 2 + 4 * m + 3) * s ^ (2 * (m + 2) + 1)) * y (m + 2) -
                  (-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * (s ^ (m ^ 2 + 4 * m + 3) * (s ^ (2 * (m + 2) + 3)) ^ 2) * y (m + 3) -
                  (-1 : ℂ) ^ (m + 2) * (1 - s ^ 2) * s ^ (m ^ 2 + 4 * m + 3) * y (m + 1) := by ring
              _ = 0 := by
                  rw [← hp_a, ← hp_b, ← hp_c, hs_2]
                  rw [hs_2] at hm
                  linear_combination hm
          rcases mul_eq_zero.mp hfactor with hzero | hres
          · exact absurd hzero hfac_ne
          · exact sub_eq_zero.mp hres
    -- Apply continuant_error and show C N s -> Hgf x 0
    have herr_cont := continuant_error s y hy0_rec hy_rec
    -- Summability of c N * (s / 4)^N gives ‖c N‖ * (‖s‖ / 4)^N -> 0
    have hc_tendsto : Tendsto (fun N => ‖c N‖ * (‖s‖ / 4) ^ N) atTop (𝓝 0) := by
      have hsum := (hg_hasSum (s / 4) (by
        rw [norm_div, Complex.norm_ofNat]; linarith)).summable
      have hlim : Tendsto (fun N => ‖c N * (s / 4) ^ N‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
      refine hlim.congr (fun N => ?_)
      rw [norm_mul, norm_pow, norm_div, Complex.norm_ofNat]
    have hgeom_tendsto : Tendsto (fun N : ℕ => ((1 : ℝ) / 2) ^ N / ‖1 - s ^ 2‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((1 : ℝ) / 2) ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using h1.div_const ‖1 - s ^ 2‖
    have hprod_tendsto : Tendsto
        (fun N => (‖c N‖ * (‖s‖ / 4) ^ N) * (((1 : ℝ) / 2) ^ N / ‖1 - s ^ 2‖)) atTop (𝓝 0) := by
      simpa using hc_tendsto.mul hgeom_tendsto
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hprod_tendsto
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [norm_sub_rev, cfC_eq_div hs_le hN]
    have hq_ge : ((3 : ℝ) / 4) ^ N ≤ ‖Qcont s N‖ := norm_Qcont_ge hs_le N
    have hq_pos : 0 < ‖Qcont s N‖ := lt_of_lt_of_le (by positivity) hq_ge
    have hq_ne : Qcont s N ≠ 0 := norm_pos_iff.mp hq_pos
    have hdiff_eq : Hgf x 0 - (1 - s ^ 4) * Pcont s N / Qcont s N =
        ((-1 : ℂ) ^ N * s ^ (N ^ 2 + 4 * N + 1) * c N) / ((1 - s ^ 2) * Qcont s N) := by
      have h1 : Hgf x 0 - (1 - s ^ 4) * Pcont s N / Qcont s N =
          (Qcont s N * y 0 - (1 - s ^ 4) * Pcont s N) / Qcont s N := by
        have hy0 : y 0 = Hgf x 0 := by simp [y]
        rw [hy0]; field_simp [hq_ne]
      rw [h1, herr_cont N, prod_off_eq]
      have hN0 : N ≠ 0 := by omega
      simp only [y, hN0, ↓reduceIte]
      have hexp : 2 * N ^ 2 + 4 * N = (N ^ 2 + 4 * N + 1) + (N ^ 2 - 1) := by
        have hN2 : 1 ≤ N ^ 2 := by nlinarith
        omega
      rw [hexp, pow_add]
      have hsn_ne : s ^ (N ^ 2 - 1) ≠ 0 := pow_ne_zero _ hs0
      field_simp [h1ms2_ne, hq_ne, hsn_ne]
    rw [hdiff_eq, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
    have hexp2 : N ^ 2 + 4 * N + 1 = N + (N ^ 2 + 3 * N + 1) := by ring
    rw [hexp2, pow_add]
    have h1 : ‖s‖ ^ N * ‖s‖ ^ (N ^ 2 + 3 * N + 1) * ‖c N‖ / (‖1 - s ^ 2‖ * ‖Qcont s N‖) =
        (‖c N‖ * (‖s‖ / 4) ^ N) * ((4 : ℝ) ^ N * ‖s‖ ^ (N ^ 2 + 3 * N + 1) / ‖Qcont s N‖ / ‖1 - s ^ 2‖) := by
      rw [div_pow]
      field_simp
    rw [h1]
    gcongr
    have hbound : (4 : ℝ) ^ N * ‖s‖ ^ (N ^ 2 + 3 * N + 1) / ‖Qcont s N‖ ≤ ((1 : ℝ) / 2) ^ N := by
      have hspow : ‖s‖ ^ (N ^ 2 + 3 * N + 1) ≤ (1 / 10 : ℝ) ^ (4 * N) := by
        have hex : 4 * N ≤ N ^ 2 + 3 * N + 1 := by nlinarith
        calc ‖s‖ ^ (N ^ 2 + 3 * N + 1) ≤ (1 / 10 : ℝ) ^ (N ^ 2 + 3 * N + 1) := by gcongr
          _ ≤ (1 / 10 : ℝ) ^ (4 * N) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hex
      calc (4 : ℝ) ^ N * ‖s‖ ^ (N ^ 2 + 3 * N + 1) / ‖Qcont s N‖
          ≤ (4 : ℝ) ^ N * (1 / 10 : ℝ) ^ (4 * N) / ((3 / 4 : ℝ) ^ N) := by gcongr
        _ = ((4 : ℝ) * (1 / 10 : ℝ) ^ 4 / (3 / 4 : ℝ)) ^ N := by
            rw [pow_mul, ← mul_pow, ← div_pow]
        _ ≤ ((1 : ℝ) / 2) ^ N :=
            pow_le_pow_left₀ (by positivity) (by norm_num) N
    exact hbound

lemma main_zero :
    ∃ v : ℂ,
      HasSum (fun n : ℕ => (OMA.S_oeis_a399659.a n : ℂ) * ((0 : ℂ) / (1 + (0 : ℂ) ^ 2)) ^ n) v ∧
      Tendsto (fun N => cfC N 0) atTop (𝓝 v) := by
  refine ⟨1, ?_, ?_⟩
  · have h0 : (fun n : ℕ => (OMA.S_oeis_a399659.a n : ℂ) * ((0 : ℂ) / (1 + (0 : ℂ) ^ 2)) ^ n) =
        fun n => if n = 0 then (1 : ℂ) else 0 := by
      funext n
      cases n with
      | zero =>
          simp only [↓reduceIte, pow_zero, mul_one, a_eq_p, p, and_self, Nat.cast_one]
      | succ k =>
          simp
    rw [h0]
    exact hasSum_ite_eq 0 (1 : ℂ)
  · refine tendsto_atTop_of_eventually_const (i₀ := 1) (fun N hN => ?_)
    have hfold : ∀ m, ∀ u : ℂ, (List.range (m + 1)).foldr (cfStep 0) u = 1 := by
      intro m
      induction m with
      | zero => intro u; simp [cfStep, diag, off]
      | succ m ihm =>
          intro u
          rw [List.range_succ, List.foldr_append]
          simp only [List.foldr_cons, List.foldr_nil]
          exact ihm _
    unfold cfC
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [hfold m 0]
    norm_num

end OMA_A399659_H1

theorem OMA.solution : OMA.R_oeis_a399659_R1.H1 := by
  unfold OMA.R_oeis_a399659_R1.H1
  dsimp only
  have hmem : Metric.ball (0 : ℂ) (1 / 10) ∈ nhds (0 : ℂ) :=
    Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 10)
  refine Filter.mem_of_superset hmem (fun s hs => ?_)
  have hs_lt : ‖s‖ < 1 / 10 := by simpa [Metric.mem_ball] using hs
  by_cases hs0 : s = 0
  · subst hs0
    exact OMA_A399659_H1.main_zero
  · exact OMA_A399659_H1.main_nonzero hs0 hs_lt
