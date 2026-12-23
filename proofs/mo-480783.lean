import OMAStatements.S_mo_480783

namespace OMA.P_mo_480783

open OMA.S_mo_480783

universe u v

private lemma list_ofFn_succ_last {α : Type u} {n : Nat} (f : Fin (n + 1) → α) :
    List.ofFn f = List.ofFn (fun k : Fin n => f k.castSucc) ++ [f (Fin.last n)] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
    split <;> rename_i hlt
    · simp
    · have : i = n := by simp at hi1; omega
      subst this; rfl

-- ============================================================================
-- Part 1: LEM → (AxiomOfChoice ↔ Length2Det)
-- ============================================================================

private lemma part1 (hlem : LEM) : AxiomOfChoice.{u} ↔ Length2Det.{u} := by
  constructor
  · intro hac I X W
    rcases hlem (∀ i : I, ∃ x : X, W i x) with hall | hnot
    · right
      exact hac I X W hall
    · left
      rcases hlem (∃ i : I, ∀ x : X, ¬ W i x) with hex | hnoex
      · exact hex
      · exfalso
        apply hnot
        intro i
        rcases hlem (∃ x : X, W i x) with h | h
        · exact h
        · exfalso
          apply hnoex
          refine ⟨i, fun x hx => h ⟨x, hx⟩⟩
  · intro hdet I X P hall
    rcases hdet I X P with ⟨i, hno⟩ | ⟨f, hf⟩
    · exfalso
      rcases hall i with ⟨x, hx⟩
      exact hno x hx
    · exact ⟨f, hf⟩

-- ============================================================================
-- Part 2: At most one player has a winning weak quasistrategy
-- ============================================================================

private noncomputable def playRound {X : Type u} {Aux₁ Aux₂ : Type v}
    (σ : P1WeakQuasistrategy X Aux₁) (τ : P2WeakQuasistrategy X Aux₂) :
    Nat → List (Aux₁ × X × X) × List (X × Aux₂ × X) × (Nat → Aux₁) × (Nat → Aux₂) × (Nat → X)
  | 0 =>
    let r1 := Classical.choose (σ.ask_nonempty [])
    let x0 := σ.move [] r1
    let r2 := Classical.choose (τ.ask_nonempty [] x0)
    let y0 := τ.move [] x0 r2
    ([(r1, x0, y0)], [(x0, r2, y0)], fun _ => r1, fun _ => r2, fun m => if m = 0 then x0 else y0)
  | n + 1 =>
    let (h1, h2, f1, f2, p) := playRound σ τ n
    let r1 := Classical.choose (σ.ask_nonempty h1)
    let x := σ.move h1 r1
    let r2 := Classical.choose (τ.ask_nonempty h2 x)
    let y := τ.move h2 x r2
    (h1 ++ [(r1, x, y)], h2 ++ [(x, r2, y)],
     fun k => if k = n + 1 then r1 else f1 k,
     fun k => if k = n + 1 then r2 else f2 k,
     fun m => if m = 2 * (n + 1) then x else if m = 2 * (n + 1) + 1 then y else p m)

private lemma part2 (_hDC : DependentChoice.{max u v})
    (X : Type u) (W : (Nat → X) → Prop)
    (Aux₁ Aux₂ : Type v)
    (σ : P1WeakQuasistrategy X Aux₁) (τ : P2WeakQuasistrategy X Aux₂)
    (hσ : P1WQWinning W σ) (hτ : P2WQWinning W τ) : False := by
  let r1 : Nat → Aux₁ := fun n => (playRound σ τ n).2.2.1 n
  let r2 : Nat → Aux₂ := fun n => (playRound σ τ n).2.2.2.1 n
  let p : Nat → X := fun m => (playRound σ τ (m / 2)).2.2.2.2 m
  have hhist : ∀ n,
      (playRound σ τ n).1 = p1Hist r1 p (n + 1) ∧
      (playRound σ τ n).2.1 = p2Hist r2 p (n + 1) := by
    intro n
    induction n with
    | zero =>
      constructor
      · unfold p1Hist; rw [list_ofFn_succ_last]; rfl
      · unfold p2Hist; rw [list_ofFn_succ_last]; rfl
    | succ n ih =>
      rcases ih with ⟨ih1, ih2⟩
      have h1_r1 : r1 (n + 1) = Classical.choose (σ.ask_nonempty (playRound σ τ n).1) := by
        dsimp only [r1, playRound]; simp
      have h1_x : p (2 * (n + 1)) = σ.move (playRound σ τ n).1 (r1 (n + 1)) := by
        dsimp only [p]
        have hd : 2 * (n + 1) / 2 = n + 1 := by omega
        rw [hd]; dsimp only [playRound]; simp [h1_r1]
      have h1_r2 : r2 (n + 1) = Classical.choose (τ.ask_nonempty (playRound σ τ n).2.1 (p (2 * (n + 1)))) := by
        dsimp only [r2, playRound]; simp [h1_x, h1_r1]
      have h1_y : p (2 * (n + 1) + 1) = τ.move (playRound σ τ n).2.1 (p (2 * (n + 1))) (r2 (n + 1)) := by
        change (playRound σ τ ((2 * (n + 1) + 1) / 2)).2.2.2.2 (2 * (n + 1) + 1) = _
        have hd : (2 * (n + 1) + 1) / 2 = n + 1 := by omega
        rw [hd]; dsimp only [playRound]
        have hne : ¬ (2 * (n + 1) + 1 = 2 * (n + 1)) := by omega
        simp only [hne, ↓reduceIte]
        rw [h1_x, h1_r2, h1_x, h1_r1]
      constructor
      · unfold p1Hist; rw [list_ofFn_succ_last]
        dsimp only [playRound, Fin.val_castSucc, Fin.val_last]
        apply congrArg₂ List.append ih1
        rw [h1_r1, h1_x, h1_r1, h1_y, h1_x, h1_r2, h1_x, h1_r1]
      · unfold p2Hist; rw [list_ofFn_succ_last]
        dsimp only [playRound, Fin.val_castSucc, Fin.val_last]
        apply congrArg₂ List.append ih2
        rw [h1_r2, h1_x, h1_r1, h1_y, h1_x, h1_r2, h1_x, h1_r1]
  have hp1 : P1WQConsistent σ p := by
    refine ⟨r1, fun n => ?_⟩
    cases n with
    | zero =>
      change σ.ask [] (r1 0) ∧ p 0 = σ.move [] (r1 0)
      dsimp only [r1, p, playRound]
      exact ⟨Classical.choose_spec (σ.ask_nonempty []), rfl⟩
    | succ n =>
      rw [← (hhist n).1]
      have h1_r1 : r1 (n + 1) = Classical.choose (σ.ask_nonempty (playRound σ τ n).1) := by
        dsimp only [r1, playRound]; simp
      have h1_x : p (2 * (n + 1)) = σ.move (playRound σ τ n).1 (r1 (n + 1)) := by
        dsimp only [p]
        have hd : 2 * (n + 1) / 2 = n + 1 := by omega
        rw [hd]; dsimp only [playRound]; simp [h1_r1]
      exact ⟨h1_r1 ▸ Classical.choose_spec (σ.ask_nonempty (playRound σ τ n).1), h1_x⟩
  have hp2 : P2WQConsistent τ p := by
    refine ⟨r2, fun n => ?_⟩
    cases n with
    | zero =>
      change τ.ask [] (p 0) (r2 0) ∧ p 1 = τ.move [] (p 0) (r2 0)
      dsimp only [r2, p, playRound]
      exact ⟨Classical.choose_spec (τ.ask_nonempty [] _), rfl⟩
    | succ n =>
      rw [← (hhist n).2]
      have h1_r1 : r1 (n + 1) = Classical.choose (σ.ask_nonempty (playRound σ τ n).1) := by
        dsimp only [r1, playRound]; simp
      have h1_x : p (2 * (n + 1)) = σ.move (playRound σ τ n).1 (r1 (n + 1)) := by
        dsimp only [p]
        have hd : 2 * (n + 1) / 2 = n + 1 := by omega
        rw [hd]; dsimp only [playRound]; simp [h1_r1]
      have h1_r2 : r2 (n + 1) = Classical.choose (τ.ask_nonempty (playRound σ τ n).2.1 (p (2 * (n + 1)))) := by
        dsimp only [r2, playRound]; simp [h1_x, h1_r1]
      have h1_y : p (2 * (n + 1) + 1) = τ.move (playRound σ τ n).2.1 (p (2 * (n + 1))) (r2 (n + 1)) := by
        change (playRound σ τ ((2 * (n + 1) + 1) / 2)).2.2.2.2 (2 * (n + 1) + 1) = _
        have hd : (2 * (n + 1) + 1) / 2 = n + 1 := by omega
        rw [hd]; dsimp only [playRound]
        have hne : ¬ (2 * (n + 1) + 1 = 2 * (n + 1)) := by omega
        simp only [hne, ↓reduceIte]
        rw [h1_x, h1_r2, h1_x, h1_r1]
      exact ⟨h1_r2 ▸ Classical.choose_spec (τ.ask_nonempty (playRound σ τ n).2.1 (p (2 * (n + 1)))), h1_y⟩
  exact hτ p hp2 (hσ p hp1)

-- ============================================================================
-- Helper: Determinization of P1 / P2 Weak Quasistrategies
-- ============================================================================

private noncomputable def detP1Build {X : Type u} {Aux : Type v}
    (σ : P1WeakQuasistrategy X Aux) : List X → List (Aux × X × X)
  | [] => []
  | y :: ys =>
    let h := detP1Build σ ys
    let r := Classical.choose (σ.ask_nonempty h)
    let x := σ.move h r
    h ++ [(r, x, y)]

private noncomputable def detP1 {X : Type u} {Aux : Type v}
    (σ : P1WeakQuasistrategy X Aux) : P1Strategy X :=
  fun p2Moves =>
    let h := detP1Build σ p2Moves.reverse
    let r := Classical.choose (σ.ask_nonempty h)
    σ.move h r

private noncomputable def detP1Hist {X : Type u} {Aux : Type v}
    (σ : P1WeakQuasistrategy X Aux) (p : Nat → X) : Nat → List (Aux × X × X)
  | 0 => []
  | n + 1 =>
    let h := detP1Hist σ p n
    let r := Classical.choose (σ.ask_nonempty h)
    h ++ [(r, σ.move h r, p (2 * n + 1))]

private noncomputable def detP1Ref {X : Type u} {Aux : Type v}
    (σ : P1WeakQuasistrategy X Aux) (p : Nat → X) (n : Nat) : Aux :=
  Classical.choose (σ.ask_nonempty (detP1Hist σ p n))

private lemma detP1Build_eq {X : Type u} {Aux : Type v}
    (σ : P1WeakQuasistrategy X Aux) (p : Nat → X) (n : Nat) :
    detP1Build σ (List.ofFn (fun k : Fin n => p (2 * k.val + 1))).reverse = detP1Hist σ p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hrev : (List.ofFn (fun k : Fin (n + 1) => p (2 * k.val + 1))).reverse =
        p (2 * n + 1) :: (List.ofFn (fun k : Fin n => p (2 * k.val + 1))).reverse := by
      rw [list_ofFn_succ_last, List.reverse_append]
      rfl
    rw [hrev]
    dsimp only [detP1Build, detP1Hist]
    rw [ih]

private lemma detP1_consistent {X : Type u} {Aux : Type v}
    (σ : P1WeakQuasistrategy X Aux) (p : Nat → X) (hc : P1Consistent (detP1 σ) p) :
    P1WQConsistent σ p := by
  refine ⟨detP1Ref σ p, ?_⟩
  have hhist : ∀ n, p1Hist (detP1Ref σ p) p n = detP1Hist σ p n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold p1Hist
      rw [list_ofFn_succ_last]
      dsimp only [detP1Hist, Fin.val_castSucc, Fin.val_last]
      apply congrArg₂ List.append ih
      have hmove : p (2 * n) = σ.move (detP1Hist σ p n) (detP1Ref σ p n) := by
        have h1 := hc n
        unfold detP1 at h1
        rw [detP1Build_eq] at h1
        exact h1
      rw [hmove]
      rfl
  intro n
  rw [hhist n]
  refine ⟨Classical.choose_spec (σ.ask_nonempty (detP1Hist σ p n)), ?_⟩
  have h1 := hc n
  unfold detP1 at h1
  rw [detP1Build_eq] at h1
  exact h1

private noncomputable def detP2Build {X : Type u} {Aux : Type v}
    (τ : P2WeakQuasistrategy X Aux) : List X → List (X × Aux × X)
  | [] => []
  | x :: xs =>
    let h := detP2Build τ xs
    let r := Classical.choose (τ.ask_nonempty h x)
    let y := τ.move h x r
    h ++ [(x, r, y)]

private noncomputable def detP2 {X : Type u} {Aux : Type v} (x0 : X)
    (τ : P2WeakQuasistrategy X Aux) : P2Strategy X :=
  fun p1Moves =>
    match p1Moves.reverse with
    | [] => x0
    | x :: xs =>
      let h := detP2Build τ xs
      let r := Classical.choose (τ.ask_nonempty h x)
      τ.move h x r

private noncomputable def detP2Hist {X : Type u} {Aux : Type v}
    (τ : P2WeakQuasistrategy X Aux) (p : Nat → X) : Nat → List (X × Aux × X)
  | 0 => []
  | n + 1 =>
    let h := detP2Hist τ p n
    let r := Classical.choose (τ.ask_nonempty h (p (2 * n)))
    h ++ [(p (2 * n), r, τ.move h (p (2 * n)) r)]

private noncomputable def detP2Ref {X : Type u} {Aux : Type v}
    (τ : P2WeakQuasistrategy X Aux) (p : Nat → X) (n : Nat) : Aux :=
  Classical.choose (τ.ask_nonempty (detP2Hist τ p n) (p (2 * n)))

private lemma detP2Build_eq {X : Type u} {Aux : Type v}
    (τ : P2WeakQuasistrategy X Aux) (p : Nat → X) (n : Nat) :
    detP2Build τ (List.ofFn (fun k : Fin n => p (2 * k.val))).reverse = detP2Hist τ p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hrev : (List.ofFn (fun k : Fin (n + 1) => p (2 * k.val))).reverse =
        p (2 * n) :: (List.ofFn (fun k : Fin n => p (2 * k.val))).reverse := by
      rw [list_ofFn_succ_last, List.reverse_append]
      rfl
    rw [hrev]
    dsimp only [detP2Build, detP2Hist]
    rw [ih]

private lemma detP2_consistent {X : Type u} {Aux : Type v} (x0 : X)
    (τ : P2WeakQuasistrategy X Aux) (p : Nat → X) (hc : P2Consistent (detP2 x0 τ) p) :
    P2WQConsistent τ p := by
  refine ⟨detP2Ref τ p, ?_⟩
  have hhist : ∀ n, p2Hist (detP2Ref τ p) p n = detP2Hist τ p n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold p2Hist
      rw [list_ofFn_succ_last]
      dsimp only [detP2Hist, Fin.val_castSucc, Fin.val_last]
      apply congrArg₂ List.append ih
      have hmove : p (2 * n + 1) = τ.move (detP2Hist τ p n) (p (2 * n)) (detP2Ref τ p n) := by
        have h1 := hc n
        unfold detP2 at h1
        have hrev : (List.ofFn (fun k : Fin (n + 1) => p (2 * k.val))).reverse =
            p (2 * n) :: (List.ofFn (fun k : Fin n => p (2 * k.val))).reverse := by
          rw [list_ofFn_succ_last, List.reverse_append]; rfl
        rw [hrev] at h1
        dsimp only at h1
        rw [detP2Build_eq] at h1
        exact h1
      rw [hmove]
      rfl
  intro n
  rw [hhist n]
  refine ⟨Classical.choose_spec (τ.ask_nonempty (detP2Hist τ p n) (p (2 * n))), ?_⟩
  have h1 := hc n
  unfold detP2 at h1
  have hrev : (List.ofFn (fun k : Fin (n + 1) => p (2 * k.val))).reverse =
      p (2 * n) :: (List.ofFn (fun k : Fin n => p (2 * k.val))).reverse := by
    rw [list_ofFn_succ_last, List.reverse_append]; rfl
  rw [hrev] at h1
  dsimp only at h1
  rw [detP2Build_eq] at h1
  exact h1

-- ============================================================================
-- Part 3: WeakQuasidetOn Nat → AxiomOfDeterminacy
-- ============================================================================

private lemma part3 (_hDC : DependentChoice.{v}) (hWQD : WeakQuasidetOn.{0, v} Nat) :
    AxiomOfDeterminacy := by
  intro W
  rcases hWQD W with ⟨Aux, σ, hσ⟩ | ⟨Aux, τ, hτ⟩
  · left
    exact ⟨detP1 σ, fun p hc => hσ p (detP1_consistent σ p hc)⟩
  · right
    exact ⟨detP2 0 τ, fun p hc => hτ p (detP2_consistent 0 τ p hc)⟩

-- ============================================================================
-- Part 4 Helpers: Wrapping, Pairing, Countable Unions, and Interleaving
-- ============================================================================

private def wrapP1 {X : Type u} (s : P1Strategy X) : P1WeakQuasistrategy X PUnit.{v + 1} where
  ask _ _ := True
  ask_nonempty _ := ⟨PUnit.unit, trivial⟩
  move h _ := s (h.map (fun t => t.2.2))

private lemma wrapP1_consistent {X : Type u} (s : P1Strategy X) (p : Nat → X)
    (hc : P1WQConsistent (wrapP1.{u, v} s) p) : P1Consistent s p := by
  rcases hc with ⟨r, hr⟩
  intro n
  have h := (hr n).2
  dsimp only [wrapP1, p1Hist] at h
  rw [List.map_ofFn] at h
  exact h

private def wrapP2 {X : Type u} (t : P2Strategy X) : P2WeakQuasistrategy X PUnit.{v + 1} where
  ask _ _ _ := True
  ask_nonempty _ _ := ⟨PUnit.unit, trivial⟩
  move h x _ := t (h.map (fun u => u.1) ++ [x])

private lemma wrapP2_consistent {X : Type u} (t : P2Strategy X) (p : Nat → X)
    (hc : P2WQConsistent (wrapP2.{u, v} t) p) : P2Consistent t p := by
  rcases hc with ⟨r, hr⟩
  intro n
  have h := (hr n).2
  dsimp only [wrapP2, p2Hist] at h
  rw [List.map_ofFn] at h
  have hof : List.ofFn (fun k : Fin (n + 1) => p (2 * k.val)) =
      List.ofFn (fun k : Fin n => p (2 * k.val)) ++ [p (2 * n)] := list_ofFn_succ_last _
  rw [hof]
  exact h

private def unpair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let p := unpair n
    match p.1 with
    | 0 => (p.2 + 1, 0)
    | a + 1 => (a, p.2 + 1)

private def pair (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

private lemma pair_zero_succ (a : Nat) : pair (a + 1) 0 = pair 0 a + 1 := by
  unfold pair
  rw [Nat.add_zero, Nat.zero_add, Nat.add_zero]
  have h1 : (a + 1) * (a + 1 + 1) = a * (a + 1) + 2 * (a + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    omega
  rw [h1]
  omega

private lemma pair_succ_right (a b : Nat) : pair a (b + 1) = pair (a + 1) b + 1 := by
  unfold pair
  have h : a + (b + 1) = a + 1 + b := by omega
  rw [h]
  omega

private lemma unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  induction s : a + b generalizing a b with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | succ s ihs =>
    induction b generalizing a with
    | zero =>
      cases a with
      | zero => omega
      | succ a =>
        rw [pair_zero_succ]
        dsimp only [unpair]
        rw [ihs 0 a (by omega)]
    | succ b ihb =>
      rw [pair_succ_right]
      dsimp only [unpair]
      rw [ihb (a + 1) (by omega)]

private lemma le_pair_left (a b : Nat) : a ≤ pair a b := by
  unfold pair
  have h : 2 * a ≤ (a + b) * (a + b + 1) := by
    have h1 : a ≤ a + b := by omega
    have h2 : 2 ≤ a + b + 1 ∨ a = 0 := by omega
    rcases h2 with h2 | rfl
    · exact Nat.le_trans (Nat.mul_le_mul_left 2 h1)
        (by rw [Nat.mul_comm 2 (a + b)]; exact Nat.mul_le_mul_left (a + b) h2)
    · simp
  omega

private lemma le_pair_right (a b : Nat) : b ≤ pair a b := by
  unfold pair; omega

private lemma pair_lt_succ_right (a b : Nat) : pair a b < pair a (b + 1) := by
  unfold pair
  have h1 : (a + b) * (a + b + 1) ≤ (a + (b + 1)) * (a + (b + 1) + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

private lemma pair_lt_of_lt (k t j : Nat) (h : t < j) : pair k t < pair k j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases htj : t = j
    · subst htj; exact pair_lt_succ_right k t
    · exact Nat.lt_trans (ih (by omega)) (pair_lt_succ_right k j)

private def emptyEnum {X : Type u} : CountableEnum X := fun _ => none

private def singletonEnum {X : Type u} (x : X) : CountableEnum X := fun _ => some x

private def binUnion {X : Type u} (c1 c2 : CountableEnum X) : CountableEnum X :=
  fun n => if n % 2 = 0 then c1 (n / 2) else c2 (n / 2)

private lemma mem_binUnion {X : Type u} {x : X} {c1 c2 : CountableEnum X} :
    memCountable x (binUnion c1 c2) ↔ memCountable x c1 ∨ memCountable x c2 := by
  constructor
  · rintro ⟨n, hn⟩
    unfold binUnion at hn
    by_cases he : n % 2 = 0
    · simp only [he, ↓reduceIte] at hn
      exact Or.inl ⟨n / 2, hn⟩
    · simp only [he, ↓reduceIte] at hn
      exact Or.inr ⟨n / 2, hn⟩
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · refine ⟨2 * n, ?_⟩
      unfold binUnion
      have h2 : 2 * n / 2 = n := by omega
      simp [h2, hn]
    · refine ⟨2 * n + 1, ?_⟩
      unfold binUnion
      have h2 : (2 * n + 1) / 2 = n := by omega
      simp [h2, hn]

private def listUnion {X : Type u} : List (CountableEnum X) → CountableEnum X
  | [] => emptyEnum
  | c :: cs => binUnion c (listUnion cs)

private lemma mem_listUnion {X : Type u} {x : X} {L : List (CountableEnum X)} :
    memCountable x (listUnion L) ↔ ∃ c ∈ L, memCountable x c := by
  induction L with
  | nil =>
    constructor
    · rintro ⟨n, hn⟩; cases hn
    · rintro ⟨c, hc, _⟩; cases hc
  | cons c cs ih =>
    dsimp only [listUnion]
    rw [mem_binUnion, ih]
    constructor
    · rintro (h | ⟨c', hc', hx⟩)
      · exact ⟨c, List.mem_cons_self .., h⟩
      · exact ⟨c', List.mem_cons_of_mem c hc', hx⟩
    · rintro ⟨c', hc', hx⟩
      rcases List.mem_cons.mp hc' with rfl | hcs
      · exact Or.inl hx
      · exact Or.inr ⟨c', hcs, hx⟩

private lemma playUnion_isCountable {X : Type u} (p : Nat → CountableEnum X) :
    IsCountableSub (playUnion p) := by
  refine ⟨fun n => let q := unpair n; p q.1 q.2, fun x => ?_⟩
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨pair a b, ?_⟩
    dsimp only
    rw [unpair_pair]
    exact hab
  · rintro ⟨n, hn⟩
    exact ⟨(unpair n).1, (unpair n).2, hn⟩

-- Interleaving master strategy given a family of strategies that may inspect the master prefix
-- At round 0: plays emptyEnum.
-- At round n + 1: given master prefix `pref` of length 2*(n+1) (i.e. [p 0, p 1, ..., p (2n+1)]),
-- let (k, j) = unpair n, and play `strat k pref (subP2Moves k j pref)`.
private def subP2Moves {X : Type u} (k j : Nat) (pref : List (CountableEnum X)) :
    List (CountableEnum X) :=
  List.ofFn (fun t : Fin j => listUnion (pref.take (2 * (pair k t.val + 1) + 2)))

-- Build master prefix [p 0, p 1, ..., p (2n - 1)] from P2's moves [p 1, p 3, ..., p (2n - 1)]
private def masterBuild {X : Type u}
    (step : Nat → List (CountableEnum X) → CountableEnum X) :
    List (CountableEnum X) → List (CountableEnum X)
  | [] => []
  | y :: ys =>
    let pref := masterBuild step ys
    let x := step ys.length pref
    pref ++ [x, y]

private def masterStrat {X : Type u}
    (step : Nat → List (CountableEnum X) → CountableEnum X) :
    P1Strategy (CountableEnum X) :=
  fun p2Moves => step p2Moves.length (masterBuild step p2Moves.reverse)

private lemma masterBuild_eq {X : Type u}
    (step : Nat → List (CountableEnum X) → CountableEnum X)
    (p : Nat → CountableEnum X) (hc : P1Consistent (masterStrat step) p) (n : Nat) :
    masterBuild step (List.ofFn (fun k : Fin n => p (2 * k.val + 1))).reverse =
      List.ofFn (fun m : Fin (2 * n) => p m.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hrev : (List.ofFn (fun k : Fin (n + 1) => p (2 * k.val + 1))).reverse =
        p (2 * n + 1) :: (List.ofFn (fun k : Fin n => p (2 * k.val + 1))).reverse := by
      rw [list_ofFn_succ_last, List.reverse_append]; rfl
    rw [hrev]
    dsimp only [masterBuild]
    rw [ih]
    have hlen : (List.ofFn (fun k : Fin n => p (2 * k.val + 1))).reverse.length = n := by
      simp
    have hmove : step n (List.ofFn (fun m : Fin (2 * n) => p m.val)) = p (2 * n) := by
      have h1 := hc n
      unfold masterStrat at h1
      rw [ih] at h1
      simp only [List.length_ofFn] at h1
      exact h1.symm
    rw [hlen, hmove]
    have hof1 : List.ofFn (fun m : Fin (2 * (n + 1)) => p m.val) =
        List.ofFn (fun m : Fin (2 * n + 1) => p m.val) ++ [p (2 * n + 1)] := list_ofFn_succ_last _
    have hof2 : List.ofFn (fun m : Fin (2 * n + 1) => p m.val) =
        List.ofFn (fun m : Fin (2 * n) => p m.val) ++ [p (2 * n)] := list_ofFn_succ_last _
    rw [hof1, hof2, List.append_assoc]
    rfl

private lemma list_take_ofFn {α : Type u} (f : Nat → α) (m n : Nat) (h : m ≤ n) :
    (List.ofFn (fun k : Fin n => f k.val)).take m = List.ofFn (fun k : Fin m => f k.val) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi1 hi2
    simp

-- ============================================================================
-- Part 4: Full Proof of All 6 Ultrafilter Properties
-- ============================================================================

private noncomputable def dcChain {α : Type u} {R : α → α → Prop}
    (hR : ∀ a : α, ∃ b : α, R a b) (a0 : α) : Nat → α
  | 0 => a0
  | n + 1 => Classical.choose (hR (dcChain hR a0 n))

private lemma dc_from_choice : DependentChoice.{u} := fun _ _ hR a0 =>
  ⟨dcChain hR a0, rfl, fun n => Classical.choose_spec (hR (dcChain hR a0 n))⟩

private lemma part4 (X : Type u)
    (_hDC : DependentChoice.{max u (v + 1)})
    (hWQD : WeakQuasidetOn.{u, v} (CountableEnum X)) :
    let U := WQUltrafilter.{u, v} X
    (¬ U (fun _ => False) ∧ U (fun _ => True)) ∧
    (∀ S T : (X → Prop) → Prop,
      (∀ A : X → Prop, IsCountableSub A → S A → T A) → U S → U T) ∧
    (∀ S : (X → Prop) → Prop,
      (U S ∨ U (fun A => ¬ S A)) ∧ ¬ (U S ∧ U (fun A => ¬ S A))) ∧
    (∀ x : X, U (fun A => A x)) ∧
    (∀ S : Nat → (X → Prop) → Prop,
      (∀ k : Nat, U (S k)) → U (fun A => ∀ k : Nat, S k A)) ∧
    (∀ S : X → (X → Prop) → Prop,
      (∀ x : X, U (S x)) → U (fun A => ∀ x : X, A x → S x A)) := by
  have hno_both : ∀ (W : (Nat → CountableEnum X) → Prop) (Aux₁ Aux₂ : Type v)
      (σ : P1WeakQuasistrategy (CountableEnum X) Aux₁)
      (τ : P2WeakQuasistrategy (CountableEnum X) Aux₂),
      P1WQWinning W σ → P2WQWinning W τ → False :=
    fun W Aux₁ Aux₂ σ τ hσ hτ => part2 dc_from_choice (CountableEnum X) W Aux₁ Aux₂ σ τ hσ hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (4.1) ¬ U False ∧ U True
    constructor
    · rintro ⟨Aux, σ, hσ⟩
      let τ : P2WeakQuasistrategy (CountableEnum X) PUnit.{v + 1} :=
        wrapP2 (fun _ => emptyEnum)
      exact hno_both (UnionPayoff (fun _ => False)) Aux PUnit.{v + 1} σ τ hσ (fun _ _ h => h)
    · exact ⟨PUnit.{v + 1}, wrapP1 (fun _ => emptyEnum), fun _ _ => trivial⟩
  · -- (4.2) Monotonicity
    rintro S T hST ⟨Aux, σ, hσ⟩
    exact ⟨Aux, σ, fun p hp => hST (playUnion p) (playUnion_isCountable p) (hσ p hp)⟩
  · -- (4.3) Ultrafilter: (U S ∨ U (¬ S)) ∧ ¬ (U S ∧ U (¬ S))
    intro S
    constructor
    · rcases hWQD (UnionPayoff S) with ⟨Aux, σ, hσ⟩ | ⟨Aux, τ, hτ⟩
      · exact Or.inl ⟨Aux, σ, hσ⟩
      · right
        -- Convert P2 winning strategy τ for S into P1 winning strategy for ¬ S
        let t : P2Strategy (CountableEnum X) := detP2 emptyEnum τ
        let s : P1Strategy (CountableEnum X) := fun p2s =>
          match p2s with
          | [] => emptyEnum
          | _ => t p2s
        refine ⟨PUnit.{v + 1}, wrapP1 s, fun p hp => ?_⟩
        have hc : P1Consistent s p := wrapP1_consistent s p hp
        let p' : Nat → CountableEnum X := fun m => p (m + 1)
        have hpc : P2Consistent t p' := by
          intro n
          have h1 := hc (n + 1)
          have hne : List.ofFn (fun k : Fin (n + 1) => p (2 * k.val + 1)) ≠ [] := by
            intro h; have := congrArg List.length h; simp at this
          dsimp only [s] at h1
          cases hlist : List.ofFn (fun k : Fin (n + 1) => p (2 * k.val + 1)) with
          | nil => exact absurd hlist hne
          | cons hd tl =>
            rw [hlist] at h1
            dsimp only at h1
            rw [← hlist] at h1
            have heq : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
            dsimp only [p']
            rw [← hlist, ← heq]
            exact h1
        have hnotS : ¬ UnionPayoff S p' := hτ p' (detP2_consistent emptyEnum τ p' hpc)
        have hunion : playUnion p' = playUnion p := by
          funext x
          apply propext
          constructor
          · rintro ⟨n, hn⟩; exact ⟨n + 1, hn⟩
          · rintro ⟨n, hn⟩
            cases n with
            | zero =>
              have hp0 : p 0 = emptyEnum := hc 0
              rw [hp0] at hn
              rcases hn with ⟨m, hm⟩; cases hm
            | succ n => exact ⟨n, hn⟩
        unfold UnionPayoff at hnotS ⊢
        rwa [← hunion]
    · rintro ⟨⟨Aux1, σ1, hσ1⟩, ⟨Aux2, σ2, hσ2⟩⟩
      -- Convert P1 winning strategy σ2 for ¬ S into P2 winning strategy for S
      let s2 : P1Strategy (CountableEnum X) := detP1 σ2
      let t2 : P2Strategy (CountableEnum X) := fun p1s =>
        match p1s with
        | [] => emptyEnum
        | [_] => s2 []
        | x0 :: x1 :: rest => s2 (binUnion x0 x1 :: rest)
      have hτ2 : P2WQWinning (UnionPayoff S) (wrapP2.{u, v} t2) := by
        intro p hp
        have hc : P2Consistent t2 p := wrapP2_consistent t2 p hp
        let p' : Nat → CountableEnum X := fun m =>
          if m = 1 then binUnion (p 0) (p 2) else p (m + 1)
        have hpc : P1Consistent s2 p' := by
          intro n
          cases n with
          | zero =>
            have h0 := hc 0
            dsimp only [t2, p'] at h0 ⊢
            exact h0
          | succ n =>
            have hn := hc (n + 1)
            have hof : List.ofFn (fun k : Fin (n + 2) => p (2 * k.val)) =
                p 0 :: p 2 :: List.ofFn (fun k : Fin n => p (2 * (k.val + 2))) := by
              rw [List.ofFn_succ, List.ofFn_succ]; rfl
            rw [hof] at hn
            dsimp only [t2] at hn
            have hof' : List.ofFn (fun k : Fin (n + 1) => p' (2 * k.val + 1)) =
                binUnion (p 0) (p 2) :: List.ofFn (fun k : Fin n => p (2 * (k.val + 2))) := by
              rw [List.ofFn_succ]
              apply congrArg (binUnion (p 0) (p 2) :: ·)
              apply List.ext_getElem
              · simp
              · intro i hi1 hi2
                rw [List.getElem_ofFn, List.getElem_ofFn]
                dsimp only [p', Fin.val_succ]
                have hne : 2 * (i + 1) + 1 ≠ 1 := by omega
                rw [if_neg hne]
                congr 1
            rw [hof']
            have hne : 2 * (n + 1) ≠ 1 := by omega
            dsimp only [p']
            simp only [hne, ↓reduceIte]
            exact hn
        have hnotS : ¬ S (playUnion p') := hσ2 p' (detP1_consistent σ2 p' hpc)
        have hunion : playUnion p' = playUnion p := by
          funext x
          apply propext
          constructor
          · rintro ⟨m, hm⟩
            dsimp only [p'] at hm
            by_cases hm1 : m = 1
            · simp only [hm1, ↓reduceIte] at hm
              rcases mem_binUnion.mp hm with h0 | h2
              · exact ⟨0, h0⟩
              · exact ⟨2, h2⟩
            · simp only [hm1, ↓reduceIte] at hm
              exact ⟨m + 1, hm⟩
          · rintro ⟨m, hm⟩
            cases m with
            | zero => exact ⟨1, by dsimp only [p']; exact mem_binUnion.mpr (Or.inl hm)⟩
            | succ m =>
              cases m with
              | zero => exact ⟨0, by dsimp only [p']; exact hm⟩
              | succ m =>
                cases m with
                | zero => exact ⟨1, by dsimp only [p']; exact mem_binUnion.mpr (Or.inr hm)⟩
                | succ m =>
                  refine ⟨m + 2, ?_⟩
                  dsimp only [p']
                  have hne : m + 2 ≠ 1 := by omega
                  simp only [hne, ↓reduceIte]
                  exact hm
        unfold UnionPayoff
        rwa [← hunion]
      exact hno_both (UnionPayoff S) Aux1 PUnit.{v + 1} σ1 (wrapP2 t2) hσ1 hτ2
  · -- (4.4) Fineness: ∀ x, U (fun A => A x)
    intro x
    refine ⟨PUnit.{v + 1}, wrapP1 (fun _ => singletonEnum x), fun p hp => ?_⟩
    have hc := wrapP1_consistent (fun _ => singletonEnum x) p hp
    refine ⟨0, 0, ?_⟩
    rw [hc 0]
    rfl
  · -- (4.5) Countable completeness
    intro S hS
    let strat : Nat → P1Strategy (CountableEnum X) := fun k =>
      detP1 (Classical.choose (Classical.choose_spec (hS k)))
    let step : Nat → List (CountableEnum X) → CountableEnum X := fun n pref =>
      match n with
      | 0 => emptyEnum
      | n' + 1 =>
        let (k, j) := unpair n'
        strat k (subP2Moves k j pref)
    refine ⟨PUnit.{v + 1}, wrapP1 (masterStrat step), fun p hp => ?_⟩
    have hc : P1Consistent (masterStrat step) p := wrapP1_consistent (masterStrat step) p hp
    intro k
    let pk : Nat → CountableEnum X := fun m =>
      if m % 2 = 0 then p (2 * (pair k (m / 2) + 1))
      else listUnion (List.ofFn (fun i : Fin (2 * (pair k (m / 2) + 1) + 2) => p i.val))
    have hpk_odd : ∀ t, pk (2 * t + 1) = listUnion (List.ofFn (fun i : Fin (2 * (pair k t + 1) + 2) => p i.val)) := by
      intro t
      dsimp only [pk]
      have hodd : ¬ ((2 * t + 1) % 2 = 0) := by omega
      simp only [hodd, ↓reduceIte]
      generalize hq : (2 * t + 1) / 2 = q
      have hqt : q = t := by omega
      subst hqt; rfl
    have hpk_cons : P1Consistent (strat k) pk := by
      intro j
      have h1 := hc (pair k j + 1)
      unfold masterStrat at h1
      rw [masterBuild_eq step p hc (pair k j + 1)] at h1
      simp only [List.length_ofFn] at h1
      dsimp only [step] at h1
      rw [unpair_pair] at h1
      have hpk_even : pk (2 * j) = p (2 * (pair k j + 1)) := by
        dsimp only [pk]
        have hev : (2 * j) % 2 = 0 := by omega
        have hdiv : 2 * j / 2 = j := by omega
        simp only [hev, hdiv, ↓reduceIte]
      rw [hpk_even, h1]
      congr 1
      unfold subP2Moves
      apply List.ext_getElem
      · simp
      · intro t ht1 ht2
        simp only [List.getElem_ofFn]
        rw [hpk_odd t]
        congr 1
        have hlt : pair k t < pair k j := pair_lt_of_lt k t j (by simp at ht2; exact ht2)
        exact list_take_ofFn p (2 * (pair k t + 1) + 2) (2 * (pair k j + 1)) (by omega)
    have hpk_win : S k (playUnion pk) :=
      Classical.choose_spec (Classical.choose_spec (hS k)) pk
        (detP1_consistent _ pk hpk_cons)
    have hunion : playUnion pk = playUnion p := by
      funext x
      apply propext
      constructor
      · rintro ⟨m, hm⟩
        dsimp only [pk] at hm
        by_cases he : m % 2 = 0
        · simp only [he, ↓reduceIte] at hm
          exact ⟨2 * (pair k (m / 2) + 1), hm⟩
        · simp only [he, ↓reduceIte] at hm
          rcases mem_listUnion.mp hm with ⟨c, hcL, hxc⟩
          rcases List.mem_ofFn.mp hcL with ⟨i, rfl⟩
          exact ⟨i.val, hxc⟩
      · rintro ⟨m, hm⟩
        refine ⟨2 * m + 1, ?_⟩
        rw [hpk_odd m, mem_listUnion]
        have hle : m < 2 * (pair k m + 1) + 2 := by
          have := le_pair_right k m; omega
        exact ⟨p m, List.mem_ofFn.mpr ⟨⟨m, hle⟩, rfl⟩, hm⟩
    rwa [← hunion]
  · -- (4.6) Normality
    intro S hS
    let strat : X → P1Strategy (CountableEnum X) := fun x =>
      detP1 (Classical.choose (Classical.choose_spec (hS x)))
    let step : Nat → List (CountableEnum X) → CountableEnum X := fun n pref =>
      match n with
      | 0 => emptyEnum
      | n' + 1 =>
        let (k, j) := unpair n'
        let (i, m) := unpair k
        match pref[i]? with
        | some c =>
          match c m with
          | some x => strat x (subP2Moves k j pref)
          | none => emptyEnum
        | none => emptyEnum
    refine ⟨PUnit.{v + 1}, wrapP1 (masterStrat step), fun p hp => ?_⟩
    have hc : P1Consistent (masterStrat step) p := wrapP1_consistent (masterStrat step) p hp
    rintro x ⟨i, m, him⟩
    let k := pair i m
    let pk : Nat → CountableEnum X := fun r =>
      if r % 2 = 0 then p (2 * (pair k (r / 2) + 1))
      else listUnion (List.ofFn (fun idx : Fin (2 * (pair k (r / 2) + 1) + 2) => p idx.val))
    have hpk_odd : ∀ t, pk (2 * t + 1) = listUnion (List.ofFn (fun idx : Fin (2 * (pair k t + 1) + 2) => p idx.val)) := by
      intro t
      dsimp only [pk]
      have hodd : ¬ ((2 * t + 1) % 2 = 0) := by omega
      simp only [hodd, ↓reduceIte]
      generalize hq : (2 * t + 1) / 2 = q
      have hqt : q = t := by omega
      subst hqt; rfl
    have hpk_cons : P1Consistent (strat x) pk := by
      intro j
      have h1 := hc (pair k j + 1)
      unfold masterStrat at h1
      rw [masterBuild_eq step p hc (pair k j + 1)] at h1
      simp only [List.length_ofFn] at h1
      dsimp only [step] at h1
      rw [unpair_pair, unpair_pair] at h1
      have hi_lt : i < 2 * (pair k j + 1) := by
        have h1' : i ≤ k := le_pair_left i m
        have h2' : k ≤ pair k j := le_pair_left k j
        omega
      have hget : (List.ofFn (fun idx : Fin (2 * (pair k j + 1)) => p idx.val))[i]? = some (p i) := by
        rw [List.getElem?_ofFn, dif_pos hi_lt]
      rw [hget] at h1
      dsimp only at h1
      rw [him] at h1
      dsimp only at h1
      have hpk_even : pk (2 * j) = p (2 * (pair k j + 1)) := by
        dsimp only [pk]
        have hev : (2 * j) % 2 = 0 := by omega
        have hdiv : 2 * j / 2 = j := by omega
        simp only [hev, hdiv, ↓reduceIte]
      rw [hpk_even, h1]
      congr 1
      unfold subP2Moves
      apply List.ext_getElem
      · simp
      · intro t ht1 ht2
        simp only [List.getElem_ofFn]
        rw [hpk_odd t]
        congr 1
        have hlt : pair k t < pair k j := pair_lt_of_lt k t j (by simp at ht2; exact ht2)
        exact list_take_ofFn p (2 * (pair k t + 1) + 2) (2 * (pair k j + 1)) (by omega)
    have hpk_win : S x (playUnion pk) :=
      Classical.choose_spec (Classical.choose_spec (hS x)) pk
        (detP1_consistent _ pk hpk_cons)
    have hunion : playUnion pk = playUnion p := by
      funext y
      apply propext
      constructor
      · rintro ⟨r, hr⟩
        dsimp only [pk] at hr
        by_cases he : r % 2 = 0
        · simp only [he, ↓reduceIte] at hr
          exact ⟨2 * (pair k (r / 2) + 1), hr⟩
        · simp only [he, ↓reduceIte] at hr
          rcases mem_listUnion.mp hr with ⟨c, hcL, hyc⟩
          rcases List.mem_ofFn.mp hcL with ⟨idx, rfl⟩
          exact ⟨idx.val, hyc⟩
      · rintro ⟨r, hr⟩
        refine ⟨2 * r + 1, ?_⟩
        rw [hpk_odd r, mem_listUnion]
        have hle : r < 2 * (pair k r + 1) + 2 := by
          have := le_pair_right k r; omega
        exact ⟨p r, List.mem_ofFn.mpr ⟨⟨r, hle⟩, rfl⟩, hr⟩
    rwa [← hunion]

end OMA.P_mo_480783

open OMA.P_mo_480783 in
theorem OMA.solution : type_of% @OMA.S_mo_480783.main :=
  ⟨part1, part2, part3, part4⟩
