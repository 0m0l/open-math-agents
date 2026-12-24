import OMAStatements.S_oeis_a026465

open OMA.S_oeis_a026465

private def enc (b : Bool) : List ℕ → List Bool
  | [] => []
  | l :: r => List.replicate l b ++ enc (!b) r

private lemma ra (n m : ℕ) (b : Bool) (t : List Bool) :
    runAux b m (List.replicate n b ++ t) = runAux b (m + n) t := by
  induction n generalizing m with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, runAux, ih, Nat.add_right_comm, Nat.add_assoc]

private lemma rt (r : List ℕ) (hr : ∀ l ∈ r, 0 < l) (b : Bool) (m : ℕ) :
    runAux b m (enc (!b) r) = m :: r := by
  induction r generalizing b m with
  | nil => simp [enc, runAux]
  | cons l r ih =>
    have hl := hr l (by simp)
    obtain _ | l := l
    · omega
    · have hrec := ih (fun x h => hr x (by simp [h])) (!b) (l + 1)
      cases b <;> simpa [enc, List.replicate_succ, runAux, ra, Nat.add_comm] using hrec

private lemma sm (k : ℕ) : ∀ l ∈ runStage k, l = 1 ∨ l = 2 := by
  induction k with
  | zero => simp [runStage]
  | succ k ih =>
    intro l hl
    obtain ⟨a, ha, hl⟩ := List.mem_flatMap.mp hl
    rcases ih a ha with rfl | rfl <;> simp [alpha] at hl <;> tauto

private lemma tt (r : List ℕ) (hr : ∀ l ∈ r, l = 1 ∨ l = 2) (b : Bool) :
    tau (tau (enc b r)) = enc b (r.flatMap alpha) := by
  induction r generalizing b with
  | nil => rfl
  | cons l r ih =>
    have hrec := ih (fun x h => hr x (by simp [h])) (!b)
    rcases hr l (by simp) with rfl | rfl <;> cases b <;> simpa [tau, enc, alpha] using hrec

private lemma fr (k : ℕ) : runLengths (thueStage (2 * k)) = runStage k := by
  have se : ∀ j, thueStage (2 * j) = enc false (runStage j) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ, show 2 * j + 2 = (2 * j + 1) + 1 by omega, thueStage, thueStage, ih]
      exact tt _ (sm j) _
  rw [se]
  generalize h : runStage k = r
  have hr : ∀ l ∈ r, 0 < l := fun l hl => by rcases sm k l (h ▸ hl) with rfl | rfl <;> decide
  rcases r with _ | ⟨_ | l, r⟩
  · rfl
  · exact absurd (hr 0 (by simp)) (by decide)
  · simpa [enc, List.replicate_succ, runLengths, ra, Nat.add_comm] using
      rt r (fun x hx => hr x (by simp [hx])) false (l + 1)

private lemma ex (k : ℕ) : ∃ t, runStage (k + 1) = (runStage k ++ t) ++ [1] := by
  induction k with
  | zero => exact ⟨[2], rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t.flatMap alpha ++ [1, 2], ?_⟩
    change (runStage (k + 1)).flatMap alpha = ((runStage k).flatMap alpha ++ _) ++ [1]
    rw [ht]; simp [List.flatMap_append, alpha, List.append_assoc]

private lemma pi (r : List ℕ) : runPrefix r ↔ ∃ k, r <+: runStage k :=
  ⟨fun ⟨k, h⟩ => ⟨k, (fr k ▸ h).trans (List.dropLast_prefix _)⟩,
   fun ⟨k, h⟩ => let ⟨t, ht⟩ := ex k; ⟨k + 1, by
     rw [fr, ht]; simpa using h.trans (List.prefix_append (runStage k) t)⟩⟩

private lemma rf (r : List ℕ) : (r.flatMap alpha).reverse = r.reverse.flatMap alpha := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    have ap : (alpha l).reverse = alpha l := by rcases l with _ | _ | _ | l <;> rfl
    simp [List.reverse_append, ih, ap, List.flatMap_append]

private lemma ps (k : ℕ) : (runStage k).reverse = runStage k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [runStage, rf, ih]

private lemma ls (k : ℕ) : k ≤ (runStage k).length := by
  induction k with
  | zero => omega
  | succ k ih => obtain ⟨t, ht⟩ := ex k; rw [ht]; simp; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a026465.main :=
  ⟨pi, fun m => ⟨runStage m, runStage m, ls m, ps m, (pi _).mpr ⟨m, by simp⟩, .refl _⟩⟩
