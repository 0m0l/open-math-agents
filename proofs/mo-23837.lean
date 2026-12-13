import OMAStatements.S_mo_23837

namespace OMA.S_mo_23837

open scoped BigOperators

private def origin : Cell := (7, 9)
private def left : Cell := (0, 7)
private def right : Cell := (4, 9)

private def vacancies : List Cell :=
  [(0, 7), (0, 9), (1, 8), (2, 4), (3, 2), (4, 9), (6, 4), (6, 5), (7, 0), (9, 2)]

/-- The lower half has a single red agent. Reversing colors treats green pairs. -/
private def start (flip : Bool) (p : Cell) : Color :=
  if p ∈ vacancies then .empty
  else if p = origin ∨ p.1.val < 5 then (if flip then .green else .red)
  else if flip then .red else .green

private def leftEnd (flip : Bool) : Board := relocate (start flip) origin left
private def rightEnd (flip : Bool) : Board := relocate (start flip) origin right

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
private theorem startBalanced (flip : Bool) : Balanced (start flip) := by
  cases flip <;> decide +kernel

private theorem leftEmpty (flip : Bool) : start flip left = .empty := by
  cases flip <;> decide +kernel

private theorem rightEmpty (flip : Bool) : start flip right = .empty := by
  cases flip <;> decide +kernel

private theorem originUnhappy (k : ℕ) (hk : k = 1 ∨ k = 2) (flip : Bool) :
    ¬ Happy k (start flip) origin := by
  rcases hk with rfl | rfl <;> cases flip <;> decide +kernel

private theorem happyMono {b : Board} {p : Cell} {k : ℕ}
    (h : Happy 1 b p) (hk : 1 ≤ k) : Happy k b p :=
  h.imp_right (fun hle => hle.trans (Nat.mul_le_mul_right _ hk))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
private theorem leftStableAtOne (flip : Bool) : Stable 1 (leftEnd flip) := by
  cases flip <;> decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
private theorem rightStableAtOne (flip : Bool) : Stable 1 (rightEnd flip) := by
  cases flip <;> decide +kernel

private theorem leftStable (k : ℕ) (hk : k = 1 ∨ k = 2) (flip : Bool) :
    Stable k (leftEnd flip) :=
  fun p => happyMono (leftStableAtOne flip p) (by omega)

private theorem rightStable (k : ℕ) (hk : k = 1 ∨ k = 2) (flip : Bool) :
    Stable k (rightEnd flip) :=
  fun p => happyMono (rightStableAtOne flip p) (by omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
private theorem otherAgentsHappyAtOne (flip : Bool) :
    ∀ p : Cell, p ≠ origin → Happy 1 (start flip) p := by
  cases flip <;> decide +kernel

private theorem otherAgentsHappy (k : ℕ) (hk : k = 1 ∨ k = 2) (flip : Bool)
    (p : Cell) (hp : p ≠ origin) : Happy k (start flip) p :=
  happyMono (otherAgentsHappyAtOne flip p hp) (by omega)

private theorem noEarlierMove (k : ℕ) (hk : k = 1 ∨ k = 2) (flip : Bool)
    (p : Cell) (hp : scanIndex p < scanIndex origin) (q : Cell) :
    ¬ CanMove k (start flip) p q := by
  have hp' : p ≠ origin := fun h => (Nat.lt_irrefl _) (h ▸ hp)
  exact fun hm => hm.1 (otherAgentsHappy k hk flip p hp')

private theorem leftTerminal (k : ℕ) (hk : k = 1 ∨ k = 2) (flip : Bool) :
    Terminal k (start flip) (leftEnd flip) :=
  ⟨Relation.ReflTransGen.single
    ⟨origin, left, ⟨originUnhappy k hk flip, leftEmpty flip, leftStable k hk flip left⟩,
      rfl, noEarlierMove k hk flip⟩,
    leftStable k hk flip⟩

private theorem rightTerminal (k : ℕ) (hk : k = 1 ∨ k = 2) (flip : Bool) :
    Terminal k (start flip) (rightEnd flip) :=
  ⟨Relation.ReflTransGen.single
    ⟨origin, right, ⟨originUnhappy k hk flip, rightEmpty flip, rightStable k hk flip right⟩,
      rfl, noEarlierMove k hk flip⟩,
    rightStable k hk flip⟩

private def flipFor : PairKind → Bool
  | .greenGreen => true
  | _ => false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
private theorem countsDiffer (kind : PairKind) :
    neighborPairs kind (leftEnd (flipFor kind)) ≠
      neighborPairs kind (rightEnd (flipFor kind)) := by
  cases kind <;> decide +kernel

private theorem movePreserves (k : ℕ) {b t : Board} (h : Move k b t) :
    ∀ color, colorCount t color = colorCount b color := by
  obtain ⟨p, q, _, rfl, _⟩ := h
  intro color
  exact Equiv.sum_comp (Equiv.swap p q) (fun c => if b c = color then 1 else 0)

private theorem terminalPreserves (k : ℕ) {b t : Board} (hb : Balanced b)
    (h : Terminal k b t) : Balanced t := by
  have hpath := h.1
  clear h
  induction hpath with
  | refl => exact hb
  | tail _ hstep ih =>
    unfold Balanced at ih ⊢
    simp only [movePreserves k hstep]
    exact ih

private noncomputable def selectOutcome {α β : Type} (valid : α → β → Prop)
    (a : α) : Option β :=
  @dite (Option β) (∃ b, valid a b) (Classical.propDecidable _)
    (fun h => some (Classical.choose h)) (fun _ => none)

private theorem selectOutcome_spec {α β : Type} (valid : α → β → Prop) (a : α) :
    match selectOutcome valid a with
    | some b => valid a b
    | none => ¬ ∃ b, valid a b := by
  rcases Classical.em (∃ b, valid a b) with h | h
  · rw [selectOutcome, dif_pos h]
    exact Classical.choose_spec h
  · rw [selectOutcome, dif_neg h]
    exact h

private noncomputable def chooseOutcome (k : ℕ) : Board → Option Board :=
  selectOutcome (Terminal k)

private theorem chooseAdmissible (k : ℕ) : Admissible k (chooseOutcome k) := by
  intro b
  have hs := selectOutcome_spec (Terminal k) b
  unfold chooseOutcome
  cases h : selectOutcome (Terminal k) b with
  | none => simpa only [h] using hs
  | some t => simpa only [h] using hs

private theorem updateAdmissible (k : ℕ) (f : Board → Option Board) (hf : Admissible k f)
    (b t : Board) (ht : Terminal k b t) [DecidableEq Board] :
    Admissible k (Function.update f b (some t)) := by
  intro x
  by_cases hx : x = b
  · subst x
    simpa using ht
  · simpa [Function.update_of_ne hx] using hf x

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
private theorem differentProbabilities (k : ℕ) (hk : k = 1 ∨ k = 2) (kind : PairKind) :
    ∃ f g : Board → Option Board,
      Admissible k f ∧ Admissible k g ∧
      convergedStarts f = convergedStarts g ∧ (convergedStarts f).Nonempty ∧
      neighborProbability kind f ≠ neighborProbability kind g := by
  classical
  let flip := flipFor kind
  let b := start flip
  let f := Function.update (chooseOutcome k) b (some (leftEnd flip))
  let g := Function.update (chooseOutcome k) b (some (rightEnd flip))
  have hf : Admissible k f := updateAdmissible k _ (chooseAdmissible k) _ _ (leftTerminal k hk flip)
  have hg : Admissible k g := updateAdmissible k _ (chooseAdmissible k) _ _ (rightTerminal k hk flip)
  have hstarts : convergedStarts f = convergedStarts g := by
    ext x
    by_cases hx : x = b
    · subst x
      simp [convergedStarts, f, g]
    · simp [convergedStarts, f, g, Function.update_of_ne hx]
  have hb : b ∈ convergedStarts f := by
    simpa [convergedStarts, f, b] using startBalanced flip
  have hrest :
      (∑ x ∈ (convergedStarts f).erase b, hits kind f x) =
        ∑ x ∈ (convergedStarts f).erase b, hits kind g x := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hx' := (Finset.mem_erase.mp hx).1
    simp [hits, f, g, Function.update_of_ne hx']
  have hsum : (∑ x ∈ convergedStarts f, hits kind f x) ≠
      ∑ x ∈ convergedStarts f, hits kind g x := by
    intro hs
    rw [← Finset.sum_erase_add _ (hits kind f) hb,
      ← Finset.sum_erase_add _ (hits kind g) hb, hrest] at hs
    apply countsDiffer kind
    simpa only [hits, f, g, Function.update_self, Option.map_some, Option.getD_some, flip]
      using Nat.add_left_cancel hs
  have hpair : 0 < pairCount kind := by cases kind <;> decide
  have hn : 0 < (convergedStarts f).card := Finset.card_pos.mpr ⟨b, hb⟩
  have hc : ((convergedStarts f).card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hp : (pairCount kind : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpair)
  have hd := mul_ne_zero hc hp
  refine ⟨f, g, hf, hg, hstarts, ⟨b, hb⟩, ?_⟩
  unfold neighborProbability
  rw [← hstarts]
  intro h
  apply hsum
  exact Nat.cast_injective ((div_left_inj' hd).mp h)

end OMA.S_mo_23837

theorem OMA.solution : type_of% @OMA.S_mo_23837.main := by
  constructor
  · intro k b t hb ht
    exact OMA.S_mo_23837.terminalPreserves k hb ht
  · exact OMA.S_mo_23837.differentProbabilities
