import OMAStatements.S_mo_23837

open OMA.S_mo_23837
open scoped BigOperators

namespace OMA.P_mo_23837

def board (kind : PairKind) (p : Cell) : Color :=
  if scanIndex p ∈ [2,14,27,29,42,49,50,66,77,98] then .empty
  else if scanIndex p < 50 ∨ scanIndex p = 82 then
    match kind with | .greenGreen => .green | _ => .red
  else match kind with | .greenGreen => .red | _ => .green

def src : Cell := (8,2)
def dst₁ : Cell := (1,4)
def dst₂ : Cell := (4,9)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem board_balanced (kind : PairKind) : Balanced (board kind) := by
  cases kind <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem moves (k : ℕ) (hk : k = 1 ∨ k = 2) (kind : PairKind) :
    CanMove k (board kind) src dst₁ ∧ CanMove k (board kind) src dst₂ ∧
    (∀ p, scanIndex p < scanIndex src → Happy k (board kind) p) ∧
    Stable k (relocate (board kind) src dst₁) ∧
    Stable k (relocate (board kind) src dst₂) := by
  unfold CanMove
  rcases hk with rfl | rfl <;> cases kind <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pairs_differ (kind : PairKind) :
    neighborPairs kind (relocate (board kind) src dst₁) ≠
    neighborPairs kind (relocate (board kind) src dst₂) := by
  cases kind <;> decide

theorem witness (k : ℕ) (hk : k = 1 ∨ k = 2) (kind : PairKind) :
    ∃ b t u, Balanced b ∧ Terminal k b t ∧ Terminal k b u ∧
      neighborPairs kind t ≠ neighborPairs kind u := by
  obtain ⟨h₁, h₂, hp, hs₁, hs₂⟩ := moves k hk kind
  refine ⟨board kind, relocate (board kind) src dst₁,
    relocate (board kind) src dst₂, board_balanced kind, ⟨?_, hs₁⟩,
    ⟨?_, hs₂⟩, pairs_differ kind⟩
  · exact Relation.ReflTransGen.single ⟨src, dst₁, h₁, rfl,
      fun p h q hm => hm.1 (hp p h)⟩
  · exact Relation.ReflTransGen.single ⟨src, dst₂, h₂, rfl,
      fun p h q hm => hm.1 (hp p h)⟩

theorem count_relocate (b : Board) (s d : Cell) (c : Color) :
    colorCount (relocate b s d) c = colorCount b c := by
  unfold colorCount relocate
  exact Equiv.sum_comp (Equiv.swap s d) (fun p => if b p = c then 1 else 0)

theorem balanced_move (k : ℕ) (b t : Board) (hb : Balanced b) (hm : Move k b t) :
    Balanced t := by
  obtain ⟨s, d, _, rfl, _⟩ := hm
  simpa only [Balanced, count_relocate] using hb

theorem preserved (k : ℕ) (b t : Board) (hb : Balanced b) (ht : Terminal k b t) :
    Balanced t := by
  have hr := ht.1
  clear ht
  induction hr with
  | refl => exact hb
  | tail _ hm ih => exact balanced_move _ _ _ ih hm

theorem selections_aux {X : Type} (bal : X → Prop) (term : X → X → Prop)
    (pairs : X → ℕ) (n : ℕ) (hnat : 0 < n)
    (starts : (X → Option X) → Finset X)
    (hstarts : ∀ f x, x ∈ starts f ↔ bal x ∧ (f x).isSome)
    (b t u : X) (hb : bal b) (ht : term b t) (hu : term b u)
    (hd : pairs t ≠ pairs u) :
    ∃ f g : X → Option X,
      (∀ x, match f x with | some v => term x v | none => ¬ ∃ v, term x v) ∧
      (∀ x, match g x with | some v => term x v | none => ¬ ∃ v, term x v) ∧
      starts f = starts g ∧ (starts f).Nonempty ∧
      ((∑ x ∈ starts f, ((f x).map pairs).getD 0 : ℕ) : ℚ) /
          ((starts f).card * n : ℚ) ≠
      ((∑ x ∈ starts g, ((g x).map pairs).getD 0 : ℕ) : ℚ) /
          ((starts g).card * n : ℚ) := by
  classical
  let h : X → Option X := fun x =>
    if hx : ∃ v, term x v then some (Classical.choose hx) else none
  have hh : ∀ x, match h x with | some v => term x v | none => ¬ ∃ v, term x v := by
    intro x
    by_cases hx : ∃ v, term x v
    · simpa [h, hx] using Classical.choose_spec hx
    · simp [h, hx]
  let f : X → Option X := fun x => if x = b then some t else h x
  let g : X → Option X := fun x => if x = b then some u else h x
  have hf : ∀ x, match f x with | some v => term x v | none => ¬ ∃ v, term x v := by
    intro x
    by_cases he : x = b
    · subst x
      simpa [f] using ht
    · simpa [f, he] using hh x
  have hg : ∀ x, match g x with | some v => term x v | none => ¬ ∃ v, term x v := by
    intro x
    by_cases he : x = b
    · subst x
      simpa [g] using hu
    · simpa [g, he] using hh x
  have hc : starts f = starts g := by
    apply Finset.ext
    intro x
    rw [hstarts, hstarts]
    by_cases he : x = b <;> simp [f, g, he]
  have hm : b ∈ starts f := by rw [hstarts]; simp [f, hb]
  have hn : (starts f).Nonempty := ⟨b, hm⟩
  refine ⟨f, g, hf, hg, hc, hn, ?_⟩
  let F : X → ℕ := fun x => ((f x).map pairs).getD 0
  let G : X → ℕ := fun x => ((g x).map pairs).getD 0
  have hs : (∑ x ∈ (starts f).erase b, F x) =
      ∑ x ∈ (starts f).erase b, G x := by
    apply Finset.sum_congr rfl
    intro x hx
    have he := (Finset.mem_erase.mp hx).1
    simp [F, G, f, g, he]
  have hcard : 0 < (starts f).card := Finset.card_pos.mpr hn
  have hden : ((starts f).card : ℚ) * (n : ℚ) ≠ 0 := by positivity
  have hft : F b = pairs t := by simp [F, f]
  have hgu : G b = pairs u := by simp [G, g]
  intro he
  change ((∑ x ∈ starts f, F x : ℕ) : ℚ) / ((starts f).card * n : ℚ) =
    ((∑ x ∈ starts g, G x : ℕ) : ℚ) / ((starts g).card * n : ℚ) at he
  rw [← hc, div_left_inj' hden] at he
  have he' : (∑ x ∈ starts f, F x) = ∑ x ∈ starts f, G x := by exact_mod_cast he
  rw [← Finset.sum_erase_add _ F hm, ← Finset.sum_erase_add _ G hm, hs, hft, hgu] at he'
  exact hd (Nat.add_left_cancel he')

theorem selections (k : ℕ) (kind : PairKind) (b t u : Board) (hb : Balanced b)
    (ht : Terminal k b t) (hu : Terminal k b u)
    (hd : neighborPairs kind t ≠ neighborPairs kind u) :
    ∃ f g : Board → Option Board,
      Admissible k f ∧ Admissible k g ∧
      convergedStarts f = convergedStarts g ∧ (convergedStarts f).Nonempty ∧
      neighborProbability kind f ≠ neighborProbability kind g := by
  have hn : 0 < pairCount kind := by cases kind <;> decide
  have hmem : ∀ f x, x ∈ convergedStarts f ↔ Balanced x ∧ (f x).isSome := by
    intro f x
    simp only [convergedStarts, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨f, g, hf, hg, hc, hne, hp⟩ :=
    selections_aux Balanced (Terminal k) (neighborPairs kind) (pairCount kind) hn
      convergedStarts hmem b t u hb ht hu hd
  refine ⟨f, g, ?_, ?_, hc, hne, ?_⟩
  · intro x
    have h := hf x
    cases he : f x <;> simpa only [he] using h
  · intro x
    have h := hg x
    cases he : g x <;> simpa only [he] using h
  · simpa only [neighborProbability, hits] using hp

end OMA.P_mo_23837

theorem OMA.solution : type_of% @OMA.S_mo_23837.main := by
  constructor
  · exact OMA.P_mo_23837.preserved
  · intro k hk kind
    obtain ⟨b, t, u, hb, ht, hu, hd⟩ := OMA.P_mo_23837.witness k hk kind
    exact OMA.P_mo_23837.selections k kind b t u hb ht hu hd
