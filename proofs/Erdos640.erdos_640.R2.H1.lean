import OMAReductions.R_Erdos640_erdos_640_R2
import Mathlib

/-!
Take `N = 3`. A graph of chromatic number at least 3 is not 2-colourable, so it has a closed walk
of odd length (`two_colorable_iff_forall_loop_even`). A shortest-type descent turns it into an odd
cycle: if the walk after its first step is not a path, a repeated vertex splits it into two
shorter closed walks, one of which is odd. The odd cycle lifts to a closed walk of the same length
in the subgraph induced on its support, which therefore has chromatic number at least 3.
-/

namespace Q25E640

open SimpleGraph Walk

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A closed walk `x ⟶ x` whose second visit of `x` lies strictly inside splits off a nonempty
closed walk at `x`. -/
theorem split_closed {x u : V} (r : G.Walk x u) (hx : x ∈ r.support.tail) :
    ∃ (c : G.Walk x x) (s : G.Walk x u), 1 ≤ c.length ∧ c.length + s.length = r.length := by
  cases r with
  | nil => simp at hx
  | cons h r' =>
    simp only [support_cons, List.tail_cons] at hx
    refine ⟨cons h (r'.takeUntil x hx), r'.dropUntil x hx, by simp, ?_⟩
    have := congrArg Walk.length (r'.take_spec hx)
    rw [length_append] at this
    simp only [length_cons]
    omega

/-- Every closed walk of odd length contains an odd cycle. -/
theorem odd_cycle : ∀ n : ℕ, ∀ {u : V} (w : G.Walk u u), w.length = n → Odd n →
    ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ Odd c.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u w hl ho
  cases w with
  | nil => simp at hl; subst hl; simp at ho
  | @cons _ v _ h q =>
    simp only [length_cons] at hl
    by_cases hp : q.IsPath
    · refine ⟨u, cons h q, ?_, by rw [length_cons, hl]; exact ho⟩
      rw [isCycle_iff_isPath_tail_and_le_length]
      refine ⟨by simpa using hp, ?_⟩
      rw [length_cons]
      rcases Nat.lt_or_ge q.length 2 with hq | hq
      · exfalso
        have hq0 : q.length = 0 := by
          rcases ho with ⟨k, hk⟩; omega
        have := Walk.eq_of_length_eq_zero hq0
        subst this
        exact G.irrefl h
      · omega
    · rw [isPath_def, List.nodup_iff_count_le_one] at hp
      push Not at hp
      obtain ⟨x, hx⟩ := hp
      have hxm : x ∈ q.support := List.count_pos_iff.1 (by omega)
      have hsplit := q.take_spec hxm
      have hc := congrArg (fun p => p.support.count x) hsplit
      simp only [support_append, List.count_append, count_support_takeUntil_eq_one] at hc
      have hxd : x ∈ (q.dropUntil x hxm).support.tail := List.count_pos_iff.1 (by omega)
      obtain ⟨c, s, hc1, hcs⟩ := split_closed _ hxd
      have hlen := congrArg Walk.length hsplit
      rw [length_append] at hlen
      rcases Nat.even_or_odd c.length with he | hodd
      · have hw : Odd (cons h ((q.takeUntil x hxm).append s)).length := by
          rw [length_cons, length_append]
          have : n = c.length + ((q.takeUntil x hxm).length + s.length + 1) := by omega
          rw [this] at ho
          exact (Nat.odd_add'.1 ho).2 he
        exact ih _ (by rw [length_cons, length_append]; omega) _ rfl hw
      · exact ih _ (by omega) c rfl hodd

/-- Transport of a walk into the induced subgraph on a set containing its support. -/
def liftW {s : Set V} : ∀ {u v : V} (p : G.Walk u v) (hu : u ∈ s) (hv : v ∈ s)
    (_ : ∀ x ∈ p.support, x ∈ s), (G.induce s).Walk ⟨u, hu⟩ ⟨v, hv⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hadj p, hu, hv, h =>
    .cons (v := ⟨_, h _ (by simp)⟩) (by simpa using hadj)
      (liftW p _ hv (fun x hx => h x (by simp [hx])))

theorem length_liftW {s : Set V} : ∀ {u v : V} (p : G.Walk u v) (hu : u ∈ s) (hv : v ∈ s)
    (h : ∀ x ∈ p.support, x ∈ s), (liftW p hu hv h).length = p.length
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons hadj p, hu, hv, h => by
    simp only [liftW, length_cons, length_liftW]

theorem h1 : ∃ N : ℕ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    (N : ℕ∞) ≤ G.chromaticNumber → Erdos640.HasHighChromaticOddCycle G 3 := by
  refine ⟨3, fun n G hG => ?_⟩
  classical
  have hnc : ¬ G.Colorable 2 := by
    intro hc
    have := hG.trans hc.chromaticNumber_le
    norm_num at this
  rw [two_colorable_iff_forall_loop_even] at hnc
  push Not at hnc
  obtain ⟨u, w, hw⟩ := hnc
  obtain ⟨v, c, hc, hodd⟩ := odd_cycle _ w rfl (Nat.not_even_iff_odd.1 hw)
  refine ⟨v, c, hc, hodd, ?_⟩
  have hv : v ∈ {x | x ∈ c.support} := c.start_mem_support
  have := (liftW (s := {x | x ∈ c.support}) c hv hv (fun x hx => hx)).three_le_chromaticNumber_of_odd_loop
    (by rw [length_liftW]; exact hodd)
  exact_mod_cast this

end Q25E640

theorem OMA.solution : OMA.R_Erdos640_erdos_640_R2.H1 := Q25E640.h1
