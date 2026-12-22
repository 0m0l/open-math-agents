import OMAReductions.R_mo_404618_R1
import Mathlib

/-!
The dynamics commute with translating the board and both ants, so `Returns p q t` is equivalent
to `Returns 0 (q - p) t`. For horizontally adjacent ants `q - p` is `(1, 0)` or `(-1, 0)`, and in
both cases a kernel evaluation of the first 28 steps shows the first return happens at `t = 28`.
-/

open Function OMA.S_mo_404618

namespace OMA.P_mo_404618_R1_H1

/-! Translation invariance. -/

def shiftB (c : Cell) (b : Finset Cell) : Finset Cell := b.map (Equiv.addRight c).toEmbedding

def shiftA (c : Cell) (a : Ant) : Ant := ⟨a.position + c, a.direction⟩

def shiftC (c : Cell) (s : Configuration) : Configuration :=
  ⟨shiftB c s.black, shiftA c s.first, shiftA c s.second⟩

theorem ant_mem_shiftB (c p : Cell) (b : Finset Cell) : p + c ∈ shiftB c b ↔ p ∈ b := by
  simp [shiftB]

theorem ant_toggle_shift (c p : Cell) (b : Finset Cell) :
    toggle (shiftB c b) (p + c) = shiftB c (toggle b p) := by
  unfold toggle
  by_cases h : p ∈ b
  · rw [if_pos ((ant_mem_shiftB c p b).mpr h), if_pos h]
    simp [shiftB, Finset.map_erase]
  · rw [if_neg (fun h' => h ((ant_mem_shiftB c p b).mp h')), if_neg h]
    simp [shiftB, Finset.map_insert]

theorem ant_move_shift (c : Cell) (b : Finset Cell) (a : Ant) :
    moveAnt (shiftB c b) (shiftA c a) = shiftA c (moveAnt b a) := by
  obtain ⟨⟨x, y⟩, ⟨dx, dy⟩⟩ := a
  obtain ⟨c1, c2⟩ := c
  have hm : ((x, y) + (c1, c2) ∈ shiftB (c1, c2) b) ↔ (x, y) ∈ b := ant_mem_shiftB _ _ _
  simp only [Prod.mk_add_mk] at hm
  by_cases h : (x, y) ∈ b
  · have h' := hm.mpr h
    simp only [moveAnt, shiftA, Prod.mk_add_mk, h, h', if_true, Ant.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by ring, by ring⟩, trivial⟩
  · have h' : (x + c1, y + c2) ∉ shiftB (c1, c2) b := fun h'' => h (hm.mp h'')
    simp only [moveAnt, shiftA, Prod.mk_add_mk, h, h', if_false, Ant.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by ring, by ring⟩, trivial⟩

theorem ant_step_shift (c : Cell) (s : Configuration) : step (shiftC c s) = shiftC c (step s) := by
  obtain ⟨b, a1, a2⟩ := s
  show (⟨toggle (toggle (shiftB c b) (shiftA c a1).position) (shiftA c a2).position,
      moveAnt (shiftB c b) (shiftA c a1), moveAnt (shiftB c b) (shiftA c a2)⟩ : Configuration) =
    ⟨shiftB c (toggle (toggle b a1.position) a2.position), shiftA c (moveAnt b a1),
      shiftA c (moveAnt b a2)⟩
  rw [ant_move_shift, ant_move_shift]
  simp only [shiftA]
  rw [ant_toggle_shift, ant_toggle_shift]

theorem ant_iter_shift (c : Cell) (t : ℕ) (s : Configuration) :
    step^[t] (shiftC c s) = shiftC c (step^[t] s) :=
  Function.Commute.iterate_left (f := step) (g := shiftC c) (fun s => ant_step_shift c s) t s

theorem ant_initial_shift (p q : Cell) : initial p q = shiftC p (initial 0 (q - p)) := by
  simp [initial, shiftC, shiftB, shiftA]

theorem ant_shiftA_inj (c : Cell) (a a' : Ant) : shiftA c a = shiftA c a' ↔ a = a' := by
  constructor
  · intro h
    obtain ⟨p, d⟩ := a
    obtain ⟨p', d'⟩ := a'
    simp only [shiftA, Ant.mk.injEq, add_left_inj] at h
    rw [h.1, h.2]
  · rintro rfl
    rfl

theorem ant_returns_shift (p q : Cell) (t : ℕ) : Returns p q t ↔ Returns 0 (q - p) t := by
  unfold Returns
  simp only []
  rw [ant_initial_shift p q, ant_iter_shift]
  simp only [shiftC, shiftB, Finset.map_inj, ant_shiftA_inj]

theorem ant_base_right : ∀ t : ℕ, t < 29 → (0 < t ∧ Returns 0 (1, 0) t ↔ t = 28) := by
  unfold Returns
  decide +kernel

theorem ant_base_left : ∀ t : ℕ, t < 29 → (0 < t ∧ Returns 0 (-1, 0) t ↔ t = 28) := by
  unfold Returns
  decide +kernel

theorem test_H1 : ∀ p q : Cell, (p.1 - q.1).natAbs = 1 → p.2 = q.2 →
    IsLeast {t : ℕ | 0 < t ∧ Returns p q t} 28 := by
  intro p q h1 h2
  have hq : q - p = (1, 0) ∨ q - p = (-1, 0) := by
    rcases Int.natAbs_eq_iff.mp h1 with h | h
    · right
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub]
        push_cast at h
        linarith
      · simp only [Prod.snd_sub, h2, sub_self]
    · left
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub]
        push_cast at h
        linarith
      · simp only [Prod.snd_sub, h2, sub_self]
  have base : ∀ t : ℕ, t < 29 → (0 < t ∧ Returns p q t ↔ t = 28) := by
    intro t ht
    rw [ant_returns_shift]
    rcases hq with h | h
    · rw [h]
      exact ant_base_right t ht
    · rw [h]
      exact ant_base_left t ht
  refine ⟨(base 28 (by norm_num)).mpr rfl, fun t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have := (base t (by omega)).mp ht
  omega

end OMA.P_mo_404618_R1_H1

theorem OMA.solution : OMA.R_mo_404618_R1.H1 := OMA.P_mo_404618_R1_H1.test_H1
