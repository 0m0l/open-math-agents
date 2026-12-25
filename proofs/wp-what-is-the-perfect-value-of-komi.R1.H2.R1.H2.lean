import OMAReductions.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

open OMA.S_wp_what_is_the_perfect_value_of_komi

theorem OMA.solution : OMA.R_wp_what_is_the_perfect_value_of_komi_R1_H2_R1.H2 := by
  classical
  intro e he
  -- Transport the entire same-color walk, including the final edge to the target.
  have transport (f : Point → Point) (b b' : Board)
      (hf : ∀ x y, adjacent x y → adjacent (f x) (f y))
      (hb : ∀ x, b' (f x) = b x) (p : Point) (t : Option Side) :
      reaches b p t → reaches b' (f p) t := by
    rintro ⟨hne, q, hwalk, r, hr, ht⟩
    refine ⟨by rwa [hb], f q, ?_, f r, hf _ _ hr, (hb r).trans ht⟩
    refine Relation.ReflTransGen.lift
      (r := fun x y => adjacent x y ∧ b y = b p)
      (p := fun x y => adjacent x y ∧ b' y = b' (f p)) f ?_ p q hwalk
    intro x y h
    exact ⟨hf _ _ h.1, (hb y).trans (h.2.trans (hb p).symm)⟩
  have reach (b : Board) (p : Point) (t : Option Side) :
      reaches (b ∘ e.symm) (e p) t ↔ reaches b p t := by
    constructor
    · intro h
      have hsymm (x y : Point) : adjacent x y → adjacent (e.symm x) (e.symm y) := by
        rw [← he (e.symm x) (e.symm y), e.apply_symm_apply, e.apply_symm_apply]
        exact id
      simpa only [e.symm_apply_apply] using
        transport e.symm (b ∘ e.symm) b hsymm (fun _ => rfl) (e p) t h
    · exact transport e b (b ∘ e.symm) (fun x y => (he x y).mpr) (by simp) p t
  have hclear (b : Board) (c : Side) : clear (b ∘ e.symm) c = (clear b c) ∘ e.symm := by
    funext x
    obtain ⟨p, rfl⟩ := e.surjective x
    simp only [clear, Function.comp_apply, e.symm_apply_apply, reach]
  constructor
  · intro b c p
    unfold place
    rw [← Function.update_comp_eq_of_injective b e.symm.injective (e p) (some c),
      e.symm_apply_apply, hclear, hclear]
  · intro b
    have hs (c : Side) : score (b ∘ e.symm) c = score b c := by
      symm
      unfold score
      apply Finset.card_equiv e
      intro p
      simp only [Finset.mem_filter, Finset.mem_univ, Function.comp_apply, e.symm_apply_apply, reach]
    rw [margin, margin, hs, hs]
