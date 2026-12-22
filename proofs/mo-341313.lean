import OMAStatements.S_mo_341313
import Mathlib

/-!
Proof: `sr a * sr b * (sr a)⁻¹ = sr (2a - b)`, so for reflections the Wirtinger relation at a
crossing is exactly the coloring condition. The inverse map reads off the index of a reflection.
-/

open DihedralGroup OMA.S_mo_341313

private lemma conj_sr {p : ℕ} (a b : ZMod p) : sr a * sr b * (sr a)⁻¹ = sr (2 * a - b) := by
  rw [inv_sr, sr_mul_sr, r_mul_sr]
  congr 1
  ring

private def idx {p : ℕ} : DihedralGroup p → ZMod p
  | sr a => a
  | r _ => 0

private lemma rel_iff {p : ℕ} (a b c : ZMod p) : sr c = sr a * sr b * (sr a)⁻¹ ↔ 2 * a = b + c := by
  rw [conj_sr, sr.injEq]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    rw [h]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_341313.main := by
  intro p n m cr
  refine ⟨{ toFun := fun c => ⟨fun i => sr (c.1 i), fun i => ⟨c.1 i, rfl⟩,
              fun k => (rel_iff _ _ _).2 (c.2 k)⟩
            invFun := fun x => ⟨fun i => idx (x.1 i), fun k => ?_⟩
            left_inv := fun c => rfl
            right_inv := fun x => ?_ }, fun c i => rfl⟩
  · obtain ⟨hx, hrel⟩ := x.2
    have h := hrel k
    obtain ⟨a, ha⟩ := hx (cr k).1
    obtain ⟨b, hb⟩ := hx (cr k).2.1
    obtain ⟨c, hc⟩ := hx (cr k).2.2
    rw [ha, hb, hc] at h
    show 2 * idx (x.1 (cr k).1) = idx (x.1 (cr k).2.1) + idx (x.1 (cr k).2.2)
    rw [ha, hb, hc]
    exact (rel_iff a b c).1 h
  · apply Subtype.ext
    funext i
    obtain ⟨a, ha⟩ := x.2.1 i
    simp only [ha, idx]
