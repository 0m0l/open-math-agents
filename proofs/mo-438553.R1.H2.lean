import OMAReductions.R_mo_438553_R1

/-!
Credit: @ryouiki

A marked corner has signed first coordinate x. On its transverse slice the
two quarter turns have opposite first coordinates, and the half turn gives −x.
Summing over both transverse axes gives the adjacency eigenvalue d − 8.
An earlier contributor suggested the tagged-corner test in desk note #864657.
https://lefttosolve.com/p/mo-438553
-/

namespace OMA.R_mo_438553_R1

open OMA.S_mo_438553
open RubikCorner RubikCube

private theorem moveSticker_cubie {n : ℕ} (a : Axis) (i : Fin n) (k : Turn) (s : Sticker n) :
    cubie (moveSticker a i k s) = positionStep a i k (cubie s) := by
  unfold moveSticker positionStep
  split <;> rfl

private theorem generator_cubie {n : ℕ} {layers : Finset (Fin n)} (m : Generator layers)
    (s : Sticker n) :
    cubie ((generator m).val s) = positionStep m.1 m.2.1.val m.2.2 (cubie s) :=
  moveSticker_cubie _ _ _ _

/-- Summing the three turns of either transverse layer changes the signed-coordinate
sum by four times its original value. The sum over both transverse axes loses eight. -/
private theorem sum_coordinate {n : ℕ} (layers : Finset (Fin n)) (p : Pos n)
    (hy : p.2.1 ∈ layers) (hz : p.2.2 ∈ layers)
    (σ : Fin n → ℝ) (hσ : ∀ i, σ i.rev = -σ i) :
    ∑ m : Generator layers, σ (positionStep m.1 m.2.1 m.2.2 p).1 =
      ((Fintype.card (Generator layers) : ℝ) - 8) * σ p.1 := by
  classical
  have turn_x (i : ↥layers) :
      ∑ k : Turn, σ (positionStep 0 i k p).1 = 3 * σ p.1 := by
    by_cases eqv : p.1 = i.val <;>
      simp [Fin.sum_univ_three, positionStep, coord, eqv, rotate]
    ring
  have turn_y (i : ↥layers) :
      ∑ k : Turn, σ (positionStep 1 i k p).1 =
        3 * σ p.1 - (if i = ⟨p.2.1, hy⟩ then 4 * σ p.1 else 0) := by
    by_cases eqv : p.2.1 = i.val
    · have ei : i = ⟨p.2.1, hy⟩ := Subtype.ext eqv.symm
      subst i
      simp [Fin.sum_univ_three, positionStep, coord, rotate, hσ]
      ring
    · have ei : i ≠ ⟨p.2.1, hy⟩ := fun h => eqv (congrArg Subtype.val h).symm
      simp [positionStep, coord, eqv, ei]
  have turn_z (i : ↥layers) :
      ∑ k : Turn, σ (positionStep 2 i k p).1 =
        3 * σ p.1 - (if i = ⟨p.2.2, hz⟩ then 4 * σ p.1 else 0) := by
    by_cases eqv : p.2.2 = i.val
    · have ei : i = ⟨p.2.2, hz⟩ := Subtype.ext eqv.symm
      subst i
      simp [Fin.sum_univ_three, positionStep, coord, rotate, hσ]
      ring
    · have ei : i ≠ ⟨p.2.2, hz⟩ := fun h => eqv (congrArg Subtype.val h).symm
      simp [positionStep, coord, eqv, ei]
  simp only [Fintype.sum_prod_type]
  rw [Fin.sum_univ_three]
  simp_rw [turn_x, turn_y, turn_z]
  simp [Finset.sum_sub_distrib, Fintype.card_prod, Generator, Axis, Turn]
  ring

/-- Layer membership in all three directions is invariant under cube moves
whenever the allowed layers are closed under coordinate reversal. -/
private theorem preserves_layers {n : ℕ} (L : Finset (Fin n))
    (hL : ∀ i : Fin n, i.rev ∈ L ↔ i ∈ L)
    (g : cubeGroup L) (s : Sticker n) :
    ((cubie (g.val s)).1 ∈ L ∧ (cubie (g.val s)).2.1 ∈ L ∧ (cubie (g.val s)).2.2 ∈ L) ↔
      ((cubie s).1 ∈ L ∧ (cubie s).2.1 ∈ L ∧ (cubie s).2.2 ∈ L) := by
  let P (p : Pos n) := p.1 ∈ L ∧ p.2.1 ∈ L ∧ p.2.2 ∈ L
  have stable (a : Axis) (i : Fin n) (k : Turn) (p : Pos n) :
      P (positionStep a i k p) ↔ P p := by
    unfold positionStep
    split
    · fin_cases a <;> fin_cases k <;> simp [P, rotate, hL, and_comm, and_left_comm, and_assoc]
    · rfl
  let H : Subgroup (Equiv.Perm (Sticker n)) :=
    { carrier := {u | ∀ t, P (cubie (u t)) ↔ P (cubie t)}
      one_mem' := fun _ => Iff.rfl
      mul_mem' := fun {u v} hu hv t => (hu (v t)).trans (hv t)
      inv_mem' := by
        intro u hu t
        simpa using (hu (u.symm t)).symm }
  have hle : cubeGroup L ≤ H := by
    apply (Subgroup.closure_le (K := H)).mpr
    rintro _ ⟨m, rfl⟩ t
    change P (cubie (moveSticker m.1 m.2.1.val m.2.2 t)) ↔ _
    rw [moveSticker_cubie, stable]
  exact hle g.property s

/-- The marked corner gives the eigenvalue equal to the move count minus eight. -/
theorem fixedFrame_mode (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : cubeGroup (fixedFrameLayers n) → ℝ, (∃ g, f g ≠ 0) ∧
      ∀ g, ∑ i, f (generator i * g) =
        ((Fintype.card (Generator (fixedFrameLayers n)) : ℝ) - 8) * f g := by
  let o : Fin n := ⟨0, by omega⟩
  let s : Sticker n := ⟨((o, o, o), (0, 1, 1)), by simp [IsSticker, IsNormal, Fits, o]⟩
  let mark (g : cubeGroup (fixedFrameLayers n)) : Pos n := cubie (g.val s)
  let σ (i : Fin n) : ℝ := (i.val : ℝ) - i.rev.val
  have hσ (i : Fin n) : σ i.rev = -σ i := by simp [σ]
  have ho : o ∈ fixedFrameLayers n := by
    simp [fixedFrameLayers, o]
    omega
  have hL (i : Fin n) : i.rev ∈ fixedFrameLayers n ↔ i ∈ fixedFrameLayers n := by
    simp only [fixedFrameLayers, Finset.mem_filter, Finset.mem_univ, true_and]
    change (2 * (n - (i.val + 1)) + 1 ≠ n) ↔ (2 * i.val + 1 ≠ n)
    have hi := i.isLt
    omega
  refine ⟨fun g => σ (mark g).1, ⟨1, ?_⟩, ?_⟩
  · change (o.val : ℝ) - (o.rev.val : ℝ) ≠ 0
    have ho' : (o.val : ℝ) = 0 := by simp [o]
    have hpos : 0 < o.rev.val := by change 0 < n - (0 + 1); omega
    have hpos' : 0 < (o.rev.val : ℝ) := by exact_mod_cast hpos
    linarith
  · intro g
    have hp := (preserves_layers _ hL g s).mpr ⟨ho, ho, ho⟩
    have step (i : Generator (fixedFrameLayers n)) :
        mark (generator i * g) = positionStep i.1 i.2.1.val i.2.2 (mark g) :=
      generator_cubie i (g.val s)
    simpa only [step] using sum_coordinate _ (mark g) hp.2.1 hp.2.2 σ hσ

end OMA.R_mo_438553_R1

theorem OMA.solution : OMA.R_mo_438553_R1.H2 :=
  OMA.R_mo_438553_R1.fixedFrame_mode
