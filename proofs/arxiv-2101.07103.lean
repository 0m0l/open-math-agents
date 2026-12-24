import OMAStatements.S_arxiv_2101_07103

/-!
# Nine-vertex counterexample to Estrada–Mugnolo, Conjecture 4.13

Two disjoint four-cliques on 0–3 and 5–8 are joined along the path 0–4–5.
The exact rational certificates below verify all four Moore–Penrose equations.
Source: https://arxiv.org/abs/2101.07103. Credit: @rleshner.
-/

namespace HubWitness
open OMA.S_arxiv_2101_07103

private abbrev V := Fin 9
private abbrev Mat := Matrix V V ℚ

private def adjacent (i j : V) : Prop := i ≠ j ∧
  ((i.val < 4 ∧ j.val < 4) ∨ (5 ≤ i.val ∧ 5 ≤ j.val) ∨
   (i = 4 ∧ (j = 0 ∨ j = 5)) ∨ (j = 4 ∧ (i = 0 ∨ i = 5)))

private def graph : SimpleGraph V where
  Adj := adjacent
  symm := ⟨by intro i j h; unfold adjacent at *; tauto⟩
  loopless := ⟨fun i h => h.1 rfl⟩

private instance : DecidableRel graph.Adj := fun i j => by
  change Decidable (adjacent i j)
  unfold adjacent
  infer_instance

private theorem connected : graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable graph).mpr
  refine ⟨4, ?_⟩
  have left : graph.Reachable 4 0 := SimpleGraph.Adj.reachable (by decide : graph.Adj 4 0)
  have right : graph.Reachable 4 5 := SimpleGraph.Adj.reachable (by decide : graph.Adj 4 5)
  intro i
  fin_cases i <;> first
    | exact SimpleGraph.Reachable.refl _
    | exact left
    | exact right
    | exact left.trans (SimpleGraph.Adj.reachable (by decide))
    | exact right.trans (SimpleGraph.Adj.reachable (by decide))

private def cls (i : V) : ℕ := if i.val = 0 then 0 else if i.val < 4 then 1 else
  if i.val = 4 then 2 else if i.val = 5 then 3 else 4

private def mk (T : List ℤ) (e d : ℤ) : Mat := fun i j =>
  ((T.getD (5 * cls i + cls j) 0 + if i = j ∧ (cls i = 1 ∨ cls i = 4) then e else 0 : ℤ) : ℚ) / d

private def P : Bias → Mat
  | .repelling => mk [27375, 35360, 9700, -17535, -44480, 21615, 57056, -13340, -23295, -54720, -4800, -21840, 60640, -4800, -21840, -17535, -44480, 9700, 27375, 35360, -23295, -54720, -13340, 21615, 57056] 23952 89820
  | .ordinary => mk [188, 152, 8, -136, -172, 152, 197, -28, -172, -208, 8, -28, 152, 8, -28, -136, -172, 8, 188, 152, -172, -208, -28, 152, 197] 81 324
  | .attracting => mk [78320, 37971, -700, -67696, -44163, 70544, 46233, -2644, -75472, -48537, 4160, -3744, 17264, 4160, -3744, -67696, -44163, -700, 78320, 37971, -75472, -48537, -2644, 70544, 46233] 16848 73008

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem mp_cert (b : Bias) : Penrose (lap graph b) (P b) := by
  cases b <;> unfold Penrose <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem weights :
    index (P .attracting) = 92065 / 1352 ∧ index (P .ordinary) = 61 ∧
    index (P .repelling) = 300719 / 4990 := by
  decide +kernel

/- On this diagonalizable Laplacian the spectral reciprocal construction is
the commuting group inverse. It too violates the proposed ordering. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private def GM : Mat := mk [455728, 224757, 3952, -386672, -249093, 399568, 266067, -10088, -442832, -280683, 15808, -22698, 104572, 15808, -22698, -386672, -249093, 3952, 455728, 224757, -442832, -280683, -10088, 399568, 266067] 97200 421200

private theorem group_certificate :
    lap graph .attracting * GM * lap graph .attracting = lap graph .attracting ∧
    GM * lap graph .attracting * GM = GM ∧
    lap graph .attracting * GM = GM * lap graph .attracting ∧
    index GM = 35507 / 520 ∧ index (P .ordinary) < index GM := by
  decide +kernel

private theorem cast_penrose {A B : Mat} (h : Penrose A B) :
    Penrose (A.map (Rat.castHom ℝ)) (B.map (Rat.castHom ℝ)) := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.map_mul] using congrArg (fun T : Mat => T.map (Rat.castHom ℝ)) h₁
  · simpa only [Matrix.map_mul] using congrArg (fun T : Mat => T.map (Rat.castHom ℝ)) h₂
  · simpa only [← Matrix.map_mul, Matrix.transpose_map] using congrArg (fun T : Mat => T.map (Rat.castHom ℝ)) h₃
  · simpa only [← Matrix.map_mul, Matrix.transpose_map] using congrArg (fun T : Mat => T.map (Rat.castHom ℝ)) h₄

private theorem cast_index (A : Mat) : index (A.map (Rat.castHom ℝ)) = ((index A : ℚ) : ℝ) := by
  simp [index, Matrix.map_apply, Rat.cast_sum]

end HubWitness
open OMA.S_arxiv_2101_07103 HubWitness in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2101_07103.main) := by
  intro claimed
  let cert (b : Bias) := (P b).map (Rat.castHom ℝ)
  have pen (b : Bias) : Penrose ((lap graph b).map (Rat.castHom ℝ)) (cert b) := by
    exact cast_penrose (mp_cert b)
  have h := (claimed graph connected cert pen).1
  change index ((P .attracting).map (Rat.castHom ℝ)) ≤ index ((P .ordinary).map (Rat.castHom ℝ)) at h
  rw [cast_index, cast_index, weights.1, weights.2.1] at h
  norm_num at h
