import OMAReductions.R_oeis_a201993_R1
import Mathlib

/-!
Settle the three smallest Cantrell radii by explicit packings: a single
centre, two antipodal centres on the unit circle, and a regular hexagon of
radius 2. The rest of the finite table is split into mid-size radii 4
through 15 and large radii 16 through 27.
Credit: @josephabickel
-/

namespace OMA.R_oeis_a201993_R1_H1_R1

open OMA.S_oeis_a201993

private theorem packing_radius_one :
    ∃ c : Fin 1 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖c i‖ ≤ ((1 : ℕ) : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro i
    simp
  · intro i j hne
    exact (hne (Subsingleton.elim i j)).elim

private theorem packing_radius_two :
    ∃ c : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖c i‖ ≤ ((2 : ℕ) : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he : ‖e‖ = 1 := by
    simp [PiLp.norm_single, e]
  have hpm : dist e (-e) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ e, norm_smul, Real.norm_eq_abs, he]
    norm_num
  have hmp : dist (-e) e = 2 := by
    rw [dist_comm, hpm]
  refine ⟨fun i => if i = 0 then e else -e, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [e, he, PiLp.norm_single] <;> norm_num
  · intro i j hne
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · simpa [e] using hpm.ge
    · simpa [e] using hmp.ge
    · exact (hne rfl).elim

theorem packing_radius_three :
    ∃ c : Fin 6 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖c i‖ ≤ ((3 : ℕ) : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) := by
  let s : ℝ := Real.sqrt 3
  let P : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x y => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)
  let c : Fin 6 → EuclideanSpace ℝ (Fin 2) := fun i =>
    match i.val with
    | 0 => P 2 0
    | 1 => P 1 s
    | 2 => P (-1) s
    | 3 => P (-2) 0
    | 4 => P (-1) (-s)
    | _ => P 1 (-s)
  have hs : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have coord_zero (x y : ℝ) : P x y 0 = x := by simp [P]
  have coord_one (x y : ℝ) : P x y 1 = y := by simp [P]
  have nsq (x y : ℝ) : ‖P x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, coord_zero, coord_one]
  have dsq (x y u v : ℝ) : dist (P x y) (P u v) ^ 2 = (x - u) ^ 2 + (y - v) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, coord_zero, coord_one, coord_zero, coord_one]
    simp [Real.dist_eq, sq_abs]
  have wall : ∀ i, ‖c i‖ ≤ 2 := by
    intro i
    have : ‖c i‖ ^ 2 = 4 := by
      fin_cases i <;> simp [c, nsq, hs] <;> norm_num
    have hn : 0 ≤ ‖c i‖ := norm_nonneg _
    nlinarith
  have sep : ∀ i j, i ≠ j → 2 ≤ dist (c i) (c j) := by
    intro i j hne
    have : 4 ≤ dist (c i) (c j) ^ 2 := by
      fin_cases i <;> fin_cases j <;> first
        | exact (hne (by decide)).elim
        | simp [c, dsq, hs]; nlinarith
    have hd : 0 ≤ dist (c i) (c j) := dist_nonneg
    nlinarith
  refine ⟨c, fun i => (wall i).trans (by norm_num), sep⟩


/-- Mid-size packings for radii 4 through 15. -/
def H1 : Prop :=
  ∀ n k : ℕ,
    (n, k) ∈ ([(4, 11), (5, 18), (6, 26), (7, 37), (8, 49), (9, 63), (10, 79),
      (11, 97), (12, 116), (13, 138), (14, 161), (15, 186)] : List (ℕ × ℕ)) →
    ∃ c : Fin k → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖c i‖ ≤ (n : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j))

/-- Large finite packings for radii 16 through 27. -/
def H2 : Prop :=
  ∀ n k : ℕ,
    (n, k) ∈ ([(16, 213), (17, 241), (18, 272), (19, 304), (20, 338), (21, 374),
      (22, 412), (23, 451), (24, 492), (25, 535), (26, 580), (27, 627)] : List (ℕ × ℕ)) →
    ∃ c : Fin k → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖c i‖ ≤ (n : ℝ) - 1) ∧ (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j))

theorem main : H1 → H2 → OMA.R_oeis_a201993_R1.H1 := by
  intro hmid hhi n k hmem
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl⟩
    exact packing_radius_one
  · rcases h with ⟨rfl, rfl⟩
    exact packing_radius_two
  · rcases h with ⟨rfl, rfl⟩
    exact packing_radius_three
  · exact hmid n k (by simp [h])
  · exact hmid n k (by simp [h])
  · exact hmid n k (by simp [h])
  · exact hmid n k (by simp [h])
  · exact hmid n k (by simp [h])
  · exact hmid n k (by simp [h])
  · exact hmid n k (by simp [h])
  · exact hmid n k (by simp [h])
  · exact hmid n k (by simp [h])
  · exact hmid n k (by simp [h])
  · exact hmid n k (by simp [h])
  · exact hmid n k (by simp [h])
  · exact hhi n k (by simp [h])
  · exact hhi n k (by simp [h])
  · exact hhi n k (by simp [h])
  · exact hhi n k (by simp [h])
  · exact hhi n k (by simp [h])
  · exact hhi n k (by simp [h])
  · exact hhi n k (by simp [h])
  · exact hhi n k (by simp [h])
  · exact hhi n k (by simp [h])
  · exact hhi n k (by simp [h])
  · exact hhi n k (by simp [h])
  · exact hhi n k (by simp [h])

end OMA.R_oeis_a201993_R1_H1_R1
