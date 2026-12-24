import OMAReductions.R_oeis_a144743_R1_H2_R1

/-!
Credit: @kimihiro64.
This certifies a finite part of the previously reported modular exclusion
computation and keeps the seven residue restrictions in both unbounded cases.
-/

namespace OMA.R_oeis_a144743_R1_H2_R1_H2_R1

open OMA.S_oeis_a144743

private structure Row where
  m : ℕ
  cycle : List ℤ
  reject : List ℕ

private def rows : List Row := [
  ⟨161, [19], [2, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 40, 42, 44, 47, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 68, 70, 72, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 88, 89, 91, 93, 96, 98, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 114, 117, 119, 121, 124, 125, 126, 127, 128, 129, 131, 132, 133, 134, 135, 138, 140, 142, 144, 145, 147, 148, 149, 150, 151, 152, 154, 155, 156, 157, 159]⟩,
  ⟨439, [22], [18, 22, 25, 31, 38, 39, 46, 48, 53, 62, 66, 67, 71, 74, 76, 85, 87, 90, 92, 108, 113, 116, 130, 136, 137, 141, 143, 146, 153, 158, 160]⟩,
  ⟨223, [209], [8, 24, 43, 45, 64, 69, 94, 97, 99, 118, 120, 123]⟩,
  ⟨151, [106], [15, 95, 115, 122, 139]⟩,
  ⟨71, [19, 57, 67], [41]⟩,
  ⟨97, [56, 72, 67], [3]⟩,
  ⟨359, [341], [20]⟩
]

private def step (m : ℤ) (x : ℤ) : ℤ := (x ^ 2 - x - 1) % m

private def run (m : ℤ) : ℕ → ℤ
  | 0 => 3 % m
  | n + 1 => step m (run m n)

private theorem run_correct (m : ℤ) (n : ℕ) : run m n = a n % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih, a]
    exact ((((Int.mod_modEq (a n) m).pow 2).sub (Int.mod_modEq (a n) m)).sub
      (Int.ModEq.refl 1))

private def Row.closed (r : Row) : Bool :=
  decide (0 < r.m) && r.cycle.contains (run r.m 11) &&
    r.cycle.all (fun x => r.cycle.contains (step r.m x))

private def Row.possible (r : Row) (c : ℤ) : Bool :=
  r.cycle.any (fun x =>
    (List.range r.m).any (fun y =>
      decide ((y : ℤ)^2 % r.m = ((x^2-1)*(c^2-1)+1) % r.m)))

/-- The seven explicit necessary residue conditions for a short partner. -/
private def passes (c : ℤ) : Bool := rows.all (fun r => r.possible c)

private theorem wellFormed : rows.all (fun r => r.closed) = true := by decide +kernel

private theorem rejectChecked :
    rows.all (fun r => r.reject.all (fun c => !r.possible (c : ℤ))) = true := by decide +kernel

private theorem coverChecked :
    (List.range 159).all (fun c => rows.any (fun r => r.reject.contains (c+2))) = true := by
  decide +kernel

private theorem cycle_of_row {r : Row} (H : r.closed = true) {n : ℕ} (hn : 11 ≤ n) :
    run r.m n ∈ r.cycle := by
  have H' : (0 < r.m ∧ run r.m 11 ∈ r.cycle) ∧
      ∀ x ∈ r.cycle, step r.m x ∈ r.cycle := by
    simpa [Row.closed, Bool.and_eq_true, List.all_eq_true] using H
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => exact H'.1.2
  | succ k ih => exact H'.2 _ (by simpa using ih)

private theorem passes_of_square {n : ℕ} {c s : ℤ} (hn : 11 ≤ n)
    (he : s^2 = (a n^2-1)*(c^2-1)+1) : passes c = true := by
  unfold passes
  apply List.all_eq_true.mpr
  intro r hr
  have hv := List.all_eq_true.mp wellFormed r hr
  have hm : 0 < r.m := by
    have h' : (0 < r.m ∧ run r.m 11 ∈ r.cycle) ∧
        ∀ x ∈ r.cycle, step r.m x ∈ r.cycle := by
      simpa [Row.closed, Bool.and_eq_true, List.all_eq_true] using hv
    exact h'.1.1
  have hmp : (0 : ℤ) < r.m := by exact_mod_cast hm
  have hs0 := Int.emod_nonneg s (show (r.m : ℤ) ≠ 0 by omega)
  have hslt := Int.emod_lt_of_pos s hmp
  let q := (s % (r.m : ℤ)).toNat
  have hq : (q : ℤ) = s % (r.m : ℤ) := Int.toNat_of_nonneg hs0
  have hqlt : q < r.m := by exact_mod_cast (show (q : ℤ) < r.m by omega)
  have hrun : Int.ModEq r.m (run r.m n) (a n) := by
    rw [run_correct]
    exact Int.mod_modEq _ _
  have hh : ((run r.m n)^2-1)*(c^2-1)+1 ≡ s^2 [ZMOD (r.m : ℤ)] := by
    rw [he]
    exact (((hrun.pow 2).sub (Int.ModEq.refl 1)).mul (Int.ModEq.refl _)).add (Int.ModEq.refl 1)
  unfold Row.possible
  apply List.any_eq_true.mpr
  refine ⟨run r.m n, cycle_of_row hv hn, List.any_eq_true.mpr ⟨q, List.mem_range.mpr hqlt, ?_⟩⟩
  apply decide_eq_true
  rw [hq]
  exact ((Int.mod_modEq s (r.m : ℤ)).pow 2).trans hh.symm

private theorem big_of_passes {c : ℤ} (hc : 2 ≤ c) (hp : passes c = true) : 160 < c := by
  by_contra! hi
  let k := (c-2).toNat
  have hk : (k : ℤ) = c - 2 := Int.toNat_of_nonneg (by omega)
  have hkr : k < 159 := by omega
  have hh := List.all_eq_true.mp coverChecked k (List.mem_range.mpr hkr)
  obtain ⟨r, hr, hmem⟩ := List.any_eq_true.mp hh
  have hx : k+2 ∈ r.reject := by simpa using hmem
  have hb := List.all_eq_true.mp (List.all_eq_true.mp rejectChecked r hr) (k+2) hx
  have hcast : ((k+2 : ℕ) : ℤ) = c := by push_cast; omega
  unfold passes at hp
  have hf := List.all_eq_true.mp hp r hr
  rw [hcast, hf] at hb
  contradiction

/-- The remaining even partners are above 160 and pass the seven rows. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 ≤ n → ∀ c : ℤ, 160 < c → Even c →
    passes c = true → 2*c^2 ≤ a n → ¬ ∃ s : ℤ, s^2 = (a n^2-1)*(c^2-1)+1

/-- The remaining odd partners are above 160 and pass the seven rows. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → ∀ c : ℤ, 160 < c → Odd c →
    passes c = true → 2*c^2 ≤ a n → ¬ ∃ s : ℤ, s^2 = (a n^2-1)*(c^2-1)+1

theorem main : H1 → H2 → OMA.R_oeis_a144743_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn c hc hbound ⟨s, hs⟩
  have hp := passes_of_square hn hs
  have hbig := big_of_passes hc hp
  rcases Int.even_or_odd c with he | ho
  · exact h₁ n hn c hbig he hp hbound ⟨s,hs⟩
  · exact h₂ n hn c hbig ho hp hbound ⟨s,hs⟩

end OMA.R_oeis_a144743_R1_H2_R1_H2_R1

