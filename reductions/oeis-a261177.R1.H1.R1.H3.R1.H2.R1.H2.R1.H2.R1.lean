import OMAReductions.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Reduction oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1 of oeis-a261177.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @sbkoth

/-! # Delacorte 7×7 corner / non-antipode case: eliminate all `dist²(48, 24) < 61`

Using the radial price certificate from `R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1` with `U 47`
raised from `6288` to `7040` (so `gap 47 s ≥ 0` holds unconditionally on all 49 sites including
corners), the total budget is `∑ U + ∑ V = 229952`, exceeding `4 * 57192 = 228768` by `1184`.

The seven disjoint divisor pairs `d = 17..23` contribute `56+24+88+32+128+40+104 = 472`. Whenever
label 48 is at a corner (`R = 72`), label 24 is not its antipode, and the squared grid distance
between labels 48 and 24 is strictly less than `61`, the pair `d = 24` (`{23, 47}`, `φ(24) = 8`)
contributes at least `968`, giving `472 + 968 = 1440 ≥ 1184` (a surplus of `256`).

This closes every placement in `H2` except the single `D₄` orbit where labels 48 and 24 sit at
squared distance `61` (up to symmetry, `(0, 0)` and `(5, 6)`). We split that sole remaining orbit
by whether label 36 (`i = 35`, weight `203`) occupies a corner (`H1`) or not (`H2`). -/

open scoped BigOperators
open Finset

namespace OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 96000000 in
set_option maxRecDepth 16000 in
private lemma close_lt_61 (g : Fin 49 → Fin 7 × Fin 7) (inj : Function.Injective g)
    (corner : (2 * ((g 47).1.val:ℤ) - 6)^2 + (2 * ((g 47).2.val:ℤ) - 6)^2 = 72)
    (not_antipode : ¬ ((g 47).1.val + (g 23).1.val = 6 ∧ (g 47).2.val + (g 23).2.val = 6))
    (d61 : (((g 47).1.val:ℤ) - ((g 23).1.val:ℤ))^2 + (((g 47).2.val:ℤ) - ((g 23).2.val:ℤ))^2 ≠ 61) :
    let x := fun i => 2 * ((g i).1.val : ℤ) - ((7:ℤ)-1)
    let y := fun i => 2 * ((g i).2.val : ℤ) - ((7:ℤ)-1)
    (∑ d ∈ Icc 1 (49/2),
      let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
      (d.totient:ℤ) * ((s.card:ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
         (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2)) ≤ 4*(57192:ℤ) := by
  let X (s : Fin 7 × Fin 7) : ℤ := 2 * (s.1.val : ℤ) - ((7 : ℤ) - 1)
  let Y (s : Fin 7 × Fin 7) : ℤ := 2 * (s.2.val : ℤ) - ((7 : ℤ) - 1)
  let R (s : Fin 7 × Fin 7) : ℤ := (X s)^2 + (Y s)^2
  have hd_lt : (((g 47).1.val:ℤ) - ((g 23).1.val:ℤ))^2 + (((g 47).2.val:ℤ) - ((g 23).2.val:ℤ))^2 < 61 := by
    have h : ∀ (a b : Fin 7 × Fin 7),
        (2 * (b.1.val:ℤ) - 6)^2 + (2 * (b.2.val:ℤ) - 6)^2 = 72 →
        ¬ (b.1.val + a.1.val = 6 ∧ b.2.val + a.2.val = 6) →
        ((b.1.val:ℤ) - (a.1.val:ℤ))^2 + ((b.2.val:ℤ) - (a.2.val:ℤ))^2 ≠ 61 →
        ((b.1.val:ℤ) - (a.1.val:ℤ))^2 + ((b.2.val:ℤ) - (a.2.val:ℤ))^2 < 61 := by
      decide +kernel
    exact h (g 23) (g 47) corner not_antipode d61
  let labels (d : ℕ) : Finset (Fin 49) := univ.filter (fun i => d ∣ i.val + 1)
  let weight (i : Fin 49) : ℤ :=
    ∑ d ∈ Icc 1 24, if i ∈ labels d then (d.totient : ℤ) * ((labels d).card : ℤ) else 0
  let W (i : Fin 49) : ℤ := (#[49,73,81,97,85,121,91,121,111,125,89,161,85,133,141,145,81,163,85,165,147,133,93,201,85,109,111,157,49,197,49,145,121,105,127,203,49,109,117,189,49,205,49,157,171,117,49,225,91] : Array ℤ)[i.val]?.getD 0
  let U (i : Fin 49) : ℤ := (#[0,192,256,544,320,1272,424,1272,920,1432,384,2960,320,1752,2072,2232,256,3064,320,3168,2312,1752,464,5312,320,856,920,2752,0,5024,0,2232,1272,728,1512,5456,0,856,1128,4448,0,5600,0,2752,3480,1128,0,7040,424] : Array ℤ)[i.val]?.getD 0
  let V (s : Fin 7 × Fin 7) : ℤ :=
    (#[9160,5412,3568,3084,3568,5412,9160,5412,2632,1396,1040,1396,2632,5412,3568,1396,392,196,392,1396,3568,3084,1040,196,0,196,1040,3084,3568,1396,392,196,392,1396,3568,5412,2632,1396,1040,1396,2632,5412,9160,5412,3568,3084,3568,5412,9160] : Array ℤ)[7*s.1.val+s.2.val]?.getD 0
  have weight_eq : ∀ i : Fin 49, weight i = W i := by
    dsimp only [weight, labels, W]
    decide +kernel
  let gap (i : Fin 49) (s : Fin 7 × Fin 7) : ℤ := U i + V s - W i * R s
  have allowed : ∀ (i : Fin 49) (s : Fin 7 × Fin 7), 0 ≤ gap i s := by
    dsimp only [gap, U, V, W, R, X, Y]
    decide +kernel
  have nonneg (i : Fin 49) : 0 ≤ gap i (g i) := allowed i (g i)
  let fine (d : ℕ) : ℤ := (d.totient : ℤ) *
    ((∑ i ∈ labels d, X (g i))^2 + (∑ i ∈ labels d, Y (g i))^2)
  have fine_nonneg (d : ℕ) : 0 ≤ fine d := by
    dsimp only [fine]
    positivity
  have dissection : (∑ i, W i * R (g i)) =
      ∑ d ∈ Icc 1 24, (d.totient : ℤ) * ((labels d).card : ℤ) * (∑ i ∈ labels d, R (g i)) := by
    simp only [← weight_eq, weight, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum]
    rw [show labels d = univ.filter (fun i => i ∈ labels d) by ext; simp]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i ∈ labels d <;> simp [h]
  let e : (Fin 49) ≃ (Fin 7 × Fin 7) := Equiv.ofBijective g
    ⟨inj, (Finite.injective_iff_surjective_of_equiv finProdFinEquiv.symm).mp inj⟩
  have site : (∑ i, V (g i)) = ∑ s, V s := e.sum_comp V
  have money : (∑ i, U i) + (∑ s, V s) = (229952 : ℤ) := by
    dsimp only [U, V]
    decide +kernel
  have ledger : (∑ i, gap i (g i)) = 229952 - (∑ i, W i * R (g i)) := by
    simp only [gap, Finset.sum_sub_distrib, Finset.sum_add_distrib, site, money]
  have pair17 : 56 ≤ gap 16 (g 16) + gap 33 (g 33) + fine 17 := by
    have h : ∀ (a b : Fin 7 × Fin 7), 56 ≤ gap 16 a + gap 33 b +
        16 * ((X a + X b)^2 + (Y a + Y b)^2) := by
      dsimp only [gap, U, V, W, R, X, Y]
      decide +kernel
    have members : labels 17 = ({16, 33} : Finset (Fin 49)) := by
      dsimp only [labels]; decide +kernel
    have value : Nat.totient 17 = 16 := by decide
    simpa [fine, members, value, show (16 : Fin 49) ≠ 33 by decide] using h (g 16) (g 33)
  have pair18 : 24 ≤ gap 17 (g 17) + gap 35 (g 35) + fine 18 := by
    have h : ∀ (a b : Fin 7 × Fin 7), 24 ≤ gap 17 a + gap 35 b +
        6 * ((X a + X b)^2 + (Y a + Y b)^2) := by
      dsimp only [gap, U, V, W, R, X, Y]
      decide +kernel
    have members : labels 18 = ({17, 35} : Finset (Fin 49)) := by
      dsimp only [labels]; decide +kernel
    have value : Nat.totient 18 = 6 := by decide
    simpa [fine, members, value, show (17 : Fin 49) ≠ 35 by decide] using h (g 17) (g 35)
  have pair19 : 88 ≤ gap 18 (g 18) + gap 37 (g 37) + fine 19 := by
    have h : ∀ (a b : Fin 7 × Fin 7), 88 ≤ gap 18 a + gap 37 b +
        18 * ((X a + X b)^2 + (Y a + Y b)^2) := by
      dsimp only [gap, U, V, W, R, X, Y]
      decide +kernel
    have members : labels 19 = ({18, 37} : Finset (Fin 49)) := by
      dsimp only [labels]; decide +kernel
    have value : Nat.totient 19 = 18 := by decide
    simpa [fine, members, value, show (18 : Fin 49) ≠ 37 by decide] using h (g 18) (g 37)
  have pair20 : 32 ≤ gap 19 (g 19) + gap 39 (g 39) + fine 20 := by
    have h : ∀ (a b : Fin 7 × Fin 7), 32 ≤ gap 19 a + gap 39 b +
        8 * ((X a + X b)^2 + (Y a + Y b)^2) := by
      dsimp only [gap, U, V, W, R, X, Y]
      decide +kernel
    have members : labels 20 = ({19, 39} : Finset (Fin 49)) := by
      dsimp only [labels]; decide +kernel
    have value : Nat.totient 20 = 8 := by decide
    simpa [fine, members, value, show (19 : Fin 49) ≠ 39 by decide] using h (g 19) (g 39)
  have pair21 : 128 ≤ gap 20 (g 20) + gap 41 (g 41) + fine 21 := by
    have h : ∀ (a b : Fin 7 × Fin 7), 128 ≤ gap 20 a + gap 41 b +
        12 * ((X a + X b)^2 + (Y a + Y b)^2) := by
      dsimp only [gap, U, V, W, R, X, Y]
      decide +kernel
    have members : labels 21 = ({20, 41} : Finset (Fin 49)) := by
      dsimp only [labels]; decide +kernel
    have value : Nat.totient 21 = 12 := by decide
    simpa [fine, members, value, show (20 : Fin 49) ≠ 41 by decide] using h (g 20) (g 41)
  have pair22 : 40 ≤ gap 21 (g 21) + gap 43 (g 43) + fine 22 := by
    have h : ∀ (a b : Fin 7 × Fin 7), 40 ≤ gap 21 a + gap 43 b +
        10 * ((X a + X b)^2 + (Y a + Y b)^2) := by
      dsimp only [gap, U, V, W, R, X, Y]
      decide +kernel
    have members : labels 22 = ({21, 43} : Finset (Fin 49)) := by
      dsimp only [labels]; decide +kernel
    have value : Nat.totient 22 = 10 := by decide
    simpa [fine, members, value, show (21 : Fin 49) ≠ 43 by decide] using h (g 21) (g 43)
  have pair23 : 104 ≤ gap 22 (g 22) + gap 45 (g 45) + fine 23 := by
    have h : ∀ (a b : Fin 7 × Fin 7), 104 ≤ gap 22 a + gap 45 b +
        22 * ((X a + X b)^2 + (Y a + Y b)^2) := by
      dsimp only [gap, U, V, W, R, X, Y]
      decide +kernel
    have members : labels 23 = ({22, 45} : Finset (Fin 49)) := by
      dsimp only [labels]; decide +kernel
    have value : Nat.totient 23 = 22 := by decide
    simpa [fine, members, value, show (22 : Fin 49) ≠ 45 by decide] using h (g 22) (g 45)
  have pair24 : 968 ≤ gap 23 (g 23) + gap 47 (g 47) + fine 24 := by
    have h : ∀ (a b : Fin 7 × Fin 7),
        R b = 72 →
        ((b.1.val : ℤ) - (a.1.val : ℤ))^2 + ((b.2.val : ℤ) - (a.2.val : ℤ))^2 < 61 →
        968 ≤ gap 23 a + gap 47 b + 8 * ((X a + X b)^2 + (Y a + Y b)^2) := by
      dsimp only [gap, U, V, W, R, X, Y]
      decide +kernel
    have members : labels 24 = ({23, 47} : Finset (Fin 49)) := by
      dsimp only [labels]; decide +kernel
    have value : Nat.totient 24 = 8 := by decide
    simpa [fine, members, value, show (23 : Fin 49) ≠ 47 by decide] using h (g 23) (g 47) corner hd_lt
  let used : Finset (Fin 49) := {16,17,18,19,20,21,22,23,33,35,37,39,41,43,45,47}
  let pairs : Finset ℕ := {17,18,19,20,21,22,23,24}
  have pay := Finset.sum_le_univ_sum_of_nonneg (s := used) nonneg
  have fines := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fine) (show pairs ⊆ Icc 1 24 by dsimp only [pairs]; decide)
    (fun k _ _ => fine_nonneg k)
  have exact_sixteen (f : Fin 49 → ℤ) : (∑ i ∈ used, f i) = f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + (f 33 + (f 35 + (f 37 + (f 39 + (f 41 + (f 43 + (f 45 + (f 47))))))))))))))) := by
    dsimp only [used]
    rw [Finset.sum_insert (by decide : (16:Fin 49) ∉ ({17,18,19,20,21,22,23,33,35,37,39,41,43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (17:Fin 49) ∉ ({18,19,20,21,22,23,33,35,37,39,41,43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (18:Fin 49) ∉ ({19,20,21,22,23,33,35,37,39,41,43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (19:Fin 49) ∉ ({20,21,22,23,33,35,37,39,41,43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (20:Fin 49) ∉ ({21,22,23,33,35,37,39,41,43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (21:Fin 49) ∉ ({22,23,33,35,37,39,41,43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (22:Fin 49) ∉ ({23,33,35,37,39,41,43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (23:Fin 49) ∉ ({33,35,37,39,41,43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (33:Fin 49) ∉ ({35,37,39,41,43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (35:Fin 49) ∉ ({37,39,41,43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (37:Fin 49) ∉ ({39,41,43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (39:Fin 49) ∉ ({41,43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (41:Fin 49) ∉ ({43,45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (43:Fin 49) ∉ ({45,47} : Finset (Fin 49))),
        Finset.sum_insert (by decide : (45:Fin 49) ∉ ({47} : Finset (Fin 49))),
        Finset.sum_singleton]
  rw [exact_sixteen] at pay
  norm_num [pairs, Finset.sum_insert] at fines
  change (∑ d ∈ Icc 1 24, (d.totient : ℤ) *
    (((labels d).card : ℤ) * (∑ i ∈ labels d, R (g i)) -
      (∑ i ∈ labels d, X (g i))^2 - (∑ i ∈ labels d, Y (g i))^2)) ≤ 4 * (57192 : ℤ)
  have energy : (∑ d ∈ Icc 1 24, (d.totient : ℤ) *
    (((labels d).card : ℤ) * (∑ i ∈ labels d, R (g i)) -
      (∑ i ∈ labels d, X (g i))^2 - (∑ i ∈ labels d, Y (g i))^2)) =
      (∑ i, W i * R (g i)) - ∑ d ∈ Icc 1 24, fine d := by
    rw [dissection, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d _
    dsimp only [fine]
    ring
  rw [energy]
  omega

/-- Remaining `dist²(48, 24) = 61` orbit with label 36 in a corner. -/
def H1 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  ((2 * ((g 47).1.val:ℤ) - 6)^2 + (2 * ((g 47).2.val:ℤ) - 6)^2 = 72) →
  ¬ ((g 47).1.val + (g 23).1.val = 6 ∧ (g 47).2.val + (g 23).2.val = 6) →
  (((g 47).1.val:ℤ) - ((g 23).1.val:ℤ))^2 + (((g 47).2.val:ℤ) - ((g 23).2.val:ℤ))^2 = 61 →
  (2 * ((g 35).1.val:ℤ) - 6)^2 + (2 * ((g 35).2.val:ℤ) - 6)^2 = 72 →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7:ℤ)-1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7:ℤ)-1)
  (∑ d ∈ Icc 1 (49/2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient:ℤ) * ((s.card:ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
       (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2)) ≤ 4*(57192:ℤ)

/-- Remaining `dist²(48, 24) = 61` orbit with label 36 not in a corner. -/
def H2 : Prop := ∀ g : Fin 49 → Fin 7 × Fin 7, Function.Injective g →
  ((2 * ((g 47).1.val:ℤ) - 6)^2 + (2 * ((g 47).2.val:ℤ) - 6)^2 = 72) →
  ¬ ((g 47).1.val + (g 23).1.val = 6 ∧ (g 47).2.val + (g 23).2.val = 6) →
  (((g 47).1.val:ℤ) - ((g 23).1.val:ℤ))^2 + (((g 47).2.val:ℤ) - ((g 23).2.val:ℤ))^2 = 61 →
  (2 * ((g 35).1.val:ℤ) - 6)^2 + (2 * ((g 35).2.val:ℤ) - 6)^2 ≠ 72 →
  let x := fun i => 2 * ((g i).1.val : ℤ) - ((7:ℤ)-1)
  let y := fun i => 2 * ((g i).2.val : ℤ) - ((7:ℤ)-1)
  (∑ d ∈ Icc 1 (49/2),
    let s := univ.filter (fun i : Fin 49 => d ∣ i.val + 1)
    (d.totient:ℤ) * ((s.card:ℤ) * (∑ i ∈ s, ((x i)^2 + (y i)^2)) -
       (∑ i ∈ s, x i)^2 - (∑ i ∈ s, y i)^2)) ≤ 4*(57192:ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 g inj corner not_antipode
  by_cases d61 : (((g 47).1.val:ℤ) - ((g 23).1.val:ℤ))^2 + (((g 47).2.val:ℤ) - ((g 23).2.val:ℤ))^2 = 61
  · by_cases c35 : (2 * ((g 35).1.val:ℤ) - 6)^2 + (2 * ((g 35).2.val:ℤ) - 6)^2 = 72
    · exact h1 g inj corner not_antipode d61 c35
    · exact h2 g inj corner not_antipode d61 c35
  · exact close_lt_61 g inj corner not_antipode d61

end OMA.R_oeis_a261177_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
