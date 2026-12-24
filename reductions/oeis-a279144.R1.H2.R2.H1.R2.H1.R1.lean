import OMAReductions.R_oeis_a279144_R1_H2_R2_H1_R2

/-!
# A boundary criterion for the core of Rule 137

Credit: @DTitovAI

The only odd sites in the patch that need exterior input are (6,3) and (7,2).
Each entrance has three neighbours outside the region. It suffices that at
least one of those three is lit at odd times. At even times the interior
site (6,2) does the job. This only places conditions on off-axis exterior
sites, and allows their individual states to fluctuate. Both tests would
follow, for example, if (7,3) is lit at each odd time from 13 onwards.
The converse in boundary_iff is for the interface pattern, not for the
axis conclusion alone.

The proof propagates a two-phase pattern on six even sites together with
ten dark odd sites. It uses the diagonal phase and odd-site domination in
oeis-a279144.R1.H2.R2 and the parity update in oeis-a279144.R1.H2.R2.H1.R2.
-/

namespace OMA.R_oeis_a279144_R1_H2_R2_H1_R2_H1_R1

open OMA.S_oeis_a279144
open OMA.R_oeis_a279144_R1_H2_R2 (local_rules)
open OMA.R_oeis_a279144_R1_H2_R2_H1_R2 (even_update)

/-- Exterior neighbours of (6,3). -/
def H1 : Prop := ∀ t : ℕ, 12 ≤ t → t % 2 = 1 →
  (cell 137 t 7 3 || cell 137 t 5 3 || cell 137 t 6 4) = true

/-- Exterior neighbours of (7,2). -/
def H2 : Prop := ∀ t : ℕ, 12 ≤ t → t % 2 = 1 →
  (cell 137 t 8 2 || cell 137 t 7 3 || cell 137 t 7 1) = true

theorem offNext (t : ℕ) (x y : ℤ) (odd : (x+y)%2=1)
    (h : (cell 137 t (x+1) y || cell 137 t (x-1) y ||
      cell 137 t x (y+1) || cell 137 t x (y-1)) = true) :
    cell 137 (t+1) x y = false := by
  cases hc : cell 137 t x y with
  | true =>
    obtain ⟨a,b,c,d⟩ := local_rules.1 t x y odd hc
    simp only [cell,hc,a,b,c,d]
    decide
  | false =>
    have rule : ∀ a b c d : Bool, (a || b || c || d) = true →
        (137 : ℕ).testBit (false.toNat + 2 * (a.toNat + b.toNat + c.toNat + d.toNat))
          = false := by decide
    simp only [cell,hc]
    exact rule _ _ _ _ h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
theorem initial :
    cell 137 12 2 0 = true ∧
    cell 137 12 3 1 = false ∧
    cell 137 12 4 0 = true ∧
    cell 137 12 4 2 = true ∧
    cell 137 12 5 1 = false ∧
    cell 137 12 6 2 = true ∧
    cell 137 12 2 1 = false ∧
    cell 137 12 3 0 = false ∧
    cell 137 12 4 1 = false ∧
    cell 137 12 3 2 = false ∧
    cell 137 12 4 3 = false ∧
    cell 137 12 5 0 = false ∧
    cell 137 12 5 2 = false ∧
    cell 137 12 6 1 = false ∧
    cell 137 12 6 3 = false ∧
    cell 137 12 7 2 = false := by
  -- Finite cone certificate adapted from the one in R1.H2.R2 (KeyJayY).
  let rows : List (List ℕ) := [[1],
    [0,2],
    [5,0,1],
    [0,10,12,14],
    [21,0,1,0,1],
    [0,42,60,62,60,62],
    [85,8,17,2,5,0,1],
    [0,162,196,232,240,250,252,254],
    [349,8,17,3,5,0,1,0,1],
    [20,682,965,1002,1009,1018,1020,1022,1020,1022],
    [1345,128,272,0,4,0,1,2,5,0,1],
    [28,2606,3143,3819,4081,4090,4092,4088,4080,4090,4092,4094],
    [5589,128,337,0,261,0,5,3,21,0,1,0,1]]
  let g (k : ℕ) (x y : ℤ) := if k < x.natAbs + y.natAbs then decide (k%2=1)
    else ((rows[k]!)[y.natAbs]!).testBit x.natAbs
  have start : ∀ i j : Fin 39, let x := (i.val : ℤ)-19
      let y := (j.val : ℤ)-19
      cell 137 0 x y = g 0 x y := by dsimp only [g, rows]; decide
  have transitions : ∀ t : Fin 12, ∀ i j : Fin 39,
      let x := (i.val : ℤ)-19
      let y := (j.val : ℤ)-19
      let k := t.val
      (137 : ℕ).testBit ((g k x y).toNat + 2 * ((g k (x+1) y).toNat +
        (g k (x-1) y).toNat + (g k x (y+1)).toNat + (g k x (y-1)).toNat)) =
        g (k+1) x y := by dsimp only [g, rows]; decide
  have grid (t : ℕ) (ht : t ≤ 12) (x y : ℤ)
      (hx : -19+(t : ℤ) ≤ x ∧ x ≤ 19-t) (hy : -19+(t : ℤ) ≤ y ∧ y ≤ 19-t) :
      cell 137 t x y = g t x y := by
    induction t generalizing x y with
    | zero =>
      let i : Fin 39 := ⟨(x+19).toNat,by omega⟩
      let j : Fin 39 := ⟨(y+19).toNat,by omega⟩
      have ix : (i.val : ℤ)-19=x := by dsimp [i]; omega
      have jy : (j.val : ℤ)-19=y := by dsimp [j]; omega
      simpa only [ix,jy] using start i j
    | succ k ih =>
      let i : Fin 39 := ⟨(x+19).toNat,by omega⟩
      let j : Fin 39 := ⟨(y+19).toNat,by omega⟩
      have ix : (i.val : ℤ)-19=x := by dsimp [i]; omega
      have jy : (j.val : ℤ)-19=y := by dsimp [j]; omega
      simp only [cell]
      rw [ih (by omega) x y (by omega) (by omega),
        ih (by omega) (x+1) y (by omega) (by omega), ih (by omega) (x-1) y (by omega) (by omega),
        ih (by omega) x (y+1) (by omega) (by omega), ih (by omega) x (y-1) (by omega) (by omega)]
      simpa only [ix,jy] using transitions ⟨k,by omega⟩ i j
  have e (x y : ℤ) (hx : -7 ≤ x ∧ x ≤ 7) (hy : -7 ≤ y ∧ y ≤ 7) :
      cell 137 12 x y = g 12 x y := grid 12 (by decide) x y (by omega) (by omega)
  refine ⟨(e 2 0 (by decide) (by decide)).trans ?_,
    (e 3 1 (by decide) (by decide)).trans ?_,
    (e 4 0 (by decide) (by decide)).trans ?_,
    (e 4 2 (by decide) (by decide)).trans ?_,
    (e 5 1 (by decide) (by decide)).trans ?_,
    (e 6 2 (by decide) (by decide)).trans ?_,
    (e 2 1 (by decide) (by decide)).trans ?_,
    (e 3 0 (by decide) (by decide)).trans ?_,
    (e 4 1 (by decide) (by decide)).trans ?_,
    (e 3 2 (by decide) (by decide)).trans ?_,
    (e 4 3 (by decide) (by decide)).trans ?_,
    (e 5 0 (by decide) (by decide)).trans ?_,
    (e 5 2 (by decide) (by decide)).trans ?_,
    (e 6 1 (by decide) (by decide)).trans ?_,
    (e 6 3 (by decide) (by decide)).trans ?_,
    (e 7 2 (by decide) (by decide)).trans ?_⟩
  all_goals
    dsimp only [g, rows]
    decide

set_option maxHeartbeats 1800000 in
theorem core (h₁ : H1) (h₂ : H2) (t : ℕ) (ht : 12 ≤ t) :
    let a := decide (t % 2 = 0)
    cell 137 t 2 0 = a ∧
    cell 137 t 3 1 = (!a) ∧
    cell 137 t 4 0 = a ∧
    cell 137 t 4 2 = a ∧
    cell 137 t 5 1 = (!a) ∧
    cell 137 t 6 2 = a ∧
    cell 137 t 2 1 = false ∧
    cell 137 t 3 0 = false ∧
    cell 137 t 4 1 = false ∧
    cell 137 t 3 2 = false ∧
    cell 137 t 4 3 = false ∧
    cell 137 t 5 0 = false ∧
    cell 137 t 5 2 = false ∧
    cell 137 t 6 1 = false ∧
    cell 137 t 6 3 = false ∧
    cell 137 t 7 2 = false := by
  induction t, ht using Nat.le_induction with
  | base => exact initial
  | succ t ht ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨h20,h31,h40,h42,h51,h62,h21,h30,h41,h32,h43,h50,h52,h61,h63,h72⟩
    have hn : decide ((t+1) % 2 = 0) = (!decide (t%2=0)) := by
      by_cases he : t % 2 = 0
      · have he' : (t+1)%2 ≠ 0 := by omega
        simp [he,he']
      · have he' : (t+1)%2 = 0 := by omega
        simp [he,he']
    have diag (i : ℤ) (hi : i ≠ 0) : cell 137 t i i = (!decide (t%2=0)) := by
      rw [local_rules.2.1 t i, if_neg hi]
      by_cases he : t % 2 = 0
      · simp [he]
      · have he' : t%2 = 1 := by omega
        simp [he']
    have d1 := diag 1 (by decide)
    have d2 := diag 2 (by decide)
    have d3 := diag 3 (by decide)
    have h10 := local_rules.2.2.1 t
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [local_rules.2.2.2 t 2]
      norm_num
      simp [h20,h10,h30,hn]
    · rw [even_update t 3 1 (by decide)]
      norm_num
      simp [h31,h41,h21,h32,h30,hn]
    · rw [local_rules.2.2.2 t 4]
      norm_num
      simp [h40,h30,h50,hn]
    · rw [even_update t 4 2 (by decide)]
      norm_num
      simp [h42,h52,h32,h43,h41,hn]
    · rw [even_update t 5 1 (by decide)]
      norm_num
      simp [h51,h61,h41,h52,h50,hn]
    · rw [even_update t 6 2 (by decide)]
      norm_num
      simp [h62,h72,h52,h63,h61,hn]
    · apply offNext t 2 1 (by decide)
      by_cases he : t % 2 = 0 <;> norm_num [d1,h20,he]
    · apply offNext t 3 0 (by decide)
      by_cases he : t % 2 = 0 <;> norm_num [h20,h31,he]
    · apply offNext t 4 1 (by decide)
      by_cases he : t % 2 = 0 <;> norm_num [h40,h31,he]
    · apply offNext t 3 2 (by decide)
      by_cases he : t % 2 = 0 <;> norm_num [h42,d2,he]
    · apply offNext t 4 3 (by decide)
      by_cases he : t % 2 = 0 <;> norm_num [h42,d3,he]
    · apply offNext t 5 0 (by decide)
      by_cases he : t % 2 = 0 <;> norm_num [h40,h51,he]
    · apply offNext t 5 2 (by decide)
      by_cases he : t % 2 = 0 <;> norm_num [h42,h51,he]
    · apply offNext t 6 1 (by decide)
      by_cases he : t % 2 = 0 <;> norm_num [h62,h51,he]
    · apply offNext t 6 3 (by decide)
      by_cases he : t % 2 = 0
      · norm_num [h62,he]
      · have hh := h₁ t ht (by omega)
        norm_num [h62,he] at hh ⊢
        exact hh
    · apply offNext t 7 2 (by decide)
      by_cases he : t % 2 = 0
      · norm_num [h62,he]
      · have hh := h₂ t ht (by omega)
        norm_num [h62,he] at hh ⊢
        exact hh

/-- Conversely the boundary test is necessary for this interface pattern.
If an entrance and its interior neighbour are dark, a dark entrance at the
next tick certifies a lit exterior neighbour. -/
private lemma witnessNext (t : ℕ) (x y : ℤ)
    (now : cell 137 t x y = false) (later : cell 137 (t+1) x y = false) :
    (cell 137 t (x+1) y || cell 137 t (x-1) y ||
      cell 137 t x (y+1) || cell 137 t x (y-1)) = true := by
  by_contra h
  have h' := Bool.eq_false_iff.mpr h
  simp only [Bool.or_eq_false_iff] at h'
  obtain ⟨⟨⟨east,west⟩,north⟩,south⟩ := h'
  simp only [cell,now,east,west,north,south] at later
  exact (by decide : (137 : ℕ).testBit (false.toNat + 2 *
    (false.toNat + false.toNat + false.toNat + false.toNat)) ≠ false) later

theorem boundary_iff : H1 ∧ H2 ↔ ∀ t : ℕ, 12 ≤ t →
    cell 137 t 6 2 = decide (t%2=0) ∧
    cell 137 t 6 3 = false ∧ cell 137 t 7 2 = false := by
  constructor
  · rintro ⟨h₁,h₂⟩ t ht
    obtain ⟨_,_,_,_,_,h62,_,_,_,_,_,_,_,_,h63,h72⟩ := core h₁ h₂ t ht
    exact ⟨h62,h63,h72⟩
  · intro hb
    constructor
    · intro t ht ho
      obtain ⟨h62,h63,_⟩ := hb t ht
      have hw := witnessNext t 6 3 h63 (hb (t+1) (by omega)).2.1
      norm_num [h62,ho] at hw ⊢
      exact hw
    · intro t ht ho
      obtain ⟨h62,_,h72⟩ := hb t ht
      have hw := witnessNext t 7 2 h72 (hb (t+1) (by omega)).2.2
      norm_num [h62,ho] at hw ⊢
      exact hw

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1_H2_R2_H1_R2.H1 := by
  intro h₁ h₂ t ht
  obtain ⟨h20,_,h40,_⟩ := core h₁ h₂ t (by omega)
  have h0 : cell 137 t 0 0 = decide (t%2=0) := by
    simpa using local_rules.2.1 t 0
  exact ⟨h0.trans h20.symm, h20.trans h40.symm⟩

end OMA.R_oeis_a279144_R1_H2_R2_H1_R2_H1_R1

