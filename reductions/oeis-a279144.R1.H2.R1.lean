import OMAReductions.R_oeis_a279144_R1

/-!
The origin is the low bit of the register below. From stage twelve the six
successive axis masks are 469, 320, 21, 448, 341 and 0. The transition also
tracks the dark cell at x = 9. When the phase is 2 modulo 3, the left
neighbor of that endpoint is dark and an exterior neighbor must prevent a
birth. In all other phases the left neighbor alone prevents it.

The two hypotheses ask only for exterior cell observations at fixed sites.
The implication verifies the initial cone and all six register transitions.
-/

namespace OMA.R_oeis_a279144_R1_H2_R1

open OMA.S_oeis_a279144

/-- In two of the six phases the endpoint needs one lit exterior neighbor.
At the other four phases its left neighbor is already lit. -/
def H1 : Prop := ∀ t : ℕ, 12 ≤ t → t%3=2 →
    cell 137 t 9 1=true ∨ cell 137 t 10 0=true

/-- The remaining checks above the axis involve three columns and only the
listed time residues. -/
def H2 : Prop := ∀ t : ℕ, 12 ≤ t →
    ((t%2=1 → cell 137 t 3 1=true) ∧
     (t%6=5 → cell 137 t 5 1=true) ∧
     ((t%6=2 ∨ t%6=5) → cell 137 t 7 1=false))

lemma reflect_y (t : ℕ) (x y : ℤ) : cell 137 t x (-y) = cell 137 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -y+1 = -(y-1) by omega, show -y-1 = -(y+1) by omega,
      ih x y, ih (x+1) y, ih (x-1) y, ih x (y-1), ih x (y+1)]
    congr 1
    omega

lemma transpose (t : ℕ) (x y : ℤ) : cell 137 t y x = cell 137 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih x y, ih x (y+1), ih x (y-1), ih (x+1) y, ih (x-1) y]
    congr 1
    omega

/- The neighbor domination and alternating diagonal arguments are adapted from
Connor Anderson's proof for the reverse reading of the same automaton,
https://github.com/lefttosolve2/open-math-agents/pull/35114 . -/
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
lemma transverse (t : ℕ) :
    (∀ x : ℕ, x%2=0 → cell 137 t x 0=false → cell 137 t x 1=false) ∧
    cell 137 t 1 1 = decide (t%2=1) := by
  let step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
    (137 : ℕ).testBit ((f x y).toNat + 2*((f (x+1) y).toNat +
      (f (x-1) y).toNat + (f x (y+1)).toNat + (f x (y-1)).toNat))

  have cell_step (t : ℕ) : cell 137 (t+1) = step (cell 137 t) := rfl

  /- A live odd site forces all of its even neighbors to be live. -/
  let dominated (f : ℤ → ℤ → Bool) : Prop :=
    ∀ x y : ℤ, (x+y)%2=1 → f x y=true →
      f (x+1) y=true ∧ f (x-1) y=true ∧ f x (y+1)=true ∧ f x (y-1)=true

  have dark_even_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) :
      f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    have ea := h (x+1) y (by omega)
    have we := h (x-1) y (by omega)
    have no := h x (y+1) (by omega)
    have so := h x (y-1) (by omega)
    simp only [add_sub_cancel_right,sub_add_cancel,hc] at ea we no so
    grind

  have dark_even_birth {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) : step f x y=true := by
    obtain ⟨e,w,n,s⟩ := dark_even_neighbors h x y hp hc
    simp only [step,hc,e,w,n,s]
    decide

  have odd_birth_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=1) : step f x y=true ↔
        f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    cases hc : f x y with
    | false =>
      unfold step
      rw [hc]
      cases f (x+1) y <;> cases f (x-1) y <;> cases f x (y+1) <;> cases f x (y-1) <;> decide
    | true =>
      obtain ⟨e,w,n,s⟩ := h x y hp hc
      simp only [step,hc,e,w,n,s]
      decide

  have domination_preserved {f : ℤ → ℤ → Bool} (h : dominated f) : dominated (step f) := by
    intro x y hp hc
    obtain ⟨e,w,n,s⟩ := (odd_birth_neighbors h x y hp).mp hc
    exact ⟨dark_even_birth h _ _ (by omega) e,dark_even_birth h _ _ (by omega) w,
      dark_even_birth h _ _ (by omega) n,dark_even_birth h _ _ (by omega) s⟩

  have cell_dominated (t : ℕ) : dominated (cell 137 t) := by
    induction t with
    | zero =>
      intro x y hp on
      change decide (x=0 ∧ y=0)=true at on
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true on
      norm_num at hp
    | succ t ih => exact domination_preserved ih

  /- On a diagonal the four neighbors occur in equal pairs, so no live cell survives. -/
  have diagonal_flip (t : ℕ) (x : ℤ) : cell 137 (t+1) x x = !cell 137 t x x := by
    rw [cell_step]
    cases h : cell 137 t x x with
    | false => exact dark_even_birth (cell_dominated t) x x (by omega) h
    | true =>
      unfold step
      rw [h,← transpose t (x+1) x,← transpose t (x-1) x]
      cases cell 137 t x (x+1) <;> cases cell 137 t x (x-1) <;> decide

  have diagonal_phase (t : ℕ) (x : ℤ) :
      cell 137 t x x = if x=0 then decide (t%2=0) else decide (t%2=1) := by
    induction t with
    | zero => by_cases h : x=0 <;> simp [cell,h]
    | succ t ih =>
      rw [diagonal_flip,ih]
      by_cases hx : x=0 <;> rcases show t%2=0 ∨ t%2=1 by omega with hp|hp <;>
        simp [hx,hp,show (t+1)%2=1-t%2 by omega]

  constructor
  · intro x he hc
    exact (dark_even_neighbors (cell_dominated t) x 0 (by omega) hc).2.2.1
  · simpa using diagonal_phase t 1

lemma row_update (t x : ℕ) : cell 137 (t+1) x 0 =
    let c := cell 137 t x 0
    let e := cell 137 t (x+1 : ℕ) 0
    let w := cell 137 t (if x = 0 then 1 else x-1 : ℕ) 0
    let u := cell 137 t x 1
    if c then xor e w else !(e || w || u) := by
  dsimp only
  have hw : cell 137 t ((x : ℤ)-1) 0 = cell 137 t (if x=0 then 1 else x-1 : ℕ) 0 := by
    cases x with
    | zero =>
      change cell 137 t (-1) 0 = cell 137 t 1 0
      rw [transpose t 0 (-1), reflect_y t 0 1, transpose t 1 0]
    | succ x => simp
  rw [cell]
  simp only [zero_add, zero_sub, hw, reflect_y t (x : ℤ) 1,
    show ((x+1 : ℕ) : ℤ) = (x : ℤ)+1 by omega]
  cases cell 137 t (x : ℤ) 0 <;> cases cell 137 t ((x : ℤ)+1) 0 <;>
    cases cell 137 t ((if x=0 then 1 else x-1 : ℕ) : ℤ) 0 <;> cases cell 137 t (x : ℤ) 1 <;> decide

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2000000 in
lemma phase_step : ∀ (r : Fin 6) (i : Fin 9) (u : Bool),
    let m := ([469,320,21,448,341,0] : List ℕ)[r.val]!
    let m' := ([469,320,21,448,341,0] : List ℕ)[(r.val+1)%6]!
    (i.val%2=0 → m.testBit i.val=false → u=false) →
    (i.val=1 → u=decide (r.val%2=1)) →
    (i.val=3 → r.val%2=1 → u=true) →
    (i.val=5 → r.val=5 → u=true) →
    (i.val=7 → (r.val=2 ∨ r.val=5) → u=false) →
    let e := m.testBit (i.val+1)
    let w := m.testBit (if i.val=0 then 1 else i.val-1)
    (if m.testBit i.val then xor e w else !(e || w || u)) = m'.testBit i.val := by
  intro r i u
  fin_cases r <;> fin_cases i <;> cases u <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
/-- The finite initial cone is checked one update at a time. Each row mask
packs the nonnegative x-coordinates, starting at bit zero. -/
lemma initial_values :
    (∀ i : Fin 10, cell 137 12 i.val 0 = (469 : ℕ).testBit i.val) ∧
    (∀ i : Fin 12, cell 137 i.val 0 0 = decide (i.val%2=0)) := by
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
  have start : ∀ i j : Fin 43, let x := (i.val : ℤ)-21; let y := (j.val : ℤ)-21
      cell 137 0 x y = g 0 x y := by dsimp only [g, rows]; decide
  have transitions : ∀ t : Fin 12, ∀ i j : Fin 43,
      let x := (i.val : ℤ)-21; let y := (j.val : ℤ)-21; let k := t.val
      (137 : ℕ).testBit ((g k x y).toNat + 2 * ((g k (x+1) y).toNat +
        (g k (x-1) y).toNat + (g k x (y+1)).toNat + (g k x (y-1)).toNat)) =
        g (k+1) x y := by dsimp only [g, rows]; decide
  have grid (t : ℕ) (ht : t ≤ 12) (x y : ℤ)
      (hx : -21+(t : ℤ) ≤ x ∧ x ≤ 21-t) (hy : -21+(t : ℤ) ≤ y ∧ y ≤ 21-t) :
      cell 137 t x y = g t x y := by
    induction t generalizing x y with
    | zero =>
      let i : Fin 43 := ⟨(x+21).toNat,by omega⟩
      let j : Fin 43 := ⟨(y+21).toNat,by omega⟩
      have ix : (i.val : ℤ)-21=x := by dsimp [i]; omega
      have jy : (j.val : ℤ)-21=y := by dsimp [j]; omega
      simpa only [ix,jy] using start i j
    | succ k ih =>
      let i : Fin 43 := ⟨(x+21).toNat,by omega⟩
      let j : Fin 43 := ⟨(y+21).toNat,by omega⟩
      have ix : (i.val : ℤ)-21=x := by dsimp [i]; omega
      have jy : (j.val : ℤ)-21=y := by dsimp [j]; omega
      simp only [cell]
      rw [ih (by omega) x y (by omega) (by omega),
        ih (by omega) (x+1) y (by omega) (by omega), ih (by omega) (x-1) y (by omega) (by omega),
        ih (by omega) x (y+1) (by omega) (by omega), ih (by omega) x (y-1) (by omega) (by omega)]
      simpa only [ix,jy] using transitions ⟨k,by omega⟩ i j
  constructor
  · intro i
    have base : ∀ j : Fin 10, g 12 j.val 0 = (469 : ℕ).testBit j.val := by dsimp only [g, rows]; decide
    exact (grid 12 (by decide) i.val 0 (by omega) (by omega)).trans (base i)
  · intro i
    have base : ∀ j : Fin 12, g j.val 0 0 = decide (j.val%2=0) := by dsimp only [g, rows]; decide
    exact (grid i.val (by omega) 0 0 (by omega) (by omega)).trans (base i)

lemma axis_trace (h1 : H1) (h2 : H2) (t : ℕ) (ht : 12 ≤ t) :
    ∀ i : ℕ, i ≤ 9 → cell 137 t i 0 = ([469,320,21,448,341,0] : List ℕ)[t%6]!.testBit i := by
  induction t, ht using Nat.le_induction with
  | base => intro i hi; exact initial_values.1 ⟨i,by omega⟩
  | succ t ht ih =>
    intro i hi
    let m := ([469,320,21,448,341,0] : List ℕ)[t%6]!
    have endpoint_bit : ∀ r : Fin 6, ([469,320,21,448,341,0] : List ℕ)[r.val]!.testBit 9 = false := by decide
    by_cases hi9 : i=9
    · subst i
      have c : cell 137 t 9 0 = false := (ih 9 (by decide)).trans (endpoint_bit ⟨t%6,by omega⟩)
      have support : cell 137 t 8 0=true ∨ cell 137 t 9 1=true ∨ cell 137 t 10 0=true := by
        by_cases hp : t%3=2
        · exact Or.inr (h1 t ht hp)
        · left
          have table : ∀ r : Fin 6, r.val%3 ≠ 2 →
              ([469,320,21,448,341,0] : List ℕ)[r.val]!.testBit 8 = true := by decide
          exact (ih 8 (by decide)).trans (table ⟨t%6,by omega⟩ (by change (t%6)%3 ≠ 2; omega))
      rw [row_update]
      dsimp only
      change (if cell 137 t 9 0 then xor (cell 137 t 10 0) (cell 137 t 8 0)
        else !(cell 137 t 10 0 || cell 137 t 8 0 || cell 137 t 9 1)) = _
      rw [c, endpoint_bit ⟨(t+1)%6,by omega⟩]
      rcases support with h | h | h <;> simp [h]
    have small : i≤8 := by omega
    have he : cell 137 t (i+1 : ℕ) 0 = m.testBit (i+1) := ih _ (by omega)
    have h := phase_step ⟨t%6,by omega⟩ ⟨i,by omega⟩ (cell 137 t i 1)
      (fun he hc => (transverse t).1 i he ((ih i hi).trans hc))
      (fun hz => by
        change i=1 at hz
        subst i
        simpa only [Int.ofNat_one, Nat.mod_mod_of_dvd _ (by decide : 2∣6)] using (transverse t).2)
      (fun hz hr => by
        change i=3 at hz
        subst i
        exact (h2 t ht).1 (by change (t%6)%2=1 at hr; omega))
      (fun hz hr => by change i=5 at hz; subst i; exact (h2 t ht).2.1 hr)
      (fun hz hr => by change i=7 at hz; subst i; exact (h2 t ht).2.2 hr)
    rw [row_update]
    dsimp only
    rw [ih i hi, he, ih (if i=0 then 1 else i-1) (by split <;> omega)]
    simpa only [Nat.mod_add_mod] using h

lemma phase_value : ∀ r : Fin 6,
    (∑ x ∈ Finset.range 9,
      if ([469,320,21,448,341,0] : List ℕ)[(r.val+2)%6]!.testBit x
      then (2 : ℤ)^(8-x) else 0) - (if r.val%2=0 then 1 else 0) =
    (match (r.val+2)%6 with | 0 => 342 | 1 => 5 | 2 => 335 | 3 => 7 | 4 => 340 | _ => 0) := by decide

theorem main : H1 → H2 → OMA.R_oeis_a279144_R1.H2 := by
  intro he hu t ht
  change (∑ x ∈ Finset.range 9, if cell 137 (t+8) x 0 then (2 : ℤ)^(8-x) else 0) -
    (if cell 137 t 0 0 then 1 else 0) =
    (match (t+8)%6 with | 0 => 342 | 1 => 5 | 2 => 335 | 3 => 7 | 4 => 340 | _ => 0)
  have hc : cell 137 t 0 0 = decide ((t%6)%2=0) := by
    by_cases h : 12≤t
    · have hr : ∀ i : Fin 6, ([469,320,21,448,341,0] : List ℕ)[i.val]!.testBit 0 = decide (i.val%2=0) := by decide
      exact (axis_trace he hu t h 0 (by decide)).trans (hr ⟨t%6,by omega⟩)
    · simpa only [Nat.mod_mod_of_dvd _ (by decide : 2∣6)] using initial_values.2 ⟨t,by omega⟩
  have hsum : (∑ x ∈ Finset.range 9, if cell 137 (t+8) x 0 then (2 : ℤ)^(8-x) else 0) =
      ∑ x ∈ Finset.range 9, if ([469,320,21,448,341,0] : List ℕ)[(t+8)%6]!.testBit x
        then (2 : ℤ)^(8-x) else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [axis_trace he hu (t+8) (by omega) x (by have := Finset.mem_range.mp hx; omega)]
  rw [hsum, hc, show (t+8)%6 = (t%6+2)%6 by omega]
  simpa only [decide_eq_true_eq] using phase_value ⟨t%6,by omega⟩

end OMA.R_oeis_a279144_R1_H2_R1
