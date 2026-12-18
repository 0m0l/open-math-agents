import OMAReductions.R_mo_363120_R1_H2_R1

/-! When the first player opens up or right, the second player takes the other of those two
moves. This completes a diagonal increment. A down-left reply returns to the previous anchor
and is forbidden. We track the exact history, including which intermediate square was
visited for each increment. The strategy then runs right along the top row. If it reaches the
top-right corner, the second player answers down-left with right until the bottom of the wall.
The two remaining cases are a departure before the right wall and an interior down-left
opening. -/

namespace OMA.R_mo_363120_R1_H2_R1_H4_R1
open OMA.S_mo_363120

/-- The opponent leaves the top row via a down-left move before the right wall is reached.
The history contains exactly the diagonal climb and the prefix of right moves along the top row. -/
def H1 : Prop :=
  ∀ (k : ℕ) (s : Square k) (n : ℕ) (up : ℕ → Bool) (initial : Finset (Square k)),
    Even s.1.val → Even s.2.val → s.1.val + 4 ≤ s.2.val → s.2.val + n = 2 * k →
    (∀ z : Square k, z ∈ initial ↔
      (∃ i ≤ n, z.1.val = s.1.val + i ∧ z.2.val = s.2.val + i) ∨
      (∃ i < n, z.1.val = s.1.val + i + (if up i then 0 else 1) ∧
        z.2.val = s.2.val + i + (if up i then 1 else 0))) →
    ∀ (p r : Square k) (visited : Finset (Square k)),
      Even p.1.val → s.1.val + n + 2 ≤ p.1.val → p.1.val < 2 * k → p.2.val = 2 * k →
      r.1.val + 1 = p.1.val → r.2.val + 1 = p.2.val →
      (∀ z : Square k, z ∈ visited ↔ z ∈ initial ∨
        (s.1.val + n < z.1.val ∧ z.1.val ≤ p.1.val ∧ z.2.val = 2 * k)) →
      Winning k r (insert r visited)

/-- The second player wins after a down-left opening from an even start on or above the
diagonal, strictly below the top row and different from (2, 2). -/
def H2 : Prop :=
  ∀ (k : ℕ) (start first : Square k), Even start.1.val → Even start.2.val →
    start.1.val ≤ start.2.val → first.1.val + 1 = start.1.val →
    first.2.val + 1 = start.2.val → start.2.val < 2 * k →
    ¬ (start.1.val = 2 ∧ start.2.val = 2) → Winning k first {start, first}

/-- At an occupied right-wall anchor, if the right-wall squares below it are unvisited, the
second player can answer a down-left move by immediately returning to the right wall. -/
theorem descend (k : ℕ) :
    ∀ (height : ℕ) (p first : Square k) (visited : Finset (Square k)),
      p.1.val = 2 * k → p.2.val = height →
      first.1.val + 1 = p.1.val → first.2.val + 1 = p.2.val →
      p ∈ visited → (∀ z ∈ visited, z.1.val = 2 * k → p.2.val ≤ z.2.val) →
      Winning k first (insert first visited) := by
  intro height
  induction height using Nat.strong_induction_on with
  | h height ih =>
    intro p first visited px py fx fy pMem clear
    let q : Square k := (p.1, first.2)
    have qx : q.1.val = 2 * k := px
    have qy : q.2.val + 1 = p.2.val := fy
    have follow : Step first q := Or.inr (Or.inr ⟨fx.symm, rfl⟩)
    have fresh : q ∉ insert first visited := by
      intro hq
      rcases Finset.mem_insert.mp hq with eq | hq
      · have eqx := congrArg (fun z : Square k => z.1.val) eq
        have qeq : q.1.val = p.1.val := rfl
        omega
      · have := clear q hq qx
        omega
    refine Winning.step (q := q) follow fresh ?_
    intro r move rFresh
    rcases move with ⟨rx, ry⟩ | ⟨rx, ry⟩ | ⟨rx, _⟩
    · apply ih q.2.val (by omega) q r (insert q (insert first visited)) qx rfl rx ry
        (Finset.mem_insert_self _ _)
      intro z hz zx
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact le_rfl
      rcases Finset.mem_insert.mp hz with rfl | hz
      · omega
      · have := clear z hz zx
        omega
    · have eq : r = p := Prod.ext rx (Fin.ext (by omega))
      subst r
      exact (rFresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem pMem))).elim
    · have := r.1.isLt
      omega

private theorem insert_top_square {k anchor column : ℕ} {initial visited : Finset (Square k)}
    {q : Square k} (qx : q.1.val = column + 1) (qy : q.2.val = 2 * k)
    (above : anchor < q.1.val)
    (trace : ∀ z : Square k, z ∈ visited ↔ z ∈ initial ∨
      (anchor < z.1.val ∧ z.1.val ≤ column ∧ z.2.val = 2 * k)) (z : Square k) :
    z ∈ insert q visited ↔ z ∈ initial ∨
      (anchor < z.1.val ∧ z.1.val ≤ q.1.val ∧ z.2.val = 2 * k) := by
  constructor
  · intro hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Or.inr ⟨above, le_rfl, qy⟩
    · rcases (trace z).mp hz with old | ⟨lo, hi, hzTop⟩
      · exact Or.inl old
      · exact Or.inr ⟨lo, by omega, hzTop⟩
  · rintro (old | ⟨lo, hi, hzTop⟩)
    · exact Finset.mem_insert_of_mem ((trace z).mpr (Or.inl old))
    · by_cases eqx : z.1.val = q.1.val
      · have eq : z = q := Prod.ext (Fin.ext eqx) (Fin.ext (hzTop.trans qy.symm))
        exact Finset.mem_insert.mpr (Or.inl eq)
      · exact Finset.mem_insert_of_mem ((trace z).mpr (Or.inr ⟨lo, by omega, hzTop⟩))

/-- Once a horizontally unvisited suffix of the top row remains, selecting right on that row
solves the branch that reaches the top-right corner. All other branches leave by a down-left
step from an even top-row column. -/
theorem across_top (k : ℕ) (anchor : ℕ) (initial : Finset (Square k))
    (initialBound : ∀ z ∈ initial, z.1.val ≤ anchor)
    (depart : ∀ (p r : Square k) (visited : Finset (Square k)),
      Even p.1.val → anchor + 2 ≤ p.1.val → p.1.val < 2 * k → p.2.val = 2 * k →
      r.1.val + 1 = p.1.val → r.2.val + 1 = p.2.val →
      (∀ z : Square k, z ∈ visited ↔ z ∈ initial ∨
        (anchor < z.1.val ∧ z.1.val ≤ p.1.val ∧ z.2.val = 2 * k)) →
      Winning k r (insert r visited)) :
    ∀ (distance : ℕ) (first : Square k) (visited : Finset (Square k)),
      distance = 2 * k - first.1.val →
      Odd first.1.val → anchor < first.1.val → first.2.val = 2 * k →
      (∀ z : Square k, z ∈ visited ↔ z ∈ initial ∨
        (anchor < z.1.val ∧ z.1.val ≤ first.1.val ∧ z.2.val = 2 * k)) →
      Winning k first visited := by
  intro distance
  induction distance using Nat.strong_induction_on with
  | h distance ih =>
    intro first visited remaining odd above top trace
    have firstBound := first.1.isLt
    have room : first.1.val < 2 * k := by
      obtain ⟨m, hm⟩ := odd
      omega
    let q : Square k := (⟨first.1.val + 1, by omega⟩, first.2)
    have qx : q.1.val = first.1.val + 1 := rfl
    have qy : q.2.val = 2 * k := top
    have even : Even q.1.val := by
      obtain ⟨m, hm⟩ := odd
      exact ⟨m+1, by omega⟩
    have fresh : q ∉ visited := by
      intro hq
      rcases (trace q).mp hq with old | ⟨_, bound, _⟩
      · have := initialBound q old
        omega
      · omega
    have traceNext := insert_top_square qx qy (by omega) trace
    refine Winning.step (q := q) (Or.inr (Or.inr ⟨qx, rfl⟩)) fresh ?_
    intro r move rFresh
    rcases move with ⟨rx, ry⟩ | ⟨_, ry⟩ | ⟨rx, ry⟩
    · by_cases edge : q.1.val = 2 * k
      · apply descend k q.2.val q r _ edge rfl rx ry (Finset.mem_insert_self _ _)
        intro z hz zx
        rcases (traceNext z).mp hz with old | ⟨_, _, hzTop⟩
        · have := initialBound z old
          omega
        · omega
      · exact depart q r (insert q visited) even (by omega) (by omega) qy rx ry traceNext
    · have := r.2.isLt
      omega
    · have ryTop := (congrArg Fin.val ry).trans qy
      have oddNext : Odd r.1.val := by
        obtain ⟨m, hm⟩ := even
        exact ⟨m, by omega⟩
      exact ih (2 * k - r.1.val) (by omega) r (insert r (insert q visited)) rfl
        oddNext (by omega) ryTop (insert_top_square rx ryTop (by omega) traceNext)

theorem win_after_climb (depart : H1) (k : ℕ) (s first : Square k) (n : ℕ)
    (up : ℕ → Bool) (initial : Finset (Square k))
    (hx : Even s.1.val) (hy : Even s.2.val) (gap : s.1.val + 4 ≤ s.2.val)
    (reaches : s.2.val + n = 2 * k)
    (firstX : first.1.val = s.1.val + n + 1) (firstY : first.2.val = 2 * k)
    (history : ∀ z : Square k, z ∈ initial ↔
      (∃ i ≤ n, z.1.val = s.1.val + i ∧ z.2.val = s.2.val + i) ∨
      (∃ i < n, z.1.val = s.1.val + i + (if up i then 0 else 1) ∧
        z.2.val = s.2.val + i + (if up i then 1 else 0))) :
    Winning k first (insert first initial) := by
  let anchor := s.1.val + n
  have initialBound : ∀ z ∈ initial, z.1.val ≤ anchor := by
    intro z hz
    rcases (history z).mp hz with ⟨i, hi, zx, _⟩ | ⟨i, hi, zx, _⟩
    · dsimp [anchor]
      omega
    · have hOffset : (if up i then 0 else 1 : ℕ) ≤ 1 := by cases up i <;> decide
      dsimp [anchor]
      omega
  have odd : Odd first.1.val := by
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + (k - b), by omega⟩
  change first.1.val = anchor + 1 at firstX
  refine across_top k anchor initial initialBound
    (depart k s n up initial hx hy gap reaches history)
    (2 * k - first.1.val) first (insert first initial) rfl odd (by omega) firstY ?_
  intro z
  constructor
  · intro hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Or.inr ⟨by omega, le_rfl, firstY⟩
    · exact Or.inl hz
  · rintro (hz | ⟨lo, hi, hzTop⟩)
    · exact Finset.mem_insert_of_mem hz
    · have eq : z = first := Prod.ext (Fin.ext (by omega)) (Fin.ext (hzTop.trans firstY.symm))
      exact Finset.mem_insert.mpr (Or.inl eq)

theorem win_after_side (wall : H1) {k : ℕ} {s : Square k}
    (sx : Even s.1.val) (sy : Even s.2.val) (gap : s.1.val + 4 ≤ s.2.val) :
    ∀ (height : ℕ) (n : ℕ) (p first : Square k) (visited : Finset (Square k))
      (up : ℕ → Bool),
      p.1.val = s.1.val + n → p.2.val = s.2.val + n → 2 * k - p.2.val = height →
      (∀ z : Square k, z ∈ visited ↔
        (∃ i ≤ n, z.1.val = s.1.val + i ∧ z.2.val = s.2.val + i) ∨
        (∃ i < n, z.1.val = s.1.val + i + (if up i then 0 else 1) ∧
          z.2.val = s.2.val + i + (if up i then 1 else 0))) →
      ((first.1 = p.1 ∧ first.2.val = p.2.val + 1) ∨
        (first.1.val = p.1.val + 1 ∧ first.2 = p.2)) →
      Winning k first (insert first visited) := by
  intro height
  induction height using Nat.strong_induction_on with
  | h height ih =>
    intro n p first visited up px py distance history move
    have pyBound := p.2.isLt
    have firstYBound := first.2.isLt
    by_cases atTop : p.2.val = 2 * k
    · rcases move with ⟨_, fy⟩ | ⟨fx, fy⟩
      · omega
      · exact win_after_climb wall k s first n up visited sx sy gap (py.symm.trans atTop) (by omega)
          ((congrArg Fin.val fy).trans atTop) history
    let q : Square k := (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, by omega⟩)
    have qx : q.1.val = p.1.val + 1 := rfl
    have qy : q.2.val = p.2.val + 1 := rfl
    have qx' : q.1.val = s.1.val + (n + 1) := by omega
    have qy' : q.2.val = s.2.val + (n + 1) := by omega
    have intermediate : ∃ b : Bool, first.1.val = s.1.val + n + (if b then 0 else 1) ∧
        first.2.val = s.2.val + n + (if b then 1 else 0) := by
      rcases move with ⟨fx, fy⟩ | ⟨fx, fy⟩
      · exact ⟨true, by simpa [px] using congrArg Fin.val fx, by simp [fy, py]⟩
      · exact ⟨false, by simp [fx, px], by simpa [py] using congrArg Fin.val fy⟩
    obtain ⟨b, bx, by'⟩ := intermediate
    let nextUp (i : ℕ) : Bool := if i = n then b else up i
    have nextHistory : ∀ z : Square k, z ∈ insert q (insert first visited) ↔
        (∃ i ≤ n + 1, z.1.val = s.1.val + i ∧ z.2.val = s.2.val + i) ∨
        (∃ i < n + 1, z.1.val = s.1.val + i + (if nextUp i then 0 else 1) ∧
          z.2.val = s.2.val + i + (if nextUp i then 1 else 0)) := by
      intro z
      simp only [Finset.mem_insert, history z]
      constructor
      · rintro (rfl | rfl | ⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩)
        · exact Or.inl ⟨n + 1, le_rfl, qx', qy'⟩
        · exact Or.inr ⟨n, Nat.lt_succ_self n, by simpa [nextUp] using bx,
            by simpa [nextUp] using by'⟩
        · exact Or.inl ⟨i, by omega, hx, hy⟩
        · exact Or.inr ⟨i, by omega, by simpa [nextUp, hi.ne] using hx,
            by simpa [nextUp, hi.ne] using hy⟩
      · rintro (⟨i, hi, hx, hy⟩ | ⟨i, hi, hx, hy⟩)
        · by_cases eq : i = n + 1
          · subst i
            exact Or.inl (Prod.ext (Fin.ext (hx.trans qx'.symm)) (Fin.ext (hy.trans qy'.symm)))
          · exact Or.inr (Or.inr (Or.inl ⟨i, by omega, hx, hy⟩))
        · by_cases eq : i = n
          · subst i
            simp only [nextUp, if_pos rfl] at hx hy
            exact Or.inr (Or.inl (Prod.ext (Fin.ext (hx.trans bx.symm))
              (Fin.ext (hy.trans by'.symm))))
          · exact Or.inr (Or.inr (Or.inr ⟨i, by omega, by simpa [nextUp, eq] using hx,
              by simpa [nextUp, eq] using hy⟩))
    have follow : Step first q := by
      rcases move with ⟨fx, fy⟩ | ⟨fx, fy⟩
      · exact Or.inr (Or.inr ⟨by rw [qx, fx], Fin.ext (qy.trans fy.symm)⟩)
      · exact Or.inr (Or.inl ⟨Fin.ext (qx.trans fx.symm), by rw [qy, fy]⟩)
    have fresh : q ∉ insert first visited := by
      intro mem
      rcases Finset.mem_insert.mp mem with eq | mem
      · rcases move with ⟨fx, _⟩ | ⟨_, fy⟩
        · have eqx : q.1.val = p.1.val :=
            (congrArg (fun z : Square k => z.1.val) eq).trans (congrArg Fin.val fx)
          omega
        · have eqy : q.2.val = p.2.val :=
            (congrArg (fun z : Square k => z.2.val) eq).trans (congrArg Fin.val fy)
          omega
      · rcases (history q).mp mem with ⟨i, hi, hx, _⟩ | ⟨i, hi, hx, _⟩
        · omega
        · have offset : (if up i then 0 else 1 : ℕ) ≤ 1 := by
            cases up i <;> decide
          omega
    refine Winning.step (q := q) follow fresh ?_
    intro r reply rFresh
    rcases reply with ⟨rx, ry⟩ | reply
    · have eq : r = p := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      subst r
      have pMem : p ∈ visited := (history p).mpr (Or.inl ⟨n, le_rfl, px, py⟩)
      exact (rFresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem pMem))).elim
    · exact ih (2 * k - q.2.val) (by omega) (n + 1) q r (insert q (insert first visited))
        nextUp qx' qy' rfl nextHistory reply

theorem main : H1 → H2 → OMA.R_mo_363120_R1_H2_R1.H4 := by
  intro wall down k start first sx sy above step diagonal interior gapTwo
  rcases step with ⟨dx, dy⟩ | side
  · exact down k start first sx sy above dx dy (interior dx).1 (interior dx).2
  · have notDown : first.1.val + 1 ≠ start.1.val := by
      rcases side with ⟨ux, _⟩ | ⟨rx, _⟩
      · have ux' := congrArg Fin.val ux
        omega
      · omega
    have notDiagonal : start.1.val ≠ start.2.val := fun eq => notDown (diagonal eq)
    have notGapTwo := gapTwo notDown
    have gap : start.1.val + 4 ≤ start.2.val := by
      obtain ⟨a, ha⟩ := sx
      obtain ⟨b, hb⟩ := sy
      omega
    rw [Finset.pair_comm]
    apply win_after_side wall sx sy gap (2 * k - start.2.val) 0 start first {start}
      (fun _ => false) rfl rfl rfl _ side
    intro z
    constructor
    · intro hz
      rw [Finset.mem_singleton.mp hz]
      exact Or.inl ⟨0, le_rfl, rfl, rfl⟩
    · rintro (⟨i, hi, hx, hy⟩ | ⟨i, hi, _, _⟩)
      · have eq : i = 0 := by omega
        subst i
        exact Finset.mem_singleton.mpr (Prod.ext (Fin.ext hx) (Fin.ext hy))
      · omega

end OMA.R_mo_363120_R1_H2_R1_H4_R1
