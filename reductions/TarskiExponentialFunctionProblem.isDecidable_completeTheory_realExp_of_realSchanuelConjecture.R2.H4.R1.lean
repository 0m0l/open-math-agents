import OMAReductions.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R2

/-!
# Separation by a bound on the last regular root
Credit: @Katsurado

For a nonzero value p(x), append its reciprocal to the list of unknowns by
putting the new coordinate first. Incrementing every old index preserves the
parent's zero convention even when an input monomial uses an invalid index.

The arithmetic input is the Last Root bound of Macintyre and Wilkie, *On the
decidability of the real exponential field* (1996). The second input concerns
only the derivative of the explicit graph system. With variables ordered
(y,x), its derivative has diagonal blocks p(x) and DF(x).
-/

namespace OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R2_H4_R1

private theorem map_prim {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Primrec f) : Primrec (List.map f) :=
  Primrec.list_map Primrec.id (hf.comp Primrec.snd).to₂

/-- Integer coordinate bound on every nonsingular zero of a square system.
The bound depends only on that system, with no test polynomial input. -/
def H1 : Prop :=
  let Factor : Type := Bool × ℕ
  let Mon : Type := ℤ × List Factor
  let Poly : Type := List Mon
  let coord {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
    if h : i < n then x ⟨i, h⟩ else 0

  let factor {n : ℕ} (x : Fin n → ℝ) (v : Factor) : ℝ :=
    if v.1 then Real.exp (coord x v.2) else coord x v.2

  let mon {n : ℕ} (x : Fin n → ℝ) (m : Mon) : ℝ :=
    (m.1 : ℝ) * (m.2.map (factor x)).prod

  let value {n : ℕ} (p : Poly) (x : Fin n → ℝ) : ℝ := (p.map (mon x)).sum
  let system (s : List Poly) (x : Fin s.length → ℝ) (j : Fin s.length) : ℝ :=
    value (s.get j) x
  TarskiExponentialFunctionProblem.RealSchanuelConjecture →
    ∃ B : List Poly → ℕ, Computable B ∧ ∀ s (x : Fin s.length → ℝ),
      system s x = 0 → IsUnit (fderiv ℝ (system s) x) → ∀ j, |x j| ≤ (B s : ℝ)

/-- Invertibility of the Jacobian is preserved when adjoining the reciprocal
of a nonzero value. This local differential statement has no arithmetic or
computability assumption. -/
def H2 : Prop :=
  let Factor : Type := Bool × ℕ
  let Mon : Type := ℤ × List Factor
  let Poly : Type := List Mon
  let bump (v : Factor) : Factor := (v.1, v.2.succ)
  let shiftMon (m : Mon) : Mon := (m.1, m.2.map bump)
  let timesNew (m : Mon) : Mon := (m.1, (false, 0) :: m.2.map bump)
  let graph (u : Poly × List Poly) : List Poly :=
    (((-1, []) : Mon) :: u.1.map timesNew) :: u.2.map (List.map shiftMon)
  let coord {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
    if h : i < n then x ⟨i, h⟩ else 0

  let factor {n : ℕ} (x : Fin n → ℝ) (v : Factor) : ℝ :=
    if v.1 then Real.exp (coord x v.2) else coord x v.2

  let mon {n : ℕ} (x : Fin n → ℝ) (m : Mon) : ℝ :=
    (m.1 : ℝ) * (m.2.map (factor x)).prod

  let value {n : ℕ} (p : Poly) (x : Fin n → ℝ) : ℝ := (p.map (mon x)).sum
  let system (s : List Poly) (x : Fin s.length → ℝ) (j : Fin s.length) : ℝ :=
    value (s.get j) x
  let point (p : Poly) (s : List Poly) (x : Fin s.length → ℝ) (t : ℝ) :
      Fin (graph (p, s)).length → ℝ :=
    fun i => Nat.casesOn (motive := fun _ => ℝ) i.val t (coord x)
  ∀ p s (x : Fin s.length → ℝ), system s x = 0 → IsUnit (fderiv ℝ (system s) x) →
    value p x ≠ 0 → IsUnit (fderiv ℝ (system (graph (p,s))) (point p s x (value p x)⁻¹))

theorem main : H1 → H2 →
    OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R2.H4 := by
  intro root jac sc
  let Factor : Type := Bool × ℕ
  let Mon : Type := ℤ × List Factor
  let Poly : Type := List Mon
  let bump (v : Factor) : Factor := (v.1, v.2.succ)
  let shiftMon (m : Mon) : Mon := (m.1, m.2.map bump)
  let timesNew (m : Mon) : Mon := (m.1, (false, 0) :: m.2.map bump)
  let graph (u : Poly × List Poly) : List Poly :=
    (((-1, []) : Mon) :: u.1.map timesNew) :: u.2.map (List.map shiftMon)
  let coord {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
    if h : i < n then x ⟨i, h⟩ else 0

  let factor {n : ℕ} (x : Fin n → ℝ) (v : Factor) : ℝ :=
    if v.1 then Real.exp (coord x v.2) else coord x v.2

  let mon {n : ℕ} (x : Fin n → ℝ) (m : Mon) : ℝ :=
    (m.1 : ℝ) * (m.2.map (factor x)).prod

  let value {n : ℕ} (p : Poly) (x : Fin n → ℝ) : ℝ := (p.map (mon x)).sum
  let system (s : List Poly) (x : Fin s.length → ℝ) (j : Fin s.length) : ℝ :=
    value (s.get j) x
  let point (p : Poly) (s : List Poly) (x : Fin s.length → ℝ) (t : ℝ) :
      Fin (graph (p, s)).length → ℝ :=
    fun i => Nat.casesOn (motive := fun _ => ℝ) i.val t (coord x)
  have graph_prim : Primrec graph := by
    have h₁ : Primrec bump := Primrec.fst.pair (Primrec.succ.comp Primrec.snd)
    have h₂ : Primrec (fun m : Mon => m.2.map bump) := (map_prim h₁).comp Primrec.snd
    have hs : Primrec shiftMon := Primrec.fst.pair h₂
    have ht : Primrec timesNew :=
      Primrec.fst.pair (Primrec.list_cons.comp (Primrec.const ((false, 0) : Factor)) h₂)
    exact Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.const ((-1, []) : Mon)) ((map_prim ht).comp Primrec.fst))
      ((map_prim (map_prim hs)).comp Primrec.snd)
  have coord_zero (p : Poly) (s : List Poly) (x : Fin s.length → ℝ) (t : ℝ) : coord (point p s x t) 0 = t := by
    simp [coord, point, graph]

  have coord_succ (p : Poly) (s : List Poly) (x : Fin s.length → ℝ) (t : ℝ) (i : ℕ) : coord (point p s x t) i.succ = coord x i := by
    by_cases h : i < s.length
    · have h' : i.succ < (graph (p,s)).length := by simpa [graph] using h
      simp [coord, h, h', point]
    · have h' : ¬ i.succ < (graph (p,s)).length := by simpa [graph] using h
      simp [coord, h, h']

  have factor_shift (p : Poly) (s : List Poly) (x : Fin s.length → ℝ) (t : ℝ) :
      factor (point p s x t) ∘ bump = factor x := by
    funext v
    simp [Function.comp_def, factor, bump, coord_succ]

  have mon_shift (p : Poly) (s : List Poly) (x : Fin s.length → ℝ) (t : ℝ) (m : Mon) :
      mon (point p s x t) (shiftMon m) = mon x m := by
    simp [mon, shiftMon, List.map_map, factor_shift]

  have mon_new (p : Poly) (s : List Poly) (x : Fin s.length → ℝ) (t : ℝ) (m : Mon) :
      mon (point p s x t) (timesNew m) = t * mon x m := by
    have hz : factor (point p s x t) (false, 0) = t := by simp [factor, coord_zero]
    simp only [mon, timesNew, List.map_cons, List.prod_cons, List.map_map, hz, factor_shift]
    ring

  have value_cons {n : ℕ} (m : Mon) (l : Poly) (x : Fin n → ℝ) :
      value (m :: l) x = mon x m + value l x := by simp [value]

  have shift_value (p : Poly) (s : List Poly) (x : Fin s.length → ℝ) (t : ℝ) (q : Poly) :
      value (q.map shiftMon) (point p s x t) = value q x := by
    induction q with
    | nil => rfl
    | cons m l ih => simp only [List.map_cons, value_cons, mon_shift, ih]

  have scaled_value (p : Poly) (s : List Poly) (x : Fin s.length → ℝ) (t : ℝ) (q : Poly) :
      value (q.map timesNew) (point p s x t) = t * value q x := by
    induction q with
    | nil => simp [value]
    | cons m l ih => simp only [List.map_cons, value_cons, mon_new, ih, mul_add]

  have graph_zero (p : Poly) (s : List Poly) (x : Fin s.length → ℝ) (hx : system s x = 0) (hp : value p x ≠ 0) :
      system (graph (p,s)) (point p s x (value p x)⁻¹) = 0 := by
    have hrows : ∀ q ∈ s, value q x = 0 := by
      intro q hq
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hq
      rw [← hi]
      exact congrFun hx i
    funext j
    let row := (graph (p,s)).get j
    change value row (point p s x (value p x)⁻¹) = 0
    have hm : row ∈ graph (p,s) := List.get_mem _ _
    rcases List.mem_cons.mp hm with h | h
    · rw [h, value_cons, scaled_value]
      simp [mon, hp]
    · obtain ⟨q, hq, he⟩ := List.mem_map.mp h
      rw [← he, shift_value, hrows q hq]
  obtain ⟨B, hB, bound⟩ := root sc
  refine ⟨fun u => B (graph u), hB.comp graph_prim.to_comp, ?_⟩
  intro p s x hx hi
  change system s x = 0 at hx
  change IsUnit (fderiv ℝ (system s) x) at hi
  change value p x = 0 ∨ 1 / ((B (graph (p,s)) : ℝ) + 1) ≤ |value p x|
  by_cases hv : value p x = 0
  · exact Or.inl hv
  right
  let j : Fin (graph (p,s)).length := ⟨0, by simp [graph]⟩
  have hb := bound _ _ (graph_zero p s x hx hv) (jac p s x hx hi hv) j
  change |(value p x)⁻¹| ≤ (B (graph (p,s)) : ℝ) at hb
  rw [abs_inv] at hb
  rw [one_div]
  exact (inv_le_comm₀ (by positivity) (abs_pos.mpr hv)).2 (by linarith)

end OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R2_H4_R1
