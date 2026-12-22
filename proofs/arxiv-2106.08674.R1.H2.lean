import OMAReductions.R_arxiv_2106_08674_R1

-- Credit: @zy32tang
/- An elementary Peierls argument for one-independent percolation.

   If all open components were finite, the union of those meeting a
   horizontal segment would be finite. A signed crossing count, constant
   from row to row, forces a closed dual route from the right ray to the
   negative half of the axis. A shortest such route supplies a simple path.

   Of m crossed edges on this path at least m/9 can be selected with
   disjoint endpoints, by coloring the source faces modulo three. This
   leaves a summable union bound over direction words at q = 1 - 8⁻⁹.
   The argument needs no invariance or ergodicity of the probability law. -/

open OMA.S_arxiv_2106_08674 SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped Classical

namespace SquareDual

abbrev Pt := ℤ × ℤ

def gridLine : SimpleGraph ℤ := SimpleGraph.fromRel fun i j => j = i + 1
def grid := gridLine □ gridLine

def horiz (x y : ℤ) : grid.edgeSet :=
  ⟨s((x,y), (x+1,y)), by
    rw [SimpleGraph.mem_edgeSet, grid, boxProd_adj_left, gridLine, fromRel_adj]
    exact ⟨by omega, Or.inl rfl⟩⟩

def vert (x y : ℤ) : grid.edgeSet :=
  ⟨s((x,y), (x,y+1)), by
    rw [SimpleGraph.mem_edgeSet, grid, boxProd_adj_right, gridLine, fromRel_adj]
    exact ⟨by omega, Or.inl rfl⟩⟩

/-- Number the moves east, west, north and south. -/
def move (z : Pt) (d : Fin 4) : Pt :=
  if d = 0 then (z.1+1,z.2) else if d = 1 then (z.1-1,z.2)
  else if d = 2 then (z.1,z.2+1) else (z.1,z.2-1)

def crossed (z : Pt) (d : Fin 4) : grid.edgeSet :=
  if d = 0 then vert (z.1+1) z.2 else if d = 1 then vert z.1 z.2
  else if d = 2 then horiz z.1 (z.2+1) else horiz z.1 z.2

def shut (ω : Configuration grid) (z : Pt) (d : Fin 4) := ω (crossed z d) = false

def route (ω : Configuration grid) : Pt → Pt → Prop :=
  Relation.ReflTransGen (fun x y => ∃ d, shut ω x d ∧ move x d = y)

theorem slow_move (z : Pt) (d : Fin 4) : z.1 ≤ (move z d).1 + 1 := by
  unfold move
  split_ifs <;> dsimp <;> omega

private theorem corner (z : Pt) (d : Fin 4) (v : Pt) (h : v ∈ (crossed z d : Sym2 Pt)) :
    z.1 ≤ v.1 ∧ v.1 ≤ z.1+1 ∧ z.2 ≤ v.2 ∧ v.2 ≤ z.2+1 := by
  unfold crossed at h
  split_ifs at h <;> simp only [horiz,vert,Sym2.mem_iff] at h <;>
    rcases h with rfl | rfl <;> dsimp <;> omega

private def shade (z : Pt) : Fin 3 × Fin 3 :=
  (⟨(z.1 % 3).toNat,by omega⟩, ⟨(z.2 % 3).toNat,by omega⟩)

private theorem disjoint_crossings {z w : Pt} (ne : z ≠ w) (same : shade z = shade w)
    (d e : Fin 4) (v : Pt) (h : v ∈ (crossed z d : Sym2 Pt)) :
    v ∉ (crossed w e : Sym2 Pt) := by
  intro g
  have hz := corner z d v h
  have hw := corner w e v g
  have ex := congrArg (fun b : Fin 3 × Fin 3 => b.1.val) same
  have ey := congrArg (fun b : Fin 3 × Fin 3 => b.2.val) same
  dsimp [shade] at ex ey
  exact ne (Prod.ext (by omega) (by omega))

private theorem pack_crossings {m : ℕ} (v : Fin m → Pt) (d : Fin m → Fin 4)
    (inj : Function.Injective v) :
    ∃ S : Finset (Fin m), m ≤ 9 * S.card ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ p : Pt,
        p ∈ (crossed (v i) (d i) : Sym2 Pt) → p ∉ (crossed (v j) (d j) : Sym2 Pt) := by
  let F (c : Fin 3 × Fin 3) := Finset.univ.filter (fun i => shade (v i) = c)
  have sizes : m = ∑ c, (F c).card := by
    simpa [F] using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin m))) (t := Finset.univ)
      (f := fun i => shade (v i)) (fun _ _ => Finset.mem_univ _))
  obtain ⟨c,_,best⟩ := Finset.univ.exists_max_image (fun c => (F c).card) Finset.univ_nonempty
  refine ⟨F c, ?_, ?_⟩
  · calc
      m = ∑ a, (F a).card := sizes
      _ ≤ ∑ _ : Fin 3 × Fin 3, (F c).card := Finset.sum_le_sum best
      _ = _ := by simp
  · intro i hi j hj ne
    exact disjoint_crossings (inj.ne ne)
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) _ _

open Finset
open scoped Classical

theorem flux_cross (N : ℕ) (U : Finset (ℤ × ℤ)) (C : ℤ × ℤ → Prop)
    (base : ∀ i : ℤ, 0 ≤ i → i ≤ (N : ℤ) → (i, 0) ∈ U)
    (right : ∀ i : ℤ, (N : ℤ) ≤ i → C (i, 0))
    (hor : ∀ x y : ℤ, (¬ ((x, y) ∈ U ↔ (x+1, y) ∈ U)) → (C (x, y) ↔ C (x, y-1)))
    (ver : ∀ x y : ℤ, (¬ ((x, y) ∈ U ↔ (x, y+1) ∈ U)) → (C (x, y) ↔ C (x-1, y))) :
    ∃ x : ℤ, x < 0 ∧ C (x, 0) := by
  let u (x y : ℤ) : ℤ := if (x, y) ∈ U then 1 else 0
  let c (x y : ℤ) : ℤ := if C (x, y) then 1 else 0
  let H (x y : ℤ) := (u (x+1) y - u x y) * c x y
  let V (x y : ℤ) := (u x (y+1) - u x y) * c x y
  -- A nonzero difference allows us to use either of the two adjacent faces.
  have balance (x y : ℤ) : H x (y+1) - H x y = V (x+1) y - V x y := by
    have top : H x (y+1) = (u (x+1) (y+1) - u x (y+1)) * c x y := by
      by_cases same : (x, y+1) ∈ U ↔ (x+1, y+1) ∈ U
      · simp only [H, u, same, sub_self, zero_mul]
      · have cross : C (x, y+1) ↔ C (x, y) := by simpa using hor x (y+1) same
        simp only [H, c, cross]
    have side : V (x+1) y = (u (x+1) (y+1) - u (x+1) y) * c x y := by
      by_cases same : (x+1, y) ∈ U ↔ (x+1, y+1) ∈ U
      · simp only [V, u, same, sub_self, zero_mul]
      · have cross : C (x+1, y) ↔ C (x, y) := by simpa using ver (x+1) y same
        simp only [V, c, cross]
    rw [top, side]
    unfold H V
    ring
  let B := U.sup (fun p => p.1.natAbs + p.2.natAbs) + 1
  have bp : 0 < B := Nat.succ_pos _
  have outside (x y : ℤ) (h : x ≤ -(B : ℤ) ∨ (B : ℤ) ≤ x ∨ (B : ℤ) ≤ y) :
      u x y = 0 := by
    apply if_neg
    intro mem
    have lt : x.natAbs + y.natAbs < B :=
      Nat.lt_succ_of_le (le_sup (f := fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs) mem)
    omega
  let X (i : ℕ) : ℤ := (i : ℤ) - B
  have next (i : ℕ) : X (i+1) = X i + 1 := by unfold X; omega
  have lo : X 0 = -(B : ℤ) := by simp [X]
  have hi : X (2*B) = (B : ℤ) := by unfold X; omega
  let row (y : ℤ) := ∑ i ∈ range (2*B), H (X i) y
  have step (y : ℤ) : row (y+1) = row y := by
    apply sub_eq_zero.mp
    calc
      _ = ∑ i ∈ range (2*B), (V (X (i+1)) y - V (X i) y) := by
        unfold row
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [next, balance]
      _ = V (X (2*B)) y - V (X 0) y := sum_range_sub (fun i => V (X i) y) (2*B)
      _ = 0 := by
        rw [lo, hi]
        unfold V
        rw [outside B (y+1) (by omega), outside B y (by omega),
          outside (-(B : ℤ)) (y+1) (by omega), outside (-(B : ℤ)) y (by omega)]
        ring
  have constant (n : ℕ) : row n = row 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, step, ih]
  have clear : row 0 = 0 := by
    rw [← constant B]
    refine sum_eq_zero fun i _ => ?_
    unfold H
    rw [outside (X i + 1) B (by omega), outside (X i) B (by omega), sub_self, zero_mul]
  -- If no negative face is marked, the row at zero telescopes from one to zero.
  by_contra! no
  let g (x : ℤ) := if x < 0 then (1 : ℤ) else u x 0
  have first (x : ℤ) (hx : x ≤ N) : g x = 1 := by
    unfold g
    split
    · rfl
    · exact if_pos (base x (by omega) hx)
  have diff (x : ℤ) : H x 0 = g (x+1) - g x := by
    by_cases h : (N : ℤ) ≤ x
    · simp [H, c, g, right x h, show ¬ x < 0 by omega, show ¬ x + 1 < 0 by omega]
    rw [first (x+1) (by omega), first x (by omega), sub_self]
    by_cases neg : x < 0
    · simp [H, c, no x neg]
    · simp [H, u, base x (by omega) (by omega), base (x+1) (by omega) (by omega)]
  have nonzero : row 0 = -1 := by
    calc
      _ = ∑ i ∈ range (2*B), (g (X (i+1)) - g (X i)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [diff, next]
      _ = g (X (2*B)) - g (X 0) := sum_range_sub (fun i => g (X i)) (2*B)
      _ = -1 := by
        rw [hi, lo, first (-(B : ℤ)) (by omega)]
        simp [g, outside B 0 (by omega)]
  omega

/-- A finite union of open components covers the chosen segment.
    Every dual step crossing its boundary uses a closed edge. -/
private theorem long_route (ω : Configuration grid)
    (fin : ∀ v : Pt, {w | (openGraph grid ω).Reachable v w}.Finite) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z : Pt, z.1 < 0 ∧ route ω (m,0) z := by
  let R (i : ℕ) := {w | (openGraph grid ω).Reachable ((i:ℤ),0) w}
  have finite : (⋃ i ∈ Finset.range (N+1), R i).Finite :=
    (Finset.range (N+1)).finite_toSet.biUnion (fun i _ => fin _)
  let U := finite.toFinset
  have mem (z : Pt) : z ∈ U ↔ ∃ i : ℕ, i ≤ N ∧
      (openGraph grid ω).Reachable ((i:ℤ),0) z := by
    simp [U, R]
  have base (i : ℤ) (hi : 0 ≤ i) (h : i ≤ N) : (i,0) ∈ U := by
    apply (mem _).mpr
    refine ⟨i.toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg hi]
  have boundary (v w : Pt) (e : grid.edgeSet) (eq : e.val = s(v,w))
      (cut : ¬ (v ∈ U ↔ w ∈ U)) : ω e = false := by
    by_contra bad
    have on : ω e = true := Bool.eq_true_of_not_eq_false bad
    have adj : (openGraph grid ω).Adj v w :=
      (fromEdgeSet_adj _).mpr ⟨⟨e,on,eq⟩, ((grid.mem_edgeSet).mp (eq ▸ e.property)).ne⟩
    apply cut
    rw [mem,mem]
    exact ⟨fun ⟨i,hi,h⟩ => ⟨i,hi,h.trans adj.reachable⟩,
      fun ⟨i,hi,h⟩ => ⟨i,hi,h.trans adj.symm.reachable⟩⟩
  let C (z : Pt) := ∃ m : ℕ, N ≤ m ∧ route ω (m,0) z
  have right (i : ℤ) (h : (N:ℤ) ≤ i) : C (i,0) := by
    refine ⟨i.toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    exact Relation.ReflTransGen.refl
  have next {a b : Pt} (d : Fin 4) (h : shut ω a d) (k : move a d = b) :
      C a → C b := by
    rintro ⟨m,hm,hreach⟩
    exact ⟨m,hm,Relation.ReflTransGen.tail hreach ⟨d,h,k⟩⟩
  have hor (x y : ℤ) (cut : ¬ ((x,y) ∈ U ↔ (x+1,y) ∈ U)) :
      C (x,y) ↔ C (x,y-1) := by
    have closed := boundary _ _ (horiz x y) rfl cut
    refine ⟨next 3 closed rfl, next 2 ?_ ?_⟩
    · simpa [shut,crossed] using closed
    · simp [move]
  have ver (x y : ℤ) (cut : ¬ ((x,y) ∈ U ↔ (x,y+1) ∈ U)) :
      C (x,y) ↔ C (x-1,y) := by
    have closed := boundary _ _ (vert x y) rfl cut
    refine ⟨next 1 closed rfl, next 0 ?_ ?_⟩
    · simpa [shut,crossed] using closed
    · simp [move]
  obtain ⟨x,hx,m,hm,r⟩ := flux_cross N U C base right hor ver
  exact ⟨m,hm,(x,0),hx,r⟩

def cursor (step : (ℤ × ℤ) → Fin 4 → (ℤ × ℤ)) (x : ℤ × ℤ) {m : ℕ}
    (w : Fin m → Fin 4) : ℕ → ℤ × ℤ
  | 0 => x
  | n + 1 => if h : n < m then step (cursor step x w n) (w ⟨n, h⟩) else x

theorem walk_extract (step : (ℤ × ℤ) → Fin 4 → (ℤ × ℤ))
    (ok : (ℤ × ℤ) → Fin 4 → Prop) (slow : ∀ x d, x.1 ≤ (step x d).1 + 1)
    (m : ℕ) (z : ℤ × ℤ) (negative : z.1 < 0)
    (reach : Relation.ReflTransGen (fun x y => ∃ d, ok x d ∧ step x d = y) ((m : ℤ), 0) z) :
    ∃ w : Fin m → Fin 4,
      Function.Injective (fun i : Fin m => cursor step ((m : ℤ), 0) w i.val) ∧
      ∀ i : Fin m, ok (cursor step ((m : ℤ), 0) w i.val) (w i) := by
  classical
  -- A walk of length k from x to the fixed target z.
  let walk : ℕ → ℤ × ℤ → Prop := Nat.rec (motive := fun _ => ℤ × ℤ → Prop)
    (fun x => x = z) (fun _ prev x => ∃ d, ok x d ∧ prev (step x d))
  let lengths (x : ℤ × ℤ) : Set ℕ := {k | walk k x}
  let dist (x : ℤ × ℤ) := sInf (lengths x)
  have existsWalk (x : ℤ × ℤ)
      (h : Relation.ReflTransGen (fun a b => ∃ d, ok a d ∧ step a d = b) x z) :
      (lengths x).Nonempty := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, rfl⟩
    | head edge _ ih =>
      obtain ⟨d, hd, rfl⟩ := edge
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, d, hd, hk⟩
  have move (x : ℤ × ℤ) (hx : (lengths x).Nonempty) (hpos : 0 ≤ x.1) :
      ∃ d, ok x d ∧ (lengths (step x d)).Nonempty ∧ dist (step x d) < dist x := by
    have shortest : walk (dist x) x := Nat.sInf_mem hx
    cases h : dist x with
    | zero =>
      rw [h] at shortest
      change x = z at shortest
      subst x
      omega
    | succ k =>
      rw [h] at shortest
      change ∃ d, ok x d ∧ walk k (step x d) at shortest
      obtain ⟨d, hd, hk⟩ := shortest
      exact ⟨d, hd, ⟨k, hk⟩, Nat.lt_succ_of_le (Nat.sInf_le (s := lengths (step x d)) hk)⟩
  choose! dir hdir using move
  let path : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ)
    ((m : ℤ), 0) (fun _ x => step x (dir x))
  have next (i : ℕ) : path (i + 1) = step (path i) (dir (path i)) := rfl
  have inv (i : ℕ) (hi : i ≤ m) :
      (lengths (path i)).Nonempty ∧ (m : ℤ) ≤ (path i).1 + i := by
    induction i with
    | zero => exact ⟨existsWalk _ reach, by simp [path]⟩
    | succ i ih =>
      obtain ⟨hr, hx⟩ := ih (by omega)
      have good := hdir (path i) hr (by omega)
      rw [next]
      have := slow (path i) (dir (path i))
      exact ⟨good.2.1, by omega⟩
  have valid (i : ℕ) (hi : i < m) :
      ok (path i) (dir (path i)) ∧ dist (path (i + 1)) < dist (path i) := by
    obtain ⟨hr, hx⟩ := inv i hi.le
    have good := hdir (path i) hr (by omega)
    exact ⟨good.1, good.2.2⟩
  have dec : StrictAntiOn (fun i => dist (path i)) (Set.Iic m) :=
    strictAntiOn_Iic_of_succ_lt fun i hi => (valid i hi).2
  let w (i : Fin m) := dir (path i.val)
  have read (i : ℕ) (hi : i ≤ m) : cursor step ((m : ℤ), 0) w i = path i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [cursor, dif_pos (show i < m from hi), ih (by omega)]
  refine ⟨w, ?_, ?_⟩
  · intro i j hij
    change cursor step ((m : ℤ), 0) w i.val = cursor step ((m : ℤ), 0) w j.val at hij
    rw [read _ i.isLt.le, read _ j.isLt.le] at hij
    exact Fin.ext (dec.injOn i.isLt.le j.isLt.le (congrArg dist hij))
  · intro i
    rw [read _ i.isLt.le]
    exact (valid _ i.isLt).1

theorem closed_bound {V : Type} {G : SimpleGraph V} (μ : Measure (Configuration G))
    [IsProbabilityMeasure μ] (ind : oneIndependent G μ) (r : ℝ) (hr : 0 ≤ r)
    (bound : ∀ e : G.edgeSet, 1 - r ≤ (μ {ω | ω e = true}).toReal)
    {ι : Type} (S : Finset ι) (f : ι → G.edgeSet)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ v : V, v ∈ (f i : Sym2 V) → v ∉ (f j : Sym2 V)) :
    (μ {ω | ∀ i ∈ S, ω (f i) = false}).toReal ≤ r ^ S.card := by
  have single (e : G.edgeSet) : (μ {ω | ω e = false}).toReal ≤ r := by
    have meas : MeasurableSet {ω : Configuration G | ω e = true} :=
      (show Measurable (fun ω : Configuration G => ω e) from measurable_pi_apply e)
        (measurableSet_singleton true)
    have compl : {ω : Configuration G | ω e = false} = {ω | ω e = true}ᶜ := by
      ext ω
      simp
    rw [compl]
    change μ.real _ ≤ r
    rw [probReal_compl_eq_one_sub meas]
    exact sub_le_comm.mp (bound e)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have tail := ih (fun j hj k hk => sep j (Finset.mem_insert_of_mem hj)
      k (Finset.mem_insert_of_mem hk))
    let A : Set G.edgeSet := {f i}
    let B : Set G.edgeSet := f '' (↑S : Set ι)
    have disj : ∀ e ∈ A, ∀ g ∈ B, ∀ v : V, v ∈ (e : Sym2 V) → v ∉ (g : Sym2 V) := by
      rintro e he _ ⟨j, hj, rfl⟩
      have eq : e = f i := he
      subst e
      exact sep i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj)
        (fun eq => hi (eq.symm ▸ hj))
    -- Project onto one coordinate and the remaining finite tuple.
    have indep : IndepFun (fun ω : Configuration G => ω (f i))
        (fun ω : Configuration G => fun j : S => ω (f j)) μ :=
      (ind A B disj).comp (measurable_pi_apply (⟨f i, rfl⟩ : A))
        (measurable_pi_lambda _ fun j : S =>
          measurable_pi_apply (⟨f j, j, j.property, rfl⟩ : B))
    let E := {x : (↥S → Bool) | ∀ j, x j = false}
    have mE : MeasurableSet E := by
      unfold E
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter (fun j =>
        (show Measurable (fun x : (↥S → Bool) => x j) from measurable_pi_apply j)
          (measurableSet_singleton false))
    have mul := indep.measure_inter_preimage_eq_mul {false} E (measurableSet_singleton false) mE
    have pull : (fun ω : Configuration G => fun j : S => ω (f j)) ⁻¹' E =
        {ω | ∀ j ∈ S, ω (f j) = false} := by
      ext ω
      exact ⟨fun h j hj => h ⟨j,hj⟩, fun h j => h j j.property⟩
    rw [pull] at mul
    have split : {ω : Configuration G | ∀ j ∈ insert i S, ω (f j) = false} =
        ((fun ω : Configuration G => ω (f i)) ⁻¹' {false}) ∩ {ω | ∀ j ∈ S, ω (f j) = false} := by
      ext ω
      simp
    rw [split, mul, ENNReal.toReal_mul, Finset.card_insert_of_notMem hi, pow_succ']
    exact mul_le_mul (single _) tail ENNReal.toReal_nonneg hr

private def pathEvent (m : ℕ) (w : Fin m → Fin 4) : Set (Configuration grid) :=
  let v := fun i : Fin m => cursor move ((m:ℤ),0) w i.val
  {ω | Function.Injective v ∧ ∀ i, shut ω (v i) (w i)}

private def badAt (m : ℕ) : Set (Configuration grid) := ⋃ w, pathEvent m w

private theorem path_estimate (μ : Measure (Configuration grid)) [IsProbabilityMeasure μ]
    (ind : oneIndependent grid μ)
    (bound : ∀ e : grid.edgeSet, 1 - (1/8 : ℝ)^9 ≤ (μ {ω | ω e = true}).toReal)
    (m : ℕ) (w : Fin m → Fin 4) :
    μ.real (pathEvent m w) ≤ (1/8 : ℝ)^m := by
  let v := fun i : Fin m => cursor move ((m:ℤ),0) w i.val
  by_cases inj : Function.Injective v
  · obtain ⟨S,size,sep⟩ := pack_crossings v w inj
    let f := fun i : Fin m => crossed (v i) (w i)
    have sub : pathEvent m w ⊆ {ω | ∀ i ∈ S, ω (f i) = false} :=
      fun _ h i _ => h.2 i
    apply (measureReal_mono sub).trans
    apply (closed_bound μ ind _ (by positivity : 0 ≤ (1/8 : ℝ)^9) bound S f sep).trans
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) size
  · have empty : pathEvent m w = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ h => inj h.1)
    rw [empty, measureReal_empty]
    positivity

private theorem summable_paths (μ : Measure (Configuration grid)) [IsProbabilityMeasure μ]
    (ind : oneIndependent grid μ)
    (bound : ∀ e : grid.edgeSet, 1 - (1/8 : ℝ)^9 ≤ (μ {ω | ω e = true}).toReal) :
    (∑' m : ℕ, μ (badAt m)) ≠ ⊤ := by
  have tail (m : ℕ) : μ (badAt m) ≤ ENNReal.ofReal ((1/2 : ℝ)^m) := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    change μ.real (⋃ w, pathEvent m w) ≤ _
    calc
      _ ≤ ∑ w, μ.real (pathEvent m w) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin m → Fin 4, (1/8 : ℝ)^m :=
        Finset.sum_le_sum (fun w _ => path_estimate μ ind bound m w)
      _ = (1/2 : ℝ)^m := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
          Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
        norm_num
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum tail)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num))]
  exact ENNReal.ofReal_ne_top

end SquareDual

open SquareDual

theorem OMA.solution : OMA.R_arxiv_2106_08674_R1.H2 := by
  refine ⟨1 - (1/8 : ℝ)^9,by norm_num,?_⟩
  intro μ prob ind bound
  have stop := ae_eventually_notMem (@summable_paths μ prob ind bound)
  filter_upwards [stop] with ω h
  obtain ⟨N,hn⟩ := Filter.eventually_atTop.1 h
  by_contra none
  have fin (v : Pt) : {w | (openGraph grid ω).Reachable v w}.Finite := by
    by_contra inf
    exact none ⟨v,inf⟩
  obtain ⟨m,hm,z,hz,reach⟩ := long_route ω fin N
  obtain ⟨w,inj,closed⟩ := walk_extract move (shut ω) slow_move m z hz reach
  exact hn m hm (Set.mem_iUnion.mpr ⟨w,inj,closed⟩)
