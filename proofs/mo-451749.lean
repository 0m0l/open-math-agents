import OMAStatements.S_mo_451749

open OMA.S_mo_451749

namespace OMA.P_mo_451749

theorem some_adj (a b : ℤ) : pendantLine.Adj (some a) (some b) ↔ lineGraph.Adj a b := by
  change ((∃ i j : ℤ, some a = some i ∧ some b = some j ∧
    (i + 1 = j ∨ j + 1 = i)) ∨ _ ∨ _) ↔ _
  simp [lineGraph]

theorem leaf_adj : pendantLine.Adj (some 0) none := Or.inr (Or.inr ⟨rfl, rfl⟩)

def liftLine (k : ℤ) : lineGraph →g pendantLine where
  toFun x := some (x + k)
  map_rel' := by
    intro a b h
    apply (some_adj _ _).2
    change a + 1 = b ∨ b + 1 = a at h
    change a + k + 1 = b + k ∨ b + k + 1 = a + k
    omega

def projectLine (k : ℤ) : pendantLine →g lineGraph where
  toFun x := x.getD (-1) - k
  map_rel' := by
    intro a b h
    change (∃ i j : ℤ, a = some i ∧ b = some j ∧
      (i + 1 = j ∨ j + 1 = i)) ∨ (a = none ∧ b = some 0) ∨
      (a = some 0 ∧ b = none) at h
    change a.getD (-1) - k + 1 = b.getD (-1) - k ∨
      b.getD (-1) - k + 1 = a.getD (-1) - k
    rcases h with ⟨i, j, rfl, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Option.getD] <;> omega

theorem lowerBound {a b : ℤ} (p : lineGraph.Walk a b) : a - (p.length : ℤ) ≤ b := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hstep := h
    change _ + 1 = _ ∨ _ + 1 = _ at hstep
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem connected : pendantLine.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := pendantLine)).mpr
  have reach (x : ℤ) : lineGraph.Reachable 0 x := by
    induction x using Int.induction_on with
    | zero => exact .refl _
    | succ n ih => exact ih.trans (SimpleGraph.Adj.reachable (Or.inl rfl))
    | pred n ih =>
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      exact Or.inr (by omega)
  refine ⟨some 0, fun w => ?_⟩
  cases w with
  | none => exact leaf_adj.reachable
  | some x =>
    have h := (reach x).map (liftLine 0)
    change pendantLine.Reachable (some (0 + 0)) (some (x + 0)) at h
    simpa using h

theorem finiteNeighbors (v : Option ℤ) : (pendantLine.neighborSet v).Finite := by
  cases v with
  | none =>
    apply (Set.finite_singleton (some (0 : ℤ))).subset
    intro w h
    change pendantLine.Adj none w at h
    rcases h with ⟨a, b, ha, hb, hab⟩ | ⟨ha, rfl⟩ | ⟨ha, hb⟩
    · cases ha
    · simp
    · cases ha
  | some a =>
    apply (((Set.finite_singleton (none : Option ℤ)).insert (some (a - 1))).insert
      (some (a + 1))).subset
    intro w h
    cases w with
    | none => simp
    | some b =>
      have hab := (some_adj a b).1 h
      change a + 1 = b ∨ b + 1 = a at hab
      have : b = a + 1 ∨ b = a - 1 := by omega
      rcases this with rfl | rfl <;> simp

theorem forward (r : ℕ) : ∃ w, RootedBallIso pendantLine w lineGraph 0 r := by
  let k : ℤ := (r : ℤ) + 1
  have noLeaf (x : ball pendantLine (some k) r) : x.val ≠ none := by
    intro hx
    obtain ⟨x, hxmem⟩ := x
    change x = none at hx
    subst x
    obtain ⟨p, hp⟩ := hxmem
    have h := lowerBound (p.map (projectLine 0))
    rw [SimpleGraph.Walk.length_map] at h
    change (k - 0) - (p.length : ℤ) ≤ (-1 : ℤ) - 0 at h
    dsimp [k] at h
    omega
  have hk : projectLine k (some k) = 0 := by change k - k = 0; omega
  have hz : liftLine k 0 = some k := by change some (0 + k) = some k; simp
  let e : ball pendantLine (some k) r ≃ ball lineGraph 0 r := {
    toFun := fun x => ⟨projectLine k x.val, by
      obtain ⟨p, hp⟩ := x.property
      rw [← hk]
      exact ⟨p.map (projectLine k), by simpa using hp⟩⟩
    invFun := fun x => ⟨liftLine k x.val, by
      obtain ⟨p, hp⟩ := x.property
      rw [← hz]
      exact ⟨p.map (liftLine k), by simpa using hp⟩⟩
    left_inv := by
      intro x
      apply Subtype.ext
      change some (x.val.getD (-1) - k + k) = x.val
      cases hx : x.val with
      | none => exact (noLeaf x hx).elim
      | some a => simp [hx]
    right_inv := by
      intro x
      apply Subtype.ext
      change x.val + k - k = x.val
      omega }
  refine ⟨some k, e, hk, ?_⟩
  intro x y
  change pendantLine.Adj x.val y.val ↔ lineGraph.Adj (projectLine k x.val) (projectLine k y.val)
  cases hx : x.val with
  | none => exact (noLeaf x hx).elim
  | some a =>
    cases hy : y.val with
    | none => exact (noLeaf y hy).elim
    | some b =>
      rw [some_adj]
      change (a + 1 = b ∨ b + 1 = a) ↔ (a - k + 1 = b - k ∨ b - k + 1 = a - k)
      omega

theorem backward (v : ℤ) : ¬ RootedBallIso pendantLine (some 0) lineGraph v 1 := by
  rintro ⟨e, hroot, hadj⟩
  let root : ball pendantLine (some 0) 1 := ⟨some 0, ⟨.nil, by decide⟩⟩
  have neighbor {w} (hw : pendantLine.Adj (some 0) w) :
      ∃ x : ball pendantLine (some 0) 1, x.val = w ∧
        ((e x).val = v + 1 ∨ (e x).val = v - 1) := by
    let x : ball pendantLine (some 0) 1 := ⟨w, ⟨hw.toWalk, by simp⟩⟩
    have h := (hadj root x).1 hw
    change lineGraph.Adj (e root).val (e x).val at h
    change (e root).val = v at hroot
    rw [hroot] at h
    change v + 1 = (e x).val ∨ (e x).val + 1 = v at h
    exact ⟨x, rfl, by omega⟩
  obtain ⟨x, hx, hxe⟩ := neighbor leaf_adj
  obtain ⟨y, hy, hye⟩ := neighbor ((some_adj 0 1).2 (Or.inl rfl))
  obtain ⟨z, hz, hze⟩ := neighbor ((some_adj 0 (-1)).2 (Or.inr (by decide)))
  have distinct {a b} (h : Subtype.val a ≠ Subtype.val b) : (e a).val ≠ (e b).val :=
    fun he => h (congrArg Subtype.val (e.injective (Subtype.ext he)))
  have hxy := distinct (a := x) (b := y) (by rw [hx, hy]; decide)
  have hxz := distinct (a := x) (b := z) (by rw [hx, hz]; decide)
  have hyz := distinct (a := y) (b := z) (by rw [hy, hz]; decide)
  omega

end OMA.P_mo_451749

theorem OMA.solution : type_of% @OMA.S_mo_451749.main :=
  ⟨OMA.P_mo_451749.connected, OMA.P_mo_451749.finiteNeighbors,
    OMA.P_mo_451749.forward, OMA.P_mo_451749.backward⟩
