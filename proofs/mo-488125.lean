import OMAStatements.S_mo_488125
import Mathlib

open OMA.S_mo_488125

namespace OMA.P_mo_488125

-- Sign arithmetic via `ZMod 2`

def toZ : Sign → ZMod 2
  | .pos => 0
  | .neg => 1

theorem toZ_mul (a b : Sign) : toZ (a.mul b) = toZ a + toZ b := by
  cases a <;> cases b <;> decide

theorem toZ_eq_zero (a : Sign) : toZ a = 0 ↔ a = .pos := by
  cases a <;> decide

theorem toZ_foldl {α : Type} (g : α → Sign) (l : List α) (a : Sign) :
    toZ (l.foldl (fun acc st => acc.mul (g st)) a) =
      toZ a + (l.map (fun st => toZ (g st))).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, toZ_mul]
    ring

theorem twist_cocycle (X : CombinatorialTwoComplex) (w : Fin X.numEdges → Sign)
    (ε : Fin X.numVerts → Sign) (f : Fin X.numFaces) (hf : faceSignProd X w f = .pos) :
    faceSignProd X (fun e => ((ε (X.src e)).mul (w e)).mul (ε (X.tgt e))) f = .pos := by
  rw [← toZ_eq_zero] at hf ⊢
  unfold faceSignProd at hf ⊢
  rw [toZ_foldl] at hf ⊢
  have hstep : ∀ st : Fin X.numEdges × Sign,
      toZ (((ε (X.src st.1)).mul (w st.1)).mul (ε (X.tgt st.1))) =
        toZ (w st.1) + (toZ (ε (edgeEnd X.src X.tgt st.1 st.2)) +
          toZ (ε (edgeEnd X.src X.tgt st.1 st.2.flip))) := by
    rintro ⟨e, s⟩
    cases s <;> simp only [toZ_mul, edgeEnd, Sign.flip] <;> ring
  simp only [hstep]
  rw [List.sum_map_add, List.sum_map_add]
  have hrot : (X.faceSteps f).map (fun st => toZ (ε (edgeEnd X.src X.tgt st.1 st.2.flip))) =
      ((X.faceSteps f).map (fun st => toZ (ε (edgeEnd X.src X.tgt st.1 st.2)))).rotate 1 := by
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      rw [List.getElem_rotate]
      simp only [List.getElem_map, List.length_map]
      have hk : k < (X.faceSteps f).length := by simpa using h1
      have := X.face_closed f ⟨k, hk⟩
      simp only at this
      rw [this]
  rw [hrot, (List.rotate_perm _ 1).sum_eq]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [h2, add_zero]
  exact hf

-- Permutations and cycle counts

def toPerm {n : Nat} (π : FinPerm n) : Equiv.Perm (Fin n) :=
  ⟨π.toFun, π.invFun, π.left_inv, π.right_inv⟩

theorem iterateN_eq_pow {n : Nat} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ y, f y = σ y) (k : Nat) (x : Fin n) : iterateN f k x = (σ ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    exact hf _

theorem sameCycle_lt {n : Nat} (σ : Equiv.Perm (Fin n)) (x y : Fin n) (h : σ.SameCycle x y) :
    ∃ i < n, (σ ^ i) x = y := by
  classical
  by_cases hx : σ x = x
  · obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx] at hi
    exact ⟨0, by have := x.isLt; omega, by simpa using hi⟩
  · have hx' : x ∈ σ.support := Equiv.Perm.mem_support.mpr hx
    obtain ⟨i, hi, hxy⟩ := h.exists_pow_eq_of_mem_support hx'
    refine ⟨i, lt_of_lt_of_le hi ?_, hxy⟩
    exact (Finset.card_le_univ _).trans (by simp)

theorem isOrbitMin_iff {n : Nat} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    isOrbitMin (⇑σ) x = true ↔ ∀ y, σ.SameCycle x y → x ≤ y := by
  unfold isOrbitMin
  rw [List.all_eq_true]
  constructor
  · intro h y hxy
    obtain ⟨i, hi, rfl⟩ := sameCycle_lt σ x y hxy
    have := h ⟨i, hi⟩ (List.mem_finRange _)
    rw [decide_eq_true_iff, iterateN_eq_pow σ σ (fun _ => rfl)] at this
    exact Fin.le_def.mpr this
  · intro h k _
    rw [decide_eq_true_iff, iterateN_eq_pow σ σ (fun _ => rfl)]
    exact Fin.le_def.mp (h _ (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)))

theorem length_filter_finRange {n : Nat} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length = (Finset.univ.filter (fun x => p x = true)).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), List.toFinset_filter,
    List.toFinset_finRange]

theorem cycleCount_eq {n : Nat} (σ : Equiv.Perm (Fin n)) :
    cycleCount (⇑σ) = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  classical
  unfold cycleCount
  rw [length_filter_finRange, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_eq_of_bijective
    (fun x => (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x.1))
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hs : σ.SameCycle x y := Quotient.exact hxy
    rw [isOrbitMin_iff] at hx hy
    exact Subtype.ext (le_antisymm (hx y hs) (hy x hs.symm))
  · intro q
    induction q using Quotient.inductionOn with
    | h z =>
    let s := Finset.univ.filter (fun y => σ.SameCycle z y)
    have hne : s.Nonempty := ⟨z, by simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]; exact Equiv.Perm.SameCycle.refl _ _⟩
    have hm := Finset.min'_mem s hne
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    refine ⟨⟨s.min' hne, ?_⟩, ?_⟩
    · rw [isOrbitMin_iff]
      intro y hy
      apply Finset.min'_le
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hm.trans hy
    · apply Quotient.sound
      exact hm.symm

theorem cycleCount_conj {n : Nat} (σ g : Equiv.Perm (Fin n)) :
    cycleCount ⇑(g * σ * g⁻¹) = cycleCount ⇑σ := by
  rw [cycleCount_eq, cycleCount_eq]
  apply Nat.card_congr
  symm
  exact Quotient.congr g (fun a b => by
    show σ.SameCycle a b ↔ (g * σ * g⁻¹).SameCycle (g a) (g b)
    simp [Equiv.Perm.sameCycle_conj])

theorem cycleCount_inv {n : Nat} (σ : Equiv.Perm (Fin n)) :
    cycleCount ⇑(σ⁻¹) = cycleCount ⇑σ := by
  rw [cycleCount_eq, cycleCount_eq]
  apply Nat.card_congr
  exact Quotient.congr (Equiv.refl _) (fun a b => by
    show σ⁻¹.SameCycle a b ↔ σ.SameCycle a b
    exact Equiv.Perm.sameCycle_inv)

-- Inverse rotation systems and gauge transformations

theorem numFaces_inv {G : FinGraph} (ρ : RotationSystem G) :
    cycleCount (fun x => ρ.rot.invFun (G.alpha.toFun x)) = ρ.numFaces := by
  let σ := toPerm ρ.rot
  let A := toPerm G.alpha
  have hAA : A * A = 1 := Equiv.ext (fun x => G.alpha_invol x)
  have hA : A⁻¹ = A := inv_eq_of_mul_eq_one_right hAA
  have key : σ⁻¹ * A = A * (σ * A)⁻¹ * A⁻¹ := by
    rw [show A * (σ * A)⁻¹ * A⁻¹ = σ⁻¹ * A⁻¹ by group, hA]
  show cycleCount ⇑(σ⁻¹ * A) = cycleCount ⇑(σ * A)
  rw [key, cycleCount_conj, cycleCount_inv]

def invRS {G : FinGraph} (ρ : PlanarRotationSystem G) : PlanarRotationSystem G where
  rot := ⟨ρ.rot.invFun, ρ.rot.toFun, ρ.rot.right_inv, ρ.rot.left_inv⟩
  preserves_src := fun d => by
    have := ρ.preserves_src (ρ.rot.invFun d)
    rw [ρ.rot.right_inv] at this
    exact this.symm
  star_transitive := fun d₁ d₂ h => by
    obtain ⟨k, hk⟩ := ρ.star_transitive d₁ d₂ h
    have hs : (toPerm ρ.rot).SameCycle d₁ d₂ :=
      ⟨k, by rw [zpow_natCast, ← iterateN_eq_pow (toPerm ρ.rot) ρ.rot.toFun (fun _ => rfl)]; exact hk⟩
    obtain ⟨i, hi⟩ := (Equiv.Perm.sameCycle_inv.mpr hs).exists_nat_pow_eq
    exact ⟨i, (iterateN_eq_pow (toPerm ρ.rot)⁻¹ ρ.rot.invFun (fun _ => rfl) i d₁).trans hi⟩
  euler_planar := by
    have := ρ.euler_planar
    show G.numActiveVerts + cycleCount (fun x => ρ.rot.invFun (G.alpha.toFun x)) = _
    rw [numFaces_inv]
    exact this

def gaugeRS {G : FinGraph} (ρ : PlanarRotationSystem G) : Sign → PlanarRotationSystem G
  | .pos => ρ
  | .neg => invRS ρ

theorem gaugeRS_pos {G : FinGraph} (ρ : PlanarRotationSystem G) :
    (gaugeRS ρ .pos).rot.toFun = ρ.rot.toFun := rfl

theorem gaugeRS_neg {G : FinGraph} (ρ : PlanarRotationSystem G) :
    (gaugeRS ρ .neg).rot.toFun = ρ.rot.invFun := rfl

def gauge (X : CombinatorialTwoComplex) (T : ThreeThickening X) (ε : Fin X.numVerts → Sign) :
    ThreeThickening X where
  vertRot v := gaugeRS (T.vertRot v) (ε v)
  edgeSign e := ((ε (X.src e)).mul (T.edgeSign e)).mul (ε (X.tgt e))
  cocycle f := twist_cocycle X T.edgeSign ε f (T.cocycle f)
  edge_compat := by
    intro e d₁ d₂ t₁ t₂ h1 h2 h3 h4 h5 h6 h7
    have C1 := T.edge_compat e d₁ d₂ t₁ t₂ h1 h2 h3 h4 h5 h6
    have C2 := T.edge_compat e d₂ d₁ t₂ t₁ h4 h5 h6 h1 h2 h3
    have RS := (T.vertRot (X.src e)).rot.right_inv
    have LT := (T.vertRot (X.tgt e)).rot.left_inv
    revert h7 C1 C2
    cases ε (X.src e) <;> cases ε (X.tgt e) <;> cases T.edgeSign e <;>
      simp only [gaugeRS_pos, gaugeRS_neg, Sign.mul] <;> intro h7 C1 C2 <;>
      first
      | exact C1 h7
      | exact C2 (by rw [← h7]; exact RS _)
      | (rw [← C1 h7]; exact LT _)
      | (rw [← C2 (by rw [← h7]; exact RS _)]; exact LT _)

-- Part 1: graphs

theorem corners_nil (X : CombinatorialTwoComplex) (h : X.numFaces = 0) (v : Fin X.numVerts) :
    vertexCorners X v = [] := by
  cases hc : vertexCorners X v with
  | nil => rfl
  | cons c _ =>
    exfalso
    have := c.face.isLt
    omega

theorem cycleCount_zero {n : Nat} (hn : n = 0) (f : Fin n → Fin n) : cycleCount f = 0 := by
  unfold cycleCount
  have := List.length_filter_le (isOrbitMin f) (List.finRange n)
  rw [List.length_finRange] at this
  omega

def emptyPRS (G : FinGraph) (h : G.numEdges = 0) : PlanarRotationSystem G where
  rot := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  preserves_src := fun _ => rfl
  star_transitive := fun d₁ => absurd d₁.isLt (by omega)
  euler_planar := by
    have hact : ∀ u, G.isActive u = false := by
      intro u
      unfold FinGraph.isActive
      rw [List.any_eq_false]
      intro d _
      exact absurd d.isLt (by omega)
    have h1 : G.numActiveVerts = 0 := by
      unfold FinGraph.numActiveVerts
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro u _
      simp [hact u]
    have h3 : G.numActiveComps = 0 := by
      unfold FinGraph.numActiveComps
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro u _
      simp [FinGraph.isActiveCompMin, hact u]
    show G.numActiveVerts + cycleCount _ = G.numEdges + 2 * G.numActiveComps
    rw [h1, h3, cycleCount_zero (n := 2 * G.numEdges) (by omega)]
    omega

theorem part1 : ∀ X : CombinatorialTwoComplex, X.numFaces = 0 →
      ∃ T : ThreeThickening X, IsOrientableThickening T := by
  intro X hX
  refine ⟨{ vertRot := fun v => emptyPRS _ (by
                show (vertexCorners X v).length = 0
                rw [corners_nil X hX v]; rfl)
            edgeSign := fun _ => .pos
            cocycle := fun f => absurd f.isLt (by omega)
            edge_compat := fun e d₁ => False.elim (by
              have hl : (vertexCorners X (X.src e)).length = 0 := by rw [corners_nil X hX]; rfl
              have := d₁.isLt
              omega) },
          fun _ => .pos, fun _ => rfl⟩

-- Part 2

theorem part2a : ∀ (X : CombinatorialTwoComplex) (T : ThreeThickening X) (ε : Fin X.numVerts → Sign),
      ∃ T' : ThreeThickening X,
        (∀ e, T'.edgeSign e = ((ε (X.src e)).mul (T.edgeSign e)).mul (ε (X.tgt e))) ∧
        (∀ v, (T'.vertRot v).rot.toFun =
          match ε v with
          | .pos => (T.vertRot v).rot.toFun
          | .neg => (T.vertRot v).rot.invFun) := by
  intro X T ε
  refine ⟨gauge X T ε, fun e => rfl, fun v => ?_⟩
  show (gaugeRS (T.vertRot v) (ε v)).rot.toFun = _
  cases ε v <;> rfl

theorem part2b : ∀ (X : CombinatorialTwoComplex) (T : ThreeThickening X),
      IsOrientableThickening T ↔
        ∃ T' : ThreeThickening X, GaugeEquivalent T T' ∧ ∀ e, T'.edgeSign e = .pos := by
  intro X T
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨gauge X T ε, ⟨ε, fun e => rfl, fun v => ?_⟩, fun e => ?_⟩
    · show (gaugeRS (T.vertRot v) (ε v)).rot.toFun = _
      cases ε v <;> rfl
    · show ((ε (X.src e)).mul (T.edgeSign e)).mul (ε (X.tgt e)) = .pos
      rw [hε e]
      cases ε (X.src e) <;> cases ε (X.tgt e) <;> rfl
  · rintro ⟨T', ⟨ε, hε, -⟩, hpos⟩
    refine ⟨ε, fun e => ?_⟩
    have := hε e
    rw [hpos e] at this
    revert this
    cases ε (X.src e) <;> cases ε (X.tgt e) <;> cases T.edgeSign e <;> decide

-- Part 3: Euler bound

theorem no_fix (G : FinGraph) (ρ : RotationSystem G)
    (hdeg : ∀ d, ∃ d', d' ≠ d ∧ G.src d' = G.src d) : ∀ d, ρ.rot.toFun d ≠ d := by
  intro d hd
  obtain ⟨d', hne, hsrc⟩ := hdeg d
  obtain ⟨k, hk⟩ := ρ.star_transitive d d' hsrc.symm
  have : ∀ k, iterateN ρ.rot.toFun k d = d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show ρ.rot.toFun (iterateN ρ.rot.toFun k d) = d
      rw [ih, hd]
  rw [this k] at hk
  exact hne hk.symm

theorem reach_active (G : FinGraph) (a : Fin G.numVerts) (ha : G.isActive a = true) :
    ∀ k u, G.reachIn k a u = true → G.isActive u = true := by
  intro k
  induction k with
  | zero =>
    intro u h
    simp only [FinGraph.reachIn, decide_eq_true_eq] at h
    subst h
    exact ha
  | succ k ih =>
    intro u h
    simp only [FinGraph.reachIn, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨w, -, hw, hadj⟩ := h
    simp only [FinGraph.adjStep, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hadj
    rcases hadj with rfl | ⟨d, -, hd⟩
    · exact ih _ hw
    · simp only [FinGraph.isActive, List.any_eq_true, decide_eq_true_eq]
      exact ⟨G.alpha.toFun d, List.mem_finRange _, hd.2⟩

theorem three_mul_card_quot_le {n : Nat} (σ : Equiv.Perm (Fin n))
    (h3 : ∀ x, σ x ≠ x ∧ σ (σ x) ≠ x) :
    3 * Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) ≤ n := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := fun x : Fin n => (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x))
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  calc 3 * Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid σ))
      = ∑ _q : Quotient (Equiv.Perm.SameCycle.setoid σ), 3 := by
        simp [Finset.sum_const, Finset.card_univ, mul_comm]
    _ ≤ ∑ q : Quotient (Equiv.Perm.SameCycle.setoid σ),
          (Finset.univ.filter (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x = q)).card := by
        apply Finset.sum_le_sum
        intro q _
        induction q using Quotient.inductionOn with
        | h x =>
        have hx1 := (h3 x).1
        have hx2 := (h3 x).2
        have hx3 : σ x ≠ σ (σ x) := fun h => hx1 (σ.injective h).symm
        have hsub : ({x, σ x, σ (σ x)} : Finset (Fin n)) ⊆
            Finset.univ.filter (fun y => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) y =
              Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x) := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply Quotient.sound
          show σ.SameCycle y x
          rcases hy with rfl | rfl | rfl
          · exact Equiv.Perm.SameCycle.refl _ _
          · exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
          · rw [Equiv.Perm.sameCycle_apply_left, Equiv.Perm.sameCycle_apply_left]
        have hc : ({x, σ x, σ (σ x)} : Finset (Fin n)).card = 3 :=
          Finset.card_eq_three.mpr ⟨x, σ x, σ (σ x), hx1.symm, hx2.symm, hx3, rfl⟩
        rw [← hc]
        exact Finset.card_le_card hsub
    _ = n := hsum.symm

theorem euler_bound (G : FinGraph) (ρ : PlanarRotationSystem G) (hs : G.IsSimple)
    (hc : G.IsConnected) (hE : 0 < G.numEdges) (hfix : ∀ d, ρ.rot.toFun d ≠ d) :
    G.numEdges + 6 ≤ 3 * G.numVerts := by
  have d0 : Fin (2 * G.numEdges) := ⟨0, by omega⟩
  have ha : G.isActive (G.src d0) = true := by
    simp only [FinGraph.isActive, List.any_eq_true, decide_eq_true_eq]
    exact ⟨d0, List.mem_finRange _, rfl⟩
  have hall : ∀ u, G.isActive u = true := fun u =>
    reach_active G (G.src d0) ha G.numVerts u (hc.2 _ u)
  have hV : G.numActiveVerts = G.numVerts := by
    unfold FinGraph.numActiveVerts
    rw [List.filter_eq_self.mpr (fun u _ => hall u), List.length_finRange]
  have hpos : 0 < G.numVerts := hc.1
  have hp : ∀ u, G.isActiveCompMin u = decide (u.val = 0) := by
    intro u
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    unfold FinGraph.isActiveCompMin
    rw [hall u, Bool.true_and, List.all_eq_true]
    constructor
    · intro h
      have := h ⟨0, hpos⟩ (List.mem_finRange _)
      rw [hc.2 u ⟨0, hpos⟩] at this
      simp at this
      omega
    · intro h v _
      simp [h]
  have hC : G.numActiveComps = 1 := by
    unfold FinGraph.numActiveComps
    rw [List.filter_congr (fun u _ => hp u), length_filter_finRange, Finset.card_eq_one]
    refine ⟨⟨0, hpos⟩, ?_⟩
    ext u
    simp [Fin.ext_iff]
  have hF : 3 * ρ.numFaces ≤ 2 * G.numEdges := by
    have : ρ.numFaces = cycleCount ⇑(toPerm ρ.rot * toPerm G.alpha) := rfl
    rw [this, cycleCount_eq]
    refine three_mul_card_quot_le (toPerm ρ.rot * toPerm G.alpha) (fun x => ?_)
    show ρ.rot.toFun (G.alpha.toFun x) ≠ x ∧
      ρ.rot.toFun (G.alpha.toFun (ρ.rot.toFun (G.alpha.toFun x))) ≠ x
    constructor
    · intro h
      apply hs.1 x
      have := ρ.preserves_src (G.alpha.toFun x)
      rw [h] at this
      exact this
    · intro h
      set y := ρ.rot.toFun (G.alpha.toFun x) with hy
      have e1 : G.src y = G.src (G.alpha.toFun x) := ρ.preserves_src _
      have e2 : G.src x = G.src (G.alpha.toFun y) := by
        rw [← h]; exact ρ.preserves_src _
      have hyx : y = G.alpha.toFun x := by
        apply hs.2 y (G.alpha.toFun x) e1
        show G.src (G.alpha.toFun y) = G.src (G.alpha.toFun (G.alpha.toFun x))
        rw [G.alpha_invol, ← e2]
      exact hfix _ (hy ▸ hyx)
  have := ρ.euler_planar
  rw [hV, hC] at this
  have hF' : 3 * ρ.toRotationSystem.numFaces ≤ 2 * G.numEdges := hF
  omega

theorem k5_no : ¬ Nonempty (PlanarRotationSystem graphK5) := by
  rintro ⟨ρ⟩
  have := euler_bound graphK5 ρ (by unfold FinGraph.IsSimple; decide)
    (by unfold FinGraph.IsConnected; decide) (by decide)
    (no_fix _ ρ.toRotationSystem (by decide))
  exact absurd this (by decide)

theorem cone_no : ¬ Nonempty (ThreeThickening coneK5) := by
  rintro ⟨T⟩
  have := euler_bound _ (T.vertRot ⟨5, by decide⟩) (by unfold FinGraph.IsSimple; decide)
    (by unfold FinGraph.IsConnected; decide) (by decide)
    (no_fix _ (T.vertRot ⟨5, by decide⟩).toRotationSystem (by decide))
  have h1 : (vertexLink coneK5 ⟨5, by decide⟩).numEdges = 10 := by decide
  have h2 : (vertexLink coneK5 ⟨5, by decide⟩).numVerts = 5 := by decide
  omega

-- Part 4: explicit `K_4` computations

def fnOf (l : List Nat) : Fin 12 → Fin 12 := fun x => ⟨l.getD x.val 0 % 12, Nat.mod_lt _ (by decide)⟩

theorem tri {α β : Type} (f : α → α) (src : α → β) (a b c : α) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hstar : ∀ x, src x = src a → x = a ∨ x = b ∨ x = c)
    (hb : src b = src a) (hc : src c = src a)
    (hsrc : ∀ x, src (f x) = src x) (hinj : ∀ x y, f x = f y → x = y) (hfix : ∀ x, f x ≠ x) :
    (f a = b ∧ f b = c ∧ f c = a) ∨ (f a = c ∧ f b = a ∧ f c = b) := by
  have ha' := hstar (f a) (hsrc a)
  have hb' := hstar (f b) (by rw [hsrc, hb])
  have hc' := hstar (f c) (by rw [hsrc, hc])
  have fa := hfix a
  have fb := hfix b
  have fc := hfix c
  have i1 := hinj a b
  have i2 := hinj a c
  have i3 := hinj b c
  rcases ha' with h1 | h1 | h1 <;> rcases hb' with h2 | h2 | h2 <;>
    rcases hc' with h3 | h3 | h3 <;>
    first
    | exact Or.inl ⟨h1, h2, h3⟩
    | exact Or.inr ⟨h1, h2, h3⟩
    | (exfalso; simp only [h1, h2, h3] at fa fb fc i1 i2 i3; grind)

theorem injOf {n : Nat} (π : FinPerm n) : ∀ x y, π.toFun x = π.toFun y → x = y := by
  intro x y h
  rw [← π.left_inv x, h, π.left_inv]

theorem uniqK4 (f : Fin 12 → Fin 12) (hsrc : ∀ x, graphK4.src (f x) = graphK4.src x)
    (hinj : ∀ x y, f x = f y → x = y) (hfix : ∀ x, f x ≠ x)
    (hE : cycleCount (fun x => f ((swapHalfPerm 6).toFun x)) = 4) :
    f = k4RotPosFun ∨ f = k4RotNegFun := by
  have key : f = fnOf [(f 0).val, (f 1).val, (f 2).val, (f 3).val, (f 4).val, (f 5).val,
      (f 6).val, (f 7).val, (f 8).val, (f 9).val, (f 10).val, (f 11).val] := by
    funext x
    fin_cases x <;> exact Fin.ext (Nat.mod_eq_of_lt (f _).isLt).symm
  rcases tri (β := ℕ) f (fun x : Fin 12 => (graphK4.src x).val) 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun x => congrArg Fin.val (hsrc x)) hinj hfix with ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩ <;>
  rcases tri (β := ℕ) f (fun x : Fin 12 => (graphK4.src x).val) 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun x => congrArg Fin.val (hsrc x)) hinj hfix with ⟨p3, p4, p6⟩ | ⟨p3, p4, p6⟩ <;>
  rcases tri (β := ℕ) f (fun x : Fin 12 => (graphK4.src x).val) 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun x => congrArg Fin.val (hsrc x)) hinj hfix with ⟨p5, p7, p9⟩ | ⟨p5, p7, p9⟩ <;>
  rcases tri (β := ℕ) f (fun x : Fin 12 => (graphK4.src x).val) 8 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun x => congrArg Fin.val (hsrc x)) hinj hfix with ⟨p8, p10, p11⟩ | ⟨p8, p10, p11⟩ <;>
  · rw [key] at hE ⊢
    simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11] at hE ⊢
    revert hE
    decide

abbrev LObs := vertexLink complexObs ⟨0, Nat.zero_lt_one⟩
abbrev LOri := vertexLink complexOri ⟨0, Nat.zero_lt_one⟩
abbrev LNon := vertexLink complexNonOri ⟨0, Nat.zero_lt_one⟩

def obsA : List Nat := [2, 8, 4, 10, 0, 1, 9, 3, 5, 11, 7, 6]
def obsB : List Nat := [4, 5, 0, 7, 2, 8, 11, 10, 1, 6, 3, 9]
def nonA : List Nat := [5, 8, 11, 4, 6, 7, 3, 0, 9, 1, 2, 10]
def nonB : List Nat := [7, 9, 10, 6, 3, 0, 4, 5, 1, 8, 11, 2]
def oriA : List Nat := [9, 3, 0, 10, 6, 8, 11, 5, 7, 2, 1, 4]
def oriB : List Nat := [2, 10, 9, 1, 11, 7, 4, 8, 5, 0, 3, 6]

theorem uniqObs (f : Fin 12 → Fin 12) (hsrc : ∀ x, LObs.src (f x) = LObs.src x)
    (hinj : ∀ x y, f x = f y → x = y) (hfix : ∀ x, f x ≠ x)
    (hE : cycleCount (fun x => f ((swapHalfPerm 6).toFun x)) = 4) :
    f = fnOf obsA ∨ f = fnOf obsB := by
  have key : f = fnOf [(f 0).val, (f 1).val, (f 2).val, (f 3).val, (f 4).val, (f 5).val,
      (f 6).val, (f 7).val, (f 8).val, (f 9).val, (f 10).val, (f 11).val] := by
    funext x
    fin_cases x <;> exact Fin.ext (Nat.mod_eq_of_lt (f _).isLt).symm
  rcases tri (β := ℕ) f (fun x : Fin 12 => (LObs.src x).val) 6 9 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun x => congrArg Fin.val (hsrc x)) hinj hfix with ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩ <;>
  rcases tri (β := ℕ) f (fun x : Fin 12 => (LObs.src x).val) 0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun x => congrArg Fin.val (hsrc x)) hinj hfix with ⟨p3, p4, p6⟩ | ⟨p3, p4, p6⟩ <;>
  rcases tri (β := ℕ) f (fun x : Fin 12 => (LObs.src x).val) 3 7 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun x => congrArg Fin.val (hsrc x)) hinj hfix with ⟨p5, p7, p9⟩ | ⟨p5, p7, p9⟩ <;>
  rcases tri (β := ℕ) f (fun x : Fin 12 => (LObs.src x).val) 1 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun x => congrArg Fin.val (hsrc x)) hinj hfix with ⟨p8, p10, p11⟩ | ⟨p8, p10, p11⟩ <;>
  · rw [key] at hE ⊢
    simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11] at hE ⊢
    revert hE
    decide

theorem uniqNon (f : Fin 12 → Fin 12) (hsrc : ∀ x, LNon.src (f x) = LNon.src x)
    (hinj : ∀ x y, f x = f y → x = y) (hfix : ∀ x, f x ≠ x)
    (hE : cycleCount (fun x => f ((swapHalfPerm 6).toFun x)) = 4) :
    f = fnOf nonA ∨ f = fnOf nonB := by
  have key : f = fnOf [(f 0).val, (f 1).val, (f 2).val, (f 3).val, (f 4).val, (f 5).val,
      (f 6).val, (f 7).val, (f 8).val, (f 9).val, (f 10).val, (f 11).val] := by
    funext x
    fin_cases x <;> exact Fin.ext (Nat.mod_eq_of_lt (f _).isLt).symm
  rcases tri (β := ℕ) f (fun x : Fin 12 => (LNon.src x).val) 0 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun x => congrArg Fin.val (hsrc x)) hinj hfix with ⟨p0, p1, p2⟩ | ⟨p0, p1, p2⟩ <;>
  rcases tri (β := ℕ) f (fun x : Fin 12 => (LNon.src x).val) 2 10 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun x => congrArg Fin.val (hsrc x)) hinj hfix with ⟨p3, p4, p6⟩ | ⟨p3, p4, p6⟩ <;>
  rcases tri (β := ℕ) f (fun x : Fin 12 => (LNon.src x).val) 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun x => congrArg Fin.val (hsrc x)) hinj hfix with ⟨p5, p7, p9⟩ | ⟨p5, p7, p9⟩ <;>
  rcases tri (β := ℕ) f (fun x : Fin 12 => (LNon.src x).val) 1 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun x => congrArg Fin.val (hsrc x)) hinj hfix with ⟨p8, p10, p11⟩ | ⟨p8, p10, p11⟩ <;>
  · rw [key] at hE ⊢
    simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11] at hE ⊢
    revert hE
    decide

/-- Uniqueness, applied to a planar rotation system on `graphK4`. -/
theorem k4_uniq (ρ : PlanarRotationSystem graphK4) :
    ρ.rot.toFun = k4RotPosFun ∨ ρ.rot.toFun = k4RotNegFun := by
  apply uniqK4 ρ.rot.toFun ρ.preserves_src (injOf ρ.rot)
    (no_fix _ ρ.toRotationSystem (by decide))
  have h := ρ.euler_planar
  have h1 : graphK4.numActiveVerts = 4 := by decide
  have h2 : graphK4.numActiveComps = 1 := by decide
  have h3 : graphK4.numEdges = 6 := rfl
  change _ + cycleCount (fun x => ρ.rot.toFun (graphK4.alpha.toFun x)) = _ at h
  have h4 : cycleCount (fun x => ρ.rot.toFun (graphK4.alpha.toFun x)) = 4 := by omega
  exact h4

theorem obs_uniq (ρ : PlanarRotationSystem LObs) :
    ρ.rot.toFun = fnOf obsA ∨ ρ.rot.toFun = fnOf obsB := by
  apply uniqObs ρ.rot.toFun ρ.preserves_src (injOf ρ.rot)
    (no_fix _ ρ.toRotationSystem (by decide))
  have h := ρ.euler_planar
  have h1 : LObs.numActiveVerts = 4 := by decide
  have h2 : LObs.numActiveComps = 1 := by decide
  have h3 : LObs.numEdges = 6 := by decide
  change _ + cycleCount (fun x => ρ.rot.toFun (LObs.alpha.toFun x)) = _ at h
  have h4 : cycleCount (fun x => ρ.rot.toFun (LObs.alpha.toFun x)) = 4 := by omega
  exact h4

theorem non_uniq (ρ : PlanarRotationSystem LNon) :
    ρ.rot.toFun = fnOf nonA ∨ ρ.rot.toFun = fnOf nonB := by
  apply uniqNon ρ.rot.toFun ρ.preserves_src (injOf ρ.rot)
    (no_fix _ ρ.toRotationSystem (by decide))
  have h := ρ.euler_planar
  have h1 : LNon.numActiveVerts = 4 := by decide
  have h2 : LNon.numActiveComps = 1 := by decide
  have h3 : LNon.numEdges = 6 := by decide
  change _ + cycleCount (fun x => ρ.rot.toFun (LNon.alpha.toFun x)) = _ at h
  have h4 : cycleCount (fun x => ρ.rot.toFun (LNon.alpha.toFun x)) = 4 := by omega
  exact h4

def k4P : PlanarRotationSystem graphK4 where
  rot := ⟨k4RotPosFun, k4RotNegFun, fun x => (show ∀ x : Fin 12, (k4RotNegFun) ((k4RotPosFun) x) = x by decide) x,
    fun x => (show ∀ x : Fin 12, (k4RotPosFun) ((k4RotNegFun) x) = x by decide) x⟩
  preserves_src := by decide
  star_transitive := by
    intro d₁ d₂ h
    have key : ∀ d₁ d₂ : Fin 12, (graphK4.src d₁).val = (graphK4.src d₂).val →
        ∃ k : Fin 3, iterateN k4RotPosFun k.val d₁ = d₂ := by decide
    obtain ⟨k, hk⟩ := key d₁ d₂ (congrArg Fin.val h)
    exact ⟨k.val, hk⟩
  euler_planar := by decide

def k4N : PlanarRotationSystem graphK4 where
  rot := ⟨k4RotNegFun, k4RotPosFun, fun x => (show ∀ x : Fin 12, (k4RotPosFun) ((k4RotNegFun) x) = x by decide) x,
    fun x => (show ∀ x : Fin 12, (k4RotNegFun) ((k4RotPosFun) x) = x by decide) x⟩
  preserves_src := by decide
  star_transitive := by
    intro d₁ d₂ h
    have key : ∀ d₁ d₂ : Fin 12, (graphK4.src d₁).val = (graphK4.src d₂).val →
        ∃ k : Fin 3, iterateN k4RotNegFun k.val d₁ = d₂ := by decide
    obtain ⟨k, hk⟩ := key d₁ d₂ (congrArg Fin.val h)
    exact ⟨k.val, hk⟩
  euler_planar := by decide

def obsRS : PlanarRotationSystem LObs where
  rot := ⟨fnOf obsA, fnOf obsB, fun x => (show ∀ x : Fin 12, (fnOf obsB) ((fnOf obsA) x) = x by decide) x,
    fun x => (show ∀ x : Fin 12, (fnOf obsA) ((fnOf obsB) x) = x by decide) x⟩
  preserves_src := by decide
  star_transitive := by
    intro d₁ d₂ h
    have key : ∀ d₁ d₂ : Fin 12, (LObs.src d₁).val = (LObs.src d₂).val →
        ∃ k : Fin 3, iterateN (fnOf obsA) k.val d₁ = d₂ := by decide
    obtain ⟨k, hk⟩ := key d₁ d₂ (congrArg Fin.val h)
    exact ⟨k.val, hk⟩
  euler_planar := by decide

def oriRS : PlanarRotationSystem LOri where
  rot := ⟨fnOf oriA, fnOf oriB, fun x => (show ∀ x : Fin 12, (fnOf oriB) ((fnOf oriA) x) = x by decide) x,
    fun x => (show ∀ x : Fin 12, (fnOf oriA) ((fnOf oriB) x) = x by decide) x⟩
  preserves_src := by decide
  star_transitive := by
    intro d₁ d₂ h
    have key : ∀ d₁ d₂ : Fin 12, (LOri.src d₁).val = (LOri.src d₂).val →
        ∃ k : Fin 3, iterateN (fnOf oriA) k.val d₁ = d₂ := by decide
    obtain ⟨k, hk⟩ := key d₁ d₂ (congrArg Fin.val h)
    exact ⟨k.val, hk⟩
  euler_planar := by decide

def nonRS : PlanarRotationSystem LNon where
  rot := ⟨fnOf nonA, fnOf nonB, fun x => (show ∀ x : Fin 12, (fnOf nonB) ((fnOf nonA) x) = x by decide) x,
    fun x => (show ∀ x : Fin 12, (fnOf nonA) ((fnOf nonB) x) = x by decide) x⟩
  preserves_src := by decide
  star_transitive := by
    intro d₁ d₂ h
    have key : ∀ d₁ d₂ : Fin 12, (LNon.src d₁).val = (LNon.src d₂).val →
        ∃ k : Fin 3, iterateN (fnOf nonA) k.val d₁ = d₂ := by decide
    obtain ⟨k, hk⟩ := key d₁ d₂ (congrArg Fin.val h)
    exact ⟨k.val, hk⟩
  euler_planar := by decide

def vr0 (X : CombinatorialTwoComplex) (h1 : X.numVerts = 1)
    (R : PlanarRotationSystem (vertexLink X ⟨0, by omega⟩)) :
    ∀ v : Fin X.numVerts, PlanarRotationSystem (vertexLink X v) := fun v =>
  (Fin.ext (by have := v.isLt; simp; omega) : (⟨0, by omega⟩ : Fin X.numVerts) = v) ▸ R



theorem obs_part : Nonempty (PlanarRotationSystem (vertexLink complexObs ⟨0, Nat.zero_lt_one⟩)) ∧
      ¬ Nonempty (ThreeThickening complexObs) := by
  refine ⟨⟨obsRS⟩, ?_⟩
  rintro ⟨T⟩
  have h0 : T.edgeSign ⟨0, by decide⟩ = .pos := T.cocycle ⟨0, by decide⟩
  rcases obs_uniq (T.vertRot ⟨0, Nat.zero_lt_one⟩) with hu | hu
  · have C := T.edge_compat ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨9, by decide⟩ ⟨0, by decide⟩
      ⟨2, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by have := congrFun hu ⟨6, by decide⟩; exact this.trans (show (fnOf obsA ⟨6, by decide⟩ : Fin 12) = ⟨9, by decide⟩ by decide))
    rw [h0] at C
    have C' : (T.vertRot ⟨0, Nat.zero_lt_one⟩).rot.toFun ⟨2, by decide⟩ = ⟨0, by decide⟩ := C
    rw [hu] at C'
    exact absurd C' (show ¬ ((fnOf obsA ⟨2, by decide⟩ : Fin 12) = ⟨0, by decide⟩) by decide)
  · have C := T.edge_compat ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨11, by decide⟩ ⟨0, by decide⟩
      ⟨4, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by have := congrFun hu ⟨6, by decide⟩; exact this.trans (show (fnOf obsB ⟨6, by decide⟩ : Fin 12) = ⟨11, by decide⟩ by decide))
    rw [h0] at C
    have C' : (T.vertRot ⟨0, Nat.zero_lt_one⟩).rot.toFun ⟨4, by decide⟩ = ⟨0, by decide⟩ := C
    rw [hu] at C'
    exact absurd C' (show ¬ ((fnOf obsB ⟨4, by decide⟩ : Fin 12) = ⟨0, by decide⟩) by decide)

theorem ori_part : ∃ T : ThreeThickening complexOri, IsOrientableThickening T := by
  refine ⟨{ vertRot := vr0 complexOri rfl oriRS
            edgeSign := fun _ => .pos
            cocycle := by decide
            edge_compat := ?_ }, fun _ => .pos, fun _ => rfl⟩
  intro e d₁ d₂ t₁ t₂ h1 h2 h3 h4 h5 h6 h7
  have hP : ∀ (e : Fin complexOri.numEdges)
      (d t : Fin (2 * (vertexCorners complexOri ⟨0, Nat.zero_lt_one⟩).length)),
      linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ d =
        ⟨(linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ t).step, .pos⟩ →
      linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ t =
        ⟨(linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ t).step, .neg⟩ →
      (linkDartOfFin complexOri ⟨0, Nat.zero_lt_one⟩ t).step.entry.1 = e →
      (e.val, d.val, t.val) ∈ [(0, 4, 9), (0, 6, 0), (0, 11, 2), (1, 5, 10), (1, 7, 1), (1, 8, 3)] := by
    decide
  have hm1 := hP e d₁ t₁ h1 h2 h3
  have hm2 := hP e d₂ t₂ h4 h5 h6
  change fnOf oriA d₁ = d₂ at h7
  change fnOf oriA t₂ = t₁
  clear h1 h2 h3 h4 h5 h6 hP
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm1 hm2
  have h7' := congrArg Fin.val h7
  apply Fin.ext
  rcases hm1 with ⟨he, hd1, ht1⟩ | ⟨he, hd1, ht1⟩ | ⟨he, hd1, ht1⟩ | ⟨he, hd1, ht1⟩ |
      ⟨he, hd1, ht1⟩ | ⟨he, hd1, ht1⟩ <;>
    rcases hm2 with ⟨he', hd2, ht2⟩ | ⟨he', hd2, ht2⟩ | ⟨he', hd2, ht2⟩ | ⟨he', hd2, ht2⟩ |
      ⟨he', hd2, ht2⟩ | ⟨he', hd2, ht2⟩ <;>
    simp [fnOf, oriA, hd1, hd2, ht1, ht2] at h7' ⊢

theorem non_part : Nonempty (ThreeThickening complexNonOri) ∧
      ∀ T : ThreeThickening complexNonOri, ¬ IsOrientableThickening T := by
  refine ⟨⟨{ vertRot := vr0 complexNonOri rfl nonRS
             edgeSign := fun _ => .neg
             cocycle := by decide
             edge_compat := ?_ }⟩, ?_⟩
  · intro e d₁ d₂ t₁ t₂ h1 h2 h3 h4 h5 h6 h7
    have hP : ∀ (e : Fin complexNonOri.numEdges)
        (d t : Fin (2 * (vertexCorners complexNonOri ⟨0, Nat.zero_lt_one⟩).length)),
        linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ d =
          ⟨(linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ t).step, .pos⟩ →
        linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ t =
          ⟨(linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ t).step, .neg⟩ →
        (linkDartOfFin complexNonOri ⟨0, Nat.zero_lt_one⟩ t).step.entry.1 = e →
        (e.val, d.val, t.val) ∈ [(0, 0, 11), (0, 5, 10), (0, 7, 2), (1, 3, 8), (1, 4, 9), (1, 6, 1)] := by
      decide
    have hm1 := hP e d₁ t₁ h1 h2 h3
    have hm2 := hP e d₂ t₂ h4 h5 h6
    change fnOf nonA d₁ = d₂ at h7
    change fnOf nonA t₁ = t₂
    clear h1 h2 h3 h4 h5 h6 hP
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm1 hm2
    have h7' := congrArg Fin.val h7
    apply Fin.ext
    rcases hm1 with ⟨he, hd1, ht1⟩ | ⟨he, hd1, ht1⟩ | ⟨he, hd1, ht1⟩ | ⟨he, hd1, ht1⟩ |
        ⟨he, hd1, ht1⟩ | ⟨he, hd1, ht1⟩ <;>
      rcases hm2 with ⟨he', hd2, ht2⟩ | ⟨he', hd2, ht2⟩ | ⟨he', hd2, ht2⟩ | ⟨he', hd2, ht2⟩ |
        ⟨he', hd2, ht2⟩ | ⟨he', hd2, ht2⟩ <;>
      simp [fnOf, nonA, hd1, hd2, ht1, ht2] at h7' ⊢
  · rintro T ⟨ε, hε⟩
    have h0 : T.edgeSign ⟨0, by decide⟩ = .pos := by
      rw [hε]
      show (ε ⟨0, Nat.zero_lt_one⟩).mul (ε ⟨0, Nat.zero_lt_one⟩) = .pos
      cases ε ⟨0, Nat.zero_lt_one⟩ <;> rfl
    rcases non_uniq (T.vertRot ⟨0, Nat.zero_lt_one⟩) with hu | hu
    · have C := T.edge_compat ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨11, by decide⟩
        ⟨10, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by have := congrFun hu ⟨0, by decide⟩; exact this.trans (show (fnOf nonA ⟨0, by decide⟩ : Fin 12) = ⟨5, by decide⟩ by decide))
      rw [h0] at C
      have C' : (T.vertRot ⟨0, Nat.zero_lt_one⟩).rot.toFun ⟨10, by decide⟩ = ⟨11, by decide⟩ := C
      rw [hu] at C'
      exact absurd C' (show ¬ ((fnOf nonA ⟨10, by decide⟩ : Fin 12) = ⟨11, by decide⟩) by decide)
    · have C := T.edge_compat ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨11, by decide⟩
        ⟨2, by decide⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by have := congrFun hu ⟨0, by decide⟩; exact this.trans (show (fnOf nonB ⟨0, by decide⟩ : Fin 12) = ⟨7, by decide⟩ by decide))
      rw [h0] at C
      have C' : (T.vertRot ⟨0, Nat.zero_lt_one⟩).rot.toFun ⟨2, by decide⟩ = ⟨11, by decide⟩ := C
      rw [hu] at C'
      exact absurd C' (show ¬ ((fnOf nonB ⟨2, by decide⟩ : Fin 12) = ⟨11, by decide⟩) by decide)

end OMA.P_mo_488125

theorem OMA.solution : type_of% @OMA.S_mo_488125.main :=
  ⟨OMA.P_mo_488125.part1, OMA.P_mo_488125.part2a, OMA.P_mo_488125.part2b,
    OMA.P_mo_488125.euler_bound, OMA.P_mo_488125.k5_no, OMA.P_mo_488125.cone_no,
    ⟨OMA.P_mo_488125.k4P, OMA.P_mo_488125.k4N, rfl, rfl, OMA.P_mo_488125.k4_uniq⟩,
    OMA.P_mo_488125.obs_part, OMA.P_mo_488125.ori_part, OMA.P_mo_488125.non_part⟩
