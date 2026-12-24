import OMAStatements.S_mo_435823
import Mathlib

-- Credit: @pankajarm

open scoped unitInterval Topology

namespace OMA.X328B

open OMA.S_mo_435823 GenLoop

theorem piMap_mk {X Y : PointedSpace} (f : PointedMap X Y) (k : ℕ)
    (p : GenLoop (Fin k) X.carrier X.pt) :
    f.piMap k ⟦p⟧ = ⟦f.genLoopMap k p⟧ := rfl

theorem piMap_comp {X Y Z : PointedSpace} (g : PointedMap Y Z) (f : PointedMap X Y) (k : ℕ)
    (a : π_ k X.carrier X.pt) : (g.comp f).piMap k a = g.piMap k (f.piMap k a) := by
  induction a using Quotient.inductionOn
  rfl

theorem piMap_const {X Y : PointedSpace} (f : PointedMap X Y) (k : ℕ) :
    f.piMap k ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  rw [piMap_mk]
  congr 1
  apply GenLoop.ext
  intro y
  exact f.map_pt

theorem genLoopMap_transAt {X Y : PointedSpace} (f : PointedMap X Y) (k : ℕ) (i : Fin k)
    (p q : GenLoop (Fin k) X.carrier X.pt) :
    f.genLoopMap k (transAt i p q) = transAt i (f.genLoopMap k p) (f.genLoopMap k q) := by
  apply GenLoop.ext
  intro y
  change f.toFun (transAt i p q y) = _
  simp only [transAt, coe_copy]
  split_ifs <;> rfl

theorem piMap_one {X Y : PointedSpace} (f : PointedMap X Y) (k : ℕ) :
    f.piMap (k + 1) 1 = 1 := by
  rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
  exact piMap_const f (k + 1)

theorem mul_mk {Z : Type} [TopologicalSpace Z] {z : Z} (k : ℕ)
    (p q : GenLoop (Fin (k + 1)) Z z) :
    @HMul.hMul (π_ (k + 1) Z z) (π_ (k + 1) Z z) (π_ (k + 1) Z z) _ ⟦p⟧ ⟦q⟧ =
      ⟦transAt 0 q p⟧ :=
  HomotopyGroup.mul_spec

theorem piMap_mul {X Y : PointedSpace} (f : PointedMap X Y) (k : ℕ)
    (a b : π_ (k + 1) X.carrier X.pt) :
    f.piMap (k + 1) (a * b) = f.piMap (k + 1) a * f.piMap (k + 1) b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rename_i p q
  rw [mul_mk, piMap_mk, piMap_mk, piMap_mk, mul_mk, genLoopMap_transAt]

end OMA.X328B

namespace OMA.X328B

open OMA.S_mo_435823 GenLoop

/-- view a point of the loop space as a path -/
def ev (K : PointedSpace) (ω : (LoopSpacePt K).carrier) : Path K.pt K.pt := ω

theorem cont_ev_family {K : PointedSpace} {Y : Type*} [TopologicalSpace Y]
    {g : Y → (LoopSpacePt K).carrier} (hg : Continuous g) :
    Continuous (fun yt : Y × I => ev K (g yt.1) yt.2) :=
  (Path.continuous_uncurry_iff (g := fun y => ev K (g y))).2 hg

theorem cont_tail (k : ℕ) : Continuous (fun y : I^(Fin (k + 1)) => Fin.tail y) :=
  continuous_pi fun _ => continuous_apply _

/-- inverse of loopShiftGen -/
def unshiftGen (K : PointedSpace) (k : ℕ)
    (q : GenLoop (Fin k) (LoopSpacePt K).carrier (LoopSpacePt K).pt) :
    GenLoop (Fin (k + 1)) K.carrier K.pt :=
  ⟨⟨fun y => ev K (q (Fin.tail y)) (y 0),
    (cont_ev_family (K := K) (g := fun y => q y) q.1.continuous).comp
      ((cont_tail k).prodMk (continuous_apply 0))⟩, by
    intro y hy
    rcases hy with ⟨j, hj⟩
    induction j using Fin.cases with
    | zero =>
      change ev K (q (Fin.tail y)) (y 0) = K.pt
      rcases hj with h | h
      · rw [h]; exact (ev K _).source
      · rw [h]; exact (ev K _).target
    | succ j =>
      change ev K (q (Fin.tail y)) (y 0) = K.pt
      have hb : Fin.tail y ∈ Cube.boundary (Fin k) := ⟨j, hj⟩
      have e : q (Fin.tail y) = (LoopSpacePt K).pt := GenLoop.boundary q _ hb
      rw [e]
      rfl⟩

theorem unshift_apply (K : PointedSpace) (k : ℕ)
    (q : GenLoop (Fin k) (LoopSpacePt K).carrier (LoopSpacePt K).pt) (y : I^(Fin (k + 1))) :
    unshiftGen K k q y = ev K (q (Fin.tail y)) (y 0) := rfl

theorem loopShiftGen_apply (K : PointedSpace) (k : ℕ)
    (p : GenLoop (Fin (k + 1)) K.carrier K.pt) (y : I^(Fin k)) (t : I) :
    ev K (loopShiftGen K k p y) t = p (Fin.cons t y) := rfl

theorem shift_unshift (K : PointedSpace) (k : ℕ)
    (q : GenLoop (Fin k) (LoopSpacePt K).carrier (LoopSpacePt K).pt) :
    loopShiftGen K k (unshiftGen K k q) = q := by
  apply GenLoop.ext
  intro y
  apply Path.ext
  funext t
  change unshiftGen K k q (Fin.cons t y) = ev K (q y) t
  rw [unshift_apply, Fin.tail_cons, Fin.cons_zero]

theorem unshift_shift (K : PointedSpace) (k : ℕ)
    (p : GenLoop (Fin (k + 1)) K.carrier K.pt) :
    unshiftGen K k (loopShiftGen K k p) = p := by
  apply GenLoop.ext
  intro y
  rw [unshift_apply, loopShiftGen_apply, Fin.cons_self_tail]

theorem unshift_homotopic (K : PointedSpace) (k : ℕ)
    (q q' : GenLoop (Fin k) (LoopSpacePt K).carrier (LoopSpacePt K).pt)
    (h : GenLoop.Homotopic q q') :
    GenLoop.Homotopic (unshiftGen K k q) (unshiftGen K k q') := by
  rcases h with ⟨H⟩
  exact ⟨{
    toFun := fun sy => ev K (H (sy.1, Fin.tail sy.2)) (sy.2 0)
    continuous_toFun := (cont_ev_family (K := K) (g := fun z => H z) H.continuous).comp
      (((continuous_fst).prodMk ((cont_tail k).comp continuous_snd)).prodMk
        ((continuous_apply 0).comp continuous_snd))
    map_zero_left := fun y => by
      change ev K (H (0, Fin.tail y)) (y 0) = _
      rw [H.apply_zero]; rfl
    map_one_left := fun y => by
      change ev K (H (1, Fin.tail y)) (y 0) = _
      rw [H.apply_one]; rfl
    prop' := fun s y hy => by
      change ev K (H (s, Fin.tail y)) (y 0) = unshiftGen K k q y
      rcases hy with ⟨j, hj⟩
      induction j using Fin.cases with
      | zero =>
        rw [unshift_apply]
        rcases hj with h | h
        · rw [h, (ev K _).source, (ev K _).source]
        · rw [h, (ev K _).target, (ev K _).target]
      | succ j =>
        have hb : Fin.tail y ∈ Cube.boundary (Fin k) := ⟨j, hj⟩
        have e : H (s, Fin.tail y) = q (Fin.tail y) := H.eq_fst s hb
        rw [unshift_apply, e] }⟩

theorem loopShift_mk (K : PointedSpace) (k : ℕ) (p : GenLoop (Fin (k + 1)) K.carrier K.pt) :
    loopShift K k ⟦p⟧ = ⟦loopShiftGen K k p⟧ := rfl

theorem loopShift_bij (K : PointedSpace) (k : ℕ) : Function.Bijective (loopShift K k) := by
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    rename_i p p'
    rw [loopShift_mk, loopShift_mk] at hab
    have h := unshift_homotopic K k _ _ (Quotient.exact hab)
    rw [unshift_shift, unshift_shift] at h
    exact Quotient.sound h
  · intro b
    induction b using Quotient.inductionOn
    rename_i q
    exact ⟨⟦unshiftGen K k q⟧, by rw [loopShift_mk, shift_unshift]⟩

theorem loopShiftGen_const (K : PointedSpace) (k : ℕ) :
    loopShiftGen K k GenLoop.const = GenLoop.const := by
  apply GenLoop.ext
  intro y
  apply Path.ext
  funext t
  rfl

theorem loopShift_const (K : PointedSpace) (k : ℕ) :
    loopShift K k ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  rw [loopShift_mk, loopShiftGen_const]

theorem mul_mk' {Z : Type} [TopologicalSpace Z] {z : Z} (k : ℕ) (i : Fin (k + 1))
    (p q : GenLoop (Fin (k + 1)) Z z) :
    @HMul.hMul (π_ (k + 1) Z z) (π_ (k + 1) Z z) (π_ (k + 1) Z z) _ ⟦p⟧ ⟦q⟧ =
      ⟦transAt i q p⟧ :=
  HomotopyGroup.mul_spec

theorem loopShiftGen_transAt (K : PointedSpace) (k : ℕ)
    (p q : GenLoop (Fin (k + 2)) K.carrier K.pt) :
    loopShiftGen K (k + 1) (transAt 1 p q) =
      transAt 0 (loopShiftGen K (k + 1) p) (loopShiftGen K (k + 1) q) := by
  apply GenLoop.ext
  intro y
  apply Path.ext
  funext t
  change transAt 1 p q (Fin.cons t y) = ev K (transAt 0 (loopShiftGen K (k + 1) p)
    (loopShiftGen K (k + 1) q) y) t
  simp only [transAt, coe_copy]
  have h1 : (Fin.cons t y : I^(Fin (k + 2))) 1 = y 0 := rfl
  rw [h1]
  split_ifs
  · change _ = ev K (loopShiftGen K (k + 1) p _) t
    rw [loopShiftGen_apply, Fin.cons_update]
    rfl
  · change _ = ev K (loopShiftGen K (k + 1) q _) t
    rw [loopShiftGen_apply, Fin.cons_update]
    rfl

theorem loopShift_one (K : PointedSpace) (k : ℕ) : loopShift K (k + 1) 1 = 1 := by
  rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
  exact loopShift_const K (k + 1)

theorem loopShift_mul (K : PointedSpace) (k : ℕ) (a b : π_ (k + 1 + 1) K.carrier K.pt) :
    loopShift K (k + 1) (a * b) = loopShift K (k + 1) a * loopShift K (k + 1) b := by
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rename_i p q
  rw [mul_mk' (k + 1) 1, loopShift_mk, loopShift_mk, loopShift_mk, mul_mk' k 0,
    loopShiftGen_transAt]

end OMA.X328B

namespace OMA.X328B

open OMA.S_mo_435823 GenLoop

section Infra

variable {X K : PointedSpace} (φ : PointedMap X K)

/-- the x-coordinate of a point of the fiber -/
def eX (e : (HomotopyFiber φ).carrier) : X.carrier := e.1.1

/-- the path-coordinate of a point of the fiber -/
def eG (e : (HomotopyFiber φ).carrier) : C(I, K.carrier) := e.1.2.1

theorem eG0 (e : (HomotopyFiber φ).carrier) : eG φ e 0 = K.pt := e.1.2.2

theorem eG1 (e : (HomotopyFiber φ).carrier) : eG φ e 1 = φ.toFun (eX φ e) := e.2

theorem cont_eX : Continuous (eX φ) := continuous_fst.comp continuous_subtype_val

theorem cont_eG' : Continuous (eG φ) :=
  continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)

theorem cont_eG {Y : Type*} [TopologicalSpace Y] {e : Y → (HomotopyFiber φ).carrier}
    {t : Y → I} (he : Continuous e) (ht : Continuous t) :
    Continuous (fun y => eG φ (e y) (t y)) :=
  ContinuousEval.continuous_eval.comp (((cont_eG' φ).comp he).prodMk ht)

theorem E_ext {e e' : (HomotopyFiber φ).carrier} (h1 : eX φ e = eX φ e')
    (h2 : ∀ t, eG φ e t = eG φ e' t) : e = e' := by
  apply Subtype.ext
  apply Prod.ext h1
  apply Subtype.ext
  ext t
  exact h2 t

theorem eX_pt : eX φ (HomotopyFiber φ).pt = X.pt := rfl

theorem eG_pt (t : I) : eG φ (HomotopyFiber φ).pt t = K.pt := rfl

/-- a continuous family into the homotopy fiber -/
def famE {Y : Type*} [TopologicalSpace Y] (F : C(Y, X.carrier)) (G : C(Y × I, K.carrier))
    (h0 : ∀ y, G (y, 0) = K.pt) (h1 : ∀ y, G (y, 1) = φ.toFun (F y)) :
    C(Y, (HomotopyFiber φ).carrier) :=
  ⟨fun y => ⟨(F y, ⟨G.curry y, h0 y⟩), h1 y⟩,
    Continuous.subtype_mk (F.continuous.prodMk
      (Continuous.subtype_mk G.curry.continuous _)) _⟩

theorem famE_eX {Y : Type*} [TopologicalSpace Y] (F : C(Y, X.carrier)) (G : C(Y × I, K.carrier))
    (h0 : ∀ y, G (y, 0) = K.pt) (h1 : ∀ y, G (y, 1) = φ.toFun (F y)) (y : Y) :
    eX φ (famE φ F G h0 h1 y) = F y := rfl

theorem famE_eG {Y : Type*} [TopologicalSpace Y] (F : C(Y, X.carrier)) (G : C(Y × I, K.carrier))
    (h0 : ∀ y, G (y, 0) = K.pt) (h1 : ∀ y, G (y, 1) = φ.toFun (F y)) (y : Y) (t : I) :
    eG φ (famE φ F G h0 h1 y) t = G (y, t) := rfl

/-- generalized loop in the fiber -/
def genE {N : Type} (F : C(I^N, X.carrier)) (G : C((I^N) × I, K.carrier))
    (h0 : ∀ y, G (y, 0) = K.pt) (h1 : ∀ y, G (y, 1) = φ.toFun (F y))
    (hb : ∀ y ∈ Cube.boundary N, F y = X.pt ∧ ∀ t, G (y, t) = K.pt) :
    GenLoop N (HomotopyFiber φ).carrier (HomotopyFiber φ).pt :=
  ⟨famE φ F G h0 h1, fun y hy => E_ext φ (hb y hy).1 (fun t => (hb y hy).2 t)⟩

theorem genE_eX {N : Type} (F : C(I^N, X.carrier)) (G : C((I^N) × I, K.carrier))
    (h0 : ∀ y, G (y, 0) = K.pt) (h1 : ∀ y, G (y, 1) = φ.toFun (F y))
    (hb : ∀ y ∈ Cube.boundary N, F y = X.pt ∧ ∀ t, G (y, t) = K.pt) (y : I^N) :
    eX φ (genE φ F G h0 h1 hb y) = F y := rfl

theorem genE_eG {N : Type} (F : C(I^N, X.carrier)) (G : C((I^N) × I, K.carrier))
    (h0 : ∀ y, G (y, 0) = K.pt) (h1 : ∀ y, G (y, 1) = φ.toFun (F y))
    (hb : ∀ y ∈ Cube.boundary N, F y = X.pt ∧ ∀ t, G (y, t) = K.pt) (y : I^N) (t : I) :
    eG φ (genE φ F G h0 h1 hb y) t = G (y, t) := rfl

theorem homE {N : Type} (p q : GenLoop N (HomotopyFiber φ).carrier (HomotopyFiber φ).pt)
    (F : C(I × I^N, X.carrier)) (G : C((I × I^N) × I, K.carrier))
    (h0 : ∀ z, G (z, 0) = K.pt) (h1 : ∀ z, G (z, 1) = φ.toFun (F z))
    (hb : ∀ s, ∀ y ∈ Cube.boundary N, F (s, y) = X.pt ∧ ∀ t, G ((s, y), t) = K.pt)
    (hp : ∀ y, F (0, y) = eX φ (p y) ∧ ∀ t, G ((0, y), t) = eG φ (p y) t)
    (hq : ∀ y, F (1, y) = eX φ (q y) ∧ ∀ t, G ((1, y), t) = eG φ (q y) t) :
    GenLoop.Homotopic p q :=
  ⟨{ toFun := famE φ F G h0 h1
     continuous_toFun := (famE φ F G h0 h1).continuous
     map_zero_left := fun y => E_ext φ (hp y).1 (hp y).2
     map_one_left := fun y => E_ext φ (hq y).1 (hq y).2
     prop' := fun s y hy => by
       change famE φ F G h0 h1 (s, y) = p y
       rw [GenLoop.boundary p y hy]
       exact E_ext φ (hb s y hy).1 (hb s y hy).2 }⟩

end Infra

section InfraLoop

variable {K : PointedSpace}

/-- generalized loop in the loop space -/
def genL {N : Type} (G : C((I^N) × I, K.carrier))
    (h0 : ∀ y, G (y, 0) = K.pt) (h1 : ∀ y, G (y, 1) = K.pt)
    (hb : ∀ y ∈ Cube.boundary N, ∀ t, G (y, t) = K.pt) :
    GenLoop N (LoopSpacePt K).carrier (LoopSpacePt K).pt :=
  ⟨⟨fun y => (⟨G.curry y, h0 y, h1 y⟩ : Path K.pt K.pt),
    Path.continuous_uncurry_iff.1 G.continuous⟩, fun y hy => by
      apply Path.ext
      funext t
      exact hb y hy t⟩

theorem genL_apply {N : Type} (G : C((I^N) × I, K.carrier))
    (h0 : ∀ y, G (y, 0) = K.pt) (h1 : ∀ y, G (y, 1) = K.pt)
    (hb : ∀ y ∈ Cube.boundary N, ∀ t, G (y, t) = K.pt) (y : I^N) (t : I) :
    ev K (genL G h0 h1 hb y) t = G (y, t) := rfl

theorem homL {N : Type} (p q : GenLoop N (LoopSpacePt K).carrier (LoopSpacePt K).pt)
    (G : C((I × I^N) × I, K.carrier))
    (h0 : ∀ z, G (z, 0) = K.pt) (h1 : ∀ z, G (z, 1) = K.pt)
    (hb : ∀ s, ∀ y ∈ Cube.boundary N, ∀ t, G ((s, y), t) = K.pt)
    (hp : ∀ y t, G ((0, y), t) = ev K (p y) t)
    (hq : ∀ y t, G ((1, y), t) = ev K (q y) t) :
    GenLoop.Homotopic p q :=
  ⟨{ toFun := fun z => (⟨G.curry z, h0 z, h1 z⟩ : Path K.pt K.pt)
     continuous_toFun := Path.continuous_uncurry_iff.1 G.continuous
     map_zero_left := fun y => Path.ext (funext fun t => hp y t)
     map_one_left := fun y => Path.ext (funext fun t => hq y t)
     prop' := fun s y hy => by
       change (⟨G.curry (s, y), h0 _, h1 _⟩ : Path K.pt K.pt) = p y
       rw [GenLoop.boundary p y hy]
       exact Path.ext (funext fun t => hb s y hy t) }⟩

end InfraLoop

/-- clamp a real into the unit interval -/
noncomputable def toI (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r

theorem cont_toI : Continuous toI := continuous_projIcc (h := zero_le_one)

theorem toI_val {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (toI r : ℝ) = r := by
  simp [toI, Set.projIcc_of_mem _ ⟨h0, h1⟩]

theorem toI_eq {r : ℝ} {t : I} (h : r = t) : toI r = t := by
  apply Subtype.ext
  rw [toI_val (h ▸ t.2.1) (h ▸ t.2.2), h]

theorem toI_le0 {r : ℝ} (h : r ≤ 0) : toI r = 0 := by
  simp [toI, Set.projIcc_of_le_left _ h]

theorem toI_ge1 {r : ℝ} (h : 1 ≤ r) : toI r = 1 := by
  simp [toI, Set.projIcc_of_right_le _ h]

end OMA.X328B

namespace OMA.X328B

open OMA.S_mo_435823 GenLoop

theorem cons_bd0 {k : ℕ} (y : I^(Fin k)) : (Fin.cons 0 y : I^(Fin (k + 1))) ∈ Cube.boundary _ :=
  ⟨0, Or.inl rfl⟩

theorem cons_bd1 {k : ℕ} (y : I^(Fin k)) : (Fin.cons 1 y : I^(Fin (k + 1))) ∈ Cube.boundary _ :=
  ⟨0, Or.inr rfl⟩

theorem cons_bdt {k : ℕ} (t : I) {y : I^(Fin k)} (hy : y ∈ Cube.boundary _) :
    (Fin.cons t y : I^(Fin (k + 1))) ∈ Cube.boundary _ := by
  rcases hy with ⟨j, hj⟩
  exact ⟨j.succ, hj⟩

theorem bd_cases {k : ℕ} {y : I^(Fin (k + 1))} (hy : y ∈ Cube.boundary _) :
    y 0 = 0 ∨ y 0 = 1 ∨ Fin.tail y ∈ Cube.boundary _ := by
  rcases hy with ⟨j, hj⟩
  induction j using Fin.cases with
  | zero => rcases hj with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
  | succ j => exact Or.inr (Or.inr ⟨j, hj⟩)

theorem cont_cons {Y : Type*} [TopologicalSpace Y] {k : ℕ} {t : Y → I} {y : Y → I^(Fin k)}
    (ht : Continuous t) (hy : Continuous y) :
    Continuous (fun z => (Fin.cons (t z) (y z) : I^(Fin (k + 1)))) :=
  Continuous.finCons ht hy

theorem gl_cont {N : Type} {Z : Type} [TopologicalSpace Z] {z : Z} (p : GenLoop N Z z) :
    Continuous (fun y => p y) := p.1.continuous

theorem ev_const (K : PointedSpace) (t : I) : ev K (LoopSpacePt K).pt t = K.pt := rfl

section
variable {X K : PointedSpace} (φ : PointedMap X K)

theorem A1 (k : ℕ) (e : GenLoop (Fin (k + 1)) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt) :
    GenLoop.Homotopic
      (loopShiftGen K k (φ.genLoopMap (k + 1) ((fiberProj φ).genLoopMap (k + 1) e)))
      GenLoop.const := by
  refine homL _ _ ⟨fun z => eG φ (e (Fin.cons z.2 z.1.2)) (σ z.1.1),
    cont_eG φ ((gl_cont e).comp (cont_cons continuous_snd (continuous_snd.comp continuous_fst)))
      (unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst))⟩ ?_ ?_ ?_ ?_ ?_
  · intro z
    change eG φ (e (Fin.cons 0 z.2)) _ = _
    rw [GenLoop.boundary e _ (cons_bd0 _)]; rfl
  · intro z
    change eG φ (e (Fin.cons 1 z.2)) _ = _
    rw [GenLoop.boundary e _ (cons_bd1 _)]; rfl
  · intro s y hy t
    change eG φ (e (Fin.cons t y)) _ = _
    rw [GenLoop.boundary e _ (cons_bdt t hy)]; rfl
  · intro y t
    change eG φ (e (Fin.cons t y)) (σ 0) = _
    rw [unitInterval.symm_zero, eG1]; rfl
  · intro y t
    change eG φ (e (Fin.cons t y)) (σ 1) = _
    rw [unitInterval.symm_one, eG0]; rfl

theorem A2 (k : ℕ) (α : GenLoop (Fin (k + 1)) X.carrier X.pt)
    (h : GenLoop.Homotopic (loopShiftGen K k (φ.genLoopMap (k + 1) α)) GenLoop.const) :
    ∃ e : GenLoop (Fin (k + 1)) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt,
      (fiberProj φ).genLoopMap (k + 1) e = α := by
  rcases h with ⟨G0⟩
  refine ⟨genE φ α.1 ⟨fun z => ev K (G0 (σ z.2, Fin.tail z.1)) (z.1 0),
    (cont_ev_family (K := K) (g := fun z => G0 z) G0.continuous).comp
      (((unitInterval.continuous_symm.comp continuous_snd).prodMk
        ((cont_tail k).comp continuous_fst)).prodMk ((continuous_apply 0).comp continuous_fst))⟩
    ?_ ?_ ?_, ?_⟩
  · intro y
    change ev K (G0 (σ 0, Fin.tail y)) (y 0) = K.pt
    rw [unitInterval.symm_zero, G0.apply_one]; rfl
  · intro y
    change ev K (G0 (σ 1, Fin.tail y)) (y 0) = φ.toFun (α y)
    rw [unitInterval.symm_one, G0.apply_zero]
    change ev K (loopShiftGen K k (φ.genLoopMap (k + 1) α) (Fin.tail y)) (y 0) = _
    rw [loopShiftGen_apply, Fin.cons_self_tail]; rfl
  · intro y hy
    refine ⟨GenLoop.boundary α y hy, fun t => ?_⟩
    change ev K (G0 (σ t, Fin.tail y)) (y 0) = K.pt
    rcases bd_cases hy with h | h | h
    · rw [h]; exact (ev K _).source
    · rw [h]; exact (ev K _).target
    · have e1 : G0 (σ t, Fin.tail y) = loopShiftGen K k (φ.genLoopMap (k + 1) α) (Fin.tail y) :=
        G0.eq_fst _ h
      rw [e1, GenLoop.boundary _ _ h]; rfl
  · apply GenLoop.ext
    intro y
    rfl

theorem B2 (m : ℕ) (w : π_ m (LoopSpacePt K).carrier (LoopSpacePt K).pt) :
    (fiberProj φ).piMap m ((fiberIncl φ).piMap m w) = ⟦GenLoop.const⟧ := by
  induction w using Quotient.inductionOn
  rw [piMap_mk, piMap_mk]
  congr 1

theorem C2 (k : ℕ) (a : π_ (k + 1) X.carrier X.pt) :
    (fiberIncl φ).piMap k (connectingMap φ k a) = ⟦GenLoop.const⟧ := by
  induction a using Quotient.inductionOn
  rename_i α
  change (fiberIncl φ).piMap k ⟦loopShiftGen K k (φ.genLoopMap (k + 1) α)⟧ = _
  rw [piMap_mk]
  apply Quotient.sound
  refine homE φ _ _ ⟨fun z => α (Fin.cons (σ z.1) z.2),
    (gl_cont α).comp (cont_cons (unitInterval.continuous_symm.comp continuous_fst) continuous_snd)⟩
    ⟨fun z => φ.toFun (α (Fin.cons (toI ((1 - (z.1.1 : ℝ)) * z.2)) z.1.2)),
    φ.toFun.continuous.comp ((gl_cont α).comp (cont_cons (cont_toI.comp
      ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).mul
        (continuous_subtype_val.comp continuous_snd))) (continuous_snd.comp continuous_fst)))⟩
    ?_ ?_ ?_ ?_ ?_
  · intro z
    change φ.toFun (α (Fin.cons (toI ((1 - (z.1 : ℝ)) * ((0 : I) : ℝ))) z.2)) = K.pt
    rw [toI_le0 (by simp), GenLoop.boundary α _ (cons_bd0 _), φ.map_pt]
  · intro z
    change φ.toFun (α (Fin.cons (toI ((1 - (z.1 : ℝ)) * ((1 : I) : ℝ))) z.2)) =
      φ.toFun (α (Fin.cons (σ z.1) z.2))
    rw [toI_eq (t := σ z.1) (by rw [unitInterval.coe_symm_eq]; simp)]
  · intro s y hy
    refine ⟨GenLoop.boundary α _ (cons_bdt _ hy), fun t => ?_⟩
    change φ.toFun (α (Fin.cons _ y)) = K.pt
    rw [GenLoop.boundary α _ (cons_bdt _ hy), φ.map_pt]
  · intro y
    refine ⟨?_, fun t => ?_⟩
    · change α (Fin.cons (σ 0) y) = X.pt
      rw [unitInterval.symm_zero, GenLoop.boundary α _ (cons_bd1 _)]
    · change φ.toFun (α (Fin.cons (toI ((1 - ((0 : I) : ℝ)) * t)) y)) = φ.toFun (α (Fin.cons t y))
      rw [toI_eq (t := t) (by simp)]
  · intro y
    refine ⟨?_, fun t => ?_⟩
    · change α (Fin.cons (σ 1) y) = X.pt
      rw [unitInterval.symm_one, GenLoop.boundary α _ (cons_bd0 _)]
    · change φ.toFun (α (Fin.cons (toI ((1 - ((1 : I) : ℝ)) * t)) y)) = K.pt
      rw [toI_le0 (by simp), GenLoop.boundary α _ (cons_bd0 _), φ.map_pt]

end

end OMA.X328B

namespace OMA.X328B

open OMA.S_mo_435823 GenLoop

section
variable {X K : PointedSpace} (φ : PointedMap X K)

/-- the lifted path family used to push a loop of the fiber into the fiber over the basepoint -/
noncomputable def liftP {N : Type} (e : GenLoop N (HomotopyFiber φ).carrier (HomotopyFiber φ).pt)
    (F0 : C(I × I^N, X.carrier))
    (hF0 : ∀ y, F0 (0, y) = eX φ (e y)) : C((I × I^N) × I, K.carrier) :=
  ⟨fun z => if (1 + (z.1.1 : ℝ)) * z.2 ≤ 1 then eG φ (e z.1.2) (toI ((1 + (z.1.1 : ℝ)) * z.2))
    else φ.toFun (F0 (toI ((1 + (z.1.1 : ℝ)) * z.2 - 1), z.1.2)), by
    refine Continuous.if_le ?_ ?_ ?_ continuous_const ?_
    · exact cont_eG φ ((gl_cont e).comp (continuous_snd.comp continuous_fst))
        (cont_toI.comp ((continuous_const.add (continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst))).mul (continuous_subtype_val.comp continuous_snd)))
    · exact φ.toFun.continuous.comp (F0.continuous.comp ((cont_toI.comp
        (((continuous_const.add (continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst))).mul
            (continuous_subtype_val.comp continuous_snd)).sub continuous_const)).prodMk
          (continuous_snd.comp continuous_fst)))
    · exact (continuous_const.add (continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst))).mul (continuous_subtype_val.comp continuous_snd)
    · intro z hz
      rw [hz, sub_self, toI_le0 le_rfl, toI_ge1 le_rfl, hF0, eG1]⟩

theorem liftP_apply {N : Type} (e : GenLoop N (HomotopyFiber φ).carrier (HomotopyFiber φ).pt)
    (F0 : C(I × I^N, X.carrier)) (hF0 : ∀ y, F0 (0, y) = eX φ (e y)) (z : (I × I^N) × I) :
    liftP φ e F0 hF0 z = if (1 + (z.1.1 : ℝ)) * z.2 ≤ 1 then
      eG φ (e z.1.2) (toI ((1 + (z.1.1 : ℝ)) * z.2))
    else φ.toFun (F0 (toI ((1 + (z.1.1 : ℝ)) * z.2 - 1), z.1.2)) := rfl

theorem B1 (m : ℕ) (e : GenLoop (Fin m) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt)
    (h : GenLoop.Homotopic ((fiberProj φ).genLoopMap m e) GenLoop.const) :
    ∃ w : GenLoop (Fin m) (LoopSpacePt K).carrier (LoopSpacePt K).pt,
      GenLoop.Homotopic e ((fiberIncl φ).genLoopMap m w) := by
  rcases h with ⟨F0⟩
  have hF0 : ∀ y, F0.toContinuousMap (0, y) = eX φ (e y) := fun y => F0.apply_zero y
  have hF1 : ∀ y, F0.toContinuousMap (1, y) = X.pt := fun y => F0.apply_one y
  have hFb : ∀ s, ∀ y ∈ Cube.boundary (Fin m), F0.toContinuousMap (s, y) = X.pt := by
    intro s y hy
    have := F0.eq_fst s hy
    exact this.trans (GenLoop.boundary _ y hy)
  set P := liftP φ e F0.toContinuousMap hF0 with hP
  have hP0 : ∀ z, P (z, 0) = K.pt := by
    intro z
    rw [hP, liftP_apply]
    simp only [Set.Icc.coe_zero, mul_zero, zero_le_one, if_true]
    rw [toI_le0 le_rfl, eG0]
  have hPb : ∀ s, ∀ y ∈ Cube.boundary (Fin m), ∀ t, P ((s, y), t) = K.pt := by
    intro s y hy t
    rw [hP, liftP_apply]
    have he : e y = (HomotopyFiber φ).pt := GenLoop.boundary e y hy
    split_ifs
    · rw [he]; rfl
    · rw [hFb _ _ hy, φ.map_pt]
  refine ⟨genL (P.comp ⟨fun yt => ((1, yt.1), yt.2),
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩)
    (fun y => hP0 _) ?_ (fun y hy t => hPb 1 y hy t), ?_⟩
  · intro y
    change P ((1, y), 1) = K.pt
    rw [hP, liftP_apply]
    simp only [Set.Icc.coe_one, mul_one]
    rw [if_neg (by norm_num), toI_eq (t := 1) (by norm_num), hF1, φ.map_pt]
  · refine homE φ _ _ F0.toContinuousMap P hP0 ?_ ?_ ?_ ?_
    · intro z
      rw [hP, liftP_apply]
      simp only [Set.Icc.coe_one, mul_one]
      split_ifs with hs
      · have hz : z.1 = 0 := by
          apply Subtype.ext
          have := z.1.2.1
          simp only [Set.Icc.coe_zero]
          linarith
        rw [toI_ge1 (by linarith [z.1.2.1]), eG1]
        rw [show z = (z.1, z.2) from rfl, hz, hF0]
      · rw [toI_eq (t := z.1) (by ring)]
    · intro s y hy
      exact ⟨hFb s y hy, hPb s y hy⟩
    · intro y
      refine ⟨hF0 y, fun t => ?_⟩
      rw [hP, liftP_apply]
      simp only [Set.Icc.coe_zero, add_zero, one_mul]
      rw [if_pos t.2.2, toI_eq rfl]
    · intro y
      exact ⟨hF1 y, fun t => rfl⟩

theorem C1 (k : ℕ) (ω : GenLoop (Fin k) (LoopSpacePt K).carrier (LoopSpacePt K).pt)
    (h : GenLoop.Homotopic ((fiberIncl φ).genLoopMap k ω) GenLoop.const) :
    ∃ α : GenLoop (Fin (k + 1)) X.carrier X.pt,
      GenLoop.Homotopic ω (loopShiftGen K k (φ.genLoopMap (k + 1) α)) := by
  rcases h with ⟨G0⟩
  have hG0 : ∀ y, G0.toContinuousMap (0, y) = (fiberIncl φ).genLoopMap k ω y :=
    fun y => G0.apply_zero y
  have hG1 : ∀ y, G0.toContinuousMap (1, y) = (HomotopyFiber φ).pt := fun y => G0.apply_one y
  have hGb : ∀ s, ∀ y ∈ Cube.boundary (Fin k),
      G0.toContinuousMap (s, y) = (HomotopyFiber φ).pt := by
    intro s y hy
    refine (G0.eq_fst s hy).trans ?_
    exact GenLoop.boundary ((fiberIncl φ).genLoopMap k ω) y hy
  set G := G0.toContinuousMap with hGdef
  let α : GenLoop (Fin (k + 1)) X.carrier X.pt :=
    ⟨⟨fun y => eX φ (G (σ (y 0), Fin.tail y)),
      (cont_eX φ).comp (G.continuous.comp
        ((unitInterval.continuous_symm.comp (continuous_apply 0)).prodMk (cont_tail k)))⟩, by
      intro y hy
      change eX φ (G (σ (y 0), Fin.tail y)) = X.pt
      rcases bd_cases hy with h | h | h
      · rw [h, unitInterval.symm_zero, hG1]; rfl
      · rw [h, unitInterval.symm_one, hG0]; rfl
      · rw [hGb _ _ h]; rfl⟩
  have hα : ∀ y, α y = eX φ (G (σ (y 0), Fin.tail y)) := fun y => rfl
  refine ⟨α, ?_⟩
  refine homL _ _ ⟨fun z => eG φ (G (toI ((1 - (z.2 : ℝ)) * (toI (2 * (z.1.1 : ℝ)) : ℝ)), z.1.2))
      (toI ((1 - (z.2 : ℝ)) * (toI (2 * (z.1.1 : ℝ) - 1) : ℝ) + z.2)), ?_⟩ ?_ ?_ ?_ ?_ ?_
  · have hr : Continuous (fun z : (I × I^(Fin k)) × I => (z.1.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have ht : Continuous (fun z : (I × I^(Fin k)) × I => (z.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    refine cont_eG φ (G.continuous.comp ((cont_toI.comp ((continuous_const.sub ht).mul
      (continuous_subtype_val.comp (cont_toI.comp (continuous_const.mul hr))))).prodMk
        (continuous_snd.comp continuous_fst))) ?_
    exact cont_toI.comp (((continuous_const.sub ht).mul
      (continuous_subtype_val.comp (cont_toI.comp ((continuous_const.mul hr).sub
        continuous_const)))).add ht)
  · intro z
    change eG φ (G (toI ((1 - ((0 : I) : ℝ)) * (toI (2 * (z.1 : ℝ)) : ℝ)), z.2))
      (toI ((1 - ((0 : I) : ℝ)) * (toI (2 * (z.1 : ℝ) - 1) : ℝ) + ((0 : I) : ℝ))) = K.pt
    simp only [Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
    rw [toI_eq rfl, toI_eq rfl]
    by_cases hr : 2 * (z.1 : ℝ) - 1 ≤ 0
    · rw [toI_le0 hr, eG0]
    · rw [toI_ge1 (by linarith), hG1]; rfl
  · intro z
    change eG φ (G (toI ((1 - ((1 : I) : ℝ)) * (toI (2 * (z.1 : ℝ)) : ℝ)), z.2))
      (toI ((1 - ((1 : I) : ℝ)) * (toI (2 * (z.1 : ℝ) - 1) : ℝ) + ((1 : I) : ℝ))) = K.pt
    simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add]
    rw [toI_le0 le_rfl, toI_ge1 le_rfl, hG0]
    exact (ev K (ω z.2)).target
  · intro s y hy t
    change eG φ (G (_, y)) _ = K.pt
    rw [hGb _ _ hy]; rfl
  · intro y t
    change eG φ (G (toI ((1 - (t : ℝ)) * (toI (2 * ((0 : I) : ℝ)) : ℝ)), y))
      (toI ((1 - (t : ℝ)) * (toI (2 * ((0 : I) : ℝ) - 1) : ℝ) + t)) = _
    have e1 : toI (2 * ((0 : I) : ℝ)) = 0 := toI_le0 (by simp)
    have e2 : toI (2 * ((0 : I) : ℝ) - 1) = 0 := toI_le0 (by simp)
    rw [e1, e2]
    have e3 : toI ((1 - (t : ℝ)) * ((0 : I) : ℝ)) = 0 := toI_le0 (by simp)
    have e4 : toI ((1 - (t : ℝ)) * ((0 : I) : ℝ) + t) = t := toI_eq (by simp)
    rw [e3, e4, hG0]
    rfl
  · intro y t
    change eG φ (G (toI ((1 - (t : ℝ)) * (toI (2 * ((1 : I) : ℝ)) : ℝ)), y))
      (toI ((1 - (t : ℝ)) * (toI (2 * ((1 : I) : ℝ) - 1) : ℝ) + t)) = _
    have e1 : toI (2 * ((1 : I) : ℝ)) = 1 := toI_ge1 (by norm_num)
    have e2 : toI (2 * ((1 : I) : ℝ) - 1) = 1 := toI_ge1 (by norm_num)
    rw [e1, e2]
    have e3 : toI ((1 - (t : ℝ)) * ((1 : I) : ℝ)) = σ t :=
      toI_eq (by rw [unitInterval.coe_symm_eq]; simp)
    have e4 : toI ((1 - (t : ℝ)) * ((1 : I) : ℝ) + t) = 1 := toI_ge1 (by simp)
    rw [e3, e4, eG1, loopShiftGen_apply]
    change φ.toFun _ = φ.toFun (α _)
    rw [hα, Fin.cons_zero, Fin.tail_cons]

end

end OMA.X328B

namespace OMA.X328B

open OMA.S_mo_435823 GenLoop

section
variable {X K : PointedSpace} (φ : PointedMap X K)

theorem ex1 (k : ℕ) (a : π_ (k + 1) X.carrier X.pt) :
    a ∈ Set.range ((fiberProj φ).piMap (k + 1)) ↔ connectingMap φ k a = ⟦GenLoop.const⟧ := by
  constructor
  · rintro ⟨e, rfl⟩
    induction e using Quotient.inductionOn
    rename_i e
    exact Quotient.sound (A1 φ k e)
  · intro h
    induction a using Quotient.inductionOn
    rename_i α
    obtain ⟨e, he⟩ := A2 φ k α (Quotient.exact h)
    exact ⟨⟦e⟧, by rw [piMap_mk, he]⟩

theorem ex2' (m : ℕ) (e : π_ m (HomotopyFiber φ).carrier (HomotopyFiber φ).pt) :
    (fiberProj φ).piMap m e = ⟦GenLoop.const⟧ ↔ e ∈ Set.range ((fiberIncl φ).piMap m) := by
  constructor
  · intro h
    induction e using Quotient.inductionOn
    rename_i ε
    obtain ⟨w, hw⟩ := B1 φ m ε (Quotient.exact h)
    exact ⟨⟦w⟧, (Quotient.sound hw).symm⟩
  · rintro ⟨w, rfl⟩
    exact B2 φ m w

theorem ex2 (k : ℕ) (e : π_ (k + 1) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt) :
    (fiberProj φ).piMap (k + 1) e = 1 ↔ e ∈ Set.range ((fiberIncl φ).piMap (k + 1)) := by
  rw [HomotopyGroup.one_def]
  exact ex2' φ (k + 1) e

theorem ex3 (k : ℕ) (w : π_ k (LoopSpacePt K).carrier (LoopSpacePt K).pt) :
    (fiberIncl φ).piMap k w = ⟦GenLoop.const⟧ ↔ w ∈ Set.range (connectingMap φ k) := by
  constructor
  · intro h
    induction w using Quotient.inductionOn
    rename_i ω
    obtain ⟨α, hα⟩ := C1 φ k ω (Quotient.exact h)
    exact ⟨⟦α⟧, (Quotient.sound hα).symm⟩
  · rintro ⟨a, rfl⟩
    exact C2 φ k a

theorem conn_const (k : ℕ) : connectingMap φ k ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ := by
  unfold connectingMap
  rw [piMap_const, loopShift_const]

theorem loop_sub (k : ℕ) (h : Subsingleton (π_ (k + 1) K.carrier K.pt)) :
    Subsingleton (π_ k (LoopSpacePt K).carrier (LoopSpacePt K).pt) :=
  (loopShift_bij K k).2.subsingleton

theorem fib_triv (m : ℕ) (e : π_ m (HomotopyFiber φ).carrier (HomotopyFiber φ).pt)
    (hp : (fiberProj φ).piMap m e = ⟦GenLoop.const⟧)
    (hw : ∀ w, (fiberIncl φ).piMap m w = ⟦GenLoop.const⟧) : e = ⟦GenLoop.const⟧ := by
  obtain ⟨w, rfl⟩ := (ex2' φ m e).1 hp
  exact hw w

end

theorem part2 (n : ℕ) (hn : 2 ≤ n) (X K : PointedSpace) (φ : PointedMap X K)
    (hX : IsConnectedUpTo X (n - 1)) (hK : IsEilenbergMacLane K n)
    (hc : Function.Bijective (connectingMap φ (n - 1))) :
    IsConnectedUpTo (HomotopyFiber φ) n ∧
    (∀ k, n < k → Function.Bijective ((fiberProj φ).piMap k)) ∧
    IsEilenbergMacLane (LoopSpacePt K) (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := rfl
  rw [e1] at hX hc ⊢
  have hL : ∀ k, k + 1 ≠ m + 2 → Subsingleton (π_ k (LoopSpacePt K).carrier (LoopSpacePt K).pt) :=
    fun k hk => loop_sub k (hK (k + 1) hk)
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    refine ⟨fun e1 e2 => ?_⟩
    suffices h : ∀ e, e = (⟦GenLoop.const⟧ : π_ k (HomotopyFiber φ).carrier (HomotopyFiber φ).pt) by
      rw [h e1, h e2]
    intro e
    obtain rfl | rfl | hk' : k = m + 1 ∨ k = m + 2 ∨ k ≤ m := by omega
    · refine fib_triv φ _ e ((hX (m + 1) le_rfl).elim _ _) fun w => ?_
      obtain ⟨a, rfl⟩ := hc.2 w
      exact C2 φ _ a
    · refine fib_triv φ _ e ?_ fun w => ?_
      · apply hc.1
        rw [conn_const]
        exact (ex1 φ (m + 1) _).1 ⟨e, rfl⟩
      · rw [(hL (m + 2) (by omega)).elim w ⟦GenLoop.const⟧, piMap_const]
    · refine fib_triv φ _ e ((hX k (by omega)).elim _ _) fun w => ?_
      rw [(hL k (by omega)).elim w ⟦GenLoop.const⟧, piMap_const]
  · intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    constructor
    · let F : π_ (j + 1) (HomotopyFiber φ).carrier (HomotopyFiber φ).pt →*
          π_ (j + 1) X.carrier X.pt :=
        MonoidHom.mk' ((fiberProj φ).piMap (j + 1)) (piMap_mul (fiberProj φ) j)
      change Function.Injective F
      rw [injective_iff_map_eq_one]
      intro e he
      obtain ⟨w, rfl⟩ := (ex2 φ j e).1 he
      rw [(hL (j + 1) (by omega)).elim w ⟦GenLoop.const⟧, piMap_const, HomotopyGroup.one_def]
    · intro a
      have := (hL j (by omega)).elim (connectingMap φ j a) ⟦GenLoop.const⟧
      exact (ex1 φ j a).2 this
  · intro k hk
    exact hL k (by omega)

theorem pm_ext {X Y : PointedSpace} (a b : PointedMap X Y) (h : a.toFun = b.toFun) : a = b := by
  cases a; cases b; cases h; rfl

end OMA.X328B

open OMA.S_mo_435823 OMA.X328B in
theorem OMA.solution : type_of% @OMA.S_mo_435823.main := by
  refine ⟨fun X Y f k => ⟨piMap_one f k, piMap_mul f k⟩,
    fun K k => ⟨loopShift_bij K k, loopShift_one K k, loopShift_mul K k⟩,
    fun X K φ k => ⟨ex1 φ k, ex2 φ k, ex3 φ k⟩, part2, ?_⟩
  intro n hn X Y K_X K_Y φ_X φ_Y f g H hX hKX hcX hY hKY hcY
  have P2X := part2 n hn X K_X φ_X hX hKX hcX
  have P2Y := part2 n hn Y K_Y φ_Y hY hKY hcY
  have hcomm : (fiberProj φ_Y).comp (fiberLift φ_X φ_Y f g H) = f.comp (fiberProj φ_X) := by
    apply pm_ext
    ext p
    rfl
  refine ⟨hcomm, fun HD => ?_⟩
  refine ⟨Equiv.ofBijective _ (P2X.2.1 (n + 1) (by omega)),
    Equiv.ofBijective _ (P2Y.2.1 (n + 1) (by omega)),
    Equiv.ofBijective _ (HD.hurewicz_bijective _ P2X.1),
    Equiv.ofBijective _ (HD.hurewicz_bijective _ P2Y.1),
    fun e => rfl, fun e => rfl, fun e => rfl, fun e => rfl, fun a => ?_⟩
  set e := (Equiv.ofBijective _ (P2X.2.1 (n + 1) (by omega))).symm a with he
  have hea : (fiberProj φ_X).piMap (n + 1) e = a :=
    Equiv.ofBijective_apply_symm_apply _ (P2X.2.1 (n + 1) (by omega)) a
  change (fiberProj φ_Y).piMap (n + 1) ((Equiv.ofBijective (HD.hurewicz (HomotopyFiber φ_Y))
    (HD.hurewicz_bijective _ P2Y.1)).symm
      (HD.HMap (fiberLift φ_X φ_Y f g H) (HD.hurewicz _ e))) = _
  rw [HD.hurewicz_natural, Equiv.ofBijective_symm_apply_apply, ← piMap_comp, hcomm,
    piMap_comp, hea]
