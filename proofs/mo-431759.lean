import OMAStatements.S_mo_431759

open OMA.S_mo_431759

namespace Mo431759Proof

local instance : DecidableEq F2Ring.Carrier := inferInstanceAs (DecidableEq (Fin 2))
local instance : DecidableEq F4Ring.Carrier := inferInstanceAs (DecidableEq (Fin 4))

/-! ## Section 1: Basic CommRingK and ringSum Helpers -/

private theorem mul_zero (k : CommRingK) (a : k.Carrier) : k.mul a k.zero = k.zero := by
  have h1 : k.add (k.mul a k.zero) (k.mul a k.zero) = k.mul a k.zero := by
    rw [← k.mul_add, k.zero_add]
  have h2 := congrArg (fun t => k.add (k.neg (k.mul a k.zero)) t) h1
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
  exact h2

private theorem zero_mul (k : CommRingK) (a : k.Carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, mul_zero]

private theorem add_mul (k : CommRingK) (a b c : k.Carrier) :
    k.mul (k.add a b) c = k.add (k.mul a c) (k.mul b c) := by
  rw [k.mul_comm, k.mul_add, k.mul_comm c a, k.mul_comm c b]

private theorem add_right_neg (k : CommRingK) (a : k.Carrier) : k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

private theorem neg_mul (k : CommRingK) (a b : k.Carrier) : k.mul (k.neg a) b = k.neg (k.mul a b) := by
  have h : k.add (k.mul (k.neg a) b) (k.mul a b) = k.zero := by
    rw [← add_mul, k.add_left_neg, zero_mul]
  have h2 := congrArg (fun t => k.add t (k.neg (k.mul a b))) h
  rw [k.add_assoc, add_right_neg, k.add_zero, k.zero_add] at h2
  exact h2

private theorem mul_neg (k : CommRingK) (a b : k.Carrier) : k.mul a (k.neg b) = k.neg (k.mul a b) := by
  rw [k.mul_comm, neg_mul, k.mul_comm]

private theorem neg_neg (k : CommRingK) (a : k.Carrier) : k.neg (k.neg a) = a := by
  have h : k.add (k.neg (k.neg a)) (k.add (k.neg a) a) = k.neg (k.neg a) := by
    rw [k.add_left_neg, k.add_zero]
  rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h
  exact h.symm

private theorem ringSum_congr (k : CommRingK) {n : Nat} (f g : Fin n → k.Carrier)
    (h : ∀ i, f i = g i) : ringSum k f = ringSum k g := by
  congr; funext i; exact h i

private theorem ringSum_zero (k : CommRingK) {n : Nat} :
    ringSum k (fun _ : Fin n => k.zero) = k.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change k.add (ringSum k (fun _ : Fin n => k.zero)) k.zero = k.zero
    rw [ih, k.add_zero]

private theorem ringSum_add (k : CommRingK) {n : Nat} (f g : Fin n → k.Carrier) :
    ringSum k (fun i => k.add (f i) (g i)) = k.add (ringSum k f) (ringSum k g) := by
  induction n with
  | zero => exact (k.zero_add k.zero).symm
  | succ n ih =>
    change k.add (ringSum k (fun i : Fin n => k.add (f ⟨i.1, _⟩) (g ⟨i.1, _⟩)))
      (k.add (f ⟨n, _⟩) (g ⟨n, _⟩)) =
      k.add (k.add (ringSum k (fun i : Fin n => f ⟨i.1, _⟩)) (f ⟨n, _⟩))
        (k.add (ringSum k (fun i : Fin n => g ⟨i.1, _⟩)) (g ⟨n, _⟩))
    rw [ih, k.add_assoc, k.add_assoc, ← k.add_assoc (ringSum k (fun i : Fin n => g ⟨i.1, _⟩)),
      k.add_comm (ringSum k (fun i : Fin n => g ⟨i.1, _⟩)), k.add_assoc]

private theorem ringSum_neg (k : CommRingK) {n : Nat} (f : Fin n → k.Carrier) :
    ringSum k (fun i => k.neg (f i)) = k.neg (ringSum k f) := by
  have h : k.add (ringSum k (fun i => k.neg (f i))) (ringSum k f) = k.zero := by
    rw [← ringSum_add]
    have h0 : (fun i => k.add (k.neg (f i)) (f i)) = fun _ => k.zero := funext (fun i => k.add_left_neg (f i))
    rw [h0, ringSum_zero]
  have h2 := congrArg (fun t => k.add t (k.neg (ringSum k f))) h
  rw [k.add_assoc, add_right_neg, k.add_zero, k.zero_add] at h2
  exact h2

private theorem ringSum_swap (k : CommRingK) {m n : Nat} (f : Fin m → Fin n → k.Carrier) :
    ringSum k (fun i => ringSum k (fun j => f i j)) =
      ringSum k (fun j => ringSum k (fun i => f i j)) := by
  induction m with
  | zero => exact (ringSum_zero k).symm
  | succ m ih =>
    change k.add (ringSum k (fun i : Fin m => ringSum k (fun j => f ⟨i.1, _⟩ j)))
      (ringSum k (fun j => f ⟨m, _⟩ j)) =
      ringSum k (fun j => k.add (ringSum k (fun i : Fin m => f ⟨i.1, _⟩ j)) (f ⟨m, _⟩ j))
    rw [ih, ringSum_add]

private theorem ringSum_map {k : CommRingK} (B : CommAlg k) {n : Nat} (f : Fin n → k.Carrier) :
    B.structMap (ringSum k f) = ringSum B.ring (fun i => B.structMap (f i)) := by
  induction n with
  | zero => exact B.map_zero
  | succ n ih =>
    change B.structMap (k.add (ringSum k (fun i : Fin n => f ⟨i.1, _⟩)) (f ⟨n, _⟩)) =
      B.ring.add (ringSum B.ring (fun i : Fin n => B.structMap (f ⟨i.1, _⟩))) (B.structMap (f ⟨n, _⟩))
    rw [B.map_add, ih]

/-! ## Section 2: Part 1 — Linear Duality of Finite Commutative Hopf Algebras -/

private theorem part1 (k : CommRingK) (n : Nat) (H : FinHopfData k n) (hH : IsCommHopf k H) :
    IsCommHopf k (dualHopf H) ∧
    dualHopf (dualHopf H) = H ∧
    ∀ (B : CommAlg k) (φ ψ : Fin n → B.ring.Carrier),
      (IsHopfAlgHom (dualHopf H) B φ ↔ IsGroupLike H B φ) ∧
      hopfConvMul (dualHopf H) B φ ψ = hopfAlgMul H B φ ψ := by
  refine ⟨?_, rfl, ?_⟩
  · constructor
    · intro a b c r
      have h := hH.comul_coassoc r a b c
      calc ringSum k (fun s => k.mul (H.comul s a b) (H.comul r s c))
          = ringSum k (fun s => k.mul (H.comul r s c) (H.comul s a b)) :=
            ringSum_congr k _ _ (fun s => k.mul_comm _ _)
        _ = ringSum k (fun s => k.mul (H.comul r a s) (H.comul s b c)) := h
    · intro a b r; exact hH.comul_cocomm r a b
    · intro a r
      calc ringSum k (fun s => k.mul (H.counit s) (H.comul r s a))
          = ringSum k (fun s => k.mul (H.comul r s a) (H.counit s)) :=
            ringSum_congr k _ _ (fun s => k.mul_comm _ _)
        _ = if r = a then k.one else k.zero := hH.counit_left r a
        _ = if a = r then k.one else k.zero := by
            by_cases h : a = r
            · subst h; simp
            · have h' : r ≠ a := fun e => h e.symm; simp [h, h']
    · intro r a b c
      have h := hH.mul_assoc a b c r
      calc ringSum k (fun s => k.mul (H.mul s c r) (H.mul a b s))
          = ringSum k (fun s => k.mul (H.mul a b s) (H.mul s c r)) :=
            ringSum_congr k _ _ (fun s => k.mul_comm _ _)
        _ = ringSum k (fun s => k.mul (H.mul a s r) (H.mul b c s)) := h
    · intro r a b; exact hH.mul_comm a b r
    · intro r a
      calc ringSum k (fun s => k.mul (H.mul s a r) (H.unit s))
          = ringSum k (fun s => k.mul (H.unit s) (H.mul s a r)) :=
            ringSum_congr k _ _ (fun s => k.mul_comm _ _)
        _ = if a = r then k.one else k.zero := hH.unit_left a r
        _ = if r = a then k.one else k.zero := by
            by_cases h : r = a
            · subst h; simp
            · have h' : a ≠ r := fun e => h e.symm; simp [h, h']
    · intro a b p q
      have h := hH.bialg_mul p q a b
      calc ringSum k (fun r => k.mul (H.comul r a b) (H.mul p q r))
          = ringSum k (fun r => k.mul (H.mul p q r) (H.comul r a b)) :=
            ringSum_congr k _ _ (fun r => k.mul_comm _ _)
        _ = ringSum k (fun a1 => ringSum k (fun a2 => ringSum k (fun b1 => ringSum k (fun b2 =>
              k.mul (k.mul (H.comul p a1 a2) (H.comul q b1 b2))
                (k.mul (H.mul a1 b1 a) (H.mul a2 b2 b)))))) := h
        _ = ringSum k (fun a1 => ringSum k (fun b1 => ringSum k (fun a2 => ringSum k (fun b2 =>
              k.mul (k.mul (H.mul a1 b1 a) (H.mul a2 b2 b))
                (k.mul (H.comul p a1 a2) (H.comul q b1 b2)))))) := by
            apply ringSum_congr; intro a1
            rw [ringSum_swap]
            apply ringSum_congr; intro b1
            apply ringSum_congr; intro a2
            apply ringSum_congr; intro b2
            exact k.mul_comm _ _
    · intro p q
      calc ringSum k (fun r => k.mul (H.counit r) (H.mul p q r))
          = ringSum k (fun r => k.mul (H.mul p q r) (H.counit r)) :=
            ringSum_congr k _ _ (fun r => k.mul_comm _ _)
        _ = k.mul (H.counit p) (H.counit q) := hH.bialg_counit_mul p q
    · intro a b
      calc ringSum k (fun r => k.mul (H.comul r a b) (H.unit r))
          = ringSum k (fun r => k.mul (H.unit r) (H.comul r a b)) :=
            ringSum_congr k _ _ (fun r => k.mul_comm _ _)
        _ = k.mul (H.unit a) (H.unit b) := hH.bialg_unit a b
    · calc ringSum k (fun r => k.mul (H.counit r) (H.unit r))
          = ringSum k (fun r => k.mul (H.unit r) (H.counit r)) :=
            ringSum_congr k _ _ (fun r => k.mul_comm _ _)
        _ = k.one := hH.bialg_counit_unit
    · intro r t
      have h := hH.antipode_left t r
      calc ringSum k (fun a => ringSum k (fun b => ringSum k (fun s =>
            k.mul (H.mul a b r) (k.mul (H.antipode s a) (H.comul t s b)))))
          = ringSum k (fun b => ringSum k (fun s => ringSum k (fun a =>
              k.mul (H.comul t s b) (k.mul (H.antipode s a) (H.mul a b r))))) := by
            rw [ringSum_swap]
            apply ringSum_congr; intro b
            rw [ringSum_swap]
            apply ringSum_congr; intro s
            apply ringSum_congr; intro a
            rw [k.mul_comm (H.antipode s a) (H.comul t s b), ← k.mul_assoc,
              k.mul_comm (H.mul a b r) (H.comul t s b), k.mul_assoc,
              k.mul_comm (H.mul a b r) (H.antipode s a)]
        _ = ringSum k (fun s => ringSum k (fun b => ringSum k (fun a =>
              k.mul (H.comul t s b) (k.mul (H.antipode s a) (H.mul a b r))))) := ringSum_swap k _
        _ = k.mul (H.counit t) (H.unit r) := hH.antipode_left t r
        _ = k.mul (H.unit r) (H.counit t) := k.mul_comm _ _
  · intro B φ ψ
    constructor
    · constructor
      · rintro ⟨hmul, hunit⟩
        exact ⟨fun i j => (hmul i j).symm, hunit⟩
      · rintro ⟨hcomul, hcounit⟩
        exact ⟨fun i j => (hcomul i j).symm, hcounit⟩
    · rfl

/-! ## Section 3: Part 2 — Multiplicative Formal Group Coincidence -/

private theorem part2 (k : CommRingK) (n : Nat) (H : FinHopfData k n) (B : CommAlg k)
    (hH : IsCommHopf k H) :
    (∀ x : Fin n → B.ring.Carrier,
      IsMultFormalPoint H B x →
      IsGroupLike H B (fun r => B.ring.add (hopfAlgUnit H B r) (x r))) ∧
    (∀ g : Fin n → B.ring.Carrier,
      IsGroupLike H B g →
      IsMultFormalPoint H B (fun r => B.ring.add (g r) (B.ring.neg (hopfAlgUnit H B r)))) := by
  have hunit_gl : ∀ i j,
      ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (hopfAlgUnit H B r)) =
        B.ring.mul (hopfAlgUnit H B i) (hopfAlgUnit H B j) := by
    intro i j
    have h := congrArg B.structMap (hH.bialg_unit i j)
    rw [ringSum_map, B.map_mul] at h
    dsimp only [hopfAlgUnit]
    rw [← h]
    apply ringSum_congr; intro r
    rw [B.map_mul, B.ring.mul_comm]
  have hunit_eps :
      ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (hopfAlgUnit H B r)) = B.ring.one := by
    have h := congrArg B.structMap hH.bialg_counit_unit
    rw [ringSum_map, B.map_one] at h
    rw [← h]
    apply ringSum_congr; intro r
    rw [B.map_mul, B.ring.mul_comm]; rfl
  constructor
  · intro x ⟨hΔ, hε⟩
    constructor
    · intro i j
      have hsplit : ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j))
            (B.ring.add (hopfAlgUnit H B r) (x r))) =
          B.ring.add (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (hopfAlgUnit H B r)))
            (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (x r))) := by
        rw [← ringSum_add]
        apply ringSum_congr; intro r; exact B.ring.mul_add _ _ _
      rw [hsplit, hunit_gl i j, hΔ i j]
      dsimp only [hopfAlgUnit]
      rw [B.ring.mul_add, add_mul, add_mul, B.ring.add_assoc, B.ring.add_assoc]
    · have hsplit : ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r))
            (B.ring.add (hopfAlgUnit H B r) (x r))) =
          B.ring.add (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (hopfAlgUnit H B r)))
            (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (x r))) := by
        rw [← ringSum_add]
        apply ringSum_congr; intro r; exact B.ring.mul_add _ _ _
      rw [hsplit, hunit_eps, hε, B.ring.add_zero]
  · intro g ⟨hΔ, hε⟩
    constructor
    · intro i j
      have hsplit : ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j))
            (B.ring.add (g r) (B.ring.neg (hopfAlgUnit H B r)))) =
          B.ring.add (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (g r)))
            (B.ring.neg (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (hopfAlgUnit H B r)))) := by
        rw [← ringSum_neg, ← ringSum_add]
        apply ringSum_congr; intro r
        rw [B.ring.mul_add, mul_neg]
      rw [hsplit, hΔ i j, hunit_gl i j]
      dsimp only [hopfAlgUnit]
      -- Expand RHS: (g_i - u_i)*u_j + u_i*(g_j - u_j) + (g_i - u_i)*(g_j - u_j) = g_i*g_j - u_i*u_j
      let gi := g i; let gj := g j; let ui := B.structMap (H.unit i); let uj := B.structMap (H.unit j)
      change B.ring.add (B.ring.mul gi gj) (B.ring.neg (B.ring.mul ui uj)) =
        B.ring.add
          (B.ring.add (B.ring.mul (B.ring.add gi (B.ring.neg ui)) uj)
            (B.ring.mul ui (B.ring.add gj (B.ring.neg uj))))
          (B.ring.mul (B.ring.add gi (B.ring.neg ui)) (B.ring.add gj (B.ring.neg uj)))
      -- Simplify: (gi - ui)*uj + (gi - ui)*(gj - uj) = (gi - ui)*gj
      have h1 : B.ring.add (B.ring.mul (B.ring.add gi (B.ring.neg ui)) uj)
          (B.ring.mul (B.ring.add gi (B.ring.neg ui)) (B.ring.add gj (B.ring.neg uj))) =
          B.ring.mul (B.ring.add gi (B.ring.neg ui)) gj := by
        rw [← B.ring.mul_add, B.ring.add_comm uj, B.ring.add_assoc, B.ring.add_left_neg, B.ring.add_zero]
      rw [B.ring.add_assoc, B.ring.add_comm (B.ring.mul ui (B.ring.add gj (B.ring.neg uj))),
        ← B.ring.add_assoc, h1, add_mul, B.ring.mul_add, neg_mul, mul_neg]
      rw [B.ring.add_assoc, ← B.ring.add_assoc (B.ring.neg (B.ring.mul ui gj)),
        B.ring.add_left_neg, B.ring.zero_add]
    · have hsplit : ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r))
            (B.ring.add (g r) (B.ring.neg (hopfAlgUnit H B r)))) =
          B.ring.add (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (g r)))
            (B.ring.neg (ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (hopfAlgUnit H B r)))) := by
        rw [← ringSum_neg, ← ringSum_add]
        apply ringSum_congr; intro r
        rw [B.ring.mul_add, mul_neg]
      rw [hsplit, hε, hunit_eps, add_right_neg]

/-! ## Section 4: Part 3 — Concrete Height-1 Coincidence over `𝔽_2` -/

private theorem part3 :
    IsCommHopf F2Ring funF2Hopf ∧
    IsCommHopf F2Ring f2TruncPolyHopf ∧
    Nonempty (HopfIso F2Ring (dualHopf funF2Hopf) f2TruncPolyHopf) := by
  refine ⟨by constructor <;> decide, by constructor <;> decide, ⟨{
    mat := fun i j => if i.val = 0 then (if j.val = 0 then F2Ring.one else F2Ring.zero) else F2Ring.one
    invMat := fun i j => if i.val = 0 then (if j.val = 0 then F2Ring.one else F2Ring.zero) else F2Ring.one
    left_inv := by decide
    right_inv := by decide
    map_mul := by decide
    map_unit := by decide
    map_comul := by decide
    map_counit := by decide
    map_antipode := by decide
  }⟩⟩

/-! ## Section 5: Part 4 — Concrete Height-2 Lubin–Tate Case over `𝔽_4` -/

private theorem ringSum4 (k : CommRingK) (f : Fin 4 → k.Carrier) :
    ringSum k f = k.add (k.add (k.add (k.add k.zero (f ⟨0, by decide⟩)) (f ⟨1, by decide⟩))
      (f ⟨2, by decide⟩)) (f ⟨3, by decide⟩) := rfl

private theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) (i : Fin 4) : P i := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => omega

private theorem hopfAlgMul_funF4 (B : CommAlg F4Ring) (x y : Fin 4 → B.ring.Carrier) (r : Fin 4) :
    hopfAlgMul funF4Hopf B x y r = B.ring.mul (x r) (y r) := by
  unfold hopfAlgMul
  rw [ringSum4]
  rcases r with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 =>
    simp [ringSum4, funF4Hopf, B.map_zero, B.map_one, zero_mul, B.ring.one_mul,
      B.ring.zero_add, B.ring.add_zero]
  | _ + 4 => omega

private theorem hopfAlgPow_funF4_4 (B : CommAlg F4Ring) (x : Fin 4 → B.ring.Carrier) (r : Fin 4) :
    hopfAlgPow funF4Hopf B x 4 r =
      B.ring.mul (B.ring.mul (B.ring.mul (x r) (x r)) (x r)) (x r) := by
  change hopfAlgMul funF4Hopf B (hopfAlgPow funF4Hopf B x 3) x r = _
  rw [hopfAlgMul_funF4]
  change B.ring.mul (hopfAlgMul funF4Hopf B (hopfAlgPow funF4Hopf B x 2) x r) (x r) = _
  rw [hopfAlgMul_funF4]
  change B.ring.mul (B.ring.mul (hopfAlgMul funF4Hopf B (hopfAlgPow funF4Hopf B x 1) x r) (x r)) (x r) = _
  rw [hopfAlgMul_funF4]
  change B.ring.mul (B.ring.mul (B.ring.mul (hopfAlgMul funF4Hopf B (hopfAlgUnit funF4Hopf B) x r) (x r)) (x r)) (x r) = _
  rw [hopfAlgMul_funF4]
  change B.ring.mul (B.ring.mul (B.ring.mul (B.ring.mul (B.structMap F4Ring.one) (x r)) (x r)) (x r)) (x r) = _
  rw [B.map_one, B.ring.one_mul]

private theorem f4_bijection (B : CommAlg F4Ring) :
    ∃ (toAlg : { x : Fin 4 → B.ring.Carrier // IsFaltingsF4DualPoint B x } →
               { φ : Fin 4 → B.ring.Carrier // IsHopfAlgHom f4TruncPolyHopf B φ })
      (ofAlg : { φ : Fin 4 → B.ring.Carrier // IsHopfAlgHom f4TruncPolyHopf B φ } →
               { x : Fin 4 → B.ring.Carrier // IsFaltingsF4DualPoint B x }),
      (∀ x, ofAlg (toAlg x) = x) ∧ (∀ φ, toAlg (ofAlg φ) = φ) := by
  let toAlgFun : (Fin 4 → B.ring.Carrier) → (Fin 4 → B.ring.Carrier) := fun x i =>
    let t := x ⟨1, by decide⟩
    match i.val with
    | 0 => B.ring.one
    | 1 => t
    | 2 => B.ring.mul t t
    | _ => B.ring.mul (B.ring.mul t t) t
  let ofAlgFun : (Fin 4 → B.ring.Carrier) → (Fin 4 → B.ring.Carrier) := fun φ a =>
    B.ring.mul (B.structMap a) (φ ⟨1, by decide⟩)
  refine ⟨fun ⟨x, hx⟩ => ⟨toAlgFun x, ?_⟩, fun ⟨φ, hφ⟩ => ⟨ofAlgFun φ, ?_⟩, ?_, ?_⟩
  · -- IsHopfAlgHom f4TruncPolyHopf B (toAlgFun x)
    rcases hx with ⟨_, _, _, hpow4⟩
    have ht4 : B.ring.mul (B.ring.mul (B.ring.mul (x ⟨1, by decide⟩) (x ⟨1, by decide⟩))
        (x ⟨1, by decide⟩)) (x ⟨1, by decide⟩) = B.ring.zero := by
      rw [← hopfAlgPow_funF4_4 B x ⟨1, by decide⟩, hpow4]
    constructor
    · intro i j
      let t := x ⟨1, by decide⟩
      have hpow_add : ∀ a b : Nat,
          (match a + b with
            | 0 => B.ring.one | 1 => t | 2 => B.ring.mul t t
            | 3 => B.ring.mul (B.ring.mul t t) t | _ => B.ring.zero) =
          B.ring.mul
            (match a with | 0 => B.ring.one | 1 => t | 2 => B.ring.mul t t | 3 => B.ring.mul (B.ring.mul t t) t | _ => B.ring.zero)
            (match b with | 0 => B.ring.one | 1 => t | 2 => B.ring.mul t t | 3 => B.ring.mul (B.ring.mul t t) t | _ => B.ring.zero) := by
        intro a b
        match a, b with
        | 0, _ => rw [Nat.zero_add]; exact (B.ring.one_mul _).symm
        | _ + 1, 0 => exact (B.ring.mul_one _).symm
        | 1, 1 | 2, 1 => rfl
        | 1, 2 => exact (B.ring.mul_comm t (B.ring.mul t t)).symm
        | 3, 1 => exact ht4.symm
        | 2, 2 => exact (by rw [← B.ring.mul_assoc]; exact ht4 : B.ring.mul (B.ring.mul t t) (B.ring.mul t t) = B.ring.zero).symm
        | 1, 3 => exact (by rw [B.ring.mul_comm]; exact ht4 : B.ring.mul t (B.ring.mul (B.ring.mul t t) t) = B.ring.zero).symm
        | 3, 2 => exact (by rw [← B.ring.mul_assoc, ht4, zero_mul] : B.ring.mul (B.ring.mul (B.ring.mul t t) t) (B.ring.mul t t) = B.ring.zero).symm
        | 2, 3 => exact (by rw [B.ring.mul_comm, ← B.ring.mul_assoc, ht4, zero_mul] : B.ring.mul (B.ring.mul t t) (B.ring.mul (B.ring.mul t t) t) = B.ring.zero).symm
        | 3, 3 => exact (by rw [← B.ring.mul_assoc, ← B.ring.mul_assoc, ht4, zero_mul, zero_mul] : B.ring.mul (B.ring.mul (B.ring.mul t t) t) (B.ring.mul (B.ring.mul t t) t) = B.ring.zero).symm
        | a' + 4, b' + 1 =>
          have hsum : a' + 4 + (b' + 1) = (a' + b' + 1) + 4 := by omega
          rw [hsum]; exact (zero_mul B.ring _).symm
        | a' + 1, b' + 4 =>
          have hsum : a' + 1 + (b' + 4) = (a' + b' + 1) + 4 := by omega
          rw [hsum]; exact (mul_zero B.ring _).symm
      have hto : ∀ k : Fin 4, toAlgFun x k =
          match k.val with
          | 0 => B.ring.one | 1 => t | 2 => B.ring.mul t t
          | 3 => B.ring.mul (B.ring.mul t t) t | _ => B.ring.zero := by
        intro k; rcases k with ⟨vk, hvk⟩
        match vk with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
      rw [hto i, hto j, ← hpow_add i.val j.val, ringSum4]
      dsimp only [f4TruncPolyHopf]
      have hterm : ∀ (r : Fin 4),
          B.ring.mul (B.structMap (if i.val + j.val = r.val then F4Ring.one else F4Ring.zero)) (toAlgFun x r) =
            if i.val + j.val = r.val then toAlgFun x r else B.ring.zero := by
        intro r
        by_cases h : i.val + j.val = r.val
        · rw [if_pos h, if_pos h, B.map_one, B.ring.one_mul]
        · rw [if_neg h, if_neg h, B.map_zero, zero_mul]
      rw [hterm ⟨0, by decide⟩, hterm ⟨1, by decide⟩, hterm ⟨2, by decide⟩, hterm ⟨3, by decide⟩]
      match i.val + j.val with
      | 0 | 1 | 2 | 3 => simp [toAlgFun, B.ring.zero_add, B.ring.add_zero]; try rfl
      | _ + 4 => simp [B.ring.zero_add]
    · rw [ringSum4]
      simp [toAlgFun, f4TruncPolyHopf, B.map_zero, B.map_one, zero_mul, B.ring.one_mul,
        B.ring.zero_add, B.ring.add_zero]
  · -- IsFaltingsF4DualPoint B (ofAlgFun φ)
    rcases hφ with ⟨hmul, hunit⟩
    have hφ0 : φ ⟨0, by decide⟩ = B.ring.one := by
      rw [ringSum4] at hunit
      simp [f4TruncPolyHopf, B.map_zero, B.map_one, zero_mul, B.ring.one_mul,
        B.ring.zero_add, B.ring.add_zero] at hunit
      exact hunit
    have hφ2 : φ ⟨2, by decide⟩ = B.ring.mul (φ ⟨1, by decide⟩) (φ ⟨1, by decide⟩) := by
      have h := hmul ⟨1, by decide⟩ ⟨1, by decide⟩
      rw [ringSum4] at h
      simp [f4TruncPolyHopf, B.map_zero, B.map_one, zero_mul, B.ring.one_mul, B.ring.zero_add] at h
      change B.ring.mul (φ ⟨1, by decide⟩) (φ ⟨1, by decide⟩) =
        B.ring.add (φ ⟨2, by decide⟩) (B.ring.mul (B.structMap F4Ring.zero) (φ ⟨3, by decide⟩)) at h
      rw [B.map_zero, zero_mul, B.ring.add_zero] at h
      exact h.symm
    have hφ3 : φ ⟨3, by decide⟩ = B.ring.mul (B.ring.mul (φ ⟨1, by decide⟩) (φ ⟨1, by decide⟩)) (φ ⟨1, by decide⟩) := by
      have h := hmul ⟨2, by decide⟩ ⟨1, by decide⟩
      rw [ringSum4] at h
      simp [f4TruncPolyHopf, B.map_zero, zero_mul, B.ring.zero_add] at h
      change B.ring.mul (φ ⟨2, by decide⟩) (φ ⟨1, by decide⟩) =
        B.ring.mul (B.structMap F4Ring.one) (φ ⟨3, by decide⟩) at h
      rw [B.map_one, B.ring.one_mul, hφ2] at h; exact h.symm
    have ht4 : B.ring.mul (B.ring.mul (B.ring.mul (φ ⟨1, by decide⟩) (φ ⟨1, by decide⟩))
        (φ ⟨1, by decide⟩)) (φ ⟨1, by decide⟩) = B.ring.zero := by
      have h := hmul ⟨3, by decide⟩ ⟨1, by decide⟩
      rw [ringSum4] at h
      simp [f4TruncPolyHopf, B.map_zero, zero_mul, B.ring.zero_add, B.ring.add_zero] at h
      change B.ring.mul (φ ⟨3, by decide⟩) (φ ⟨1, by decide⟩) =
        B.ring.mul (B.structMap F4Ring.zero) (φ ⟨2, by decide⟩) at h
      rw [B.map_zero, zero_mul, hφ3] at h; exact h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ringSum4]
      simp [ofAlgFun, funF4Hopf, B.map_zero, B.map_one, zero_mul, B.ring.one_mul,
        B.ring.zero_add, B.ring.add_zero]
      have h0 : B.structMap (0 : Fin 4) = B.ring.zero := B.map_zero
      rw [h0, zero_mul]
    · intro i j
      have hpick : ∀ (a : Fin 4) (f : Fin 4 → B.ring.Carrier),
          ringSum B.ring (fun r => B.ring.mul (B.structMap (if a = r then F4Ring.one else F4Ring.zero)) (f r)) = f a := by
        intro a f
        rw [ringSum4]
        rcases a with ⟨va, hva⟩
        match va with
        | 0 | 1 | 2 | 3 =>
          simp [B.map_zero, B.map_one, zero_mul, B.ring.one_mul, B.ring.zero_add, B.ring.add_zero]
        | _ + 4 => omega
      dsimp only [funF4Hopf]
      rw [hpick (f4Add i j) (ofAlgFun φ)]
      dsimp only [ofAlgFun]
      have hadd : B.structMap (f4Add i j) = B.ring.add (B.structMap i) (B.structMap j) := B.map_add i j
      rw [hadd, add_mul, B.map_one, B.ring.mul_one, B.ring.one_mul]
    · intro c a
      dsimp only [ofAlgFun]
      have hm : B.structMap (f4Mul c a) = B.ring.mul (B.structMap c) (B.structMap a) := B.map_mul c a
      rw [hm, B.ring.mul_assoc]
    · funext a
      rw [hopfAlgPow_funF4_4]
      dsimp only [ofAlgFun]
      let ba := B.structMap a; let t := φ ⟨1, by decide⟩
      change B.ring.mul (B.ring.mul (B.ring.mul (B.ring.mul ba t) (B.ring.mul ba t))
        (B.ring.mul ba t)) (B.ring.mul ba t) = B.ring.zero
      have hrearr : B.ring.mul (B.ring.mul (B.ring.mul (B.ring.mul ba t) (B.ring.mul ba t))
          (B.ring.mul ba t)) (B.ring.mul ba t) =
          B.ring.mul (B.ring.mul (B.ring.mul (B.ring.mul ba ba) ba) ba)
            (B.ring.mul (B.ring.mul (B.ring.mul t t) t) t) := by
        have h2 : ∀ u v : B.ring.Carrier, B.ring.mul (B.ring.mul u v) (B.ring.mul u v) =
            B.ring.mul (B.ring.mul u u) (B.ring.mul v v) := by
          intro u v
          rw [B.ring.mul_assoc u v, ← B.ring.mul_assoc v u, B.ring.mul_comm v u,
            B.ring.mul_assoc u v, ← B.ring.mul_assoc u u]
        rw [B.ring.mul_assoc (B.ring.mul (B.ring.mul ba t) (B.ring.mul ba t)),
          h2 ba t, h2 (B.ring.mul ba ba) (B.ring.mul t t),
          ← B.ring.mul_assoc (B.ring.mul ba ba) ba ba,
          ← B.ring.mul_assoc (B.ring.mul t t) t t]
      rw [hrearr, ht4, mul_zero]
  · -- ofAlg (toAlg x) = x
    rintro ⟨x, _, _, hact, _⟩
    apply Subtype.ext; funext a
    change B.ring.mul (B.structMap a) (x ⟨1, by decide⟩) = x a
    have h1 : f4Mul a ⟨1, by decide⟩ = a := F4Ring.mul_one a
    rw [← hact a ⟨1, by decide⟩, h1]
  · -- toAlg (ofAlg φ) = φ
    rintro ⟨φ, hmul, hunit⟩
    have hφ0 : φ ⟨0, by decide⟩ = B.ring.one := by
      rw [ringSum4] at hunit
      simp [f4TruncPolyHopf, B.map_zero, B.map_one, zero_mul, B.ring.one_mul,
        B.ring.zero_add, B.ring.add_zero] at hunit
      exact hunit
    have hφ2 : φ ⟨2, by decide⟩ = B.ring.mul (φ ⟨1, by decide⟩) (φ ⟨1, by decide⟩) := by
      have h := hmul ⟨1, by decide⟩ ⟨1, by decide⟩
      rw [ringSum4] at h
      simp [f4TruncPolyHopf, B.map_zero, B.map_one, zero_mul, B.ring.one_mul, B.ring.zero_add] at h
      change B.ring.mul (φ ⟨1, by decide⟩) (φ ⟨1, by decide⟩) =
        B.ring.add (φ ⟨2, by decide⟩) (B.ring.mul (B.structMap F4Ring.zero) (φ ⟨3, by decide⟩)) at h
      rw [B.map_zero, zero_mul, B.ring.add_zero] at h
      exact h.symm
    have hφ3 : φ ⟨3, by decide⟩ = B.ring.mul (B.ring.mul (φ ⟨1, by decide⟩) (φ ⟨1, by decide⟩)) (φ ⟨1, by decide⟩) := by
      have h := hmul ⟨2, by decide⟩ ⟨1, by decide⟩
      rw [ringSum4] at h
      simp [f4TruncPolyHopf, B.map_zero, zero_mul, B.ring.zero_add] at h
      change B.ring.mul (φ ⟨2, by decide⟩) (φ ⟨1, by decide⟩) =
        B.ring.mul (B.structMap F4Ring.one) (φ ⟨3, by decide⟩) at h
      rw [B.map_one, B.ring.one_mul, hφ2] at h; exact h.symm
    apply Subtype.ext; funext i
    dsimp only [toAlgFun, ofAlgFun]
    have h1 : B.structMap ⟨1, by decide⟩ = B.ring.one := B.map_one
    rw [h1, B.ring.one_mul]
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact hφ0.symm
    | 1 => rfl
    | 2 => exact hφ2.symm
    | 3 => exact hφ3.symm
    | _ + 4 => omega

private theorem f4_add_self (a : F4Ring.Carrier) : F4Ring.add a a = F4Ring.zero := by
  rcases a with ⟨v, hv⟩
  match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega

private theorem f4_pow4 (a : F4Ring.Carrier) :
    F4Ring.mul (F4Ring.mul (F4Ring.mul a a) a) a = a := by
  rcases a with ⟨v, hv⟩
  match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega

private theorem f4_sq_add (a b : F4Ring.Carrier) :
    F4Ring.mul (F4Ring.add a b) (F4Ring.add a b) = F4Ring.add (F4Ring.mul a a) (F4Ring.mul b b) := by
  rw [F4Ring.mul_add, add_mul, add_mul, F4Ring.mul_comm b a, F4Ring.add_assoc,
    ← F4Ring.add_assoc (F4Ring.mul a b), f4_add_self, F4Ring.zero_add]

private theorem dualF4_mul_scalar (c : F4Ring.Carrier) (y : Fin 4 → F4Ring.Carrier) (r : Fin 4) :
    hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
      (fun i => if i.val = 0 then c else F4Ring.zero) y r = F4Ring.mul c (y r) := by
  unfold hopfAlgMul
  rw [ringSum4]
  rcases r with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 =>
    simp [ringSum4, dualHopf, funF4Hopf, selfAlg, f4Add, zero_mul, mul_zero,
      F4Ring.one_mul, F4Ring.zero_add, F4Ring.add_zero]
  | _ + 4 => omega

private theorem dualF4_pow2 (z : Fin 4 → F4Ring.Carrier) :
    hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 2 =
      fun r => if r.val = 0 then
        let s := ringSum F4Ring z
        F4Ring.mul s s
      else F4Ring.zero := by
  have hpow1 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 1 = z := by
    funext r
    change hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
      (fun i => if i.val = 0 then F4Ring.one else F4Ring.zero) z r = z r
    rw [dualF4_mul_scalar, F4Ring.one_mul]
  change hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
    (hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 1) z = _
  rw [hpow1]
  funext r
  unfold hopfAlgMul
  rw [ringSum4]
  rcases r with ⟨v, hv⟩
  match v with
  | 0 =>
    change F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 0) (z 0))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 0) (z 1))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 0) (z 2))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 0) (z 3)))))
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 1) (z 0))))
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 1) (z 1))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 1) (z 2))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 1) (z 3)))))
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 2) (z 0))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 2) (z 1))))
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 2) (z 2))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 2) (z 3)))))
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 3) (z 0))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 3) (z 1))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 3) (z 2))))
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 3) (z 3)))) =
      F4Ring.mul (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero (z 0)) (z 1)) (z 2)) (z 3))
        (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero (z 0)) (z 1)) (z 2)) (z 3))
    simp only [zero_mul, F4Ring.one_mul, F4Ring.zero_add, F4Ring.add_zero]
    rw [f4_sq_add, f4_sq_add, f4_sq_add]
  | 1 =>
    change F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 0) (z 0))))
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 0) (z 1))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 0) (z 2))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 0) (z 3)))))
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 1) (z 0))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 1) (z 1))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 1) (z 2))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 1) (z 3)))))
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 2) (z 0))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 2) (z 1))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 2) (z 2))))
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 2) (z 3)))))
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 3) (z 0))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 3) (z 1))))
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 3) (z 2))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 3) (z 3)))) = F4Ring.zero
    simp only [zero_mul, F4Ring.one_mul, F4Ring.zero_add, F4Ring.add_zero]
    rw [F4Ring.mul_comm (z 1) (z 0), F4Ring.mul_comm (z 3) (z 2),
      f4_add_self, F4Ring.zero_add, f4_add_self]
  | 2 =>
    change F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 0) (z 0))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 0) (z 1))))
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 0) (z 2))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 0) (z 3)))))
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 1) (z 0))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 1) (z 1))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 1) (z 2))))
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 1) (z 3)))))
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 2) (z 0))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 2) (z 1))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 2) (z 2))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 2) (z 3)))))
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 3) (z 0))))
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 3) (z 1))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 3) (z 2))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 3) (z 3)))) = F4Ring.zero
    simp only [zero_mul, F4Ring.one_mul, F4Ring.zero_add, F4Ring.add_zero]
    rw [F4Ring.mul_comm (z 2) (z 0), F4Ring.mul_comm (z 3) (z 1),
      F4Ring.add_assoc (F4Ring.mul (z 0) (z 2)), F4Ring.add_comm (F4Ring.mul (z 1) (z 3)),
      ← F4Ring.add_assoc, f4_add_self, F4Ring.zero_add, f4_add_self]
  | 3 =>
    change F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 0) (z 0))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 0) (z 1))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 0) (z 2))))
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 0) (z 3)))))
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 1) (z 0))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 1) (z 1))))
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 1) (z 2))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 1) (z 3)))))
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 2) (z 0))))
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 2) (z 1))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 2) (z 2))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 2) (z 3)))))
      (F4Ring.add (F4Ring.add (F4Ring.add (F4Ring.add F4Ring.zero
        (F4Ring.mul F4Ring.one (F4Ring.mul (z 3) (z 0))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 3) (z 1))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 3) (z 2))))
        (F4Ring.mul F4Ring.zero (F4Ring.mul (z 3) (z 3)))) = F4Ring.zero
    simp only [zero_mul, F4Ring.one_mul, F4Ring.zero_add, F4Ring.add_zero]
    rw [F4Ring.mul_comm (z 2) (z 1), F4Ring.mul_comm (z 3) (z 0),
      F4Ring.add_assoc (F4Ring.mul (z 0) (z 3)), f4_add_self, F4Ring.add_zero, f4_add_self]
  | _ + 4 => omega

private theorem dualF4_mul_smul (c : F4Ring.Carrier) (x y : Fin 4 → F4Ring.Carrier) (r : Fin 4) :
    hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) (fun i => F4Ring.mul c (x i)) y r =
      F4Ring.mul c (hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) x y r) := by
  unfold hopfAlgMul
  change ringSum F4Ring (fun i => ringSum F4Ring (fun j =>
    F4Ring.mul ((dualHopf funF4Hopf).mul i j r) (F4Ring.mul (F4Ring.mul c (x i)) (y j)))) =
    F4Ring.mul c (ringSum F4Ring (fun i => ringSum F4Ring (fun j =>
      F4Ring.mul ((dualHopf funF4Hopf).mul i j r) (F4Ring.mul (x i) (y j)))))
  have hmulSum : ∀ (f : Fin 4 → F4Ring.Carrier),
      F4Ring.mul c (ringSum F4Ring f) = ringSum F4Ring (fun i => F4Ring.mul c (f i)) := by
    intro f
    rw [ringSum4, ringSum4, F4Ring.mul_add, F4Ring.mul_add, F4Ring.mul_add, F4Ring.mul_add, mul_zero]
  rw [hmulSum]
  apply ringSum_congr; intro i
  rw [hmulSum]
  apply ringSum_congr; intro j
  rw [F4Ring.mul_assoc c (x i), ← F4Ring.mul_assoc _ c, F4Ring.mul_comm _ c, F4Ring.mul_assoc c]

private theorem dualF4_pow8_eq_pow2 (z : Fin 4 → F4Ring.Carrier) :
    hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 8 =
      hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 2 := by
  let c : F4Ring.Carrier := F4Ring.mul (ringSum F4Ring z) (ringSum F4Ring z)
  have h2 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 2 =
      fun r => if r.val = 0 then c else F4Ring.zero := dualF4_pow2 z
  have hzz : hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) z z =
      fun r => if r.val = 0 then c else F4Ring.zero := by
    have hpow1 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 1 = z := by
      funext r
      change hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
        (fun i => if i.val = 0 then F4Ring.one else F4Ring.zero) z r = z r
      rw [dualF4_mul_scalar, F4Ring.one_mul]
    rw [← h2]
    change hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) z z =
      hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) (hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 1) z
    rw [hpow1]
  have hstep_odd : ∀ (a : F4Ring.Carrier),
      hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
        (fun r => if r.val = 0 then a else F4Ring.zero) z = fun r => F4Ring.mul a (z r) := fun a =>
    funext (fun r => dualF4_mul_scalar a z r)
  have hstep_even : ∀ (a : F4Ring.Carrier),
      hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring)
        (fun r => F4Ring.mul a (z r)) z =
        fun r => if r.val = 0 then F4Ring.mul a c else F4Ring.zero := by
    intro a; funext r
    rw [dualF4_mul_smul a z z r, hzz]
    dsimp only
    by_cases hr : r.val = 0
    · rw [if_pos hr, if_pos hr]
    · rw [if_neg hr, if_neg hr, mul_zero]
  have h3 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 3 = fun r => F4Ring.mul c (z r) := by
    change hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) (hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 2) z = _
    rw [h2]; exact hstep_odd c
  have h4 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 4 =
      fun r => if r.val = 0 then F4Ring.mul c c else F4Ring.zero := by
    change hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) (hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 3) z = _
    rw [h3]; exact hstep_even c
  have h5 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 5 =
      fun r => F4Ring.mul (F4Ring.mul c c) (z r) := by
    change hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) (hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 4) z = _
    rw [h4]; exact hstep_odd (F4Ring.mul c c)
  have h6 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 6 =
      fun r => if r.val = 0 then F4Ring.mul (F4Ring.mul c c) c else F4Ring.zero := by
    change hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) (hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 5) z = _
    rw [h5]; exact hstep_even (F4Ring.mul c c)
  have h7 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 7 =
      fun r => F4Ring.mul (F4Ring.mul (F4Ring.mul c c) c) (z r) := by
    change hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) (hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 6) z = _
    rw [h6]; exact hstep_odd (F4Ring.mul (F4Ring.mul c c) c)
  have h8 : hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 8 =
      fun r => if r.val = 0 then F4Ring.mul (F4Ring.mul (F4Ring.mul c c) c) c else F4Ring.zero := by
    change hopfAlgMul (dualHopf funF4Hopf) (selfAlg F4Ring) (hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 7) z = _
    rw [h7]; exact hstep_even (F4Ring.mul (F4Ring.mul c c) c)
  rw [h8, h2, f4_pow4 c]

private theorem dualF4_aug_sq (z : Fin 4 → F4Ring.Carrier)
    (h : ringSum F4Ring (fun r => F4Ring.mul ((dualHopf funF4Hopf).counit r) (z r)) = F4Ring.zero) :
    hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 2 = (fun _ => F4Ring.zero) := by
  have hs : ringSum F4Ring z = F4Ring.zero := by
    rw [← h]; apply ringSum_congr; intro r; exact (F4Ring.one_mul (z r)).symm
  rw [dualF4_pow2, hs]
  funext r; split <;> rfl

private theorem hopfRingHom_map_pow {k : CommRingK} {n m : Nat}
    {H1 : FinHopfData k n} {H2 : FinHopfData k m} (f : HopfRingHom k H1 H2)
    (x : Fin n → k.Carrier) (e : Nat) :
    f.toFun (hopfAlgPow H1 (selfAlg k) x e) = hopfAlgPow H2 (selfAlg k) (f.toFun x) e := by
  induction e with
  | zero => exact f.map_one
  | succ e ih =>
    change f.toFun (hopfAlgMul H1 (selfAlg k) (hopfAlgPow H1 (selfAlg k) x e) x) =
      hopfAlgMul H2 (selfAlg k) (hopfAlgPow H2 (selfAlg k) (f.toFun x) e) (f.toFun x)
    rw [← ih]
    exact f.map_mul (hopfAlgPow H1 (selfAlg k) x e) x

set_option maxHeartbeats 800000 in
private theorem funF4_isCommHopf : IsCommHopf F4Ring funF4Hopf := by
  constructor <;> decide

set_option maxHeartbeats 800000 in
private theorem f4Trunc_isCommHopf : IsCommHopf F4Ring f4TruncPolyHopf := by
  constructor <;> decide

private theorem part4 :
    IsCommHopf F4Ring funF4Hopf ∧
    IsCommHopf F4Ring f4TruncPolyHopf ∧
    (∀ B : CommAlg F4Ring,
      ∃ (toAlg : { x : Fin 4 → B.ring.Carrier // IsFaltingsF4DualPoint B x } →
                 { φ : Fin 4 → B.ring.Carrier // IsHopfAlgHom f4TruncPolyHopf B φ })
        (ofAlg : { φ : Fin 4 → B.ring.Carrier // IsHopfAlgHom f4TruncPolyHopf B φ } →
                 { x : Fin 4 → B.ring.Carrier // IsFaltingsF4DualPoint B x }),
        (∀ x, ofAlg (toAlg x) = x) ∧ (∀ φ, toAlg (ofAlg φ) = φ)) ∧
    (∀ z : Fin 4 → F4Ring.Carrier,
      hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 8 =
      hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 2) ∧
    (∀ z : Fin 4 → F4Ring.Carrier,
      ringSum F4Ring (fun r => F4Ring.mul ((dualHopf funF4Hopf).counit r) (z r)) = F4Ring.zero →
      hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 2 = (fun _ => F4Ring.zero)) ∧
    (let X : Fin 4 → F4Ring.Carrier := fun i => if i.val = 1 then F4Ring.one else F4Ring.zero
     hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 2 ≠ (fun _ => F4Ring.zero) ∧
     hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 8 = (fun _ => F4Ring.zero)) ∧
    (∀ f : HopfRingHom F4Ring f4TruncPolyHopf (dualHopf funF4Hopf),
      ¬ (∀ x y : Fin 4 → F4Ring.Carrier, f.toFun x = f.toFun y → x = y)) := by
  have hX2 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring)
      (fun i => if i.val = 1 then F4Ring.one else F4Ring.zero) 2 ≠ (fun _ => F4Ring.zero) := by
    intro h
    have h2 := congrFun h ⟨2, by decide⟩
    have hval : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring)
        (fun i => if i.val = 1 then F4Ring.one else F4Ring.zero) 2 ⟨2, by decide⟩ = F4Ring.one := rfl
    rw [hval] at h2
    exact (by decide : F4Ring.one ≠ F4Ring.zero) h2
  have hX8 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring)
      (fun i => if i.val = 1 then F4Ring.one else F4Ring.zero) 8 = (fun _ => F4Ring.zero) := by
    let X : Fin 4 → F4Ring.Carrier := fun i => if i.val = 1 then F4Ring.one else F4Ring.zero
    have hmulX : ∀ (y : Fin 4 → F4Ring.Carrier) (r : Fin 4),
        hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) y X r =
          match r.val with
          | 0 => F4Ring.zero
          | 1 => y ⟨0, by decide⟩
          | 2 => y ⟨1, by decide⟩
          | _ => y ⟨2, by decide⟩ := by
      intro y r; unfold hopfAlgMul; rw [ringSum4]
      rcases r with ⟨v, hv⟩
      match v with
      | 0 | 1 =>
        simp [ringSum4, f4TruncPolyHopf, selfAlg, X, zero_mul, mul_zero,
          F4Ring.one_mul, F4Ring.mul_one, F4Ring.zero_add, F4Ring.add_zero]
      | 2 =>
        simp [ringSum4, f4TruncPolyHopf, selfAlg, X, zero_mul, mul_zero,
          F4Ring.one_mul, F4Ring.mul_one, F4Ring.zero_add, F4Ring.add_zero]
        change F4Ring.add (y 1) (F4Ring.mul F4Ring.zero (y 3)) = y 1
        rw [zero_mul, F4Ring.add_zero]
      | 3 =>
        simp [ringSum4, f4TruncPolyHopf, selfAlg, X, zero_mul, mul_zero,
          F4Ring.one_mul, F4Ring.mul_one, F4Ring.zero_add, F4Ring.add_zero]
        change F4Ring.add (F4Ring.add (F4Ring.mul F4Ring.zero (y 0)) (F4Ring.mul F4Ring.zero (y 1)))
          (F4Ring.mul F4Ring.one (y 2)) = y 2
        rw [zero_mul, zero_mul, F4Ring.zero_add, F4Ring.zero_add, F4Ring.one_mul]
      | _ + 4 => omega
    have h1 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 1 = X := by
      funext r
      refine (hmulX (hopfAlgUnit f4TruncPolyHopf (selfAlg F4Ring)) r).trans ?_
      rcases r with ⟨v, hv⟩
      match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
    have h2 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 2 =
        fun i => if i.val = 2 then F4Ring.one else F4Ring.zero := by
      funext r
      change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 1) X r = _
      rw [h1]
      refine (hmulX X r).trans ?_
      rcases r with ⟨v, hv⟩
      match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
    have h3 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 3 =
        fun i => if i.val = 3 then F4Ring.one else F4Ring.zero := by
      funext r
      change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 2) X r = _
      rw [h2]
      refine (hmulX _ r).trans ?_
      rcases r with ⟨v, hv⟩
      match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
    have h4 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 4 = fun _ => F4Ring.zero := by
      funext r
      change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 3) X r = _
      rw [h3]
      refine (hmulX _ r).trans ?_
      rcases r with ⟨v, hv⟩
      match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
    have h0mul : hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (fun _ => F4Ring.zero) X =
        fun _ => F4Ring.zero := by
      funext r
      refine (hmulX _ r).trans ?_
      rcases r with ⟨v, hv⟩
      match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | _ + 4 => omega
    have h5 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 5 = fun _ => F4Ring.zero := by
      change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 4) X = _
      rw [h4]; exact h0mul
    have h6 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 6 = fun _ => F4Ring.zero := by
      change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 5) X = _
      rw [h5]; exact h0mul
    have h7 : hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 7 = fun _ => F4Ring.zero := by
      change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 6) X = _
      rw [h6]; exact h0mul
    change hopfAlgMul f4TruncPolyHopf (selfAlg F4Ring) (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 7) X = _
    rw [h7]; exact h0mul
  refine ⟨funF4_isCommHopf, f4Trunc_isCommHopf, f4_bijection,
    dualF4_pow8_eq_pow2, dualF4_aug_sq, ⟨hX2, hX8⟩, ?_⟩
  intro f hinj
  let X : Fin 4 → F4Ring.Carrier := fun i => if i.val = 1 then F4Ring.one else F4Ring.zero
  have heq : f.toFun (hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 2) =
      f.toFun (fun _ => F4Ring.zero) :=
    (hopfRingHom_map_pow f X 2).trans
      ((dualF4_pow8_eq_pow2 (f.toFun X)).symm.trans
        ((hopfRingHom_map_pow f X 8).symm.trans (congrArg f.toFun hX8)))
  exact hX2 (hinj _ _ heq)

end Mo431759Proof

theorem OMA.solution : type_of% @OMA.S_mo_431759.main :=
  ⟨Mo431759Proof.part1, Mo431759Proof.part2, Mo431759Proof.part3, Mo431759Proof.part4⟩
