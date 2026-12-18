import OMAStatements.S_mo_467866

open OMA.S_mo_467866

namespace OMA.P_mo_467866

/-! ### Part 1: Chain Complex Algebra and 2-out-of-3 for Quasi-Isomorphisms -/

private theorem ch_add_zero {X : ChComplex} {n : Int} (x : X.C n) :
    X.add x (X.zero n) = x := by
  rw [X.add_comm, X.zero_add]

private theorem ch_neg_add {X : ChComplex} {n : Int} (x : X.C n) :
    X.add (X.neg x) x = X.zero n := by
  rw [X.add_comm, X.add_neg]

private theorem ch_add_left_cancel {X : ChComplex} {n : Int} {x y z : X.C n}
    (h : X.add z x = X.add z y) : x = y := by
  have h1 := congrArg (X.add (X.neg z)) h
  rw [← X.add_assoc, ← X.add_assoc, ch_neg_add, X.zero_add, X.zero_add] at h1
  exact h1

private theorem ch_neg_unique {X : ChComplex} {n : Int} {x y : X.C n}
    (h : X.add x y = X.zero n) : y = X.neg x :=
  ch_add_left_cancel (h.trans (X.add_neg x).symm)

private theorem ch_neg_zero {X : ChComplex} (n : Int) :
    X.neg (X.zero n) = X.zero n :=
  (ch_neg_unique (X.zero_add (X.zero n))).symm

private theorem ch_neg_add_distrib {X : ChComplex} {n : Int} (x y : X.C n) :
    X.neg (X.add x y) = X.add (X.neg x) (X.neg y) := by
  symm
  apply ch_neg_unique
  rw [X.add_assoc, ← X.add_assoc y (X.neg x), X.add_comm y (X.neg x),
      X.add_assoc (X.neg x) y, X.add_neg, ch_add_zero, X.add_neg]

private theorem ch_d_zero {X : ChComplex} (n : Int) :
    X.d n (X.zero n) = X.zero (n - 1) := by
  have h : X.add (X.d n (X.zero n)) (X.d n (X.zero n)) = X.add (X.d n (X.zero n)) (X.zero (n - 1)) := by
    rw [← X.d_add, X.zero_add, ch_add_zero]
  exact ch_add_left_cancel h

private theorem ch_d_neg {X : ChComplex} {n : Int} (x : X.C n) :
    X.d n (X.neg x) = X.neg (X.d n x) := by
  apply ch_neg_unique
  rw [← X.d_add, X.add_neg, ch_d_zero]

private theorem ch_map_zero {X Y : ChComplex} (f : ChMap X Y) (n : Int) :
    f.toFun n (X.zero n) = Y.zero n := by
  have h : Y.add (f.toFun n (X.zero n)) (f.toFun n (X.zero n)) =
      Y.add (f.toFun n (X.zero n)) (Y.zero n) := by
    rw [← f.map_add, X.zero_add, ch_add_zero]
  exact ch_add_left_cancel h

private theorem ch_map_neg {X Y : ChComplex} (f : ChMap X Y) {n : Int} (x : X.C n) :
    f.toFun n (X.neg x) = Y.neg (f.toFun n x) := by
  apply ch_neg_unique
  rw [← f.map_add, X.add_neg, ch_map_zero]

private theorem castCh_zero {X : ChComplex} {a b : Int} (h : a = b) :
    castCh h (X.zero a) = X.zero b := by
  cases h; rfl

private theorem castCh_add {X : ChComplex} {a b : Int} (h : a = b) (x y : X.C a) :
    castCh h (X.add x y) = X.add (castCh h x) (castCh h y) := by
  cases h; rfl

private theorem castCh_neg {X : ChComplex} {a b : Int} (h : a = b) (x : X.C a) :
    castCh h (X.neg x) = X.neg (castCh h x) := by
  cases h; rfl

private theorem castCh_map {X Y : ChComplex} (f : ChMap X Y) {a b : Int} (h : a = b) (x : X.C a) :
    f.toFun b (castCh h x) = castCh h (f.toFun a x) := by
  cases h; rfl

private theorem signAct_zero {X : ChComplex} {n : Int} (k : Int) :
    signAct k (X.zero n) = X.zero n := by
  dsimp only [signAct]
  split
  · rfl
  · exact ch_neg_zero n

private theorem chFinSum_zero {X : ChComplex} {n : Int} :
    ∀ (k : Nat) (f : Fin k → X.C n), (∀ i, f i = X.zero n) → chFinSum k f = X.zero n
  | 0, _, _ => rfl
  | k + 1, f, h => by
    dsimp only [chFinSum]
    rw [chFinSum_zero k _ (fun i => h _), h _, X.zero_add]

private theorem isBoundary_zero (X : ChComplex) (n : Int) :
    IsBoundary X n (X.zero n) := by
  refine ⟨X.zero (n + 1), ?_⟩
  rw [ch_d_zero]
  exact castCh_zero (Int.add_sub_cancel n 1)

private theorem isBoundary_add {X : ChComplex} {n : Int} {x y : X.C n}
    (hx : IsBoundary X n x) (hy : IsBoundary X n y) :
    IsBoundary X n (X.add x y) := by
  rcases hx with ⟨ux, hux⟩
  rcases hy with ⟨uy, huy⟩
  refine ⟨X.add ux uy, ?_⟩
  rw [X.d_add]
  exact (castCh_add (Int.add_sub_cancel n 1) _ _).trans (by dsimp only [castCh]; rw [hux, huy])

private theorem isBoundary_neg {X : ChComplex} {n : Int} {x : X.C n}
    (hx : IsBoundary X n x) : IsBoundary X n (X.neg x) := by
  rcases hx with ⟨u, hu⟩
  refine ⟨X.neg u, ?_⟩
  rw [ch_d_neg]
  exact (castCh_neg (Int.add_sub_cancel n 1) _).trans (congrArg X.neg hu)

private theorem isBoundary_map {X Y : ChComplex} (f : ChMap X Y) {n : Int} {x : X.C n}
    (hx : IsBoundary X n x) : IsBoundary Y n (f.toFun n x) := by
  rcases hx with ⟨u, hu⟩
  refine ⟨f.toFun (n + 1) u, ?_⟩
  change castCh (Int.add_sub_cancel n 1) (Y.d (n + 1) (f.toFun (n + 1) u)) = f.toFun n x
  rw [← f.map_d, ← castCh_map f (Int.add_sub_cancel n 1)]
  exact congrArg (f.toFun n) hu

private theorem isBoundary_of_diff {X : ChComplex} {n : Int} {x y : X.C n}
    (hxy : IsBoundary X n (X.add x (X.neg y))) (hy : IsBoundary X n y) :
    IsBoundary X n x := by
  have h := isBoundary_add hxy hy
  rw [X.add_assoc, ch_neg_add, ch_add_zero] at h
  exact h

private theorem isBoundary_of_diff_left {X : ChComplex} {n : Int} {x y : X.C n}
    (hxy : IsBoundary X n (X.add x (X.neg y))) (hx : IsBoundary X n x) :
    IsBoundary X n y := by
  have h := isBoundary_add (isBoundary_neg hxy) hx
  rw [ch_neg_add_distrib, X.add_comm (X.neg x), X.add_assoc, ch_neg_add, ch_add_zero] at h
  have hneg : X.neg (X.neg y) = y := (ch_neg_unique (ch_neg_add y)).symm
  rw [hneg] at h
  exact h

private theorem isBoundary_diff_trans {X : ChComplex} {n : Int} {x y z : X.C n}
    (hxy : IsBoundary X n (X.add x (X.neg y))) (hyz : IsBoundary X n (X.add y (X.neg z))) :
    IsBoundary X n (X.add x (X.neg z)) := by
  have h := isBoundary_add hxy hyz
  rw [X.add_assoc, ← X.add_assoc (X.neg y) y, ch_neg_add, X.zero_add] at h
  exact h

private def mapCycle {X Y : ChComplex} (f : ChMap X Y) {n : Int} (c : Cycle X n) : Cycle Y n :=
  ⟨f.toFun n c.val, by rw [← f.map_d, c.property, ch_map_zero]⟩

private def subCycle {X : ChComplex} {n : Int} (c₁ c₂ : Cycle X n) : Cycle X n :=
  ⟨X.add c₁.val (X.neg c₂.val), by
    rw [X.d_add, ch_d_neg, c₁.property, c₂.property, ch_neg_zero, X.zero_add]⟩

private theorem qiso_id (X : ChComplex) : IsQuasiIso (chMapId X) := by
  intro n
  refine ⟨fun _ h => h, fun d => ⟨d, ?_⟩⟩
  change IsBoundary X n (X.add d.val (X.neg d.val))
  rw [X.add_neg]
  exact isBoundary_zero X n

private theorem qiso_comp {X Y Z : ChComplex} (g : ChMap Y Z) (f : ChMap X Y)
    (hg : IsQuasiIso g) (hf : IsQuasiIso f) : IsQuasiIso (chMapComp g f) := by
  intro n
  refine ⟨?_, ?_⟩
  · intro c hc
    exact (hf n).1 c ((hg n).1 (mapCycle f c) hc)
  · intro dz
    rcases (hg n).2 dz with ⟨dy, hdy⟩
    rcases (hf n).2 dy with ⟨cx, hcx⟩
    refine ⟨cx, ?_⟩
    have h1 : IsBoundary Z n (Z.add (g.toFun n (f.toFun n cx.val)) (Z.neg (g.toFun n dy.val))) := by
      rw [← ch_map_neg g, ← g.map_add]
      exact isBoundary_map g hcx
    exact isBoundary_diff_trans h1 hdy

private theorem qiso_of_comp_left {X Y Z : ChComplex} (g : ChMap Y Z) (f : ChMap X Y)
    (hg : IsQuasiIso g) (hgf : IsQuasiIso (chMapComp g f)) : IsQuasiIso f := by
  intro n
  refine ⟨?_, ?_⟩
  · intro c hc
    exact (hgf n).1 c (isBoundary_map g hc)
  · intro dy
    rcases (hgf n).2 (mapCycle g dy) with ⟨cx, hcx⟩
    refine ⟨cx, ?_⟩
    have h1 : IsBoundary Z n (g.toFun n (Y.add (f.toFun n cx.val) (Y.neg dy.val))) := by
      rw [g.map_add, ch_map_neg]
      exact hcx
    exact (hg n).1 (subCycle (mapCycle f cx) dy) h1

private theorem qiso_of_comp_right {X Y Z : ChComplex} (g : ChMap Y Z) (f : ChMap X Y)
    (hf : IsQuasiIso f) (hgf : IsQuasiIso (chMapComp g f)) : IsQuasiIso g := by
  intro n
  refine ⟨?_, ?_⟩
  · intro cy hcy
    rcases (hf n).2 cy with ⟨cx, hcx⟩
    have hdiff : IsBoundary Z n (Z.add (g.toFun n (f.toFun n cx.val)) (Z.neg (g.toFun n cy.val))) := by
      rw [← ch_map_neg g, ← g.map_add]
      exact isBoundary_map g hcx
    have hgfx : IsBoundary Z n (g.toFun n (f.toFun n cx.val)) :=
      isBoundary_of_diff hdiff hcy
    have hcx_b : IsBoundary X n cx.val := (hgf n).1 cx hgfx
    exact isBoundary_of_diff_left hcx (isBoundary_map f hcx_b)
  · intro dz
    rcases (hgf n).2 dz with ⟨cx, hcx⟩
    exact ⟨mapCycle f cx, hcx⟩

/-! ### Part 2: General Bar–Cobar Rectification & Zig-Zag Equivalence -/

private theorem qiso_of_homotopic {X Y : ChComplex} (f g : ChMap X Y)
    (hhom : ∀ (n : Int) (c : Cycle X n), IsBoundary Y n (Y.add (f.toFun n c.val) (Y.neg (g.toFun n c.val))))
    (hg : IsQuasiIso g) : IsQuasiIso f := by
  intro n
  refine ⟨?_, ?_⟩
  · intro c hfc
    exact (hg n).1 c (isBoundary_of_diff_left (hhom n c) hfc)
  · intro dy
    rcases (hg n).2 dy with ⟨cx, hcx⟩
    exact ⟨cx, isBoundary_diff_trans (hhom n cx) hcx⟩

private def dgPAlgMorComp {P : DgOperad} {A B D : DgPAlg P}
    (g : DgPAlgMor B D) (f : DgPAlgMor A B) : DgPAlgMor A D where
  toChMap := chMapComp g.toChMap f.toChMap
  map_act n {_p} μ ds xs := by
    dsimp only [chMapComp]
    rw [f.map_act, g.map_act]

private theorem barCobar_rectification (P : DgOperad) (adj : BarCobarAdjunction P) :
    (∀ (A B : DgPAlg P) (f : adj.CoalgMor (adj.B A) (adj.B B)),
      IsQuasiIso (adj.linPart f) →
      ∃ (R : DgPAlg P) (l : DgPAlgMor R A) (r : DgPAlgMor R B),
        IsQuasiIso l.toChMap ∧ IsQuasiIso r.toChMap ∧ StrictZigZag P A B) ∧
    ((∀ (A B : DgPAlg P) (f : adj.CoalgMor (adj.B A) (adj.B B)),
        IsQuasiIso (adj.linPart f) →
        ∃ g : adj.CoalgMor (adj.B B) (adj.B A), IsQuasiIso (adj.linPart g)) →
      ∀ (A B : DgPAlg P),
        StrictZigZag P A B ↔
          ∃ f : adj.CoalgMor (adj.B A) (adj.B B), IsQuasiIso (adj.linPart f)) := by
  have hRect : ∀ (A B : DgPAlg P) (f : adj.CoalgMor (adj.B A) (adj.B B)),
      IsQuasiIso (adj.linPart f) →
      ∃ (R : DgPAlg P) (l : DgPAlgMor R A) (r : DgPAlgMor R B),
        IsQuasiIso l.toChMap ∧ IsQuasiIso r.toChMap ∧ StrictZigZag P A B := by
    intro A B f hf
    let R : DgPAlg P := adj.Ω (adj.B A)
    let l : DgPAlgMor R A := adj.counit A
    let r : DgPAlgMor R B := dgPAlgMorComp (adj.counit B) (adj.Ω_map f)
    have hl : IsQuasiIso l.toChMap := adj.counit_qiso A
    have hfl : IsQuasiIso (chMapComp (adj.linPart f) l.toChMap) := qiso_comp _ _ hf hl
    have hr : IsQuasiIso r.toChMap :=
      qiso_of_homotopic r.toChMap (chMapComp (adj.linPart f) l.toChMap)
        (fun n c => adj.counit_nat_hom f n c) hfl
    exact ⟨R, l, r, hl, hr, StrictZigZag.bwd l hl (StrictZigZag.fwd r hr (StrictZigZag.refl B))⟩
  refine ⟨hRect, ?_⟩
  intro hInv A B
  constructor
  · intro hzz
    induction hzz with
    | refl X =>
      refine ⟨adj.coalgId (adj.B X), ?_⟩
      rw [adj.linPart_id]
      exact qiso_id X.ch
    | fwd φ hφ _ ih =>
      rcases ih with ⟨g, hg⟩
      refine ⟨adj.coalgComp g (adj.B_map φ), ?_⟩
      rw [adj.linPart_comp, adj.linPart_B_map]
      exact qiso_comp _ _ hg hφ
    | bwd φ hφ _ ih =>
      rcases ih with ⟨g, hg⟩
      have hBφ : IsQuasiIso (adj.linPart (adj.B_map φ)) := by
        rw [adj.linPart_B_map]; exact hφ
      rcases hInv _ _ (adj.B_map φ) hBφ with ⟨ψ, hψ⟩
      refine ⟨adj.coalgComp g ψ, ?_⟩
      rw [adj.linPart_comp]
      exact qiso_comp _ _ hg hψ
  · rintro ⟨f, hf⟩
    rcases hRect A B f hf with ⟨_, _, _, _, _, hzz⟩
    exact hzz

/-! ### Part 3: Explicit Non-Trivial `d_P ≠ 0` dg Operad & Algebra Witness -/

private abbrev ConeCarrier : Int → Type 0
  | Int.ofNat 0 => Int
  | Int.ofNat 1 => Int
  | Int.ofNat (_ + 2) => PUnit
  | Int.negSucc _ => PUnit

private theorem cone_eq_of_ne {m : Int} (h0 : m ≠ 0) (h1 : m ≠ 1) (x y : ConeCarrier m) : x = y := by
  cases m with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl h0
    | succ k' =>
      cases k' with
      | zero => exact absurd rfl h1
      | succ _ => cases x; cases y; rfl
  | negSucc _ => cases x; cases y; rfl

private def coneZero : (n : Int) → ConeCarrier n
  | 0 => (0 : Int)
  | 1 => (0 : Int)
  | Int.ofNat (_ + 2) => PUnit.unit
  | Int.negSucc _ => PUnit.unit

private def coneAdd : {n : Int} → ConeCarrier n → ConeCarrier n → ConeCarrier n
  | 0, x, y => x + y
  | 1, x, y => x + y
  | Int.ofNat (_ + 2), _, _ => PUnit.unit
  | Int.negSucc _, _, _ => PUnit.unit

private def coneNeg : {n : Int} → ConeCarrier n → ConeCarrier n
  | 0, x => -x
  | 1, x => -x
  | Int.ofNat (_ + 2), _ => PUnit.unit
  | Int.negSucc _, _ => PUnit.unit

private def coneD : (n : Int) → ConeCarrier n → ConeCarrier (n - 1)
  | 1, x => x
  | 0, _ => PUnit.unit
  | Int.ofNat (_ + 2), _ => coneZero _
  | Int.negSucc _, _ => PUnit.unit

private abbrev coneCh : ChComplex where
  C := ConeCarrier
  zero := coneZero
  add := coneAdd
  neg := coneNeg
  add_assoc {n} x y z := by
    match n with
    | 0 => exact Int.add_assoc x y z
    | 1 => exact Int.add_assoc x y z
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl
  zero_add {n} x := by
    match n with
    | 0 => exact Int.zero_add x
    | 1 => exact Int.zero_add x
    | Int.ofNat (_ + 2) => cases x; rfl
    | Int.negSucc _ => cases x; rfl
  add_comm {n} x y := by
    match n with
    | 0 => exact Int.add_comm x y
    | 1 => exact Int.add_comm x y
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl
  add_neg {n} x := by
    match n with
    | 0 => exact Int.add_right_neg x
    | 1 => exact Int.add_right_neg x
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl
  d := coneD
  d_add {n} x y := by
    match n with
    | 1 => rfl
    | 0 => rfl
    | Int.ofNat (k + 2) =>
      match k with
      | 0 => exact (Int.add_zero (0 : Int)).symm
      | _ + 1 => apply cone_eq_of_ne <;> (simp only [Int.ofNat_eq_natCast]; omega)
    | Int.negSucc _ => rfl
  d_sq {n} x := by
    match n with
    | 1 => rfl
    | 0 => rfl
    | Int.ofNat (k + 2) =>
      match k with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => apply cone_eq_of_ne <;> (simp only [Int.ofNat_eq_natCast]; omega)
    | Int.negSucc _ => rfl

private def coneMul : {p q : Int} → ConeCarrier p → ConeCarrier q → ConeCarrier (p + q)
  | 0, 0, x, y => x * y
  | 1, 0, x, y => x * y
  | 0, 1, x, y => x * y
  | 1, 1, _, _ => PUnit.unit
  | Int.ofNat (_ + 2), _, _, _ => coneZero _
  | Int.negSucc _, _, _, _ => coneZero _
  | 0, Int.ofNat (_ + 2), _, _ => coneZero _
  | 0, Int.negSucc _, _, _ => coneZero _
  | 1, Int.ofNat (_ + 2), _, _ => coneZero _
  | 1, Int.negSucc _, _, _ => coneZero _

private theorem coneZero_add_self (n : Int) : coneAdd (coneZero n) (coneZero n) = coneZero n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | Int.ofNat (_ + 2) => rfl
  | Int.negSucc _ => rfl

private theorem coneMul_eq_zero_of_ne_left {p q : Int} (h0 : p ≠ 0) (h1 : p ≠ 1)
    (x : ConeCarrier p) (y : ConeCarrier q) : coneMul x y = coneZero (p + q) := by
  cases p with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl h0
    | succ k' =>
      cases k' with
      | zero => exact absurd rfl h1
      | succ _ => rfl
  | negSucc _ => rfl

private theorem coneMul_eq_zero_of_ne_right {p q : Int} (h0 : q ≠ 0) (h1 : q ≠ 1)
    (x : ConeCarrier p) (y : ConeCarrier q) : coneMul x y = coneZero (p + q) := by
  cases p with
  | ofNat k =>
    cases k with
    | zero =>
      cases q with
      | ofNat m =>
        cases m with
        | zero => exact absurd rfl h0
        | succ m' =>
          cases m' with
          | zero => exact absurd rfl h1
          | succ _ => rfl
      | negSucc _ => rfl
    | succ k' =>
      cases k' with
      | zero =>
        cases q with
        | ofNat m =>
          cases m with
          | zero => exact absurd rfl h0
          | succ m' =>
            cases m' with
            | zero => exact absurd rfl h1
            | succ _ => rfl
        | negSucc _ => rfl
      | succ _ => rfl
  | negSucc _ => rfl

private theorem coneMul_add_left {p q : Int} (x₁ x₂ : ConeCarrier p) (y : ConeCarrier q) :
    coneMul (coneAdd x₁ x₂) y = coneAdd (coneMul x₁ y) (coneMul x₂ y) := by
  match p, q with
  | 0, 0 => exact Int.add_mul x₁ x₂ y
  | 1, 0 => exact Int.add_mul x₁ x₂ y
  | 0, 1 => exact Int.add_mul x₁ x₂ y
  | 1, 1 => rfl
  | Int.ofNat (_ + 2), _ => exact (coneZero_add_self _).symm
  | Int.negSucc _, _ => exact (coneZero_add_self _).symm
  | 0, Int.ofNat (_ + 2) => dsimp only [coneMul]; exact (coneZero_add_self _).symm
  | 0, Int.negSucc _ => dsimp only [coneMul]; exact (coneZero_add_self _).symm
  | 1, Int.ofNat (_ + 2) => dsimp only [coneMul]; exact (coneZero_add_self _).symm
  | 1, Int.negSucc _ => exact (coneZero_add_self _).symm

private theorem coneMul_add_right {p q : Int} (x : ConeCarrier p) (y₁ y₂ : ConeCarrier q) :
    coneMul x (coneAdd y₁ y₂) = coneAdd (coneMul x y₁) (coneMul x y₂) := by
  match p, q with
  | 0, 0 => exact Int.mul_add x y₁ y₂
  | 1, 0 => exact Int.mul_add x y₁ y₂
  | 0, 1 => exact Int.mul_add x y₁ y₂
  | 1, 1 => rfl
  | Int.ofNat (_ + 2), _ => exact (coneZero_add_self _).symm
  | Int.negSucc _, _ => exact (coneZero_add_self _).symm
  | 0, Int.ofNat (_ + 2) => dsimp only [coneMul]; exact (coneZero_add_self _).symm
  | 0, Int.negSucc _ => dsimp only [coneMul]; exact (coneZero_add_self _).symm
  | 1, Int.ofNat (_ + 2) => dsimp only [coneMul]; exact (coneZero_add_self _).symm
  | 1, Int.negSucc _ => exact (coneZero_add_self _).symm

private theorem coneMul_zero_left {p q : Int} (y : ConeCarrier q) :
    coneMul (coneZero p) y = coneZero (p + q) := by
  match p, q with
  | 0, 0 => exact Int.zero_mul y
  | 1, 0 => exact Int.zero_mul y
  | 0, 1 => exact Int.zero_mul y
  | 1, 1 => rfl
  | Int.ofNat (_ + 2), _ => rfl
  | Int.negSucc _, _ => rfl
  | 0, Int.ofNat (_ + 2) => rfl
  | 0, Int.negSucc _ => rfl
  | 1, Int.ofNat (_ + 2) => rfl
  | 1, Int.negSucc _ => rfl

private theorem coneMul_zero_right {p q : Int} (x : ConeCarrier p) :
    coneMul x (coneZero q) = coneZero (p + q) := by
  match p, q with
  | 0, 0 => exact Int.mul_zero x
  | 1, 0 => exact Int.mul_zero x
  | 0, 1 => exact Int.mul_zero x
  | 1, 1 => rfl
  | Int.ofNat (_ + 2), _ => rfl
  | Int.negSucc _, _ => rfl
  | 0, Int.ofNat (_ + 2) => rfl
  | 0, Int.negSucc _ => rfl
  | 1, Int.ofNat (_ + 2) => rfl
  | 1, Int.negSucc _ => rfl

private theorem coneMul_leibniz {p q : Int} (x : ConeCarrier p) (y : ConeCarrier q) :
    coneCh.d (p + q) (coneMul x y) =
      coneCh.add
        (castCh (by omega) (coneMul (coneCh.d p x) y))
        (castCh (by omega) (signAct p (coneMul x (coneCh.d q y)))) := by
  match p, q with
  | 0, 0 => rfl
  | 1, 0 =>
    change x * y = (x * y) + 0
    exact (Int.add_zero _).symm
  | 0, 1 =>
    change x * y = 0 + (x * y)
    exact (Int.zero_add _).symm
  | 1, 1 =>
    change (0 : Int) = (x * y) + (-(x * y))
    exact (Int.add_right_neg (x * y)).symm
  | Int.ofNat (k + 2), q =>
    have hl : coneCh.d (Int.ofNat (k + 2) + q) (coneZero _) = coneZero _ := ch_d_zero _
    have hr1 : coneMul (coneCh.d (Int.ofNat (k + 2)) x) y = coneZero _ := by
      change coneMul (coneZero _) y = coneZero _
      exact coneMul_zero_left y
    have hr2 : coneMul x (coneCh.d q y) = coneZero _ :=
      by apply coneMul_eq_zero_of_ne_left <;> (simp only [Int.ofNat_eq_natCast]; omega)
    rw [show coneMul x y = coneZero _ from rfl, hl, hr1, hr2,
        castCh_zero, signAct_zero, castCh_zero, coneCh.zero_add]
  | Int.negSucc k, q =>
    have hl : coneCh.d (Int.negSucc k + q) (coneZero _) = coneZero _ := ch_d_zero _
    have hr1 : coneMul (coneD (Int.negSucc k) x) y = coneZero _ :=
      by apply coneMul_eq_zero_of_ne_left <;> (simp only [Int.negSucc_eq]; omega)
    have hr2 : coneMul x (coneCh.d q y) = coneZero _ :=
      by apply coneMul_eq_zero_of_ne_left <;> (simp only [Int.negSucc_eq]; omega)
    rw [show coneMul x y = coneZero _ from rfl, hl, hr1, hr2,
        castCh_zero, signAct_zero, castCh_zero, coneCh.zero_add]
  | 0, Int.ofNat (k + 2) =>
    have hl : coneCh.d (0 + Int.ofNat (k + 2)) (coneZero _) = coneZero _ := ch_d_zero _
    have hr1 : coneMul (coneD 0 x) y = coneZero _ :=
      by apply coneMul_eq_zero_of_ne_left <;> omega
    have hr2 : coneMul x (coneCh.d (Int.ofNat (k + 2)) y) = coneZero _ := by
      change coneMul x (coneZero _) = coneZero _
      exact coneMul_zero_right x
    rw [show coneMul x y = coneZero _ from rfl, hl, hr1, hr2,
        castCh_zero, signAct_zero, castCh_zero, coneCh.zero_add]
  | 0, Int.negSucc k =>
    have hl : coneCh.d (0 + Int.negSucc k) (coneZero (0 + Int.negSucc k)) = coneZero (0 + Int.negSucc k - 1) := ch_d_zero (X := coneCh) _
    have hr1 : coneMul (coneD 0 x) y = coneZero _ :=
      by apply coneMul_eq_zero_of_ne_left <;> omega
    have hr2 : coneMul x (coneD (Int.negSucc k) y) = coneZero _ :=
      by apply coneMul_eq_zero_of_ne_right <;> (simp only [Int.negSucc_eq]; omega)
    rw [show coneMul x y = coneZero _ from rfl, hl, hr1, hr2,
        castCh_zero, signAct_zero, castCh_zero, coneCh.zero_add]
  | 1, Int.ofNat (k + 2) =>
    have hl : coneCh.d (1 + Int.ofNat (k + 2)) (coneZero _) = coneZero _ := ch_d_zero _
    have hr1 : coneMul (coneD 1 x) y = coneZero _ :=
      by apply coneMul_eq_zero_of_ne_right <;> (simp only [Int.ofNat_eq_natCast]; omega)
    have hr2 : coneMul x (coneCh.d (Int.ofNat (k + 2)) y) = coneZero _ := by
      change coneMul x (coneZero _) = coneZero _
      exact coneMul_zero_right x
    rw [show coneMul x y = coneZero _ from rfl, hl, hr1, hr2,
        castCh_zero, signAct_zero, castCh_zero, coneCh.zero_add]
  | 1, Int.negSucc k =>
    have hl : coneCh.d (1 + Int.negSucc k) (coneZero _) = coneZero _ := ch_d_zero _
    have hr1 : coneMul (coneD 1 x) y = coneZero _ :=
      by apply coneMul_eq_zero_of_ne_right <;> (simp only [Int.negSucc_eq]; omega)
    have hr2 : coneMul x (coneD (Int.negSucc k) y) = coneZero _ :=
      by apply coneMul_eq_zero_of_ne_right <;> (simp only [Int.negSucc_eq]; omega)
    rw [show coneMul x y = coneZero _ from rfl, hl, hr1, hr2,
        castCh_zero, signAct_zero, castCh_zero, coneCh.zero_add]

private theorem coneZero_heq {a b : Int} (h : a = b) :
    HEq (coneZero a) (coneZero b) := by
  cases h; exact HEq.rfl

private theorem coneMul_unit_left {q : Int} (ν : ConeCarrier q) :
    HEq (coneMul (p := 0) (1 : Int) ν) ν := by
  match q with
  | 0 => exact heq_of_eq (Int.one_mul ν)
  | 1 => exact heq_of_eq (Int.one_mul ν)
  | Int.ofNat (k + 2) =>
    have h0 : (0 : Int) + Int.ofNat (k + 2) = Int.ofNat (k + 2) := Int.zero_add _
    cases ν; exact coneZero_heq h0
  | Int.negSucc k =>
    have h0 : (0 : Int) + Int.negSucc k = Int.negSucc k := Int.zero_add _
    cases ν; exact coneZero_heq h0

private theorem coneMul_unit_right {p : Int} (μ : ConeCarrier p) :
    HEq (coneMul (q := 0) μ (1 : Int)) μ := by
  match p with
  | 0 => exact heq_of_eq (Int.mul_one μ)
  | 1 => exact heq_of_eq (Int.mul_one μ)
  | Int.ofNat (k + 2) =>
    have h0 : Int.ofNat (k + 2) + (0 : Int) = Int.ofNat (k + 2) := Int.add_zero _
    cases μ; exact coneZero_heq h0
  | Int.negSucc k =>
    have h0 : Int.negSucc k + (0 : Int) = Int.negSucc k := Int.add_zero _
    cases μ; exact coneZero_heq h0

private theorem coneMul_assoc {p q s : Int}
    (μ : ConeCarrier p) (ν : ConeCarrier q) (ρ : ConeCarrier s) :
    HEq (coneMul (coneMul μ ν) ρ) (coneMul μ (coneMul ν ρ)) := by
  have hassoc : (p + q) + s = p + (q + s) := Int.add_assoc p q s
  match p, q, s with
  | 0, 0, 0 => exact heq_of_eq (Int.mul_assoc μ ν ρ)
  | 1, 0, 0 => exact heq_of_eq (Int.mul_assoc μ ν ρ)
  | 0, 1, 0 => exact heq_of_eq (Int.mul_assoc μ ν ρ)
  | 0, 0, 1 => exact heq_of_eq (Int.mul_assoc μ ν ρ)
  | 1, 1, 0 => exact coneZero_heq hassoc
  | 1, 0, 1 => exact coneZero_heq hassoc
  | 0, 1, 1 => exact coneZero_heq hassoc
  | 1, 1, 1 => exact coneZero_heq hassoc
  | Int.ofNat (_ + 2), _, _ =>
    rw [show coneMul μ ν = coneZero _ from rfl, coneMul_zero_left]
    exact coneZero_heq hassoc
  | Int.negSucc _, _, _ =>
    rw [show coneMul μ ν = coneZero _ from rfl, coneMul_zero_left]
    exact coneZero_heq hassoc
  | 0, Int.ofNat (_ + 2), _ =>
    rw [show coneMul μ ν = coneZero _ from rfl, coneMul_zero_left,
        show coneMul ν ρ = coneZero _ from rfl, coneMul_zero_right]
    exact coneZero_heq hassoc
  | 0, Int.negSucc _, _ =>
    rw [show coneMul μ ν = coneZero _ from rfl, coneMul_zero_left,
        show coneMul ν ρ = coneZero _ from rfl, coneMul_zero_right]
    exact coneZero_heq hassoc
  | 1, Int.ofNat (_ + 2), _ =>
    rw [show coneMul μ ν = coneZero _ from rfl, coneMul_zero_left,
        show coneMul ν ρ = coneZero _ from rfl, coneMul_zero_right]
    exact coneZero_heq hassoc
  | 1, Int.negSucc _, _ =>
    rw [show coneMul μ ν = coneZero _ from rfl, coneMul_zero_left,
        show coneMul ν ρ = coneZero _ from rfl, coneMul_zero_right]
    exact coneZero_heq hassoc
  | 0, 0, Int.ofNat (_ + 2) =>
    rw [show coneMul ν ρ = coneZero _ from rfl, coneMul_zero_right]
    exact coneZero_heq hassoc
  | 0, 0, Int.negSucc _ =>
    rw [show coneMul ν ρ = coneZero _ from rfl, coneMul_zero_right]
    exact coneZero_heq hassoc
  | 1, 0, Int.ofNat (_ + 2) =>
    rw [show coneMul ν ρ = coneZero _ from rfl, coneMul_zero_right]
    exact coneZero_heq hassoc
  | 1, 0, Int.negSucc _ =>
    rw [show coneMul ν ρ = coneZero _ from rfl, coneMul_zero_right]
    exact coneZero_heq hassoc
  | 0, 1, Int.ofNat (_ + 2) =>
    rw [show coneMul ν ρ = coneZero _ from rfl, coneMul_zero_right]
    exact coneZero_heq hassoc
  | 0, 1, Int.negSucc _ =>
    rw [show coneMul ν ρ = coneZero _ from rfl, coneMul_zero_right (q := 1 + Int.negSucc _) μ]
    exact coneZero_heq hassoc
  | 1, 1, Int.ofNat (_ + 2) =>
    rw [show coneMul ν ρ = coneZero _ from rfl, coneMul_zero_right]
    exact coneZero_heq hassoc
  | 1, 1, Int.negSucc _ =>
    rw [show coneMul ν ρ = coneZero _ from rfl, coneMul_zero_right (q := 1 + Int.negSucc _) μ]
    exact coneZero_heq hassoc

private theorem coneMul_par_assoc {p q s : Int}
    (μ : ConeCarrier p) (ν : ConeCarrier q) (ρ : ConeCarrier s) :
    HEq (coneMul (coneMul μ ν) ρ) (signAct (X := coneCh) (q * s) (coneMul (coneMul μ ρ) ν)) := by
  have hdeg : (p + q) + s = (p + s) + q := by omega
  match p, q, s with
  | 0, 0, 0 =>
    change HEq ((μ * ν) * ρ) ((μ * ρ) * ν)
    exact heq_of_eq (by rw [Int.mul_assoc, Int.mul_comm ν ρ, ← Int.mul_assoc])
  | 1, 0, 0 =>
    change HEq ((μ * ν) * ρ) ((μ * ρ) * ν)
    exact heq_of_eq (by rw [Int.mul_assoc, Int.mul_comm ν ρ, ← Int.mul_assoc])
  | 0, 1, 0 =>
    change HEq ((μ * ν) * ρ) ((μ * ρ) * ν)
    exact heq_of_eq (by rw [Int.mul_assoc, Int.mul_comm ν ρ, ← Int.mul_assoc])
  | 0, 0, 1 =>
    change HEq ((μ * ν) * ρ) ((μ * ρ) * ν)
    exact heq_of_eq (by rw [Int.mul_assoc, Int.mul_comm ν ρ, ← Int.mul_assoc])
  | 1, 1, 0 => exact coneZero_heq hdeg
  | 1, 0, 1 => exact coneZero_heq hdeg
  | 0, 1, 1 =>
    rw [show coneMul (coneMul μ ρ) ν = coneZero _ from rfl, signAct_zero]
    exact coneZero_heq hdeg
  | 1, 1, 1 =>
    rw [show coneMul (coneMul μ ρ) ν = coneZero _ from rfl, signAct_zero]
    exact coneZero_heq hdeg
  | Int.ofNat (_ + 2), _, _ =>
    rw [show coneMul μ ν = coneZero _ from rfl, coneMul_zero_left,
        show coneMul μ ρ = coneZero _ from rfl, coneMul_zero_left, signAct_zero]
    exact coneZero_heq hdeg
  | Int.negSucc _, _, _ =>
    rw [show coneMul μ ν = coneZero _ from rfl, coneMul_zero_left,
        show coneMul μ ρ = coneZero _ from rfl, coneMul_zero_left, signAct_zero]
    exact coneZero_heq hdeg
  | 0, Int.ofNat (_ + 2), _ =>
    rw [show coneMul μ ν = coneZero _ from rfl, coneMul_zero_left,
        show coneMul (coneMul μ ρ) ν = coneZero _ from by apply coneMul_eq_zero_of_ne_right <;> (simp only [Int.ofNat_eq_natCast]; omega), signAct_zero]
    exact coneZero_heq hdeg
  | 0, Int.negSucc _, _ =>
    rw [show coneMul μ ν = coneZero _ from rfl, coneMul_zero_left,
        show coneMul (coneMul μ ρ) ν = coneZero _ from by apply coneMul_eq_zero_of_ne_right <;> (simp only [Int.negSucc_eq]; omega), signAct_zero]
    exact coneZero_heq hdeg
  | 1, Int.ofNat (_ + 2), _ =>
    rw [show coneMul μ ν = coneZero _ from rfl, coneMul_zero_left,
        show coneMul (coneMul μ ρ) ν = coneZero _ from by apply coneMul_eq_zero_of_ne_right <;> (simp only [Int.ofNat_eq_natCast]; omega), signAct_zero]
    exact coneZero_heq hdeg
  | 1, Int.negSucc _, _ =>
    rw [show coneMul μ ν = coneZero _ from rfl, coneMul_zero_left,
        show coneMul (coneMul μ ρ) ν = coneZero _ from by apply coneMul_eq_zero_of_ne_right <;> (simp only [Int.negSucc_eq]; omega), signAct_zero]
    exact coneZero_heq hdeg
  | 0, 0, Int.ofNat (_ + 2) =>
    rw [show coneMul μ ρ = coneZero _ from rfl, coneMul_zero_left, signAct_zero]
    exact coneZero_heq hdeg
  | 0, 0, Int.negSucc _ =>
    rw [show coneMul μ ρ = coneZero _ from rfl, coneMul_zero_left, signAct_zero]
    exact coneZero_heq hdeg
  | 1, 0, Int.ofNat (_ + 2) =>
    rw [show coneMul μ ρ = coneZero _ from rfl, coneMul_zero_left, signAct_zero]
    exact coneZero_heq hdeg
  | 1, 0, Int.negSucc _ =>
    rw [show coneMul μ ρ = coneZero _ from rfl, coneMul_zero_left, signAct_zero]
    exact coneZero_heq hdeg
  | 0, 1, Int.ofNat (_ + 2) =>
    rw [show coneMul μ ρ = coneZero _ from rfl, coneMul_zero_left, signAct_zero]
    exact coneZero_heq hdeg
  | 0, 1, Int.negSucc _ =>
    rw [show coneMul μ ρ = coneZero _ from rfl, coneMul_zero_left, signAct_zero]
    exact coneZero_heq hdeg
  | 1, 1, Int.ofNat (_ + 2) =>
    rw [show coneMul μ ρ = coneZero _ from rfl, coneMul_zero_left, signAct_zero]
    exact coneZero_heq hdeg
  | 1, 1, Int.negSucc _ =>
    rw [show coneMul μ ρ = coneZero _ from rfl, coneMul_zero_left, signAct_zero]
    exact coneZero_heq hdeg

private abbrev diffOperad : DgOperad where
  arity _ := coneCh
  unit := (1 : Int)
  d_unit := rfl
  pcomp _ _ _ μ ν := coneMul μ ν
  pcomp_add_left _ := coneMul_add_left
  pcomp_add_right _ := coneMul_add_right
  pcomp_leibniz _ := coneMul_leibniz
  pcomp_unit_left := coneMul_unit_left
  pcomp_unit_right _ := coneMul_unit_right
  pcomp_seq_assoc _ _ := coneMul_assoc
  pcomp_par_assoc := by intros; exact coneMul_par_assoc _ _ _

private abbrev diffAlg : DgPAlg diffOperad where
  ch := coneCh
  act n {p} μ ds xs :=
    match n, ds, xs with
    | 0, ds, xs => castCh (a := p + ds ⟨0, Nat.zero_lt_succ 0⟩) (b := p + sumDeg ds) (by dsimp only [sumDeg]; omega) (coneMul μ (xs ⟨0, Nat.zero_lt_succ 0⟩))
    | _ + 1, _, _ => coneZero _
  act_add_op n {p} μ₁ μ₂ ds xs := by
    cases n with
    | zero =>
      dsimp only
      rw [coneMul_add_left, castCh_add]
    | succ _ =>
      exact (coneZero_add_self _).symm
  act_unit d0 x := by
    dsimp only
    have hcast : ∀ {a b : Int} (h : a = b) (u : coneCh.C a), HEq (castCh h u) u := by
      intro _ _ h _; cases h; exact HEq.rfl
    exact HEq.trans (hcast _ _) (coneMul_unit_left x)
  d_act n {p} μ ds xs := by
    cases n with
    | zero =>
      dsimp only [chFinSum]
      rw [show ∀ (u : ConeCarrier (p + sumDeg ds - 1)), coneAdd (coneZero (p + sumDeg ds - 1)) u = u from coneCh.zero_add]
      have hcast_d : ∀ {a b : Int} (h : a = b) (u : coneCh.C a),
          coneD b (castCh h u) = castCh (X := coneCh) (congrArg (fun t => t - 1) h) (coneD a u) := by
        intro _ _ h _; cases h; rfl
      have hcast_comp : ∀ {a b c : Int} (h1 : b = c) (h2 : a = b) (u : coneCh.C a),
          castCh h1 (castCh h2 u) = castCh (h2.trans h1) u := by
        intro _ _ _ h1 h2 _; cases h1; cases h2; rfl
      have hcast_sign : ∀ {a b : Int} (h : a = b) (k : Int) (u : coneCh.C a),
          signAct k (castCh h u) = castCh h (signAct k u) := by
        intro _ _ h k _; cases h; rfl
      rw [hcast_d]
      rw [show coneD (p + ds ⟨0, Nat.zero_lt_succ 0⟩) (coneMul μ (xs ⟨0, Nat.zero_lt_succ 0⟩)) =
            coneCh.d (p + ds ⟨0, Nat.zero_lt_succ 0⟩) (coneMul μ (xs ⟨0, Nat.zero_lt_succ 0⟩)) from rfl]
      rw [coneMul_leibniz, castCh_add, hcast_comp, hcast_comp,
          hcast_comp, hcast_sign, hcast_comp]
      have hsign0 : p + prefixDeg ds 0 = p := Int.add_zero p
      rw [hsign0]
      congr 1
    | succ m =>
      dsimp only
      change coneCh.d (p + sumDeg ds) (coneCh.zero (p + sumDeg ds)) =
        coneCh.add (castCh _ (coneCh.zero _))
          (chFinSum (m + 2) (fun k => castCh _ (signAct (p + prefixDeg ds k.val) (coneCh.zero _))))
      rw [ch_d_zero (X := coneCh), castCh_zero]
      rw [chFinSum_zero (m + 2) _ (fun _ => by rw [signAct_zero, castCh_zero])]
      exact (coneCh.zero_add _).symm

private theorem diffOperad_witness :
    ∃ (P : DgOperad) (A : DgPAlg P),
      (∃ (n : Nat) (k : Int) (μ : (P.arity n).C k),
        (P.arity n).d k μ ≠ (P.arity n).zero (k - 1)) ∧
      (∃ (k : Int) (x : A.ch.C k), A.ch.d k x ≠ A.ch.zero (k - 1)) := by
  refine ⟨diffOperad, diffAlg, ⟨0, 1, (1 : Int), ?_⟩, ⟨1, (1 : Int), ?_⟩⟩
  · intro h; change (1 : Int) = (0 : Int) at h; exact absurd h (by decide)
  · intro h; change (1 : Int) = (0 : Int) at h; exact absurd h (by decide)

/-! ### Part 4: Strict-to-`A_∞` Embedding & Non-Strict `A_∞`-Quasi-Isomorphism Separation -/

private theorem mul_zero_left (A : DgAssocAlg) {p q : Int} (y : A.ch.C q) :
    A.mul (A.ch.zero p) y = A.ch.zero (p + q) := by
  have h : A.ch.add (A.mul (A.ch.zero p) y) (A.mul (A.ch.zero p) y) =
      A.ch.add (A.mul (A.ch.zero p) y) (A.ch.zero (p + q)) := by
    rw [← A.mul_add_left, A.ch.zero_add, ch_add_zero]
  exact ch_add_left_cancel h

private theorem mul_zero_right (A : DgAssocAlg) {p q : Int} (x : A.ch.C p) :
    A.mul x (A.ch.zero q) = A.ch.zero (p + q) := by
  have h : A.ch.add (A.mul x (A.ch.zero q)) (A.mul x (A.ch.zero q)) =
      A.ch.add (A.mul x (A.ch.zero q)) (A.ch.zero (p + q)) := by
    rw [← A.mul_add_right, A.ch.zero_add, ch_add_zero]
  exact ch_add_left_cancel h

private def strictAInfFn {A B : DgAssocAlg} (g : DgAssocMor A B) :
    (n : Nat) → (ds : Fin (n + 1) → Int) → (∀ i : Fin (n + 1), A.ch.C (ds i)) →
    B.ch.C (sumDeg ds + (n : Int))
  | 0, ds, xs => castCh (a := ds ⟨0, Nat.zero_lt_succ 0⟩) (b := sumDeg ds + (0 : Int))
      (by dsimp only [sumDeg]; omega) (g.toChMap.toFun (ds ⟨0, Nat.zero_lt_succ 0⟩) (xs ⟨0, Nat.zero_lt_succ 0⟩))
  | _ + 1, _, _ => B.ch.zero _

private theorem strictAInfFn_succ {A B : DgAssocAlg} (g : DgAssocMor A B)
    (k : Nat) (hk : k ≠ 0) (ds : Fin (k + 1) → Int) (xs : ∀ i : Fin (k + 1), A.ch.C (ds i)) :
    strictAInfFn g k ds xs = B.ch.zero (sumDeg ds + (k : Int)) := by
  cases k with
  | zero => exact absurd rfl hk
  | succ _ => rfl

private theorem strictAInfFn_zero {A B : DgAssocAlg} (g : DgAssocMor A B)
    (ds : Fin (0 + 1) → Int) (xs : ∀ i : Fin (0 + 1), A.ch.C (ds i)) :
    strictAInfFn g 0 ds xs =
      castCh (by dsimp only [sumDeg]; omega) (g.toChMap.toFun (ds ⟨0, Nat.zero_lt_succ 0⟩) (xs ⟨0, Nat.zero_lt_succ 0⟩)) := rfl

private def strictToAInf {A B : DgAssocAlg} (g : DgAssocMor A B) : AInfMor A B where
  f := strictAInfFn g
  f_add_0 d0 x y := by
    dsimp only [strictAInfFn]
    rw [g.toChMap.map_add, castCh_add]
  stasheff_zero d0 x := by
    dsimp only [strictAInfFn]
    have hcast_d : ∀ {a b : Int} (h : a = b) (u : B.ch.C a),
        B.ch.d b (castCh h u) = castCh (congrArg (fun t => t - 1) h) (B.ch.d a u) := by
      intro _ _ h _; cases h; rfl
    have hcast_comp : ∀ {a b c : Int} (h1 : b = c) (h2 : a = b) (u : B.ch.C a),
        castCh h1 (castCh h2 u) = castCh (h2.trans h1) u := by
      intro _ _ _ h1 h2 _; cases h1; cases h2; rfl
    rw [hcast_d, ← g.toChMap.map_d, hcast_comp]
  stasheff_succ n ds xs := by
    cases n with
      | zero =>
        rw [strictAInfFn_succ g 1 (by omega), ch_d_zero]
        rw [chFinSum_zero 2 _ (fun _ => by rw [strictAInfFn_succ g 1 (by omega), signAct_zero, castCh_zero])]
        rw [ch_neg_zero, B.ch.zero_add]
        dsimp only [chFinSum]
        rw [B.ch.zero_add, B.ch.zero_add]
        rw [strictAInfFn_zero, strictAInfFn_zero, strictAInfFn_zero]
        have hsign2 : ((0 : Nat) - (0 : Nat) : Int) * prefixDeg ds (0 + 1) = 0 := by omega
        have hcast_comp : ∀ {a b c : Int} (h1 : b = c) (h2 : a = b) (u : B.ch.C a),
            castCh h1 (castCh h2 u) = castCh (h2.trans h1) u := by
          intro _ _ _ h1 h2 _; cases h1; cases h2; rfl
        have hcast_mul : ∀ {a₁ a₂ b₁ b₂ : Int} (h1 : a₁ = a₂) (h2 : b₁ = b₂)
            (u : B.ch.C a₁) (v : B.ch.C b₁),
            B.mul (castCh h1 u) (castCh h2 v) = castCh (by rw [h1, h2]) (B.mul u v) := by
          intro _ _ _ _ h1 h2 _ _; cases h1; cases h2; rfl
        have harg : (if h1 : (0 : Nat) < 0 then
              castCh (a := ds ⟨0, by omega⟩) (b := contractDeg ds ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)
                (by dsimp only [contractDeg]; rw [dif_pos h1]) (xs ⟨0, by omega⟩)
            else if h2 : (0 : Nat) = 0 then
              castCh (a := ds ⟨0, by omega⟩ + ds ⟨1, by omega⟩) (b := contractDeg ds ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)
                (by dsimp only [contractDeg]; rw [dif_neg h1, dif_pos h2])
                (A.mul (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩))
            else
              castCh (a := ds ⟨1, by omega⟩) (b := contractDeg ds ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)
                (by dsimp only [contractDeg]; rw [dif_neg h1, dif_neg h2])
                (xs ⟨1, by omega⟩)) =
            castCh (a := ds ⟨0, by omega⟩ + ds ⟨1, by omega⟩) (b := contractDeg ds ⟨0, Nat.zero_lt_succ 0⟩ ⟨0, Nat.zero_lt_succ 0⟩)
              (by dsimp only [contractDeg]; rw [dif_neg (Nat.not_lt_zero 0), dif_pos rfl])
              (A.mul (xs ⟨0, by omega⟩) (xs ⟨1, by omega⟩)) := by
          rw [dif_neg (Nat.not_lt_zero 0), dif_pos rfl]
        rw [harg, castCh_map, g.map_mul]
        have hs1 : ∀ {m : Int} (u : B.ch.C m), signAct (prefixDeg ds 0 + ((0 : Nat) : Int)) u = u := fun _ => rfl
        have hs2 : ∀ {m : Int} (u : B.ch.C m), signAct (((0 : Nat) - (0 : Nat) : Int) * prefixDeg ds (0 + 1)) u = u := by
          intro _ u; rw [hsign2]; rfl
        rw [hs1, hs2, hcast_comp, hcast_comp, hcast_mul, hcast_comp]
        exact (B.ch.add_neg _).symm
      | succ m =>
        rw [strictAInfFn_succ g (m + 2) (by omega), ch_d_zero]
        rw [chFinSum_zero (m + 3) _ (fun _ => by rw [strictAInfFn_succ g (m + 2) (by omega), signAct_zero, castCh_zero])]
        rw [ch_neg_zero, B.ch.zero_add]
        rw [chFinSum_zero (m + 2) _ (fun _ => by rw [strictAInfFn_succ g (m + 1) (by omega), signAct_zero, castCh_zero])]
        rw [chFinSum_zero (m + 2) _ (fun p => by
          by_cases hp : p.val = 0
          · rw [strictAInfFn_succ g (m + 1 - p.val) (by omega), mul_zero_right, signAct_zero, castCh_zero]
          · rw [strictAInfFn_succ g p.val hp, mul_zero_left, signAct_zero, castCh_zero])]
        rw [ch_neg_zero, B.ch.zero_add]

private theorem strictToAInf_linPart {A B : DgAssocAlg} (g : DgAssocMor A B) :
    ainfLinPart (strictToAInf g) = g.toChMap := by
  have hfun : (ainfLinPart (strictToAInf g)).toFun = g.toChMap.toFun := by
    funext n x
    dsimp only [ainfLinPart, strictToAInf, strictAInfFn]
    have hcast_comp : ∀ {a b c : Int} (h1 : b = c) (h2 : a = b) (u : B.ch.C a),
        castCh h1 (castCh h2 u) = castCh (h2.trans h1) u := by
      intro _ _ _ h1 h2 _; cases h1; cases h2; rfl
    rw [hcast_comp]
    rfl
  cases h1 : ainfLinPart (strictToAInf g) with | mk f1 a1 d1 =>
  cases h2 : g.toChMap with | mk f2 a2 d2 =>
  rw [h1, h2] at hfun
  dsimp only at hfun
  subst hfun
  rfl

-- Explicit separation witness: algA (x^2 = y, d z = y) and algB (e^2 = 0, d = 0)

private abbrev AlgACarrier : Int → Type 0
  | Int.ofNat 0 => Int × Int
  | Int.ofNat 1 => Int
  | Int.ofNat (_ + 2) => PUnit
  | Int.negSucc _ => PUnit

private theorem algA_eq_of_ne {m : Int} (h0 : m ≠ 0) (h1 : m ≠ 1) (x y : AlgACarrier m) : x = y := by
  cases m with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl h0
    | succ k' =>
      cases k' with
      | zero => exact absurd rfl h1
      | succ _ => cases x; cases y; rfl
  | negSucc _ => cases x; cases y; rfl

private def algAZero : (n : Int) → AlgACarrier n
  | 0 => ((0 : Int), (0 : Int))
  | 1 => (0 : Int)
  | Int.ofNat (_ + 2) => PUnit.unit
  | Int.negSucc _ => PUnit.unit

private def algAAdd : {n : Int} → AlgACarrier n → AlgACarrier n → AlgACarrier n
  | 0, (a₁, b₁), (a₂, b₂) => (a₁ + a₂, b₁ + b₂)
  | 1, z₁, z₂ => z₁ + z₂
  | Int.ofNat (_ + 2), _, _ => PUnit.unit
  | Int.negSucc _, _, _ => PUnit.unit

private def algANeg : {n : Int} → AlgACarrier n → AlgACarrier n
  | 0, (a, b) => (-a, -b)
  | 1, z => -z
  | Int.ofNat (_ + 2), _ => PUnit.unit
  | Int.negSucc _, _ => PUnit.unit

private def algAD : (n : Int) → AlgACarrier n → AlgACarrier (n - 1)
  | 1, z => ((0 : Int), z)
  | 0, _ => PUnit.unit
  | Int.ofNat (_ + 2), _ => algAZero _
  | Int.negSucc _, _ => PUnit.unit

private abbrev algACh : ChComplex where
  C := AlgACarrier
  zero := algAZero
  add := algAAdd
  neg := algANeg
  add_assoc {n} x y z := by
    match n with
    | 0 =>
      rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩; rcases z with ⟨a₃, b₃⟩
      exact Prod.ext (Int.add_assoc a₁ a₂ a₃) (Int.add_assoc b₁ b₂ b₃)
    | 1 => exact Int.add_assoc x y z
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl
  zero_add {n} x := by
    match n with
    | 0 => rcases x with ⟨a, b⟩; exact Prod.ext (Int.zero_add a) (Int.zero_add b)
    | 1 => exact Int.zero_add x
    | Int.ofNat (_ + 2) => cases x; rfl
    | Int.negSucc _ => cases x; rfl
  add_comm {n} x y := by
    match n with
    | 0 =>
      rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩
      exact Prod.ext (Int.add_comm a₁ a₂) (Int.add_comm b₁ b₂)
    | 1 => exact Int.add_comm x y
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl
  add_neg {n} x := by
    match n with
    | 0 => rcases x with ⟨a, b⟩; exact Prod.ext (Int.add_right_neg a) (Int.add_right_neg b)
    | 1 => exact Int.add_right_neg x
    | Int.ofNat (_ + 2) => rfl
    | Int.negSucc _ => rfl
  d := algAD
  d_add {n} x y := by
    match n with
    | 1 => rfl
    | 0 => rfl
    | Int.ofNat (k + 2) =>
      match k with
      | 0 => exact (Int.add_zero (0 : Int)).symm
      | _ + 1 => apply algA_eq_of_ne <;> (simp only [Int.ofNat_eq_natCast]; omega)
    | Int.negSucc _ => rfl
  d_sq {n} x := by
    match n with
    | 1 => rfl
    | 0 => rfl
    | Int.ofNat (k + 2) =>
      match k with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => apply algA_eq_of_ne <;> (simp only [Int.ofNat_eq_natCast]; omega)
    | Int.negSucc _ => rfl

private def algAMul : {p q : Int} → AlgACarrier p → AlgACarrier q → AlgACarrier (p + q)
  | 0, 0, (a₁, _), (a₂, _) => ((0 : Int), a₁ * a₂)
  | Int.ofNat (_ + 1), _, _, _ => algAZero _
  | Int.negSucc _, _, _, _ => algAZero _
  | 0, Int.ofNat (_ + 1), _, _ => algAZero _
  | 0, Int.negSucc _, _, _ => algAZero _

private theorem algAZero_add_self (n : Int) : algAAdd (algAZero n) (algAZero n) = algAZero n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | Int.ofNat (_ + 2) => rfl
  | Int.negSucc _ => rfl

private theorem algAZero_heq {a b : Int} (h : a = b) : HEq (algAZero a) (algAZero b) := by
  cases h; exact HEq.rfl

private theorem algAMul_eq_zero_of_ne_left {p q : Int} (hp : p ≠ 0)
    (x : AlgACarrier p) (y : AlgACarrier q) : algAMul x y = algAZero (p + q) := by
  cases p with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl hp
    | succ _ => rfl
  | negSucc _ => rfl

private theorem algAMul_eq_zero_of_ne_right {p q : Int} (hq : q ≠ 0)
    (x : AlgACarrier p) (y : AlgACarrier q) : algAMul x y = algAZero (p + q) := by
  cases p with
  | ofNat k =>
    cases k with
    | zero =>
      cases q with
      | ofNat m =>
        cases m with
        | zero => exact absurd rfl hq
        | succ _ => rfl
      | negSucc _ => rfl
    | succ _ => rfl
  | negSucc _ => rfl

private theorem algAMul_zero_left {p q : Int} (y : AlgACarrier q) :
    algAMul (algAZero p) y = algAZero (p + q) := by
  match p, q with
  | 0, 0 => rcases y with ⟨c, _⟩; exact Prod.ext rfl (Int.zero_mul c)
  | Int.ofNat (_ + 1), _ => rfl
  | Int.negSucc _, _ => rfl
  | 0, Int.ofNat (_ + 1) => rfl
  | 0, Int.negSucc _ => rfl

private theorem algAMul_zero_right {p q : Int} (x : AlgACarrier p) :
    algAMul x (algAZero q) = algAZero (p + q) := by
  match p, q with
  | 0, 0 => rcases x with ⟨a, _⟩; exact Prod.ext rfl (Int.mul_zero a)
  | Int.ofNat (_ + 1), _ => rfl
  | Int.negSucc _, _ => rfl
  | 0, Int.ofNat (_ + 1) => rfl
  | 0, Int.negSucc _ => rfl

private abbrev algA : DgAssocAlg where
  ch := algACh
  mul := algAMul
  mul_add_left {p q} x₁ x₂ y := by
    match p, q with
    | 0, 0 =>
      rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩; rcases y with ⟨c, d⟩
      exact Prod.ext rfl (Int.add_mul a₁ a₂ c)
    | Int.ofNat (_ + 1), _ => exact (algAZero_add_self _).symm
    | Int.negSucc _, _ => exact (algAZero_add_self _).symm
    | 0, Int.ofNat (_ + 1) => dsimp only [algAMul]; exact (algAZero_add_self _).symm
    | 0, Int.negSucc _ => dsimp only [algAMul]; exact (algAZero_add_self _).symm
  mul_add_right {p q} x y₁ y₂ := by
    match p, q with
    | 0, 0 =>
      rcases x with ⟨a, b⟩; rcases y₁ with ⟨c₁, d₁⟩; rcases y₂ with ⟨c₂, d₂⟩
      exact Prod.ext rfl (Int.mul_add a c₁ c₂)
    | Int.ofNat (_ + 1), _ => exact (algAZero_add_self _).symm
    | Int.negSucc _, _ => exact (algAZero_add_self _).symm
    | 0, Int.ofNat (_ + 1) => dsimp only [algAMul]; exact (algAZero_add_self _).symm
    | 0, Int.negSucc _ => dsimp only [algAMul]; exact (algAZero_add_self _).symm
  mul_assoc {p q r} x y z := by
    have ha : (p + q) + r = p + (q + r) := Int.add_assoc p q r
    match p, q, r with
    | 0, 0, 0 =>
      rcases x with ⟨a, _⟩; rcases y with ⟨b, _⟩; rcases z with ⟨c, _⟩
      exact heq_of_eq (Prod.ext rfl (by change (0 : Int) * c = a * (0 : Int); rw [Int.zero_mul, Int.mul_zero]))
    | Int.ofNat (_ + 1), _, _ =>
      rw [show algAMul x y = algAZero _ from rfl, algAMul_zero_left,
          show algAMul x (algAMul y z) = algAZero _ from rfl]
      exact algAZero_heq ha
    | Int.negSucc a, b, c =>
      rw [show algAMul (p := Int.negSucc a) (q := b) x y = algAZero _ from rfl, algAMul_zero_left,
          show algAMul (p := Int.negSucc a) (q := b + c) x (algAMul y z) = algAZero _ from rfl]
      exact algAZero_heq ha
    | 0, Int.ofNat (k + 1), c =>
      rw [show algAMul (p := 0) (q := Int.ofNat (k + 1)) x y = algAZero _ from rfl, algAMul_zero_left,
          show algAMul (p := Int.ofNat (k + 1)) (q := c) y z = algAZero _ from rfl, algAMul_zero_right]
      exact algAZero_heq ha
    | 0, Int.negSucc a, c =>
      rw [show algAMul (p := 0) (q := Int.negSucc a) x y = algAZero _ from rfl, algAMul_zero_left,
          show algAMul (p := Int.negSucc a) (q := c) y z = algAZero _ from rfl, algAMul_zero_right]
      exact algAZero_heq ha
    | 0, 0, Int.ofNat (k + 1) =>
      have h1 : algAMul (algAMul x y) z = algAZero ((0 + 0) + Int.ofNat (k + 1)) := by
        apply algAMul_eq_zero_of_ne_right; simp only [Int.ofNat_eq_natCast]; omega
      have h2 : algAMul y z = algAZero (0 + Int.ofNat (k + 1)) := rfl
      have h3 : algAMul x (algAZero (0 + Int.ofNat (k + 1))) = algAZero (0 + (0 + Int.ofNat (k + 1))) := by
        apply algAMul_eq_zero_of_ne_right; simp only [Int.ofNat_eq_natCast]; omega
      rw [h1, h2, h3]
      exact algAZero_heq ha
    | 0, 0, Int.negSucc k =>
      have h1 : algAMul (algAMul x y) z = algAZero ((0 + 0) + Int.negSucc k) := by
        apply algAMul_eq_zero_of_ne_right; simp only [Int.negSucc_eq]; omega
      have h2 : algAMul y z = algAZero (0 + Int.negSucc k) := rfl
      have h3 : algAMul x (algAZero (0 + Int.negSucc k)) = algAZero (0 + (0 + Int.negSucc k)) := by
        apply algAMul_eq_zero_of_ne_right; simp only [Int.negSucc_eq]; omega
      rw [h1, h2, h3]
      exact algAZero_heq ha
  d_mul {p q} x y := by
    match p, q with
    | 0, 0 => rfl
    | 1, 0 =>
      rcases y with ⟨a, b⟩
      change ((0 : Int), (0 : Int)) = algAAdd (n := 0) ((0 : Int), 0 * a) ((0 : Int), (0 : Int))
      rw [Int.zero_mul]; rfl
    | 0, 1 =>
      rcases x with ⟨a, b⟩
      change ((0 : Int), (0 : Int)) = algAAdd (n := 0) ((0 : Int), (0 : Int)) ((0 : Int), a * 0)
      rw [Int.mul_zero]; rfl
    | Int.ofNat (k + 2), q =>
      have hxy : algAMul (p := Int.ofNat (k + 2)) (q := q) x y = algAZero _ := rfl
      have hl : algACh.d (Int.ofNat (k + 2) + q) (algAZero _) = algAZero _ := ch_d_zero _
      have hr1 : algAMul (p := Int.ofNat (k + 2) - 1) (algAD (Int.ofNat (k + 2)) x) y = algAZero _ := by
        apply algAMul_eq_zero_of_ne_left; simp only [Int.ofNat_eq_natCast]; omega
      have hr2 : algAMul (p := Int.ofNat (k + 2)) x (algAD q y) = algAZero _ := by
        apply algAMul_eq_zero_of_ne_left; simp only [Int.ofNat_eq_natCast]; omega
      rw [hxy, hl, hr1, hr2, castCh_zero, signAct_zero, castCh_zero, algACh.zero_add]
    | Int.negSucc k, q =>
      have hxy : algAMul (p := Int.negSucc k) (q := q) x y = algAZero _ := rfl
      have hl : algACh.d (Int.negSucc k + q) (algAZero _) = algAZero _ := ch_d_zero _
      have hr1 : algAMul (p := Int.negSucc k - 1) (algAD (Int.negSucc k) x) y = algAZero _ := by
        apply algAMul_eq_zero_of_ne_left; simp only [Int.negSucc_eq]; omega
      have hr2 : algAMul (p := Int.negSucc k) x (algAD q y) = algAZero _ := by
        apply algAMul_eq_zero_of_ne_left; simp only [Int.negSucc_eq]; omega
      rw [hxy, hl, hr1, hr2, castCh_zero, signAct_zero, castCh_zero, algACh.zero_add]
    | 1, Int.ofNat (k + 1) =>
      have hxy : algAMul (p := 1) (q := Int.ofNat (k + 1)) x y = algAZero _ := rfl
      have hl : algACh.d (1 + Int.ofNat (k + 1)) (algAZero _) = algAZero _ := ch_d_zero _
      have hr1 : algAMul (p := 1 - 1) (q := Int.ofNat (k + 1)) (algAD 1 x) y = algAZero _ := by
        apply algAMul_eq_zero_of_ne_right; simp only [Int.ofNat_eq_natCast]; omega
      have hr2 : algAMul (p := 1) x (algAD (Int.ofNat (k + 1)) y) = algAZero _ := by
        apply algAMul_eq_zero_of_ne_left; omega
      rw [hxy, hl, hr1, hr2, castCh_zero, signAct_zero, castCh_zero, algACh.zero_add]
    | 1, Int.negSucc k =>
      have hxy : algAMul (p := 1) (q := Int.negSucc k) x y = algAZero _ := rfl
      have hl : algACh.d (1 + Int.negSucc k) (algAZero _) = algAZero _ := ch_d_zero _
      have hr1 : algAMul (p := 1 - 1) (q := Int.negSucc k) (algAD 1 x) y = algAZero _ := by
        apply algAMul_eq_zero_of_ne_right; simp only [Int.negSucc_eq]; omega
      have hr2 : algAMul (p := 1) x (algAD (Int.negSucc k) y) = algAZero _ := by
        apply algAMul_eq_zero_of_ne_left; omega
      rw [hxy, hl, hr1, hr2, castCh_zero, signAct_zero, castCh_zero, algACh.zero_add]
    | 0, Int.ofNat (k + 2) =>
      have hxy : algAMul (p := 0) (q := Int.ofNat (k + 2)) x y = algAZero _ := rfl
      have hl : algACh.d (0 + Int.ofNat (k + 2)) (algAZero _) = algAZero _ := ch_d_zero _
      have hr1 : algAMul (p := 0 - 1) (q := Int.ofNat (k + 2)) (algAD 0 x) y = algAZero _ := by
        apply algAMul_eq_zero_of_ne_left; omega
      have hr2 : algAMul (p := 0) (q := Int.ofNat (k + 2) - 1) x (algAD (Int.ofNat (k + 2)) y) = algAZero _ := by
        apply algAMul_eq_zero_of_ne_right; simp only [Int.ofNat_eq_natCast]; omega
      rw [hxy, hl, hr1, hr2, castCh_zero, signAct_zero, castCh_zero, algACh.zero_add]
    | 0, Int.negSucc k =>
      have hxy : algAMul (p := 0) (q := Int.negSucc k) x y = algAZero _ := rfl
      have hl : algACh.d (0 + Int.negSucc k) (algAZero (0 + Int.negSucc k)) = algAZero (0 + Int.negSucc k - 1) := ch_d_zero (X := algACh) _
      have hr1 : algAMul (p := 0 - 1) (q := Int.negSucc k) (algAD 0 x) y = algAZero _ := by
        apply algAMul_eq_zero_of_ne_left; omega
      have hr2 : algAMul (p := 0) (q := Int.negSucc k - 1) x (algAD (Int.negSucc k) y) = algAZero _ := by
        apply algAMul_eq_zero_of_ne_right; simp only [Int.negSucc_eq]; omega
      rw [hxy, hl, hr1, hr2, castCh_zero, signAct_zero, castCh_zero, algACh.zero_add]

private abbrev AlgBCarrier : Int → Type 0
  | Int.ofNat 0 => Int
  | Int.ofNat (_ + 1) => PUnit
  | Int.negSucc _ => PUnit

private theorem algB_eq_of_ne {m : Int} (h0 : m ≠ 0) (x y : AlgBCarrier m) : x = y := by
  cases m with
  | ofNat k =>
    cases k with
    | zero => exact absurd rfl h0
    | succ _ => cases x; cases y; rfl
  | negSucc _ => cases x; cases y; rfl

private def algBZero : (n : Int) → AlgBCarrier n
  | 0 => (0 : Int)
  | Int.ofNat (_ + 1) => PUnit.unit
  | Int.negSucc _ => PUnit.unit

private def algBAdd : {n : Int} → AlgBCarrier n → AlgBCarrier n → AlgBCarrier n
  | 0, a, b => a + b
  | Int.ofNat (_ + 1), _, _ => PUnit.unit
  | Int.negSucc _, _, _ => PUnit.unit

private def algBNeg : {n : Int} → AlgBCarrier n → AlgBCarrier n
  | 0, a => -a
  | Int.ofNat (_ + 1), _ => PUnit.unit
  | Int.negSucc _, _ => PUnit.unit

private abbrev algBCh : ChComplex where
  C := AlgBCarrier
  zero := algBZero
  add := algBAdd
  neg := algBNeg
  add_assoc {n} x y z := by
    match n with
    | 0 => exact Int.add_assoc x y z
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl
  zero_add {n} x := by
    match n with
    | 0 => exact Int.zero_add x
    | Int.ofNat (_ + 1) => cases x; rfl
    | Int.negSucc _ => cases x; rfl
  add_comm {n} x y := by
    match n with
    | 0 => exact Int.add_comm x y
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl
  add_neg {n} x := by
    match n with
    | 0 => exact Int.add_right_neg x
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl
  d n _ := algBZero (n - 1)
  d_add {n} _ _ := by
    match n - 1 with
    | 0 => rfl
    | Int.ofNat (_ + 1) => rfl
    | Int.negSucc _ => rfl
  d_sq _ := rfl

private theorem algBZero_add_self (n : Int) : algBAdd (algBZero n) (algBZero n) = algBZero n := by
  match n with
  | 0 => rfl
  | Int.ofNat (_ + 1) => rfl
  | Int.negSucc _ => rfl

private theorem algBZero_heq {a b : Int} (h : a = b) : HEq (algBZero a) (algBZero b) := by
  cases h; exact HEq.rfl

private abbrev algB : DgAssocAlg where
  ch := algBCh
  mul _ _ := algBZero _
  mul_add_left _ _ _ := (algBZero_add_self _).symm
  mul_add_right _ _ _ := (algBZero_add_self _).symm
  mul_assoc {p q r} _ _ _ := algBZero_heq (Int.add_assoc p q r)
  d_mul _ _ := by
    rw [castCh_zero, signAct_zero, castCh_zero]
    exact (algBZero_add_self _).symm

private def strictP : DgAssocMor algA algB where
  toChMap :=
    { toFun := fun n =>
        match n with
        | 0 => fun (a, _) => a
        | Int.ofNat (_ + 1) => fun _ => PUnit.unit
        | Int.negSucc _ => fun _ => PUnit.unit
      map_add := fun {n} x y => by
        match n with
        | 0 => rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩; rfl
        | Int.ofNat (_ + 1) => rfl
        | Int.negSucc _ => rfl
      map_d := fun {n} x => by
        match n with
        | 1 => rfl
        | 0 => rfl
        | Int.ofNat (k + 2) =>
          match k with
          | 0 => rfl
          | _ + 1 => apply algB_eq_of_ne; simp only [Int.ofNat_eq_natCast]; omega
        | Int.negSucc _ => rfl }
  map_mul {p q} x y := by
    match p, q with
    | 0, 0 => rcases x with ⟨a₁, b₁⟩; rcases y with ⟨a₂, b₂⟩; rfl
    | Int.ofNat (k + 1), q' =>
      have h0 : algA.mul (p := Int.ofNat (k + 1)) (q := q') x y = algAZero _ := rfl
      rw [h0]
      exact ch_map_zero _ _
    | Int.negSucc k, q' =>
      have h0 : algA.mul (p := Int.negSucc k) (q := q') x y = algAZero _ := rfl
      rw [h0]
      exact ch_map_zero _ _
    | 0, Int.ofNat (_ + 1) => rfl
    | 0, Int.negSucc _ => rfl

private theorem strictP_qiso : IsQuasiIso strictP.toChMap := by
  intro n
  match n with
  | 0 =>
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨a, b⟩, _⟩ ⟨_, hy⟩
      have ha : a = 0 := hy.symm
      subst ha
      exact ⟨b, rfl⟩
    · rintro ⟨a, _⟩
      refine ⟨⟨(a, (0 : Int)), rfl⟩, ⟨PUnit.unit, ?_⟩⟩
      exact (Int.add_right_neg a).symm
  | 1 =>
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩ _
      have hz0 : z = 0 := congrArg Prod.snd hz
      subst hz0
      exact ⟨PUnit.unit, rfl⟩
    · rintro ⟨u, _⟩
      cases u
      exact ⟨⟨(0 : Int), rfl⟩, ⟨PUnit.unit, rfl⟩⟩
  | Int.ofNat (k + 2) =>
    refine ⟨?_, ?_⟩
    · rintro ⟨u, _⟩ _; cases u; exact ⟨PUnit.unit, rfl⟩
    · rintro ⟨u, _⟩; cases u; exact ⟨⟨PUnit.unit, rfl⟩, ⟨PUnit.unit, rfl⟩⟩
  | Int.negSucc k =>
    refine ⟨?_, ?_⟩
    · rintro ⟨u, _⟩ _; cases u; exact ⟨algAZero _, Subsingleton.elim _ _⟩
    · rintro ⟨u, _⟩; cases u; exact ⟨⟨PUnit.unit, rfl⟩, ⟨algBZero _, Subsingleton.elim _ _⟩⟩

private def ainfPhiF : (n : Nat) → (ds : Fin (n + 1) → Int) →
    (∀ i : Fin (n + 1), algB.ch.C (ds i)) → algA.ch.C (sumDeg ds + (n : Int))
  | 0, ds, xs =>
    if h : ds ⟨0, Nat.zero_lt_succ 0⟩ = 0 then
      castCh (a := 0) (b := sumDeg ds + (0 : Int)) (by dsimp only [sumDeg]; omega)
        ((castCh h (xs ⟨0, Nat.zero_lt_succ 0⟩), (0 : Int)) : algA.ch.C 0)
    else algAZero _
  | 1, ds, xs =>
    if h : ds ⟨0, by omega⟩ = 0 ∧ ds ⟨1, by omega⟩ = 0 then
      castCh (a := 1) (b := sumDeg ds + (1 : Int)) (by
        have hsd : sumDeg ds = ds ⟨0, by omega⟩ + ds ⟨1, by omega⟩ := by
          change 0 + ds ⟨0, by omega⟩ + ds ⟨1, by omega⟩ = _; omega
        omega)
        ((-(castCh h.1 (xs ⟨0, by omega⟩) * castCh h.2 (xs ⟨1, by omega⟩))) : algA.ch.C 1)
    else algAZero _
  | _ + 2, _, _ => algAZero _

private theorem ainfPhiF_mul_zero (k1 k2 : Nat) (hk : k1 + k2 ≥ 1)
    (ds1 : Fin (k1 + 1) → Int) (xs1 : ∀ i, algB.ch.C (ds1 i))
    (ds2 : Fin (k2 + 1) → Int) (xs2 : ∀ i, algB.ch.C (ds2 i)) :
    algA.mul (ainfPhiF k1 ds1 xs1) (ainfPhiF k2 ds2 xs2) = algAZero _ := by
  match k1, k2 with
  | 0, 0 => omega
  | 0, 1 =>
    dsimp only [ainfPhiF]
    by_cases hc : ds2 ⟨0, by omega⟩ = 0 ∧ ds2 ⟨1, by omega⟩ = 0
    · apply algAMul_eq_zero_of_ne_right
      have hsd : sumDeg ds2 = 0 + ds2 ⟨0, by omega⟩ + ds2 ⟨1, by omega⟩ := rfl
      omega
    · rw [dif_neg hc]; exact algAMul_zero_right _
  | 1, _ =>
    dsimp only [ainfPhiF]
    by_cases hc : ds1 ⟨0, by omega⟩ = 0 ∧ ds1 ⟨1, by omega⟩ = 0
    · apply algAMul_eq_zero_of_ne_left
      have hsd : sumDeg ds1 = 0 + ds1 ⟨0, by omega⟩ + ds1 ⟨1, by omega⟩ := rfl
      omega
    · rw [dif_neg hc]; exact algAMul_zero_left _
  | _ + 2, _ => exact algAMul_zero_left _
  | _, _ + 2 => exact algAMul_zero_right _

private theorem ainfPhiF_zero
    (ds : Fin (0 + 1) → Int) (xs : ∀ i : Fin (0 + 1), algB.ch.C (ds i)) :
    ainfPhiF 0 ds xs =
      (if h : ds ⟨0, Nat.zero_lt_succ 0⟩ = 0 then
        castCh (X := algACh) (a := 0) (by dsimp only [sumDeg]; omega)
          ((castCh (X := algBCh) h (xs ⟨0, Nat.zero_lt_succ 0⟩), (0 : Int)) : algACh.C 0)
      else algAZero (sumDeg ds + (0 : Int))) := rfl

private theorem ainfPhiF_one
    (ds : Fin (1 + 1) → Int) (xs : ∀ i : Fin (1 + 1), algB.ch.C (ds i)) :
    ainfPhiF 1 ds xs =
      (if h : ds ⟨0, by omega⟩ = 0 ∧ ds ⟨1, by omega⟩ = 0 then
        castCh (X := algACh) (a := 1) (by dsimp only [sumDeg]; omega)
          ((-(castCh (X := algBCh) h.1 (xs ⟨0, by omega⟩) * castCh (X := algBCh) h.2 (xs ⟨1, by omega⟩))) : algACh.C 1)
      else algAZero (sumDeg ds + (1 : Int))) := rfl

private def ainfPhi : AInfMor algB algA where
  f := ainfPhiF
  f_add_0 d0 x y := by
    dsimp only [ainfPhiF]
    by_cases h : d0 = 0
    · subst h
      simp only [↓reduceDIte]
      dsimp only [castCh]
      rfl
    · simp only [dif_neg h]
      exact (algAZero_add_self _).symm
  stasheff_zero d0 x := by
    dsimp only [ainfPhiF]
    by_cases h : d0 = 0
    · subst h
      rw [dif_pos rfl, dif_neg (by decide : ¬ ((0 : Int) - 1 = 0))]
      rfl
    · rw [dif_neg h]
      change algACh.d _ (algACh.zero _) = _
      rw [ch_d_zero (X := algACh)]
      by_cases h1 : d0 - 1 = 0
      · have hd1 : d0 = 1 := by omega
        subst hd1
        rw [dif_pos h1]
        rfl
      · rw [dif_neg h1, castCh_zero]
  stasheff_succ n ds xs := by
    cases n with
    | zero =>
      rw [chFinSum_zero (0 + 2) _ (fun k => by
        dsimp only [ainfPhiF]
        by_cases hc : (if (0 : Nat) = k.val then ds ⟨0, by omega⟩ - 1 else ds ⟨0, by omega⟩) = 0 ∧
            (if (1 : Nat) = k.val then ds ⟨1, by omega⟩ - 1 else ds ⟨1, by omega⟩) = 0
        · rw [dif_pos hc]
          have hcomp : ∀ {a b c : Int} (h1 : b = c) (h2 : a = b) (u : algB.ch.C a),
              castCh h1 (castCh h2 u) = castCh (h2.trans h1) u := by
            intro _ _ _ h1 h2 _; cases h1; cases h2; rfl
          rcases k with ⟨kv, hkv⟩
          match kv with
          | 0 =>
            rw [dif_pos rfl, hcomp]
            change castCh (X := algACh) _ (signAct (X := algACh) _ (castCh (X := algACh) (a := 1) _ ((-(castCh (X := algBCh) _ (algBCh.zero _) * _) : Int) : algACh.C 1))) = _
            rw [castCh_zero (X := algBCh)]
            have hmul0 : ∀ (y : Int), (-((0 : Int) * y) : Int) = 0 := fun y => by rw [Int.zero_mul]; rfl
            rw [show (-(algBCh.zero 0 * _) : algACh.C 1) = algACh.zero 1 from hmul0 _,
                castCh_zero, signAct_zero, castCh_zero]
          | 1 =>
            rw [dif_pos rfl, hcomp]
            change castCh (X := algACh) _ (signAct (X := algACh) _ (castCh (X := algACh) (a := 1) _ ((-(_ * castCh (X := algBCh) _ (algBCh.zero _)) : Int) : algACh.C 1))) = _
            rw [castCh_zero (X := algBCh)]
            have hmul0 : ∀ (x : Int), (-(x * (0 : Int)) : Int) = 0 := fun x => by rw [Int.mul_zero]; rfl
            rw [show (-(_ * algBCh.zero 0) : algACh.C 1) = algACh.zero 1 from hmul0 _,
                castCh_zero, signAct_zero, castCh_zero]
        · rw [dif_neg hc, signAct_zero, castCh_zero])]
      rw [ch_neg_zero, ch_add_zero]
      rw [chFinSum_zero (0 + 1) _ (fun j => by
        have hj : j.val = 0 := by omega
        dsimp only [ainfPhiF]
        by_cases hc : contractDeg ds j ⟨0, Nat.zero_lt_succ 0⟩ = 0
        · rw [dif_pos hc]
          have harg : (if h1 : (0 : Nat) < j.val then
              castCh (a := ds ⟨0, by omega⟩) (b := contractDeg ds j ⟨0, Nat.zero_lt_succ 0⟩)
                (by dsimp only [contractDeg]; rw [dif_pos h1]) (xs ⟨0, by omega⟩)
            else if h2 : (0 : Nat) = j.val then
              castCh (a := ds ⟨j.val, by omega⟩ + ds ⟨j.val + 1, by omega⟩) (b := contractDeg ds j ⟨0, Nat.zero_lt_succ 0⟩)
                (by dsimp only [contractDeg]; rw [dif_neg h1, dif_pos h2])
                (algB.mul (xs ⟨j.val, by omega⟩) (xs ⟨j.val + 1, by omega⟩))
            else
              castCh (a := ds ⟨1, by omega⟩) (b := contractDeg ds j ⟨0, Nat.zero_lt_succ 0⟩)
                (by dsimp only [contractDeg]; rw [dif_neg h1, dif_neg h2])
                (xs ⟨1, by omega⟩)) =
            castCh (a := ds ⟨j.val, by omega⟩ + ds ⟨j.val + 1, by omega⟩) (b := contractDeg ds j ⟨0, Nat.zero_lt_succ 0⟩)
              (by dsimp only [contractDeg]; rw [dif_neg (by omega), dif_pos hj.symm])
              (algBZero _) := by
            rw [dif_neg (by omega), dif_pos hj.symm]
          have hcomp : ∀ {a b c : Int} (h1 : b = c) (h2 : a = b) (u : algB.ch.C a),
              castCh h1 (castCh h2 u) = castCh (h2.trans h1) u := by
            intro _ _ _ h1 h2 _; cases h1; cases h2; rfl
          rw [harg, hcomp, castCh_zero]
          change castCh _ (signAct (X := algACh) _ (castCh (X := algACh) _ (algACh.zero 0))) = algACh.zero _
          rw [castCh_zero, signAct_zero, castCh_zero]
        · rw [dif_neg hc, signAct_zero, castCh_zero])]
      rw [algACh.zero_add]
      dsimp only [chFinSum]
      rw [show ∀ (u : AlgACarrier _), algAAdd (algAZero _) u = u from algACh.zero_add]
      rw [ainfPhiF_one, ainfPhiF_zero, ainfPhiF_zero]
      by_cases h00 : ds ⟨0, by omega⟩ = 0 ∧ ds ⟨1, by omega⟩ = 0
      · rw [dif_pos h00]
        rcases h00 with ⟨hd0, hd1⟩
        have hsd : sumDeg ds = 0 := by
          change 0 + ds ⟨0, by omega⟩ + ds ⟨1, by omega⟩ = 0
          rw [hd0, hd1]; rfl
        have hcast_d : ∀ {a b : Int} (h : a = b) (u : algACh.C a),
            algAD b (castCh (X := algACh) h u) = castCh (X := algACh) (congrArg (fun t => t - 1) h) (algAD a u) := by
          intro _ _ h _; cases h; rfl
        rw [hcast_d]
        have hd0' : ds ⟨(⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).val, by omega⟩ = 0 := hd0
        have hd1' : ds ⟨0 + 1 + (⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).val, by omega⟩ = 0 := hd1
        rw [dif_pos hd0', dif_pos hd1']
        have hcast_mul : ∀ {a₁ a₂ b₁ b₂ : Int} (h1 : a₁ = a₂) (h2 : b₁ = b₂)
            (u : algACh.C a₁) (v : algACh.C b₁),
            algAMul (castCh (X := algACh) h1 u) (castCh (X := algACh) h2 v) =
              castCh (X := algACh) (by rw [h1, h2]) (algAMul u v) := by
          intro _ _ _ _ h1 h2 _ _; cases h1; cases h2; rfl
        have hcast_comp : ∀ {a b c : Int} (h1 : b = c) (h2 : a = b) (u : algACh.C a),
            castCh (X := algACh) h1 (castCh (X := algACh) h2 u) = castCh (X := algACh) (h2.trans h1) u := by
          intro _ _ _ h1 h2 _; cases h1; cases h2; rfl
        have hcast_neg : ∀ {a b : Int} (h : a = b) (u : algACh.C a),
            algANeg (castCh (X := algACh) h u) = castCh (X := algACh) h (algANeg u) := by
          intro _ _ h _; cases h; rfl
        have hs0 : ∀ {m : Int} (u : algACh.C m),
            signAct (X := algACh) (((0 : Nat) - (0 : Nat) : Int) * prefixDeg ds (0 + 1)) u = u := by
          intro _ u
          have : ((0 : Nat) - (0 : Nat) : Int) * prefixDeg ds (0 + 1) = 0 := by
            rw [Int.sub_self, Int.zero_mul]
          rw [this]; rfl
        rw [hs0, hcast_mul, hcast_comp, hcast_neg]
        rfl
      · have hd0_z : ∀ k, algAD k (algAZero k) = algAZero (k - 1) := ch_d_zero (X := algACh)
        have hneg_z : ∀ k, algANeg (algAZero k) = algAZero k := ch_neg_zero (X := algACh)
        rw [dif_neg h00]
        change algAD (sumDeg ds + 1) (algAZero (sumDeg ds + 1)) = _
        rw [hd0_z]
        by_cases hd0 : ds ⟨0, by omega⟩ = 0
        · have hd1 : ds ⟨1, by omega⟩ ≠ 0 := fun h => h00 ⟨hd0, h⟩
          rw [algAMul_eq_zero_of_ne_right (by change (0 : Int) + ds ⟨1, by omega⟩ + (0 : Int) ≠ 0; omega)]
          rw [signAct_zero (X := algACh), castCh_zero (X := algACh), hneg_z]
          rfl
        · rw [algAMul_eq_zero_of_ne_left (by dsimp only [sumDeg]; omega)]
          rw [signAct_zero (X := algACh), castCh_zero (X := algACh), hneg_z]
          rfl
    | succ m =>
      have hphi_ge2 : ∀ (k : Nat) (hk : k ≥ 2) (ds' : Fin (k + 1) → Int)
          (xs' : ∀ i : Fin (k + 1), algB.ch.C (ds' i)),
          ainfPhiF k ds' xs' = algAZero (sumDeg ds' + (k : Int)) := by
        intro k hk ds' xs'
        match k with
        | 0 => omega
        | 1 => omega
        | _ + 2 => rfl
      rw [hphi_ge2 (m + 2) (by omega)]
      change algACh.add (algACh.d _ (algACh.zero _)) _ = _
      rw [ch_d_zero (X := algACh)]
      rw [chFinSum_zero (m + 3) _ (fun _ => by rw [hphi_ge2 (m + 2) (by omega), signAct_zero, castCh_zero])]
      rw [ch_neg_zero, algACh.zero_add]
      rw [chFinSum_zero (m + 2) _ (fun j => by
        cases m with
        | zero =>
          dsimp only [ainfPhiF]
          by_cases hc : contractDeg ds j ⟨0, by omega⟩ = 0 ∧ contractDeg ds j ⟨1, by omega⟩ = 0
          · rw [dif_pos hc]
            have hcomp : ∀ {a b c : Int} (h1 : b = c) (h2 : a = b) (u : algB.ch.C a),
                castCh h1 (castCh h2 u) = castCh (h2.trans h1) u := by
              intro _ _ _ h1 h2 _; cases h1; cases h2; rfl
            rcases j with ⟨jv, hjv⟩
            match jv with
            | 0 =>
              rw [dif_neg (Nat.not_lt_zero 0), dif_pos rfl, hcomp]
              change castCh (X := algACh) _ (signAct (X := algACh) _ (castCh (X := algACh) (a := 1) _ ((-(castCh (X := algBCh) _ (algBCh.zero _) * _) : Int) : algACh.C 1))) = _
              rw [castCh_zero (X := algBCh)]
              have hmul0 : ∀ (y : Int), (-((0 : Int) * y) : Int) = 0 := fun y => by rw [Int.zero_mul]; rfl
              rw [show (-(algBCh.zero 0 * _) : algACh.C 1) = algACh.zero 1 from hmul0 _,
                  castCh_zero, signAct_zero, castCh_zero]
            | 1 =>
              rw [dif_neg (Nat.lt_irrefl 1), dif_pos rfl, hcomp]
              change castCh (X := algACh) _ (signAct (X := algACh) _ (castCh (X := algACh) (a := 1) _ ((-(_ * castCh (X := algBCh) _ (algBCh.zero _)) : Int) : algACh.C 1))) = _
              rw [castCh_zero (X := algBCh)]
              have hmul0 : ∀ (x : Int), (-(x * (0 : Int)) : Int) = 0 := fun x => by rw [Int.mul_zero]; rfl
              rw [show (-(_ * algBCh.zero 0) : algACh.C 1) = algACh.zero 1 from hmul0 _,
                  castCh_zero, signAct_zero, castCh_zero]
          · rw [dif_neg hc, signAct_zero, castCh_zero]
        | succ _ =>
          dsimp only [ainfPhiF]
          rw [signAct_zero, castCh_zero])]
      rw [chFinSum_zero (m + 2) _ (fun p => by
        have hmul0 := ainfPhiF_mul_zero p.val (m + 1 - p.val) (by omega)
          (fun i => ds ⟨i.val, by omega⟩) (fun i => xs ⟨i.val, by omega⟩)
          (fun i => ds ⟨p.val + 1 + i.val, by omega⟩) (fun i => xs ⟨p.val + 1 + i.val, by omega⟩)
        rw [hmul0, signAct_zero, castCh_zero])]
      rw [ch_neg_zero, algACh.zero_add]

private theorem ainfPhi_qiso : IsQuasiIso (ainfLinPart ainfPhi) := by
  intro n
  match n with
  | 0 =>
    refine ⟨?_, ?_⟩
    · rintro ⟨a, _⟩ ⟨z, hz⟩
      dsimp only [ainfLinPart, ainfPhi, ainfPhiF] at hz
      have ha : a = 0 := (congrArg Prod.fst hz).symm
      subst ha
      exact ⟨PUnit.unit, rfl⟩
    · rintro ⟨⟨a, b⟩, _⟩
      refine ⟨⟨a, rfl⟩, ⟨-b, ?_⟩⟩
      dsimp only [ainfLinPart, ainfPhi, ainfPhiF]
      change ((0 : Int), -b) = (a + (-a), (0 : Int) + (-b))
      exact Prod.ext (Int.add_right_neg a).symm (Int.zero_add (-b)).symm
  | 1 =>
    refine ⟨?_, ?_⟩
    · rintro ⟨u, _⟩ _; cases u; exact ⟨PUnit.unit, rfl⟩
    · rintro ⟨z, hz⟩
      have hz0 : z = 0 := congrArg Prod.snd hz
      subst hz0
      exact ⟨⟨PUnit.unit, rfl⟩, ⟨PUnit.unit, by dsimp only [ainfLinPart, ainfPhi, ainfPhiF]; rfl⟩⟩
  | Int.ofNat (k + 2) =>
    refine ⟨?_, ?_⟩
    · rintro ⟨u, _⟩ _; cases u; exact ⟨PUnit.unit, rfl⟩
    · rintro ⟨u, _⟩; cases u; exact ⟨⟨PUnit.unit, rfl⟩, ⟨PUnit.unit, rfl⟩⟩
  | Int.negSucc k =>
    refine ⟨?_, ?_⟩
    · rintro ⟨u, _⟩ _; cases u; exact ⟨algBZero _, Subsingleton.elim _ _⟩
    · rintro ⟨u, _⟩; cases u; exact ⟨⟨PUnit.unit, rfl⟩, ⟨algAZero _, Subsingleton.elim _ _⟩⟩

private theorem no_strict_B_to_A (g : DgAssocMor algB algA) :
    ¬ IsQuasiIso g.toChMap := by
  intro hg
  have hmul := g.map_mul (p := 0) (q := 0) (1 : Int) (1 : Int)
  have hzero : g.toChMap.toFun 0 (0 : Int) = ((0 : Int), (0 : Int)) := ch_map_zero g.toChMap 0
  have h1 : g.toChMap.toFun (0 + 0) (algB.mul (p := 0) (q := 0) (1 : Int) (1 : Int)) = ((0 : Int), (0 : Int)) := hzero
  rw [hmul] at h1
  generalize hge : g.toChMap.toFun 0 (1 : Int) = ab at h1
  rcases ab with ⟨a, b⟩
  have ha2 : a * a = 0 := congrArg Prod.snd h1
  have ha0 : a = 0 := by
    cases Int.mul_eq_zero.mp ha2 with
    | inl h => exact h
    | inr h => exact h
  subst ha0
  have hbd : IsBoundary algA.ch 0 (g.toChMap.toFun 0 (1 : Int)) := by
    rw [hge]
    exact ⟨b, rfl⟩
  rcases (hg 0).1 ⟨(1 : Int), rfl⟩ hbd with ⟨y, hy⟩
  cases y
  exact absurd hy (by decide)

end OMA.P_mo_467866

theorem OMA.solution : type_of% @OMA.S_mo_467866.main :=
  ⟨⟨OMA.P_mo_467866.qiso_id,
    OMA.P_mo_467866.qiso_comp,
    OMA.P_mo_467866.qiso_of_comp_left,
    OMA.P_mo_467866.qiso_of_comp_right⟩,
   OMA.P_mo_467866.barCobar_rectification,
   OMA.P_mo_467866.diffOperad_witness,
   ⟨fun _ _ g => ⟨OMA.P_mo_467866.strictToAInf g, OMA.P_mo_467866.strictToAInf_linPart g⟩,
    ⟨OMA.P_mo_467866.algA, OMA.P_mo_467866.algB, OMA.P_mo_467866.strictP, OMA.P_mo_467866.ainfPhi,
     OMA.P_mo_467866.strictP_qiso, OMA.P_mo_467866.ainfPhi_qiso, OMA.P_mo_467866.no_strict_B_to_A⟩⟩⟩
