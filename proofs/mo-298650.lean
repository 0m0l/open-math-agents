import OMAStatements.S_mo_298650

namespace OMA_mo_298650_Proof

open OMA.S_mo_298650

/-! ### Basic Field & Ring Helpers -/

private theorem fld_add_zero {K : Type} (F : BaseField K) (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem fld_add_neg {K : Type} (F : BaseField K) (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.neg_add_cancel]

private theorem fld_mul_one {K : Type} (F : BaseField K) (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem fld_add_mul {K : Type} (F : BaseField K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.mul_add, F.mul_comm c a, F.mul_comm c b]

private theorem fld_mul_zero {K : Type} (F : BaseField K) (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.mul_add, F.zero_add, fld_add_zero]
  have h2 := congrArg (fun t => F.add (F.neg (F.mul a F.zero)) t) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add_cancel, F.zero_add, F.zero_add] at h2
  exact h2

private theorem fld_zero_mul {K : Type} (F : BaseField K) (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, fld_mul_zero]

private theorem fld_neg_zero {K : Type} (F : BaseField K) : F.neg F.zero = F.zero := by
  have h := F.neg_add_cancel F.zero
  rw [fld_add_zero] at h
  exact h

private theorem fld_neg_add {K : Type} (F : BaseField K) (a b : K) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add (F.neg a) (F.neg b)) (F.add a b) = F.zero := by
    rw [F.add_assoc, ← F.add_assoc (F.neg b) a b, F.add_comm (F.neg b) a,
      F.add_assoc a (F.neg b) b, F.neg_add_cancel, fld_add_zero, F.neg_add_cancel]
  have h2 := congrArg (fun t => F.add t (F.neg (F.add a b))) h
  rw [F.add_assoc, fld_add_neg, fld_add_zero, F.zero_add] at h2
  exact h2.symm

private theorem fld_neg_neg {K : Type} (F : BaseField K) (a : K) : F.neg (F.neg a) = a := by
  have h := F.neg_add_cancel (F.neg a)
  have h2 := congrArg (fun t => F.add t a) h
  rw [F.add_assoc, F.neg_add_cancel, fld_add_zero, F.zero_add] at h2
  exact h2

private theorem fld_mul_neg {K : Type} (F : BaseField K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a (F.neg b)) (F.mul a b) = F.zero := by
    rw [← F.mul_add, F.neg_add_cancel, fld_mul_zero]
  have h2 := congrArg (fun t => F.add t (F.neg (F.mul a b))) h
  rw [F.add_assoc, fld_add_neg, fld_add_zero, F.zero_add] at h2
  exact h2

private theorem fld_neg_mul {K : Type} (F : BaseField K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, fld_mul_neg, F.mul_comm]

private theorem lmod_add_zero {D : Type} {R : AssocRing D} {M : Type} (L : LeftMod R M) (x : M) :
    L.add x L.zero = x := by
  rw [L.add_comm, L.zero_add]

private theorem lmod_add_neg {D : Type} {R : AssocRing D} {M : Type} (L : LeftMod R M) (x : M) :
    L.add x (L.neg x) = L.zero := by
  rw [L.add_comm, L.neg_add_cancel]

private theorem lmod_smul_zero {D : Type} {R : AssocRing D} {M : Type} (L : LeftMod R M) (d : D) :
    L.smul d L.zero = L.zero := by
  have h : L.add (L.smul d L.zero) (L.smul d L.zero) = L.add (L.smul d L.zero) L.zero := by
    rw [← L.smul_add, L.zero_add, lmod_add_zero]
  have h2 := congrArg (fun t => L.add (L.neg (L.smul d L.zero)) t) h
  rw [← L.add_assoc, ← L.add_assoc, L.neg_add_cancel, L.zero_add, L.zero_add] at h2
  exact h2

private theorem lmod_hom_zero {D : Type} {R : AssocRing D} {M₁ M₂ : Type}
    {L₁ : LeftMod R M₁} {L₂ : LeftMod R M₂} (f : LeftModHom L₁ L₂) :
    f.toFun L₁.zero = L₂.zero := by
  have h : L₂.add (f.toFun L₁.zero) (f.toFun L₁.zero) = L₂.add (f.toFun L₁.zero) L₂.zero := by
    rw [← f.map_add, L₁.zero_add, lmod_add_zero]
  have h2 := congrArg (fun t => L₂.add (L₂.neg (f.toFun L₁.zero)) t) h
  rw [← L₂.add_assoc, ← L₂.add_assoc, L₂.neg_add_cancel, L₂.zero_add, L₂.zero_add] at h2
  exact h2

private theorem lmod_neg_zero {D : Type} {R : AssocRing D} {M : Type} (L : LeftMod R M) :
    L.neg L.zero = L.zero := by
  have h := L.neg_add_cancel L.zero
  rw [lmod_add_zero] at h
  exact h

private theorem lmod_smul_neg {D : Type} {R : AssocRing D} {M : Type} (L : LeftMod R M) (d : D) (x : M) :
    L.smul d (L.neg x) = L.neg (L.smul d x) := by
  have h : L.add (L.smul d (L.neg x)) (L.smul d x) = L.zero := by
    rw [← L.smul_add, L.neg_add_cancel, lmod_smul_zero]
  have h2 := congrArg (fun t => L.add t (L.neg (L.smul d x))) h
  rw [L.add_assoc, lmod_add_neg, lmod_add_zero, L.zero_add] at h2
  exact h2

private theorem lmod_neg_smul {D : Type} {R : AssocRing D} {M : Type} (L : LeftMod R M) (d : D) (x : M) :
    L.smul (R.neg d) x = L.neg (L.smul d x) := by
  have h0 : L.smul R.zero x = L.zero := by
    have h : L.add (L.smul R.zero x) (L.smul R.zero x) = L.add (L.smul R.zero x) L.zero := by
      rw [← L.add_smul, R.zero_add, lmod_add_zero]
    have h2 := congrArg (fun t => L.add (L.neg (L.smul R.zero x)) t) h
    rw [← L.add_assoc, ← L.add_assoc, L.neg_add_cancel, L.zero_add, L.zero_add] at h2
    exact h2
  have h : L.add (L.smul (R.neg d) x) (L.smul d x) = L.zero := by
    rw [← L.add_smul, R.neg_add_cancel, h0]
  have h2 := congrArg (fun t => L.add t (L.neg (L.smul d x))) h
  rw [L.add_assoc, lmod_add_neg, lmod_add_zero, L.zero_add] at h2
  exact h2

private theorem rmod_add_zero {D : Type} {R : AssocRing D} {N : Type} (L : RightMod R N) (x : N) :
    L.add x L.zero = x := by
  rw [L.add_comm, L.zero_add]

private theorem rmod_add_neg {D : Type} {R : AssocRing D} {N : Type} (L : RightMod R N) (x : N) :
    L.add x (L.neg x) = L.zero := by
  rw [L.add_comm, L.neg_add_cancel]

private theorem ring_add_zero {D : Type} (R : AssocRing D) (a : D) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_add_neg {D : Type} (R : AssocRing D) (a : D) : R.add a (R.neg a) = R.zero := by
  rw [R.add_comm, R.neg_add_cancel]

/-! ### Part 1: Derived-Functor Arrow from a 0-Cocycle -/

private theorem isTot0Cocycle_smul {D : Type} {R : AssocRing D} {Ω : Type} {RΩ : RightMod R Ω}
    (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R) (s : C.obj 0) (hs : IsZeroCocycle C s) (d : D) :
    IsTot0Cocycle res C ((C.mod 0).smul d s, (C.mod 1).zero) := by
  refine ⟨?_, lmod_hom_zero (C.diff 1)⟩
  rw [(C.diff 0).map_smul, hs, lmod_smul_zero, lmod_smul_zero, (C.mod 1).zero_add]

private theorem part1 (D : Type) (R : AssocRing D) (Ω : Type) (RΩ : RightMod R Ω)
    (res : TwoTermFreeRes RΩ) (C : NonNegLeftComplex R) (s : C.obj 0) (hs : IsZeroCocycle C s) :
    ∃ Φ : Ω → TotH0 res C,
      (∀ d : D, ∃ h : IsTot0Cocycle res C ((C.mod 0).smul d s, (C.mod 1).zero),
        Φ (res.aug d) = totH0Mk res C ⟨((C.mod 0).smul d s, (C.mod 1).zero), h⟩) ∧
      (∀ d₁ d₂ : D,
        ∃ h : IsTot0Cocycle res C
          ((C.mod 0).add ((C.mod 0).smul d₁ s) ((C.mod 0).smul d₂ s), (C.mod 1).zero),
        Φ (RΩ.add (res.aug d₁) (res.aug d₂)) =
          totH0Mk res C
            ⟨((C.mod 0).add ((C.mod 0).smul d₁ s) ((C.mod 0).smul d₂ s), (C.mod 1).zero), h⟩) := by
  let Φ : Ω → TotH0 res C := fun ω =>
    totH0Mk res C ⟨((C.mod 0).smul (res.rep ω) s, (C.mod 1).zero), isTot0Cocycle_smul res C s hs (res.rep ω)⟩
  have hwelldef : ∀ d₁ d₂ : D, res.aug d₁ = res.aug d₂ →
      totH0Mk res C ⟨((C.mod 0).smul d₁ s, (C.mod 1).zero), isTot0Cocycle_smul res C s hs d₁⟩ =
      totH0Mk res C ⟨((C.mod 0).smul d₂ s, (C.mod 1).zero), isTot0Cocycle_smul res C s hs d₂⟩ := by
    intro d₁ d₂ haug
    have hdiff : res.aug (R.add d₁ (R.neg d₂)) = RΩ.zero := by
      have hneg : res.aug (R.neg d₂) = RΩ.neg (res.aug d₂) := by
        have h0 : res.aug R.zero = RΩ.zero := by
          have h : RΩ.add (res.aug R.zero) (res.aug R.zero) = RΩ.add (res.aug R.zero) RΩ.zero := by
            rw [← res.aug_add, R.zero_add, rmod_add_zero]
          have h2 := congrArg (fun t => RΩ.add (RΩ.neg (res.aug R.zero)) t) h
          rw [← RΩ.add_assoc, ← RΩ.add_assoc, RΩ.neg_add_cancel, RΩ.zero_add, RΩ.zero_add] at h2
          exact h2
        have h : RΩ.add (res.aug (R.neg d₂)) (res.aug d₂) = RΩ.zero := by
          rw [← res.aug_add, R.neg_add_cancel, h0]
        have h2 := congrArg (fun t => RΩ.add t (RΩ.neg (res.aug d₂))) h
        rw [RΩ.add_assoc, rmod_add_neg, rmod_add_zero, RΩ.zero_add] at h2
        exact h2
      rw [res.aug_add, hneg, haug, rmod_add_neg]
    obtain ⟨q, hq⟩ := (res.exact_zero _).mp hdiff
    apply Quot.sound
    refine ⟨(C.mod 0).smul q s, ?_, ?_⟩
    · have hd1 : d₁ = R.add d₂ (R.mul res.gen q) := by
        have h1 := congrArg (fun t => R.add t d₂) hq
        rw [R.add_assoc, R.neg_add_cancel, ring_add_zero, R.add_comm] at h1
        exact h1
      dsimp only
      rw [hd1, (C.mod 0).add_smul, (C.mod 0).mul_smul]
    · rw [(C.diff 0).map_smul, hs, lmod_smul_zero, lmod_neg_zero, (C.mod 1).zero_add]
  refine ⟨Φ, ?_, ?_⟩
  · intro d
    refine ⟨isTot0Cocycle_smul res C s hs d, ?_⟩
    exact hwelldef (res.rep (res.aug d)) d (res.aug_rep (res.aug d))
  · intro d₁ d₂
    have hcoc : IsTot0Cocycle res C
        ((C.mod 0).add ((C.mod 0).smul d₁ s) ((C.mod 0).smul d₂ s), (C.mod 1).zero) := by
      rw [← (C.mod 0).add_smul]
      exact isTot0Cocycle_smul res C s hs (R.add d₁ d₂)
    refine ⟨hcoc, ?_⟩
    have h1 := hwelldef (res.rep (RΩ.add (res.aug d₁) (res.aug d₂))) (R.add d₁ d₂)
      (by rw [res.aug_rep, res.aug_add])
    have h2 : (⟨((C.mod 0).smul (R.add d₁ d₂) s, (C.mod 1).zero),
        isTot0Cocycle_smul res C s hs (R.add d₁ d₂)⟩ : Tot0Cocycle res C) =
      ⟨((C.mod 0).add ((C.mod 0).smul d₁ s) ((C.mod 0).smul d₂ s), (C.mod 1).zero), hcoc⟩ := by
      apply Subtype.ext
      exact Prod.ext ((C.mod 0).add_smul d₁ d₂ s) rfl
    rw [← h2]
    exact h1

/-! ### Part 2: Global Non-Existence Obstruction for `f : P^1_K → pt` -/

private theorem polyCoeff_neg {K : Type} (F : BaseField K) :
    ∀ (p : List K) (n : Nat), polyCoeff F (polyNegRaw F p) n = F.neg (polyCoeff F p n)
  | [], _ => (fld_neg_zero F).symm
  | _ :: _, 0 => rfl
  | _ :: ps, n + 1 => polyCoeff_neg F ps n

private theorem polyCoeff_tail {K : Type} (F : BaseField K) :
    ∀ (q : List K) (n : Nat), polyCoeff F q.tail n = polyCoeff F q (n + 1)
  | [], _ => rfl
  | _ :: _, _ => rfl

private theorem laurentEq_symm {K : Type} (F : BaseField K) {f g : List K × List K}
    (h : LaurentEq F f g) : LaurentEq F g f := fun m => (h m).symm

private theorem laurentEq_trans {K : Type} (F : BaseField K) {f g h : List K × List K}
    (h1 : LaurentEq F f g) (h2 : LaurentEq F g h) : LaurentEq F f h := fun m => (h1 m).trans (h2 m)

private theorem laurent_quot_exact {K : Type} (F : BaseField K) {f g : List K × List K}
    (h : (Quot.mk (LaurentEq F) f : Laurent F) = Quot.mk (LaurentEq F) g) : LaurentEq F f g := by
  let P : Laurent F → Prop := Quot.lift (fun x => LaurentEq F f x)
    (fun x y hxy => propext ⟨fun hfx => laurentEq_trans F hfx hxy,
      fun hfy => laurentEq_trans F hfy (laurentEq_symm F hxy)⟩)
  have hP : P (Quot.mk (LaurentEq F) f) := fun _ => rfl
  rw [h] at hP
  exact hP

private theorem part2 (K : Type) (F : BaseField K) :
    (∀ p q : List K,
      LaurentEq F (cechDiffP1Raw F p q) ([], []) →
      PolyEq F p [] ∧ PolyEq F q []) ∧
    (∀ f : List K × List K,
      laurentCoeff F f 1 = F.zero ↔
      ∃ p q : List K, LaurentEq F (cechDiffP1Raw F p q) f) ∧
    (∀ c : K, ∃ f : List K × List K, laurentCoeff F f 1 = c) ∧
    (∀ φ : K → Poly F × Poly F,
      (∀ c : K, ∀ p q : List K,
        φ c = (Quot.mk (PolyEq F) p, Quot.mk (PolyEq F) q) →
        (Quot.mk (LaurentEq F) (cechDiffP1Raw F p q) : Laurent F) = Quot.mk (LaurentEq F) ([], [])) →
      ∀ c : K, φ c = (Quot.mk (PolyEq F) [], Quot.mk (PolyEq F) [])) := by
  have hH0 : ∀ p q : List K,
      LaurentEq F (cechDiffP1Raw F p q) ([], []) →
      PolyEq F p [] ∧ PolyEq F q [] := by
    intro p q h
    refine ⟨fun n => h (Int.ofNat (n + 2)), fun n => ?_⟩
    cases n with
    | zero =>
      have h0 := h (Int.ofNat 0)
      dsimp only [cechDiffP1Raw, laurentCoeff, polyCoeff] at h0 ⊢
      have := congrArg F.neg h0
      rw [fld_neg_neg, fld_neg_zero] at this
      exact this
    | succ k =>
      have hk := h (Int.negSucc k)
      dsimp only [cechDiffP1Raw, laurentCoeff] at hk
      rw [polyCoeff_neg, polyCoeff_tail] at hk
      have := congrArg F.neg hk
      dsimp only [polyCoeff] at this
      rw [fld_neg_neg, fld_neg_zero] at this
      exact this
  refine ⟨hH0, ?_, ?_, ?_⟩
  · intro ⟨f1, f2⟩
    constructor
    · intro h1
      refine ⟨f1.tail.tail, F.neg (polyCoeff F f1 0) :: polyNegRaw F f2, fun m => ?_⟩
      cases m with
      | ofNat n =>
        cases n with
        | zero =>
          dsimp only [cechDiffP1Raw, laurentCoeff, polyCoeff]
          exact fld_neg_neg F _
        | succ k =>
          cases k with
          | zero => exact h1.symm
          | succ j =>
            dsimp only [cechDiffP1Raw, laurentCoeff, polyCoeff]
            rw [polyCoeff_tail, polyCoeff_tail]
      | negSucc k =>
        dsimp only [cechDiffP1Raw, laurentCoeff, List.tail]
        rw [polyCoeff_neg, polyCoeff_neg, fld_neg_neg]
    · rintro ⟨p, q, hpq⟩
      exact (hpq (Int.ofNat 1)).symm
  · intro c
    exact ⟨([F.zero, c], []), rfl⟩
  · intro φ hφ c
    rcases hpq : φ c with ⟨up, uq⟩
    refine Quot.inductionOn up (fun p => Quot.inductionOn uq (fun q h => ?_)) hpq
    have hL := laurent_quot_exact F (hφ c p q h)
    obtain ⟨hp0, hq0⟩ := hH0 p q hL
    exact Prod.ext (Quot.sound hp0) (Quot.sound hq0)

/-! ### Part 3b: Negative Canonicity (`GL_1`-Equivariant `K`-Linear Arrow Is Zero) -/

private theorem polyCoeff_add {K : Type} (F : BaseField K) :
    ∀ (p q : List K) (n : Nat),
      polyCoeff F (polyAddRaw F p q) n = F.add (polyCoeff F p n) (polyCoeff F q n)
  | [], q, n => (F.zero_add (polyCoeff F q n)).symm
  | a :: ps, [], n => (fld_add_zero F (polyCoeff F (a :: ps) n)).symm
  | _ :: _, _ :: _, 0 => rfl
  | _ :: ps, _ :: qs, n + 1 => polyCoeff_add F ps qs n

private theorem polyCoeff_smul {K : Type} (F : BaseField K) (c : K) :
    ∀ (p : List K) (n : Nat),
      polyCoeff F (polySmulRaw F c p) n = F.mul c (polyCoeff F p n)
  | [], _ => (fld_mul_zero F c).symm
  | _ :: _, 0 => rfl
  | _ :: ps, n + 1 => polyCoeff_smul F c ps n

private theorem polyCoeff_gl1Aux {K : Type} (F : BaseField K) (lam : K) :
    ∀ (k : Nat) (p : List K) (n : Nat),
      polyCoeff F (gl1PullbackAux F lam k p) n = F.mul (polyCoeff F p n) (powK F lam (k + n))
  | _, [], _ => (fld_zero_mul F _).symm
  | _, _ :: _, 0 => rfl
  | k, _ :: ps, n + 1 => by
    dsimp only [gl1PullbackAux, polyCoeff]
    rw [polyCoeff_gl1Aux F lam (k + 1) ps n]
    have : k + 1 + n = k + (n + 1) := by omega
    rw [this]

private theorem polyEq_symm {K : Type} (F : BaseField K) {p q : List K} (h : PolyEq F p q) :
    PolyEq F q p := fun n => (h n).symm

private theorem polyEq_trans {K : Type} (F : BaseField K) {p q r : List K}
    (h1 : PolyEq F p q) (h2 : PolyEq F q r) : PolyEq F p r := fun n => (h1 n).trans (h2 n)

private theorem poly_quot_exact {K : Type} (F : BaseField K) {p q : List K}
    (h : (Quot.mk (PolyEq F) p : Poly F) = Quot.mk (PolyEq F) q) : PolyEq F p q := by
  let P : Poly F → Prop := Quot.lift (fun x => PolyEq F p x)
    (fun x y hxy => propext ⟨fun hpx => polyEq_trans F hpx hxy,
      fun hpy => polyEq_trans F hpy (polyEq_symm F hxy)⟩)
  have hP : P (Quot.mk (PolyEq F) p) := fun _ => rfl
  rw [h] at hP
  exact hP

private theorem natCast_add {K : Type} (F : BaseField K) (a : Nat) :
    ∀ b : Nat, natCast F (a + b) = F.add (natCast F a) (natCast F b)
  | 0 => (fld_add_zero F _).symm
  | b + 1 => by
    change natCast F ((a + b) + 1) = _
    dsimp only [natCast]
    rw [natCast_add F a b, F.add_assoc]

private theorem natCast_mul {K : Type} (F : BaseField K) (a : Nat) :
    ∀ b : Nat, natCast F (a * b) = F.mul (natCast F a) (natCast F b)
  | 0 => by rw [Nat.mul_zero]; dsimp only [natCast]; rw [fld_mul_zero]
  | b + 1 => by
    rw [Nat.mul_succ, natCast_add, natCast_mul F a b]
    dsimp only [natCast]
    rw [F.mul_add, fld_mul_one]

private theorem powK_natCast {K : Type} (F : BaseField K) (a : Nat) :
    ∀ n : Nat, powK F (natCast F a) n = natCast F (a ^ n)
  | 0 => by rw [Nat.pow_zero]; dsimp only [powK, natCast]; exact (F.zero_add F.one).symm
  | n + 1 => by
    dsimp only [powK]
    rw [powK_natCast F a n, ← natCast_mul, Nat.pow_succ, Nat.mul_comm]

private def monomList {K : Type} (F : BaseField K) : Nat → List K
  | 0 => [F.one]
  | n + 1 => F.zero :: monomList F n

private theorem polyCoeff_monomList {K : Type} (F : BaseField K) :
    ∀ (k n : Nat), polyCoeff F (monomList F k) n = if n = k then F.one else F.zero
  | 0, 0 => rfl
  | 0, n + 1 => rfl
  | k + 1, 0 => rfl
  | k + 1, n + 1 => by
    dsimp only [monomList, polyCoeff]
    rw [polyCoeff_monomList F k n]
    by_cases h : n = k
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg (by omega)]

private theorem part3b (K : Type) (F : BaseField K) (hchar : IsCharZero F)
    (θ : Poly F → K) (hlin : IsKLinearPoly F θ) (heq : IsGL1Equivariant F θ) :
    ∀ ω : Poly F, θ ω = F.zero := by
  -- First show `θ (monomList k) = 0` for all `k`
  have hmon : ∀ k : Nat, θ (Quot.mk (PolyEq F) (monomList F k)) = F.zero := by
    intro k
    let lam := natCast F 2
    have hlam : lam ≠ F.zero := hchar 1
    have hpull : PolyEq F (gl1PullbackRaw F lam (monomList F k))
        (polySmulRaw F (powK F lam (k + 1)) (monomList F k)) := by
      intro n
      dsimp only [gl1PullbackRaw]
      rw [polyCoeff_gl1Aux, polyCoeff_smul, polyCoeff_monomList]
      by_cases h : n = k
      · subst h
        rw [if_pos rfl, F.one_mul, fld_mul_one, Nat.add_comm]
      · rw [if_neg h, fld_zero_mul, fld_mul_zero]
    have h1 : θ (Quot.mk (PolyEq F) (monomList F k)) =
        F.mul (powK F lam (k + 1)) (θ (Quot.mk (PolyEq F) (monomList F k))) := by
      rw [← hlin.2, ← Quot.sound hpull]
      exact (heq lam hlam (monomList F k)).symm
    have hpow_ne : F.add (powK F lam (k + 1)) (F.neg F.one) ≠ F.zero := by
      intro h0
      have hpow : powK F lam (k + 1) = natCast F (2 ^ (k + 1)) := powK_natCast F 2 (k + 1)
      have hge : 2 ≤ 2 ^ (k + 1) := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        rw [Nat.pow_succ]; omega
      have hdiff : ∃ m : Nat, 2 ^ (k + 1) = (m + 1) + 1 := ⟨2 ^ (k + 1) - 2, by omega⟩
      rcases hdiff with ⟨m, hm⟩
      rw [hpow, hm, natCast_add] at h0
      have hone : natCast F 1 = F.one := by dsimp only [natCast]; exact F.zero_add F.one
      rw [hone, F.add_assoc, fld_add_neg, fld_add_zero] at h0
      exact hchar m h0
    have hmul0 : F.mul (F.add (powK F lam (k + 1)) (F.neg F.one))
        (θ (Quot.mk (PolyEq F) (monomList F k))) = F.zero := by
      rw [fld_add_mul, fld_neg_mul, F.one_mul, ← h1, fld_add_neg]
    have hcancel := congrArg (fun t => F.mul (F.inv (F.add (powK F lam (k + 1)) (F.neg F.one))) t) hmul0
    rw [← F.mul_assoc, F.mul_comm (F.inv _), F.mul_inv_cancel _ hpow_ne, F.one_mul, fld_mul_zero] at hcancel
    exact hcancel
  -- Now prove for any list `p` shifted by `k`
  have hshift : ∀ (k : Nat) (p : List K),
      θ (Quot.mk (PolyEq F) (Nat.rec p (fun _ acc => F.zero :: acc) k)) = F.zero := by
    intro k p
    induction p generalizing k with
    | nil =>
      have hnil : PolyEq F (Nat.rec [] (fun _ acc => F.zero :: acc) k) (polySmulRaw F F.zero []) := by
        intro n
        have hzero : ∀ (m j : Nat), polyCoeff F (Nat.rec [] (fun _ acc => F.zero :: acc) m) j = F.zero := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ih => intro j; cases j with | zero => rfl | succ j => exact ih j
        rw [hzero k n, polyCoeff_smul, fld_zero_mul]
      rw [Quot.sound hnil, hlin.2, fld_zero_mul]
    | cons a ps ih =>
      have hsplit : PolyEq F (Nat.rec (a :: ps) (fun _ acc => F.zero :: acc) k)
          (polyAddRaw F (polySmulRaw F a (monomList F k))
            (Nat.rec ps (fun _ acc => F.zero :: acc) (k + 1))) := by
        intro n
        rw [polyCoeff_add, polyCoeff_smul, polyCoeff_monomList]
        induction k generalizing n with
        | zero =>
          cases n with
          | zero => dsimp only [polyCoeff]; rw [if_pos rfl, fld_mul_one, fld_add_zero]
          | succ n => dsimp only [polyCoeff]; rw [if_neg (by omega), fld_mul_zero, F.zero_add]; rfl
        | succ k ihk =>
          cases n with
          | zero => dsimp only [polyCoeff]; rw [if_neg (by omega), fld_mul_zero, F.zero_add]
          | succ n =>
            dsimp only [polyCoeff]
            have := ihk n
            by_cases h : n = k
            · subst h
              rw [if_pos rfl] at this ⊢
              exact this
            · rw [if_neg h] at this
              rw [if_neg (by omega)]
              exact this
      rw [Quot.sound hsplit, hlin.1, hlin.2, hmon k, ih (k + 1), fld_mul_zero, F.zero_add]
  intro ω
  exact Quot.inductionOn ω fun p => hshift 0 p

/-! ### Part 3a: Weyl Algebra `D_1`, Spencer Resolution, Transfer Module `B_{{0}|A^1}` -/

private theorem polyEq_refl {K : Type} (F : BaseField K) (p : List K) : PolyEq F p p :=
  fun _ => rfl

private theorem polyAddRaw_respect {K : Type} (F : BaseField K) {p1 p2 q1 q2 : List K}
    (hp : PolyEq F p1 p2) (hq : PolyEq F q1 q2) :
    PolyEq F (polyAddRaw F p1 q1) (polyAddRaw F p2 q2) := by
  intro n; rw [polyCoeff_add, polyCoeff_add, hp n, hq n]

private theorem polyNegRaw_respect {K : Type} (F : BaseField K) {p1 p2 : List K}
    (hp : PolyEq F p1 p2) : PolyEq F (polyNegRaw F p1) (polyNegRaw F p2) := by
  intro n; rw [polyCoeff_neg, polyCoeff_neg, hp n]

private theorem polySmulRaw_respect {K : Type} (F : BaseField K) (c : K) {p1 p2 : List K}
    (hp : PolyEq F p1 p2) : PolyEq F (polySmulRaw F c p1) (polySmulRaw F c p2) := by
  intro n; rw [polyCoeff_smul, polyCoeff_smul, hp n]

private theorem polyCons_respect {K : Type} (F : BaseField K) (a : K) {p1 p2 : List K}
    (hp : PolyEq F p1 p2) : PolyEq F (a :: p1) (a :: p2) := by
  intro n; cases n with | zero => rfl | succ n => exact hp n

private theorem polyAddRaw_assoc {K : Type} (F : BaseField K) (p q r : List K) :
    PolyEq F (polyAddRaw F (polyAddRaw F p q) r) (polyAddRaw F p (polyAddRaw F q r)) := by
  intro n; simp only [polyCoeff_add]; exact F.add_assoc _ _ _

private theorem polyAddRaw_comm {K : Type} (F : BaseField K) (p q : List K) :
    PolyEq F (polyAddRaw F p q) (polyAddRaw F q p) := by
  intro n; simp only [polyCoeff_add]; exact F.add_comm _ _

private theorem polyAddRaw_zero_left {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyAddRaw F [] p) p := polyEq_refl F p

private theorem polyAddRaw_zero_right {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyAddRaw F p []) p := by
  intro n; rw [polyCoeff_add]; exact fld_add_zero F _

private theorem polyAddRaw_neg_left {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyAddRaw F (polyNegRaw F p) p) [] := by
  intro n; rw [polyCoeff_add, polyCoeff_neg]; exact F.neg_add_cancel _

private theorem polyAddRaw_neg_right {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyAddRaw F p (polyNegRaw F p)) [] := by
  intro n; rw [polyCoeff_add, polyCoeff_neg]; exact fld_add_neg F _

private theorem polyNegRaw_add {K : Type} (F : BaseField K) (p q : List K) :
    PolyEq F (polyNegRaw F (polyAddRaw F p q)) (polyAddRaw F (polyNegRaw F p) (polyNegRaw F q)) := by
  intro n; rw [polyCoeff_neg, polyCoeff_add, polyCoeff_add, polyCoeff_neg, polyCoeff_neg]
  exact fld_neg_add F _ _

private theorem polyNegRaw_neg {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyNegRaw F (polyNegRaw F p)) p := by
  intro n; rw [polyCoeff_neg, polyCoeff_neg]; exact fld_neg_neg F _

private theorem polySmulRaw_add_right {K : Type} (F : BaseField K) (c : K) (p q : List K) :
    PolyEq F (polySmulRaw F c (polyAddRaw F p q)) (polyAddRaw F (polySmulRaw F c p) (polySmulRaw F c q)) := by
  intro n; rw [polyCoeff_smul, polyCoeff_add, polyCoeff_add, polyCoeff_smul, polyCoeff_smul]
  exact F.mul_add _ _ _

private theorem polySmulRaw_add_left {K : Type} (F : BaseField K) (a b : K) (p : List K) :
    PolyEq F (polySmulRaw F (F.add a b) p) (polyAddRaw F (polySmulRaw F a p) (polySmulRaw F b p)) := by
  intro n; rw [polyCoeff_smul, polyCoeff_add, polyCoeff_smul, polyCoeff_smul]
  exact fld_add_mul F _ _ _

private theorem polySmulRaw_mul {K : Type} (F : BaseField K) (a b : K) (p : List K) :
    PolyEq F (polySmulRaw F (F.mul a b) p) (polySmulRaw F a (polySmulRaw F b p)) := by
  intro n; rw [polyCoeff_smul, polyCoeff_smul, polyCoeff_smul]; exact F.mul_assoc _ _ _

private theorem polySmulRaw_zero_left {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polySmulRaw F F.zero p) [] := by
  intro n; rw [polyCoeff_smul]; exact fld_zero_mul F _

private theorem polySmulRaw_one_left {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polySmulRaw F F.one p) p := by
  intro n; rw [polyCoeff_smul]; exact F.one_mul _

private theorem polyAddRaw_shift {K : Type} (F : BaseField K) (p q : List K) :
    PolyEq F (F.zero :: polyAddRaw F p q) (polyAddRaw F (F.zero :: p) (F.zero :: q)) := by
  intro n; cases n with
  | zero => exact (F.zero_add F.zero).symm
  | succ n => rfl

private theorem polyMulRaw_respect_right {K : Type} (F : BaseField K) :
    ∀ (p q1 q2 : List K), PolyEq F q1 q2 → PolyEq F (polyMulRaw F p q1) (polyMulRaw F p q2)
  | [], _, _, _ => polyEq_refl F []
  | a :: ps, q1, q2, hq =>
    polyAddRaw_respect F (polySmulRaw_respect F a hq)
      (polyCons_respect F F.zero (polyMulRaw_respect_right F ps q1 q2 hq))

private theorem polyMulRaw_zero_left {K : Type} (F : BaseField K) :
    ∀ (p q : List K), PolyEq F p [] → PolyEq F (polyMulRaw F p q) []
  | [], _, _ => polyEq_refl F []
  | a :: ps, q, hp => by
    have ha : a = F.zero := hp 0
    have hps : PolyEq F ps [] := fun n => hp (n + 1)
    intro n
    dsimp only [polyMulRaw]
    rw [polyCoeff_add, polyCoeff_smul, ha, fld_zero_mul, F.zero_add]
    cases n with
    | zero => rfl
    | succ n => exact polyMulRaw_zero_left F ps q hps n

private theorem polyMulRaw_respect_left {K : Type} (F : BaseField K) :
    ∀ (p1 p2 q : List K), PolyEq F p1 p2 → PolyEq F (polyMulRaw F p1 q) (polyMulRaw F p2 q)
  | [], p2, q, hp => polyEq_symm F (polyMulRaw_zero_left F p2 q (polyEq_symm F hp))
  | a :: ps, [], q, hp => polyMulRaw_zero_left F (a :: ps) q hp
  | a :: ps, b :: qs, q, hp => by
    have hab : a = b := hp 0
    have hps : PolyEq F ps qs := fun n => hp (n + 1)
    rw [hab]
    exact polyAddRaw_respect F (polyEq_refl F _)
      (polyCons_respect F F.zero (polyMulRaw_respect_left F ps qs q hps))

private theorem polyMulRaw_add_right {K : Type} (F : BaseField K) :
    ∀ (p q1 q2 : List K),
      PolyEq F (polyMulRaw F p (polyAddRaw F q1 q2))
        (polyAddRaw F (polyMulRaw F p q1) (polyMulRaw F p q2))
  | [], _, _ => polyEq_refl F []
  | a :: ps, q1, q2 => by
    intro n
    dsimp only [polyMulRaw]
    rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add,
      polyCoeff_smul, polyCoeff_add, F.mul_add, ← polyCoeff_smul, ← polyCoeff_smul]
    have hih : polyCoeff F (F.zero :: polyMulRaw F ps (polyAddRaw F q1 q2)) n =
        F.add (polyCoeff F (F.zero :: polyMulRaw F ps q1) n)
          (polyCoeff F (F.zero :: polyMulRaw F ps q2) n) := by
      cases n with
      | zero => exact (F.zero_add F.zero).symm
      | succ n =>
        dsimp only [polyCoeff]
        rw [polyMulRaw_add_right F ps q1 q2 n, polyCoeff_add]
    rw [hih, F.add_assoc, ← F.add_assoc (polyCoeff F (polySmulRaw F a q2) n),
      F.add_comm (polyCoeff F (polySmulRaw F a q2) n), F.add_assoc, ← F.add_assoc]

private theorem polyMulRaw_add_left {K : Type} (F : BaseField K) :
    ∀ (p1 p2 q : List K),
      PolyEq F (polyMulRaw F (polyAddRaw F p1 p2) q)
        (polyAddRaw F (polyMulRaw F p1 q) (polyMulRaw F p2 q))
  | [], p2, q => polyEq_refl F _
  | a :: ps, [], q => polyEq_symm F (polyAddRaw_zero_right F _)
  | a :: ps, b :: qs, q => by
    intro n
    dsimp only [polyAddRaw, polyMulRaw]
    rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add,
      polyCoeff_smul, fld_add_mul, ← polyCoeff_smul, ← polyCoeff_smul]
    have hih : polyCoeff F (F.zero :: polyMulRaw F (polyAddRaw F ps qs) q) n =
        F.add (polyCoeff F (F.zero :: polyMulRaw F ps q) n)
          (polyCoeff F (F.zero :: polyMulRaw F qs q) n) := by
      cases n with
      | zero => exact (F.zero_add F.zero).symm
      | succ n =>
        dsimp only [polyCoeff]
        rw [polyMulRaw_add_left F ps qs q n, polyCoeff_add]
    rw [hih, F.add_assoc, ← F.add_assoc (polyCoeff F (polySmulRaw F b q) n),
      F.add_comm (polyCoeff F (polySmulRaw F b q) n), F.add_assoc, ← F.add_assoc]

private theorem polyMulRaw_smul_left {K : Type} (F : BaseField K) (c : K) :
    ∀ (p q : List K), PolyEq F (polyMulRaw F (polySmulRaw F c p) q) (polySmulRaw F c (polyMulRaw F p q))
  | [], _ => polyEq_refl F []
  | a :: ps, q => by
    intro n
    change polyCoeff F (polyAddRaw F (polySmulRaw F (F.mul c a) q) (F.zero :: polyMulRaw F (polySmulRaw F c ps) q)) n =
      polyCoeff F (polySmulRaw F c (polyAddRaw F (polySmulRaw F a q) (F.zero :: polyMulRaw F ps q))) n
    rw [polyCoeff_add, polyCoeff_smul, polyCoeff_smul, polyCoeff_add, F.mul_add, polyCoeff_smul,
      F.mul_assoc]
    congr 1
    cases n with
    | zero => exact (fld_mul_zero F c).symm
    | succ n =>
      dsimp only [polyCoeff]
      exact (polyMulRaw_smul_left F c ps q n).trans (polyCoeff_smul F c _ n)

private theorem polyMulRaw_one_left {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyMulRaw F [F.one] p) p := by
  intro n; dsimp only [polyMulRaw]
  rw [polyCoeff_add, polyCoeff_smul, F.one_mul]
  cases n with
  | zero => exact fld_add_zero F _
  | succ n => exact fld_add_zero F _

private theorem polyMulRaw_one_right {K : Type} (F : BaseField K) :
    ∀ (p : List K), PolyEq F (polyMulRaw F p [F.one]) p
  | [] => polyEq_refl F []
  | a :: ps => by
    intro n; dsimp only [polyMulRaw]
    rw [polyCoeff_add, polyCoeff_smul]
    cases n with
    | zero => dsimp only [polyCoeff]; rw [fld_mul_one, fld_add_zero]
    | succ n =>
      dsimp only [polyCoeff]
      rw [fld_mul_zero, F.zero_add]
      exact polyMulRaw_one_right F ps n

private theorem polyMulRaw_assoc {K : Type} (F : BaseField K) :
    ∀ (p q r : List K),
      PolyEq F (polyMulRaw F (polyMulRaw F p q) r) (polyMulRaw F p (polyMulRaw F q r))
  | [], _, _ => polyEq_refl F []
  | a :: ps, q, r => by
    dsimp only [polyMulRaw]
    refine polyEq_trans F (polyMulRaw_add_left F _ _ r) ?_
    refine polyAddRaw_respect F (polyMulRaw_smul_left F a q r) ?_
    intro n
    dsimp only [polyMulRaw]
    rw [polyCoeff_add, polyCoeff_smul, fld_zero_mul, F.zero_add]
    cases n with
    | zero => rfl
    | succ n =>
      dsimp only [polyCoeff]
      exact polyMulRaw_assoc F ps q r n

private theorem polyCoeff_derivAux {K : Type} (F : BaseField K) :
    ∀ (k : Nat) (p : List K) (n : Nat),
      polyCoeff F (polyDerivAux F k p) n = F.mul (natCast F (k + n)) (polyCoeff F p n)
  | _, [], _ => (fld_mul_zero F _).symm
  | _, _ :: _, 0 => rfl
  | k, _ :: ps, n + 1 => by
    dsimp only [polyDerivAux, polyCoeff]
    rw [polyCoeff_derivAux F (k + 1) ps n]
    have : k + 1 + n = k + (n + 1) := by omega
    rw [this]

private theorem polyCoeff_deriv {K : Type} (F : BaseField K) (p : List K) (n : Nat) :
    polyCoeff F (polyDerivRaw F p) n = F.mul (natCast F (n + 1)) (polyCoeff F p (n + 1)) := by
  cases p with
  | nil => exact (fld_mul_zero F _).symm
  | cons a ps =>
    dsimp only [polyDerivRaw]
    rw [polyCoeff_derivAux F 1 ps n]
    have : 1 + n = n + 1 := by omega
    rw [this]; rfl

private theorem polyDerivRaw_respect {K : Type} (F : BaseField K) {p1 p2 : List K}
    (hp : PolyEq F p1 p2) : PolyEq F (polyDerivRaw F p1) (polyDerivRaw F p2) := by
  intro n; rw [polyCoeff_deriv, polyCoeff_deriv, hp (n + 1)]

private theorem polyDerivRaw_add {K : Type} (F : BaseField K) (p q : List K) :
    PolyEq F (polyDerivRaw F (polyAddRaw F p q)) (polyAddRaw F (polyDerivRaw F p) (polyDerivRaw F q)) := by
  intro n; rw [polyCoeff_deriv, polyCoeff_add, polyCoeff_add, polyCoeff_deriv, polyCoeff_deriv]
  exact F.mul_add _ _ _

private theorem polyDerivRaw_neg {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyDerivRaw F (polyNegRaw F p)) (polyNegRaw F (polyDerivRaw F p)) := by
  intro n; rw [polyCoeff_deriv, polyCoeff_neg, polyCoeff_neg, polyCoeff_deriv]
  exact fld_mul_neg F _ _

private theorem polyDerivRaw_smul {K : Type} (F : BaseField K) (c : K) (p : List K) :
    PolyEq F (polyDerivRaw F (polySmulRaw F c p)) (polySmulRaw F c (polyDerivRaw F p)) := by
  intro n; rw [polyCoeff_deriv, polyCoeff_smul, polyCoeff_smul, polyCoeff_deriv]
  rw [← F.mul_assoc, F.mul_comm (natCast F (n + 1)) c, F.mul_assoc]

private theorem polyDerivRaw_shift {K : Type} (F : BaseField K) (p : List K) :
    PolyEq F (polyDerivRaw F (F.zero :: p)) (polyAddRaw F p (F.zero :: polyDerivRaw F p)) := by
  intro n
  rw [polyCoeff_deriv, polyCoeff_add]
  cases n with
  | zero =>
    dsimp only [polyCoeff, natCast]
    rw [F.zero_add, F.one_mul, fld_add_zero]
  | succ n =>
    dsimp only [polyCoeff, natCast]
    rw [fld_add_mul, F.one_mul, polyCoeff_deriv, F.add_comm]; rfl

private theorem polyDerivRaw_mul {K : Type} (F : BaseField K) :
    ∀ (p q : List K),
      PolyEq F (polyDerivRaw F (polyMulRaw F p q))
        (polyAddRaw F (polyMulRaw F (polyDerivRaw F p) q) (polyMulRaw F p (polyDerivRaw F q)))
  | [], _ => polyEq_refl F []
  | a :: ps, q => by
    dsimp only [polyMulRaw]
    refine polyEq_trans F (polyDerivRaw_add F _ _) ?_
    refine polyEq_trans F (polyAddRaw_respect F (polyDerivRaw_smul F a q)
      (polyDerivRaw_shift F (polyMulRaw F ps q))) ?_
    refine polyEq_trans F (polyAddRaw_respect F (polyEq_refl F _)
      (polyAddRaw_respect F (polyEq_refl F _) (polyCons_respect F F.zero (polyDerivRaw_mul F ps q)))) ?_
    have hda : PolyEq F (polyDerivRaw F (a :: ps)) (polyAddRaw F ps (F.zero :: polyDerivRaw F ps)) := by
      intro n
      rw [polyCoeff_deriv, polyCoeff_add]
      cases n with
      | zero => dsimp only [polyCoeff, natCast]; rw [F.zero_add, F.one_mul, fld_add_zero]
      | succ n => dsimp only [polyCoeff, natCast]; rw [fld_add_mul, F.one_mul, polyCoeff_deriv, F.add_comm]; rfl
    refine polyEq_trans F ?_ (polyEq_symm F (polyAddRaw_respect F (polyMulRaw_respect_left F _ _ q hda)
      (polyEq_refl F _)))
    refine polyEq_trans F ?_ (polyEq_symm F (polyAddRaw_respect F (polyMulRaw_add_left F _ _ q)
      (polyEq_refl F _)))
    intro n
    dsimp only [polyMulRaw]
    rw [polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add, polyCoeff_add]
    have hsh1 : polyCoeff F (F.zero :: polyAddRaw F (polyMulRaw F (polyDerivRaw F ps) q) (polyMulRaw F ps (polyDerivRaw F q))) n =
        F.add (polyCoeff F (F.zero :: polyMulRaw F (polyDerivRaw F ps) q) n)
          (polyCoeff F (F.zero :: polyMulRaw F ps (polyDerivRaw F q)) n) := by
      cases n with
      | zero => exact (F.zero_add F.zero).symm
      | succ n => dsimp only [polyCoeff]; exact polyCoeff_add F _ _ n
    rw [hsh1, polyCoeff_smul F F.zero, fld_zero_mul, F.zero_add]
    -- Rearrange 4 terms: A + (B + (C + D)) = (B + C) + (A + D)
    rw [F.add_comm (polyCoeff F (polySmulRaw F a (polyDerivRaw F q)) n),
      F.add_assoc (polyCoeff F (polyMulRaw F ps q) n),
      F.add_assoc (polyCoeff F (polyMulRaw F ps q) n),
      F.add_assoc (polyCoeff F (F.zero :: polyMulRaw F (polyDerivRaw F ps) q) n),
      F.add_comm (polyCoeff F (F.zero :: polyMulRaw F ps (polyDerivRaw F q)) n)]

/-! ### Weyl Algebra `D_1` Lemmas -/

private theorem weylEq_refl {K : Type} (F : BaseField K) (P : List (List K)) : WeylEq F P P :=
  fun _ _ => rfl

private theorem weylEq_symm {K : Type} (F : BaseField K) {P Q : List (List K)} (h : WeylEq F P Q) :
    WeylEq F Q P := fun j i => (h j i).symm

private theorem weylEq_trans {K : Type} (F : BaseField K) {P Q R : List (List K)}
    (h1 : WeylEq F P Q) (h2 : WeylEq F Q R) : WeylEq F P R := fun j i => (h1 j i).trans (h2 j i)

private theorem weyl_quot_exact {K : Type} (F : BaseField K) {P Q : List (List K)}
    (h : (Quot.mk (WeylEq F) P : Weyl1 F) = Quot.mk (WeylEq F) Q) : WeylEq F P Q := by
  let Pr : Weyl1 F → Prop := Quot.lift (fun X => WeylEq F P X)
    (fun X Y hXY => propext ⟨fun hPX => weylEq_trans F hPX hXY,
      fun hPY => weylEq_trans F hPY (weylEq_symm F hXY)⟩)
  have hP : Pr (Quot.mk (WeylEq F) P) := weylEq_refl F P
  rw [h] at hP
  exact hP

private theorem weylCoeff_add {K : Type} (F : BaseField K) :
    ∀ (P Q : List (List K)) (j i : Nat),
      weylCoeff F (weylAddRaw F P Q) j i = F.add (weylCoeff F P j i) (weylCoeff F Q j i)
  | [], Q, j, i => (F.zero_add _).symm
  | c :: ps, [], j, i => (fld_add_zero F _).symm
  | c :: _, d :: _, 0, i => polyCoeff_add F c d i
  | _ :: ps, _ :: qs, j + 1, i => weylCoeff_add F ps qs j i

private theorem weylCoeff_mulPoly {K : Type} (F : BaseField K) (c : List K) :
    ∀ (Q : List (List K)) (j i : Nat),
      weylCoeff F (weylMulPolyRaw F c Q) j i =
        match Q[j]? with
        | none => F.zero
        | some d => polyCoeff F (polyMulRaw F c d) i
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: qs, j + 1, i => weylCoeff_mulPoly F c qs j i

private theorem weylCoeff_map {K : Type} (F : BaseField K) (f : List K → List K)
    (hf0 : PolyEq F (f []) []) :
    ∀ (Q : List (List K)) (j i : Nat),
      weylCoeff F (Q.map f) j i =
        match Q[j]? with
        | none => F.zero
        | some d => polyCoeff F (f d) i
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: qs, j + 1, i => weylCoeff_map F f hf0 qs j i

private theorem weylAddRaw_respect {K : Type} (F : BaseField K) {P1 P2 Q1 Q2 : List (List K)}
    (hP : WeylEq F P1 P2) (hQ : WeylEq F Q1 Q2) :
    WeylEq F (weylAddRaw F P1 Q1) (weylAddRaw F P2 Q2) := by
  intro j i; rw [weylCoeff_add, weylCoeff_add, hP j i, hQ j i]

private theorem polyMulRaw_zero_right {K : Type} (F : BaseField K) :
    ∀ (c : List K), PolyEq F (polyMulRaw F c []) []
  | [] => polyEq_refl F []
  | a :: cs => by
    intro k; dsimp only [polyMulRaw]
    rw [polyCoeff_add, polyCoeff_smul]
    dsimp only [polyCoeff]
    rw [fld_mul_zero, F.zero_add]
    cases k with | zero => rfl | succ k => exact polyMulRaw_zero_right F cs k

private theorem weylMulPolyRaw_respect {K : Type} (F : BaseField K) {c1 c2 : List K}
    (hc : PolyEq F c1 c2) :
    ∀ {Q1 Q2 : List (List K)}, WeylEq F Q1 Q2 →
      WeylEq F (weylMulPolyRaw F c1 Q1) (weylMulPolyRaw F c2 Q2)
  | [], [], _ => weylEq_refl F []
  | [], d :: qs, hQ => by
    intro j i
    cases j with
    | zero =>
      dsimp only [weylMulPolyRaw, List.map, weylCoeff]
      exact (polyEq_trans F (polyMulRaw_respect_right F c2 d [] (fun k => (hQ 0 k).symm))
        (polyMulRaw_zero_right F c2) i).symm
    | succ j =>
      dsimp only [weylMulPolyRaw, List.map, weylCoeff]
      exact weylMulPolyRaw_respect F hc (Q1 := []) (Q2 := qs) (fun j' i' => hQ (j' + 1) i') j i
  | d :: qs, [], hQ => by
    intro j i
    cases j with
    | zero =>
      dsimp only [weylMulPolyRaw, List.map, weylCoeff]
      exact polyEq_trans F (polyMulRaw_respect_right F c1 d [] (fun k => hQ 0 k))
        (polyMulRaw_zero_right F c1) i
    | succ j =>
      dsimp only [weylMulPolyRaw, List.map, weylCoeff]
      exact weylMulPolyRaw_respect F hc (Q1 := qs) (Q2 := []) (fun j' i' => hQ (j' + 1) i') j i
  | d1 :: qs1, d2 :: qs2, hQ => by
    intro j i
    cases j with
    | zero =>
      dsimp only [weylMulPolyRaw, List.map, weylCoeff]
      exact polyEq_trans F (polyMulRaw_respect_left F c1 c2 d1 hc)
        (polyMulRaw_respect_right F c2 d1 d2 (fun k => hQ 0 k)) i
    | succ j =>
      dsimp only [weylMulPolyRaw, List.map, weylCoeff]
      exact weylMulPolyRaw_respect F hc (Q1 := qs1) (Q2 := qs2) (fun j' i' => hQ (j' + 1) i') j i

private theorem weylMulDLeftRaw_respect {K : Type} (F : BaseField K) {Q1 Q2 : List (List K)}
    (hQ : WeylEq F Q1 Q2) : WeylEq F (weylMulDLeftRaw F Q1) (weylMulDLeftRaw F Q2) := by
  dsimp only [weylMulDLeftRaw]
  refine weylAddRaw_respect F ?_ ?_
  · have hmap : ∀ (A B : List (List K)), WeylEq F A B →
        WeylEq F (A.map (polyDerivRaw F)) (B.map (polyDerivRaw F)) := by
      intro A; induction A with
      | nil =>
        intro B hB; induction B with
        | nil => exact weylEq_refl F []
        | cons d qs ih =>
          intro j i; cases j with
          | zero => exact (polyDerivRaw_respect F (p1 := d) (p2 := []) (fun k => (hB 0 k).symm) i).symm
          | succ j => exact ih (fun j' i' => hB (j' + 1) i') j i
      | cons d1 qs1 ih =>
        intro B hB; cases B with
        | nil =>
          intro j i; cases j with
          | zero => exact polyDerivRaw_respect F (p1 := d1) (p2 := []) (fun k => hB 0 k) i
          | succ j => exact ih [] (fun j' i' => hB (j' + 1) i') j i
        | cons d2 qs2 =>
          intro j i; cases j with
          | zero => exact polyDerivRaw_respect F (p1 := d1) (p2 := d2) (fun k => hB 0 k) i
          | succ j => exact ih qs2 (fun j' i' => hB (j' + 1) i') j i
    exact hmap Q1 Q2 hQ
  · intro j i; cases j with | zero => rfl | succ j => exact hQ j i

private theorem weylMulRaw_respect_right {K : Type} (F : BaseField K) :
    ∀ (P Q1 Q2 : List (List K)), WeylEq F Q1 Q2 →
      WeylEq F (weylMulRaw F P Q1) (weylMulRaw F P Q2)
  | [], _, _, _ => weylEq_refl F []
  | c :: rest, Q1, Q2, hQ =>
    weylAddRaw_respect F (weylMulPolyRaw_respect F (polyEq_refl F c) hQ)
      (weylMulRaw_respect_right F rest _ _ (weylMulDLeftRaw_respect F hQ))

private theorem weylMulRaw_zero_left {K : Type} (F : BaseField K) :
    ∀ (P Q : List (List K)), WeylEq F P [] → WeylEq F (weylMulRaw F P Q) []
  | [], _, _ => weylEq_refl F []
  | c :: rest, Q, hP => by
    have hc : PolyEq F c [] := fun i => hP 0 i
    have h1 : WeylEq F (weylMulPolyRaw F c Q) [] :=
      weylEq_trans F (weylMulPolyRaw_respect F hc (weylEq_refl F Q)) (by
        clear hc hP rest; induction Q with
        | nil => exact weylEq_refl F []
        | cons d qs ih =>
          intro j i; cases j with
          | zero => rfl
          | succ j => exact ih j i)
    have h2 : WeylEq F (weylMulRaw F rest (weylMulDLeftRaw F Q)) [] :=
      weylMulRaw_zero_left F rest _ (fun j i => hP (j + 1) i)
    intro j i; dsimp only [weylMulRaw]
    rw [weylCoeff_add, h1 j i, h2 j i]; exact F.zero_add F.zero

private theorem weylMulRaw_respect_left {K : Type} (F : BaseField K) :
    ∀ (P1 P2 Q : List (List K)), WeylEq F P1 P2 →
      WeylEq F (weylMulRaw F P1 Q) (weylMulRaw F P2 Q)
  | [], P2, Q, hP => weylEq_symm F (weylMulRaw_zero_left F P2 Q (weylEq_symm F hP))
  | c :: rest, [], Q, hP => weylMulRaw_zero_left F (c :: rest) Q hP
  | c1 :: r1, c2 :: r2, Q, hP =>
    weylAddRaw_respect F (weylMulPolyRaw_respect F (fun i => hP 0 i) (weylEq_refl F Q))
      (weylMulRaw_respect_left F r1 r2 _ (fun j i => hP (j + 1) i))

private theorem weylMulPolyRaw_add_right {K : Type} (F : BaseField K) (c : List K) :
    ∀ (Q1 Q2 : List (List K)),
      WeylEq F (weylMulPolyRaw F c (weylAddRaw F Q1 Q2))
        (weylAddRaw F (weylMulPolyRaw F c Q1) (weylMulPolyRaw F c Q2))
  | [], Q2 => weylEq_refl F _
  | d :: qs, [] => by
    intro j i; rw [weylCoeff_add]; exact (fld_add_zero F _).symm
  | d1 :: qs1, d2 :: qs2 => by
    intro j i; cases j with
    | zero =>
      dsimp only [weylMulPolyRaw, weylAddRaw, List.map, weylCoeff]
      exact polyMulRaw_add_right F c d1 d2 i
    | succ j =>
      exact weylMulPolyRaw_add_right F c qs1 qs2 j i

private theorem weylMulPolyRaw_add_left {K : Type} (F : BaseField K) (c1 c2 : List K) :
    ∀ (Q : List (List K)),
      WeylEq F (weylMulPolyRaw F (polyAddRaw F c1 c2) Q)
        (weylAddRaw F (weylMulPolyRaw F c1 Q) (weylMulPolyRaw F c2 Q))
  | [] => weylEq_refl F []
  | d :: qs => by
    intro j i; cases j with
    | zero => exact polyMulRaw_add_left F c1 c2 d i
    | succ j => exact weylMulPolyRaw_add_left F c1 c2 qs j i

private theorem weylMulPolyRaw_mul {K : Type} (F : BaseField K) (c1 c2 : List K) :
    ∀ (Q : List (List K)),
      WeylEq F (weylMulPolyRaw F (polyMulRaw F c1 c2) Q)
        (weylMulPolyRaw F c1 (weylMulPolyRaw F c2 Q))
  | [] => weylEq_refl F []
  | d :: qs => by
    intro j i; cases j with
    | zero => exact polyMulRaw_assoc F c1 c2 d i
    | succ j => exact weylMulPolyRaw_mul F c1 c2 qs j i

private theorem weylMulDLeftRaw_add {K : Type} (F : BaseField K) (Q1 Q2 : List (List K)) :
    WeylEq F (weylMulDLeftRaw F (weylAddRaw F Q1 Q2))
      (weylAddRaw F (weylMulDLeftRaw F Q1) (weylMulDLeftRaw F Q2)) := by
  have hmap : ∀ (A B : List (List K)),
      WeylEq F ((weylAddRaw F A B).map (polyDerivRaw F))
        (weylAddRaw F (A.map (polyDerivRaw F)) (B.map (polyDerivRaw F))) := by
    intro A; induction A with
    | nil => intro B; exact weylEq_refl F _
    | cons d1 qs1 ih =>
      intro B; cases B with
      | nil => intro j i; rw [weylCoeff_add]; exact (fld_add_zero F _).symm
      | cons d2 qs2 =>
        intro j i; cases j with
        | zero => exact polyDerivRaw_add F d1 d2 i
        | succ j => exact ih qs2 j i
  intro j i
  dsimp only [weylMulDLeftRaw]
  rw [weylCoeff_add, weylCoeff_add, weylCoeff_add, weylCoeff_add, hmap Q1 Q2 j i, weylCoeff_add]
  have hsh : weylCoeff F ([] :: weylAddRaw F Q1 Q2) j i =
      F.add (weylCoeff F ([] :: Q1) j i) (weylCoeff F ([] :: Q2) j i) := by
    cases j with
    | zero => exact (F.zero_add F.zero).symm
    | succ j => exact weylCoeff_add F Q1 Q2 j i
  rw [hsh, F.add_assoc, ← F.add_assoc (weylCoeff F (Q2.map (polyDerivRaw F)) j i),
    F.add_comm (weylCoeff F (Q2.map (polyDerivRaw F)) j i), F.add_assoc, ← F.add_assoc]

private theorem weylMulPolyRaw_nil_left {K : Type} (F : BaseField K) :
    ∀ (Q : List (List K)), WeylEq F (weylMulPolyRaw F [] Q) []
  | [] => weylEq_refl F []
  | _ :: qs => fun j i => by cases j with | zero => rfl | succ j => exact weylMulPolyRaw_nil_left F qs j i

private theorem weylMulDLeftRaw_mulPoly {K : Type} (F : BaseField K) (c : List K) :
    ∀ (Q : List (List K)),
      WeylEq F (weylMulDLeftRaw F (weylMulPolyRaw F c Q))
        (weylAddRaw F (weylMulPolyRaw F (polyDerivRaw F c) Q)
          (weylMulPolyRaw F c (weylMulDLeftRaw F Q)))
  | Q => by
    have hmap : ∀ (A : List (List K)),
        WeylEq F ((weylMulPolyRaw F c A).map (polyDerivRaw F))
          (weylAddRaw F (weylMulPolyRaw F (polyDerivRaw F c) A)
            (weylMulPolyRaw F c (A.map (polyDerivRaw F)))) := by
      intro A; induction A with
      | nil => exact weylEq_refl F []
      | cons d qs ih =>
        intro j i; cases j with
        | zero =>
          dsimp only [weylMulPolyRaw, weylAddRaw, List.map, weylCoeff]
          exact polyDerivRaw_mul F c d i
        | succ j => exact ih j i
    dsimp only [weylMulDLeftRaw]
    refine weylEq_trans F (weylAddRaw_respect F (hmap Q) (weylEq_refl F _)) ?_
    refine weylEq_trans F ?_ (weylEq_symm F (weylAddRaw_respect F (weylEq_refl F _)
      (weylMulPolyRaw_add_right F c _ _)))
    intro j i
    rw [weylCoeff_add, weylCoeff_add, weylCoeff_add, weylCoeff_add, F.add_assoc]
    congr 1; congr 1
    cases j with
    | zero =>
      dsimp only [weylMulPolyRaw, List.map, weylCoeff]
      exact (polyMulRaw_zero_right F c i).symm
    | succ j => rfl

private theorem weylMulRaw_add_right {K : Type} (F : BaseField K) :
    ∀ (P Q1 Q2 : List (List K)),
      WeylEq F (weylMulRaw F P (weylAddRaw F Q1 Q2))
        (weylAddRaw F (weylMulRaw F P Q1) (weylMulRaw F P Q2))
  | [], _, _ => weylEq_refl F []
  | c :: rest, Q1, Q2 => by
    dsimp only [weylMulRaw]
    refine weylEq_trans F (weylAddRaw_respect F (weylMulPolyRaw_add_right F c Q1 Q2)
      (weylEq_trans F (weylMulRaw_respect_right F rest _ _ (weylMulDLeftRaw_add F Q1 Q2))
        (weylMulRaw_add_right F rest _ _))) ?_
    intro j i
    simp only [weylCoeff_add]
    rw [F.add_assoc, ← F.add_assoc (weylCoeff F (weylMulPolyRaw F c Q2) j i),
      F.add_comm (weylCoeff F (weylMulPolyRaw F c Q2) j i), F.add_assoc, ← F.add_assoc]

private theorem weylMulRaw_add_left {K : Type} (F : BaseField K) :
    ∀ (P1 P2 Q : List (List K)),
      WeylEq F (weylMulRaw F (weylAddRaw F P1 P2) Q)
        (weylAddRaw F (weylMulRaw F P1 Q) (weylMulRaw F P2 Q))
  | [], P2, Q => weylEq_refl F _
  | c :: r1, [], Q => by intro j i; rw [weylCoeff_add]; exact (fld_add_zero F _).symm
  | c1 :: r1, c2 :: r2, Q => by
    dsimp only [weylAddRaw, weylMulRaw]
    refine weylEq_trans F (weylAddRaw_respect F (weylMulPolyRaw_add_left F c1 c2 Q)
      (weylMulRaw_add_left F r1 r2 _)) ?_
    intro j i
    simp only [weylCoeff_add]
    rw [F.add_assoc, ← F.add_assoc (weylCoeff F (weylMulPolyRaw F c2 Q) j i),
      F.add_comm (weylCoeff F (weylMulPolyRaw F c2 Q) j i), F.add_assoc, ← F.add_assoc]

private theorem weylMulRaw_mulPoly_left {K : Type} (F : BaseField K) (c : List K) :
    ∀ (P Q : List (List K)),
      WeylEq F (weylMulRaw F (weylMulPolyRaw F c P) Q) (weylMulPolyRaw F c (weylMulRaw F P Q))
  | [], _ => weylEq_refl F []
  | d :: rest, Q => by
    dsimp only [weylMulPolyRaw, List.map, weylMulRaw]
    refine weylEq_trans F (weylAddRaw_respect F (weylMulPolyRaw_mul F c d Q)
      (weylMulRaw_mulPoly_left F c rest _)) ?_
    exact weylEq_symm F (weylMulPolyRaw_add_right F c _ _)

private theorem weylMulRaw_mulDLeft_left {K : Type} (F : BaseField K) :
    ∀ (P Q : List (List K)),
      WeylEq F (weylMulRaw F (weylMulDLeftRaw F P) Q) (weylMulDLeftRaw F (weylMulRaw F P Q))
  | [], Q => by
    dsimp only [weylMulDLeftRaw, List.map, weylAddRaw, weylMulRaw]
    intro j i
    rw [weylCoeff_add, weylMulPolyRaw_nil_left F Q j i]
    cases j <;> exact F.zero_add F.zero
  | c :: rest, Q => by
    dsimp only [weylMulDLeftRaw]
    refine weylEq_trans F (weylMulRaw_add_left F _ _ Q) ?_
    dsimp only [List.map, weylMulRaw]
    have hshift : WeylEq F (weylMulRaw F ([] :: c :: rest) Q)
        (weylMulRaw F (c :: rest) (weylMulDLeftRaw F Q)) := by
      intro j i
      dsimp only [weylMulRaw]
      rw [weylCoeff_add, weylMulPolyRaw_nil_left F Q j i]
      dsimp only [weylCoeff]
      rw [F.zero_add]
    refine weylEq_trans F (weylAddRaw_respect F (weylEq_refl F _) hshift) ?_
    dsimp only [weylMulRaw]
    have hih := weylMulRaw_mulDLeft_left F rest (weylMulDLeftRaw F Q)
    have hcomb : WeylEq F
        (weylAddRaw F
          (weylAddRaw F (weylMulPolyRaw F (polyDerivRaw F c) Q)
            (weylMulRaw F (rest.map (polyDerivRaw F)) (weylMulDLeftRaw F Q)))
          (weylAddRaw F (weylMulPolyRaw F c (weylMulDLeftRaw F Q))
            (weylMulRaw F rest (weylMulDLeftRaw F (weylMulDLeftRaw F Q)))))
        (weylAddRaw F
          (weylAddRaw F (weylMulPolyRaw F (polyDerivRaw F c) Q)
            (weylMulPolyRaw F c (weylMulDLeftRaw F Q)))
          (weylAddRaw F (weylMulRaw F (rest.map (polyDerivRaw F)) (weylMulDLeftRaw F Q))
            (weylMulRaw F rest (weylMulDLeftRaw F (weylMulDLeftRaw F Q))))) := by
      intro j i; simp only [weylCoeff_add]
      rw [F.add_assoc, ← F.add_assoc (weylCoeff F (weylMulRaw F (rest.map (polyDerivRaw F)) (weylMulDLeftRaw F Q)) j i),
        F.add_comm (weylCoeff F (weylMulRaw F (rest.map (polyDerivRaw F)) (weylMulDLeftRaw F Q)) j i),
        F.add_assoc, ← F.add_assoc]
    refine weylEq_trans F hcomb ?_
    refine weylEq_trans F (weylAddRaw_respect F (weylEq_symm F (weylMulDLeftRaw_mulPoly F c Q)) ?_)
      (weylEq_symm F (weylMulDLeftRaw_add F _ _))
    refine weylEq_trans F ?_ hih
    refine weylEq_symm F (weylEq_trans F (weylMulRaw_add_left F _ _ _) ?_)
    refine weylAddRaw_respect F (weylEq_refl F _) ?_
    intro j i; dsimp only [weylMulRaw]
    rw [weylCoeff_add]
    have h0' : ∀ (A : List (List K)) (j i : Nat), weylCoeff F (weylMulPolyRaw F [] A) j i = F.zero := by
      intro A; induction A with
      | nil => intro _ _; rfl
      | cons _ qs ih => intro j i; cases j with | zero => rfl | succ j => exact ih j i
    rw [h0' _ j i, F.zero_add]

private theorem weylMulRaw_assoc {K : Type} (F : BaseField K) :
    ∀ (P Q R : List (List K)),
      WeylEq F (weylMulRaw F (weylMulRaw F P Q) R) (weylMulRaw F P (weylMulRaw F Q R))
  | [], _, _ => weylEq_refl F []
  | c :: rest, Q, R => by
    dsimp only [weylMulRaw]
    refine weylEq_trans F (weylMulRaw_add_left F _ _ R) ?_
    refine weylAddRaw_respect F (weylMulRaw_mulPoly_left F c Q R) ?_
    refine weylEq_trans F (weylMulRaw_assoc F rest (weylMulDLeftRaw F Q) R) ?_
    exact weylMulRaw_respect_right F rest _ _ (weylMulRaw_mulDLeft_left F Q R)

private theorem weylMulRaw_one_left {K : Type} (F : BaseField K) (Q : List (List K)) :
    WeylEq F (weylMulRaw F [[F.one]] Q) Q := by
  dsimp only [weylMulRaw]
  intro j i
  rw [weylCoeff_add]
  have h0 : weylCoeff F [] j i = F.zero := rfl
  rw [h0, fld_add_zero]
  clear h0; induction Q generalizing j with
  | nil => rfl
  | cons d qs ih =>
    cases j with
    | zero => exact polyMulRaw_one_left F d i
    | succ j => exact ih j

private theorem weylMulDLeftRaw_shift {K : Type} (F : BaseField K) (Q : List (List K)) :
    WeylEq F (weylMulDLeftRaw F ([] :: Q)) ([] :: weylMulDLeftRaw F Q) := by
  intro j i
  cases j with
  | zero => rfl
  | succ j => rfl

private theorem weylMulRaw_shift_right {K : Type} (F : BaseField K) :
    ∀ (P Q : List (List K)), WeylEq F (weylMulRaw F P ([] :: Q)) ([] :: weylMulRaw F P Q)
  | [], _ => fun j _ => by cases j <;> rfl
  | c :: rest, Q => by
    dsimp only [weylMulRaw]
    have h1 : WeylEq F (weylMulPolyRaw F c ([] :: Q)) ([] :: weylMulPolyRaw F c Q) := by
      intro j i; cases j with
      | zero => exact polyMulRaw_zero_right F c i
      | succ j => rfl
    have h2 : WeylEq F (weylMulRaw F rest (weylMulDLeftRaw F ([] :: Q)))
        ([] :: weylMulRaw F rest (weylMulDLeftRaw F Q)) :=
      weylEq_trans F (weylMulRaw_respect_right F rest _ _ (weylMulDLeftRaw_shift F Q))
        (weylMulRaw_shift_right F rest (weylMulDLeftRaw F Q))
    refine weylEq_trans F (weylAddRaw_respect F h1 h2) ?_
    intro j i; cases j with
    | zero => rfl
    | succ j => rfl

private theorem weylMulRaw_one_right {K : Type} (F : BaseField K) :
    ∀ (P : List (List K)), WeylEq F (weylMulRaw F P [[F.one]]) P
  | [] => weylEq_refl F []
  | c :: rest => by
    dsimp only [weylMulRaw]
    have h1 : WeylEq F (weylMulPolyRaw F c [[F.one]]) [c] := by
      intro j i; cases j with
      | zero => exact polyMulRaw_one_right F c i
      | succ j => rfl
    have hD1 : WeylEq F (weylMulDLeftRaw F [[F.one]]) [[], [F.one]] := by
      intro j i
      cases j with
      | zero => rfl
      | succ j => cases j with | zero => rfl | succ j => rfl
    have h2 : WeylEq F (weylMulRaw F rest (weylMulDLeftRaw F [[F.one]])) ([] :: rest) :=
      weylEq_trans F (weylMulRaw_respect_right F rest _ _ hD1)
        (weylEq_trans F (weylMulRaw_shift_right F rest [[F.one]])
          (fun j i => by cases j with | zero => rfl | succ j => exact weylMulRaw_one_right F rest j i))
    refine weylEq_trans F (weylAddRaw_respect F h1 h2) ?_
    intro j i; cases j with
    | zero => dsimp only [weylAddRaw, weylCoeff]; rw [polyCoeff_add]; exact fld_add_zero F _
    | succ j => rfl

/-! ### Spencer Augmentation & Right `D_1`-Module `Ω_1` -/

private theorem spencerAugRaw_zero {K : Type} (F : BaseField K) :
    ∀ (P : List (List K)), WeylEq F P [] → PolyEq F (spencerAugRaw F P) []
  | [], _ => polyEq_refl F []
  | c :: rest, hP => by
    have hc : PolyEq F c [] := fun i => hP 0 i
    have hr : PolyEq F (spencerAugRaw F rest) [] := spencerAugRaw_zero F rest (fun j i => hP (j + 1) i)
    intro i; dsimp only [spencerAugRaw]
    rw [polyCoeff_add, hc i]
    dsimp only [polyCoeff]
    rw [F.zero_add, polyCoeff_neg, polyCoeff_deriv, hr (i + 1)]
    dsimp only [polyCoeff]
    rw [fld_mul_zero, fld_neg_zero]

private theorem spencerAugRaw_respect {K : Type} (F : BaseField K) :
    ∀ (P1 P2 : List (List K)), WeylEq F P1 P2 → PolyEq F (spencerAugRaw F P1) (spencerAugRaw F P2)
  | [], P2, hP => polyEq_symm F (spencerAugRaw_zero F P2 (weylEq_symm F hP))
  | c :: rest, [], hP => spencerAugRaw_zero F (c :: rest) hP
  | c1 :: r1, c2 :: r2, hP =>
    polyAddRaw_respect F (fun i => hP 0 i)
      (polyNegRaw_respect F (polyDerivRaw_respect F (spencerAugRaw_respect F r1 r2 (fun j i => hP (j + 1) i))))

private theorem spencerAugRaw_add {K : Type} (F : BaseField K) :
    ∀ (P Q : List (List K)),
      PolyEq F (spencerAugRaw F (weylAddRaw F P Q)) (polyAddRaw F (spencerAugRaw F P) (spencerAugRaw F Q))
  | [], Q => polyEq_refl F _
  | c :: r1, [] => polyEq_symm F (polyAddRaw_zero_right F _)
  | c1 :: r1, c2 :: r2 => by
    dsimp only [weylAddRaw, spencerAugRaw]
    refine polyEq_trans F (polyAddRaw_respect F (polyEq_refl F _)
      (polyEq_trans F (polyNegRaw_respect F (polyEq_trans F (polyDerivRaw_respect F (spencerAugRaw_add F r1 r2))
        (polyDerivRaw_add F _ _))) (polyNegRaw_add F _ _))) ?_
    intro i; simp only [polyCoeff_add]
    rw [F.add_assoc, ← F.add_assoc (polyCoeff F c2 i), F.add_comm (polyCoeff F c2 i),
      F.add_assoc, ← F.add_assoc]

private theorem spencerAugRaw_mulDLeft {K : Type} (F : BaseField K) (P : List (List K)) :
    PolyEq F (spencerAugRaw F (weylMulDLeftRaw F P)) [] := by
  dsimp only [weylMulDLeftRaw]
  refine polyEq_trans F (spencerAugRaw_add F _ _) ?_
  have h1 : ∀ (A : List (List K)),
      PolyEq F (spencerAugRaw F (A.map (polyDerivRaw F))) (polyDerivRaw F (spencerAugRaw F A)) := by
    intro A; induction A with
    | nil => exact polyEq_refl F []
    | cons c rest ih =>
      dsimp only [List.map, spencerAugRaw]
      refine polyEq_trans F (polyAddRaw_respect F (polyEq_refl F _)
        (polyNegRaw_respect F (polyDerivRaw_respect F ih))) ?_
      refine polyEq_symm F (polyEq_trans F (polyDerivRaw_add F _ _)
        (polyAddRaw_respect F (polyEq_refl F _) (polyDerivRaw_neg F _)))
  refine polyEq_trans F (polyAddRaw_respect F (h1 P) (polyEq_refl F _)) ?_
  dsimp only [spencerAugRaw]
  refine polyEq_trans F (polyAddRaw_respect F (polyEq_refl F _) (polyAddRaw_zero_left F _)) ?_
  exact polyAddRaw_neg_right F _

private theorem spencerAugRaw_mul {K : Type} (F : BaseField K) :
    ∀ (P Q : List (List K)),
      PolyEq F (spencerAugRaw F (weylMulRaw F P Q)) (spencerAugRaw F (weylMulPolyRaw F (spencerAugRaw F P) Q))
  | [], Q => by
    dsimp only [weylMulRaw, spencerAugRaw]
    exact polyEq_symm F (spencerAugRaw_zero F _ (weylMulPolyRaw_nil_left F Q))
  | c :: rest, Q => by
    dsimp only [weylMulRaw, spencerAugRaw]
    refine polyEq_trans F (spencerAugRaw_add F _ _) ?_
    refine polyEq_trans F (polyAddRaw_respect F (polyEq_refl F _) (spencerAugRaw_mul F rest (weylMulDLeftRaw F Q))) ?_
    have hstep : ∀ (g : List K),
        PolyEq F (spencerAugRaw F (weylMulPolyRaw F g (weylMulDLeftRaw F Q)))
          (spencerAugRaw F (weylMulPolyRaw F (polyNegRaw F (polyDerivRaw F g)) Q)) := by
      intro g
      have h0 : PolyEq F (spencerAugRaw F (weylMulDLeftRaw F (weylMulPolyRaw F g Q))) [] :=
        spencerAugRaw_mulDLeft F _
      have h1 := polyEq_trans F (spencerAugRaw_respect F _ _ (weylMulDLeftRaw_mulPoly F g Q))
        (spencerAugRaw_add F _ _)
      have hsum := polyEq_trans F (polyEq_symm F h1) h0
      have hneg : PolyEq F (spencerAugRaw F (weylMulPolyRaw F (polyNegRaw F (polyDerivRaw F g)) Q))
          (polyNegRaw F (spencerAugRaw F (weylMulPolyRaw F (polyDerivRaw F g) Q))) := by
        have hadd : PolyEq F (polyAddRaw F (spencerAugRaw F (weylMulPolyRaw F (polyNegRaw F (polyDerivRaw F g)) Q))
            (spencerAugRaw F (weylMulPolyRaw F (polyDerivRaw F g) Q))) [] := by
          refine polyEq_trans F (polyEq_symm F (spencerAugRaw_add F _ _)) ?_
          refine polyEq_trans F (spencerAugRaw_respect F _ _ (weylEq_symm F (weylMulPolyRaw_add_left F _ _ Q))) ?_
          refine polyEq_trans F (spencerAugRaw_respect F _ _
            (weylMulPolyRaw_respect F (polyAddRaw_neg_left F _) (weylEq_refl F Q))) ?_
          exact spencerAugRaw_zero F _ (weylMulPolyRaw_nil_left F Q)
        intro i
        have hi := hadd i
        rw [polyCoeff_add] at hi
        have h2 := congrArg (fun t => F.add t (F.neg (polyCoeff F (spencerAugRaw F (weylMulPolyRaw F (polyDerivRaw F g) Q)) i))) hi
        dsimp only [polyCoeff] at h2
        rw [F.add_assoc, fld_add_neg, fld_add_zero, F.zero_add, ← polyCoeff_neg] at h2
        exact h2
      intro i
      have hi := hsum i
      rw [polyCoeff_add] at hi
      have h2 := congrArg (fun t => F.add (F.neg (polyCoeff F (spencerAugRaw F (weylMulPolyRaw F (polyDerivRaw F g) Q)) i)) t) hi
      dsimp only [polyCoeff] at h2
      rw [← F.add_assoc, F.neg_add_cancel, F.zero_add, fld_add_zero, ← polyCoeff_neg] at h2
      exact h2.trans (hneg i).symm
    refine polyEq_trans F (polyAddRaw_respect F (polyEq_refl F _) (hstep (spencerAugRaw F rest))) ?_
    exact polyEq_trans F (polyEq_symm F (spencerAugRaw_add F _ _))
      (spencerAugRaw_respect F _ _ (weylEq_symm F (weylMulPolyRaw_add_left F _ _ Q)))

private def spencerLift {K : Type} (F : BaseField K) : List (List K) → List (List K)
  | [] => []
  | _ :: rest => spencerAugRaw F rest :: spencerLift F rest

private theorem spencerLift_spec {K : Type} (F : BaseField K) :
    ∀ (P : List (List K)), PolyEq F (spencerAugRaw F P) [] →
      WeylEq F (weylMulDLeftRaw F (spencerLift F P)) P
  | [], _ => fun j _ => by cases j <;> rfl
  | c :: rest, h0 => by
    have htail : ∀ (A : List (List K)),
        WeylEq F (weylAddRaw F ((spencerLift F A).map (polyDerivRaw F)) (spencerAugRaw F A :: spencerLift F A)) A := by
      intro A; induction A with
      | nil => intro j _; cases j <;> rfl
      | cons d r ih =>
        intro j i
        cases j with
        | zero =>
          dsimp only [spencerLift, List.map, weylAddRaw, spencerAugRaw, weylCoeff]
          rw [polyCoeff_add, polyCoeff_add, polyCoeff_neg, F.add_comm (polyCoeff F d i),
            ← F.add_assoc, fld_add_neg, F.zero_add]
        | succ j => exact ih j i
    intro j i
    cases j with
    | zero =>
      dsimp only [weylMulDLeftRaw, spencerLift, List.map, weylAddRaw, weylCoeff]
      rw [polyCoeff_add]
      dsimp only [polyCoeff]
      rw [fld_add_zero]
      have hc := h0 i
      dsimp only [spencerAugRaw] at hc
      rw [polyCoeff_add, polyCoeff_neg] at hc
      have h2 := congrArg (fun t => F.add t (polyCoeff F (polyDerivRaw F (spencerAugRaw F rest)) i)) hc
      dsimp only [polyCoeff] at h2
      rw [F.add_assoc, F.neg_add_cancel, fld_add_zero, F.zero_add] at h2
      exact h2.symm
    | succ j =>
      exact htail rest j i

private theorem weylMulDLeftRaw_inj {K : Type} (F : BaseField K) (Q : List (List K))
    (h : WeylEq F (weylMulDLeftRaw F Q) []) : WeylEq F Q [] := by
  have hge : ∀ (j i : Nat), Q.length ≤ j → weylCoeff F Q j i = F.zero := by
    clear h; induction Q with
    | nil => intro _ _ _; rfl
    | cons _ qs ih =>
      intro j i hj
      cases j with
      | zero => simp at hj
      | succ j => exact ih j i (by simp at hj; omega)
  have hdown : ∀ (d : Nat), ∀ (j i : Nat), Q.length ≤ j + d → weylCoeff F Q j i = F.zero := by
    intro d; induction d with
    | zero => intro j i hj; exact hge j i (by omega)
    | succ d ih =>
      intro j i hj
      have hj1 : ∀ k, weylCoeff F Q (j + 1) k = F.zero := fun k => ih (j + 1) k (by omega)
      have hstep := h (j + 1) i
      dsimp only [weylMulDLeftRaw] at hstep
      rw [weylCoeff_add] at hstep
      have hderiv0 : weylCoeff F (Q.map (polyDerivRaw F)) (j + 1) i = F.zero := by
        have hmap_zero : ∀ (A : List (List K)) (m : Nat),
            (∀ k, weylCoeff F A m k = F.zero) → weylCoeff F (A.map (polyDerivRaw F)) m i = F.zero := by
          intro A; induction A with
          | nil => intro _ _; rfl
          | cons c qs ihA =>
            intro m hm
            cases m with
            | zero =>
              dsimp only [List.map, weylCoeff]
              have hci : polyCoeff F c (i + 1) = F.zero := hm (i + 1)
              rw [polyCoeff_deriv, hci, fld_mul_zero]
            | succ m => exact ihA m hm
        exact hmap_zero Q (j + 1) hj1
      rw [hderiv0, F.zero_add] at hstep
      exact hstep
  intro j i
  exact hdown Q.length j i (by omega)

/-! ### Transfer Module `B_{{0}|A^1} = K[∂]` (`deltaActRaw`) -/

private theorem deltaActPolyRaw_respect_right {K : Type} (F : BaseField K) :
    ∀ (c h1 h2 : List K), PolyEq F h1 h2 →
      PolyEq F (deltaActPolyRaw F c h1) (deltaActPolyRaw F c h2)
  | [], _, _, _ => polyEq_refl F []
  | a :: cs, h1, h2, hh =>
    polyAddRaw_respect F (polySmulRaw_respect F a hh)
      (deltaActPolyRaw_respect_right F cs _ _ (polyNegRaw_respect F (polyDerivRaw_respect F hh)))

private theorem deltaActPolyRaw_zero_left {K : Type} (F : BaseField K) :
    ∀ (c h : List K), PolyEq F c [] → PolyEq F (deltaActPolyRaw F c h) []
  | [], _, _ => polyEq_refl F []
  | a :: cs, h, hc => by
    have ha : a = F.zero := hc 0
    have hcs : PolyEq F cs [] := fun n => hc (n + 1)
    intro n; dsimp only [deltaActPolyRaw]
    rw [polyCoeff_add, polyCoeff_smul, ha, fld_zero_mul, F.zero_add]
    exact deltaActPolyRaw_zero_left F cs _ hcs n

private theorem deltaActPolyRaw_respect_left {K : Type} (F : BaseField K) :
    ∀ (c1 c2 h : List K), PolyEq F c1 c2 →
      PolyEq F (deltaActPolyRaw F c1 h) (deltaActPolyRaw F c2 h)
  | [], c2, h, hc => polyEq_symm F (deltaActPolyRaw_zero_left F c2 h (polyEq_symm F hc))
  | a :: cs, [], h, hc => deltaActPolyRaw_zero_left F (a :: cs) h hc
  | a :: cs, b :: ds, h, hc => by
    have hab : a = b := hc 0
    rw [hab]
    exact polyAddRaw_respect F (polyEq_refl F _)
      (deltaActPolyRaw_respect_left F cs ds _ (fun n => hc (n + 1)))

private theorem deltaActPolyRaw_add_right {K : Type} (F : BaseField K) :
    ∀ (c h1 h2 : List K),
      PolyEq F (deltaActPolyRaw F c (polyAddRaw F h1 h2))
        (polyAddRaw F (deltaActPolyRaw F c h1) (deltaActPolyRaw F c h2))
  | [], _, _ => polyEq_refl F []
  | a :: cs, h1, h2 => by
    dsimp only [deltaActPolyRaw]
    refine polyEq_trans F (polyAddRaw_respect F (polySmulRaw_add_right F a h1 h2)
      (polyEq_trans F (deltaActPolyRaw_respect_right F cs _ _
        (polyEq_trans F (polyNegRaw_respect F (polyDerivRaw_add F h1 h2)) (polyNegRaw_add F _ _)))
        (deltaActPolyRaw_add_right F cs _ _))) ?_
    intro n; simp only [polyCoeff_add]
    rw [F.add_assoc, ← F.add_assoc (polyCoeff F (polySmulRaw F a h2) n),
      F.add_comm (polyCoeff F (polySmulRaw F a h2) n), F.add_assoc, ← F.add_assoc]

private theorem deltaActPolyRaw_add_left {K : Type} (F : BaseField K) :
    ∀ (c1 c2 h : List K),
      PolyEq F (deltaActPolyRaw F (polyAddRaw F c1 c2) h)
        (polyAddRaw F (deltaActPolyRaw F c1 h) (deltaActPolyRaw F c2 h))
  | [], c2, h => polyEq_refl F _
  | a :: cs, [], h => polyEq_symm F (polyAddRaw_zero_right F _)
  | a :: cs, b :: ds, h => by
    dsimp only [polyAddRaw, deltaActPolyRaw]
    refine polyEq_trans F (polyAddRaw_respect F (polySmulRaw_add_left F a b h)
      (deltaActPolyRaw_add_left F cs ds _)) ?_
    intro n; simp only [polyCoeff_add]
    rw [F.add_assoc, ← F.add_assoc (polyCoeff F (polySmulRaw F b h) n),
      F.add_comm (polyCoeff F (polySmulRaw F b h) n), F.add_assoc, ← F.add_assoc]

private theorem deltaActPolyRaw_smul_left {K : Type} (F : BaseField K) (a : K) :
    ∀ (c h : List K),
      PolyEq F (deltaActPolyRaw F (polySmulRaw F a c) h) (polySmulRaw F a (deltaActPolyRaw F c h))
  | [], _ => polyEq_symm F (polySmulRaw_zero_left F [])
  | b :: cs, h => by
    dsimp only [polySmulRaw, List.map, deltaActPolyRaw]
    refine polyEq_trans F (polyAddRaw_respect F (polySmulRaw_mul F a b h)
      (deltaActPolyRaw_smul_left F a cs _)) ?_
    exact polyEq_symm F (polySmulRaw_add_right F a _ _)

private theorem deltaActPolyRaw_smul_right {K : Type} (F : BaseField K) (a : K) :
    ∀ (c h : List K),
      PolyEq F (deltaActPolyRaw F c (polySmulRaw F a h)) (polySmulRaw F a (deltaActPolyRaw F c h))
  | [], _ => polyEq_symm F (polySmulRaw_zero_left F [])
  | b :: cs, h => by
    dsimp only [deltaActPolyRaw]
    have h1 : PolyEq F (polySmulRaw F b (polySmulRaw F a h)) (polySmulRaw F a (polySmulRaw F b h)) := by
      intro n; simp only [polyCoeff_smul]; rw [← F.mul_assoc, F.mul_comm b a, F.mul_assoc]
    have h2 : PolyEq F (polyNegRaw F (polyDerivRaw F (polySmulRaw F a h)))
        (polySmulRaw F a (polyNegRaw F (polyDerivRaw F h))) := by
      intro n; rw [polyCoeff_neg, polyCoeff_deriv, polyCoeff_smul, polyCoeff_smul, polyCoeff_neg, polyCoeff_deriv]
      rw [← fld_mul_neg, ← fld_mul_neg, ← F.mul_assoc, F.mul_comm (natCast F (n + 1)) a, F.mul_assoc, fld_mul_neg]
    refine polyEq_trans F (polyAddRaw_respect F h1
      (polyEq_trans F (deltaActPolyRaw_respect_right F cs _ _ h2) (deltaActPolyRaw_smul_right F a cs _))) ?_
    exact polyEq_symm F (polySmulRaw_add_right F a _ _)

private theorem deltaActPolyRaw_negDeriv_comm {K : Type} (F : BaseField K) :
    ∀ (c h : List K),
      PolyEq F (deltaActPolyRaw F c (polyNegRaw F (polyDerivRaw F h)))
        (polyNegRaw F (polyDerivRaw F (deltaActPolyRaw F c h)))
  | [], _ => polyEq_refl F []
  | a :: cs, h => by
    dsimp only [deltaActPolyRaw]
    have h1 : PolyEq F (polySmulRaw F a (polyNegRaw F (polyDerivRaw F h)))
        (polyNegRaw F (polyDerivRaw F (polySmulRaw F a h))) := by
      intro n; rw [polyCoeff_smul, polyCoeff_neg, polyCoeff_deriv, polyCoeff_neg, polyCoeff_deriv, polyCoeff_smul]
      rw [← fld_mul_neg, ← fld_mul_neg, ← F.mul_assoc, F.mul_comm a (natCast F (n + 1)), F.mul_assoc, fld_mul_neg]
    refine polyEq_trans F (polyAddRaw_respect F h1 (deltaActPolyRaw_negDeriv_comm F cs _)) ?_
    exact polyEq_symm F (polyEq_trans F (polyNegRaw_respect F (polyDerivRaw_add F _ _)) (polyNegRaw_add F _ _))

private theorem deltaActPolyRaw_mul {K : Type} (F : BaseField K) :
    ∀ (c d h : List K),
      PolyEq F (deltaActPolyRaw F (polyMulRaw F c d) h) (deltaActPolyRaw F c (deltaActPolyRaw F d h))
  | [], _, _ => polyEq_refl F []
  | a :: cs, d, h => by
    dsimp only [polyMulRaw, deltaActPolyRaw]
    refine polyEq_trans F (deltaActPolyRaw_add_left F _ _ h) ?_
    refine polyAddRaw_respect F (deltaActPolyRaw_smul_left F a d h) ?_
    dsimp only [deltaActPolyRaw]
    refine polyEq_trans F (polyAddRaw_respect F (polySmulRaw_zero_left F h)
      (deltaActPolyRaw_mul F cs d _)) ?_
    refine polyEq_trans F (polyAddRaw_zero_left F _) ?_
    exact deltaActPolyRaw_respect_right F cs _ _ (deltaActPolyRaw_negDeriv_comm F d h)

private theorem deltaActPolyRaw_zero_right {K : Type} (F : BaseField K) :
    ∀ (c : List K), PolyEq F (deltaActPolyRaw F c []) []
  | [] => polyEq_refl F []
  | _ :: cs => polyEq_trans F (polyAddRaw_respect F (polyEq_refl F []) (deltaActPolyRaw_zero_right F cs))
      (polyAddRaw_zero_right F [])

private theorem deltaActPolyRaw_shift {K : Type} (F : BaseField K) :
    ∀ (c h : List K),
      PolyEq F (polyAddRaw F (deltaActPolyRaw F (polyDerivRaw F c) h)
          (deltaActPolyRaw F c (F.zero :: h)))
        (F.zero :: deltaActPolyRaw F c h)
  | [], _ => by intro n; cases n <;> rfl
  | a :: cs, h => by
    have hda : PolyEq F (polyDerivRaw F (a :: cs)) (polyAddRaw F cs (F.zero :: polyDerivRaw F cs)) := by
      intro n; rw [polyCoeff_deriv, polyCoeff_add]
      cases n with
      | zero => dsimp only [polyCoeff, natCast]; rw [F.zero_add, F.one_mul, fld_add_zero]
      | succ n => dsimp only [polyCoeff, natCast]; rw [fld_add_mul, F.one_mul, polyCoeff_deriv, F.add_comm]; rfl
    refine polyEq_trans F (polyAddRaw_respect F (polyEq_trans F (deltaActPolyRaw_respect_left F _ _ h hda)
      (deltaActPolyRaw_add_left F _ _ h)) (polyEq_refl F _)) ?_
    dsimp only [deltaActPolyRaw]
    have hzero_step : PolyEq F (polyAddRaw F (polySmulRaw F F.zero h)
        (deltaActPolyRaw F (polyDerivRaw F cs) (polyNegRaw F (polyDerivRaw F h))))
        (deltaActPolyRaw F (polyDerivRaw F cs) (polyNegRaw F (polyDerivRaw F h))) :=
      polyEq_trans F (polyAddRaw_respect F (polySmulRaw_zero_left F h) (polyEq_refl F _))
        (polyAddRaw_zero_left F _)
    have hnd : PolyEq F (polyNegRaw F (polyDerivRaw F (F.zero :: h)))
        (polyAddRaw F (polyNegRaw F h) (F.zero :: polyNegRaw F (polyDerivRaw F h))) := by
      refine polyEq_trans F (polyNegRaw_respect F (polyDerivRaw_shift F h)) ?_
      refine polyEq_trans F (polyNegRaw_add F _ _) ?_
      refine polyAddRaw_respect F (polyEq_refl F _) ?_
      intro n; cases n with
      | zero => exact fld_neg_zero F
      | succ n => rfl
    have hcs_neg : PolyEq F (polyAddRaw F (deltaActPolyRaw F cs h) (deltaActPolyRaw F cs (polyNegRaw F h))) [] := by
      refine polyEq_trans F (polyEq_symm F (deltaActPolyRaw_add_right F cs h (polyNegRaw F h))) ?_
      exact polyEq_trans F (deltaActPolyRaw_respect_right F cs _ [] (polyAddRaw_neg_right F h))
        (deltaActPolyRaw_zero_right F cs)
    have hih := deltaActPolyRaw_shift F cs (polyNegRaw F (polyDerivRaw F h))
    refine polyEq_trans F (polyAddRaw_respect F (polyAddRaw_respect F (polyEq_refl F _) hzero_step)
      (polyAddRaw_respect F (polyEq_refl F _)
        (polyEq_trans F (deltaActPolyRaw_respect_right F cs _ _ hnd)
          (deltaActPolyRaw_add_right F cs _ _)))) ?_
    intro n
    have hsm : polyCoeff F (polySmulRaw F a (F.zero :: h)) n =
        polyCoeff F (F.zero :: polySmulRaw F a h) n := by
      cases n with
      | zero => dsimp only [polyCoeff]; rw [polyCoeff_smul]; exact fld_mul_zero F a
      | succ n => dsimp only [polyCoeff]; rw [polyCoeff_smul, polyCoeff_smul]; rfl
    have hsh : polyCoeff F (F.zero :: polyAddRaw F (polySmulRaw F a h) (deltaActPolyRaw F cs (polyNegRaw F (polyDerivRaw F h)))) n =
        F.add (polyCoeff F (F.zero :: polySmulRaw F a h) n)
          (polyCoeff F (F.zero :: deltaActPolyRaw F cs (polyNegRaw F (polyDerivRaw F h))) n) := by
      cases n with
      | zero => exact (F.zero_add F.zero).symm
      | succ n => dsimp only [polyCoeff]; exact polyCoeff_add F _ _ n
    rw [hsh, ← hih n]
    simp only [polyCoeff_add]
    rw [hsm]
    have hcancel := hcs_neg n
    rw [polyCoeff_add] at hcancel
    dsimp only [polyCoeff] at hcancel
    rw [F.add_comm (polyCoeff F (F.zero :: polySmulRaw F a h) n),
      ← F.add_assoc, F.add_assoc (polyCoeff F (deltaActPolyRaw F cs h) n),
      F.add_comm (polyCoeff F (deltaActPolyRaw F (polyDerivRaw F cs) (polyNegRaw F (polyDerivRaw F h))) n),
      ← F.add_assoc (polyCoeff F (deltaActPolyRaw F cs h) n),
      ← F.add_assoc (polyCoeff F (deltaActPolyRaw F cs h) n), hcancel, F.zero_add,
      F.add_comm _ (polyCoeff F (F.zero :: polySmulRaw F a h) n)]
    rw [F.add_comm (polyCoeff F (deltaActPolyRaw F cs (F.zero :: polyNegRaw F (polyDerivRaw F h))) n)]

private theorem deltaActRaw_respect_right {K : Type} (F : BaseField K) :
    ∀ (P : List (List K)) (h1 h2 : List K), PolyEq F h1 h2 →
      PolyEq F (deltaActRaw F P h1) (deltaActRaw F P h2)
  | [], _, _, _ => polyEq_refl F []
  | c :: rest, h1, h2, hh =>
    polyAddRaw_respect F (deltaActPolyRaw_respect_right F c h1 h2 hh)
      (deltaActRaw_respect_right F rest _ _ (polyCons_respect F F.zero hh))

private theorem deltaActRaw_zero_left {K : Type} (F : BaseField K) :
    ∀ (P : List (List K)) (h : List K), WeylEq F P [] → PolyEq F (deltaActRaw F P h) []
  | [], _, _ => polyEq_refl F []
  | c :: rest, h, hP => by
    intro n; dsimp only [deltaActRaw]
    rw [polyCoeff_add, deltaActPolyRaw_zero_left F c h (fun i => hP 0 i) n]
    dsimp only [polyCoeff]
    rw [F.zero_add]
    exact deltaActRaw_zero_left F rest _ (fun j i => hP (j + 1) i) n

private theorem deltaActRaw_respect_left {K : Type} (F : BaseField K) :
    ∀ (P1 P2 : List (List K)) (h : List K), WeylEq F P1 P2 →
      PolyEq F (deltaActRaw F P1 h) (deltaActRaw F P2 h)
  | [], P2, h, hP => polyEq_symm F (deltaActRaw_zero_left F P2 h (weylEq_symm F hP))
  | c :: rest, [], h, hP => deltaActRaw_zero_left F (c :: rest) h hP
  | c1 :: r1, c2 :: r2, h, hP =>
    polyAddRaw_respect F (deltaActPolyRaw_respect_left F c1 c2 h (fun i => hP 0 i))
      (deltaActRaw_respect_left F r1 r2 _ (fun j i => hP (j + 1) i))

private theorem deltaActRaw_add_right {K : Type} (F : BaseField K) :
    ∀ (P : List (List K)) (h1 h2 : List K),
      PolyEq F (deltaActRaw F P (polyAddRaw F h1 h2))
        (polyAddRaw F (deltaActRaw F P h1) (deltaActRaw F P h2))
  | [], _, _ => polyEq_refl F []
  | c :: rest, h1, h2 => by
    dsimp only [deltaActRaw]
    refine polyEq_trans F (polyAddRaw_respect F (deltaActPolyRaw_add_right F c h1 h2)
      (polyEq_trans F (deltaActRaw_respect_right F rest _ _ (polyAddRaw_shift F h1 h2))
        (deltaActRaw_add_right F rest _ _))) ?_
    intro n; simp only [polyCoeff_add]
    rw [F.add_assoc, ← F.add_assoc (polyCoeff F (deltaActPolyRaw F c h2) n),
      F.add_comm (polyCoeff F (deltaActPolyRaw F c h2) n), F.add_assoc, ← F.add_assoc]

private theorem deltaActRaw_add_left {K : Type} (F : BaseField K) :
    ∀ (P1 P2 : List (List K)) (h : List K),
      PolyEq F (deltaActRaw F (weylAddRaw F P1 P2) h)
        (polyAddRaw F (deltaActRaw F P1 h) (deltaActRaw F P2 h))
  | [], P2, h => polyEq_refl F _
  | c :: r1, [], h => polyEq_symm F (polyAddRaw_zero_right F _)
  | c1 :: r1, c2 :: r2, h => by
    dsimp only [weylAddRaw, deltaActRaw]
    refine polyEq_trans F (polyAddRaw_respect F (deltaActPolyRaw_add_left F c1 c2 h)
      (deltaActRaw_add_left F r1 r2 _)) ?_
    intro n; simp only [polyCoeff_add]
    rw [F.add_assoc, ← F.add_assoc (polyCoeff F (deltaActPolyRaw F c2 h) n),
      F.add_comm (polyCoeff F (deltaActPolyRaw F c2 h) n), F.add_assoc, ← F.add_assoc]

private theorem deltaActRaw_mulPoly {K : Type} (F : BaseField K) (c : List K) :
    ∀ (Q : List (List K)) (h : List K),
      PolyEq F (deltaActRaw F (weylMulPolyRaw F c Q) h)
        (deltaActPolyRaw F c (deltaActRaw F Q h))
  | [], _ => polyEq_symm F (deltaActPolyRaw_zero_right F c)
  | d :: rest, h => by
    dsimp only [weylMulPolyRaw, List.map, deltaActRaw]
    refine polyEq_trans F (polyAddRaw_respect F (deltaActPolyRaw_mul F c d h)
      (deltaActRaw_mulPoly F c rest _)) ?_
    exact polyEq_symm F (deltaActPolyRaw_add_right F c _ _)

private theorem deltaActRaw_mulDLeft {K : Type} (F : BaseField K) :
    ∀ (Q : List (List K)) (h : List K),
      PolyEq F (deltaActRaw F (weylMulDLeftRaw F Q) h) (F.zero :: deltaActRaw F Q h)
  | [], _ => by intro n; cases n <;> rfl
  | d :: rest, h => by
    dsimp only [weylMulDLeftRaw]
    refine polyEq_trans F (deltaActRaw_add_left F _ _ h) ?_
    dsimp only [List.map, deltaActRaw]
    have hshift0 : PolyEq F (deltaActRaw F ([] :: d :: rest) h) (deltaActRaw F (d :: rest) (F.zero :: h)) := by
      dsimp only [deltaActRaw]; exact polyAddRaw_zero_left F _
    refine polyEq_trans F (polyAddRaw_respect F (polyEq_refl F _) hshift0) ?_
    dsimp only [deltaActRaw]
    have hcomb : PolyEq F
        (polyAddRaw F
          (polyAddRaw F (deltaActPolyRaw F (polyDerivRaw F d) h)
            (deltaActRaw F (rest.map (polyDerivRaw F)) (F.zero :: h)))
          (polyAddRaw F (deltaActPolyRaw F d (F.zero :: h))
            (deltaActRaw F rest (F.zero :: F.zero :: h))))
        (polyAddRaw F
          (polyAddRaw F (deltaActPolyRaw F (polyDerivRaw F d) h)
            (deltaActPolyRaw F d (F.zero :: h)))
          (polyAddRaw F (deltaActRaw F (rest.map (polyDerivRaw F)) (F.zero :: h))
            (deltaActRaw F rest (F.zero :: F.zero :: h)))) := by
      intro n; simp only [polyCoeff_add]
      rw [F.add_assoc, ← F.add_assoc (polyCoeff F (deltaActRaw F (rest.map (polyDerivRaw F)) (F.zero :: h)) n),
        F.add_comm (polyCoeff F (deltaActRaw F (rest.map (polyDerivRaw F)) (F.zero :: h)) n),
        F.add_assoc, ← F.add_assoc]
    refine polyEq_trans F hcomb ?_
    have hih := deltaActRaw_mulDLeft F rest (F.zero :: h)
    have hrest : PolyEq F
        (polyAddRaw F (deltaActRaw F (rest.map (polyDerivRaw F)) (F.zero :: h))
          (deltaActRaw F rest (F.zero :: F.zero :: h)))
        (deltaActRaw F (weylMulDLeftRaw F rest) (F.zero :: h)) := by
      dsimp only [weylMulDLeftRaw]
      refine polyEq_symm F (polyEq_trans F (deltaActRaw_add_left F _ _ _) ?_)
      refine polyAddRaw_respect F (polyEq_refl F _) ?_
      dsimp only [deltaActRaw]; exact polyAddRaw_zero_left F _
    refine polyEq_trans F (polyAddRaw_respect F (deltaActPolyRaw_shift F d h)
      (polyEq_trans F hrest hih)) ?_
    exact polyEq_symm F (polyAddRaw_shift F _ _)

private theorem deltaActRaw_mul {K : Type} (F : BaseField K) :
    ∀ (P Q : List (List K)) (h : List K),
      PolyEq F (deltaActRaw F (weylMulRaw F P Q) h) (deltaActRaw F P (deltaActRaw F Q h))
  | [], _, _ => polyEq_refl F []
  | c :: rest, Q, h => by
    dsimp only [weylMulRaw, deltaActRaw]
    refine polyEq_trans F (deltaActRaw_add_left F _ _ h) ?_
    refine polyAddRaw_respect F (deltaActRaw_mulPoly F c Q h) ?_
    refine polyEq_trans F (deltaActRaw_mul F rest (weylMulDLeftRaw F Q) h) ?_
    exact deltaActRaw_respect_right F rest _ _ (deltaActRaw_mulDLeft F Q h)

/-! ### Assembling Part 3a -/

private def weylNegRaw {K : Type} (F : BaseField K) (P : List (List K)) : List (List K) :=
  P.map (polyNegRaw F)

private theorem weylCoeff_neg {K : Type} (F : BaseField K) :
    ∀ (P : List (List K)) (j i : Nat), weylCoeff F (weylNegRaw F P) j i = F.neg (weylCoeff F P j i)
  | [], _, _ => (fld_neg_zero F).symm
  | c :: _, 0, i => polyCoeff_neg F c i
  | _ :: ps, j + 1, i => weylCoeff_neg F ps j i

private def quotLift2 {α β γ : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a b₁ b₂, s b₁ b₂ → f a b₁ = f a b₂)
    (hl : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b) :
    Quot r → Quot s → γ :=
  Quot.lift (fun a => Quot.lift (f a) (hr a))
    (fun a₁ a₂ ha => funext fun q => Quot.inductionOn q (fun b => hl a₁ a₂ b ha))

private def weylRing {K : Type} (F : BaseField K) : AssocRing (Weyl1 F) where
  zero := Quot.mk (WeylEq F) []
  one := Quot.mk (WeylEq F) [[F.one]]
  add := quotLift2 (fun P Q => Quot.mk (WeylEq F) (weylAddRaw F P Q))
    (fun _ _ _ h => Quot.sound (weylAddRaw_respect F (weylEq_refl F _) h))
    (fun _ _ _ h => Quot.sound (weylAddRaw_respect F h (weylEq_refl F _)))
  neg := Quot.lift (fun P => Quot.mk (WeylEq F) (weylNegRaw F P))
    (fun _ _ h => Quot.sound (fun j i => by rw [weylCoeff_neg, weylCoeff_neg, h j i]))
  mul := quotLift2 (fun P Q => Quot.mk (WeylEq F) (weylMulRaw F P Q))
    (fun _ _ _ h => Quot.sound (weylMulRaw_respect_right F _ _ _ h))
    (fun _ _ _ h => Quot.sound (weylMulRaw_respect_left F _ _ _ h))
  add_assoc a b c := Quot.inductionOn a fun P => Quot.inductionOn b fun Q => Quot.inductionOn c fun R =>
    Quot.sound (fun j i => by simp only [weylCoeff_add]; exact F.add_assoc _ _ _)
  add_comm a b := Quot.inductionOn a fun P => Quot.inductionOn b fun Q =>
    Quot.sound (fun j i => by simp only [weylCoeff_add]; exact F.add_comm _ _)
  zero_add a := Quot.inductionOn a fun P => Quot.sound (weylEq_refl F P)
  neg_add_cancel a := Quot.inductionOn a fun P =>
    Quot.sound (fun j i => by rw [weylCoeff_add, weylCoeff_neg]; exact F.neg_add_cancel _)
  mul_assoc a b c := Quot.inductionOn a fun P => Quot.inductionOn b fun Q => Quot.inductionOn c fun R =>
    Quot.sound (weylMulRaw_assoc F P Q R)
  one_mul a := Quot.inductionOn a fun P => Quot.sound (weylMulRaw_one_left F P)
  mul_one a := Quot.inductionOn a fun P => Quot.sound (weylMulRaw_one_right F P)
  mul_add a b c := Quot.inductionOn a fun P => Quot.inductionOn b fun Q => Quot.inductionOn c fun R =>
    Quot.sound (weylMulRaw_add_right F P Q R)
  add_mul a b c := Quot.inductionOn a fun P => Quot.inductionOn b fun Q => Quot.inductionOn c fun R =>
    Quot.sound (weylMulRaw_add_left F P Q R)

private def omega1RightMod {K : Type} (F : BaseField K) : RightMod (weylRing F) (Poly F) where
  zero := Quot.mk (PolyEq F) []
  add := quotLift2 (fun p q => Quot.mk (PolyEq F) (polyAddRaw F p q))
    (fun _ _ _ h => Quot.sound (polyAddRaw_respect F (polyEq_refl F _) h))
    (fun _ _ _ h => Quot.sound (polyAddRaw_respect F h (polyEq_refl F _)))
  neg := Quot.lift (fun p => Quot.mk (PolyEq F) (polyNegRaw F p))
    (fun _ _ h => Quot.sound (polyNegRaw_respect F h))
  smul := quotLift2 (fun g P => Quot.mk (PolyEq F) (omega1ActRaw F g P))
    (fun g _ _ h => Quot.sound (spencerAugRaw_respect F _ _ (weylMulPolyRaw_respect F (polyEq_refl F g) h)))
    (fun _ _ P h => Quot.sound (spencerAugRaw_respect F _ _ (weylMulPolyRaw_respect F h (weylEq_refl F P))))
  add_assoc x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r =>
    Quot.sound (polyAddRaw_assoc F p q r)
  add_comm x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
    Quot.sound (polyAddRaw_comm F p q)
  zero_add x := Quot.inductionOn x fun p => Quot.sound (polyAddRaw_zero_left F p)
  neg_add_cancel x := Quot.inductionOn x fun p => Quot.sound (polyAddRaw_neg_left F p)
  smul_add x y d := Quot.inductionOn x fun g1 => Quot.inductionOn y fun g2 => Quot.inductionOn d fun P =>
    Quot.sound (polyEq_trans F (spencerAugRaw_respect F _ _ (weylMulPolyRaw_add_left F g1 g2 P))
      (spencerAugRaw_add F _ _))
  add_smul x d1 d2 := Quot.inductionOn x fun g => Quot.inductionOn d1 fun P => Quot.inductionOn d2 fun Q =>
    Quot.sound (polyEq_trans F (spencerAugRaw_respect F _ _ (weylMulPolyRaw_add_right F g P Q))
      (spencerAugRaw_add F _ _))
  mul_smul x d1 d2 := Quot.inductionOn x fun g => Quot.inductionOn d1 fun P => Quot.inductionOn d2 fun Q =>
    Quot.sound (by
      dsimp only [omega1ActRaw]
      exact polyEq_trans F (spencerAugRaw_respect F _ _ (weylEq_symm F (weylMulRaw_mulPoly_left F g P Q)))
        (spencerAugRaw_mul F (weylMulPolyRaw F g P) Q))
  one_smul x := Quot.inductionOn x fun g =>
    Quot.sound (by
      dsimp only [omega1ActRaw, weylMulPolyRaw, List.map, spencerAugRaw]
      refine polyEq_trans F (polyAddRaw_zero_right F _) (polyMulRaw_one_right F g))

private def spencerRes {K : Type} (F : BaseField K) : TwoTermFreeRes (omega1RightMod F) where
  gen := Quot.mk (WeylEq F) [[], [F.one]]
  aug := Quot.lift (fun P => Quot.mk (PolyEq F) (spencerAugRaw F P))
    (fun _ _ h => Quot.sound (spencerAugRaw_respect F _ _ h))
  rep := Quot.lift (fun g => Quot.mk (WeylEq F) [g])
    (fun _ _ h => Quot.sound (fun j i => by cases j with | zero => exact h i | succ j => rfl))
  aug_rep ω := Quot.inductionOn ω fun g =>
    Quot.sound (polyAddRaw_zero_right F g)
  aug_add d1 d2 := Quot.inductionOn d1 fun P => Quot.inductionOn d2 fun Q =>
    Quot.sound (spencerAugRaw_add F P Q)
  aug_smul d1 d2 := Quot.inductionOn d1 fun P => Quot.inductionOn d2 fun Q =>
    Quot.sound (spencerAugRaw_mul F P Q)
  exact_zero d := Quot.inductionOn d fun P => by
    constructor
    · intro h
      have h0 : PolyEq F (spencerAugRaw F P) [] := poly_quot_exact F h
      refine ⟨Quot.mk (WeylEq F) (spencerLift F P), ?_⟩
      apply Quot.sound
      have hmul : WeylEq F (weylMulRaw F [[], [F.one]] (spencerLift F P))
          (weylMulDLeftRaw F (spencerLift F P)) := by
        dsimp only [weylMulRaw]
        have h0' : WeylEq F (weylMulPolyRaw F [] (spencerLift F P)) [] := by
          intro j i; generalize spencerLift F P = A; induction A generalizing j with
          | nil => rfl | cons _ qs ih => cases j with | zero => rfl | succ j => exact ih j
        refine weylEq_trans F (weylAddRaw_respect F h0' (weylMulRaw_one_left F _)) ?_
        exact weylEq_refl F _
      exact weylEq_symm F (weylEq_trans F hmul (spencerLift_spec F P h0))
    · rintro ⟨q, hq⟩
      refine Quot.inductionOn q (fun Q hQ => ?_) hq
      have hP := weyl_quot_exact F hQ
      apply Quot.sound
      have hmul : WeylEq F (weylMulRaw F [[], [F.one]] Q) (weylMulDLeftRaw F Q) := by
        dsimp only [weylMulRaw]
        have h0' : WeylEq F (weylMulPolyRaw F [] Q) [] := by
          clear hQ hP; intro j i; induction Q generalizing j with
          | nil => rfl | cons _ qs ih => cases j with | zero => rfl | succ j => exact ih j
        exact weylEq_trans F (weylAddRaw_respect F h0' (weylMulRaw_one_left F _)) (weylEq_refl F _)
      exact polyEq_trans F (spencerAugRaw_respect F _ _ (weylEq_trans F hP hmul))
        (spencerAugRaw_mulDLeft F Q)
  left_mul_inj q1 q2 := Quot.inductionOn q1 fun Q1 => Quot.inductionOn q2 fun Q2 h => by
    have hmul : ∀ Q : List (List K), WeylEq F (weylMulRaw F [[], [F.one]] Q) (weylMulDLeftRaw F Q) := by
      intro Q; dsimp only [weylMulRaw]
      have h0' : WeylEq F (weylMulPolyRaw F [] Q) [] := by
        intro j i; induction Q generalizing j with
        | nil => rfl | cons _ qs ih => cases j with | zero => rfl | succ j => exact ih j
      refine weylEq_trans F (weylAddRaw_respect F h0' (weylMulRaw_one_left F _)) ?_
      exact weylEq_refl F _
    have heq := weylEq_trans F (weylEq_symm F (hmul Q1)) (weylEq_trans F (weyl_quot_exact F h) (hmul Q2))
    have hdiff : WeylEq F (weylMulDLeftRaw F (weylAddRaw F Q1 (weylNegRaw F Q2))) [] := by
      refine weylEq_trans F (weylMulDLeftRaw_add F Q1 (weylNegRaw F Q2)) ?_
      have hneg : WeylEq F (weylMulDLeftRaw F (weylNegRaw F Q2)) (weylNegRaw F (weylMulDLeftRaw F Q2)) := by
        have hadd : WeylEq F (weylAddRaw F (weylMulDLeftRaw F (weylNegRaw F Q2)) (weylMulDLeftRaw F Q2)) [] :=
          weylEq_trans F (weylEq_symm F (weylMulDLeftRaw_add F _ _))
            (weylEq_trans F
              (weylMulDLeftRaw_respect F (Q1 := weylAddRaw F (weylNegRaw F Q2) Q2) (Q2 := [])
                (fun j i => by rw [weylCoeff_add, weylCoeff_neg]; exact F.neg_add_cancel _))
              (fun j _ => by cases j <;> rfl))
        intro j i
        have hij := hadd j i
        rw [weylCoeff_add] at hij
        have h2 := congrArg (fun t => F.add t (F.neg (weylCoeff F (weylMulDLeftRaw F Q2) j i))) hij
        dsimp only [weylCoeff] at h2
        rw [F.add_assoc, fld_add_neg, fld_add_zero, F.zero_add, ← weylCoeff_neg] at h2
        exact h2
      intro j i
      rw [weylCoeff_add, hneg j i, weylCoeff_neg, heq j i]
      exact fld_add_neg F _
    have h0 := weylMulDLeftRaw_inj F _ hdiff
    apply Quot.sound
    intro j i
    have hij := h0 j i
    rw [weylCoeff_add, weylCoeff_neg] at hij
    have h2 := congrArg (fun t => F.add t (weylCoeff F Q2 j i)) hij
    dsimp only [weylCoeff] at h2
    rw [F.add_assoc, F.neg_add_cancel, fld_add_zero, F.zero_add] at h2
    exact h2

private def deltaLeftMod {K : Type} (F : BaseField K) : LeftMod (weylRing F) (Poly F) where
  zero := Quot.mk (PolyEq F) []
  add := quotLift2 (fun p q => Quot.mk (PolyEq F) (polyAddRaw F p q))
    (fun _ _ _ h => Quot.sound (polyAddRaw_respect F (polyEq_refl F _) h))
    (fun _ _ _ h => Quot.sound (polyAddRaw_respect F h (polyEq_refl F _)))
  neg := Quot.lift (fun p => Quot.mk (PolyEq F) (polyNegRaw F p))
    (fun _ _ h => Quot.sound (polyNegRaw_respect F h))
  smul := quotLift2 (fun P h => Quot.mk (PolyEq F) (deltaActRaw F P h))
    (fun P _ _ hh => Quot.sound (deltaActRaw_respect_right F P _ _ hh))
    (fun _ _ h hP => Quot.sound (deltaActRaw_respect_left F _ _ h hP))
  add_assoc x y z := Quot.inductionOn x fun p => Quot.inductionOn y fun q => Quot.inductionOn z fun r =>
    Quot.sound (polyAddRaw_assoc F p q r)
  add_comm x y := Quot.inductionOn x fun p => Quot.inductionOn y fun q =>
    Quot.sound (polyAddRaw_comm F p q)
  zero_add x := Quot.inductionOn x fun p => Quot.sound (polyAddRaw_zero_left F p)
  neg_add_cancel x := Quot.inductionOn x fun p => Quot.sound (polyAddRaw_neg_left F p)
  smul_add d x y := Quot.inductionOn d fun P => Quot.inductionOn x fun h1 => Quot.inductionOn y fun h2 =>
    Quot.sound (deltaActRaw_add_right F P h1 h2)
  add_smul d1 d2 x := Quot.inductionOn d1 fun P => Quot.inductionOn d2 fun Q => Quot.inductionOn x fun h =>
    Quot.sound (deltaActRaw_add_left F P Q h)
  mul_smul d1 d2 x := Quot.inductionOn d1 fun P => Quot.inductionOn d2 fun Q => Quot.inductionOn x fun h =>
    Quot.sound (deltaActRaw_mul F P Q h)
  one_smul x := Quot.inductionOn x fun h =>
    Quot.sound (by
      dsimp only [deltaActRaw, deltaActPolyRaw]
      refine polyEq_trans F (polyAddRaw_zero_right F _) ?_
      refine polyEq_trans F (polyAddRaw_zero_right F _) (polySmulRaw_one_left F h))

private def unitLeftMod {D : Type} (R : AssocRing D) : LeftMod R Unit where
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  neg_add_cancel _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

private def transferComplex {K : Type} (F : BaseField K) : NonNegLeftComplex (weylRing F) where
  obj
    | 0 => Poly F
    | _ + 1 => Unit
  mod
    | 0 => deltaLeftMod F
    | _ + 1 => unitLeftMod (weylRing F)
  diff
    | 0 => ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
    | _ + 1 => ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  d_sq _ _ := rfl

private theorem part3a (K : Type) (F : BaseField K) :
    ∃ (R : AssocRing (Weyl1 F))
      (RΩ : RightMod R (Poly F))
      (res : TwoTermFreeRes RΩ)
      (C : NonNegLeftComplex R)
      (s : C.obj 0)
      (iso : TotH0 res C → K)
      (Φ : Poly F → TotH0 res C),
      (∀ P Q : List (List K),
        R.mul (Quot.mk (WeylEq F) P) (Quot.mk (WeylEq F) Q) =
        Quot.mk (WeylEq F) (weylMulRaw F P Q)) ∧
      (res.gen = Quot.mk (WeylEq F) [[], [F.one]]) ∧
      (∀ P : List (List K),
        res.aug (Quot.mk (WeylEq F) P) = Quot.mk (PolyEq F) (spencerAugRaw F P)) ∧
      (∀ (g : List K) (P : List (List K)),
        RΩ.smul (Quot.mk (PolyEq F) g) (Quot.mk (WeylEq F) P) =
        Quot.mk (PolyEq F) (omega1ActRaw F g P)) ∧
      (∃ e : C.obj 0 → Poly F,
        (∀ x y, e x = e y → x = y) ∧
        (∀ h, ∃ x, e x = h) ∧
        (e s = Quot.mk (PolyEq F) [F.one]) ∧
        (∀ (P : List (List K)) (x : C.obj 0) (h : List K),
          e x = Quot.mk (PolyEq F) h →
          e ((C.mod 0).smul (Quot.mk (WeylEq F) P) x) =
          Quot.mk (PolyEq F) (deltaActRaw F P h))) ∧
      (∀ u v, iso u = iso v → u = v) ∧
      (∀ c, ∃ u, iso u = c) ∧
      (∀ d : Weyl1 F, ∃ h : IsTot0Cocycle res C ((C.mod 0).smul d s, (C.mod 1).zero),
        Φ (res.aug d) = totH0Mk res C ⟨((C.mod 0).smul d s, (C.mod 1).zero), h⟩) ∧
      (∀ g : List K, iso (Φ (Quot.mk (PolyEq F) g)) = polyCoeff F g 0) ∧
      (IsZeroCocycle C s) ∧
      (iso (Φ (Quot.mk (PolyEq F) [F.one])) ≠ F.zero) := by
  let R := weylRing F
  let RΩ := omega1RightMod F
  let res := spencerRes F
  let C := transferComplex F
  let s : C.obj 0 := Quot.mk (PolyEq F) [F.one]
  have hs : IsZeroCocycle C s := rfl
  let eval0 : Poly F → K := Quot.lift (fun p => polyCoeff F p 0) (fun _ _ h => h 0)
  have hgen_smul : ∀ h : List K,
      (C.mod 0).smul res.gen (Quot.mk (PolyEq F) h) = Quot.mk (PolyEq F) (F.zero :: h) := by
    intro h
    apply Quot.sound
    dsimp only [deltaActRaw, deltaActPolyRaw]
    refine polyEq_trans F (polyAddRaw_zero_left F _) ?_
    refine polyEq_trans F (polyAddRaw_zero_right F _) ?_
    refine polyEq_trans F (polyAddRaw_zero_right F _) ?_
    exact polySmulRaw_one_left F (F.zero :: h)
  let iso : TotH0 res C → K :=
    Quot.lift (fun x => eval0 x.val.1) (fun x y ⟨w, hw1, _⟩ => by
      rcases x with ⟨⟨x0, _⟩, _⟩
      rcases y with ⟨⟨y0, _⟩, _⟩
      dsimp only at hw1 ⊢
      refine Quot.inductionOn w (fun wl h1 => ?_) hw1
      rw [hgen_smul wl] at h1
      refine Quot.inductionOn x0 (fun xl h1' => Quot.inductionOn y0 (fun yl h1'' => ?_) h1') h1
      have heq := poly_quot_exact F h1'' 0
      rw [polyCoeff_add] at heq
      dsimp only [eval0, polyCoeff] at heq ⊢
      rw [fld_add_zero] at heq
      exact heq)
  obtain ⟨Φ, hΦ_aug, _⟩ := part1 (Weyl1 F) R (Poly F) RΩ res C s hs
  refine ⟨R, RΩ, res, C, s, iso, Φ,
    fun _ _ => rfl, rfl, fun _ => rfl, fun _ _ => rfl,
    ⟨id, fun _ _ h => h, fun h => ⟨h, rfl⟩, rfl, fun P x h hx => by dsimp only [id] at hx ⊢; rw [hx]; rfl⟩,
    ?_, ?_, hΦ_aug, ?_, hs, ?_⟩
  · -- iso injective
    intro u v huv
    refine Quot.inductionOn u (fun x => Quot.inductionOn v (fun y h => ?_)) huv
    rcases x with ⟨⟨x0, ⟨⟩⟩, hx⟩
    rcases y with ⟨⟨y0, ⟨⟩⟩, hy⟩
    refine Quot.inductionOn x0 (fun xl => Quot.inductionOn y0 (fun yl h' => ?_)) h
    dsimp only [iso, eval0] at h'
    apply Quot.sound
    refine ⟨Quot.mk (PolyEq F) (polyAddRaw F xl (polyNegRaw F yl)).tail, ?_, rfl⟩
    rw [hgen_smul]
    apply Quot.sound
    intro n
    rw [polyCoeff_add]
    cases n with
    | zero =>
      dsimp only [polyCoeff]
      rw [fld_add_zero]; exact h'
    | succ n =>
      dsimp only [polyCoeff]
      rw [polyCoeff_tail, polyCoeff_add, polyCoeff_neg,
        F.add_comm (polyCoeff F xl (n + 1)), ← F.add_assoc, fld_add_neg, F.zero_add]
  · -- iso surjective
    intro c
    exact ⟨totH0Mk res C ⟨(Quot.mk (PolyEq F) [c], ()), ⟨rfl, rfl⟩⟩, rfl⟩
  · -- iso (Φ [g]) = g_0
    intro g
    have hrep : res.aug (Quot.mk (WeylEq F) [g]) = Quot.mk (PolyEq F) g :=
      Quot.sound (polyAddRaw_zero_right F g)
    obtain ⟨h, hΦ⟩ := hΦ_aug (Quot.mk (WeylEq F) [g])
    rw [hrep] at hΦ
    rw [hΦ]
    dsimp only [iso, totH0Mk, eval0, C, transferComplex, deltaLeftMod, s, deltaActRaw]
    have hact : PolyEq F (deltaActRaw F [g] [F.one]) [polyCoeff F g 0] := by
      cases g with
      | nil => intro n; cases n <;> rfl
      | cons a cs =>
        dsimp only [deltaActRaw, deltaActPolyRaw]
        refine polyEq_trans F (polyAddRaw_zero_right F _) ?_
        have hzero : ∀ l : List K, PolyEq F (deltaActPolyRaw F l []) [] := by
          intro l; induction l with
          | nil => exact polyEq_refl F []
          | cons b ds ih =>
            dsimp only [deltaActPolyRaw]
            refine polyEq_trans F (polyAddRaw_respect F (polyEq_refl F []) ih) (polyAddRaw_zero_right F _)
        refine polyEq_trans F (polyAddRaw_respect F (polyEq_refl F _) (hzero cs)) ?_
        refine polyEq_trans F (polyAddRaw_zero_right F _) ?_
        intro n; cases n with
        | zero => dsimp only [polySmulRaw, List.map, polyCoeff]; exact fld_mul_one F a
        | succ n => rfl
    exact hact 0
  · -- iso (Φ [1]) ≠ 0
    have h1 : iso (Φ (Quot.mk (PolyEq F) [F.one])) = F.one := by
      have hrep : res.aug (Quot.mk (WeylEq F) [[F.one]]) = Quot.mk (PolyEq F) [F.one] :=
        Quot.sound (polyAddRaw_zero_right F [F.one])
      obtain ⟨h, hΦ⟩ := hΦ_aug (Quot.mk (WeylEq F) [[F.one]])
      rw [hrep] at hΦ
      rw [hΦ]
      change polyCoeff F (deltaActRaw F [[F.one]] [F.one]) 0 = F.one
      dsimp only [deltaActRaw, deltaActPolyRaw, polyAddRaw, polySmulRaw, List.map, polyCoeff]
      exact F.one_mul F.one
    rw [h1]
    exact F.one_ne_zero

/-! ### Part 4: Non-Vacuity (`Rat`) -/

private theorem part4 : ∃ (K : Type) (F : BaseField K), IsCharZero F := by
  refine ⟨Rat, {
    zero := 0
    one := 1
    add := (· + ·)
    neg := (- ·)
    mul := (· * ·)
    inv := fun x => x⁻¹
    add_assoc := Rat.add_assoc
    add_comm := Rat.add_comm
    zero_add := Rat.zero_add
    neg_add_cancel := fun a => by rw [Rat.add_comm, Rat.add_neg_cancel]
    mul_assoc := Rat.mul_assoc
    mul_comm := Rat.mul_comm
    one_mul := Rat.one_mul
    mul_add := Rat.mul_add
    one_ne_zero := by decide
    mul_inv_cancel := Rat.mul_inv_cancel
  }, ?_⟩
  have hcast : ∀ n : Nat, natCast {
    zero := (0 : Rat), one := 1, add := (· + ·), neg := (- ·), mul := (· * ·), inv := fun x => x⁻¹,
    add_assoc := Rat.add_assoc, add_comm := Rat.add_comm, zero_add := Rat.zero_add,
    neg_add_cancel := fun a => by rw [Rat.add_comm, Rat.add_neg_cancel],
    mul_assoc := Rat.mul_assoc, mul_comm := Rat.mul_comm, one_mul := Rat.one_mul,
    mul_add := Rat.mul_add, one_ne_zero := by decide, mul_inv_cancel := Rat.mul_inv_cancel
  } n = (n : Rat) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => dsimp only [natCast]; rw [ih]; exact (Rat.natCast_add n 1).symm
  intro n
  rw [hcast (n + 1)]
  intro h
  have h0 : ((n + 1 : Nat) : Rat).num = (0 : Rat).num := congrArg Rat.num h
  rw [Rat.num_natCast] at h0
  change ((n + 1 : Nat) : Int) = 0 at h0
  omega

end OMA_mo_298650_Proof

theorem OMA.solution : type_of% @OMA.S_mo_298650.main :=
  ⟨OMA_mo_298650_Proof.part1,
   OMA_mo_298650_Proof.part2,
   fun K F hchar => ⟨OMA_mo_298650_Proof.part3a K F, OMA_mo_298650_Proof.part3b K F hchar⟩,
   OMA_mo_298650_Proof.part4⟩
