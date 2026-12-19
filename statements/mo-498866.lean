import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 498866: Lyubeznik's 2-Column Mayer–Vietoris Spectral Sequence & Local Cohomology Torsion

In Lyubeznik's *On Some Local Cohomology Modules* (Theorem 2.1), the `n = 2` Mayer–Vietoris
double complex has two non-zero columns (`p = -1` and `p = 0`), corresponding to a short
exact sequence of cochain complexes `0 → A• —f→ B• —g→ C• → 0` with total complex
`Tot^n = A^{n+1} ⊕ B^n`, `d_Tot(a, b) = (-d_A a, f(a) + d_B b)`.

We formalize the complete resolution of both questions in MathOverflow 498866:
1. **Resolution of Question 1 (2-Column Spectral Sequence & Mayer–Vietoris Long Exact Sequence)**:
   - *Horizontal-first collapse*: the projection `(a, b) ↦ g(b)` induces a bijection
     `H^n(Tot•) ≃ H^n(C•)` for every `n ∈ ℤ`.
   - *Vertical-first filtration & connecting map*: the canonical maps `H^n(A) → H^n(B) → H^n(C) —δ^n→ H^{n+1}(A) → H^{n+1}(B)`
     form a long exact sequence at every `n ∈ ℤ`. In particular, the vertical-first
     `E_∞^{-1, n+1} = ker(H^{n+1}(f))` equals `im(δ^n : H^n(C) → H^{n+1}(A))` (contributing
     to total degree `n`, not `n+1`), which need **not** vanish even though the horizontal-first
     `E_∞^{-1, n+1}` vanishes.
2. **Resolution of Question 2 (Local Cohomology Torsion Functor Identities)**:
   For any commutative ring `A`, ideals `I₁, I₂ ⊆ A`, and `A`-module `E`, the `I`-torsion
   submodule `Γ_I(E)` satisfies:
   - `Γ_{I₁}(Γ_{I₁ ∩ I₂}(E)) = Γ_{I₁}(E)`,
   - `Γ_{I₁ + I₂}(Γ_{I₁ ∩ I₂}(E)) = Γ_{I₁ + I₂}(E)`,
   - `Γ_{I₁ + I₂}(E) = Γ_{I₁}(E) ∩ Γ_{I₂}(E)`.
3. **Non-Degenerate Counterexample to `E_∞^{vert,-1,q} = 0`**: An explicit short exact
   sequence of `ℤ`-cochain complexes `0 → A• → B• → C• → 0` where `H^1(B) = 0`,
   `H^0(C) ≠ 0`, `H^1(A) ≠ 0`, and `ker(H^1(f)) = im(δ^0) ≠ 0`.
4. **Non-Degenerate Torsion Witness (`ℤ/6ℤ` with `2ℤ, 3ℤ`)**: `Γ_{2ℤ}(ℤ/6ℤ) ≠ 0`,
   `Γ_{3ℤ}(ℤ/6ℤ) ≠ 0`, while `Γ_{2ℤ + 3ℤ}(ℤ/6ℤ) = 0`.
-/

namespace OMA.S_mo_498866

/-! ## Abelian Groups, Cochain Complexes, and Cohomology -/

/-- An abelian group with explicit operations and axioms. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)

/-- Product abelian group `A ⊕ B`. -/
def prodAbGroup (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc _ _ _ := Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
  zero_add _ := Prod.ext (A.zero_add _) (B.zero_add _)
  add_zero _ := Prod.ext (A.add_zero _) (B.add_zero _)
  add_left_neg _ := Prod.ext (A.add_left_neg _) (B.add_left_neg _)
  add_comm _ _ := Prod.ext (A.add_comm _ _) (B.add_comm _ _)

/-- A `ℤ`-graded cochain complex `(A•, d)` with `d^{n+1} ∘ d^n = 0`. -/
structure CochainComplex where
  obj : Int → AbGroup
  d : ∀ n : Int, AbHom (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).Carrier), (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

/-- A cochain map `φ : A• → B•`. -/
structure CochainMap (A B : CochainComplex) where
  f : ∀ n : Int, AbHom (A.obj n) (B.obj n)
  comm : ∀ (n : Int) (x : (A.obj n).Carrier),
    (B.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((A.d n).toFun x)

/-- Degree-`n` cocycles of a cochain complex `A`. -/
def Cocycle (A : CochainComplex) (n : Int) : Type :=
  { x : (A.obj n).Carrier // (A.d n).toFun x = (A.obj (n + 1)).zero }

/-- Coboundary relation on degree-`n` cocycles: `x ~ y` iff `∃ w ∈ A^{n-1}, d(w) = x - y`. -/
def CohomRel (A : CochainComplex) (n : Int) (x y : Cocycle A n) : Prop :=
  ∃ w : (A.obj (n - 1)).Carrier,
    (Int.sub_add_cancel n 1) ▸ (A.d (n - 1)).toFun w =
      (A.obj n).add x.1 ((A.obj n).neg y.1)

/-- Degree-`n` cohomology `H^n(A•)`. -/
def Cohom (A : CochainComplex) (n : Int) : Type :=
  Quot (CohomRel A n)

/-- Zero class in `H^n(A•)`. -/
def cohomZero (A : CochainComplex) (n : Int) : Cohom A n :=
  Quot.mk _ ⟨(A.obj n).zero, (A.d n).map_zero⟩

/-- Cocycle map induced by a cochain map `φ : A → B`. -/
def cocycleMap {A B : CochainComplex} (φ : CochainMap A B) (n : Int)
    (x : Cocycle A n) : Cocycle B n :=
  ⟨(φ.f n).toFun x.1, by rw [φ.comm, x.2, (φ.f (n + 1)).map_zero]⟩

/-- A short exact sequence of cochain complexes `0 → A• —f→ B• —g→ C• → 0`. -/
structure ShortExactComplex (A B C : CochainComplex) where
  f : CochainMap A B
  g : CochainMap B C
  f_inj : ∀ n, Function.Injective (f.f n).toFun
  g_surj : ∀ n, Function.Surjective (g.f n).toFun
  exact_B : ∀ n (b : (B.obj n).Carrier),
    (g.f n).toFun b = (C.obj n).zero ↔ ∃ a : (A.obj n).Carrier, (f.f n).toFun a = b

/-- The total complex `Tot^n = A^{n+1} ⊕ B^n` of the 2-column double complex `A• —f→ B•`
with `p = -1` (`A`) and `p = 0` (`B`), differential `d_Tot(a, b) = (-d_A a, f(a) + d_B b)`. -/
def totComplex {A B C : CochainComplex} (ses : ShortExactComplex A B C) : CochainComplex where
  obj n := prodAbGroup (A.obj (n + 1)) (B.obj n)
  d n :=
    { toFun := fun p =>
        ((A.obj (n + 1 + 1)).neg ((A.d (n + 1)).toFun p.1),
         (B.obj (n + 1)).add ((ses.f.f (n + 1)).toFun p.1) ((B.d n).toFun p.2))
      map_zero := by
        apply Prod.ext
        · dsimp [prodAbGroup]
          rw [(A.d (n + 1)).map_zero]
          have h := (A.obj (n + 1 + 1)).add_left_neg (A.obj (n + 1 + 1)).zero
          rw [(A.obj (n + 1 + 1)).add_zero] at h
          exact h
        · dsimp [prodAbGroup]
          rw [(ses.f.f (n + 1)).map_zero, (B.d n).map_zero, (B.obj (n + 1)).zero_add]
      map_add := fun x y => by
        apply Prod.ext
        · dsimp [prodAbGroup]
          rw [(A.d (n + 1)).map_add]
          let G := A.obj (n + 1 + 1)
          let u := (A.d (n + 1)).toFun x.1
          let v := (A.d (n + 1)).toFun y.1
          have h : G.add (G.add u v) (G.add (G.neg u) (G.neg v)) = G.zero := by
            rw [G.add_assoc, ← G.add_assoc v (G.neg u), G.add_comm v (G.neg u),
                G.add_assoc (G.neg u), G.add_comm v (G.neg v), G.add_left_neg,
                G.add_zero, G.add_comm u (G.neg u), G.add_left_neg]
          have h1 := congrArg (G.add (G.neg (G.add u v))) h
          rw [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_zero] at h1
          exact h1.symm
        · dsimp [prodAbGroup]
          rw [(ses.f.f (n + 1)).map_add, (B.d n).map_add]
          let G := B.obj (n + 1)
          let u1 := (ses.f.f (n + 1)).toFun x.1
          let u2 := (ses.f.f (n + 1)).toFun y.1
          let v1 := (B.d n).toFun x.2
          let v2 := (B.d n).toFun y.2
          change G.add (G.add u1 u2) (G.add v1 v2) = G.add (G.add u1 v1) (G.add u2 v2)
          rw [G.add_assoc, ← G.add_assoc u2 v1 v2, G.add_comm u2 v1, G.add_assoc v1 u2 v2, ← G.add_assoc]
      map_neg := fun x => by
        apply Prod.ext
        · dsimp [prodAbGroup]
          rw [(A.d (n + 1)).map_neg]
        · dsimp [prodAbGroup]
          rw [(ses.f.f (n + 1)).map_neg, (B.d n).map_neg]
          let G := B.obj (n + 1)
          let u := (ses.f.f (n + 1)).toFun x.1
          let v := (B.d n).toFun x.2
          have h : G.add (G.add u v) (G.add (G.neg u) (G.neg v)) = G.zero := by
            rw [G.add_assoc, ← G.add_assoc v (G.neg u), G.add_comm v (G.neg u),
                G.add_assoc (G.neg u), G.add_comm v (G.neg v), G.add_left_neg,
                G.add_zero, G.add_comm u (G.neg u), G.add_left_neg]
          have h1 := congrArg (G.add (G.neg (G.add u v))) h
          rw [← G.add_assoc, G.add_left_neg, G.zero_add, G.add_zero] at h1
          exact h1 }
  d_sq := fun n p => by
    apply Prod.ext
    · dsimp [prodAbGroup]
      rw [(A.d (n + 1 + 1)).map_neg, A.d_sq (n + 1) p.1]
      have h1 := (A.obj (n + 1 + 1 + 1)).add_left_neg (A.obj (n + 1 + 1 + 1)).zero
      rw [(A.obj (n + 1 + 1 + 1)).add_zero] at h1
      rw [h1, h1]
    · dsimp [prodAbGroup]
      rw [(ses.f.f (n + 1 + 1)).map_neg, (B.d (n + 1)).map_add, B.d_sq n p.2,
          (B.obj (n + 1 + 1)).add_zero, ses.f.comm (n + 1) p.1]
      exact (B.obj (n + 1 + 1)).add_left_neg _

/-- Projection cochain map `Tot• → C•`, `(a, b) ↦ g(b)`. -/
def totToC {A B C : CochainComplex} (ses : ShortExactComplex A B C) :
    CochainMap (totComplex ses) C where
  f n :=
    { toFun := fun p => (ses.g.f n).toFun p.2
      map_zero := (ses.g.f n).map_zero
      map_add := fun x y => (ses.g.f n).map_add x.2 y.2
      map_neg := fun x => (ses.g.f n).map_neg x.2 }
  comm n p := by
    dsimp [totComplex]
    rw [(ses.g.f (n + 1)).map_add,
        (ses.exact_B (n + 1) ((ses.f.f (n + 1)).toFun p.1)).mpr ⟨p.1, rfl⟩,
        (C.obj (n + 1)).zero_add, ses.g.comm n p.2]

/-! ## Commutative Rings, Ideals, and Local Cohomology Torsion Functor `Γ_I` -/

/-- A commutative unital ring. -/
structure CommRingStruct where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A module over a commutative ring `R`. -/
structure RModule (R : CommRingStruct) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

/-- An ideal of a commutative ring `R`. -/
structure Ideal (R : CommRingStruct) where
  mem : R.Carrier → Prop
  zero_mem : mem R.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (R.add x y)
  neg_mem : ∀ {x}, mem x → mem (R.neg x)
  mul_mem : ∀ r {x}, mem x → mem (R.mul r x)

/-- Intersection ideal `I₁ ∩ I₂`. -/
def idealInter {R : CommRingStruct} (I₁ I₂ : Ideal R) : Ideal R where
  mem x := I₁.mem x ∧ I₂.mem x
  zero_mem := ⟨I₁.zero_mem, I₂.zero_mem⟩
  add_mem hx hy := ⟨I₁.add_mem hx.1 hy.1, I₂.add_mem hx.2 hy.2⟩
  neg_mem hx := ⟨I₁.neg_mem hx.1, I₂.neg_mem hx.2⟩
  mul_mem := fun r _ hx => ⟨I₁.mul_mem r hx.1, I₂.mul_mem r hx.2⟩

/-- Sum ideal `I₁ + I₂`. -/
def idealSum {R : CommRingStruct} (I₁ I₂ : Ideal R) : Ideal R where
  mem x := ∃ a b, I₁.mem a ∧ I₂.mem b ∧ x = R.add a b
  zero_mem := ⟨R.zero, R.zero, I₁.zero_mem, I₂.zero_mem, (R.zero_add R.zero).symm⟩
  add_mem := by
    rintro _ _ ⟨a1, b1, ha1, hb1, rfl⟩ ⟨a2, b2, ha2, hb2, rfl⟩
    refine ⟨R.add a1 a2, R.add b1 b2, I₁.add_mem ha1 ha2, I₂.add_mem hb1 hb2, ?_⟩
    rw [R.add_assoc, ← R.add_assoc b1 a2 b2, R.add_comm b1 a2, R.add_assoc a2 b1 b2, ← R.add_assoc]
  neg_mem := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    refine ⟨R.neg a, R.neg b, I₁.neg_mem ha, I₂.neg_mem hb, ?_⟩
    have h : R.add (R.add a b) (R.add (R.neg a) (R.neg b)) = R.zero := by
      rw [R.add_assoc, ← R.add_assoc b (R.neg a), R.add_comm b (R.neg a),
          R.add_assoc (R.neg a), R.add_comm b (R.neg b), R.add_left_neg,
          R.add_zero, R.add_comm a (R.neg a), R.add_left_neg]
    have h1 := congrArg (R.add (R.neg (R.add a b))) h
    rw [← R.add_assoc, R.add_left_neg, R.zero_add, R.add_zero] at h1
    exact h1.symm
  mul_mem := by
    rintro r _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨R.mul r a, R.mul r b, I₁.mul_mem r ha, I₂.mul_mem r hb, R.left_distrib r a b⟩

/-- Finite product in a commutative ring `R`. -/
def ringFinProd (R : CommRingStruct) : ∀ n, (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.one
  | n + 1, f => R.mul (f ⟨0, Nat.zero_lt_succ n⟩) (ringFinProd R n (fun i => f i.succ))

/-- Membership in the `I`-torsion submodule `Γ_I(E)`:
`x ∈ Γ_I(E)` iff `∃ k, I^k · x = 0` (every `k`-fold product of elements of `I` annihilates `x`). -/
def InGamma {R : CommRingStruct} (I : Ideal R) (E : RModule R) (x : E.Carrier) : Prop :=
  ∃ k : Nat, ∀ (f : Fin k → R.Carrier), (∀ j, I.mem (f j)) → E.smul (ringFinProd R k f) x = E.zero

/-- `Γ_I(E)` as an `R`-submodule (carrier `{x : E.Carrier // InGamma I E x}`). -/
def gammaMod {R : CommRingStruct} (I : Ideal R) (E : RModule R) : RModule R where
  Carrier := { x : E.Carrier // InGamma I E x }
  zero := ⟨E.zero, ⟨0, fun _ _ => E.one_smul E.zero⟩⟩
  add x y := ⟨E.add x.1 y.1, by
    rcases x.2 with ⟨kx, hkx⟩
    rcases y.2 with ⟨ky, hky⟩
    refine ⟨kx + ky, fun f hf => ?_⟩
    -- We prove `ringFinProd R (kx + ky) f` kills both `x` and `y` via a helper in proof?
    -- Better: split `f` into prefix `kx` and suffix `ky`!
    have hcast : ∀ {a b : Nat} (h : a = b) (g : Fin a → R.Carrier),
        ringFinProd R a g = ringFinProd R b (fun i => g ⟨i.1, h ▸ i.2⟩) := by
      intro a b h g
      subst h
      rfl
    have hsplit : ∀ (m n : Nat) (g : Fin (m + n) → R.Carrier),
        ringFinProd R (m + n) g =
          R.mul (ringFinProd R m (fun i => g ⟨i.1, by omega⟩))
                (ringFinProd R n (fun j => g ⟨m + j.1, by omega⟩)) := by
      intro m n
      induction m with
      | zero =>
        intro g
        dsimp [ringFinProd]
        rw [R.one_mul, hcast (Nat.zero_add n) g]
        congr 1
        funext j
        congr 1
        apply Fin.ext
        dsimp
        omega
      | succ m ih =>
        intro g
        have hs : m + 1 + n = (m + n) + 1 := by omega
        have hstep : ringFinProd R (m + 1 + n) g =
            R.mul (g ⟨0, by omega⟩) (ringFinProd R (m + n) (fun k => g ⟨k.1 + 1, by omega⟩)) := by
          rw [hcast hs g]
          rfl
        rw [hstep, ih (fun k => g ⟨k.1 + 1, by omega⟩)]
        dsimp [ringFinProd]
        rw [R.mul_assoc]
        have hf1 : (fun i : Fin m => g ⟨i.1 + 1, by omega⟩) =
            (fun i : Fin m => g ⟨i.succ.1, by omega⟩) := by
          rfl
        have hf2 : (fun j : Fin n => g ⟨m + j.1 + 1, by omega⟩) =
            (fun j : Fin n => g ⟨m + 1 + j.1, by omega⟩) := by
          funext j; congr 1; apply Fin.ext; dsimp; omega
        rw [hf1, hf2]
    rw [hsplit kx ky f, E.smul_add]
    have hx0 : E.smul (R.mul (ringFinProd R kx (fun i => f ⟨i.1, by omega⟩))
        (ringFinProd R ky (fun j => f ⟨kx + j.1, by omega⟩))) x.1 = E.zero := by
      rw [R.mul_comm, E.mul_smul, hkx _ (fun i => hf _)]
      have h0 : ∀ r : R.Carrier, E.smul r E.zero = E.zero := by
        intro r
        have h := E.smul_add r E.zero E.zero
        rw [E.zero_add] at h
        have h' := congrArg (fun t => E.add (E.neg (E.smul r E.zero)) t) h
        rw [E.add_left_neg, ← E.add_assoc, E.add_left_neg, E.zero_add] at h'
        exact h'.symm
      exact h0 _
    have hy0 : E.smul (R.mul (ringFinProd R kx (fun i => f ⟨i.1, by omega⟩))
        (ringFinProd R ky (fun j => f ⟨kx + j.1, by omega⟩))) y.1 = E.zero := by
      rw [E.mul_smul, hky _ (fun j => hf _)]
      have h0 : ∀ r : R.Carrier, E.smul r E.zero = E.zero := by
        intro r
        have h := E.smul_add r E.zero E.zero
        rw [E.zero_add] at h
        have h' := congrArg (fun t => E.add (E.neg (E.smul r E.zero)) t) h
        rw [E.add_left_neg, ← E.add_assoc, E.add_left_neg, E.zero_add] at h'
        exact h'.symm
      exact h0 _
    rw [hx0, hy0, E.zero_add]⟩
  neg x := ⟨E.neg x.1, by
    rcases x.2 with ⟨k, hk⟩
    refine ⟨k, fun f hf => ?_⟩
    have h := E.smul_add (ringFinProd R k f) (E.neg x.1) x.1
    rw [E.add_left_neg, hk f hf, E.add_zero] at h
    have h0 : E.smul (ringFinProd R k f) E.zero = E.zero := by
      have hz := E.smul_add (ringFinProd R k f) E.zero E.zero
      rw [E.zero_add] at hz
      have h' := congrArg (fun t => E.add (E.neg (E.smul (ringFinProd R k f) E.zero)) t) hz
      rw [E.add_left_neg, ← E.add_assoc, E.add_left_neg, E.zero_add] at h'
      exact h'.symm
    exact h.symm.trans h0⟩
  smul r x := ⟨E.smul r x.1, by
    rcases x.2 with ⟨k, hk⟩
    refine ⟨k, fun f hf => ?_⟩
    rw [← E.mul_smul, R.mul_comm, E.mul_smul, hk f hf]
    have hz := E.smul_add r E.zero E.zero
    rw [E.zero_add] at hz
    have h' := congrArg (fun t => E.add (E.neg (E.smul r E.zero)) t) hz
    rw [E.add_left_neg, ← E.add_assoc, E.add_left_neg, E.zero_add] at h'
    exact h'.symm⟩
  add_assoc _ _ _ := Subtype.ext (E.add_assoc _ _ _)
  zero_add _ := Subtype.ext (E.zero_add _)
  add_zero _ := Subtype.ext (E.add_zero _)
  add_left_neg _ := Subtype.ext (E.add_left_neg _)
  add_comm _ _ := Subtype.ext (E.add_comm _ _)
  one_smul _ := Subtype.ext (E.one_smul _)
  mul_smul _ _ _ := Subtype.ext (E.mul_smul _ _ _)
  smul_add _ _ _ := Subtype.ext (E.smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (E.add_smul _ _ _)

/-! ## Concrete Witnesses -/

/-- Abelian group `ℤ`. -/
def intAbGroup : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- Zero abelian group `Unit`. -/
def zeroAbGroup : AbGroup where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

/-- Zero homomorphism between abelian groups. -/
def abZeroHom (A B : AbGroup) : AbHom A B where
  toFun _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.zero_add B.zero).symm
  map_neg _ := by
    have h := B.add_left_neg B.zero
    rw [B.add_zero] at h
    exact h.symm

/-- Witness complex `A`: `ℤ` concentrated in degree `1`. -/
def witA : CochainComplex where
  obj n := if n = 1 then intAbGroup else zeroAbGroup
  d _ := abZeroHom _ _
  d_sq _ _ := rfl

/-- Witness complex `B`: `ℤ —id→ ℤ` in degrees `0 → 1`. -/
def witB : CochainComplex where
  obj n := if n = 0 ∨ n = 1 then intAbGroup else zeroAbGroup
  d n :=
    if h : n = 0 then
      { toFun := fun x =>
          have h0 : (if n = 0 ∨ n = 1 then intAbGroup else zeroAbGroup) = intAbGroup :=
            if_pos (Or.inl h)
          have h1 : (if n + 1 = 0 ∨ n + 1 = 1 then intAbGroup else zeroAbGroup) = intAbGroup :=
            if_pos (Or.inr (by omega))
          cast (congrArg AbGroup.Carrier h1.symm) (cast (congrArg AbGroup.Carrier h0) x)
        map_zero := by subst h; rfl
        map_add := fun _ _ => by subst h; rfl
        map_neg := fun _ => by subst h; rfl }
    else abZeroHom _ _
  d_sq n x := by
    by_cases h : n = 0
    · subst h; rfl
    · dsimp only
      rw [dif_neg h]
      by_cases h1 : n + 1 = 0
      · have hn : n = -1 := by omega
        subst hn
        rfl
      · rw [dif_neg h1]; rfl

/-- Witness complex `C`: `ℤ` concentrated in degree `0`. -/
def witC : CochainComplex where
  obj n := if n = 0 then intAbGroup else zeroAbGroup
  d _ := abZeroHom _ _
  d_sq _ _ := rfl

/-- The commutative ring `ℤ`. -/
def intRing : CommRingStruct where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- Principal ideal `mℤ` in `ℤ`. -/
def multIdeal (m : Int) : Ideal intRing where
  mem x := ∃ k : Int, x = m * k
  zero_mem := ⟨0, (Int.mul_zero m).symm⟩
  add_mem := by
    rintro _ _ ⟨k1, rfl⟩ ⟨k2, rfl⟩
    exact ⟨k1 + k2, (Int.mul_add m k1 k2).symm⟩
  neg_mem := by
    rintro _ ⟨k, rfl⟩
    exact ⟨-k, (Int.mul_neg m k).symm⟩
  mul_mem := by
    intro (r : Int) _ hx
    rcases hx with ⟨k, rfl⟩
    exact ⟨r * k, by dsimp [intRing]; rw [← Int.mul_assoc, Int.mul_comm r m, Int.mul_assoc]⟩

/-- The `ℤ`-module `ℤ/6ℤ` (represented on `Fin 6`). -/
def zMod6 : RModule intRing where
  Carrier := Fin 6
  zero := ⟨0, by omega⟩
  add x y := ⟨(x.1 + y.1) % 6, Nat.mod_lt _ (by omega)⟩
  neg x := ⟨(6 - x.1) % 6, Nat.mod_lt _ (by omega)⟩
  smul := fun (r : Int) x => ⟨Int.toNat ((r * (x.1 : Int)) % 6), by
    have h1 : 0 ≤ (r * (x.1 : Int)) % 6 := Int.emod_nonneg _ (by omega)
    have h2 : (r * (x.1 : Int)) % 6 < 6 := Int.emod_lt_of_pos _ (by omega)
    omega⟩
  add_assoc x y z := Fin.ext (by dsimp; omega)
  zero_add x := Fin.ext (by dsimp; omega)
  add_zero x := Fin.ext (by dsimp; omega)
  add_left_neg x := Fin.ext (by dsimp; omega)
  add_comm x y := Fin.ext (by dsimp; omega)
  one_smul x := Fin.ext (by dsimp [intRing]; omega)
  mul_smul := fun (r s : Int) x => Fin.ext (by
    dsimp [intRing]
    have h1 : 0 ≤ (r * s * ↑x.val) % 6 := Int.emod_nonneg _ (by omega)
    have h2 : 0 ≤ (s * ↑x.val) % 6 := Int.emod_nonneg _ (by omega)
    have hcast : (Int.toNat ((s * ↑x.val) % 6) : Int) = (s * ↑x.val) % 6 := Int.toNat_of_nonneg h2
    have hmod : (r * s * ↑x.val) % 6 = (r * ((s * ↑x.val) % 6)) % 6 := by
      rw [Int.mul_assoc, Int.mul_emod, Int.mul_emod r ((s * ↑x.val) % 6), Int.emod_emod]
    rw [hcast, ← hmod])
  smul_add := fun (r : Int) x y => Fin.ext (by
    dsimp [intRing]
    have h1 : 0 ≤ (r * ↑((x.val + y.val) % 6)) % 6 := Int.emod_nonneg _ (by omega)
    have h2 : 0 ≤ (r * ↑x.val) % 6 := Int.emod_nonneg _ (by omega)
    have h3 : 0 ≤ (r * ↑y.val) % 6 := Int.emod_nonneg _ (by omega)
    have hmod : (r * ((↑x.val + ↑y.val) % 6)) % 6 = ((r * ↑x.val) % 6 + (r * ↑y.val) % 6) % 6 := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, Int.mul_add, Int.add_emod]
    have hlt1 : (r * ↑x.val) % 6 < 6 := Int.emod_lt_of_pos _ (by omega)
    have hlt2 : (r * ↑y.val) % 6 < 6 := Int.emod_lt_of_pos _ (by omega)
    rw [hmod]
    omega)
  add_smul := fun (r s : Int) x => Fin.ext (by
    dsimp [intRing]
    have h1 : 0 ≤ ((r + s) * ↑x.val) % 6 := Int.emod_nonneg _ (by omega)
    have h2 : 0 ≤ (r * ↑x.val) % 6 := Int.emod_nonneg _ (by omega)
    have h3 : 0 ≤ (s * ↑x.val) % 6 := Int.emod_nonneg _ (by omega)
    have hmod : ((r + s) * ↑x.val) % 6 = ((r * ↑x.val) % 6 + (s * ↑x.val) % 6) % 6 := by
      rw [Int.add_mul, Int.add_emod]
    have hlt1 : (r * ↑x.val) % 6 < 6 := Int.emod_lt_of_pos _ (by omega)
    have hlt2 : (s * ↑x.val) % 6 < 6 := Int.emod_lt_of_pos _ (by omega)
    rw [hmod]
    omega)

/-! ## Main Theorem -/

/-- **Main Theorem (MathOverflow 498866 — Lyubeznik's 2-Column Mayer–Vietoris Spectral Sequence & Torsion Functor)**:
1. **Horizontal-First Collapse (`H^n(Tot•) ≃ H^n(C•)`)**: For any short exact sequence
   `0 → A• —f→ B• —g→ C• → 0`, the projection `totToC` induces a bijection
   `H^n(Tot•) → H^n(C•)` for every `n ∈ ℤ`.
2. **Vertical-First Filtration & Mayer–Vietoris Long Exact Sequence (Resolving Question 1)**:
   For any short exact sequence `0 → A• —f→ B• —g→ C• → 0`, there exist induced maps
   `H_f : H^n(A) → H^n(B)`, `H_g : H^n(B) → H^n(C)`, and connecting maps
   `δ^n : H^n(C) → H^{n+1}(A)` such that for every `n ∈ ℤ`:
   - `H_g(b) = 0 ↔ ∃ a, H_f(a) = b` (exactness at `H^n(B)`),
   - `δ^n(c) = 0 ↔ ∃ b, H_g(b) = c` (exactness at `H^n(C)`),
   - `H_f(a) = 0 ↔ ∃ c, δ^n(c) = a` (exactness at `H^{n+1}(A)`, identifying `E_∞^{vert,-1,n+1} = ker(H_f)` with `im(δ^n)`).
3. **Torsion Functor Absorption & Intersection (Resolving Question 2)**:
   For any commutative ring `R`, ideals `I₁, I₂`, and `R`-module `E`:
   - `∀ x : (gammaMod (idealInter I₁ I₂) E).Carrier, InGamma I₁ (gammaMod (idealInter I₁ I₂) E) x ↔ InGamma I₁ E x.1`,
   - `∀ x : (gammaMod (idealInter I₁ I₂) E).Carrier, InGamma (idealSum I₁ I₂) (gammaMod (idealInter I₁ I₂) E) x ↔ InGamma (idealSum I₁ I₂) E x.1`,
   - `∀ x : E.Carrier, InGamma (idealSum I₁ I₂) E x ↔ InGamma I₁ E x ∧ InGamma I₂ E x`.
4. **Non-Degenerate Counterexample to `E_∞^{vert,-1,q} = 0`**: There exists a short exact
   sequence `ses : ShortExactComplex witA witB witC` such that `H^1(witA)` has a non-zero
   class in `ker(H^1(f))` (and `H^0(witC) ≠ 0`, `∀ b : Cohom witB 1, b = cohomZero witB 1`).
5. **Non-Degenerate Torsion Witness (`ℤ/6ℤ`, `2ℤ`, `3ℤ`)**:
   `InGamma (multIdeal 2) zMod6 ⟨3, _⟩`, `InGamma (multIdeal 3) zMod6 ⟨2, _⟩`, and
   `∀ x : zMod6.Carrier, InGamma (idealSum (multIdeal 2) (multIdeal 3)) zMod6 x ↔ x = zMod6.zero`. -/
theorem main :
    -- (1) Horizontal-first collapse: H^n(Tot•) → H^n(C•) is bijective
    (∀ {A B C : CochainComplex} (ses : ShortExactComplex A B C) (n : Int),
      ∃ (p : Cohom (totComplex ses) n → Cohom C n),
        (∀ x : Cocycle (totComplex ses) n, p (Quot.mk _ x) = Quot.mk _ (cocycleMap (totToC ses) n x)) ∧
        Function.Bijective p) ∧
    -- (2) Vertical-first 2-column filtration / Mayer–Vietoris long exact sequence
    --     H^n(A) —Hf→ H^n(B) —j→ H^n(Tot) —q→ H^{n+1}(A) —Hf→ H^{n+1}(B),
    --     with the horizontal-first bijection p : H^n(Tot) ≃ H^n(C) satisfying p ∘ j = Hg
    (∀ {A B C : CochainComplex} (ses : ShortExactComplex A B C),
      ∃ (Hf : ∀ n, Cohom A n → Cohom B n)
        (Hg : ∀ n, Cohom B n → Cohom C n)
        (j : ∀ n, Cohom B n → Cohom (totComplex ses) n)
        (q : ∀ n, Cohom (totComplex ses) n → Cohom A (n + 1))
        (p : ∀ n, Cohom (totComplex ses) n → Cohom C n),
        (∀ n, Function.Bijective (p n)) ∧
        (∀ n (x : Cocycle A n), Hf n (Quot.mk _ x) = Quot.mk _ (cocycleMap ses.f n x)) ∧
        (∀ n (y : Cocycle B n), Hg n (Quot.mk _ y) = Quot.mk _ (cocycleMap ses.g n y)) ∧
        (∀ n b, p n (j n b) = Hg n b) ∧
        (∀ n b, j n b = cohomZero (totComplex ses) n ↔ ∃ a, Hf n a = b) ∧
        (∀ n t, q n t = cohomZero A (n + 1) ↔ ∃ b, j n b = t) ∧
        (∀ n a, Hf (n + 1) a = cohomZero B (n + 1) ↔ ∃ t, q n t = a)) ∧
    -- (3) Torsion functor absorption & intersection identities
    (∀ (R : CommRingStruct) (I₁ I₂ : Ideal R) (E : RModule R),
      (∀ x : (gammaMod (idealInter I₁ I₂) E).Carrier,
        InGamma I₁ (gammaMod (idealInter I₁ I₂) E) x ↔ InGamma I₁ E x.1) ∧
      (∀ x : (gammaMod (idealInter I₁ I₂) E).Carrier,
        InGamma (idealSum I₁ I₂) (gammaMod (idealInter I₁ I₂) E) x ↔ InGamma (idealSum I₁ I₂) E x.1) ∧
      (∀ x : E.Carrier, InGamma (idealSum I₁ I₂) E x ↔ InGamma I₁ E x ∧ InGamma I₂ E x)) ∧
    -- (4) Non-degenerate witness with E_∞^{vert,-1,1} = ker(H^1(f)) ≠ 0
    (∃ (ses : ShortExactComplex witA witB witC) (a : Cohom witA 1) (c : Cohom witC 0),
      a ≠ cohomZero witA 1 ∧
      c ≠ cohomZero witC 0 ∧
      (∀ b : Cohom witB 1, b = cohomZero witB 1)) ∧
    -- (5) Non-degenerate torsion witness on ℤ/6ℤ
    (InGamma (multIdeal 2) zMod6 ⟨3, by omega⟩ ∧
      InGamma (multIdeal 3) zMod6 ⟨2, by omega⟩ ∧
      (∀ x : zMod6.Carrier,
        InGamma (idealSum (multIdeal 2) (multIdeal 3)) zMod6 x ↔ x = zMod6.zero)) := by
  sorry

end OMA.S_mo_498866
