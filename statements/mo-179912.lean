import Mathlib.Init

/-!
# MathOverflow 179912: Is every irreducible unitary class-one representation induced?

Original question (MathOverflow 179912):
Let `G` be a connected semisimple Lie group with finite center and `K` a maximal compact
subgroup. An irreducible representation `(π, V)` of `G` is called a class-one (spherical)
representation if it contains nonzero `K`-fixed vectors. Is every irreducible unitary
class-one representation either trivial or infinitesimally equivalent to a representation
induced from a minimal parabolic?

We formalize both sides of the answer from first principles:
1. **Real rank 1 positive classification (`SL₂(ℝ)`, `K = SO(2)`)**: For every ordered field `F`
   and every irreducible unitary spherical `(𝔰𝔩₂, SO(2))`-Harish-Chandra module `M` over `F`,
   the Casimir eigenvalue satisfies `λ ≤ 0`; if `λ = 0`, `M` is the 1-dimensional trivial
   representation; if `λ < 0`, every even `K`-type `2k` (`k ∈ ℤ`) is nonzero, and whenever
   `λ = s(s - 1)` for some `s ∈ F` (in particular throughout the complementary series `0 < s < 1`),
   `M` is isomorphic as an `(𝔰𝔩₂, SO(2))`-module to the full minimal-parabolic spherical
   principal series `InducedPS F s`. Conversely, for every `0 < s < 1`, `InducedPS F s` admits
   a positive-definite `𝔰𝔩₂(ℝ)`-invariant inner product making it an irreducible unitary
   spherical `(𝔰𝔩₂, SO(2))`-module.
2. **Higher-rank counterexample (`SL₃(ℝ)`, `K = SO(3)`)**: On the 5-dimensional `SO(3)`-type
   `V₂` of traceless symmetric `3 × 3` matrices, for the minimal parabolic compact subgroup
   `M = K ∩ P_min` (diagonal matrices in `SO(3)`), `dim Hom_K(V₂, Fun(K/M, F)) = 2`, whereas
   for the maximal parabolic compact subgroup `L = K ∩ P_{2,1} = S(O(2) × O(1))`,
   `dim Hom_K(V₂, Fun(K/L, F)) = 1` (realized by a nonzero non-constant spherical function).
   Consequently, no `K`-subrepresentation `W ⊆ Fun(K/L, F)` — in particular no irreducible
   unitary degenerate spherical principal series of `SL₃(ℝ)` — is `K`-isomorphic (hence not
   infinitesimally equivalent) to any minimal-parabolic spherical principal series `Fun(K/M, F)`.
3. **Constructive non-vacuity**: `ℚ` forms an ordered field with `s = 1/2 ∈ (0, 1)`.
-/

namespace OMA.S_mo_179912

/-- Self-contained ordered field (works over `ℝ`, `ℚ`, or any ordered field). -/
structure OrdField where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  lt : Carrier → Carrier → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  zero_lt_one : lt zero one
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

/-- Embedding of `ℕ` into an ordered field `F`. -/
def ofNat (F : OrdField) : Nat → F.Carrier
  | 0 => F.zero
  | n + 1 => F.add (ofNat F n) F.one

/-- Embedding of `ℤ` into an ordered field `F`. -/
def ofInt (F : OrdField) : Int → F.Carrier
  | Int.ofNat n => ofNat F n
  | Int.negSucc n => F.neg (ofNat F (n + 1))

/-- Iterated application of an endomorphism. -/
def iterOp {α : Type} (T : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => T (iterOp T n x)

/-- Finite symmetric sum `∑_{k = -N}^{N} f(k)` in an additive monoid. -/
def symSum {α : Type} (z : α) (plus : α → α → α) : Nat → (Int → α) → α
  | 0, f => f 0
  | n + 1, f =>
      plus (symSum z plus n f)
        (plus (f (Int.ofNat (n + 1))) (f (Int.negSucc n)))

/-- An irreducible unitary spherical `(𝔰𝔩₂, SO(2))`-Harish-Chandra module over an ordered field `F`. -/
structure Sl2SphericalUnitaryMod (F : OrdField) where
  Carrier : Type
  vzero : Carrier
  vadd : Carrier → Carrier → Carrier
  vneg : Carrier → Carrier
  smul : F.Carrier → Carrier → Carrier
  vadd_assoc : ∀ u v w, vadd (vadd u v) w = vadd u (vadd v w)
  vadd_comm : ∀ u v, vadd u v = vadd v u
  vzero_add : ∀ u, vadd vzero u = u
  vneg_add_cancel : ∀ u, vadd (vneg u) u = vzero
  one_smul : ∀ u, smul F.one u = u
  mul_smul : ∀ a b u, smul (F.mul a b) u = smul a (smul b u)
  smul_add : ∀ a u v, smul a (vadd u v) = vadd (smul a u) (smul a v)
  add_smul : ∀ a b u, smul (F.add a b) u = vadd (smul a u) (smul b u)
  inner : Carrier → Carrier → F.Carrier
  inner_comm : ∀ u v, inner u v = inner v u
  inner_add_left : ∀ u v w, inner (vadd u v) w = F.add (inner u w) (inner v w)
  inner_smul_left : ∀ a u v, inner (smul a u) v = F.mul a (inner u v)
  inner_pos : ∀ u, u ≠ vzero → F.lt F.zero (inner u u)
  H : Carrier → Carrier
  E : Carrier → Carrier
  Fop : Carrier → Carrier
  H_add : ∀ u v, H (vadd u v) = vadd (H u) (H v)
  H_smul : ∀ a u, H (smul a u) = smul a (H u)
  E_add : ∀ u v, E (vadd u v) = vadd (E u) (E v)
  E_smul : ∀ a u, E (smul a u) = smul a (E u)
  Fop_add : ∀ u v, Fop (vadd u v) = vadd (Fop u) (Fop v)
  Fop_smul : ∀ a u, Fop (smul a u) = smul a (Fop u)
  bracket_HE : ∀ u, vadd (H (E u)) (vneg (E (H u))) = smul (ofNat F 2) (E u)
  bracket_HF : ∀ u, vadd (H (Fop u)) (vneg (Fop (H u))) = vneg (smul (ofNat F 2) (Fop u))
  bracket_EF : ∀ u, vadd (E (Fop u)) (vneg (Fop (E u))) = H u
  H_symm : ∀ u v, inner (H u) v = inner u (H v)
  E_adj : ∀ u v, inner (E u) v = F.neg (inner u (Fop v))
  v0 : Carrier
  v0_ne_zero : v0 ≠ vzero
  H_v0 : H v0 = vzero
  lam : F.Carrier
  casimir : ∀ u,
    vadd (vadd (H (H u)) (smul (ofNat F 2) (H u))) (smul (ofNat F 4) (Fop (E u))) =
      smul (F.mul (ofNat F 4) lam) u
  hc_span : ∀ u, ∃ (N : Nat) (c : Int → F.Carrier),
    u = symSum vzero vadd N (fun k =>
      match k with
      | Int.ofNat n => smul (c (Int.ofNat n)) (iterOp E n v0)
      | Int.negSucc n => smul (c (Int.negSucc n)) (iterOp Fop (n + 1) v0))

/-- Raw finitely supported function `ℤ → F` with explicit support bound. -/
structure FinSuppRaw (F : OrdField) where
  fn : Int → F.Carrier
  bound : Nat
  zero_outside : ∀ k : Int, k.natAbs > bound → fn k = F.zero

/-- Finitely supported functions `ℤ → F` (quotient of `FinSuppRaw F` by pointwise equality),
underlying the induced spherical principal series `Ind_P^{SL₂}(s)` in its `SO(2)`-Fourier basis. -/
def IntFinSupp (F : OrdField) : Type :=
  Quot (fun a b : FinSuppRaw F => a.fn = b.fn)

/-- Underlying `(𝔰𝔩₂, SO(2))`-module structure over `F`. -/
structure Sl2Mod (F : OrdField) where
  Carrier : Type
  vzero : Carrier
  vadd : Carrier → Carrier → Carrier
  smul : F.Carrier → Carrier → Carrier
  H : Carrier → Carrier
  E : Carrier → Carrier
  Fop : Carrier → Carrier

/-- Forget the inner product on an `Sl2SphericalUnitaryMod` to obtain its underlying `Sl2Mod`. -/
def Sl2SphericalUnitaryMod.toSl2Mod {F : OrdField} (M : Sl2SphericalUnitaryMod F) : Sl2Mod F where
  Carrier := M.Carrier
  vzero := M.vzero
  vadd := M.vadd
  smul := M.smul
  H := M.H
  E := M.E
  Fop := M.Fop

/-- Standard induced minimal-parabolic spherical principal series `(𝔰𝔩₂, SO(2))`-module `I(s)`
on `IntFinSupp F`: `(H f)(k) = 2k f(k)`, `(E f)(k) = (s + k - 1) f(k - 1)`,
`(Fop f)(k) = (s - k - 1) f(k + 1)`. -/
def InducedPS (F : OrdField) (s : F.Carrier) : Sl2Mod F where
  Carrier := IntFinSupp F
  vzero := Quot.mk _ ⟨fun _ => F.zero, 0, fun _ _ => rfl⟩
  vadd := Quot.lift
    (fun u : FinSuppRaw F => Quot.lift
      (fun v : FinSuppRaw F => Quot.mk _ ⟨fun k => F.add (u.fn k) (v.fn k), max u.bound v.bound,
        fun k hk => by
          rw [u.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hk),
              v.zero_outside k (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hk), F.zero_add]⟩)
      (fun v₁ v₂ h => Quot.sound (by funext k; exact congrArg (F.add (u.fn k)) (congrFun h k))))
    (fun u₁ u₂ h => funext fun q => by
      induction q using Quot.ind with
      | _ v => exact Quot.sound (by funext k; exact congrArg (fun x => F.add x (v.fn k)) (congrFun h k)))
  smul a := Quot.lift
    (fun u : FinSuppRaw F => Quot.mk _ ⟨fun k => F.mul a (u.fn k), u.bound,
      fun k hk => by
        rw [u.zero_outside k hk]
        have h0 : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
          rw [← F.left_distrib, F.zero_add]
        have h1 := congrArg (F.add (F.neg (F.mul a F.zero))) h0
        rw [← F.add_assoc, F.neg_add_cancel, F.zero_add] at h1; exact h1⟩)
    (fun u₁ u₂ h => Quot.sound (by funext k; exact congrArg (F.mul a) (congrFun h k)))
  H := Quot.lift
    (fun u : FinSuppRaw F => Quot.mk _ ⟨fun k => F.mul (F.mul (ofNat F 2) (ofInt F k)) (u.fn k), u.bound,
      fun k hk => by
        rw [u.zero_outside k hk]
        have h0 : F.add (F.mul (F.mul (ofNat F 2) (ofInt F k)) F.zero)
                        (F.mul (F.mul (ofNat F 2) (ofInt F k)) F.zero) =
                  F.mul (F.mul (ofNat F 2) (ofInt F k)) F.zero := by
          rw [← F.left_distrib, F.zero_add]
        have h1 := congrArg (F.add (F.neg (F.mul (F.mul (ofNat F 2) (ofInt F k)) F.zero))) h0
        rw [← F.add_assoc, F.neg_add_cancel, F.zero_add] at h1; exact h1⟩)
    (fun u₁ u₂ h => Quot.sound (by funext k; exact congrArg (F.mul _) (congrFun h k)))
  E := Quot.lift
    (fun u : FinSuppRaw F => Quot.mk _ ⟨fun k => F.mul (F.add s (ofInt F (k - 1))) (u.fn (k - 1)), u.bound + 1,
      fun k hk => by
        rw [u.zero_outside (k - 1) (by omega)]
        have h0 : F.add (F.mul (F.add s (ofInt F (k - 1))) F.zero)
                        (F.mul (F.add s (ofInt F (k - 1))) F.zero) =
                  F.mul (F.add s (ofInt F (k - 1))) F.zero := by
          rw [← F.left_distrib, F.zero_add]
        have h1 := congrArg (F.add (F.neg (F.mul (F.add s (ofInt F (k - 1))) F.zero))) h0
        rw [← F.add_assoc, F.neg_add_cancel, F.zero_add] at h1; exact h1⟩)
    (fun u₁ u₂ h => Quot.sound (by funext k; exact congrArg (F.mul _) (congrFun h (k - 1))))
  Fop := Quot.lift
    (fun u : FinSuppRaw F => Quot.mk _ ⟨fun k => F.mul (F.add s (F.neg (ofInt F (k + 1)))) (u.fn (k + 1)), u.bound + 1,
      fun k hk => by
        rw [u.zero_outside (k + 1) (by omega)]
        have h0 : F.add (F.mul (F.add s (F.neg (ofInt F (k + 1)))) F.zero)
                        (F.mul (F.add s (F.neg (ofInt F (k + 1)))) F.zero) =
                  F.mul (F.add s (F.neg (ofInt F (k + 1)))) F.zero := by
          rw [← F.left_distrib, F.zero_add]
        have h1 := congrArg (F.add (F.neg (F.mul (F.add s (F.neg (ofInt F (k + 1)))) F.zero))) h0
        rw [← F.add_assoc, F.neg_add_cancel, F.zero_add] at h1; exact h1⟩)
    (fun u₁ u₂ h => Quot.sound (by funext k; exact congrArg (F.mul _) (congrFun h (k + 1))))

/-- Isomorphism (infinitesimal equivalence) of `(𝔰𝔩₂, SO(2))`-modules over `F`. -/
structure Sl2ModIso {F : OrdField} (M N : Sl2Mod F) where
  toFun : M.Carrier → N.Carrier
  invFun : N.Carrier → M.Carrier
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ v, toFun (invFun v) = v
  map_add : ∀ u v, toFun (M.vadd u v) = N.vadd (toFun u) (toFun v)
  map_smul : ∀ a u, toFun (M.smul a u) = N.smul a (toFun u)
  map_H : ∀ u, toFun (M.H u) = N.H (toFun u)
  map_E : ∀ u, toFun (M.E u) = N.E (toFun u)
  map_Fop : ∀ u, toFun (M.Fop u) = N.Fop (toFun u)

/-! ### Part 2 Structures: `O(3)` / `SO(3)` and `K`-type Multiplicity Obstruction for `SL₃` -/

/-- `3 × 3` matrix over `F`. -/
abbrev Mat3 (F : OrdField) : Type := Fin 3 → Fin 3 → F.Carrier

/-- `3 × 3` identity matrix over `F`. -/
def matId (F : OrdField) : Mat3 F :=
  fun i j => if i = j then F.one else F.zero

/-- Transpose of a `3 × 3` matrix. -/
def matTrans {F : OrdField} (A : Mat3 F) : Mat3 F :=
  fun i j => A j i

/-- `3 × 3` matrix multiplication over `F`. -/
def matMul {F : OrdField} (A B : Mat3 F) : Mat3 F :=
  fun i j =>
    F.add (F.add (F.mul (A i 0) (B 0 j)) (F.mul (A i 1) (B 1 j)))
          (F.mul (A i 2) (B 2 j))

/-- Trace of a `3 × 3` matrix over `F`. -/
def matTrace {F : OrdField} (A : Mat3 F) : F.Carrier :=
  F.add (F.add (A 0 0) (A 1 1)) (A 2 2)

/-- The orthogonal group `O₃(F)` (`K = O(3)` for `GL₃`, and `O(3)/M ≅ SO(3)/(M ∩ SO(3))`,
`O(3)/L ≅ SO(3)/(L ∩ SO(3))` since `-I₃ ∈ M ∩ L`). -/
structure O3 (F : OrdField) where
  mat : Mat3 F
  orth_left : matMul (matTrans mat) mat = matId F
  orth_right : matMul mat (matTrans mat) = matId F

/-- Inverse (transpose) in `O₃(F)`. -/
def o3Inv {F : OrdField} (g : O3 F) : O3 F where
  mat := matTrans g.mat
  orth_left := g.orth_right
  orth_right := g.orth_left

/-- Group multiplication in `O₃(F)`. -/
def o3Mul {F : OrdField} (g h : O3 F) : O3 F where
  mat := matMul g.mat h.mat
  orth_left := by
    have htr : matTrans (matMul g.mat h.mat) = matMul (matTrans h.mat) (matTrans g.mat) := by
      funext i j; dsimp only [matTrans, matMul]
      rw [F.mul_comm (g.mat j 0), F.mul_comm (g.mat j 1), F.mul_comm (g.mat j 2)]
    have hassoc : ∀ A B C : Mat3 F, matMul A (matMul B C) = matMul (matMul A B) C := by
      intro A B C; funext i j; dsimp only [matMul]
      have rd : ∀ x y z, F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := fun x y z => by
        rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]
      have sum33 : ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 : F.Carrier,
          F.add (F.add (F.add (F.add a00 a01) a02) (F.add (F.add a10 a11) a12)) (F.add (F.add a20 a21) a22) =
          F.add (F.add (F.add (F.add a00 a10) a20) (F.add (F.add a01 a11) a21)) (F.add (F.add a02 a12) a22) := by
        intro a00 a01 a02 a10 a11 a12 a20 a21 a22
        have h4 : ∀ p q r t : F.Carrier,
            F.add (F.add p q) (F.add r t) = F.add (F.add p r) (F.add q t) := fun p q r t => by
          rw [F.add_assoc p q, ← F.add_assoc q r t, F.add_comm q r, F.add_assoc r q t, ← F.add_assoc]
        have h6 : ∀ x0 x1 x2 y0 y1 y2 : F.Carrier,
            F.add (F.add (F.add x0 x1) x2) (F.add (F.add y0 y1) y2) =
            F.add (F.add (F.add x0 y0) (F.add x1 y1)) (F.add x2 y2) := fun x0 x1 x2 y0 y1 y2 => by
          rw [h4 (F.add x0 x1) x2 (F.add y0 y1) y2, h4 x0 x1 y0 y1]
        rw [h6 a00 a01 a02 a10 a11 a12, h6 (F.add a00 a10) (F.add a01 a11) (F.add a02 a12) a20 a21 a22]
      simp only [F.left_distrib, rd, F.mul_assoc]
      exact sum33 _ _ _ _ _ _ _ _ _
    have hid : ∀ A : Mat3 F, matMul (matId F) A = A := by
      intro A; funext i j; dsimp only [matMul, matId]
      have hz : ∀ x, F.mul F.zero x = F.zero := fun x => by
        have h0 : F.add (F.mul F.zero x) (F.mul F.zero x) = F.mul F.zero x := by
          rw [F.mul_comm, ← F.left_distrib, F.zero_add, F.mul_comm]
        have h1 := congrArg (F.add (F.neg (F.mul F.zero x))) h0
        rw [← F.add_assoc, F.neg_add_cancel, F.zero_add] at h1; exact h1
      have haz : ∀ x, F.add x F.zero = x := fun x => by rw [F.add_comm, F.zero_add]
      rcases i with ⟨v, hv⟩
      match v, hv with
      | 0, _ => simp [F.one_mul, hz, haz]
      | 1, _ => simp [F.one_mul, hz, F.zero_add, haz]
      | 2, _ => simp [F.one_mul, hz, F.zero_add]
    rw [htr, ← hassoc (matTrans h.mat), hassoc (matTrans g.mat), g.orth_left, hid, h.orth_left]
  orth_right := by
    have htr : matTrans (matMul g.mat h.mat) = matMul (matTrans h.mat) (matTrans g.mat) := by
      funext i j; dsimp only [matTrans, matMul]
      rw [F.mul_comm (g.mat j 0), F.mul_comm (g.mat j 1), F.mul_comm (g.mat j 2)]
    have hassoc : ∀ A B C : Mat3 F, matMul A (matMul B C) = matMul (matMul A B) C := by
      intro A B C; funext i j; dsimp only [matMul]
      have rd : ∀ x y z, F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := fun x y z => by
        rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]
      have sum33 : ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 : F.Carrier,
          F.add (F.add (F.add (F.add a00 a01) a02) (F.add (F.add a10 a11) a12)) (F.add (F.add a20 a21) a22) =
          F.add (F.add (F.add (F.add a00 a10) a20) (F.add (F.add a01 a11) a21)) (F.add (F.add a02 a12) a22) := by
        intro a00 a01 a02 a10 a11 a12 a20 a21 a22
        have h4 : ∀ p q r t : F.Carrier,
            F.add (F.add p q) (F.add r t) = F.add (F.add p r) (F.add q t) := fun p q r t => by
          rw [F.add_assoc p q, ← F.add_assoc q r t, F.add_comm q r, F.add_assoc r q t, ← F.add_assoc]
        have h6 : ∀ x0 x1 x2 y0 y1 y2 : F.Carrier,
            F.add (F.add (F.add x0 x1) x2) (F.add (F.add y0 y1) y2) =
            F.add (F.add (F.add x0 y0) (F.add x1 y1)) (F.add x2 y2) := fun x0 x1 x2 y0 y1 y2 => by
          rw [h4 (F.add x0 x1) x2 (F.add y0 y1) y2, h4 x0 x1 y0 y1]
        rw [h6 a00 a01 a02 a10 a11 a12, h6 (F.add a00 a10) (F.add a01 a11) (F.add a02 a12) a20 a21 a22]
      simp only [F.left_distrib, rd, F.mul_assoc]
      exact sum33 _ _ _ _ _ _ _ _ _
    have hid : ∀ A : Mat3 F, matMul (matId F) A = A := by
      intro A; funext i j; dsimp only [matMul, matId]
      have hz : ∀ x, F.mul F.zero x = F.zero := fun x => by
        have h0 : F.add (F.mul F.zero x) (F.mul F.zero x) = F.mul F.zero x := by
          rw [F.mul_comm, ← F.left_distrib, F.zero_add, F.mul_comm]
        have h1 := congrArg (F.add (F.neg (F.mul F.zero x))) h0
        rw [← F.add_assoc, F.neg_add_cancel, F.zero_add] at h1; exact h1
      have haz : ∀ x, F.add x F.zero = x := fun x => by rw [F.add_comm, F.zero_add]
      rcases i with ⟨v, hv⟩
      match v, hv with
      | 0, _ => simp [F.one_mul, hz, haz]
      | 1, _ => simp [F.one_mul, hz, F.zero_add, haz]
      | 2, _ => simp [F.one_mul, hz, F.zero_add]
    rw [htr, ← hassoc, hassoc h.mat, h.orth_right, hid, g.orth_right]

/-- Minimal parabolic compact subgroup `M = K ∩ P_min ⊂ O₃(F)` (diagonal orthogonal matrices). -/
def IsMinParabolicM {F : OrdField} (g : O3 F) : Prop :=
  ∀ i j : Fin 3, i ≠ j → g.mat i j = F.zero

/-- Maximal parabolic compact subgroup `L = K ∩ P_{2,1} = O(2) × O(1) ⊂ O₃(F)`. -/
def IsMaxParabolicL {F : OrdField} (g : O3 F) : Prop :=
  g.mat 0 2 = F.zero ∧ g.mat 1 2 = F.zero ∧ g.mat 2 0 = F.zero ∧ g.mat 2 1 = F.zero

/-- The 5-dimensional `O₃(F)`-representation `V₂` of traceless symmetric `3 × 3` matrices. -/
structure TracelessSym3 (F : OrdField) where
  mat : Mat3 F
  symm : ∀ i j, mat i j = mat j i
  trace_zero : matTrace mat = F.zero

/-- Conjugation action of `O₃(F)` on `3 × 3` matrices: `g · A = g A gᵀ`. -/
def o3Conj {F : OrdField} (g : O3 F) (A : Mat3 F) : Mat3 F :=
  matMul (matMul g.mat A) (matTrans g.mat)

/-- A representation of `O₃(F)` on an `F`-vector space. -/
structure O3Rep (F : OrdField) where
  Carrier : Type
  vzero : Carrier
  vadd : Carrier → Carrier → Carrier
  smul : F.Carrier → Carrier → Carrier
  act : O3 F → Carrier → Carrier

/-- Right `H`-invariant functions `Fun(K/H, F)` with left `O₃(F)`-action `(k · f)(g) = f(k⁻¹ g)`. -/
def InducedKFun (F : OrdField) (H : O3 F → Prop) : O3Rep F where
  Carrier := { f : O3 F → F.Carrier // ∀ g h : O3 F, H h → f (o3Mul g h) = f g }
  vzero := ⟨fun _ => F.zero, fun _ _ _ => rfl⟩
  vadd f₁ f₂ := ⟨fun g => F.add (f₁.1 g) (f₂.1 g), fun g h hh => by dsimp only; rw [f₁.2 g h hh, f₂.2 g h hh]⟩
  smul a f := ⟨fun g => F.mul a (f.1 g), fun g h hh => by dsimp only; rw [f.2 g h hh]⟩
  act k f := ⟨fun g => f.1 (o3Mul (o3Inv k) g), fun g h hh => by
    dsimp only
    have ho3ext : ∀ a b : O3 F, a.mat = b.mat → a = b := by
      intro ⟨m1, _, _⟩ ⟨m2, _, _⟩ h; subst h; rfl
    have heq : o3Mul (o3Inv k) (o3Mul g h) = o3Mul (o3Mul (o3Inv k) g) h := by
      apply ho3ext
      funext i j; dsimp only [o3Mul, o3Inv, matMul]
      have rd : ∀ x y z, F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := fun x y z => by
        rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]
      have sum33 : ∀ a00 a01 a02 a10 a11 a12 a20 a21 a22 : F.Carrier,
          F.add (F.add (F.add (F.add a00 a01) a02) (F.add (F.add a10 a11) a12)) (F.add (F.add a20 a21) a22) =
          F.add (F.add (F.add (F.add a00 a10) a20) (F.add (F.add a01 a11) a21)) (F.add (F.add a02 a12) a22) := by
        intro a00 a01 a02 a10 a11 a12 a20 a21 a22
        have h4 : ∀ p q r t : F.Carrier,
            F.add (F.add p q) (F.add r t) = F.add (F.add p r) (F.add q t) := fun p q r t => by
          rw [F.add_assoc p q, ← F.add_assoc q r t, F.add_comm q r, F.add_assoc r q t, ← F.add_assoc]
        have h6 : ∀ x0 x1 x2 y0 y1 y2 : F.Carrier,
            F.add (F.add (F.add x0 x1) x2) (F.add (F.add y0 y1) y2) =
            F.add (F.add (F.add x0 y0) (F.add x1 y1)) (F.add x2 y2) := fun x0 x1 x2 y0 y1 y2 => by
          rw [h4 (F.add x0 x1) x2 (F.add y0 y1) y2, h4 x0 x1 y0 y1]
        rw [h6 a00 a01 a02 a10 a11 a12, h6 (F.add a00 a10) (F.add a01 a11) (F.add a02 a12) a20 a21 a22]
      simp only [F.left_distrib, rd, F.mul_assoc]
      exact sum33 _ _ _ _ _ _ _ _ _
    rw [heq, f.2 _ h hh]⟩

/-- A `K`-subrepresentation of an `O₃(F)`-representation `W`. -/
structure KSubrep (F : OrdField) (W : O3Rep F) where
  mem : W.Carrier → Prop
  mem_zero : mem W.vzero
  mem_add : ∀ u v, mem u → mem v → mem (W.vadd u v)
  mem_smul : ∀ a u, mem u → mem (W.smul a u)
  mem_act : ∀ g u, mem u → mem (W.act g u)

/-- View a `K`-subrepresentation as an `O₃(F)`-representation in its own right. -/
def KSubrep.toRep {F : OrdField} {W : O3Rep F} (S : KSubrep F W) : O3Rep F where
  Carrier := { u : W.Carrier // S.mem u }
  vzero := ⟨W.vzero, S.mem_zero⟩
  vadd u v := ⟨W.vadd u.1 v.1, S.mem_add u.1 v.1 u.2 v.2⟩
  smul a u := ⟨W.smul a u.1, S.mem_smul a u.1 u.2⟩
  act g u := ⟨W.act g u.1, S.mem_act g u.1 u.2⟩

/-- `O₃(F)`-equivariant `F`-linear map from `V₂` (`TracelessSym3 F`) into a `K`-representation `W`. -/
structure KHomV2 (F : OrdField) (W : O3Rep F) where
  toFun : TracelessSym3 F → W.Carrier
  map_add : ∀ A B C : TracelessSym3 F,
    (∀ i j, C.mat i j = F.add (A.mat i j) (B.mat i j)) →
    toFun C = W.vadd (toFun A) (toFun B)
  map_smul : ∀ (a : F.Carrier) (A B : TracelessSym3 F),
    (∀ i j, B.mat i j = F.mul a (A.mat i j)) →
    toFun B = W.smul a (toFun A)
  map_act : ∀ (g : O3 F) (A B : TracelessSym3 F),
    B.mat = o3Conj g A.mat →
    toFun B = W.act g (toFun A)

/-- `O₃(F)`-equivariant `F`-linear isomorphism between two `K`-representations. -/
structure KRepIso (F : OrdField) (W₁ W₂ : O3Rep F) where
  toFun : W₁.Carrier → W₂.Carrier
  invFun : W₂.Carrier → W₁.Carrier
  left_inv : ∀ u, invFun (toFun u) = u
  right_inv : ∀ v, toFun (invFun v) = v
  map_add : ∀ u v, toFun (W₁.vadd u v) = W₂.vadd (toFun u) (toFun v)
  map_smul : ∀ a u, toFun (W₁.smul a u) = W₂.smul a (toFun u)
  map_act : ∀ g u, toFun (W₁.act g u) = W₂.act g (toFun u)

/-- **Main Theorem (MathOverflow 179912)**:
1. **Real rank 1 (`SL₂(ℝ)`) — Positive**: Every irreducible unitary spherical
   `(𝔰𝔩₂, SO(2))`-Harish-Chandra module `M` over any ordered field `F` has Casimir eigenvalue
   `λ ≤ 0`; if `λ = 0`, `M` is the 1-dimensional trivial representation; if `λ < 0`, every
   even `K`-type `2k` (`k ∈ ℤ`) is nonzero, and whenever `λ = s(s - 1)` for `s ∈ F`, `M` is
   isomorphic to the full minimal-parabolic spherical principal series `InducedPS F s`.
   Conversely, every complementary-series parameter `0 < s < 1` yields such a unitary module.
2. **Higher rank (`SL₃(ℝ)`, `K = O(3)` / `SO(3)`) — Negative**: On the 5-dimensional `K`-type
   `V₂` of traceless symmetric `3 × 3` matrices, `Hom_K(V₂, Fun(K/M, F))` has dimension `2`
   (minimal parabolic `M`), whereas `Hom_K(V₂, Fun(K/L, F))` has dimension `1` (maximal
   parabolic `L`, realized by a non-constant spherical function). Hence no `K`-subrepresentation
   of `Fun(K/L, F)` (including irreducible unitary degenerate spherical principal series of
   `SL₃`) is `K`-isomorphic to `Fun(K/M, F)` (minimal-parabolic spherical principal series).
3. **Non-vacuity**: There exists an ordered field `F` (namely `ℚ`) with `s ∈ F` satisfying
   `0 < s < 1`. -/
theorem main :
    -- Part 1: Real rank 1 positive classification (SL₂(ℝ), K = SO(2))
    (∀ (F : OrdField) (M : Sl2SphericalUnitaryMod F),
      (¬ F.lt F.zero M.lam) ∧
      (M.lam = F.zero →
        (∀ u, M.H u = M.vzero ∧ M.E u = M.vzero ∧ M.Fop u = M.vzero) ∧
        (∀ u, ∃ c : F.Carrier, u = M.smul c M.v0)) ∧
      (F.lt M.lam F.zero →
        (∀ n : Nat, iterOp M.E n M.v0 ≠ M.vzero ∧ iterOp M.Fop n M.v0 ≠ M.vzero) ∧
        (∀ s : F.Carrier, M.lam = F.mul s (F.add s (F.neg F.one)) →
          Nonempty (Sl2ModIso (InducedPS F s) M.toSl2Mod)))) ∧
    (∀ (F : OrdField) (s : F.Carrier), F.lt F.zero s → F.lt s F.one →
      ∃ M : Sl2SphericalUnitaryMod F,
        M.lam = F.mul s (F.add s (F.neg F.one)) ∧
        Nonempty (Sl2ModIso (InducedPS F s) M.toSl2Mod)) ∧
    -- Part 2: Higher-rank K-type multiplicity obstruction (SL₃(ℝ), K = O(3) / SO(3))
    (∀ (F : OrdField),
      -- (2a) Minimal parabolic multiplicity = 2 on V₂
      (∃ Φ₁ Φ₂ : KHomV2 F (InducedKFun F IsMinParabolicM),
        (∀ a b : F.Carrier,
          (∀ (A : TracelessSym3 F) (g : O3 F),
            F.add (F.mul a ((Φ₁.toFun A).1 g)) (F.mul b ((Φ₂.toFun A).1 g)) = F.zero) →
          a = F.zero ∧ b = F.zero) ∧
        (∀ Φ : KHomV2 F (InducedKFun F IsMinParabolicM),
          ∃ a b : F.Carrier, ∀ (A : TracelessSym3 F) (g : O3 F),
            (Φ.toFun A).1 g =
              F.add (F.mul a ((Φ₁.toFun A).1 g)) (F.mul b ((Φ₂.toFun A).1 g)))) ∧
      -- (2b) Maximal parabolic multiplicity = 1 on V₂ (non-constant spherical realization)
      (∃ Ψ₀ : KHomV2 F (InducedKFun F IsMaxParabolicL),
        (∃ (A : TracelessSym3 F) (g₁ g₂ : O3 F),
          (Ψ₀.toFun A).1 g₁ ≠ (Ψ₀.toFun A).1 g₂) ∧
        (∀ Ψ : KHomV2 F (InducedKFun F IsMaxParabolicL),
          ∃ c : F.Carrier, ∀ (A : TracelessSym3 F) (g : O3 F),
            (Ψ.toFun A).1 g = F.mul c ((Ψ₀.toFun A).1 g))) ∧
      -- (2c) No K-equivariant isomorphism between Fun(K/M) and any K-subrep of Fun(K/L)
      (∀ S : KSubrep F (InducedKFun F IsMaxParabolicL),
        ¬ Nonempty (KRepIso F (InducedKFun F IsMinParabolicM) S.toRep))) ∧
    -- Part 3: Constructive non-vacuity witness (ℚ with s = 1/2)
    (∃ (F : OrdField) (s : F.Carrier), F.lt F.zero s ∧ F.lt s F.one) := by
  sorry

end OMA.S_mo_179912
