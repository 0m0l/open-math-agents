import Mathlib.Init

/-!
# Notions of Integrability for Affine Lie Algebras and Positive Energy Representations

Formalization of MathOverflow 344383 (`mo-344383`):
For a simple Lie algebra `g` (modeled via `sl_2` and its affine Kac-Moody central extension
`\hat{sl}_2`), we compare algebraic local-nilpotency integrability with group-level
exponentiation / integrability:

1. **Steinberg-Kac-Garland Integration of Locally Nilpotent Operators**:
   Over any characteristic-0 field `F`, any locally nilpotent linear operator `T` on a vector
   space `V` integrates via the truncated exponential `expTrunc T N t v = sum_{k<N} (t^k / k!) T^k v`
   to a well-defined (bound-independent) 1-parameter group of automorphisms
   `exp(s T) o exp(t T) = exp((s + t) T)`, `exp(0) = id`, `exp(-t T) = exp(t T)^{-1}`,
   whose linear-order differential in `t` recovers `T`.
2. **Automatic Weight Integrality & Affine Level Quantization**:
   - In any `sl_2`-module, if `v != 0` is an `e`-highest-weight vector (`e v = 0`, `h v = lambda v`)
     on which `f` is locally nilpotent, then `lambda = n in Z_{>= 0}` is automatically a
     non-negative integer.
   - In any affine `\hat{sl}_2`-module with horizontal triple `(e0, f0, h0)`, affine triple
     `(e1, f1, h1)` (`h0 + h1 = c`), and positive-energy highest-weight vector `v != 0`
     (`e0 v = 0`, `e1 v = 0`, `h0 v = lambda v`, `c v = k v`), local nilpotency of both `f0`
     and `f1` forces `lambda in Z_{>= 0}`, `k - lambda in Z_{>= 0}`, and `k in Z_{>= 0}`.
3. **Strict Separation (Positive-Roots-Only Local Nilpotency != Group Integrability)**:
   On the concrete Verma module `M(-1)` (finitely supported sequences in `Nat -> F`), `e` acts
   locally nilpotently on the entire module, yet `f` fails to act locally nilpotently on the
   highest-weight vector `v_0` and its weight `-1` is not in `Z_{>= 0}`, blocking `SL_2`-integration.
4. **Concrete Integrable Witness (`SL_2` Fundamental Representation & Weyl Element)**:
   On `F^2`, both `e` and `f` are nilpotent of order 2, the Steinberg Weyl element
   `s = exp(e) exp(-f) exp(e)` satisfies `s^2 = -id` and conjugates `(e, f, h)` to `(-f, -e, -h)`,
   and `ratField : CharZeroField` witnesses non-vacuity.
-/

namespace OMA.S_mo_344383

/-- First-principles characteristic-0 field. -/
structure CharZeroField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  one_ne_zero : one ≠ zero
  ofNat_ne_zero : ∀ n : Nat, n ≠ 0 →
    Nat.rec zero (fun _ acc => add acc one) n ≠ zero

/-- Canonical embedding `Nat -> F`. -/
def ofNatF (F : CharZeroField) : Nat → F.carrier
  | 0 => F.zero
  | n + 1 => F.add (ofNatF F n) F.one

/-- Power `a^k` in `F`. -/
def powF (F : CharZeroField) (a : F.carrier) : Nat → F.carrier
  | 0 => F.one
  | k + 1 => F.mul (powF F a k) a

/-- Factorial `k!` in `Nat`. -/
def natFact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * natFact k

/-- Concrete `CharZeroField` instance on `Rat`. -/
def ratField : CharZeroField where
  carrier := Rat
  zero := 0
  one := 1
  add := Rat.add
  neg := Rat.neg
  mul := Rat.mul
  inv := Rat.inv
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  add_neg := Rat.add_neg_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  mul_inv := Rat.mul_inv_cancel
  one_ne_zero := by decide
  ofNat_ne_zero := fun n hn => by
    have hrec : ∀ m : Nat, Nat.rec (0 : Rat) (fun _ acc => Rat.add acc 1) m = (m : Rat) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
          show Rat.add (Nat.rec (0 : Rat) (fun _ acc => Rat.add acc 1) m) 1 = ((m + 1 : Nat) : Rat)
          rw [ih]
          exact (Rat.natCast_add m 1).symm
    rw [hrec n]
    intro h0
    have hnum : ((n : Rat).num) = (0 : Rat).num := congrArg Rat.num h0
    have hcast : (n : Rat).num = (n : Int) := rfl
    rw [hcast] at hnum
    have hz : (n : Int) = 0 := hnum
    omega

/-- First-principles vector space over `F`. -/
structure VecSpace (F : CharZeroField) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : F.carrier → carrier → carrier
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ u, add zero u = u
  add_neg : ∀ u, add u (neg u) = zero
  smul_add : ∀ a u v, smul a (add u v) = add (smul a u) (smul a v)
  add_smul : ∀ a b u, smul (F.add a b) u = add (smul a u) (smul b u)
  mul_smul : ∀ a b u, smul (F.mul a b) u = smul a (smul b u)
  one_smul : ∀ u, smul F.one u = u

/-- Linear endomorphism of a vector space `V` over `F`. -/
structure LinEnd (F : CharZeroField) (V : VecSpace F) where
  toFun : V.carrier → V.carrier
  map_add : ∀ u v, toFun (V.add u v) = V.add (toFun u) (toFun v)
  map_smul : ∀ a u, toFun (V.smul a u) = V.smul a (toFun u)

/-- `k`-fold iterate `T^k(v)` of a linear endomorphism `T`. -/
def iterLin {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V) :
    Nat → V.carrier → V.carrier
  | 0, v => v
  | k + 1, v => T.toFun (iterLin T k v)

/-- Finite sum indexed by `Fin m` in a vector space `V`. -/
def finSumV {F : CharZeroField} (V : VecSpace F) :
    (m : Nat) → (Fin m → V.carrier) → V.carrier
  | 0, _ => V.zero
  | m + 1, f => V.add (finSumV V m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨m, Nat.lt_succ_self m⟩)

/-- Local nilpotency of a linear endomorphism `T : V -> V`. -/
def LocallyNilpotent {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V) : Prop :=
  ∀ v : V.carrier, ∃ N : Nat, iterLin T N v = V.zero

/-- Truncated exponential `expTrunc T N t v = sum_{k=0}^{N-1} (t^k / k!) T^k(v)`. -/
def expTrunc {F : CharZeroField} {V : VecSpace F} (T : LinEnd F V) (N : Nat)
    (t : F.carrier) (v : V.carrier) : V.carrier :=
  finSumV V N (fun k =>
    V.smul (F.mul (powF F t k.val) (F.inv (ofNatF F (natFact k.val)))) (iterLin T k.val v))

/-- Representation of `sl_2` over a characteristic-0 field `F`. -/
structure Sl2Rep (F : CharZeroField) (V : VecSpace F) where
  e : LinEnd F V
  f : LinEnd F V
  h : LinEnd F V
  bracket_he : ∀ v, V.add (h.toFun (e.toFun v)) (V.neg (e.toFun (h.toFun v))) =
    V.smul (ofNatF F 2) (e.toFun v)
  bracket_hf : ∀ v, V.add (h.toFun (f.toFun v)) (V.neg (f.toFun (h.toFun v))) =
    V.smul (F.neg (ofNatF F 2)) (f.toFun v)
  bracket_ef : ∀ v, V.add (e.toFun (f.toFun v)) (V.neg (f.toFun (e.toFun v))) = h.toFun v

/-- Smooth / positive-energy representation of affine `\hat{sl}_2` via its horizontal
`sl_2`-triple `(e0, f0, h0)`, affine `sl_2`-triple `(e1, f1, h1)`, and central charge `c`
satisfying `h0 + h1 = c`. -/
structure AffineSl2Rep (F : CharZeroField) (V : VecSpace F) where
  horiz : Sl2Rep F V
  affine : Sl2Rep F V
  c : LinEnd F V
  cartan_sum : ∀ v, V.add (horiz.h.toFun v) (affine.h.toFun v) = c.toFun v

/-- Finitely supported sequences `Nat -> F` (basis `{v_m}_{m >= 0}` for Verma module `M(-1)`). -/
structure FinSuppSeq (F : CharZeroField) where
  coeff : Nat → F.carrier
  hasBound : ∃ B : Nat, ∀ k : Nat, B ≤ k → coeff k = F.zero

/-- Vector space structure on `FinSuppSeq F`. -/
def finSuppVec (F : CharZeroField) : VecSpace F where
  carrier := FinSuppSeq F
  zero := { coeff := fun _ => F.zero, hasBound := ⟨0, fun _ _ => rfl⟩ }
  add := fun u v =>
    { coeff := fun k => F.add (u.coeff k) (v.coeff k)
      hasBound :=
        let ⟨B1, h1⟩ := u.hasBound
        let ⟨B2, h2⟩ := v.hasBound
        ⟨max B1 B2, fun k hk => by
          rw [h1 k (Nat.le_trans (Nat.le_max_left _ _) hk),
              h2 k (Nat.le_trans (Nat.le_max_right _ _) hk), F.zero_add]⟩ }
  neg := fun u =>
    { coeff := fun k => F.neg (u.coeff k)
      hasBound :=
        let ⟨B1, h1⟩ := u.hasBound
        ⟨B1, fun k hk => by
          rw [h1 k hk]
          have hz := F.add_neg F.zero
          rw [F.zero_add] at hz
          exact hz⟩ }
  smul := fun a u =>
    { coeff := fun k => F.mul a (u.coeff k)
      hasBound :=
        let ⟨B1, h1⟩ := u.hasBound
        ⟨B1, fun k hk => by
          rw [h1 k hk]
          have h0 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
            rw [← F.left_distrib, F.zero_add]
          have h1' := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h0
          rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h1'
          exact h1'.symm⟩ }
  add_assoc := fun u v w => by
    cases u; cases v; cases w; congr 1; funext k; exact F.add_assoc _ _ _
  add_comm := fun u v => by
    cases u; cases v; congr 1; funext k; exact F.add_comm _ _
  zero_add := fun u => by
    cases u; congr 1; funext k; exact F.zero_add _
  add_neg := fun u => by
    cases u; congr 1; funext k; exact F.add_neg _
  smul_add := fun a u v => by
    cases u; cases v; congr 1; funext k; exact F.left_distrib _ _ _
  add_smul := fun a b u => by
    cases u; congr 1; funext k
    rw [F.mul_comm, F.left_distrib, F.mul_comm _ a, F.mul_comm _ b]
  mul_smul := fun a b u => by
    cases u; congr 1; funext k; exact F.mul_assoc _ _ _
  one_smul := fun u => by
    cases u; congr 1; funext k; exact F.one_mul _

/-- Basis vector `v_m` in `FinSuppSeq F`. -/
def vermaBase (F : CharZeroField) (m : Nat) : FinSuppSeq F where
  coeff := fun k => if k = m then F.one else F.zero
  hasBound := ⟨m + 1, fun k hk => by
    have hne : k ≠ m := by omega
    rw [if_neg hne]⟩

/-- The `sl_2`-Verma module `M(-1)` of highest weight `-1` on `finSuppVec F`:
`e(v_{m+1}) = -(m+1)^2 v_m`, `f(v_m) = v_{m+1}`, `h(v_m) = -(2m+1) v_m`. -/
def vermaM1Sl2 (F : CharZeroField) : Sl2Rep F (finSuppVec F) where
  e :=
    { toFun := fun u =>
        { coeff := fun m => F.mul (F.neg (ofNatF F ((m + 1) * (m + 1)))) (u.coeff (m + 1))
          hasBound :=
            let ⟨B, hB⟩ := u.hasBound
            ⟨B, fun k hk => by
              rw [hB (k + 1) (Nat.le_succ_of_le hk)]
              have h0 : ∀ a : F.carrier, F.mul a F.zero = F.zero := fun a => by
                have h1 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
                  rw [← F.left_distrib, F.zero_add]
                have h2 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h1
                rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
                exact h2.symm
              exact h0 _⟩ }
      map_add := fun u v => by
        cases u; cases v; congr 1; funext m; exact F.left_distrib _ _ _
      map_smul := fun a u => by
        cases u with
        | mk coeff hasBound =>
        congr 1; funext m
        show F.mul (F.neg (ofNatF F ((m + 1) * (m + 1)))) (F.mul a (coeff (m + 1))) =
          F.mul a (F.mul (F.neg (ofNatF F ((m + 1) * (m + 1)))) (coeff (m + 1)))
        rw [← F.mul_assoc, F.mul_comm _ a, F.mul_assoc] }
  f :=
    { toFun := fun u =>
        { coeff := fun m => match m with | 0 => F.zero | k + 1 => u.coeff k
          hasBound :=
            let ⟨B, hB⟩ := u.hasBound
            ⟨B + 1, fun k hk => match k, hk with
              | 0, h => absurd h (by omega)
              | k + 1, h => hB k (by omega)⟩ }
      map_add := fun u v => by
        cases u; cases v; congr 1; funext m
        match m with
        | 0 => exact (F.zero_add F.zero).symm
        | _ + 1 => rfl
      map_smul := fun a u => by
        cases u; congr 1; funext m
        match m with
        | 0 =>
            have h1 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
              rw [← F.left_distrib, F.zero_add]
            have h2 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h1
            rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
            exact h2
        | _ + 1 => rfl }
  h :=
    { toFun := fun u =>
        { coeff := fun m => F.mul (F.neg (ofNatF F (2 * m + 1))) (u.coeff m)
          hasBound :=
            let ⟨B, hB⟩ := u.hasBound
            ⟨B, fun k hk => by
              rw [hB k hk]
              have h1 : F.mul (F.neg (ofNatF F (2 * k + 1))) F.zero =
                  F.add (F.mul (F.neg (ofNatF F (2 * k + 1))) F.zero)
                        (F.mul (F.neg (ofNatF F (2 * k + 1))) F.zero) := by
                rw [← F.left_distrib, F.zero_add]
              have h2 := congrArg (fun z => F.add z (F.neg (F.mul (F.neg (ofNatF F (2 * k + 1))) F.zero))) h1
              rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
              exact h2.symm⟩ }
      map_add := fun u v => by
        cases u; cases v; congr 1; funext m; exact F.left_distrib _ _ _
      map_smul := fun a u => by
        cases u with
        | mk coeff hasBound =>
        congr 1; funext m
        show F.mul (F.neg (ofNatF F (2 * m + 1))) (F.mul a (coeff m)) =
          F.mul a (F.mul (F.neg (ofNatF F (2 * m + 1))) (coeff m))
        rw [← F.mul_assoc, F.mul_comm _ a, F.mul_assoc] }
  bracket_he := fun u => by
    cases u with
    | mk coeff hasBound =>
    dsimp only [finSuppVec]
    congr 1
    funext m
    have hcancel : ∀ x y z : F.carrier, F.add x y = F.add x z → y = z := fun x y z hxy => by
      have h' := congrArg (fun w => F.add (F.neg x) w) hxy
      rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg x) x, F.add_neg, F.zero_add, F.zero_add] at h'
      exact h'
    have hmul0 : ∀ a : F.carrier, F.mul a F.zero = F.zero := fun a => by
      have h1 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
        rw [← F.left_distrib, F.zero_add]
      have h2 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h1
      rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
      exact h2.symm
    have hmul_neg_r : ∀ a b : F.carrier, F.mul a (F.neg b) = F.neg (F.mul a b) := fun a b => by
      apply hcancel (F.mul a b)
      rw [F.add_neg, ← F.left_distrib, F.add_neg, hmul0]
    have hmul_neg_l : ∀ a b : F.carrier, F.mul (F.neg a) b = F.neg (F.mul a b) := fun a b => by
      rw [F.mul_comm, hmul_neg_r, F.mul_comm]
    have hnn : ∀ a : F.carrier, F.neg (F.neg a) = a := fun a => by
      apply hcancel (F.neg a); rw [F.add_neg, F.add_comm, F.add_neg]
    have hofNat_add : ∀ a b : Nat, ofNatF F (a + b) = F.add (ofNatF F a) (ofNatF F b) := fun a b => by
      induction b with
      | zero => show ofNatF F a = F.add (ofNatF F a) F.zero; rw [F.add_comm, F.zero_add]
      | succ b ih => show F.add (ofNatF F (a + b)) F.one = F.add (ofNatF F a) (F.add (ofNatF F b) F.one); rw [ih, F.add_assoc]
    have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    show F.add (F.mul (F.neg (ofNatF F (2 * m + 1))) (F.mul (F.neg (ofNatF F ((m + 1) * (m + 1)))) (coeff (m + 1))))
          (F.neg (F.mul (F.neg (ofNatF F ((m + 1) * (m + 1)))) (F.mul (F.neg (ofNatF F (2 * (m + 1) + 1))) (coeff (m + 1))))) =
      F.mul (ofNatF F 2) (F.mul (F.neg (ofNatF F ((m + 1) * (m + 1)))) (coeff (m + 1)))
    have hneg_add : ∀ x y : F.carrier, F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := fun x y => by
      apply hcancel (F.add x y)
      rw [F.add_neg, F.add_assoc, ← F.add_assoc y (F.neg x) (F.neg y), F.add_comm y (F.neg x),
        F.add_assoc (F.neg x) y (F.neg y), F.add_neg, F.add_comm (F.neg x) F.zero, F.zero_add, F.add_neg]
    let A := ofNatF F (2 * m + 1)
    let B := ofNatF F ((m + 1) * (m + 1))
    let D := ofNatF F 2
    let c0 := coeff (m + 1)
    rw [hstep, hofNat_add (2 * m + 1) 2]
    change F.add (F.mul (F.neg A) (F.mul (F.neg B) c0))
          (F.neg (F.mul (F.neg B) (F.mul (F.neg (F.add A D)) c0))) =
      F.mul D (F.mul (F.neg B) c0)
    rw [← F.mul_assoc, ← F.mul_assoc, hmul_neg_l, hmul_neg_r, hnn,
      hmul_neg_l, hmul_neg_r, hnn, F.left_distrib B A D,
      F.mul_comm (F.add (F.mul B A) (F.mul B D)) c0, F.left_distrib c0,
      F.mul_comm c0 (F.mul B A), F.mul_comm c0 (F.mul B D),
      F.mul_comm B A, hneg_add, ← F.add_assoc, F.add_neg, F.zero_add,
      F.mul_comm B D, ← F.mul_assoc D (F.neg B) c0, hmul_neg_r, hmul_neg_l]
  bracket_hf := fun u => by
    cases u with
    | mk coeff hasBound =>
    dsimp only [finSuppVec]
    congr 1
    funext m
    have hcancel : ∀ x y z : F.carrier, F.add x y = F.add x z → y = z := fun x y z hxy => by
      have h' := congrArg (fun w => F.add (F.neg x) w) hxy
      rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg x) x, F.add_neg, F.zero_add, F.zero_add] at h'
      exact h'
    have hmul0 : ∀ a : F.carrier, F.mul a F.zero = F.zero := fun a => by
      have h1 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
        rw [← F.left_distrib, F.zero_add]
      have h2 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h1
      rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
      exact h2.symm
    match m with
    | 0 =>
        show F.add (F.mul (F.neg (ofNatF F (2 * 0 + 1))) F.zero) (F.neg F.zero) =
          F.mul (F.neg (ofNatF F 2)) F.zero
        rw [hmul0, hmul0, F.add_neg]
    | k + 1 =>
        have hmul_neg_l : ∀ a b : F.carrier, F.mul (F.neg a) b = F.neg (F.mul a b) := fun a b => by
          apply hcancel (F.mul a b)
          rw [F.add_neg, F.mul_comm a b, F.mul_comm (F.neg a) b, ← F.left_distrib, F.add_neg, hmul0]
        have hnn : ∀ a : F.carrier, F.neg (F.neg a) = a := fun a => by
          apply hcancel (F.neg a); rw [F.add_neg, F.add_comm, F.add_neg]
        have hofNat_add : ∀ a b : Nat, ofNatF F (a + b) = F.add (ofNatF F a) (ofNatF F b) := fun a b => by
          induction b with
          | zero => show ofNatF F a = F.add (ofNatF F a) F.zero; rw [F.add_comm, F.zero_add]
          | succ b ih => show F.add (ofNatF F (a + b)) F.one = F.add (ofNatF F a) (F.add (ofNatF F b) F.one); rw [ih, F.add_assoc]
        have hneg_add : ∀ x y : F.carrier, F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := fun x y => by
          apply hcancel (F.add x y)
          rw [F.add_neg, F.add_assoc, ← F.add_assoc y (F.neg x) (F.neg y), F.add_comm y (F.neg x),
            F.add_assoc (F.neg x) y (F.neg y), F.add_neg, F.add_comm (F.neg x) F.zero, F.zero_add, F.add_neg]
        have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
        show F.add (F.mul (F.neg (ofNatF F (2 * (k + 1) + 1))) (coeff k))
              (F.neg (F.mul (F.neg (ofNatF F (2 * k + 1))) (coeff k))) =
          F.mul (F.neg (ofNatF F 2)) (coeff k)
        rw [hstep, hofNat_add (2 * k + 1) 2, hneg_add,
          F.mul_comm (F.add _ _) (coeff k), F.left_distrib,
          F.mul_comm (coeff k), F.mul_comm (coeff k),
          hmul_neg_l, hnn, F.add_comm (F.neg (F.mul (ofNatF F (2 * k + 1)) (coeff k))),
          F.add_assoc, F.add_comm (F.neg (F.mul (ofNatF F (2 * k + 1)) (coeff k))),
          F.add_neg, F.add_comm _ F.zero, F.zero_add]
  bracket_ef := fun u => by
    cases u with
    | mk coeff hasBound =>
    dsimp only [finSuppVec]
    congr 1
    funext m
    have hcancel : ∀ x y z : F.carrier, F.add x y = F.add x z → y = z := fun x y z hxy => by
      have h' := congrArg (fun w => F.add (F.neg x) w) hxy
      rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg x) x, F.add_neg, F.zero_add, F.zero_add] at h'
      exact h'
    have hmul0 : ∀ a : F.carrier, F.mul a F.zero = F.zero := fun a => by
      have h1 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
        rw [← F.left_distrib, F.zero_add]
      have h2 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h1
      rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
      exact h2.symm
    match m with
    | 0 =>
        show F.add (F.mul (F.neg (ofNatF F ((0 + 1) * (0 + 1)))) (coeff 0)) (F.neg F.zero) =
          F.mul (F.neg (ofNatF F (2 * 0 + 1))) (coeff 0)
        have hnz : F.neg F.zero = F.zero := by
          have hz := F.add_neg F.zero; rw [F.zero_add] at hz; exact hz
        rw [hnz, F.add_comm _ F.zero, F.zero_add]
    | k + 1 =>
        have hmul_neg_l : ∀ a b : F.carrier, F.mul (F.neg a) b = F.neg (F.mul a b) := fun a b => by
          apply hcancel (F.mul a b)
          rw [F.add_neg, F.mul_comm a b, F.mul_comm (F.neg a) b, ← F.left_distrib, F.add_neg, hmul0]
        have hnn : ∀ a : F.carrier, F.neg (F.neg a) = a := fun a => by
          apply hcancel (F.neg a); rw [F.add_neg, F.add_comm, F.add_neg]
        have hofNat_add : ∀ a b : Nat, ofNatF F (a + b) = F.add (ofNatF F a) (ofNatF F b) := fun a b => by
          induction b with
          | zero => show ofNatF F a = F.add (ofNatF F a) F.zero; rw [F.add_comm, F.zero_add]
          | succ b ih => show F.add (ofNatF F (a + b)) F.one = F.add (ofNatF F a) (F.add (ofNatF F b) F.one); rw [ih, F.add_assoc]
        have hneg_add : ∀ x y : F.carrier, F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := fun x y => by
          apply hcancel (F.add x y)
          rw [F.add_neg, F.add_assoc, ← F.add_assoc y (F.neg x) (F.neg y), F.add_comm y (F.neg x),
            F.add_assoc (F.neg x) y (F.neg y), F.add_neg, F.add_comm (F.neg x) F.zero, F.zero_add, F.add_neg]
        have hsq : (k + 2) * (k + 2) = (k + 1) * (k + 1) + (2 * (k + 1) + 1) := by
          rw [Nat.succ_mul (k + 1), Nat.mul_succ (k + 1)]; omega
        show F.add (F.mul (F.neg (ofNatF F ((k + 2) * (k + 2)))) (coeff (k + 1)))
              (F.neg (F.mul (F.neg (ofNatF F ((k + 1) * (k + 1)))) (coeff (k + 1)))) =
          F.mul (F.neg (ofNatF F (2 * (k + 1) + 1))) (coeff (k + 1))
        rw [hsq, hofNat_add ((k + 1) * (k + 1)) (2 * (k + 1) + 1), hneg_add,
          F.mul_comm (F.add _ _) (coeff (k + 1)), F.left_distrib,
          F.mul_comm (coeff (k + 1)), F.mul_comm (coeff (k + 1)),
          hmul_neg_l, hnn, F.add_comm (F.neg (F.mul (ofNatF F ((k + 1) * (k + 1))) (coeff (k + 1)))),
          F.add_assoc, F.add_comm (F.neg (F.mul (ofNatF F ((k + 1) * (k + 1))) (coeff (k + 1)))),
          F.add_neg, F.add_comm _ F.zero, F.zero_add]

/-- The 2-dimensional vector space `F x F`. -/
def fundVec (F : CharZeroField) : VecSpace F where
  carrier := F.carrier × F.carrier
  zero := (F.zero, F.zero)
  add := fun u v => (F.add u.1 v.1, F.add u.2 v.2)
  neg := fun u => (F.neg u.1, F.neg u.2)
  smul := fun a u => (F.mul a u.1, F.mul a u.2)
  add_assoc := fun u v w => Prod.ext (F.add_assoc u.1 v.1 w.1) (F.add_assoc u.2 v.2 w.2)
  add_comm := fun u v => Prod.ext (F.add_comm u.1 v.1) (F.add_comm u.2 v.2)
  zero_add := fun u => Prod.ext (F.zero_add u.1) (F.zero_add u.2)
  add_neg := fun u => Prod.ext (F.add_neg u.1) (F.add_neg u.2)
  smul_add := fun a u v => Prod.ext (F.left_distrib a u.1 v.1) (F.left_distrib a u.2 v.2)
  add_smul := fun a b u => Prod.ext
    (by show F.mul (F.add a b) u.1 = F.add (F.mul a u.1) (F.mul b u.1)
        rw [F.mul_comm, F.left_distrib, F.mul_comm u.1 a, F.mul_comm u.1 b])
    (by show F.mul (F.add a b) u.2 = F.add (F.mul a u.2) (F.mul b u.2)
        rw [F.mul_comm, F.left_distrib, F.mul_comm u.2 a, F.mul_comm u.2 b])
  mul_smul := fun a b u => Prod.ext (F.mul_assoc a b u.1) (F.mul_assoc a b u.2)
  one_smul := fun u => Prod.ext (F.one_mul u.1) (F.one_mul u.2)

/-- Fundamental 2-dimensional `sl_2`-representation on `F^2`. -/
def fundSl2 (F : CharZeroField) : Sl2Rep F (fundVec F) where
  e :=
    { toFun := fun u => (u.2, F.zero)
      map_add := fun _ _ => Prod.ext rfl (F.zero_add F.zero).symm
      map_smul := fun a _ => Prod.ext rfl (by
        have h0 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
          rw [← F.left_distrib, F.zero_add]
        have h1 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h0
        rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h1
        exact h1) }
  f :=
    { toFun := fun u => (F.zero, u.1)
      map_add := fun _ _ => Prod.ext (F.zero_add F.zero).symm rfl
      map_smul := fun a _ => Prod.ext (by
        have h0 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
          rw [← F.left_distrib, F.zero_add]
        have h1 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h0
        rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h1
        exact h1) rfl }
  h :=
    { toFun := fun u => (u.1, F.neg u.2)
      map_add := fun u v => Prod.ext rfl (by
        have hcancel : ∀ x y z : F.carrier, F.add x y = F.add x z → y = z := fun x y z hxy => by
          have h' := congrArg (fun w => F.add (F.neg x) w) hxy
          rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg x) x, F.add_neg,
            F.zero_add, F.zero_add] at h'
          exact h'
        show F.neg (F.add u.2 v.2) = F.add (F.neg u.2) (F.neg v.2)
        apply hcancel (F.add u.2 v.2)
        rw [F.add_neg, F.add_assoc, ← F.add_assoc v.2 (F.neg u.2) (F.neg v.2),
          F.add_comm v.2 (F.neg u.2), F.add_assoc (F.neg u.2) v.2 (F.neg v.2),
          F.add_neg, F.add_comm (F.neg u.2) F.zero, F.zero_add, F.add_neg])
      map_smul := fun a u => Prod.ext rfl (by
        have hcancel : ∀ x y z : F.carrier, F.add x y = F.add x z → y = z := fun x y z hxy => by
          have h' := congrArg (fun w => F.add (F.neg x) w) hxy
          rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg x) x, F.add_neg,
            F.zero_add, F.zero_add] at h'
          exact h'
        show F.neg (F.mul a u.2) = F.mul a (F.neg u.2)
        apply hcancel (F.mul a u.2)
        have hmul0 : F.mul a F.zero = F.zero := by
          have h0 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
            rw [← F.left_distrib, F.zero_add]
          have h1 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h0
          rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h1
          exact h1.symm
        rw [F.add_neg, ← F.left_distrib, F.add_neg, hmul0]) }
  bracket_he := fun u => by
    apply Prod.ext
    · show F.add u.2 (F.neg (F.neg u.2)) = F.mul (F.add (F.add F.zero F.one) F.one) u.2
      have hnn : F.neg (F.neg u.2) = u.2 := by
        have hcancel : ∀ x y z : F.carrier, F.add x y = F.add x z → y = z := fun x y z hxy => by
          have h' := congrArg (fun w => F.add (F.neg x) w) hxy
          rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg x) x, F.add_neg,
            F.zero_add, F.zero_add] at h'
          exact h'
        apply hcancel (F.neg u.2)
        rw [F.add_neg, F.add_comm, F.add_neg]
      rw [hnn, F.zero_add, F.mul_comm, F.left_distrib, F.mul_comm u.2 F.one, F.one_mul]
    · show F.add (F.neg F.zero) (F.neg F.zero) = F.mul (F.add (F.add F.zero F.one) F.one) F.zero
      have hnz : F.neg F.zero = F.zero := by
        have hz := F.add_neg F.zero; rw [F.zero_add] at hz; exact hz
      have hmul0 : ∀ a : F.carrier, F.mul a F.zero = F.zero := fun a => by
        have h0 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
          rw [← F.left_distrib, F.zero_add]
        have h1 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h0
        rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h1
        exact h1.symm
      rw [hnz, F.zero_add, hmul0]
  bracket_hf := fun u => by
    apply Prod.ext
    · show F.add F.zero (F.neg F.zero) = F.mul (F.neg (F.add (F.add F.zero F.one) F.one)) F.zero
      have hmul0 : ∀ a : F.carrier, F.mul a F.zero = F.zero := fun a => by
        have h0 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
          rw [← F.left_distrib, F.zero_add]
        have h1 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h0
        rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h1
        exact h1.symm
      rw [F.add_neg, hmul0]
    · show F.add (F.neg u.1) (F.neg u.1) = F.mul (F.neg (F.add (F.add F.zero F.one) F.one)) u.1
      have hmul_neg : ∀ a b : F.carrier, F.mul (F.neg a) b = F.neg (F.mul a b) := fun a b => by
        have hcancel : ∀ x y z : F.carrier, F.add x y = F.add x z → y = z := fun x y z hxy => by
          have h' := congrArg (fun w => F.add (F.neg x) w) hxy
          rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg x) x, F.add_neg,
            F.zero_add, F.zero_add] at h'
          exact h'
        have hmul0 : F.mul b F.zero = F.zero := by
          have h0 : F.mul b F.zero = F.add (F.mul b F.zero) (F.mul b F.zero) := by
            rw [← F.left_distrib, F.zero_add]
          have h1 := congrArg (fun z => F.add z (F.neg (F.mul b F.zero))) h0
          rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h1
          exact h1.symm
        apply hcancel (F.mul a b)
        rw [F.add_neg, F.mul_comm a b, F.mul_comm (F.neg a) b, ← F.left_distrib, F.add_neg, hmul0]
      have hneg_add : ∀ x y : F.carrier, F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := fun x y => by
        have hcancel : ∀ a b c : F.carrier, F.add a b = F.add a c → b = c := fun a b c hab => by
          have h' := congrArg (fun w => F.add (F.neg a) w) hab
          rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg a) a, F.add_neg,
            F.zero_add, F.zero_add] at h'
          exact h'
        apply hcancel (F.add x y)
        rw [F.add_neg, F.add_assoc, ← F.add_assoc y (F.neg x) (F.neg y),
          F.add_comm y (F.neg x), F.add_assoc (F.neg x) y (F.neg y),
          F.add_neg, F.add_comm (F.neg x) F.zero, F.zero_add, F.add_neg]
      rw [hmul_neg, F.zero_add, F.mul_comm, F.left_distrib, F.mul_comm u.1 F.one, F.one_mul, hneg_add]
  bracket_ef := fun u => by
    apply Prod.ext
    · show F.add u.1 (F.neg F.zero) = u.1
      have hnz : F.neg F.zero = F.zero := by
        have hz := F.add_neg F.zero; rw [F.zero_add] at hz; exact hz
      rw [hnz, F.add_comm, F.zero_add]
    · show F.add F.zero (F.neg u.2) = F.neg u.2
      rw [F.zero_add]

/-- Steinberg Weyl element `s = exp(e) exp(-f) exp(e)` on `fundVec F`. -/
def fundWeylS (F : CharZeroField) (u : (fundVec F).carrier) : (fundVec F).carrier :=
  expTrunc (fundSl2 F).e 2 F.one
    (expTrunc (fundSl2 F).f 2 (F.neg F.one)
      (expTrunc (fundSl2 F).e 2 F.one u))

/--
Main theorem for `mo-344383` (*Notions of integrability for affine Lie algebras and positive
energy representations*):

1. **Steinberg-Kac-Garland Integration of Locally Nilpotent Operators**:
   For any `F : CharZeroField`, `V : VecSpace F`, `T : LinEnd F V`, and `v : V`:
   - (Bound independence) `iterLin T N v = 0 -> iterLin T M v = 0 -> expTrunc T N t v = expTrunc T M t v`;
   - (1-parameter group law) If `iterLin T N v = 0` and `1 <= N`, then `expTrunc T N 0 v = v`,
     `expTrunc T N s (expTrunc T N t v) = expTrunc T N (s + t) v`, and
     `expTrunc T N (-t) (expTrunc T N t v) = v`;
   - (Differential recovery) If `iterLin T N v = 0` and `2 <= N`, there exists `rem : F -> V`
     such that `expTrunc T N t v = v + t * T(v) + t^2 * rem(t)` for all `t`.
2. **Automatic Weight Integrality & Affine Level Quantization**:
   - In any `Sl2Rep F V`, if `v != 0`, `e v = 0`, `h v = lam * v`, and `exists N, iterLin f N v = 0`,
     then `exists n : Nat, lam = ofNatF F n`.
   - In any `AffineSl2Rep F V`, if `v != 0`, `horiz.e v = 0`, `affine.e v = 0`, `horiz.h v = lam * v`,
     `c v = k * v`, and both `horiz.f` and `affine.f` are locally nilpotent on `v`, then
     `exists m n : Nat, lam = ofNatF F m /\ k = ofNatF F (m + n)`.
3. **Strict Separation (Positive-Roots-Only Local Nilpotency Fails Group Integrability)**:
   For any `F : CharZeroField`, on the Verma module `vermaM1Sl2 F`:
   - `e` is locally nilpotent on the entire module (`LocallyNilpotent (vermaM1Sl2 F).e`);
   - `f` is NOT locally nilpotent on `vermaBase F 0`;
   - `vermaBase F 0 != 0`, `e (vermaBase F 0) = 0`, `h (vermaBase F 0) = (-1) * vermaBase F 0`,
     and `F.neg F.one != ofNatF F n` for all `n : Nat`.
4. **Concrete Integrable Witness (`SL_2` Fundamental Representation & `ratField`)**:
   - On `fundSl2 F`, both `e` and `f` are locally nilpotent, and `fundWeylS F` satisfies
     `s(s(u)) = -u`, `s(e(u)) = -f(s(u))`, `s(f(u)) = -e(s(u))`, `s(h(u)) = -h(s(u))`;
   - `ratField.one ≠ ratField.zero` (explicit non-vacuity of `CharZeroField`).
-/
theorem main :
    (∀ (F : CharZeroField) (V : VecSpace F) (T : LinEnd F V) (v : V.carrier),
      (∀ N M t, iterLin T N v = V.zero → iterLin T M v = V.zero →
        expTrunc T N t v = expTrunc T M t v) ∧
      (∀ N, 1 ≤ N → iterLin T N v = V.zero →
        expTrunc T N F.zero v = v ∧
        (∀ s t, expTrunc T N s (expTrunc T N t v) = expTrunc T N (F.add s t) v) ∧
        (∀ t, expTrunc T N (F.neg t) (expTrunc T N t v) = v)) ∧
      (∀ N, 2 ≤ N → iterLin T N v = V.zero →
        ∃ rem : F.carrier → V.carrier, ∀ t,
          expTrunc T N t v =
            V.add (V.add v (V.smul t (T.toFun v))) (V.smul (F.mul t t) (rem t)))) ∧
    (∀ (F : CharZeroField) (V : VecSpace F) (R : Sl2Rep F V) (v : V.carrier) (lam : F.carrier),
      v ≠ V.zero → R.e.toFun v = V.zero → R.h.toFun v = V.smul lam v →
      (∃ N, iterLin R.f N v = V.zero) → ∃ n : Nat, lam = ofNatF F n) ∧
    (∀ (F : CharZeroField) (V : VecSpace F) (A : AffineSl2Rep F V)
      (v : V.carrier) (lam k : F.carrier),
      v ≠ V.zero → A.horiz.e.toFun v = V.zero → A.affine.e.toFun v = V.zero →
      A.horiz.h.toFun v = V.smul lam v → A.c.toFun v = V.smul k v →
      (∃ N0, iterLin A.horiz.f N0 v = V.zero) → (∃ N1, iterLin A.affine.f N1 v = V.zero) →
      ∃ m n : Nat, lam = ofNatF F m ∧ k = ofNatF F (m + n)) ∧
    (∀ (F : CharZeroField),
      LocallyNilpotent (vermaM1Sl2 F).e ∧
      (∀ N : Nat, iterLin (vermaM1Sl2 F).f N (vermaBase F 0) ≠ (finSuppVec F).zero) ∧
      vermaBase F 0 ≠ (finSuppVec F).zero ∧
      (vermaM1Sl2 F).e.toFun (vermaBase F 0) = (finSuppVec F).zero ∧
      (vermaM1Sl2 F).h.toFun (vermaBase F 0) = (finSuppVec F).smul (F.neg F.one) (vermaBase F 0) ∧
      (∀ n : Nat, F.neg F.one ≠ ofNatF F n)) ∧
    ((∀ (F : CharZeroField),
      LocallyNilpotent (fundSl2 F).e ∧
      LocallyNilpotent (fundSl2 F).f ∧
      (∀ u, fundWeylS F (fundWeylS F u) = (fundVec F).neg u) ∧
      (∀ u, fundWeylS F ((fundSl2 F).e.toFun u) = (fundVec F).neg ((fundSl2 F).f.toFun (fundWeylS F u))) ∧
      (∀ u, fundWeylS F ((fundSl2 F).f.toFun u) = (fundVec F).neg ((fundSl2 F).e.toFun (fundWeylS F u))) ∧
      (∀ u, fundWeylS F ((fundSl2 F).h.toFun u) = (fundVec F).neg ((fundSl2 F).h.toFun (fundWeylS F u)))) ∧
     ratField.one ≠ ratField.zero) := by
  sorry

end OMA.S_mo_344383
